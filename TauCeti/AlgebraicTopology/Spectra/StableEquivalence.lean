/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.OmegaSpectrum
public import TauCeti.AlgebraicTopology.Spectra.PullbackHom
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.WeakEquivalence

/-!
# Stable equivalences of symmetric spectra

A map `X ⟶ Y` of symmetric spectra is a stable equivalence if precomposition on mapping
spaces from the projective cofibrant replacements, `Map(QY, E) ⟶ Map(QX, E)`, is a weak
equivalence of simplicial sets for each Ω-spectrum `E`. This class has two out of three and
is closed under retracts.

## Main statements

* `SymmetricSpectrum.stableEquivalences_iff_of_replacements`: any lift between any projective
  cofibrant replacements computes the stable equivalence test.
* `SymmetricSpectrum.levelTrivialFibrations_le_stableEquivalences`: every level trivial fibration
  is a stable equivalence.
* `SymmetricSpectrum.stableEquivalences_freeStabilizationMap_unit`: all the free stabilization
  maps on the pointed zero-sphere are stable equivalences.
* `SymmetricSpectrum.not_levelEquivalences_freeStabilizationMap_zero_unit`:
  the stabilization from `F₁ (S¹ ∧ S⁰)` to `F₀ S⁰` fails the level test in degree zero.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  Sections 3.1 and 5.1.
* The comparison of cofibrant replacements adapts fNeugebauer's
  [formalization](https://github.com/TauCetiProject/TauCeti/pull/59093).
-/

public section

open CategoryTheory MonoidalCategory Limits MorphismProperty HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial

namespace TauCeti

namespace SymmetricSpectrum

open PointedSSet

/-! ### The underived mapping-space test -/

/-- The maps that induce weak equivalences of simplicial mapping spaces into every Ω-spectrum,
before replacing their source and target. -/
def omegaMappingEquivalences : MorphismProperty SymmetricSpectrum :=
  ⨅ E : { E : SymmetricSpectrum // IsOmegaSpectrum E },
    mappingEquivalences E.val

/-- The underived test uses weak equivalences on the underlying simplicial sets of the
pointed mapping spaces. -/
lemma omegaMappingEquivalences_iff {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    omegaMappingEquivalences f ↔ ∀ E : SymmetricSpectrum, IsOmegaSpectrum E →
      WeakEquivalence ((mappingSpaceBifunctor.map f.op).app E).right := by
  rw [omegaMappingEquivalences, iInf_iff, Subtype.forall]
  simp only [mappingEquivalences_iff]

instance : omegaMappingEquivalences.RespectsIso := by
  rw [omegaMappingEquivalences]
  infer_instance

instance : omegaMappingEquivalences.IsMultiplicative := by
  rw [omegaMappingEquivalences]
  infer_instance

instance : omegaMappingEquivalences.HasTwoOutOfThreeProperty := by
  rw [omegaMappingEquivalences]
  infer_instance

instance : omegaMappingEquivalences.IsStableUnderRetracts := by
  rw [omegaMappingEquivalences]
  infer_instance

/-- The maps lifting against level fibrations pass the underived mapping-space test. -/
lemma llp_levelFibrations_le_omegaMappingEquivalences :
    levelFibrations.llp ≤ omegaMappingEquivalences := by
  intro X Y f hf
  rw [omegaMappingEquivalences_iff]
  intro E hE
  exact weakEquivalence_mappingSpaceBifunctor_map_app hf

/-! ### Comparing lifts -/

/-- Lifts of the same map through a level trivial fibration give equivalent mapping-space tests
when the source of the lifts is projectively cofibrant. -/
lemma omegaMappingEquivalences_iff_of_comp_eq {X Y Z : SymmetricSpectrum}
    (hX : projectiveCofibrations (initial.to X)) {p : Y ⟶ Z} (hp : levelTrivialFibrations p)
    {f g : X ⟶ Y} (w : f ≫ p = g ≫ p) :
    omegaMappingEquivalences f ↔ omegaMappingEquivalences g := by
  simp only [omegaMappingEquivalences_iff]
  exact forall_congr' fun E ↦ forall_congr' fun hE ↦
    weakEquivalence_mappingSpaceBifunctor_map_app_iff_of_comp_eq E hX hp w

/-- A level trivial fibration between projectively cofibrant spectra passes the underived
mapping-space test. -/
lemma omegaMappingEquivalences_of_levelTrivialFibrations
    {X Y : SymmetricSpectrum}
    (hX : projectiveCofibrations (initial.to X)) (hY : projectiveCofibrations (initial.to Y))
    {p : X ⟶ Y} (hp : levelTrivialFibrations p) :
    omegaMappingEquivalences p := by
  rw [omegaMappingEquivalences_iff]
  exact fun E hE ↦
    weakEquivalence_mappingSpaceBifunctor_map_app_of_levelTrivialFibrations E hX hY hp

/-! ### Stable equivalences -/

/-- Stable equivalences are detected by the mapping spaces from projective cofibrant
replacements into all Ω-spectra. -/
def stableEquivalences : MorphismProperty SymmetricSpectrum :=
  omegaMappingEquivalences.inverseImage projectiveCofibrantReplacement

/-- The derived mapping-space test for a stable equivalence. -/
lemma stableEquivalences_iff {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    stableEquivalences f ↔ ∀ E : SymmetricSpectrum, IsOmegaSpectrum E →
      WeakEquivalence
        ((mappingSpaceBifunctor.map (projectiveCofibrantReplacement.map f).op).app E).right :=
  omegaMappingEquivalences_iff _

instance : stableEquivalences.RespectsIso := by
  rw [stableEquivalences]
  infer_instance

instance : stableEquivalences.IsMultiplicative := by
  rw [stableEquivalences]
  infer_instance

instance : stableEquivalences.HasTwoOutOfThreeProperty := by
  rw [stableEquivalences]
  infer_instance

instance : stableEquivalences.IsStableUnderRetracts := by
  rw [stableEquivalences]
  infer_instance

/-- Every level trivial fibration is a stable equivalence. -/
theorem levelTrivialFibrations_le_stableEquivalences :
    levelTrivialFibrations ≤ stableEquivalences := by
  -- Replace the pullback of the two replacements over Y to compare their mapping spaces.
  intro X Y p hp
  let a := projectiveCofibrantReplacementπ.app X ≫ p
  let b := projectiveCofibrantReplacementπ.app Y
  have ha : levelTrivialFibrations a :=
    levelTrivialFibrations.comp_mem _ _
      (levelTrivialFibrations_projectiveCofibrantReplacementπ X) hp
  have hb : levelTrivialFibrations b := levelTrivialFibrations_projectiveCofibrantReplacementπ Y
  let q := projectiveCofibrantReplacementπ.app (pullback a b)
  have hq : levelTrivialFibrations q := levelTrivialFibrations_projectiveCofibrantReplacementπ _
  have hP := projectiveCofibrations_initial_to_projectiveCofibrantReplacement (pullback a b)
  let r := q ≫ pullback.fst a b
  let s := q ≫ pullback.snd a b
  have hr : omegaMappingEquivalences r :=
    omegaMappingEquivalences_of_levelTrivialFibrations hP
      (projectiveCofibrations_initial_to_projectiveCofibrantReplacement X)
      (levelTrivialFibrations.comp_mem _ _ hq (MorphismProperty.pullback_fst a b hb))
  have hs : omegaMappingEquivalences s :=
    omegaMappingEquivalences_of_levelTrivialFibrations hP
      (projectiveCofibrations_initial_to_projectiveCofibrantReplacement Y)
      (levelTrivialFibrations.comp_mem _ _ hq (MorphismProperty.pullback_snd a b ha))
  have w : (r ≫ projectiveCofibrantReplacement.map p) ≫ b = s ≫ b := by
    have hn : projectiveCofibrantReplacement.map p ≫ b = a :=
      projectiveCofibrantReplacementπ.naturality p
    rw [Category.assoc, hn]
    simp only [r, s, Category.assoc, pullback.condition]
  exact (omegaMappingEquivalences.precomp_iff r (projectiveCofibrantReplacement.map p) hr).1
    ((omegaMappingEquivalences_iff_of_comp_eq hP hb w).2 hs)

/-- For maps between projectively cofibrant spectra, the underived mapping spaces suffice. -/
theorem stableEquivalences_iff_of_projectiveCofibrant {X Y : SymmetricSpectrum}
    (hX : projectiveCofibrations (initial.to X)) (hY : projectiveCofibrations (initial.to Y))
    (f : X ⟶ Y) : stableEquivalences f ↔ omegaMappingEquivalences f := by
  have h (Z : SymmetricSpectrum) (hZ : projectiveCofibrations (initial.to Z)) :=
    omegaMappingEquivalences_of_levelTrivialFibrations
      (projectiveCofibrations_initial_to_projectiveCofibrantReplacement Z) hZ
      (levelTrivialFibrations_projectiveCofibrantReplacementπ Z)
  rw [stableEquivalences, inverseImage_iff]
  rw [← omegaMappingEquivalences.postcomp_iff _ _ (h Y hY),
    projectiveCofibrantReplacementπ.naturality f]
  exact omegaMappingEquivalences.precomp_iff _ _ (h X hX)

/-- A square with stable vertical maps computes the stable test on its bottom edge
by the underived test on its projectively cofibrant top edge. -/
theorem stableEquivalences_iff_of_stableEquivalences {A B X Y : SymmetricSpectrum} (f : X ⟶ Y)
    {p : A ⟶ X} {q : B ⟶ Y} {g : A ⟶ B}
    (hA : projectiveCofibrations (initial.to A)) (hB : projectiveCofibrations (initial.to B))
    (hp : stableEquivalences p) (hq : stableEquivalences q) (sq : CommSq g p q f) :
    stableEquivalences f ↔ ∀ E : SymmetricSpectrum, IsOmegaSpectrum E →
      WeakEquivalence ((mappingSpaceBifunctor.map g.op).app E).right := by
  rw [← omegaMappingEquivalences_iff, ← stableEquivalences_iff_of_projectiveCofibrant hA hB,
    ← stableEquivalences.postcomp_iff g q hq,
    sq.w, stableEquivalences.precomp_iff p f hp]

/-- Any projectively cofibrant replacements of the domain and codomain, and any lift between
them, compute the stable-equivalence test. -/
theorem stableEquivalences_iff_of_replacements {A B X Y : SymmetricSpectrum} (f : X ⟶ Y)
    {p : A ⟶ X} {q : B ⟶ Y} {g : A ⟶ B}
    (hA : projectiveCofibrations (initial.to A)) (hB : projectiveCofibrations (initial.to B))
    (hp : levelTrivialFibrations p) (hq : levelTrivialFibrations q) (sq : CommSq g p q f) :
    stableEquivalences f ↔ ∀ E : SymmetricSpectrum, IsOmegaSpectrum E →
      WeakEquivalence ((mappingSpaceBifunctor.map g.op).app E).right :=
  stableEquivalences_iff_of_stableEquivalences f hA hB
    (levelTrivialFibrations_le_stableEquivalences p hp)
    (levelTrivialFibrations_le_stableEquivalences q hq) sq

/-- Stabilization `F_(1+n) (S¹ ∧ S⁰) ⟶ F_n S⁰` is a stable equivalence. -/
theorem stableEquivalences_freeStabilizationMap_unit (n : ℕ) :
    stableEquivalences (freeStabilizationMap n (𝟙_ PointedSSet.{0})) := by
  rw [stableEquivalences_iff_of_projectiveCofibrant
    (projectiveCofibrations_initial_to_free _ _) (projectiveCofibrations_initial_to_free _ _),
    omegaMappingEquivalences_iff]
  exact fun E hE ↦ (isOmegaSpectrum_iff_mappingSpace_freeStabilizationMap E).1 hE |>.2 n

/-! ### Failure of level equivalence -/

/-- The stabilization from `F₁ (S¹ ∧ S⁰)` to `F₀ S⁰` fails to be a level equivalence
already in level zero. -/
theorem not_levelEquivalences_freeStabilizationMap_zero_unit :
    ¬levelEquivalences (freeStabilizationMap 0 (𝟙_ PointedSSet.{0})) := by
  intro hf
  let e : (evaluation 0).obj ((free 0).obj (𝟙_ PointedSSet.{0})) ≅ 𝟙_ PointedSSet.{0} :=
    (suspensionLevelIso _ _).symm ≪≫ (ρ_ _) ≪≫ (smashPowUnitIso circle (Fin 0)).symm
  have := (levelEquivalences_iff _).1 hf 0
  have he : IsIso e.hom.right := (forgetBasepoint.mapIso e).isIso_hom
  apply (isInitialEvaluationFreeOfLt _ Nat.zero_lt_one).not_weakEquivalence_right_to_unit
    ((evaluation 0).map (freeStabilizationMap 0 (𝟙_ PointedSSet.{0})) ≫ e.hom)
  rw [Under.comp_right]
  infer_instance

end SymmetricSpectrum

end TauCeti
