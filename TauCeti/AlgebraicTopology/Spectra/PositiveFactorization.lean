/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.LevelFactorization
public import TauCeti.AlgebraicTopology.Spectra.SphereMonoid
import TauCeti.CategoryTheory.MorphismProperty.Colimits

/-!
# Positive projective factorizations for sphere modules

For modules over any symmetric sequence monoid, test lifting conditions only in levels
`n ≥ d`. This includes the level and positive projective tests for all the higher sphere
monoids (cutoffs 0 and 1). The corresponding free boundary and horn cells admit countable
small object arguments and give functorial weak factorization systems.

The main result `SymmetricSequence.llp_levelsFrom_rlp_iff` characterizes the left classes:
ordinary level lifting together with invertibility below the cutoff. It holds for *any*
right lifting class of simplicial sets, even without smallness of its generators. We first
factor any map into a map invertible below the cutoff and a map invertible at and above
the cutoff, using free cells that test bijectivity of simplices. These two classes lift
against each other because the structure maps only increase degree.

`SymmetricSpectrum.positiveProjectiveCofibrations_iff` specializes this to the existing
ordinary projective cofibrations on symmetric spectra.

## References

* Hovey, Shipley and Smith, *Symmetric spectra*, §5.1.
* Shipley, *A convenient model category for commutative ring spectra*, §3.
-/

public section

open CategoryTheory MonoidalCategory MorphismProperty HomotopicalAlgebra Limits
open SSet.modelCategoryQuillen
open scoped Simplicial DayFunctor

namespace TauCeti

open PointedSSet

namespace SymmetricSequence

variable {R : SymmetricSequence.{0}} [MonObj R]

/-- Maps with the left lifting property against maps that are levelwise isomorphisms in
degrees `≥ d` are isomorphisms in every level `m < d`. -/
theorem isIso_moduleLevel_of_llp_levelsFrom_isomorphisms
    {d m : ℕ} (hm : m < d)
    {X Y : Mod SymmetricSequence.{0} R} {i : X ⟶ Y}
    (hi : (levelsFrom R d (isomorphisms SSet.{0})).llp i) :
    IsIso ((moduleLevel R m).map i) := by
  let W := (isomorphisms PointedSSet.{0}).inverseImage (moduleLevel R m)
  have hc : W.IsStableUnderCobaseChange :=
    ⟨fun sq h ↦ (isomorphisms PointedSSet.{0}).of_isPushout (sq.map (moduleLevel R m)) h⟩
  have ht : IsStableUnderTransfiniteComposition.{0} W := by
    constructor
    intro J _ _ _ _
    have : PreservesWellOrderContinuousOfShape J (moduleLevel R m) :=
      ⟨fun _ _ ↦ inferInstance⟩
    dsimp only [W]
    infer_instance
  have h : (cellsFrom R d simplexIsoTests).rlp.llp ≤ W := by
    rw [llp_rlp_of_hasSmallObjectArgument, retracts_le_iff, transfiniteCompositions_le_iff,
      pushouts_le_iff, coproducts_le_iff]
    intro A B g hg
    obtain ⟨n, hd, @⟨U, V, f, _⟩⟩ := (cellsFrom_iff _).1 hg
    have hn := lt_of_lt_of_le hm hd
    exact isIso_of_isInitial (isInitialModuleLevelFree R (addBasepoint.obj U) hn)
      (isInitialModuleLevelFree R (addBasepoint.obj V) hn) _
  rw [rlp_cellsFrom, rlp_simplexIsoTests] at h
  exact h i hi

/-! ### Complementary degree ranges -/

/-- A map invertible below the cutoff lifts against any map invertible at and above
the cutoff. -/
theorem hasLiftingProperty_of_complementary_levels
    {d : ℕ} {A B X Y : Mod SymmetricSequence.{0} R} {i : A ⟶ B} {p : X ⟶ Y}
    (hi : ∀ n : ℕ, n < d → IsIso ((moduleLevel R n).map i))
    (hp : ∀ n : ℕ, d ≤ n → IsIso ((moduleLevel R n).map p)) :
    HasLiftingProperty i p := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  -- Uniqueness forces the levelwise lifts to respect the group actions and structure maps.
  let s (n : FiniteBijection) := sq.map (moduleLevel R n.len)
  have hl (n : FiniteBijection) : (s n).HasLift := by
    rcases lt_or_ge n.len d with h | h
    · have := hi _ h
      infer_instance
    · have := hp _ h
      infer_instance
  let l (n : FiniteBijection) : B.X.functor.obj n ⟶ X.X.functor.obj n := (s n).lift
  have ha (n : FiniteBijection) : i.hom.natTrans.app n ≫ l n = a.hom.natTrans.app n :=
    (s n).fac_left
  have hb (n : FiniteBijection) : l n ≫ p.hom.natTrans.app n = b.hom.natTrans.app n :=
    (s n).fac_right
  let g : B.X ⟶ X.X := ⟨{
    app := l
    naturality := by
      intro m n f
      rcases lt_or_ge m.len d with h | h
      · have : IsIso (i.hom.natTrans.app m) := hi _ h
        rw [← cancel_epi (i.hom.natTrans.app m)]
        simp only [← i.hom.natTrans.naturality_assoc, ha, reassoc_of% ha,
          a.hom.natTrans.naturality]
      · have : IsIso (p.hom.natTrans.app n) := hp _ (by rwa [← FiniteBijection.eq_of_hom f])
        rw [← cancel_mono (p.hom.natTrans.app n)]
        simp only [Category.assoc, hb, p.hom.natTrans.naturality, reassoc_of% hb,
          b.hom.natTrans.naturality] }⟩
  have hg (r t : FiniteBijection) : B.dayStructureMap r t ≫ l (r ⊗ t) =
      R.functor.obj r ◁ l t ≫ X.dayStructureMap r t := by
    rcases lt_or_ge t.len d with h | h
    · have : IsIso (i.hom.natTrans.app t) := hi _ h
      rw [← cancel_epi (R.functor.obj r ◁ i.hom.natTrans.app t)]
      simp only [← Mod.dayStructureMap_hom_assoc i, ha,
        Mod.dayStructureMap_hom a, ← whiskerLeft_comp_assoc]
    · have : IsIso (p.hom.natTrans.app (r ⊗ t)) := hp _ (h.trans (Nat.le_add_left _ _))
      rw [← cancel_mono (p.hom.natTrans.app (r ⊗ t))]
      simp only [Category.assoc, hb, Mod.dayStructureMap_hom, ← whiskerLeft_comp_assoc]
  refine ⟨⟨Mod.dayHomMk g hg, ?_, ?_⟩⟩
  · apply Mod.Hom.ext
    rw [Mod.comp_hom', Mod.dayHomMk_hom]
    exact DayFunctor.hom_ext (NatTrans.ext (funext ha))
  · apply Mod.Hom.ext
    rw [Mod.comp_hom', Mod.dayHomMk_hom]
    exact DayFunctor.hom_ext (NatTrans.ext (funext hb))

/-- The factorization using free tests for isomorphisms retains the source below the cutoff
and the target from the cutoff onwards. -/
instance hasFunctorialFactorization_levelsFrom_isomorphisms (d : ℕ) :
    HasFunctorialFactorization (levelsFrom R d (isomorphisms SSet.{0})).llp
      (levelsFrom R d (isomorphisms SSet.{0})) := by
  rw [← rlp_simplexIsoTests, ← rlp_cellsFrom]
  infer_instance

/-- Left lifting against a right lifting class tested in degrees `n ≥ d` is exactly left
lifting for the ordinary level test together with invertibility in the omitted degrees. -/
theorem llp_levelsFrom_rlp_iff {T : MorphismProperty SSet.{0}} {d : ℕ}
    {X Y : Mod SymmetricSequence.{0} R} (i : X ⟶ Y) :
    (levelsFrom R d T.rlp).llp i ↔ (levelsFrom R 0 T.rlp).llp i ∧
      ∀ n : ℕ, n < d → IsIso ((moduleLevel R n).map i) := by
  constructor
  · intro hi
    constructor
    · exact antitone_llp (levelsFrom_mono _ (Nat.zero_le d)) _ hi
    · intro n hn
      apply isIso_moduleLevel_of_llp_levelsFrom_isomorphisms hn
      intro A B p hp
      apply hi
      rw [levelsFrom_iff]
      intro m hm
      have : IsIso (forgetBasepoint.map ((moduleLevel R m).map p)) := (levelsFrom_iff _).1 hp m hm
      exact T.rlp.of_isIso _
  · rintro ⟨hi, hlow⟩ A B p hp
    let W := levelsFrom R d (isomorphisms SSet.{0})
    let D := factorizationData W.llp W p
    have hu : levelsFrom R 0 T.rlp D.i := by
      rw [levelsFrom_iff]
      intro n _
      rcases lt_or_ge n d with h | h
      · have : IsIso ((moduleLevel R n).map D.i) :=
          isIso_moduleLevel_of_llp_levelsFrom_isomorphisms h D.hi
        exact T.rlp.of_isIso (forgetBasepoint.map ((moduleLevel R n).map D.i))
      · have : IsIso (forgetBasepoint.map ((moduleLevel R n).map D.p)) :=
          (levelsFrom_iff _).1 D.hp n h
        rw [← T.rlp.cancel_right_of_respectsIso _
          (forgetBasepoint.map ((moduleLevel R n).map D.p)),
          ← Functor.map_comp, ← Functor.map_comp, D.fac]
        exact (levelsFrom_iff _).1 hp n h
    have := hi D.i hu
    have := hasLiftingProperty_of_complementary_levels (p := D.p) hlow
      (fun n h ↦ (isIso_iff_of_reflects_iso _ forgetBasepoint).1
        ((levelsFrom_iff _).1 D.hp n h))
    rw [← D.fac]
    infer_instance

end SymmetricSequence

namespace SymmetricSpectrum

open SymmetricSequence

/-- A positive level fibration is a Kan fibration in every strictly positive degree. -/
def positiveLevelFibrations : MorphismProperty SymmetricSpectrum :=
  levelsFrom sphere 1 (fibrations SSet.{0})

/-- Positive level trivial fibrations lift against all monomorphisms in positive degrees. -/
def positiveLevelTrivialFibrations : MorphismProperty SymmetricSpectrum :=
  levelsFrom sphere 1 (monomorphisms SSet.{0}).rlp

@[simp]
lemma positiveLevelFibrations_iff {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    positiveLevelFibrations f ↔ ∀ n : ℕ, 1 ≤ n → Fibration ((evaluation n).map f).right := by
  simp only [positiveLevelFibrations, levelsFrom_iff, HomotopicalAlgebra.fibration_iff]
  refine forall_congr' fun n ↦ ?_
  rw [← evaluation_eq_moduleLevel n]
  exact Iff.rfl

@[simp]
lemma positiveLevelTrivialFibrations_iff {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    positiveLevelTrivialFibrations f ↔
      ∀ n : ℕ, 1 ≤ n → (monomorphisms SSet.{0}).rlp ((evaluation n).map f).right := by
  simp only [positiveLevelTrivialFibrations, levelsFrom_iff]
  refine forall_congr' fun n ↦ ?_
  rw [← evaluation_eq_moduleLevel n]
  exact Iff.rfl

instance : IsWeakFactorizationSystem positiveLevelFibrations.llp positiveLevelFibrations :=
  isWeakFactorizationSystem_levelsFrom_fibrations 1

/-- Positive projective cofibrations lift on the left against maps that are level trivial
fibrations in strictly positive degrees. -/
def positiveProjectiveCofibrations : MorphismProperty SymmetricSpectrum :=
  positiveLevelTrivialFibrations.llp

instance isWeakFactorizationSystem_positiveProjectiveCofibrations :
    IsWeakFactorizationSystem positiveProjectiveCofibrations
      positiveLevelTrivialFibrations :=
  isWeakFactorizationSystem_levelsFrom_rlp_monomorphisms 1

/-- Positive projective cofibrations of symmetric spectra are exactly ordinary projective
cofibrations that are isomorphisms in degree zero. -/
theorem positiveProjectiveCofibrations_iff {X Y : SymmetricSpectrum} (i : X ⟶ Y) :
    positiveProjectiveCofibrations i ↔ projectiveCofibrations i ∧ IsIso ((evaluation 0).map i) := by
  rw [positiveProjectiveCofibrations, positiveLevelTrivialFibrations,
    llp_levelsFrom_rlp_iff, projectiveCofibrations_iff]
  refine and_congr ?_ ?_
  · have h : levelsFrom sphere 0 (monomorphisms SSet.{0}).rlp = levelTrivialFibrations := by
      ext A B p
      exact (levelsFrom_zero_iff p).trans (levelTrivialFibrations_iff p).symm
    rw [h]
  · refine ⟨fun h ↦ h 0 Nat.zero_lt_one, fun h n hn ↦ ?_⟩
    obtain rfl := Nat.lt_one_iff.mp hn
    exact h

/-- The positive class is strictly smaller. In degree zero the map from the initial spectrum
to the sphere, presented as `F₀ S⁰`, misses the non-basepoint vertex. -/
theorem positiveProjectiveCofibrations_lt_projectiveCofibrations :
    positiveProjectiveCofibrations < projectiveCofibrations := by
  refine lt_of_le_not_ge (fun _ _ i hi ↦ ((positiveProjectiveCofibrations_iff i).1 hi).1) ?_
  intro h
  let X := (SymmetricSpectrum.free 0).obj (𝟙_ PointedSSet.{0})
  have hi := (positiveProjectiveCofibrations_iff (initial.to X)).1
    (h _ (SymmetricSpectrum.projectiveCofibrations_initial_to_free _ _))
  have := hi.2
  let e : (SymmetricSpectrum.evaluation 0).obj X ≅ 𝟙_ PointedSSet.{0} :=
    (SymmetricSpectrum.suspensionLevelIso _ _).symm ≪≫ (ρ_ _) ≪≫
      (smashPowUnitIso circle (Fin 0)).symm
  let h₀ := initialIsInitial.isInitialObj (SymmetricSpectrum.evaluation 0)
    (⊥_ SymmetricSpectrum)
  let hU := h₀.ofIso (asIso ((SymmetricSpectrum.evaluation 0).map (initial.to X)) ≪≫ e)
  let u : (𝟙_ PointedSSet.{0}).right ≅ (Δ[0] : SSet.{0}) :=
    forgetBasepoint.mapIso (hU.uniqueUpToIso Under.mkIdInitial)
  let n := Opposite.op ⦋0⦌
  apply tensorUnitSimplex_ne_point.{0} n
  apply ((isIso_iff_bijective (u.hom.app n)).1 (u.app n).isIso_hom).injective
  exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

end SymmetricSpectrum

end TauCeti
