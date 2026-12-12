/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.OmegaSpectrum
public import TauCeti.AlgebraicTopology.Spectra.PullbackHom
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero

/-!
# Stable equivalences of symmetric spectra

A map of symmetric spectra is a stable equivalence if, after functorial projective cofibrant
replacement, it induces a weak equivalence on simplicial mapping spaces into each Ω-spectrum.

To compare replacements, we first prove that two lifts across a level trivial fibration out of
a projectively cofibrant spectrum give equivalent mapping-space tests. The proof uses a
simplicial homotopy in the mapping space and the two anodyne ends of the simplicial cylinder.
We then compare two replacements over a common target by replacing their pullback. This avoids
assuming either a level or a stable model structure.

## Main statements

* `SymmetricSpectrum.stableEquivalences_iff_of_replacements`: any lift between any projective
  cofibrant replacements computes the stable equivalence test.
* `SymmetricSpectrum.levelTrivialFibrations_le_stableEquivalences`: every level trivial fibration
  is a stable equivalence.
* `SymmetricSpectrum.stableEquivalences_freeStabilizationMap_unit`: all the free stabilization
  maps on the pointed zero-sphere are stable equivalences.
* `SymmetricSpectrum.stableEquivalences_not_levelEquivalences_circleStabilization`:
  the map `F₁ S¹ ⟶ F₀ S⁰` is stable but fails the level test in degree zero.

## References

* M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13 (2000),
  Sections 3.1 and 5.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory Limits MorphismProperty HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial

namespace TauCeti

namespace PointedSSet

open ConcreteCategory

/-- Adjoining a disjoint basepoint to the zero-simplex gives the unit of the smash product. -/
noncomputable def addBasepointZeroIso :
    addBasepoint.obj (Δ[0] : SSet.{u}) ≅ 𝟙_ PointedSSet.{u} := by
  let f : addBasepoint.obj (Δ[0] : SSet.{u}) ⟶ 𝟙_ PointedSSet.{u} :=
    (addBasepointHomEquiv _ _).symm
      { app := fun n ↦ ↾fun _ ↦ tensorUnitSimplex n
        naturality := fun _ _ g ↦ by ext _; exact (map_tensorUnitSimplex g).symm }
  have (n : SimplexCategoryᵒᵖ) : IsIso (f.right.app n) := by
    rw [isIso_iff_bijective]
    constructor
    · intro a b h
      cases a <;> cases b
      · rfl
      · have h' := h.symm
        simp [f] at h'
      · simp [f] at h
      · congr 1
        exact SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    · intro y
      rcases eq_point_or_eq_tensorUnitSimplex y with rfl | rfl
      · exact ⟨none, by simp [f]⟩
      · exact ⟨some (SSet.stdSimplex.const 0 0 n), by simp [f]⟩
  have : IsIso f := (isIso_iff_of_reflects_iso _ (Under.forget _)).1
    (show IsIso f.right from NatIso.isIso_of_isIso_app _)
  exact asIso f

end PointedSSet

namespace SymmetricSpectrum

open PointedSSet

/-! ### Projective cofibrant replacement -/

/-- Functorial projective cofibrant replacement, obtained by factoring the maps out of the
initial spectrum. -/
noncomputable def projectiveReplacement : SymmetricSpectrum ⥤ SymmetricSpectrum :=
  let D := functorialFactorizationData projectiveCofibrations levelTrivialFibrations
  { obj X := (D.factorizationData (initial.to X)).Z
    map f := D.mapZ (Arrow.homMk (𝟙 _) f (initialIsInitial.hom_ext _ _))
    map_id X := D.mapZ_id (initial.to X)
    map_comp f g := by
      rw [← D.mapZ_comp]
      congr 1 }

/-- The natural augmentation from projective cofibrant replacement to the identity. -/
noncomputable def projectiveReplacementπ : projectiveReplacement ⟶ 𝟭 SymmetricSpectrum :=
  let D := functorialFactorizationData projectiveCofibrations levelTrivialFibrations
  { app X := (D.factorizationData (initial.to X)).p
    naturality X Y f := D.mapZ_p (f := initial.to X) (g := initial.to Y)
      (Arrow.homMk (𝟙 _) f (initialIsInitial.hom_ext _ _)) }

/-- A projective replacement is projectively cofibrant. -/
lemma projectiveCofibrations_initial_to_projectiveReplacement (X : SymmetricSpectrum) :
    projectiveCofibrations (initial.to (projectiveReplacement.obj X)) := by
  let D := functorialFactorizationData projectiveCofibrations levelTrivialFibrations
  let P := D.factorizationData (initial.to X)
  rw [initialIsInitial.hom_ext (initial.to (projectiveReplacement.obj X)) P.i]
  exact P.hi

/-- The projective replacement augmentation is a level trivial fibration. -/
lemma levelTrivialFibrations_projectiveReplacementπ (X : SymmetricSpectrum) :
    levelTrivialFibrations (projectiveReplacementπ.app X) :=
  ((functorialFactorizationData projectiveCofibrations levelTrivialFibrations).factorizationData
    (initial.to X)).hp

/-! ### The underived mapping-space test -/

/-- The maps that induce weak equivalences of simplicial mapping spaces into every Ω-spectrum,
before replacing their source and target. -/
def omegaMappingEquivalences : MorphismProperty SymmetricSpectrum :=
  ⨅ E : { E : SymmetricSpectrum // IsOmegaSpectrum E },
    ((weakEquivalences SSet.{0}).inverseImage (simplicialMappingSpace.flip.obj E.val)).unop

/-- The underived test expressed using pointed mapping spaces. -/
lemma omegaMappingEquivalences_iff {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    omegaMappingEquivalences f ↔ ∀ E : SymmetricSpectrum, IsOmegaSpectrum E →
      WeakEquivalence ((mappingSpaceBifunctor.map f.op).app E).right := by
  rw [omegaMappingEquivalences, iInf_iff, Subtype.forall]
  simp only [HomotopicalAlgebra.weakEquivalence_iff]
  rfl

instance : omegaMappingEquivalences.RespectsIso := by
  rw [omegaMappingEquivalences]
  infer_instance

instance : omegaMappingEquivalences.IsMultiplicative := by
  rw [omegaMappingEquivalences]
  infer_instance

instance : omegaMappingEquivalences.HasTwoOutOfThreeProperty where
  comp_mem := omegaMappingEquivalences.comp_mem
  of_postcomp f g hg hfg := by
    simp only [omegaMappingEquivalences, iInf_iff] at hg hfg ⊢
    exact fun E ↦ ((weakEquivalences SSet.{0}).inverseImage
      (simplicialMappingSpace.flip.obj E.val)).unop.of_postcomp f g (hg E) (hfg E)
  of_precomp f g hf hfg := by
    simp only [omegaMappingEquivalences, iInf_iff] at hf hfg ⊢
    exact fun E ↦ ((weakEquivalences SSet.{0}).inverseImage
      (simplicialMappingSpace.flip.obj E.val)).unop.of_precomp f g (hf E) (hfg E)

instance : omegaMappingEquivalences.IsStableUnderRetracts where
  of_retract h hg := by
    simp only [omegaMappingEquivalences, iInf_iff] at hg ⊢
    exact fun E ↦ of_retract h (hg E)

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
  let e : (simplicialTensor.obj Δ[0]).obj X ≅ X :=
    (levelSmash X).mapIso addBasepointZeroIso ≪≫ levelSmashUnitIso X
  let F := simplicialTensorHomEquiv Δ[0] X Y
  have hw : F (e.hom ≫ f) ≫ ((mappingSpace X).map p).right =
      F (e.hom ≫ g) ≫ ((mappingSpace X).map p).right := by
    refine (simplicialTensorHomEquiv_comp (K := Δ[0]) (X := X) (e.hom ≫ f) p).symm.trans ?_
    refine Eq.trans ?_ (simplicialTensorHomEquiv_comp (K := Δ[0]) (X := X) (e.hom ≫ g) p)
    exact congrArg (simplicialTensorHomEquiv Δ[0] X Z)
      ((Category.assoc e.hom f p).trans
        ((congrArg (e.hom ≫ ·) w).trans (Category.assoc e.hom g p).symm))
  obtain ⟨H, _⟩ := SSet.exists_homotopy_of_rlp_monomorphisms
    (rlp_monomorphisms_mappingSpace_map hX hp) _ _ hw
  let k := (simplicialTensorHomEquiv (Δ[0] ⊗ Δ[1]) X Y).symm H.h
  have he (j : Δ[0] ⟶ (Δ[0] ⊗ Δ[1] : SSet.{0})) (hj : SSet.anodyneExtensions j)
      (u : X ⟶ Y) (hu : j ≫ H.h = F (e.hom ≫ u)) :
      omegaMappingEquivalences u ↔ omegaMappingEquivalences k := by
    have hc : (levelSmash X).map (addBasepoint.map j) ≫ k = e.hom ≫ u := by
      apply F.injective
      refine (simplicialTensorHomEquiv_naturality_simplicial (X := X) j k).trans ?_
      exact (congrArg (j ≫ ·)
        ((simplicialTensorHomEquiv _ X Y).apply_symm_apply H.h)).trans hu
    rw [← omegaMappingEquivalences.cancel_left_of_respectsIso e.hom, ← hc]
    exact omegaMappingEquivalences.precomp_iff _ _ (llp_levelFibrations_le_omegaMappingEquivalences
      _ (llp_levelFibrations_levelSmash_map_of_anodyne hX
        (addBasepoint_map_right_mem SSet.anodyneExtensions hj)))
  exact (he _ (SSet.anodyneExtensions_ι₀ _) f H.h₀).trans
    (he _ (SSet.anodyneExtensions_ι₁ _) g H.h₁).symm

/-- A level trivial fibration between projectively cofibrant spectra passes the underived
mapping-space test. Its section gives an endomorphism over the base, to which the comparison
of lifts applies. -/
lemma omegaMappingEquivalences_of_levelTrivialFibrations {X Y : SymmetricSpectrum}
    (hX : projectiveCofibrations (initial.to X)) (hY : projectiveCofibrations (initial.to Y))
    {p : X ⟶ Y} (hp : levelTrivialFibrations p) :
    omegaMappingEquivalences p := by
  have := (projectiveCofibrations_iff _).1 hY p hp
  have sq : CommSq (initial.to X) (initial.to Y) p (𝟙 Y) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have w : (p ≫ sq.lift) ≫ p = 𝟙 X ≫ p := by simp
  have hr : RetractArrow p (p ≫ sq.lift) :=
    { i := Arrow.homMk (𝟙 _) sq.lift (by simp)
      r := Arrow.homMk (𝟙 _) p (by simp)
      retract := by ext <;> simp }
  exact of_retract hr ((omegaMappingEquivalences_iff_of_comp_eq hX hp w).2
    (omegaMappingEquivalences.id_mem _))

/-! ### Stable equivalences -/

/-- Stable equivalences are detected by the mapping spaces from projective cofibrant
replacements into all Ω-spectra. -/
def stableEquivalences : MorphismProperty SymmetricSpectrum :=
  omegaMappingEquivalences.inverseImage projectiveReplacement

/-- The derived mapping-space test for a stable equivalence. -/
lemma stableEquivalences_iff {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    stableEquivalences f ↔ ∀ E : SymmetricSpectrum, IsOmegaSpectrum E →
      WeakEquivalence ((mappingSpaceBifunctor.map (projectiveReplacement.map f).op).app E).right :=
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

/-- Every level trivial fibration is a stable equivalence. The two replacements to compare are
`QX ⟶ X ⟶ Y` and `QY ⟶ Y`. After replacing their pullback, both projections are level trivial
fibrations between projectively cofibrant spectra. -/
theorem levelTrivialFibrations_le_stableEquivalences :
    levelTrivialFibrations ≤ stableEquivalences := by
  intro X Y p hp
  let a := projectiveReplacementπ.app X ≫ p
  let b := projectiveReplacementπ.app Y
  have ha : levelTrivialFibrations a :=
    levelTrivialFibrations.comp_mem _ _ (levelTrivialFibrations_projectiveReplacementπ X) hp
  have hb : levelTrivialFibrations b := levelTrivialFibrations_projectiveReplacementπ Y
  let q := projectiveReplacementπ.app (pullback a b)
  have hq : levelTrivialFibrations q := levelTrivialFibrations_projectiveReplacementπ _
  have hP := projectiveCofibrations_initial_to_projectiveReplacement (pullback a b)
  let r := q ≫ pullback.fst a b
  let s := q ≫ pullback.snd a b
  have hr : omegaMappingEquivalences r :=
    omegaMappingEquivalences_of_levelTrivialFibrations hP
      (projectiveCofibrations_initial_to_projectiveReplacement X)
      (levelTrivialFibrations.comp_mem _ _ hq (MorphismProperty.pullback_fst a b hb))
  have hs : omegaMappingEquivalences s :=
    omegaMappingEquivalences_of_levelTrivialFibrations hP
      (projectiveCofibrations_initial_to_projectiveReplacement Y)
      (levelTrivialFibrations.comp_mem _ _ hq (MorphismProperty.pullback_snd a b ha))
  have w : (r ≫ projectiveReplacement.map p) ≫ b = s ≫ b := by
    have hn : projectiveReplacement.map p ≫ b = a := projectiveReplacementπ.naturality p
    rw [Category.assoc, hn]
    simp only [r, s, Category.assoc, pullback.condition]
  exact (omegaMappingEquivalences.precomp_iff r (projectiveReplacement.map p) hr).1
    ((omegaMappingEquivalences_iff_of_comp_eq hP hb w).2 hs)

/-- For maps between projectively cofibrant spectra, the underived mapping spaces suffice. -/
theorem stableEquivalences_iff_of_projectiveCofibrant {X Y : SymmetricSpectrum}
    (hX : projectiveCofibrations (initial.to X)) (hY : projectiveCofibrations (initial.to Y))
    (f : X ⟶ Y) : stableEquivalences f ↔ omegaMappingEquivalences f := by
  have h (Z : SymmetricSpectrum) (hZ : projectiveCofibrations (initial.to Z)) :=
    omegaMappingEquivalences_of_levelTrivialFibrations
      (projectiveCofibrations_initial_to_projectiveReplacement Z) hZ
      (levelTrivialFibrations_projectiveReplacementπ Z)
  change omegaMappingEquivalences (projectiveReplacement.map f) ↔ _
  rw [← omegaMappingEquivalences.postcomp_iff _ _ (h Y hY),
    projectiveReplacementπ.naturality f]
  exact omegaMappingEquivalences.precomp_iff _ _ (h X hX)

/-- Independence of the choices of cofibrant replacements and of a lift between them.
A replacement of `X` is any projective-cofibration / level-trivial-fibration factorization
of the initial map to `X`. -/
theorem stableEquivalences_iff_of_replacements {X Y : SymmetricSpectrum} (f : X ⟶ Y)
    (P : MapFactorizationData projectiveCofibrations levelTrivialFibrations (initial.to X))
    (Q : MapFactorizationData projectiveCofibrations levelTrivialFibrations (initial.to Y))
    {g : P.Z ⟶ Q.Z} (w : g ≫ Q.p = P.p ≫ f) :
    stableEquivalences f ↔ ∀ E : SymmetricSpectrum, IsOmegaSpectrum E →
      WeakEquivalence ((mappingSpaceBifunctor.map g.op).app E).right := by
  have hP : projectiveCofibrations (initial.to P.Z) := by
    rw [initialIsInitial.hom_ext (initial.to P.Z) P.i]
    exact P.hi
  have hQ : projectiveCofibrations (initial.to Q.Z) := by
    rw [initialIsInitial.hom_ext (initial.to Q.Z) Q.i]
    exact Q.hi
  rw [← omegaMappingEquivalences_iff, ← stableEquivalences_iff_of_projectiveCofibrant hP hQ,
    ← stableEquivalences.postcomp_iff g Q.p (levelTrivialFibrations_le_stableEquivalences _ Q.hp),
    w, stableEquivalences.precomp_iff P.p f (levelTrivialFibrations_le_stableEquivalences _ P.hp)]

/-- Stabilization `F_(1+n) (S¹ ∧ S⁰) ⟶ F_n S⁰` is a stable equivalence. -/
theorem stableEquivalences_freeStabilizationMap_unit (n : ℕ) :
    stableEquivalences (freeStabilizationMap n (𝟙_ PointedSSet.{0})) := by
  rw [stableEquivalences_iff_of_projectiveCofibrant
    (projectiveCofibrations_initial_to_free _ _) (projectiveCofibrations_initial_to_free _ _),
    omegaMappingEquivalences_iff]
  exact fun E hE ↦ (isOmegaSpectrum_iff_mappingSpace_freeStabilizationMap E).1 hE |>.2 n

/-! ### Failure of level equivalence -/

/-- Below the generating level, a free symmetric spectrum is the point. -/
noncomputable def isInitialEvaluationFreeOfLt (K : PointedSSet.{0}) {n m : ℕ}
    (h : m < n) : IsInitial ((evaluation m).obj ((free n).obj K)) := by
  let c := DayFunctor.shuffleCofan SymmetricSequence.sphere ((SymmetricSequence.free n).obj K)
    (FiniteBijection.mk m)
  have hc : IsColimit c := DayFunctor.isColimitShuffleCofan _ _ _
  let hs (S : Finset (Fin m)) := IsInitial.isInitialObj
    (tensorLeft (SymmetricSequence.sphere.functor.obj (FiniteBijection.mk S.card))) _
    (SymmetricSequence.isInitialFreeObj K (n := n) (m := Sᶜ.card)
      (lt_of_le_of_lt (by simpa using Sᶜ.card_le_univ) h).ne)
  exact IsInitial.ofUniqueHom (fun Y ↦ Cofan.IsColimit.desc hc fun S ↦ (hs S).to Y)
    fun _ _ ↦ Cofan.IsColimit.hom_ext hc _ _ fun S ↦ (hs S).hom_ext _ _
/-- No map from the point to the pointed zero-sphere is a weak equivalence, since it misses
the non-basepoint component. -/
private lemma not_weakEquivalence_of_isInitial {K : PointedSSet.{0}} (hK : IsInitial K)
    (f : K ⟶ 𝟙_ PointedSSet.{0}) : ¬WeakEquivalence f.right := by
  intro hf
  let T := 𝟙_ PointedSSet.{0}
  let n := Opposite.op (SimplexCategory.mk 0)
  obtain ⟨c, hc⟩ := (SSet.bijective_mapπ₀_of_weakEquivalence f.right).surjective
    (SSet.π₀.mk (tensorUnitSimplex n))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have he : f = Under.homMk (SSet.stdSimplex.isTerminalObj₀.from K.right ≫ T.hom)
      (by rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
        (K.hom ≫ SSet.stdSimplex.isTerminalObj₀.from K.right) (𝟙 _)]; simp) :=
    hK.hom_ext _ _
  have hpt : f.right.app n x = T.point n := by
    rw [he]
    exact hom_app T _ _
  rw [hpt] at hc
  classical
  let discr : T.right ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Bool :=
    { app := fun m ↦ ↾fun y ↦ decide (y = tensorUnitSimplex m)
      naturality := fun m l g ↦ by
        ext y
        rcases eq_point_or_eq_tensorUnitSimplex y with rfl | rfl <;> simp [T, eq_comm] }
  have hd := congrArg (SSet.homConstEquiv _ _ discr) hc
  rw [SSet.homConstEquiv_apply_mk, SSet.homConstEquiv_apply_mk] at hd
  simp [discr, T, n, eq_comm] at hd
/-- No map out of a positive-level free spectrum to the sphere spectrum presented as
`F₀ S⁰` is a level equivalence. Already on level zero the component of the non-basepoint is
missed. -/
theorem not_levelEquivalences_free_succ_to_free_zero {K : PointedSSet.{0}} {n : ℕ}
    (f : (free (n + 1)).obj K ⟶ (free 0).obj (𝟙_ PointedSSet.{0})) :
    ¬levelEquivalences f := by
  intro hf
  let e : (evaluation 0).obj ((free 0).obj (𝟙_ PointedSSet.{0})) ≅ 𝟙_ PointedSSet.{0} :=
    (suspensionLevelIso _ _).symm ≪≫ (ρ_ _) ≪≫ (smashPowUnitIso circle (Fin 0)).symm
  have he := (levelEquivalences_iff f).1 hf 0
  apply not_weakEquivalence_of_isInitial (isInitialEvaluationFreeOfLt K (Nat.succ_pos n))
    ((evaluation 0).map f ≫ e.hom)
  change WeakEquivalence (((evaluation 0).map f).right ≫ e.hom.right)
  have : IsIso e.hom.right := (forgetBasepoint.mapIso e).isIso_hom
  infer_instance
/-- The stabilization map `F₁ S¹ ⟶ F₀ S⁰` is a stable equivalence and is not a level
equivalence. The inverse right unitor identifies `S¹` with `S¹ ∧ S⁰` in the source. -/
theorem stableEquivalences_not_levelEquivalences_circleStabilization :
    let stabilization : (free 1).obj circle ⟶ (free 0).obj (𝟙_ PointedSSet.{0}) :=
      (free 1).map (ρ_ circle).inv ≫ freeStabilizationMap 0 (𝟙_ PointedSSet.{0})
    stableEquivalences stabilization ∧ ¬levelEquivalences stabilization := by
  dsimp only
  refine ⟨?_, not_levelEquivalences_free_succ_to_free_zero _⟩
  rw [stableEquivalences.cancel_left_of_respectsIso]
  exact stableEquivalences_freeStabilizationMap_unit 0

end SymmetricSpectrum

end TauCeti
