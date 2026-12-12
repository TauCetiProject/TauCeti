/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Spectra.LevelFactorization
public import TauCeti.AlgebraicTopology.Spectra.SphereMonoid
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Limits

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

`SymmetricSequence.positive_projectiveCofibrations_iff` specializes this to the existing
ordinary projective cofibrations on symmetric spectra. No identification of acyclic
fibrations with the level equivalences among fibrations is assumed.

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

/-! ### Testing isomorphisms by a small family -/

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-- Boundary inclusions together with folds of pairs of simplices. -/
def simplexIsoTests : MorphismProperty SSet.{0} :=
  I.{0} ⊔ ofHoms fun m : ℕ ↦ coprod.desc (𝟙 (Δ[m] : SSet.{0})) (𝟙 _)

instance : IsSmall.{0} simplexIsoTests := by
  rw [simplexIsoTests, sup_eq_iSup]
  have (b : Bool) : IsSmall.{0} (bif b then I.{0} else
      ofHoms fun m : ℕ ↦ coprod.desc (𝟙 (Δ[m] : SSet.{0})) (𝟙 _)) := by
    cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> infer_instance
  infer_instance

/-- Right lifting against the simplex tests detects isomorphisms. Folds give injectivity
on all simplices, so the boundary lifting test then applies to the map itself. -/
theorem rlp_simplexIsoTests : simplexIsoTests.rlp = isomorphisms SSet.{0} := by
  ext X Y p
  constructor
  · intro hp
    rw [simplexIsoTests] at hp
    have hm : Mono p := by
      rw [NatTrans.mono_iff_mono_app]
      intro n
      rw [mono_iff_injective]
      intro x y he
      obtain ⟨a, rfl⟩ := (@SSet.yonedaEquiv _ n.unop).surjective x
      obtain ⟨b, rfl⟩ := (@SSet.yonedaEquiv _ n.unop).surjective y
      have h : a ≫ p = b ≫ p := SSet.yonedaEquiv.injective he
      let g := coprod.desc (𝟙 (Δ[n.unop.len] : SSet.{0})) (𝟙 _)
      have := hp g (Or.inr ⟨n.unop.len⟩)
      have sq : CommSq (coprod.desc a b) g p (b ≫ p) := by
        constructor
        apply coprod.hom_ext <;> simp [g, h]
      have h₁ := coprod.inl ≫= sq.fac_left
      have h₂ := coprod.inr ≫= sq.fac_left
      simp only [g, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp,
        coprod.inl_desc, coprod.inr_desc] at h₁ h₂
      exact congrArg SSet.yonedaEquiv (h₁.symm.trans h₂)
    have h : (monomorphisms SSet.{0}).rlp p := by
      rw [SSet.rlp_monomorphisms]
      exact fun _ _ i hi ↦ hp i (Or.inl hi)
    have := h p (monomorphisms.infer_property _)
    have sq : CommSq (𝟙 X) p p (𝟙 Y) := ⟨by simp⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  · intro (hp : IsIso p) A B i _
    infer_instance

/-- The extra tests for injectivity still have finitely presentable domains. -/
lemma isFinitelyPresentable_simplexIsoTests {X Y : SSet.{0}} {i : X ⟶ Y} (hi : simplexIsoTests i) :
    IsFinitelyPresentable.{0} X := by
  rw [simplexIsoTests, sup_iff] at hi
  rcases hi with h | h
  · obtain ⟨n⟩ := h
    infer_instance
  · obtain ⟨n⟩ := h
    let P := isCardinalPresentable SSet.{0} Cardinal.aleph0.{0}
    have : P.IsClosedUnderBinaryCoproducts :=
      isClosedUnderColimitsOfShape_isCardinalPresentable _
        ((hasCardinalLT_aleph0_iff _).2 inferInstance)
    have h : P Δ[n] := (isCardinalPresentable_iff _ _).2 inferInstance
    exact (isCardinalPresentable_iff _ _).1 (P.prop_coprod _ _ h h)

/-! ### Projective tests from a specified degree -/

namespace SymmetricSequence

/-- Underlying pointed level of a module over a symmetric sequence monoid. -/
noncomputable abbrev moduleLevel (R : SymmetricSequence.{0}) [MonObj R] (n : ℕ) :
    Mod SymmetricSequence.{0} R ⥤ PointedSSet.{0} :=
  Mod.forget R ⋙ (DayFunctor.equiv FiniteBijection PointedSSet.{0}).functor ⋙
    (evaluation FiniteBijection PointedSSet.{0}).obj (FiniteBijection.mk n)

/-- Test the class `W` on the simplicial sets in all levels starting at `d`.
The cutoff `1` is the positive level test. -/
def levelsFrom (R : SymmetricSequence.{0}) [MonObj R] (d : ℕ) (W : MorphismProperty SSet.{0}) :
    MorphismProperty (Mod SymmetricSequence.{0} R) :=
  ⨅ n : Set.Ici d, W.inverseImage (moduleLevel R n.val ⋙ forgetBasepoint)

/-- The free cells over `R` starting at `d`. -/
def cellsFrom (R : SymmetricSequence.{0}) [MonObj R] (d : ℕ) (T : MorphismProperty SSet.{0}) :
    MorphismProperty (Mod SymmetricSequence.{0} R) :=
  ⨆ n : Set.Ici d, T.strictMap (addBasepoint ⋙ free n.val ⋙ freeMod R)

variable {R : SymmetricSequence.{0}} [MonObj R]

/-- Evaluation criterion for the level tests. -/
lemma levelsFrom_iff {d : ℕ} {W : MorphismProperty SSet.{0}}
    {X Y : Mod SymmetricSequence.{0} R} (f : X ⟶ Y) :
    levelsFrom R d W f ↔ ∀ n : ℕ, d ≤ n → W ((moduleLevel R n).map f).right := by
  simp only [levelsFrom, iInf_iff, Subtype.forall, Set.mem_Ici]
  rfl

instance (d : ℕ) (T : MorphismProperty SSet.{0}) [IsSmall.{0} T] :
    IsSmall.{0} (cellsFrom R d T) := by
  rw [cellsFrom]
  infer_instance

/-- Right lifting against free cells is detected in the specified levels. -/
lemma rlp_cellsFrom (R : SymmetricSequence.{0}) [MonObj R] (d : ℕ)
    (T : MorphismProperty SSet.{0}) :
    (cellsFrom R d T).rlp = levelsFrom R d T.rlp := by
  rw [cellsFrom, levelsFrom, rlp_iSup]
  refine iInf_congr fun n ↦ ?_
  exact (addBasepointForgetAdjunction.comp
    ((freeEvaluationAdjunction n.val).comp (freeModAdjunction R))).rlp_strictMap _

/-- Countable cell attachments suffice when the generating domains are finitely presentable.
This works for any symmetric sequence monoid, in particular all higher sphere monoids. -/
theorem isCardinalForSmallObjectArgument_cellsFrom
    (R : SymmetricSequence.{0}) [MonObj R] (d : ℕ) (T : MorphismProperty SSet.{0})
    [IsSmall.{0} T] (hT : ∀ ⦃A B⦄ (i : A ⟶ B), T i → IsFinitelyPresentable.{0} A) :
    IsCardinalForSmallObjectArgument (cellsFrom R d T) Cardinal.aleph0.{0} where
  preservesColimit {A B X Y} i hi f hf := by
    have : IsFinitelyPresentable.{0} A := by
      rw [cellsFrom, iSup_iff] at hi
      obtain ⟨n, @⟨U, V, j, hj⟩⟩ := hi
      let adj := addBasepointForgetAdjunction.comp
        ((freeEvaluationAdjunction n.val).comp (freeModAdjunction R))
      have := hT j hj
      have : (moduleLevel R n.val ⋙ forgetBasepoint).IsCardinalAccessible Cardinal.aleph0.{0} :=
        { preservesColimitOfShape J _ _ := by
            have := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{0}
            have := IsFiltered.isConnected J
            infer_instance }
      exact adj.isCardinalPresentable_leftAdjoint_obj _ U
    infer_instance

instance hasSmallObjectArgument_cellsFrom_simplexIsoTests (d : ℕ) :
    HasSmallObjectArgument.{0} (cellsFrom R d simplexIsoTests) :=
  have := isCardinalForSmallObjectArgument_cellsFrom R d simplexIsoTests
    (fun _ _ _ h ↦ isFinitelyPresentable_simplexIsoTests h)
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

instance hasSmallObjectArgument_cellsFrom_I (d : ℕ) :
    HasSmallObjectArgument.{0} (cellsFrom R d I.{0}) :=
  have := isCardinalForSmallObjectArgument_cellsFrom R d I.{0} (by
    rintro _ _ _ ⟨m⟩
    infer_instance)
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

instance hasSmallObjectArgument_cellsFrom_J (d : ℕ) :
    HasSmallObjectArgument.{0} (cellsFrom R d J.{0}) :=
  have := isCardinalForSmallObjectArgument_cellsFrom R d J.{0} (by
    intro X Y i hi
    rw [J, iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    infer_instance)
  ⟨.aleph0, inferInstance, inferInstance, inferInstance⟩

/-- The levels of a free module generated above degree `m` are initial in degree `m`.
In the shuffle coproduct every complementary block has size at most `m`. -/
noncomputable def isInitial_moduleLevel_free (R : SymmetricSequence.{0}) [MonObj R]
    (K : PointedSSet.{0}) {m n : ℕ} (h : m < n) :
    IsInitial ((moduleLevel R m).obj ((freeMod R).obj ((free n).obj K))) := by
  let G := (free n).obj K
  let M := FiniteBijection.mk m
  have hs (S : Finset (Fin m)) :
      IsInitial (R.functor.obj (FiniteBijection.mk S.card) ⊗
        G.functor.obj (FiniteBijection.mk Sᶜ.card)) := by
    have hc : Sᶜ.card < n := lt_of_le_of_lt (by simpa using Finset.card_le_univ Sᶜ) h
    exact IsInitial.isInitialObj (tensorLeft _) _ (isInitialFreeObj K hc.ne)
  let c := DayFunctor.shuffleCofan R G M
  have hc := DayFunctor.isColimitShuffleCofan R G M
  have : IsIso (c.inj ∅) :=
    Cofan.IsColimit.isIso_inj_of_isInitial hc ∅ (fun S _ ↦ hs S)
  let e := asIso (c.inj ∅)
  exact (hs ∅).ofIso e

/-- The left class generated by cells above a cutoff acts invertibly below the cutoff. -/
theorem isIso_moduleLevel_of_llp_levelsFrom_isomorphisms
    {d m : ℕ} (hm : m < d)
    {X Y : Mod SymmetricSequence.{0} R} {i : X ⟶ Y}
    (hi : (levelsFrom R d (isomorphisms SSet.{0})).llp i) :
    IsIso ((moduleLevel R m).map i) := by
  let W := (isomorphisms PointedSSet.{0}).inverseImage (moduleLevel R m)
  have : IsStableUnderCoproducts.{0} (isomorphisms PointedSSet.{0}) :=
    ⟨fun _ ↦ inferInstance⟩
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
    rw [cellsFrom, iSup_iff] at hg
    obtain ⟨n, @⟨U, V, f, _⟩⟩ := hg
    have hn := lt_of_lt_of_le hm n.property
    exact isIso_of_isInitial (isInitial_moduleLevel_free R (addBasepoint.obj U) hn)
      (isInitial_moduleLevel_free R (addBasepoint.obj V) hn) _
  rw [rlp_cellsFrom, rlp_simplexIsoTests] at h
  exact h i hi

/-! ### Complementary degree ranges -/

/-- A map invertible below the cutoff lifts against any map invertible at and above
the cutoff. Levelwise lifts are unique, so respect the symmetric group actions and
structure maps, since the latter never decrease the degree. -/
theorem hasLiftingProperty_of_complementary_levels
    {d : ℕ} {A B X Y : Mod SymmetricSequence.{0} R} {i : A ⟶ B} {p : X ⟶ Y}
    (hi : ∀ n : ℕ, n < d → IsIso ((moduleLevel R n).map i))
    (hp : ∀ n : ℕ, d ≤ n → IsIso ((moduleLevel R n).map p)) :
    HasLiftingProperty i p := by
  refine ⟨fun {a b} sq ↦ ?_⟩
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
        rw [← cancel_epi (i.hom.natTrans.app m),
          ← i.hom.natTrans.naturality_assoc, ha, ← Category.assoc, ha, NatTrans.naturality]
      · have : IsIso (p.hom.natTrans.app n) := hp _ (by rwa [← FiniteBijection.eq_of_hom f])
        rw [← cancel_mono (p.hom.natTrans.app n), Category.assoc, hb,
          Category.assoc, p.hom.natTrans.naturality, ← Category.assoc, hb, NatTrans.naturality] }⟩
  have hg (r t : FiniteBijection) : B.dayStructureMap r t ≫ l (r ⊗ t) =
      R.functor.obj r ◁ l t ≫ X.dayStructureMap r t := by
    rcases lt_or_ge t.len d with h | h
    · have : IsIso (i.hom.natTrans.app t) := hi _ h
      rw [← cancel_epi (R.functor.obj r ◁ i.hom.natTrans.app t),
        ← Mod.dayStructureMap_hom_assoc, ha, Mod.dayStructureMap_hom,
        ← whiskerLeft_comp_assoc, ha]
    · have : IsIso (p.hom.natTrans.app (r ⊗ t)) := hp _ (h.trans (Nat.le_add_left _ _))
      rw [← cancel_mono (p.hom.natTrans.app (r ⊗ t)), Category.assoc, hb,
        Mod.dayStructureMap_hom, Category.assoc, Mod.dayStructureMap_hom,
        ← whiskerLeft_comp_assoc, hb]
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
    · intro A B p hp
      exact hi p ((levelsFrom_iff _).2 fun n _ ↦ (levelsFrom_iff _).1 hp n (Nat.zero_le n))
    · intro n hn
      apply isIso_moduleLevel_of_llp_levelsFrom_isomorphisms hn
      intro A B p hp
      apply hi
      rw [levelsFrom_iff]
      intro m hm
      have : IsIso ((moduleLevel R m).map p).right := (levelsFrom_iff _).1 hp m hm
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
      · have : IsIso ((moduleLevel R n).map D.p).right := (levelsFrom_iff _).1 D.hp n h
        rw [← T.rlp.cancel_right_of_respectsIso _ ((moduleLevel R n).map D.p).right,
          ← Under.comp_right, ← Functor.map_comp, D.fac]
        exact (levelsFrom_iff _).1 hp n h
    have := hi D.i hu
    have := hasLiftingProperty_of_complementary_levels (p := D.p) hlow
      (fun n h ↦ (isIso_iff_of_reflects_iso _ forgetBasepoint).1
        ((levelsFrom_iff _).1 D.hp n h))
    rw [← D.fac]
    infer_instance

/-! ### Level and positive level factorizations -/

instance hasFunctorialFactorization_levelsFrom_rlp_monomorphisms (d : ℕ) :
    HasFunctorialFactorization (levelsFrom R d (monomorphisms SSet.{0}).rlp).llp
      (levelsFrom R d (monomorphisms SSet.{0}).rlp) := by
  rw [SSet.rlp_monomorphisms, ← rlp_cellsFrom]
  infer_instance

instance hasFunctorialFactorization_levelsFrom_fibrations (d : ℕ) :
    HasFunctorialFactorization (levelsFrom R d (fibrations SSet.{0})).llp
      (levelsFrom R d (fibrations SSet.{0})) := by
  rw [fibrations_eq, ← rlp_cellsFrom]
  infer_instance

instance isWeakFactorizationSystem_levelsFrom_rlp_monomorphisms (d : ℕ) :
    IsWeakFactorizationSystem (levelsFrom R d (monomorphisms SSet.{0}).rlp).llp
      (levelsFrom R d (monomorphisms SSet.{0}).rlp) where
  rlp := by rw [← rlp_cellsFrom, rlp_llp_rlp]
  llp := rfl

instance isWeakFactorizationSystem_levelsFrom_fibrations (d : ℕ) :
    IsWeakFactorizationSystem (levelsFrom R d (fibrations SSet.{0})).llp
      (levelsFrom R d (fibrations SSet.{0})) where
  rlp := by rw [fibrations_eq, ← rlp_cellsFrom, rlp_llp_rlp]
  llp := rfl

/-- At the ordinary sphere monoid, cutoff zero recovers the existing test on all levels. -/
lemma levelsFrom_sphere_zero (W : MorphismProperty SSet.{0}) :
    levelsFrom sphere 0 W = SymmetricSpectrum.levelwise W := by
  ext X Y i
  rw [levelsFrom_iff, SymmetricSpectrum.levelwise_iff]
  exact ⟨fun h n ↦ h n (Nat.zero_le n), fun h n _ ↦ h n⟩

/-- Positive projective cofibrations of symmetric spectra are exactly ordinary projective
cofibrations that are isomorphisms in degree zero. -/
theorem positive_projectiveCofibrations_iff {X Y : SymmetricSpectrum} (i : X ⟶ Y) :
    (levelsFrom sphere 1 (monomorphisms SSet.{0}).rlp).llp i ↔
      SymmetricSpectrum.projectiveCofibrations i ∧
        IsIso ((SymmetricSpectrum.evaluation 0).map i) := by
  rw [llp_levelsFrom_rlp_iff, levelsFrom_sphere_zero, SymmetricSpectrum.projectiveCofibrations_iff]
  refine and_congr ?_ ?_
  · have h : SymmetricSpectrum.levelwise (monomorphisms SSet.{0}).rlp =
        SymmetricSpectrum.levelTrivialFibrations := by
      ext A B p
      rw [SymmetricSpectrum.levelwise_iff, SymmetricSpectrum.levelTrivialFibrations_iff]
    rw [h]
  · refine ⟨fun h ↦ h 0 (Nat.zero_lt_one), fun h n hn ↦ ?_⟩
    obtain rfl := Nat.lt_one_iff.mp hn
    exact h

/-- The positive class is strictly smaller. In degree zero the map from the initial spectrum
to the sphere, presented as `F₀ S⁰`, misses the non-basepoint vertex. -/
theorem positive_projectiveCofibrations_lt_projectiveCofibrations :
    (levelsFrom sphere 1 (monomorphisms SSet.{0}).rlp).llp <
      SymmetricSpectrum.projectiveCofibrations := by
  refine lt_of_le_not_ge (fun _ _ i hi ↦ ((positive_projectiveCofibrations_iff i).1 hi).1) ?_
  intro h
  let X := (SymmetricSpectrum.free 0).obj (𝟙_ PointedSSet.{0})
  have hi := (positive_projectiveCofibrations_iff (initial.to X)).1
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

end SymmetricSequence

end TauCeti
