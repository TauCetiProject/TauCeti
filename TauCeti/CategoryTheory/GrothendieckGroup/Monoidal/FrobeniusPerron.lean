/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.AdditiveFunction
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Basis
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Functor
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Subobject
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Exact
public import TauCeti.CategoryTheory.Linear.Finite.Basic
public import TauCeti.CategoryTheory.Monoidal.Functor.QuasiTensor
public import TauCeti.CategoryTheory.Monoidal.Rigid.MixedDualFunctor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Rigid.Projective
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
public import TauCeti.CategoryTheory.Simple.Rigid
public import TauCeti.CategoryTheory.Simple.Classes
public import TauCeti.RingTheory.BasedRing.Basic

/-!
# Frobenius--Perron dimension in finite tensor categories

This file constructs the integral simple-class basis of the ordinary Grothendieck ring of a
finite tensor category. Its coordinates are Jordan--Hölder multiplicities. Exact tensoring gives
nonnegative structure constants, and rigidity makes the resulting positive ring transitive, so
its unique nonnegative real character defines Frobenius--Perron dimension.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Sections 3.3 and 4.5.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ExactStructure

universe u v w u' v' w'

variable {C : Type u} [Category.{v} C] [Abelian C] [EssentiallySmall.{w} C]

private abbrev simpleClassObjects (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :=
  fun S : SimpleClasses C => S.repr

/-- The composition series of a finite-length object, regarded as a finite flag whose factors are
the chosen representatives of the simple isomorphism classes. -/
private noncomputable def simpleClassFlag (X : C) [IsNoetherianObject X] [IsArtinianObject X] :
    FiniteFlag (abelian C) (ObjectProperty.ofObj (simpleClassObjects C)).isoClosure X
      (exists_compositionSeries_of_isNoetherianObject_isArtinianObject X).choose.length := by
  let s := (exists_compositionSeries_of_isNoetherianObject_isArtinianObject X).choose
  have hs := (exists_compositionSeries_of_isNoetherianObject_isArtinianObject X).choose_spec
  have hmono : Monotone s := Fin.monotone_iff_le_succ.2 fun i => (s.step i).le
  have hstep (i : Fin s.length) : s i.castSucc ≤ s i.succ := (s.step i).le
  let D : Fin (s.length + 1) ⥤ MonoOver X :=
    { obj i := MonoOver.mk (s i).arrow
      map f := MonoOver.homMk (Subobject.ofLE _ _ (hmono (leOfHom f)))
        (Subobject.ofLE_arrow _) }
  have hD (i : Fin s.length) :
      (⟨D⟩ : Filtration X (Fin (s.length + 1))).flagStep i =
        Subobject.ofLE _ _ (hstep i) :=
    Filtration.flagStep_mk D i
  refine
    { filtration := ⟨D⟩
      bottom := ?_
      top := ?_
      piece i := cokernel (Subobject.ofLE _ _ (hstep i))
      π i := cokernel.π _
      zero i := ?_
      conflation i := ?_
      factor i := ?_ }
  · exact (isZero_zero C).of_iso ((Subobject.isoOfEq _ _ hs.1).trans Subobject.botCoeIsoZero)
  · exact (Subobject.isIso_arrow_iff_eq_top _).2 hs.2
  · simp_rw [hD]
    exact cokernel.condition _
  · let f := Subobject.ofLE _ _ (hstep i)
    simp_rw [hD]
    exact (abelian_conflation _).2
      { exact := ShortComplex.exact_cokernel f
        mono_f := inferInstanceAs (Mono f)
        epi_g := inferInstanceAs (Epi (cokernel.π f)) }
  · rw [ObjectProperty.prop_isoClosure_iff]
    let Y := cokernel (Subobject.ofLE _ _ (hstep i))
    refine ⟨(SimpleClasses.classOf Y).repr, ?_, ?_⟩
    · exact (ObjectProperty.ofObj_iff _ _).2 ⟨SimpleClasses.classOf Y, rfl⟩
    · exact ⟨(SimpleClasses.classOfReprIso Y).symm⟩

omit [EssentiallySmall.{w} C] in
/-- Every object of a finite linear category has a finite flag by the chosen representatives of
its simple isomorphism classes. -/
theorem IsFiniteLinear.hasFiniteFlag_simpleClasses {k : Type*} [Field k] [Linear k C]
    (hC : IsFiniteLinear k C) (X : C) :
    (abelian C).hasFiniteFlag
      (ObjectProperty.ofObj (fun S : SimpleClasses C => S.repr)).isoClosure X := by
  let _ := hC.isNoetherianObject X
  let _ := hC.isArtinianObject X
  exact (prop_hasFiniteFlag_iff _ _ _).2 ⟨_, ⟨simpleClassFlag X⟩⟩

private abbrev zeroOrSimple (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    ObjectProperty C := fun X => IsZero X ∨ Simple X

private instance : (zeroOrSimple C).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := by
    rcases hY with hY | hY
    · exact Or.inl (hY.of_mono f)
    · let _ := hY
      by_cases hX : IsZero X
      · exact Or.inl hX
      · have hf : f ≠ 0 := fun hf => hX (IsZero.of_mono_eq_zero f hf)
        have := isIso_of_mono_of_ne_zero hf
        exact Or.inr (Simple.of_iso (asIso f))

private instance : (zeroOrSimple C).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    rcases hX with hX | hX
    · exact Or.inl (hX.of_epi f)
    · let _ := hX
      by_cases hY : IsZero Y
      · exact Or.inl hY
      · have hf : f ≠ 0 := fun hf => hY (IsZero.of_epi_eq_zero f hf)
        have := isIso_of_epi_of_ne_zero hf
        exact Or.inr (Simple.of_iso (asIso f).symm)

private noncomputable def simpleIndicator (S : SimpleClasses C) (X : C) : ℤ :=
  by classical exact if Nonempty (X ≅ S.repr) then 1 else 0

omit [EssentiallySmall.{w} C] in
private theorem simpleIndicator_eq_zero_of_isZero (S : SimpleClasses C) {X : C}
    (hX : IsZero X) : simpleIndicator S X = 0 := by
  classical
  simp only [simpleIndicator, ite_eq_right_iff]
  intro ⟨e⟩
  exact (Simple.not_isZero S.repr (hX.of_iso e.symm)).elim

omit [EssentiallySmall.{w} C] in
private theorem simpleIndicator_congr (S : SimpleClasses C) {X Y : C} (e : X ≅ Y) :
    simpleIndicator S X = simpleIndicator S Y := by
  classical
  simp only [simpleIndicator]
  apply if_congr
  · exact ⟨Nonempty.map fun i => e.symm ≪≫ i, Nonempty.map fun i => e ≪≫ i⟩
  · rfl
  · rfl

omit [EssentiallySmall.{w} C] in
private theorem additive_of_middle_zero_or_simple {G : Type*} [AddMonoid G] (v : C → G)
    (hzero : ∀ X, IsZero X → v X = 0)
    (hiso : ∀ {X Y : C}, (X ≅ Y) → v X = v Y)
    {T : ShortComplex C} (hT : T.ShortExact) (h : IsZero T.X₂ ∨ Simple T.X₂) :
    v T.X₂ = v T.X₁ + v T.X₃ := by
  have := hT.mono_f
  have := hT.epi_g
  rcases h with hz | hs
  · have ha := IsZero.of_mono_eq_zero T.f (hz.eq_of_tgt _ _)
    have hb := IsZero.of_epi_eq_zero T.g (hz.eq_of_src _ _)
    rw [hzero _ hz, hzero _ ha, hzero _ hb, add_zero]
  · by_cases ha : IsZero T.X₁
    · have : IsIso T.g := hT.isIso_g_iff.mpr ha
      rw [hiso (asIso T.g), hzero _ ha, zero_add]
    · have hf : T.f ≠ 0 := fun he => ha (IsZero.of_mono_eq_zero T.f he)
      have : IsIso T.f := (Simple.mono_isIso_iff_nonzero T.f).mpr hf
      rw [← hiso (asIso T.f), hzero _ (hT.isIso_f_iff.mp ‹IsIso T.f›), add_zero]

omit [EssentiallySmall.{w} C] in
private theorem simpleIndicator_isAdditiveOn (S : SimpleClasses C) :
    (zeroOrSimple C).IsAdditiveOn (simpleIndicator S) := by
  rw [ObjectProperty.isAdditiveOn_iff]
  exact fun _ hT _ h₂ _ => additive_of_middle_zero_or_simple _
    (fun _ => simpleIndicator_eq_zero_of_isZero S) (simpleIndicator_congr S) hT h₂

omit [EssentiallySmall.{w} C] in
private theorem simpleClasses_le_zeroOrSimple :
    (ObjectProperty.ofObj (fun S : SimpleClasses C => S.repr)).isoClosure ≤ zeroOrSimple C := by
  intro Y hY
  rw [ObjectProperty.prop_isoClosure_iff] at hY
  obtain ⟨Z, hZ, ⟨e⟩⟩ := hY
  obtain ⟨S, hS⟩ := (ObjectProperty.ofObj_iff _ _).1 hZ
  let _ : Simple Z := hS ▸ inferInstanceAs (Simple S.repr)
  exact Or.inr (Simple.of_iso e)

omit [EssentiallySmall.{w} C] in
private theorem IsFiniteLinear.hasFiniteFlag_zeroOrSimple {k : Type*} [Field k] [Linear k C]
    (hC : IsFiniteLinear k C) (X : C) : (abelian C).hasFiniteFlag (zeroOrSimple C) X := by
  refine (ExactStructure.hasFiniteFlag_monotone (abelian C)) ?_ X
    (hC.hasFiniteFlag_simpleClasses X)
  exact simpleClasses_le_zeroOrSimple

namespace AbelianK0

variable {k : Type*} [Field k] [Linear k C]
/-- Classical decidable equality of simple classes, used to index the simple-class basis. -/
local instance : DecidableEq (SimpleClasses C) := Classical.decEq _

private noncomputable def simpleCoordinateFunction (S : SimpleClasses C) : C → ℤ :=
  (simpleIndicator_isAdditiveOn S).exists_isAdditiveOn_hasFiniteFlag.choose

omit [EssentiallySmall.{w} C] in
private theorem simpleCoordinateFunction_isAdditiveOn (S : SimpleClasses C) :
    ((abelian C).hasFiniteFlag (zeroOrSimple C)).IsAdditiveOn (simpleCoordinateFunction S) :=
  (simpleIndicator_isAdditiveOn S).exists_isAdditiveOn_hasFiniteFlag.choose_spec.1

omit [EssentiallySmall.{w} C] in
private theorem simpleCoordinateFunction_eq_indicator (S : SimpleClasses C) {X : C}
    (hX : zeroOrSimple C X) : simpleCoordinateFunction S X = simpleIndicator S X :=
  (simpleIndicator_isAdditiveOn S).exists_isAdditiveOn_hasFiniteFlag.choose_spec.2.1 X hX

/-- The Jordan--Hölder coordinate of a simple class on the ordinary Grothendieck group. -/
noncomputable def simpleCoordinate (hC : IsFiniteLinear k C) (S : SimpleClasses C) :
    AbelianK0 C →+ ℤ :=
  lift
    { obj := simpleCoordinateFunction S
      map_shortExact := fun {T} hT => (simpleCoordinateFunction_isAdditiveOn S).map_shortExact hT
        (hC.hasFiniteFlag_zeroOrSimple T.X₁) (hC.hasFiniteFlag_zeroOrSimple T.X₂)
        (hC.hasFiniteFlag_zeroOrSimple T.X₃) }

theorem simpleCoordinate_of_repr (hC : IsFiniteLinear k C) (S T : SimpleClasses C) :
    simpleCoordinate hC S (of T.repr) = if T = S then 1 else 0 := by
  classical
  rw [simpleCoordinate, lift_of]
  change simpleCoordinateFunction S T.repr = _
  rw [simpleCoordinateFunction_eq_indicator]
  · simp only [simpleIndicator, SimpleClasses.eq_iff_nonempty_iso]
  · exact Or.inr inferInstance

/-- The simple coordinate of an object class is its Jordan--Hölder multiplicity. The explicit
finite-length instances are supplied by `hC` at every finite-category call site. -/
@[simp]
theorem simpleCoordinate_of (hC : IsFiniteLinear k C) (S : SimpleClasses C) (X : C)
    [IsNoetherianObject X] [IsArtinianObject X] :
    simpleCoordinate hC S (of X) = (jordanHolderMultiplicity X S.repr : ℤ) := by
  classical
  let s := (exists_compositionSeries_of_isNoetherianObject_isArtinianObject X).choose
  have hs := (exists_compositionSeries_of_isNoetherianObject_isArtinianObject X).choose_spec
  let F := (simpleClassFlag X).ofLE simpleClasses_le_zeroOrSimple
  have hu :=
    (simpleIndicator_isAdditiveOn S).exists_isAdditiveOn_hasFiniteFlag.choose_spec.2.2
      F
  change simpleCoordinateFunction S X = _ at hu
  rw [simpleCoordinate, lift_of]
  change simpleCoordinateFunction S X = _
  rw [hu]
  rw [← Subobject.compositionMultiplicity_eq_jordanHolderMultiplicity s hs.1 hs.2 S.repr]
  rw [Subobject.compositionMultiplicity_eq_sum_ite]
  simp only [F, FiniteFlag.piece_ofLE, simpleClassFlag, simpleIndicator,
    Subobject.isCompositionFactorAt_iff]
  exact_mod_cast rfl

/-- The classes of the chosen representatives of simple objects are linearly independent in
ordinary abelian `K₀`. -/
theorem linearIndependent_simpleClasses (hC : IsFiniteLinear k C) :
    LinearIndependent ℤ (fun S : SimpleClasses C => (of S.repr : AbelianK0 C)) := by
  apply LinearIndependent.of_pairwise_dual_eq_zero_one _
    (fun S => (simpleCoordinate hC S).toIntLinearMap)
  · intro S T hST
    change simpleCoordinate hC S (of T.repr) = 0
    rw [simpleCoordinate_of_repr]
    simp only [ite_eq_right_iff]
    exact fun h => (hST h.symm).elim
  · intro S
    change simpleCoordinate hC S (of S.repr) = 1
    rw [simpleCoordinate_of_repr]
    simp

private theorem span_simpleClasses_eq_top (hC : IsFiniteLinear k C) :
    Submodule.span ℤ (Set.range fun S : SimpleClasses C => (of S.repr : AbelianK0 C)) = ⊤ := by
  let a : ExactK0.AdditiveInvariant (abelian C) (AbelianK0 C) :=
    ⟨of, fun _ hT => of_shortExact ((abelian_conflation _).mp hT)⟩
  have hof (X : C) : (of X : AbelianK0 C) ∈
      Submodule.span ℤ (Set.range fun S : SimpleClasses C => (of S.repr : AbelianK0 C)) := by
    let hX := hC.hasFiniteFlag_simpleClasses X
    change a.obj X ∈ _
    rw [hX.obj_eq_linearCombination a]
    refine Submodule.linearCombination_mem _ ?_ _
    exact fun S => Submodule.subset_span ⟨S, rfl⟩
  apply top_unique
  intro x hx
  clear hx
  induction x using AbelianK0.induction_on with
  | zero => exact Submodule.zero_mem _
  | of X => exact hof X
  | add _ _ ha hb => exact Submodule.add_mem _ ha hb
  | neg _ ha => exact Submodule.neg_mem _ ha

/-- The integral simple-class basis of the ordinary Grothendieck group of a finite linear
category. -/
noncomputable def simpleClassBasis (hC : IsFiniteLinear k C) :
    Module.Basis (SimpleClasses C) ℤ (AbelianK0 C) :=
  Module.Basis.mk (linearIndependent_simpleClasses hC) (span_simpleClasses_eq_top hC).ge

@[simp]
theorem simpleClassBasis_apply (hC : IsFiniteLinear k C) (S : SimpleClasses C) :
    simpleClassBasis hC S = of S.repr :=
  Module.Basis.mk_apply _ _ S

/-- Coordinates in the simple-class basis are the corresponding additive simple coordinates. -/
@[simp]
theorem simpleClassBasis_repr_apply (hC : IsFiniteLinear k C) (x : AbelianK0 C)
    (S : SimpleClasses C) :
    (simpleClassBasis hC).repr x S = simpleCoordinate hC S x := by
  refine (simpleClassBasis hC).repr_apply_eq
    (fun x S => simpleCoordinate hC S x) (fun x y => funext fun S => map_add _ x y)
    (fun c x => funext fun S => map_zsmul _ c x) (fun T => funext fun S => ?_) x S
  rw [simpleClassBasis_apply, Finsupp.single_apply, simpleCoordinate_of_repr]
  exact if_congr eq_comm rfl rfl

/-- The coordinate of an object class in the simple-class basis is its Jordan--Hölder
multiplicity. -/
theorem simpleClassBasis_repr_of (hC : IsFiniteLinear k C) (X : C) (S : SimpleClasses C)
    [IsNoetherianObject X] [IsArtinianObject X] :
    (simpleClassBasis hC).repr (of X) S = (jordanHolderMultiplicity X S.repr : ℤ) := by
  rw [simpleClassBasis_repr_apply, simpleCoordinate_of]

/-- Reading a short exact sequence in the opposite category backwards defines the canonical
map from its ordinary Grothendieck group. -/
private noncomputable def unopInvariant : AdditiveInvariant Cᵒᵖ (AbelianK0 C) where
  obj X := of X.unop
  map_shortExact {S} hS := by
    simpa only [ShortComplex.unop_X₁, ShortComplex.unop_X₂, ShortComplex.unop_X₃,
      add_comm] using of_shortExact hS.unop

/-- The canonical additive map from the ordinary Grothendieck group of the opposite category. -/
private noncomputable def unopMap : AbelianK0 Cᵒᵖ →+ AbelianK0 C :=
  lift (unopInvariant (C := C))

private theorem unopMap_of (X : Cᵒᵖ) : unopMap (C := C) (of X) = of X.unop :=
  lift_of (unopInvariant (C := C)) X

end AbelianK0

section Monoidal

variable {k : Type*} [Field k] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

attribute [local instance] Abelian.hasFiniteBiproducts

local instance abelianIsMonoidal : (abelian C).IsMonoidal :=
  ⟨fun X => isConflationExact_abelian (tensorLeft X),
    fun X => isConflationExact_abelian (tensorRight X)⟩

/-- The ring structure on the exact `K₀` of the abelian exact structure, from the exact tensor
product. -/
noncomputable local instance exactK0Ring : Ring (ExactK0 (abelian C)) :=
  ExactK0.instRing

namespace AbelianK0

/-- Multiplication on ordinary abelian `K₀`, transported from its native exact `K₀`. -/
noncomputable instance instMul : Mul (AbelianK0 C) where
  mul x y := (toExactK0 C).symm (toExactK0 C x * toExactK0 C y)

/-- The tensor-unit class in ordinary abelian `K₀`, transported from its native exact `K₀`. -/
noncomputable instance instOne : One (AbelianK0 C) where
  one := (toExactK0 C).symm 1

@[simp]
theorem toExactK0_mul (x y : AbelianK0 C) :
    toExactK0 C (x * y) = toExactK0 C x * toExactK0 C y := by
  change toExactK0 C ((toExactK0 C).symm _) = _
  rw [AddEquiv.apply_symm_apply]

omit [MonoidalPreadditive C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)] in
@[simp]
theorem toExactK0_one : toExactK0 C (1 : AbelianK0 C) = 1 := by
  change toExactK0 C ((toExactK0 C).symm 1) = 1
  rw [AddEquiv.apply_symm_apply]

/-- The ordinary abelian Grothendieck group carries the native exact tensor-ring structure. -/
noncomputable instance instRing : Ring (AbelianK0 C) where
  __ := instAddCommGroupAbelianK0 C
  __ := instMul
  __ := instOne
  left_distrib x y z := by apply (toExactK0 C).injective; simp [left_distrib]
  right_distrib x y z := by apply (toExactK0 C).injective; simp [right_distrib]
  zero_mul x := by apply (toExactK0 C).injective; simp
  mul_zero x := by apply (toExactK0 C).injective; simp
  mul_assoc x y z := by apply (toExactK0 C).injective; simp [mul_assoc]
  one_mul x := by apply (toExactK0 C).injective; simp
  mul_one x := by apply (toExactK0 C).injective; simp

@[simp]
theorem of_mul_of (X Y : C) : (of X : AbelianK0 C) * of Y = of (X ⊗ Y) :=
  (toExactK0 C).injective (by simp [ExactK0.of_mul_of])

private abbrev rightDualToOp [RigidCategory C] : C ⥤ Cᵒᵖ :=
  rightDualFunctor C ⋙ (CategoryTheory.MonoidalOpposite.unmopEquiv Cᵒᵖ).functor

private instance rightDualToOp_additive [RigidCategory C] :
    (rightDualToOp (C := C)).Additive where
  map_add := by
    intro X Y f g
    simp only [rightDualToOp, Functor.comp_map, rightDualFunctor_map,
      rightAdjointMate_add]
    rfl

/-- Right duality on ordinary abelian `K₀`; unlike split `K₀`, this construction uses exactness
of the contravariant dual equivalence. -/
noncomputable def dual [RigidCategory C] : AbelianK0 C →+ AbelianK0 C :=
  (unopMap (C := C)).comp (map (rightDualToOp (C := C)))

/-- The ordinary Grothendieck class of a right dual is the dual of the original class. -/
@[simp]
theorem dual_of [RigidCategory C] (X : C) : dual (of X : AbelianK0 C) = of Xᘁ := by
  rw [dual, AddMonoidHom.comp_apply, map_of, unopMap_of]
  change (of Xᘁ : AbelianK0 C) = of Xᘁ
  rfl

/-- Right duality reverses multiplication on ordinary abelian `K₀`. -/
@[simp]
theorem dual_mul [RigidCategory C] (x y : AbelianK0 C) :
    dual (x * y) = dual y * dual x := by
  let m := (AddMonoidHom.mul : AbelianK0 C →+ AbelianK0 C →+ AbelianK0 C)
  suffices h : m.compr₂ dual = (m.flip.compl₂ dual).comp dual by
    simpa only [m, AddMonoidHom.compr₂_apply, AddMonoidHom.mul_apply,
      AddMonoidHom.comp_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.flip_apply] using
      DFunLike.congr_fun (DFunLike.congr_fun h x) y
  refine hom_ext fun X => hom_ext fun Y => ?_
  simp only [m, AddMonoidHom.compr₂_apply, AddMonoidHom.mul_apply,
    AddMonoidHom.comp_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.flip_apply]
  rw [of_mul_of, dual_of, dual_of, dual_of, of_mul_of]
  exact of_congr (rightDualTensorIso X Y)

/-- The structure constants of the simple-class basis are Jordan--Hölder multiplicities. -/
theorem simpleClassBasis_repr_mul (hC : IsFiniteLinear k C) (S T U : SimpleClasses C)
    [IsNoetherianObject (S.repr ⊗ T.repr)] [IsArtinianObject (S.repr ⊗ T.repr)] :
    (simpleClassBasis hC).repr (simpleClassBasis hC S * simpleClassBasis hC T) U =
      (jordanHolderMultiplicity (S.repr ⊗ T.repr) U.repr : ℤ) := by
  rw [simpleClassBasis_apply, simpleClassBasis_apply, of_mul_of,
    simpleClassBasis_repr_of]

/-- Tensor-product structure constants in the simple-class basis are nonnegative. -/
theorem simpleClassBasis_repr_mul_nonneg (hC : IsFiniteLinear k C) (S T U : SimpleClasses C) :
    0 ≤ (simpleClassBasis hC).repr
      (simpleClassBasis hC S * simpleClassBasis hC T) U := by
  let _ := hC.isNoetherianObject (S.repr ⊗ T.repr)
  let _ := hC.isArtinianObject (S.repr ⊗ T.repr)
  rw [simpleClassBasis_repr_mul]
  exact Int.natCast_nonneg _

private theorem simpleClassBasis_repr_of_epi_simple_pos (hC : IsFiniteLinear k C)
    (U : SimpleClasses C) {X : C} (f : X ⟶ U.repr) [Epi f] :
    0 < (simpleClassBasis hC).repr (of X) U := by
  let _ := hC.isNoetherianObject (kernel f)
  let _ := hC.isArtinianObject (kernel f)
  have hk : 0 ≤ (simpleClassBasis hC).repr (of (kernel f)) U := by
    rw [simpleClassBasis_repr_of]
    exact Int.natCast_nonneg _
  have heq := congrArg (fun x => (simpleClassBasis hC).repr x U)
    (of_eq_of_kernel_add f)
  rw [map_add, add_apply, ← simpleClassBasis_apply hC U, Module.Basis.repr_self,
    Finsupp.single_eq_same] at heq
  omega

private theorem simpleClassBasis_repr_of_simple_mono_pos (hC : IsFiniteLinear k C)
    (U : SimpleClasses C) {X : C} (f : U.repr ⟶ X) [Mono f] :
    0 < (simpleClassBasis hC).repr (of X) U := by
  let _ := hC.isNoetherianObject (cokernel f)
  let _ := hC.isArtinianObject (cokernel f)
  have hk : 0 ≤ (simpleClassBasis hC).repr (of (cokernel f)) U := by
    rw [simpleClassBasis_repr_of]
    exact Int.natCast_nonneg _
  have heq := congrArg (fun x => (simpleClassBasis hC).repr x U)
    (of_eq_add_of_cokernel f)
  rw [map_add, add_apply, ← simpleClassBasis_apply hC U, Module.Basis.repr_self,
    Finsupp.single_eq_same] at heq
  omega

omit [EssentiallySmall.{w} C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)] in
private theorem epi_left_tensor_pair_of_simple [RigidCategory C] [Simple (𝟙_ C)]
    (X Z : C) [Simple X] :
    ∃ f : X ⊗ ((ᘁX) ⊗ Z) ⟶ Z, Epi f := by
  have hX : ¬ IsZero (ᘁX) := fun h => Simple.not_isZero X (isZero_right_of_isZero_left h)
  have : Epi (ε_ (ᘁX) X) := epi_of_ne_zero_to_simple (evaluation_ne_zero hX)
  have : Epi (ε_ (ᘁX) X ▷ Z) := Functor.map_epi (tensorRight Z) (ε_ (ᘁX) X)
  exact ⟨(α_ X (ᘁX) Z).inv ≫ (ε_ (ᘁX) X ▷ Z) ≫ (λ_ Z).hom, inferInstance⟩

omit [EssentiallySmall.{w} C]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)] in
private theorem mono_right_tensor_pair_of_simple [RigidCategory C] [Simple (𝟙_ C)]
    (X Z : C) [Simple X] :
    ∃ f : Z ⟶ (Z ⊗ (ᘁX)) ⊗ X, Mono f := by
  have hX : ¬ IsZero (ᘁX) := fun h => Simple.not_isZero X (isZero_right_of_isZero_left h)
  have : Mono (η_ (ᘁX) X) := mono_of_ne_zero_from_simple (coevaluation_ne_zero hX)
  have : Mono (Z ◁ η_ (ᘁX) X) := Functor.map_mono (tensorLeft Z) (η_ (ᘁX) X)
  exact ⟨(ρ_ Z).inv ≫ (Z ◁ η_ (ᘁX) X) ≫ (α_ Z (ᘁX) X).inv, inferInstance⟩

/-- Left transitivity: every simple class occurs in `S` times some simple class. -/
theorem sum_simpleClassBasis_repr_mul_pos [RigidCategory C] [Simple (𝟙_ C)]
    [Fintype (SimpleClasses C)]
    (hC : IsFiniteLinear k C)
    (S U : SimpleClasses C) :
    0 < ∑ T, (simpleClassBasis hC).repr
      (simpleClassBasis hC S * simpleClassBasis hC T) U := by
  classical
  obtain ⟨f, hf⟩ := epi_left_tensor_pair_of_simple S.repr U.repr
  have hpos := simpleClassBasis_repr_of_epi_simple_pos hC U f
  refine Finset.sum_pos'
    (fun T _ => simpleClassBasis_repr_mul_nonneg hC S T U) ?_
  by_contra! hc
  have hz (T : SimpleClasses C) :
      (simpleClassBasis hC).repr
        (simpleClassBasis hC S * simpleClassBasis hC T) U = 0 :=
    (hc T (Finset.mem_univ T)).antisymm
      (simpleClassBasis_repr_mul_nonneg hC S T U)
  refine hpos.ne' ?_
  have h := (simpleClassBasis hC).repr_apply_eq_sum (simpleClassBasis hC)
    (LinearMap.mulLeft ℤ (simpleClassBasis hC S))
    (of ((ᘁS.repr) ⊗ U.repr)) U
  simp only [LinearMap.mulLeft_apply, hz, mul_zero, Finset.sum_const_zero] at h
  simpa only [simpleClassBasis_apply, of_mul_of] using h

/-- Right transitivity: every simple class occurs in some simple class times `S`. -/
theorem sum_simpleClassBasis_repr_mul_left_pos [RigidCategory C] [Simple (𝟙_ C)]
    [Fintype (SimpleClasses C)]
    (hC : IsFiniteLinear k C)
    (S U : SimpleClasses C) :
    0 < ∑ T, (simpleClassBasis hC).repr
      (simpleClassBasis hC T * simpleClassBasis hC S) U := by
  classical
  obtain ⟨f, hf⟩ := mono_right_tensor_pair_of_simple S.repr U.repr
  have hpos := simpleClassBasis_repr_of_simple_mono_pos hC U f
  refine Finset.sum_pos'
    (fun T _ => simpleClassBasis_repr_mul_nonneg hC T S U) ?_
  by_contra! hc
  have hz (T : SimpleClasses C) :
      (simpleClassBasis hC).repr
        (simpleClassBasis hC T * simpleClassBasis hC S) U = 0 :=
    (hc T (Finset.mem_univ T)).antisymm
      (simpleClassBasis_repr_mul_nonneg hC T S U)
  refine hpos.ne' ?_
  have h := (simpleClassBasis hC).repr_apply_eq_sum (simpleClassBasis hC)
    (LinearMap.mulRight ℤ (simpleClassBasis hC S))
    (of (U.repr ⊗ (ᘁS.repr))) U
  simp only [LinearMap.mulRight_apply, hz, mul_zero, Finset.sum_const_zero] at h
  simpa only [simpleClassBasis_apply, of_mul_of] using h

/-- The ordinary Grothendieck ring has a unique real character nonnegative on simple classes. -/
theorem existsUnique_ringHom_simpleClassBasis_nonneg [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) :
    ∃! χ : AbelianK0 C →+* ℝ, ∀ S, 0 ≤ χ (simpleClassBasis hC S) := by
  let _ := hC.finite_simpleClasses
  let _ := Fintype.ofFinite (SimpleClasses C)
  let _ : Nonempty (SimpleClasses C) := ⟨SimpleClasses.classOf (𝟙_ C)⟩
  exact (simpleClassBasis hC).existsUnique_ringHom_nonneg
    (simpleClassBasis_repr_mul_nonneg hC) (sum_simpleClassBasis_repr_mul_pos hC)

/-- The Frobenius--Perron character of a finite tensor category's ordinary Grothendieck ring. -/
noncomputable def frobeniusPerronChar [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) : AbelianK0 C →+* ℝ :=
  (existsUnique_ringHom_simpleClassBasis_nonneg hC).exists.choose

/-- The Frobenius--Perron character is nonnegative on every simple class. -/
theorem frobeniusPerronChar_simpleClassBasis_nonneg [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) (S : SimpleClasses C) :
    0 ≤ frobeniusPerronChar hC (simpleClassBasis hC S) :=
  (existsUnique_ringHom_simpleClassBasis_nonneg hC).exists.choose_spec S

/-- A nonnegative real character is the Frobenius--Perron character. -/
theorem eq_frobeniusPerronChar [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) {χ : AbelianK0 C →+* ℝ}
    (hχ : ∀ S, 0 ≤ χ (simpleClassBasis hC S)) : χ = frobeniusPerronChar hC :=
  (existsUnique_ringHom_simpleClassBasis_nonneg hC).unique hχ
    (frobeniusPerronChar_simpleClassBasis_nonneg hC)

/-- The Frobenius--Perron character is strictly positive on every simple class. -/
theorem frobeniusPerronChar_simpleClassBasis_pos [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) (S : SimpleClasses C) :
    0 < frobeniusPerronChar hC (simpleClassBasis hC S) := by
  let _ := hC.finite_simpleClasses
  let _ := Fintype.ofFinite (SimpleClasses C)
  exact (simpleClassBasis hC).ringHom_apply_pos_of_nonneg
    (sum_simpleClassBasis_repr_mul_pos hC)
    (frobeniusPerronChar_simpleClassBasis_nonneg hC) S

/-- The Frobenius--Perron dimension of an object in a finite tensor category. -/
noncomputable def frobeniusPerronDim [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) (X : C) : ℝ :=
  frobeniusPerronChar hC (of X)

@[simp]
theorem frobeniusPerronChar_of [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) (X : C) :
    frobeniusPerronChar hC (of X) = frobeniusPerronDim hC X :=
  by rw [frobeniusPerronDim]

/-- Frobenius--Perron dimension is the positive weighted sum of Jordan--Hölder multiplicities. -/
theorem frobeniusPerronDim_eq_sum [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) (X : C) :
    let _ := hC.isNoetherianObject X
    let _ := hC.isArtinianObject X
    let _ := hC.finite_simpleClasses
    let _ := Fintype.ofFinite (SimpleClasses C)
    frobeniusPerronDim hC X =
      ∑ S, (jordanHolderMultiplicity X S.repr : ℝ) *
        frobeniusPerronChar hC (simpleClassBasis hC S) := by
  let _ := hC.isNoetherianObject X
  let _ := hC.isArtinianObject X
  let _ := hC.finite_simpleClasses
  let _ := Fintype.ofFinite (SimpleClasses C)
  dsimp only
  rw [frobeniusPerronDim, (simpleClassBasis hC).apply_eq_sum_repr_zsmul
    (frobeniusPerronChar hC)]
  simp only [simpleClassBasis_repr_of, zsmul_eq_mul, Int.cast_natCast]

/-- Frobenius--Perron dimension is nonnegative. -/
theorem frobeniusPerronDim_nonneg [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) (X : C) : 0 ≤ frobeniusPerronDim hC X := by
  let _ := hC.finite_simpleClasses
  let _ := Fintype.ofFinite (SimpleClasses C)
  rw [frobeniusPerronDim_eq_sum hC X]
  exact Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _)
    (frobeniusPerronChar_simpleClassBasis_nonneg hC S)

/-- Frobenius--Perron dimension is additive on short exact sequences. -/
theorem frobeniusPerronDim_shortExact [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) {T : ShortComplex C} (hT : T.ShortExact) :
    frobeniusPerronDim hC T.X₂ =
      frobeniusPerronDim hC T.X₁ + frobeniusPerronDim hC T.X₃ := by
  rw [frobeniusPerronDim, frobeniusPerronDim, frobeniusPerronDim,
    of_shortExact hT, map_add]

/-- Frobenius--Perron dimension is multiplicative under tensor product. -/
@[simp]
theorem frobeniusPerronDim_tensor [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) (X Y : C) :
    frobeniusPerronDim hC (X ⊗ Y) =
      frobeniusPerronDim hC X * frobeniusPerronDim hC Y := by
  rw [frobeniusPerronDim, frobeniusPerronDim, frobeniusPerronDim,
    ← of_mul_of, map_mul]

/-- Frobenius--Perron dimension vanishes on zero objects. -/
theorem frobeniusPerronDim_eq_zero_of_isZero [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) {X : C} (hX : IsZero X) :
    frobeniusPerronDim hC X = 0 := by
  rw [frobeniusPerronDim, of_eq_zero_of_isZero hX, map_zero]

/-- Frobenius--Perron dimension is invariant under isomorphism. -/
theorem frobeniusPerronDim_eq_of_iso [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) {X Y : C} (e : X ≅ Y) :
    frobeniusPerronDim hC X = frobeniusPerronDim hC Y := by
  rw [frobeniusPerronDim, frobeniusPerronDim, of_congr e]

omit [MonoidalCategory C] in
omit [EssentiallySmall.{w} C] [MonoidalPreadditive C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)] in
private theorem exists_jordanHolderMultiplicity_pos_of_not_isZero
    (hC : IsFiniteLinear k C) {X : C} (hX : ¬ IsZero X) :
    let _ := hC.isNoetherianObject X
    let _ := hC.isArtinianObject X
    ∃ S : SimpleClasses C, 0 < jordanHolderMultiplicity X S.repr := by
  let _ := hC.isNoetherianObject X
  let _ := hC.isArtinianObject X
  dsimp only
  let s := (exists_compositionSeries_of_isNoetherianObject_isArtinianObject X).choose
  have hs := (exists_compositionSeries_of_isNoetherianObject_isArtinianObject X).choose_spec
  have hn : s.length ≠ 0 := by
    intro hn
    apply hX
    rw [← length_eq_zero_iff, ← length_compositionSeries s hs.1 hs.2, hn]
    simp
  obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  let Y := cokernel (Subobject.ofLE (s i.castSucc) (s i.succ) (s.step i).le)
  let S := SimpleClasses.classOf Y
  have hm : jordanHolderMultiplicity X S.repr ≠ 0 :=
    (jordanHolderMultiplicity_ne_zero_iff s hs.1 hs.2).2
      ⟨i, Subobject.isCompositionFactorAt_iff.2
        ⟨(SimpleClasses.classOfReprIso Y).symm⟩⟩
  exact ⟨S, Nat.pos_of_ne_zero hm⟩

/-- Every nonzero object has strictly positive Frobenius--Perron dimension. -/
theorem frobeniusPerronDim_pos_of_not_isZero [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) {X : C} (hX : ¬ IsZero X) :
    0 < frobeniusPerronDim hC X := by
  let _ := hC.finite_simpleClasses
  let _ := Fintype.ofFinite (SimpleClasses C)
  obtain ⟨S, hS⟩ := exists_jordanHolderMultiplicity_pos_of_not_isZero hC hX
  rw [frobeniusPerronDim_eq_sum hC X]
  refine Finset.sum_pos'
    (fun T _ => mul_nonneg (Nat.cast_nonneg _)
      (frobeniusPerronChar_simpleClassBasis_nonneg hC T)) ?_
  exact ⟨S, Finset.mem_univ S, mul_pos (Nat.cast_pos.mpr hS)
    (frobeniusPerronChar_simpleClassBasis_pos hC S)⟩

/-- An object has positive Frobenius--Perron dimension exactly when it is nonzero. -/
theorem frobeniusPerronDim_pos_iff [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) (X : C) :
    0 < frobeniusPerronDim hC X ↔ ¬ IsZero X := by
  refine ⟨fun h hX => h.ne' (frobeniusPerronDim_eq_zero_of_isZero hC hX),
    frobeniusPerronDim_pos_of_not_isZero hC⟩

/-- Frobenius--Perron dimension detects zero objects. -/
theorem frobeniusPerronDim_eq_zero_iff [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) (X : C) :
    frobeniusPerronDim hC X = 0 ↔ IsZero X := by
  constructor
  · intro h
    by_contra hX
    exact (frobeniusPerronDim_pos_of_not_isZero hC hX).ne' h
  · exact frobeniusPerronDim_eq_zero_of_isZero hC

omit [MonoidalPreadditive C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)] in
/-- The unit of ordinary abelian `K₀` is the class of the tensor unit. -/
theorem one_def : (1 : AbelianK0 C) = of (𝟙_ C) := by
  apply (toExactK0 C).injective
  rw [toExactK0_one, toExactK0_of, ExactK0.one_def]

/-- Right duality fixes the unit of ordinary abelian `K₀`. -/
@[simp]
theorem dual_one [RigidCategory C] : dual (1 : AbelianK0 C) = 1 := by
  rw [one_def, dual_of]
  exact of_congr (rightDualIso inferInstance exactPairingUnit)

/-- The defining identification of ordinary abelian `K₀` with native exact `K₀`, as a ring
equivalence. -/
noncomputable def toExactK0RingEquiv : AbelianK0 C ≃+* ExactK0 (abelian C) :=
  { toExactK0 C with map_mul' := toExactK0_mul }

@[simp]
theorem toExactK0RingEquiv_apply (x : AbelianK0 C) :
    toExactK0RingEquiv (C := C) x = toExactK0 C x :=
  by simp [toExactK0RingEquiv]

/-- When all short exact sequences split, split and ordinary Grothendieck rings are canonically
equivalent. -/
noncomputable def fromSplitRingEquiv
    (hsplit : ∀ {S : ShortComplex C}, (abelian C).Conflation S → Nonempty S.Splitting) :
    SplitK0 C ≃+* AbelianK0 C :=
  (ExactK0.fromSplitRingEquiv hsplit).trans (toExactK0RingEquiv (C := C)).symm

@[simp]
theorem fromSplitRingEquiv_apply_of
    (hsplit : ∀ {S : ShortComplex C}, (abelian C).Conflation S → Nonempty S.Splitting)
    (X : C) : fromSplitRingEquiv hsplit (SplitK0.of X) = of X := by
  apply (toExactK0RingEquiv (C := C)).injective
  simp [fromSplitRingEquiv]

/-- The tensor unit has Frobenius--Perron dimension one. -/
@[simp]
theorem frobeniusPerronDim_unit [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) : frobeniusPerronDim hC (𝟙_ C) = 1 := by
  rw [frobeniusPerronDim, ← one_def, map_one]

/-- Frobenius--Perron dimension is invariant under right duality in a finite tensor category. -/
@[simp]
theorem frobeniusPerronDim_rightDual [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) (X : C) :
    frobeniusPerronDim hC Xᘁ = frobeniusPerronDim hC X := by
  let χ : AbelianK0 C →+* ℝ :=
    { toFun := fun x => frobeniusPerronChar hC (dual x)
      map_one' := by rw [dual_one, map_one]
      map_mul' := fun x y => by rw [dual_mul, map_mul, mul_comm]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun x y => by rw [map_add, map_add] }
  have hχ_apply (x : AbelianK0 C) :
      χ x = frobeniusPerronChar hC (dual x) := rfl
  have hχ : χ = frobeniusPerronChar hC :=
    eq_frobeniusPerronChar hC fun S => by
      rw [hχ_apply, simpleClassBasis_apply, dual_of, frobeniusPerronChar_of]
      exact frobeniusPerronDim_nonneg hC S.reprᘁ
  have h := DFunLike.congr_fun hχ (of X)
  rwa [hχ_apply, dual_of, frobeniusPerronChar_of, frobeniusPerronChar_of] at h

/-- Frobenius--Perron dimension is invariant under left duality in a finite tensor category. -/
@[simp]
theorem frobeniusPerronDim_leftDual [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) (X : C) :
    frobeniusPerronDim hC (ᘁX) = frobeniusPerronDim hC X := by
  rw [← frobeniusPerronDim_rightDual hC (ᘁX)]
  exact frobeniusPerronDim_eq_of_iso hC ((rightDualLeftDualIso C).app X)

/-- A monomorphism between objects of equal Frobenius--Perron dimension is an isomorphism. -/
theorem isIso_of_mono_of_frobeniusPerronDim_eq [RigidCategory C] [Simple (𝟙_ C)]
    (hC : IsFiniteLinear k C) {X Y : C} (f : X ⟶ Y) [Mono f]
    (h : frobeniusPerronDim hC X = frobeniusPerronDim hC Y) : IsIso f := by
  have heq := congrArg (frobeniusPerronChar hC) (of_eq_add_of_cokernel f)
  have hc : frobeniusPerronDim hC (cokernel f) = 0 := by
    rw [map_add, frobeniusPerronChar_of, frobeniusPerronChar_of,
      frobeniusPerronChar_of] at heq
    linarith
  let _ : Epi f := (Preadditive.epi_iff_isZero_cokernel f).2
    ((frobeniusPerronDim_eq_zero_iff hC _).1 hc)
  exact isIso_of_mono_of_epi f

section Functoriality

variable {D : Type u'} [Category.{v'} D] [Abelian D] [EssentiallySmall.{w'} D]
  [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ X : D, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteLimits (tensorRight X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]

/-- An exact additive strong monoidal functor induces a homomorphism of ordinary Grothendieck
rings. -/
noncomputable def mapRingHom (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.Monoidal] : AbelianK0 C →+* AbelianK0 D where
  toFun := map F
  __ := map F
  map_one' := by
    rw [one_def, map_of, one_def]
    exact of_congr (Functor.Monoidal.εIso F).symm
  map_mul' := by
    rw [AddMonoidHom.map_mul_iff]
    refine hom_ext fun X => hom_ext fun Y => ?_
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.mul_apply, AddMonoidHom.compl₂_apply,
      AddMonoidHom.comp_apply, of_mul_of, map_of]
    exact of_congr (Functor.Monoidal.μIso F X Y).symm

/-- The induced ring homomorphism sends an object class to the class of its image. -/
@[simp]
theorem mapRingHom_of (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.Monoidal] (X : C) :
    mapRingHom F (of X) = (of (F.obj X) : AbelianK0 D) :=
  map_of F X

/-- An exact additive functor with quasi-tensor unit and product comparisons induces a ring
homomorphism; no monoidal coherence is needed for this Grothendieck-ring statement. -/
noncomputable def mapRingHomOfQuasiTensor (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (Q : F.QuasiTensor) :
    AbelianK0 C →+* AbelianK0 D where
  toFun := map F
  __ := map F
  map_one' := by
    rw [one_def, map_of, one_def]
    exact of_congr Q.εIso.symm
  map_mul' := by
    rw [AddMonoidHom.map_mul_iff]
    refine hom_ext fun X => hom_ext fun Y => ?_
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.mul_apply, AddMonoidHom.compl₂_apply,
      AddMonoidHom.comp_apply, of_mul_of, map_of]
    exact of_congr (Q.μIso X Y).symm

@[simp]
theorem mapRingHomOfQuasiTensor_of (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (Q : F.QuasiTensor) (X : C) :
    mapRingHomOfQuasiTensor F Q (of X) = (of (F.obj X) : AbelianK0 D) :=
  map_of F X

variable {k' : Type*} [Field k'] [Linear k' D] [RigidCategory D] [Simple (𝟙_ D)]

/-- Exact additive strong monoidal functors preserve Frobenius--Perron dimension. -/
theorem frobeniusPerronDim_obj (hC : IsFiniteLinear k C) (hD : IsFiniteLinear k' D)
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.Monoidal] [RigidCategory C] [Simple (𝟙_ C)] (X : C) :
    frobeniusPerronDim hD (F.obj X) = frobeniusPerronDim hC X := by
  let χ : AbelianK0 C →+* ℝ := (frobeniusPerronChar hD).comp (mapRingHom F)
  have hχ : χ = frobeniusPerronChar hC :=
    eq_frobeniusPerronChar hC fun S => by
      simpa only [χ, RingHom.comp_apply, simpleClassBasis_apply, mapRingHom_of,
        frobeniusPerronChar_of] using frobeniusPerronDim_nonneg hD (F.obj S.repr)
  simpa only [χ, RingHom.comp_apply, mapRingHom_of, frobeniusPerronChar_of] using
    DFunLike.congr_fun hχ (of X)

/-- Exact additive quasi-tensor functors preserve Frobenius--Perron dimension. -/
theorem frobeniusPerronDim_obj_of_quasiTensor
    (hC : IsFiniteLinear k C) (hD : IsFiniteLinear k' D)
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (Q : F.QuasiTensor) [RigidCategory C] [Simple (𝟙_ C)] (X : C) :
    frobeniusPerronDim hD (F.obj X) = frobeniusPerronDim hC X := by
  let χ : AbelianK0 C →+* ℝ :=
    (frobeniusPerronChar hD).comp (mapRingHomOfQuasiTensor F Q)
  have hχ : χ = frobeniusPerronChar hC :=
    eq_frobeniusPerronChar hC fun S => by
      simpa only [χ, RingHom.comp_apply, simpleClassBasis_apply,
        mapRingHomOfQuasiTensor_of, frobeniusPerronChar_of] using
        frobeniusPerronDim_nonneg hD (F.obj S.repr)
  simpa only [χ, RingHom.comp_apply, mapRingHomOfQuasiTensor_of,
    frobeniusPerronChar_of] using DFunLike.congr_fun hχ (of X)

end Functoriality

section FusionComparison

variable [RigidCategory C] [Simple (𝟙_ C)] [IsAlgClosed k]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Finite (SimpleClasses C)]

omit [MonoidalCategory C] in
omit [EssentiallySmall.{w} C] [MonoidalPreadditive C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [RigidCategory C] [Simple (𝟙_ C)] [Finite (SimpleClasses C)] in
/-- Every short exact sequence in a finite semisimple category has a splitting. -/
theorem finiteSemisimpleSplitting :
    ∀ {S : ShortComplex C}, (abelian C).Conflation S → Nonempty S.Splitting :=
  fun {S} hS => ⟨((abelian_conflation S).1 hS).splittingOfInjective⟩

/-- On a fusion category, the ordinary and split Grothendieck-ring constructions give the same
Frobenius--Perron character. -/
theorem frobeniusPerronChar_comp_fromSplitRingEquiv
    (hC : IsFiniteLinear k C)
    (hsplit : ∀ {S : ShortComplex C}, (abelian C).Conflation S → Nonempty S.Splitting) :
    (frobeniusPerronChar hC).comp (fromSplitRingEquiv hsplit).toRingHom =
      SplitK0.frobeniusPerronChar k C := by
  apply SplitK0.eq_frobeniusPerronChar k
  intro S
  have heq : (fromSplitRingEquiv hsplit).toRingHom (SplitK0.simpleBasis C S) =
      simpleClassBasis hC S := by
    rw [SplitK0.simpleBasis_apply, simpleClassBasis_apply]
    exact fromSplitRingEquiv_apply_of hsplit S.repr
  rw [RingHom.comp_apply, heq]
  exact frobeniusPerronChar_simpleClassBasis_nonneg hC S

/-- The canonical semisimple comparison identifies the ordinary and split
Frobenius--Perron characters. -/
theorem frobeniusPerronChar_comp_finiteSemisimpleRingEquiv
    (hC : IsFiniteLinear k C) :
    (frobeniusPerronChar hC).comp
        (fromSplitRingEquiv (finiteSemisimpleSplitting (C := C))).toRingHom =
      SplitK0.frobeniusPerronChar k C :=
  frobeniusPerronChar_comp_fromSplitRingEquiv hC _

end FusionComparison

end AbelianK0

end Monoidal

end TauCeti
