/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- The opposite lift is adapted from The Tau Ceti contributors' unpublished
DGAInfinity-11.1-remaining-milestones formalisation, stage 12 (12-native-quiver-dual.patch). -/
module

public import TauCeti.Algebra.Homology.DG.Bimodule.AlgebraMonoid
public import TauCeti.Algebra.Homology.DG.Bimodule.DegreeZero
public import TauCeti.Algebra.Homology.DG.Bimodule.Monoid
public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Coproducts
public import TauCeti.CategoryTheory.Monoidal.TensorAlgebra.Lift
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.RingTheory.FreeRing

/-!
# The relative tensor algebra of an ordinary bimodule

For a commutative ground ring `k`, a possibly noncommutative `k`-algebra `S`, and an
`S`-bimodule `V` with compatible ground-ring actions, take the coproduct of balanced tensor
powers in the existing bimodule monoidal category. Placing the inputs in cohomological degree
zero leaves every tensor power and the coproduct in degree zero. Tensor length is independent
of this cohomological grading.

The inclusions `base` and `ι` determine algebra maps out of the relative tensor algebra
(`hom_ext`). Given `j : S →ₐ[k] A`, a `k`-linear map `f : V →ₗ[k] A` equivariant for both
base actions over `j` extends uniquely to a `k`-algebra homomorphism (`lift`, `existsUnique_lift`).
Evaluate it with `lift_base` and `lift_ι_apply`. The map `ιLength` includes any tensor length,
and `ιLength_concat` computes multiplication of two length summands. Use `ι₂` directly on
the ordinary balanced square of the generating bimodule.

Over a commutative base algebra, `flipLift` extends a generator map that exchanges the two
base actions to an algebra map into the opposite tensor algebra.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MulOpposite GradedObject

namespace TauCeti

universe v uS uV w

variable (k : Type v) (S : Type uS) (V : Type uV) [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

/-- Lift a carrier to the common universe of two inputs to the bimodule monoidal category. -/
abbrev RelativeTensorAlgebra.LiftTo (M : Type uS) (_ : Type uV) := ULift.{uV} M

local notation "S′" => RelativeTensorAlgebra.LiftTo S V
local notation "V′" => RelativeTensorAlgebra.LiftTo V S
local notation "hS" => isDGAlgebra_zero (trivialGrading k S′)

/-- The right action on the lifted generator, pulled back along the opposite ring equivalence
to put the base and carriers in the same monoidal category. -/
local instance liftedRightModule : Module S′ᵐᵒᵖ V′ :=
  Module.compHom V′ (ULift.ringEquiv (R := S)).toRingHom.op

local instance liftedRightIsScalarTower : IsScalarTower k S′ᵐᵒᵖ V′ where
  smul_assoc r s x := ULift.ext (smul_assoc r (op s.unop.down) x.down)

local instance liftedActionsCommute : SMulCommClass S′ S′ᵐᵒᵖ V′ where
  smul_comm s t x := ULift.ext (smul_comm s.down (op t.unop.down) x.down)

open DGBimoduleCat

/-- The ordinary relative tensor algebra over `S`, realized as a ring and a `k`-algebra. -/
abbrev RelativeTensorAlgebra : Type (max uS uV) :=
  (tensorAlgebraObj (ofBimodule k S′ S′ V′)).carrier

namespace RelativeTensorAlgebra

local notation "X" => ofBimodule k S′ S′ V′
local notation "T" => tensorAlgebraObj X

-- Derive the group operations from the ground algebra so its integer action agrees with
-- the canonical one. The categorical bridges below use their original structures before
-- forgetting to semiring or additive-monoid maps.
instance : Ring (RelativeTensorAlgebra k S V) :=
  letI : Ring (RelativeTensorAlgebra k S V) := monObjRing T
  letI : Algebra k (RelativeTensorAlgebra k S V) := monObjAlgebra T
  Algebra.semiringToRing k

instance : AddCommGroup (RelativeTensorAlgebra k S V) :=
  (instRing k S V).toAddCommGroup

instance : Algebra k (RelativeTensorAlgebra k S V) := monObjAlgebra T

/-- The structural algebra map from the base into tensor length zero. -/
def base : S →ₐ[k] RelativeTensorAlgebra k S V :=
  letI : Ring (RelativeTensorAlgebra k S V) := monObjRing T
  (monObjBaseHom T).toGradedAlgHom.toAlgHom.comp ULift.algEquiv.symm.toAlgHom

/-- On elements the structural map is the base map of the DG monoid realization. -/
theorem base_apply (s : S) : base k S V s = monObjBaseHom T (ULift.up s) := (rfl)

/-- The inclusion of the generating bimodule into tensor length one. -/
def ι : V →ₗ[k] RelativeTensorAlgebra k S V :=
  letI : AddCommGroup (RelativeTensorAlgebra k S V) := (T).addCommGroup
  ((tensorAlgebraι X).val.toLinearMap.restrictScalars k).comp ULift.moduleEquiv.symm.toLinearMap

/-- The ordinary generator evaluates by the categorical length-one inclusion. -/
theorem ι_apply (x : V) : ι k S V x = tensorAlgebraι X (ULift.up x) := (rfl)

/-- The left base action on generators becomes left multiplication by the base image. -/
@[simp]
theorem ι_smul (a : S) (x : V) : ι k S V (a • x) = base k S V a * ι k S V x := by
  simp only [ι_apply, base_apply]
  rw [monObjBaseHom_mul_eq_smul, ← map_smul_left]
  apply congrArg (tensorAlgebraι X)
  apply ULift.ext
  rw [ULift.smul_def, ULift.smul_down]

/-- The right base action on generators becomes right multiplication by the base image. -/
@[simp]
theorem ι_op_smul (a : S) (x : V) : ι k S V (op a • x) = ι k S V x * base k S V a := by
  simp only [ι_apply, base_apply]
  rw [mul_monObjBaseHom_eq_op_smul, ← map_smul]
  apply congrArg (tensorAlgebraι X)
  apply ULift.ext
  -- The right action is pulled back along the opposite of the lifted ring equivalence.
  rw [MulAction.compHom_smul_def (ULift.ringEquiv (R := S)).toRingHom.op.toMonoidHom,
    ULift.smul_down]
  simp [ULift.ringEquiv]

/-- The ordinary carrier of words of tensor length `n`. -/
abbrev Length (n : ℕ) := (tensorPow X n).carrier

/-- Include one tensor-length summand in the relative tensor algebra. -/
def ιLength (n : ℕ) : Length k S V n →ₗ[k] RelativeTensorAlgebra k S V :=
  letI : AddCommGroup (RelativeTensorAlgebra k S V) := (T).addCommGroup
  (ιTotal (tensorPow X) n).val.toLinearMap.restrictScalars k

/-- The length-zero word associated to a base element. -/
def lengthZero : S →ₗ[k] Length k S V 0 :=
  (tensorUnitEquiv hS).toLinearMap.comp ULift.moduleEquiv.symm.toLinearMap

/-- The length-one word associated to a generator. -/
def lengthOne : V →ₗ[k] Length k S V 1 :=
  ((ρ_ X).inv.val.toLinearMap.restrictScalars k).comp ULift.moduleEquiv.symm.toLinearMap

-- Index word evaluations on the two maps. The linear-map types contain tensor powers whose
-- projections reduce differently when simp builds its index and when it looks up a concrete word.
local notation "wordApp" => DFunLike.coe (F := no_index _) (α := no_index _)

/-- Including a word of length zero gives the structural base map. -/
@[simp]
theorem ιLength_lengthZero (s : S) :
    wordApp (ιLength k S V 0) (wordApp (lengthZero k S V) s) = base k S V s := by
  rw [base_apply, monObjBaseHom_apply, tensorAlgebra_one]
  simp only [ιLength, lengthZero, LinearMap.restrictScalars_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, ULift.moduleEquiv_symm_apply, DGRightModuleHom.coe_toLinearMap,
    DGBimoduleHom.coe_val]

/-- Including a word of length one gives the ordinary generator inclusion. -/
@[simp]
theorem ιLength_lengthOne (x : V) :
    wordApp (ιLength k S V 1) (wordApp (lengthOne k S V) x) = ι k S V x := by
  rw [ι_apply, tensorAlgebraι_eq, DGBimoduleCat.comp_apply]
  simp only [ιLength, lengthOne, LinearMap.restrictScalars_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, ULift.moduleEquiv_symm_apply, DGRightModuleHom.coe_toLinearMap,
    DGBimoduleHom.coe_val]

/-- Concatenate two words, with the left word first. The index follows the right-nested
tensor-power convention. -/
def concat {m n : ℕ} (x : Length k S V m) (y : Length k S V n) : Length k S V (n + m) :=
  (tensorPowAddIso X m n).hom (BalancedTensorProduct.tmul k S′ x y)

/-- Including a concatenation multiplies the inclusions in the same order. -/
@[simp↓]
theorem ιLength_concat {m n : ℕ} (x : Length k S V m) (y : Length k S V n) :
    wordApp (ιLength k S V (no_index (n + m))) (concat k S V x y) =
      ιLength k S V m x * ιLength k S V n y := by
  have h := congrArg (fun g : tensorPow X m ⊗ tensorPow X n ⟶ T ↦
    g (BalancedTensorProduct.tmul k S′ x y)) (ιTotal_tensorAlgebraMul X m n)
  rw [DGBimoduleCat.comp_apply, tensorHom_tmul, DGBimoduleCat.comp_apply] at h
  rw [monObj_mul_def T, tensorAlgebra_mul]
  exact h.symm

/-- Include an ordinary balanced square of generators in the algebra, in tensor length two. -/
def ι₂ : BalancedTensorProduct k S V V →ₗ[k] RelativeTensorAlgebra k S V :=
  BalancedTensorProduct.lift ((LinearMap.mul k _).compl₁₂ (ι k S V) (ι k S V))
    (fun s x y ↦ by
      simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply']
      rw [ι_op_smul, ι_smul, mul_assoc])

/-- A pure balanced tensor evaluates to the product of its two generator images. -/
@[simp]
theorem ι₂_tmul_eq_mul (x y : V) :
    ι₂ k S V (BalancedTensorProduct.tmul k S x y) = ι k S V x * ι k S V y := by
  simp only [ι₂, BalancedTensorProduct.lift_tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']

/-- The ordinary balanced square includes as concatenation of its two length-one words. -/
theorem ι₂_tmul (x y : V) :
    ι₂ k S V (BalancedTensorProduct.tmul k S x y) =
      ιLength k S V (1 + 1) (concat k S V (lengthOne k S V x) (lengthOne k S V y)) := by
  simp

private theorem tensorPow_concentrated (n : ℕ) :
    (tensorPow X n).toDGRightModuleCat.IsConcentratedInDegreeZero := by
  induction n with
  | zero =>
    rw [tensorPow_zero, DGBimoduleCat.tensorUnit_eq]
    exact .of_forall_mem_grading_zero fun x ↦ (mem_tensorUnit_grading_iff hS 0 x).2 (by simp)
  | succ n ih =>
    rw [tensorPow_succ, DGBimoduleCat.tensorObj_eq]
    exact isConcentratedInDegreeZero_tensorObj (isConcentratedInDegreeZero_ofBimodule k S′ S′ V′) ih

/-- The auxiliary cohomological grading of the relative tensor algebra is concentrated in degree
zero, so its differential vanishes. -/
theorem isConcentratedInDegreeZero : (T).toDGRightModuleCat.IsConcentratedInDegreeZero := by
  let C := DGBimoduleCat.{v, max uS uV, max uS uV, max uS uV} hS hS
  let F : ℕ → C := tensorPow X
  -- The total object T is the chosen coproduct of F in this common carrier universe.
  have hF : HasCoproduct F := HasColimitsOfShape.has_colimit (C := C) (Discrete.functor F)
  let e : directSumObj F ≅ T := (directSumCofanIsColimit F).coconePointUniqueUpToIso
    (@coproductIsCoproduct _ C _ F hF)
  apply DGRightModuleCat.IsConcentratedInDegreeZero.of_iso (forgetToRightModuleCat.mapIso e)
  rw [forgetToRightModuleCat_obj]
  apply isConcentratedInDegreeZero_directSumObj
  exact tensorPow_concentrated k S V

section FixedUniverse

variable {k S V} {A : Type (max uS uV)} [Ring A] [Algebra k A] (j : S →ₐ[k] A)

open DGRightModule
open scoped DGAlgHom
local notation "J" => AlgHom.comp j (AlgEquiv.toAlgHom (ULift.algEquiv : S′ ≃ₐ[k] S))
local notation "Y" => DGAlgHom.algebraBimodule (AlgHom.toTriviallyGradedDGAlgHom J)

variable (f : V →ₗ[k] A)
  (hl : ∀ (s : S) x, f (s • x) = j s * f x)
  (hr : ∀ (s : S) x, f (op s • x) = f x * j s)

private def generatorHom : X ⟶ Y :=
  homToAlgebraBimodule J (isConcentratedInDegreeZero_ofBimodule k S′ S′ V′)
    (f.comp ULift.moduleEquiv.toLinearMap) (fun s x ↦ hl s.down x.down)
    (fun s x ↦ hr s.down x.down)

private def liftedMonHom : Mon.mk T ⟶ Mon.mk Y := tensorAlgebraLift (generatorHom j f hl hr)

private local instance : Ring (Y).carrier := monObjRing Y
private local instance : Algebra k (Y).carrier := monObjAlgebra Y

private local instance : GradedAlgebra (Y).grading := monObjGradedAlgebra Y
private local instance : GradedAlgebra (T).grading := monObjGradedAlgebra T

private def liftSmall : RelativeTensorAlgebra k S V →ₐ[k] A :=
  letI : Ring (RelativeTensorAlgebra k S V) := monObjRing T
  (J).toTriviallyGradedDGAlgHom.algebraBimoduleVal.comp
    (monObjMap (M := T) (N := Y) (liftedMonHom j f hl hr).hom).toGradedAlgHom.toAlgHom

private theorem liftSmall_apply_val (x : RelativeTensorAlgebra k S V) :
    liftSmall j f hl hr x = ((liftedMonHom j f hl hr).hom x).val := by
  rw [liftSmall, AlgHom.comp_apply, DGAlgHom.algebraBimoduleVal_apply]
  exact congrArg RestrictScalars.val (monObjMap_apply _ x)

private theorem liftSmall_ι_apply (x : V) : liftSmall j f hl hr (ι k S V x) = f x := by
  have h := tensorAlgebraι_tensorAlgebraLift_hom (A := Mon.mk Y)
    (generatorHom j f hl hr)
  have he := congrArg (fun (g : X ⟶ Y) ↦ (g (ULift.up x)).val) h
  rw [DGBimoduleCat.comp_apply] at he
  rw [liftSmall_apply_val, ι_apply]
  exact he.trans (homToAlgebraBimodule_apply_val J
    (isConcentratedInDegreeZero_ofBimodule k S′ S′ V′)
    (f.comp ULift.moduleEquiv.toLinearMap) (fun s z ↦ hl s.down z.down)
    (fun s z ↦ hr s.down z.down) (ULift.up x))

private theorem liftSmall_base (s : S) : liftSmall j f hl hr (base k S V s) = j s := by
  simp (config := { index := false }) only [liftSmall_apply_val, base_apply, apply_monObjBaseHom,
    DGAlgHom.algebraBimodule_base_apply_val, AlgHom.toTriviallyGradedDGAlgHom_apply,
    AlgHom.comp_apply]
  exact congrArg j (ULift.algEquiv_apply (R := k) (ULift.up.{uV} s))

private theorem hom_ext_small {g g' : RelativeTensorAlgebra k S V →ₐ[k] A}
    (hb : ∀ s, g (base k S V s) = g' (base k S V s))
    (hv : ∀ x, g (ι k S V x) = g' (ι k S V x)) : g = g' := by
  let : Ring (RelativeTensorAlgebra k S V) := monObjRing T
  let j' := g'.comp (monObjBaseHom T).toGradedAlgHom.toAlgHom
  let hT := isConcentratedInDegreeZero k S V
  let a := monHomOfAlgHom j' T hT g (fun s ↦ hb s.down)
  let b := monHomOfAlgHom j' T hT g' (fun _ ↦ rfl)
  have ha (x : (T).carrier) : (a.hom x).val = g x :=
    monHomOfAlgHom_apply_val j' T hT g (fun s ↦ hb s.down) x
  have hb' (x : (T).carrier) : (b.hom x).val = g' x :=
    monHomOfAlgHom_apply_val j' T hT g' (fun _ ↦ rfl) x
  have h : a = b := by
    apply tensorAlgebra_hom_ext_generator
    apply DGBimoduleCat.hom_ext
    intro x
    apply RestrictScalars.ext
    rw [DGBimoduleCat.comp_apply, DGBimoduleCat.comp_apply, ha, hb']
    simpa only [ι_apply] using hv x.down
  apply AlgHom.ext
  intro x
  have he := congrArg
    (fun m : Mon.mk T ⟶ Mon.mk j'.toTriviallyGradedDGAlgHom.algebraBimodule ↦ (m.hom x).val) h
  exact (ha x).symm.trans (he.trans (hb' x))

end FixedUniverse

/-- The structural base and the generating bimodule generate the whole algebra over `k`. -/
theorem adjoin_range_base_union_range_ι :
    Algebra.adjoin k (Set.range (base k S V) ∪ Set.range (ι k S V)) = ⊤ := by
  let B := Algebra.adjoin k (Set.range (base k S V) ∪ Set.range (ι k S V))
  let j := (base k S V).codRestrict B fun s ↦ Algebra.subset_adjoin (Or.inl ⟨s, rfl⟩)
  let f := (ι k S V).codRestrict B.toSubmodule fun x ↦ Algebra.subset_adjoin (Or.inr ⟨x, rfl⟩)
  let g := liftSmall j f (fun s x ↦ Subtype.ext (ι_smul k S V s x))
    (fun s x ↦ Subtype.ext (ι_op_smul k S V s x))
  have h : B.val.comp g = AlgHom.id k _ := hom_ext_small
    (fun s ↦ congrArg Subtype.val (liftSmall_base _ _ _ _ s))
    (fun x ↦ congrArg Subtype.val (liftSmall_ι_apply _ _ _ _ x))
  apply top_unique
  intro x _
  have hx : (g x : RelativeTensorAlgebra k S V) = x := DFunLike.congr_fun h x
  exact hx ▸ (g x).property

variable {k S V} {A : Type w} [Ring A] [Algebra k A]

/-- Algebra maps out of the relative tensor algebra are determined by their restrictions to the
base and the generating bimodule. -/
@[ext]
theorem hom_ext {g g' : RelativeTensorAlgebra k S V →ₐ[k] A}
    (hb : g.comp (base k S V) = g'.comp (base k S V))
    (hv : g.toLinearMap ∘ₗ ι k S V = g'.toLinearMap ∘ₗ ι k S V) : g = g' := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_range_base_union_range_ι k S V)
  rintro _ (⟨s, rfl⟩ | ⟨x, rfl⟩)
  · exact DFunLike.congr_fun hb s
  · exact DFunLike.congr_fun hv x

variable (j : S →ₐ[k] A) (f : V →ₗ[k] A)
  (hl : ∀ (s : S) x, f (s • x) = j s * f x)
  (hr : ∀ (s : S) x, f (op s • x) = f x * j s)

include hl hr in
private theorem exists_lift :
    ∃ g : RelativeTensorAlgebra k S V →ₐ[k] A,
      (∀ s, g (base k S V s) = j s) ∧ ∀ x, g (ι k S V x) = f x := by
  -- Ring words in the two images give a small cover regardless of the universe of k.
  -- The k-scalars already factor through the image of S.
  let words := FreeRing.lift (Sum.elim j f)
  have hj (s : S) : j s ∈ words.range :=
    ⟨FreeRing.of (Sum.inl s), FreeRing.lift_of _ _⟩
  have hf (x : V) : f x ∈ words.range :=
    ⟨FreeRing.of (Sum.inr x), FreeRing.lift_of _ _⟩
  let B : Subalgebra k A :=
    { words.range.toSubsemiring with
      algebraMap_mem' := fun r ↦ j.commutes r ▸ hj (algebraMap k S r) }
  let _ : Small.{max uS uV} B := small_of_surjective words.rangeRestrict_surjective
  let e := Shrink.algEquiv.{max uS uV} k B
  let j' := e.symm.toAlgHom.comp (j.codRestrict B hj)
  let fB : V →ₗ[k] B := f.codRestrict B.toSubmodule hf
  have hval (x : V) : (fB x : A) = f x := LinearMap.codRestrict_apply B.toSubmodule f x
  let f' := e.symm.toLinearMap.comp fB
  have ef (x : V) : (e (f' x) : A) = f x := by
    dsimp only [f', LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
    rw [e.apply_symm_apply, hval]
  have ej (s : S) : (e (j' s) : A) = j s := by
    exact congrArg Subtype.val (e.apply_symm_apply ((j.codRestrict B hj) s))
  have hl' (s : S) (x : V) : f' (s • x) = j' s * f' x := by
    apply e.injective
    apply Subtype.ext
    rw [ef, map_mul, Subalgebra.coe_mul, ej, ef, hl]
  have hr' (s : S) (x : V) : f' (op s • x) = f' x * j' s := by
    apply e.injective
    apply Subtype.ext
    rw [ef, map_mul, Subalgebra.coe_mul, ef, ej, hr]
  let g := liftSmall j' f' hl' hr'
  refine ⟨B.val.comp (e.toAlgHom.comp g), ?_, ?_⟩
  · intro s
    exact (congrArg (fun z ↦ (e z : A)) (liftSmall_base j' f' hl' hr' s)).trans (ej s)
  · intro x
    exact (congrArg (fun z ↦ (e z : A)) (liftSmall_ι_apply j' f' hl' hr' x)).trans (ef x)

/-- Extend a bimodule map to an algebra map over the specified base map in any target universe. -/
def lift : RelativeTensorAlgebra k S V →ₐ[k] A := (exists_lift j f hl hr).choose

/-- Evaluation on a base element recovers the specified base algebra map. -/
@[simp]
theorem lift_base (s : S) : lift j f hl hr (base k S V s) = j s :=
  (exists_lift j f hl hr).choose_spec.1 s

/-- Evaluation on a generator recovers the specified linear map. -/
@[simp]
theorem lift_ι_apply (x : V) : lift j f hl hr (ι k S V x) = f x :=
  (exists_lift j f hl hr).choose_spec.2 x

/-- Restricting the extension to the base recovers the bundled base map. -/
@[simp]
theorem lift_comp_base : (lift j f hl hr).comp (base k S V) = j :=
  AlgHom.ext (lift_base j f hl hr)

/-- Restricting the extension to the generators recovers the bundled linear map. -/
@[simp]
theorem lift_comp_ι : (lift j f hl hr).toLinearMap ∘ₗ ι k S V = f :=
  LinearMap.ext (lift_ι_apply j f hl hr)

include hl hr in
/-- Each bimodule map has a unique algebra extension commuting with the base map. -/
theorem existsUnique_lift :
    ∃! g : RelativeTensorAlgebra k S V →ₐ[k] A,
      (∀ s, g (base k S V s) = j s) ∧ ∀ x, g (ι k S V x) = f x := by
  refine ⟨lift j f hl hr, ⟨lift_base j f hl hr, lift_ι_apply j f hl hr⟩, ?_⟩
  intro g hg
  exact hom_ext (AlgHom.ext fun s ↦ (hg.1 s).trans (lift_base j f hl hr s).symm)
    (LinearMap.ext fun x ↦ (hg.2 x).trans (lift_ι_apply j f hl hr x).symm)

section OppositeLift

universe uR uW uW'

variable {R : Type uR} {W : Type uW} {W' : Type uW'} [CommRing R] [Algebra k R]
  [AddCommGroup W] [Module k W] [Module R W] [Module Rᵐᵒᵖ W]
  [IsScalarTower k R W] [IsScalarTower k Rᵐᵒᵖ W] [SMulCommClass R Rᵐᵒᵖ W]
  [AddCommGroup W'] [Module k W'] [Module R W'] [Module Rᵐᵒᵖ W']
  [IsScalarTower k R W'] [IsScalarTower k Rᵐᵒᵖ W'] [SMulCommClass R Rᵐᵒᵖ W']
  (g : W →ₗ[k] W') (hleft : ∀ (r : R) x, g (r • x) = op r • g x)
  (hright : ∀ (r : R) x, g (op r • x) = r • g x)

/-- Extend an action-swapping generator map to the opposite tensor algebra, sending each base
element to the opposite of its structural image. The base map is multiplicative by commutativity. -/
def flipLift : RelativeTensorAlgebra k R W →ₐ[k] (RelativeTensorAlgebra k R W')ᵐᵒᵖ := by
  let b := (base k R W').op.comp (AlgEquiv.toOpposite k R).toAlgHom
  let i := (opLinearEquiv k).toLinearMap ∘ₗ ι k R W' ∘ₗ g
  exact lift b i (fun r x ↦ by simp [b, i, hleft, op_mul])
    (fun r x ↦ by simp [b, i, hright, op_mul])

/-- On the coefficients, the opposite lift gives the opposite of the structural map. -/
@[simp]
theorem flipLift_base (r : R) : flipLift g hleft hright (base k R W r) = op (base k R W' r) := by
  simp [flipLift]

/-- On the generators, the opposite lift gives the opposite of the mapped generator. -/
@[simp]
theorem flipLift_ι (x : W) : flipLift g hleft hright (ι k R W x) = op (ι k R W' (g x)) := by
  simp [flipLift]

end OppositeLift

end RelativeTensorAlgebra

end TauCeti
