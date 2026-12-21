/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.Module.LinearMap.Scalars
public import TauCeti.LinearAlgebra.TensorAlgebra.Relative.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Relative quadratic algebras

For a bimodule `V` over a possibly noncommutative `k`-algebra `S`, a space of quadratic
relations is a submodule of the balanced tensor square over the enveloping algebra.
The quotient of the relative tensor algebra by these relations represents bimodule maps
whose ordered degree-two products vanish on the relation space.
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct

namespace TauCeti

universe v uS uV w

variable (k : Type v) (S : Type uS) (V : Type uV) [CommRing k] [Ring S] [Algebra k S]
  [AddCommGroup V] [Module k V] [Module S V] [Module Sᵐᵒᵖ V]
  [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V]

local notation "W" => BalancedTensorProduct k S V V
local notation "E" => S ⊗[k] Sᵐᵒᵖ

namespace RelativeQuadraticAlgebra

/-- The outer left action on the first copy of the generating bimodule. -/
local instance : Module S W := BalancedTensorProduct.leftModule S
/-- The outer right action on the second copy of the generating bimodule. -/
local instance : Module Sᵐᵒᵖ W := BalancedTensorProduct.rightModule Sᵐᵒᵖ
local instance : IsScalarTower k S W := BalancedTensorProduct.leftIsScalarTower S
local instance : IsScalarTower k Sᵐᵒᵖ W := BalancedTensorProduct.rightIsScalarTower Sᵐᵒᵖ
local instance : SMulCommClass S Sᵐᵒᵖ W := BalancedTensorProduct.outerSMulCommClass S Sᵐᵒᵖ

/-- The enveloping algebra acts on the two outer factors of the balanced tensor square. -/
scoped instance : Module E W := TensorProduct.Algebra.module

/-- The enveloping action on the balanced square restricts to its ground-ring action. -/
scoped instance : IsScalarTower k E W := by
  refine IsScalarTower.of_algebraMap_smul (R := k) (A := E) (M := W) fun a x ↦ ?_
  rw [Algebra.TensorProduct.algebraMap_apply, TensorProduct.Algebra.smul_def, one_smul,
    IsScalarTower.algebraMap_smul]

/-- An `S`-subbimodule of the balanced tensor square, with both outer actions. -/
abbrev Relations := Submodule E W

variable {k S V} {A : Type w} [Ring A] [Algebra k A] (j : S →ₐ[k] A)
  (f : V →ₗ[k] A) (hl : ∀ (s : S) x, f (s • x) = j s * f x)
  (hr : ∀ (s : S) x, f (op s • x) = f x * j s)

/-- Multiply the images of a pair of generators, balanced over the specified base map. -/
def eval₂ : W →ₗ[k] A :=
  BalancedTensorProduct.lift ((LinearMap.mul k A).compl₁₂ f f) (fun s x y ↦ by
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', hr, hl, mul_assoc])

omit [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V] in
/-- Evaluation multiplies the images of a pure balanced tensor in generator order. -/
@[simp]
theorem eval₂_tmul (x y : V) :
    eval₂ j f hl hr (BalancedTensorProduct.tmul k S x y) = f x * f y := by
  rw [eval₂, BalancedTensorProduct.lift_tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']

section Postcomposition

variable {j f hl hr} {B C : Type*} [Ring B] [Semiring C] [Algebra k B] [Algebra k C]
  {j' : S →ₐ[k] B} {f' : V →ₗ[k] B} {hl' : ∀ (s : S) x, f' (s • x) = j' s * f' x}
  {hr' : ∀ (s : S) x, f' (op s • x) = f' x * j' s}

omit [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V] in
/-- Two quadratic evaluations agree after postcomposition if the images of their
generators agree. No comparison of the two base maps is needed. -/
theorem comp_eval₂_eq_comp_eval₂ (g : A →ₐ[k] C) (g' : B →ₐ[k] C)
    (h : ∀ x, g (f x) = g' (f' x)) :
    g.toLinearMap.comp (eval₂ j f hl hr) = g'.toLinearMap.comp (eval₂ j' f' hl' hr') := by
  apply BalancedTensorProduct.hom_ext
  intro x y
  simp only [LinearMap.comp_apply, eval₂_tmul, AlgHom.toLinearMap_apply, map_mul, h]

omit [IsScalarTower k S V] [IsScalarTower k Sᵐᵒᵖ V] [SMulCommClass S Sᵐᵒᵖ V] in
/-- Postcomposing quadratic evaluation amounts to postcomposing the generator map. -/
theorem comp_eval₂ (g : A →ₐ[k] B) (h : ∀ x, g (f x) = f' x) :
    g.toLinearMap.comp (eval₂ j f hl hr) = eval₂ j' f' hl' hr' := by
  rw [← LinearMap.id_comp (eval₂ j' f' hl' hr'), ← AlgHom.toLinearMap_id]
  exact comp_eval₂_eq_comp_eval₂ g (AlgHom.id k B) h

end Postcomposition

/-- Pure enveloping scalars multiply a degree-two evaluation on the left and on the right. -/
theorem eval₂_smul_tmul (s b : S) (z : W) :
    eval₂ j f hl hr ((s ⊗ₜ[k] op b) • z) = j s * eval₂ j f hl hr z * j b := by
  rw [TensorProduct.Algebra.smul_def]
  induction z using BalancedTensorProduct.induction_on with
  | ht x y => simp [hl, hr, mul_assoc]
  | ha x y hx hy => simp [smul_add, hx, hy, mul_add, add_mul]

/-- Testing any generating set suffices to test its whole relation subbimodule. -/
theorem eval₂_span_eq_zero_iff (D : Set W) :
    (∀ z ∈ Submodule.span E D, eval₂ j f hl hr z = 0) ↔ ∀ z ∈ D, eval₂ j f hl hr z = 0 := by
  refine ⟨fun h z hz ↦ h z (Submodule.subset_span hz), ?_⟩
  intro h z hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => exact map_zero _
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx =>
    induction a using TensorProduct.inductionOn with
    | tmul s b =>
      simpa only [op_unop, hx, mul_zero, zero_mul] using eval₂_smul_tmul j f hl hr s b.unop x
    | add a b ha hb => simp [add_smul, ha, hb]

end RelativeQuadraticAlgebra

namespace RelativeTensorAlgebra

variable {k S V} {A : Type w} [Ring A] [Algebra k A] (j : S →ₐ[k] A) (f : V →ₗ[k] A)
  (hl : ∀ (s : S) x, f (s • x) = j s * f x)
  (hr : ∀ (s : S) x, f (op s • x) = f x * j s)

/-- The extension from the tensor algebra evaluates length-two words in product order. -/
@[simp]
theorem lift_ι₂ (z : W) :
    RelativeTensorAlgebra.lift j f hl hr (ι₂ k S V z) =
      RelativeQuadraticAlgebra.eval₂ j f hl hr z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x y => simp
  | ha x y hx hy => simp [hx, hy]

end RelativeTensorAlgebra

open RelativeQuadraticAlgebra

variable {k S V} (R : Relations k S V)

namespace RelativeQuadraticAlgebra

/-- The two-sided ideal generated by the image of the relation subbimodule. -/
def relationIdeal : TwoSidedIdeal (RelativeTensorAlgebra k S V) :=
  TwoSidedIdeal.span (RelativeTensorAlgebra.ι₂ k S V '' (R : Set W))

/-- The defining ideal is generated by the tensor-length-two images of the relations. -/
theorem relationIdeal_eq_span :
    relationIdeal R = TwoSidedIdeal.span (RelativeTensorAlgebra.ι₂ k S V '' (R : Set W)) := by
  rw [relationIdeal]

/-- Taking the subbimodule generated by a set of quadratic relations preserves the defining
two-sided ideal. -/
theorem relationIdeal_span (Z : Set W) :
    relationIdeal (Submodule.span E Z) =
      TwoSidedIdeal.span (RelativeTensorAlgebra.ι₂ k S V '' Z) := by
  rw [relationIdeal]
  apply le_antisymm
  · apply TwoSidedIdeal.span_le.2
    rintro _ ⟨z, hz, rfl⟩
    let I := TwoSidedIdeal.span (RelativeTensorAlgebra.ι₂ k S V '' Z)
    let m := Ideal.Quotient.mkₐ k I.asIdeal
    let j := m.comp (RelativeTensorAlgebra.base k S V)
    let f := m.toLinearMap.comp (RelativeTensorAlgebra.ι k S V)
    have hl (s : S) (x : V) : f (s • x) = j s * f x := by simp [f, j]
    have hr (s : S) (x : V) : f (op s • x) = f x * j s := by simp [f, j]
    have he (r : W) : eval₂ j f hl hr r = m (RelativeTensorAlgebra.ι₂ k S V r) := by
      induction r using BalancedTensorProduct.induction_on with
      | ht x y => simp [f]
      | ha x y hx hy => simp [hx, hy]
    have h : ∀ r ∈ Submodule.span E Z, eval₂ j f hl hr r = 0 := by
      apply (eval₂_span_eq_zero_iff j f hl hr Z).2
      intro r hr'
      rw [he]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (TwoSidedIdeal.subset_span ⟨r, hr', rfl⟩)
    exact Ideal.Quotient.eq_zero_iff_mem.1 ((he z).symm.trans (h z hz))
  · exact TwoSidedIdeal.span_mono (Set.image_mono Submodule.subset_span)

end RelativeQuadraticAlgebra

/-- The ordinary relative quadratic algebra with generators `V` and quadratic relations `R`. -/
abbrev RelativeQuadraticAlgebra := RelativeTensorAlgebra k S V ⧸ (relationIdeal R).asIdeal

namespace RelativeQuadraticAlgebra

/-- Projection from the relative tensor algebra to the quadratic quotient. -/
def mk : RelativeTensorAlgebra k S V →ₐ[k] RelativeQuadraticAlgebra R :=
  Ideal.Quotient.mkₐ k (relationIdeal R).asIdeal

/-- The quadratic projection acts by taking the class in the defining quotient. -/
theorem mk_eq_quotient_mk (x : RelativeTensorAlgebra k S V) :
    mk R x = Ideal.Quotient.mk (relationIdeal R).asIdeal x := by
  rw [mk, Ideal.Quotient.mkₐ_eq_mk]

/-- A tensor vanishes in the quotient exactly when it belongs to the defining ideal. -/
theorem mk_eq_zero_iff (x : RelativeTensorAlgebra k S V) :
    mk R x = 0 ↔ x ∈ relationIdeal R := by
  rw [mk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]

/-- The projection onto the relative quadratic algebra is surjective. -/
theorem mk_surjective : Function.Surjective (mk R) := by
  rw [mk]
  exact Ideal.Quotient.mkₐ_surjective k _

/-- A homomorphism out of the quadratic algebra is injective exactly when its composite
with the projection has no relations beyond those generated by the defining ones. -/
theorem injective_iff_ker_comp_mk {A : Type w} [Semiring A] [Algebra k A]
    (g : RelativeQuadraticAlgebra R →ₐ[k] A) :
    Function.Injective g ↔ RingHom.ker (g.comp (mk R)).toRingHom = (relationIdeal R).asIdeal := by
  have h (x) (hx : x ∈ (relationIdeal R).asIdeal) : (g.comp (mk R)) x = 0 := by
    rw [AlgHom.comp_apply, (mk_eq_zero_iff R x).2 hx, map_zero]
  have he : Ideal.Quotient.liftₐ (relationIdeal R).asIdeal (g.comp (mk R)) h = g := by
    apply Ideal.Quotient.algHom_ext k
    rw [Ideal.Quotient.liftₐ_comp, mk]
  conv_lhs => rw [← he]
  -- The underlying ring homomorphism of the algebra lift is the quotient lift.
  exact Ideal.injective_lift_iff (f := (g.comp (mk R)).toRingHom) h

/-- The base algebra map of the relative quadratic algebra. -/
def base : S →ₐ[k] RelativeQuadraticAlgebra R := (mk R).comp (RelativeTensorAlgebra.base k S V)

/-- The generators of the relative quadratic algebra. -/
def ι : V →ₗ[k] RelativeQuadraticAlgebra R :=
  (mk R).toLinearMap.comp (RelativeTensorAlgebra.ι k S V)

/-- The quotient projection sends the tensor algebra's base to the quadratic algebra's base. -/
@[simp]
theorem mk_base (s : S) : mk R (RelativeTensorAlgebra.base k S V s) = base R s :=
  (AlgHom.comp_apply _ _ _).symm

/-- The quotient projection sends each tensor algebra generator to its quadratic class. -/
@[simp]
theorem mk_ι (x : V) : mk R (RelativeTensorAlgebra.ι k S V x) = ι R x := by
  rw [ι, LinearMap.comp_apply, AlgHom.toLinearMap_apply]

/-- The left base action on a generator becomes left multiplication in the quotient. -/
@[simp]
theorem ι_smul (s : S) (x : V) : ι R (s • x) = base R s * ι R x := by
  rw [← mk_ι, RelativeTensorAlgebra.ι_smul, map_mul, mk_base, mk_ι]

/-- The right base action on a generator becomes right multiplication in the quotient. -/
@[simp]
theorem ι_op_smul (s : S) (x : V) : ι R (op s • x) = ι R x * base R s := by
  rw [← mk_ι, RelativeTensorAlgebra.ι_op_smul, map_mul, mk_base, mk_ι]

/-- Every defining relation vanishes in the quotient. -/
theorem mk_ι₂_eq_zero {z : W} (hz : z ∈ R) :
    mk R (RelativeTensorAlgebra.ι₂ k S V z) = 0 :=
  (mk_eq_zero_iff R _).2 (TwoSidedIdeal.subset_span ⟨z, hz, rfl⟩)

variable {A : Type w} [Ring A] [Algebra k A] (j : S →ₐ[k] A) (f : V →ₗ[k] A)
  (hl : ∀ (s : S) x, f (s • x) = j s * f x)
  (hr : ∀ (s : S) x, f (op s • x) = f x * j s)

variable (hR : ∀ z ∈ R, eval₂ j f hl hr z = 0)

/-- Descend the tensor-algebra extension when degree-two evaluation kills the relations. -/
def lift : RelativeQuadraticAlgebra R →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (RelativeTensorAlgebra.lift j f hl hr) (by
    have h : relationIdeal R ≤ TwoSidedIdeal.ker (RelativeTensorAlgebra.lift j f hl hr) := by
      apply TwoSidedIdeal.span_le.2
      rintro _ ⟨z, hz, rfl⟩
      exact (TwoSidedIdeal.mem_ker _).2 ((RelativeTensorAlgebra.lift_ι₂ j f hl hr z).trans
        (hR z hz))
    exact fun _ hx ↦ (TwoSidedIdeal.mem_ker _).1 (h hx))

/-- Precomposing the descended map with the quotient projection recovers the tensor lift. -/
@[simp]
theorem lift_mk (x : RelativeTensorAlgebra k S V) :
    lift R j f hl hr hR (mk R x) = RelativeTensorAlgebra.lift j f hl hr x := (rfl)

/-- The descended map recovers the specified algebra map on the base. -/
@[simp]
theorem lift_base (s : S) : lift R j f hl hr hR (base R s) = j s :=
  RelativeTensorAlgebra.lift_base j f hl hr s

/-- The descended map recovers the specified linear map on generators. -/
@[simp]
theorem lift_ι (x : V) : lift R j f hl hr hR (ι R x) = f x :=
  RelativeTensorAlgebra.lift_ι_apply j f hl hr x

/-- Agreement on the base and generators determines a map out of the quotient. -/
theorem hom_ext {g g' : RelativeQuadraticAlgebra R →ₐ[k] A}
    (hb : ∀ s, g (base R s) = g' (base R s)) (hv : ∀ x, g (ι R x) = g' (ι R x)) :
    g = g' :=
  Ideal.Quotient.algHom_ext k (RelativeTensorAlgebra.hom_ext (AlgHom.ext hb) (LinearMap.ext hv))

/-- Any algebra extension respecting the base and generators kills the defining relations. -/
theorem eval₂_eq_zero_of_hom (g : RelativeQuadraticAlgebra R →ₐ[k] A)
    (hb : ∀ s, g (base R s) = j s) (hv : ∀ x, g (ι R x) = f x) {z : W} (hz : z ∈ R) :
    eval₂ j f hl hr z = 0 := by
  have h : g.comp (mk R) = RelativeTensorAlgebra.lift j f hl hr :=
    RelativeTensorAlgebra.hom_ext
      (AlgHom.ext fun s ↦ (hb s).trans (RelativeTensorAlgebra.lift_base j f hl hr s).symm)
      (LinearMap.ext fun x ↦ (hv x).trans (RelativeTensorAlgebra.lift_ι_apply j f hl hr x).symm)
  rw [← RelativeTensorAlgebra.lift_ι₂, ← h, AlgHom.comp_apply, mk_ι₂_eq_zero R hz,
    map_zero]

/-- Degree-two evaluation in the quadratic quotient kills every defining relation. -/
theorem eval₂_base_ι_eq_zero {z : W} (hz : z ∈ R) :
    eval₂ (base R) (ι R) (ι_smul R) (ι_op_smul R) z = 0 :=
  eval₂_eq_zero_of_hom R _ _ _ _ (AlgHom.id k _) (fun _ ↦ rfl) (fun _ ↦ rfl) hz

/-- The specified base and generator maps extend uniquely exactly when degree-two
multiplication kills the relation subbimodule. -/
theorem existsUnique_lift_iff :
    (∃! g : RelativeQuadraticAlgebra R →ₐ[k] A,
      (∀ s, g (base R s) = j s) ∧ ∀ x, g (ι R x) = f x) ↔
      ∀ z ∈ R, eval₂ j f hl hr z = 0 := by
  constructor
  · rintro ⟨g, ⟨hb, hv⟩, -⟩ z hz
    exact eval₂_eq_zero_of_hom R j f hl hr g hb hv hz
  · intro hR
    exact ⟨lift R j f hl hr hR, ⟨lift_base R j f hl hr hR, lift_ι R j f hl hr hR⟩,
      fun _ hg ↦ hom_ext R (fun s ↦ (hg.1 s).trans (lift_base R j f hl hr hR s).symm)
        (fun x ↦ (hg.2 x).trans (lift_ι R j f hl hr hR x).symm)⟩

section Scalar

variable [Module kᵐᵒᵖ V] [IsScalarTower k kᵐᵒᵖ V] (P : Relations k k V)

/-- Over the ground ring the base inclusion is the algebra map. -/
@[simp]
theorem base_eq_algebraMap (a : k) :
    base P a = algebraMap k (RelativeQuadraticAlgebra P) a := by
  simpa only [Algebra.algebraMap_self_apply] using (base P).commutes a

variable (g : V →ₗ[k] A)
  (hP : ∀ z ∈ P, eval₂ (Algebra.ofId k A) g
    g.map_smul_eq_ofId_mul g.map_op_smul_eq_mul_ofId z = 0)

/-- Over the ground ring every linear map killing the quadratic relations extends to
an algebra homomorphism. Its image need not be commutative. -/
def liftOfScalars : RelativeQuadraticAlgebra P →ₐ[k] A :=
  lift P (Algebra.ofId k A) g _ _ hP

/-- The scalar lift agrees with the original linear map on generators. -/
@[simp]
theorem liftOfScalars_ι (x : V) : liftOfScalars P g hP (ι P x) = g x :=
  lift_ι P _ g _ _ hP x

end Scalar

end RelativeQuadraticAlgebra

end TauCeti
