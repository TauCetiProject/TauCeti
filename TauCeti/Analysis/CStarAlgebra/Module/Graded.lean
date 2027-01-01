/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Grading.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.Self
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary
public import TauCeti.LinearAlgebra.Eigenspace.Separation
public import TauCeti.RingTheory.Idempotents.SquareRootOne

/-!
# `ℤ/2`-graded Hilbert C⋆-modules

Let `γ` be a `ℤ/2`-grading of the coefficient algebra `A` (`TauCeti.StarGrading`). A grading of a
Hilbert C⋆-module `E` over `(A, γ)` is a complex-linear involution `S` of `E` which is
`γ`-semilinear for the coefficient action, `S (a • x) = γ a • S x`, and `γ`-compatible with the
inner product, `⟪S x, S y⟫_A = γ ⟪x, y⟫_A`. Equivalently, `E` splits as the direct sum of the
even vectors `{x | S x = x}` and the odd vectors `{x | S x = -x}`, with the parity rules for the
action and the inner product. Following the conventions of
`TauCeti.Analysis.CStarAlgebra.Module.Adjointable`, the action is written on the left; for a right
Hilbert `B`-module take `A = Bᵐᵒᵖ` with the grading `StarGrading.op` of `Bᵐᵒᵖ`.

A grading `S` of `E` grades the adjointable operators by conjugation, `T ↦ S T S`; the even
operators commute with `S` and the odd ones anticommute with it. This is the grading of `L(E)` in
which the representation of a Kasparov cycle is graded and its operator is odd.

## Main declarations

* `TauCeti.CStarModuleGrading γ E`: gradings of `E` over `(A, γ)`, coerced to functions; with
  `apply_apply`, `map_smul_coeff`, `inner_map_map`, and, over a C⋆-algebra, `norm_map` and the
  linear isometric involution `toLinearIsometryEquiv`.
* `TauCeti.CStarModuleGrading.even`, `odd`, `evenPart`, `oddPart`: even and odd vectors, the
  projections `x ↦ (x ± S x) / 2`, and the decomposition `isCompl_even_odd` (specialised from
  the idempotents `TauCeti.halfOneAdd` of `±S` and `TauCeti.isCompl_eigenspace_one_neg_one`), with
  the parity
  rules `smul_mem_even_of_mem_even`,
  `smul_mem_odd_of_mem_even_of_mem_odd`, `smul_mem_odd_of_mem_odd_of_mem_even`,
  `smul_mem_even_of_mem_odd`, `inner_mem_even_of_mem_even`, `inner_mem_odd_of_mem_even_of_mem_odd`,
  `inner_mem_odd_of_mem_odd_of_mem_even`, `inner_mem_even_of_mem_odd`.
* `TauCeti.CStarModuleGrading.trivial` (every vector even, for the trivial grading of `A`),
  the `Neg` and `InvolutiveNeg` instances (the opposite grading `-S`, which swaps even and odd
  vectors), and `TauCeti.CStarModuleGrading.self` (the right module `A` over itself graded by `γ`).
* `TauCeti.CStarModuleGrading.operatorGrading`: the grading `T ↦ S T S` of the adjointable
  operators, with `mem_even_operatorGrading_iff` (commuting with `S`),
  `mem_odd_operatorGrading_iff` (anticommuting with `S`), the action of homogeneous operators on
  homogeneous vectors, `operatorGrading_neg` (`E` and its opposite grade `L(E)` alike),
  `operatorGrading_rankOne` (`S θ_{x,y} S = θ_{S x, S y}`) with the parity of rank-one operators
  of homogeneous vectors, `hasSum_rankOne_apply` (`S` carries Parseval frames to Parseval
  frames), and `operatorGrading_mem_compactOperator` and
  `operatorGrading_mem_compactOperator_iff` (the grading preserves the module-compact operators).
* `TauCeti.CStarModuleGrading.map`: the grading `U S U⁻¹` transported along a module unitary
  `U : E → F`, with `map_neg`, `map_trivial`, `even_map` and `odd_map`, and `operatorGrading_map`
  (conjugation by `U` intertwines the gradings of the adjointable operators).
* `TauCeti.CStarModuleGrading.ofSelfAdjointUnitary`: the grading `x ↦ u x` of a module over the
  trivially graded `A` by a self-adjoint unitary adjointable operator `u`, whose grading of the
  adjointable operators is the inner grading by `u` (`operatorGrading_ofSelfAdjointUnitary`).
* `TauCeti.StarGrading.adjoint_mul_sub_mul_adjoint_mem_compactOperator`: if the graded
  commutators `T φ(d) - φ(γ d) T` of an adjointable operator `T` with a `⋆`-homomorphism
  `φ : D → L_A(F)` are module-compact, so are those of `T*`.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Definition 14.1.1 (graded C⋆-algebras).
-/

public section

open CStarModule MulOpposite

namespace TauCeti

/-! ### Graded modules -/

/-- A grading of a Hilbert C⋆-module `E` over a `ℤ/2`-graded coefficient algebra `(A, γ)`: a
complex-linear involution `S` of `E` with `S (a • x) = γ a • S x` and
`⟪S x, S y⟫_A = γ ⟪x, y⟫_A`. -/
structure CStarModuleGrading {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [PartialOrder A] [Norm A] (γ : StarGrading A) (E : Type*) [AddCommGroup E] [Module ℂ E]
    [SMul A E] [Norm E] [CStarModule A E] where
  /-- The grading operator. -/
  toLinearMap : E →ₗ[ℂ] E
  /-- The grading operator is an involution. -/
  apply_apply' : ∀ x, toLinearMap (toLinearMap x) = x
  /-- The grading operator intertwines the coefficient action through `γ`. -/
  map_smul_coeff' : ∀ (a : A) (x : E), toLinearMap (a • x) = γ a • toLinearMap x
  /-- The grading operator intertwines the inner product through `γ`. -/
  inner_map_map' : ∀ x y, inner A (toLinearMap x) (toLinearMap y) = γ (inner A x y)

namespace CStarModuleGrading

section Algebraic

variable {A E : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [PartialOrder A] [Norm A]
  {γ : StarGrading A} [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

instance instFunLike : FunLike (CStarModuleGrading γ E) E E where
  coe S := S.toLinearMap
  coe_injective S₁ S₂ h := by
    rcases S₁ with ⟨f₁, _, _, _⟩; rcases S₂ with ⟨f₂, _, _, _⟩
    congr
    exact LinearMap.coe_injective h

instance instLinearMapClass : LinearMapClass (CStarModuleGrading γ E) ℂ E E where
  map_add S := map_add S.toLinearMap
  map_smulₛₗ S := map_smul S.toLinearMap

variable (S : CStarModuleGrading γ E)

@[simp] theorem coe_toLinearMap : ⇑S.toLinearMap = S := (rfl)

@[simp] theorem coe_mk (f : E →ₗ[ℂ] E) (h₁ h₂ h₃) :
    ⇑(⟨f, h₁, h₂, h₃⟩ : CStarModuleGrading γ E) = f := (rfl)

@[ext] theorem ext {S₁ S₂ : CStarModuleGrading γ E} (h : ∀ x, S₁ x = S₂ x) : S₁ = S₂ :=
  DFunLike.ext _ _ h

@[simp] theorem apply_apply (x : E) : S (S x) = x := S.apply_apply' x

@[simp] theorem map_smul_coeff (a : A) (x : E) : S (a • x) = γ a • S x := S.map_smul_coeff' a x

@[simp] theorem inner_map_map (x y : E) : inner A (S x) (S y) = γ (inner A x y) :=
  S.inner_map_map' x y

/-- Moving the grading operator across the inner product: `⟪S x, y⟫_A = γ ⟪x, S y⟫_A`. -/
theorem inner_map_left (x y : E) : inner A (S x) y = γ (inner A x (S y)) := by
  rw [← S.inner_map_map, apply_apply]

/-- Moving the grading operator across the inner product: `⟪x, S y⟫_A = γ ⟪S x, y⟫_A`. -/
theorem inner_map_right (x y : E) : inner A x (S y) = γ (inner A (S x) y) := by
  rw [← S.inner_map_map, apply_apply]

theorem injective : Function.Injective S := Function.LeftInverse.injective S.apply_apply

theorem surjective : Function.Surjective S := fun x ↦ ⟨S x, S.apply_apply x⟩

/-! #### Even and odd vectors -/

/-- The even vectors `{x | S x = x}`, the `1`-eigenspace of `S`. -/
def even : Submodule ℂ E := Module.End.eigenspace S.toLinearMap 1

/-- The odd vectors `{x | S x = -x}`, the `-1`-eigenspace of `S`. -/
def odd : Submodule ℂ E := Module.End.eigenspace S.toLinearMap (-1)

variable {S}

@[simp] theorem mem_even {x : E} : x ∈ S.even ↔ S x = x := by
  simp [even]

@[simp] theorem mem_odd {x : E} : x ∈ S.odd ↔ S x = -x := by
  simp [odd]

/-- An even coefficient acting on an even vector gives an even vector. -/
theorem smul_mem_even_of_mem_even {a : A} {x : E} (ha : a ∈ γ.even) (hx : x ∈ S.even) :
    a • x ∈ S.even := by
  rw [mem_even, map_smul_coeff, StarGrading.mem_even.mp ha, mem_even.mp hx]

/-- An even coefficient acting on an odd vector gives an odd vector. -/
theorem smul_mem_odd_of_mem_even_of_mem_odd {a : A} {x : E} (ha : a ∈ γ.even) (hx : x ∈ S.odd) :
    a • x ∈ S.odd := by
  rw [mem_odd, map_smul_coeff, StarGrading.mem_even.mp ha, mem_odd.mp hx, CStarModule.smul_neg]

/-- An odd coefficient acting on an even vector gives an odd vector. -/
theorem smul_mem_odd_of_mem_odd_of_mem_even {a : A} {x : E} (ha : a ∈ γ.odd)
    (hx : x ∈ S.even) : a • x ∈ S.odd := by
  rw [mem_odd, map_smul_coeff, StarGrading.mem_odd.mp ha, mem_even.mp hx, CStarModule.neg_smul]

/-- An odd coefficient acting on an odd vector gives an even vector. -/
theorem smul_mem_even_of_mem_odd {a : A} {x : E} (ha : a ∈ γ.odd) (hx : x ∈ S.odd) :
    a • x ∈ S.even := by
  rw [mem_even, map_smul_coeff, StarGrading.mem_odd.mp ha, mem_odd.mp hx, CStarModule.neg_smul,
    CStarModule.smul_neg, neg_neg]

/-- The inner product of two even vectors is even. -/
theorem inner_mem_even_of_mem_even {x y : E} (hx : x ∈ S.even) (hy : y ∈ S.even) :
    inner A x y ∈ γ.even := by
  rw [StarGrading.mem_even, ← S.inner_map_map, mem_even.mp hx, mem_even.mp hy]

/-- The inner product of an even and an odd vector is odd. -/
theorem inner_mem_odd_of_mem_even_of_mem_odd {x y : E} (hx : x ∈ S.even) (hy : y ∈ S.odd) :
    inner A x y ∈ γ.odd := by
  rw [StarGrading.mem_odd, ← S.inner_map_map, mem_even.mp hx, mem_odd.mp hy, inner_neg_right']

/-- The inner product of an odd and an even vector is odd. -/
theorem inner_mem_odd_of_mem_odd_of_mem_even {x y : E} (hx : x ∈ S.odd) (hy : y ∈ S.even) :
    inner A x y ∈ γ.odd := by
  rw [StarGrading.mem_odd, ← S.inner_map_map, mem_odd.mp hx, mem_even.mp hy, inner_neg_left']

/-- The inner product of two odd vectors is even. -/
theorem inner_mem_even_of_mem_odd {x y : E} (hx : x ∈ S.odd) (hy : y ∈ S.odd) :
    inner A x y ∈ γ.even := by
  rw [StarGrading.mem_even, ← S.inner_map_map, mem_odd.mp hx, mem_odd.mp hy, inner_neg_left',
    inner_neg_right', neg_neg]

/-! #### The even/odd decomposition -/

variable (S)

/-- The even and odd vectors of a graded module are complementary subspaces. -/
theorem isCompl_even_odd : IsCompl S.even S.odd :=
  isCompl_eigenspace_one_neg_one (isUnit_of_invertible 2) fun _ ↦ by simp

variable {S} in
/-- A vector both even and odd vanishes. -/
theorem eq_zero_of_mem_even_of_mem_odd {x : E} (he : x ∈ S.even) (ho : x ∈ S.odd) : x = 0 :=
  Submodule.disjoint_def.mp S.isCompl_even_odd.disjoint x he ho

/-- The even part `(x + S x) / 2` of a vector: the idempotent `TauCeti.halfOneAdd` of
`S`, which projects onto the `1`-eigenspace of `S`. -/
noncomputable def evenPart : E →ₗ[ℂ] E :=
  halfOneAdd ℂ S.toLinearMap

/-- The odd part `(x - S x) / 2` of a vector: the idempotent `TauCeti.halfOneAdd` of
`-S`, which projects onto the `-1`-eigenspace of `S`. -/
noncomputable def oddPart : E →ₗ[ℂ] E :=
  halfOneAdd ℂ (-S.toLinearMap)

theorem evenPart_apply (x : E) : S.evenPart x = (2 : ℂ)⁻¹ • (x + S x) := by
  simp [evenPart, halfOneAdd_def, invOf_eq_inv]

theorem oddPart_apply (x : E) : S.oddPart x = (2 : ℂ)⁻¹ • (x - S x) := by
  simp [oddPart, halfOneAdd_def, invOf_eq_inv, sub_eq_add_neg]

/-- The even part is the action of the idempotent `TauCeti.halfOneAdd` of `S` on `Module.End`. -/
theorem evenPart_apply_eq_smul (x : E) : S.evenPart x = halfOneAdd ℂ S.toLinearMap • x := by
  rw [evenPart, Module.End.smul_def]

/-- The odd part is the action of the idempotent `TauCeti.halfOneAdd` of `-S` on `Module.End`. -/
theorem oddPart_apply_eq_smul (x : E) : S.oddPart x = halfOneAdd ℂ (-S.toLinearMap) • x := by
  rw [oddPart, Module.End.smul_def]

/-- A grading squares to the identity as a linear endomorphism. -/
theorem toLinearMap_mul_self : S.toLinearMap * S.toLinearMap = 1 :=
  LinearMap.ext fun x ↦ by
    rw [mul_apply_eq_comp, coe_toLinearMap, S.apply_apply, one_apply_eq_self]

@[simp] theorem map_evenPart (x : E) : S (S.evenPart x) = S.evenPart x := by
  rw [evenPart_apply_eq_smul, ← coe_toLinearMap, ← Module.End.smul_def, ← mul_smul,
    mul_halfOneAdd ℂ S.toLinearMap_mul_self]

@[simp] theorem map_oddPart (x : E) : S (S.oddPart x) = -S.oddPart x := by
  rw [oddPart_apply_eq_smul, ← coe_toLinearMap, ← Module.End.smul_def, ← mul_smul,
    mul_halfOneAdd_neg ℂ S.toLinearMap_mul_self, neg_smul]

theorem evenPart_mem_even (x : E) : S.evenPart x ∈ S.even := mem_even.mpr (S.map_evenPart x)

theorem oddPart_mem_odd (x : E) : S.oddPart x ∈ S.odd := mem_odd.mpr (S.map_oddPart x)

/-- Every vector is the sum of its even and odd parts. -/
@[simp] theorem evenPart_add_oddPart (x : E) : S.evenPart x + S.oddPart x = x := by
  rw [evenPart_apply_eq_smul, oddPart_apply_eq_smul]
  exact halfOneAdd_smul_add_halfOneAdd_neg_smul ℂ S.toLinearMap x

variable {S}

theorem evenPart_eq_self_of_mem_even {x : E} (hx : x ∈ S.even) : S.evenPart x = x := by
  rw [evenPart_apply_eq_smul, halfOneAdd_smul_eq_self_iff, Module.End.smul_def, coe_toLinearMap]
  exact mem_even.mp hx

theorem oddPart_eq_self_of_mem_odd {x : E} (hx : x ∈ S.odd) : S.oddPart x = x := by
  rw [oddPart_apply_eq_smul, halfOneAdd_smul_eq_self_iff, neg_smul, Module.End.smul_def,
    coe_toLinearMap, mem_odd.mp hx, neg_neg]

theorem evenPart_eq_zero_of_mem_odd {x : E} (hx : x ∈ S.odd) : S.evenPart x = 0 := by
  rw [evenPart_apply_eq_smul, halfOneAdd_smul_eq_zero_iff, Module.End.smul_def, coe_toLinearMap]
  exact mem_odd.mp hx

theorem oddPart_eq_zero_of_mem_even {x : E} (hx : x ∈ S.even) : S.oddPart x = 0 := by
  rw [oddPart_apply_eq_smul, halfOneAdd_smul_eq_zero_iff, neg_smul, Module.End.smul_def,
    coe_toLinearMap, mem_even.mp hx]

/-- The even/odd decomposition is unique: the even summand is the even part. -/
theorem evenPart_eq_of_add {x e o : E} (he : e ∈ S.even) (ho : o ∈ S.odd) (h : e + o = x) :
    S.evenPart x = e := by
  rw [← h, map_add, evenPart_eq_self_of_mem_even he, evenPart_eq_zero_of_mem_odd ho, add_zero]

/-- The even/odd decomposition is unique: the odd summand is the odd part. -/
theorem oddPart_eq_of_add {x e o : E} (he : e ∈ S.even) (ho : o ∈ S.odd) (h : e + o = x) :
    S.oddPart x = o := by
  rw [← h, map_add, oddPart_eq_zero_of_mem_even he, oddPart_eq_self_of_mem_odd ho, zero_add]

variable (S)

/-! #### Basic gradings -/

variable (A E) in
/-- The trivial grading `S = id` over the trivial grading of `A`: every vector is even. -/
def trivial : CStarModuleGrading (StarGrading.trivial A) E where
  toLinearMap := LinearMap.id
  apply_apply' _ := rfl
  map_smul_coeff' _ _ := by simp
  inner_map_map' _ _ := by simp

@[simp] theorem trivial_apply (x : E) : trivial A E x = x := (rfl)

theorem mem_even_trivial (x : E) : x ∈ (trivial A E).even := mem_even.mpr rfl

/-- The opposite grading `-S`, which exchanges the even and the odd vectors. -/
instance instNeg : Neg (CStarModuleGrading γ E) where
  neg S :=
    { toLinearMap := -S.toLinearMap
      apply_apply' x := by simp
      map_smul_coeff' a x := by simp [S.map_smul_coeff, CStarModule.smul_neg]
      inner_map_map' x y := by simp [inner_neg_left', inner_neg_right', S.inner_map_map] }

@[simp] theorem neg_apply (x : E) : (-S) x = -S x := (rfl)

instance instInvolutiveNeg : InvolutiveNeg (CStarModuleGrading γ E) where
  neg_neg S := ext fun x ↦ by simp

@[simp] theorem even_neg : (-S).even = S.odd := by
  ext x; simp [neg_eq_iff_eq_neg]

@[simp] theorem odd_neg : (-S).odd = S.even := by
  ext x; simp

end Algebraic

/-! #### The right module `A` over itself -/

section Self

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The right Hilbert module `A` over itself (`CStarModule.instMulOpposite`) graded by `γ` itself,
over the grading `γ.op` of `Aᵐᵒᵖ`. -/
def self (γ : StarGrading A) : CStarModuleGrading γ.op A where
  toLinearMap := (γ.toStarAlgEquiv : A →ₗ[ℂ] A)
  apply_apply' a := γ.apply_apply a
  map_smul_coeff' b a := by simp [MulOpposite.smul_eq_mul_unop]
  inner_map_map' a b := MulOpposite.unop_injective <| by
    simp [map_mul, map_star]

@[simp] theorem self_apply (γ : StarGrading A) (a : A) : self γ a = γ a := (rfl)

theorem mem_even_self {γ : StarGrading A} {a : A} : a ∈ (self γ).even ↔ a ∈ γ.even := by
  simp

theorem mem_odd_self {γ : StarGrading A} {a : A} : a ∈ (self γ).odd ↔ a ∈ γ.odd := by
  simp

end Self

/-! ### Graded adjointable operators -/

section Operator

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {γ : StarGrading A} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  (S : CStarModuleGrading γ E)

/-- A grading operator preserves norms. -/
@[simp] theorem norm_map (x : E) : ‖S x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_norm_inner_self (A := A), norm_eq_sqrt_norm_inner_self (A := A) (x := x),
    S.inner_map_map, ← StarGrading.coe_toStarAlgEquiv, StarAlgEquiv.norm_map]

/-- The grading operator as a linear isometric involution. -/
noncomputable def toLinearIsometryEquiv : E ≃ₗᵢ[ℂ] E where
  toLinearEquiv := LinearEquiv.ofInvolutive S.toLinearMap S.apply_apply
  norm_map' := S.norm_map

@[simp] theorem coe_toLinearIsometryEquiv : ⇑S.toLinearIsometryEquiv = S := (rfl)

/-- The grading operator of a graded Hilbert C⋆-module is continuous. -/
@[fun_prop]
protected theorem continuous : Continuous S := by
  simpa only [coe_toLinearIsometryEquiv] using S.toLinearIsometryEquiv.continuous

/-- The conjugate `S T S` of an adjointable operator, with adjoint `S T* S`. -/
private noncomputable def conj (T : AdjointableMap A E E) : AdjointableMap A E E where
  toContinuousLinearMap := (S.toLinearIsometryEquiv : E →L[ℂ] E).comp
    (T.toContinuousLinearMap.comp (S.toLinearIsometryEquiv : E →L[ℂ] E))
  adjoint' := (S.toLinearIsometryEquiv : E →L[ℂ] E).comp
    (T.adjoint.toContinuousLinearMap.comp (S.toLinearIsometryEquiv : E →L[ℂ] E))
  inner_map_eq' x y := by
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
      coe_toLinearIsometryEquiv, AdjointableMap.toContinuousLinearMap_apply]
    rw [S.inner_map_left (T (S x)) y, S.inner_map_right x (T.adjoint (S y))]
    exact congrArg γ (T.adjoint_inner_right (S x) (S y)).symm

private theorem conj_apply (T : AdjointableMap A E E) (x : E) : S.conj T x = S (T (S x)) := (rfl)

private theorem adjoint_conj_apply (T : AdjointableMap A E E) (x : E) :
    (S.conj T).adjoint x = S (T.adjoint (S x)) := by
  simp [conj]

private theorem conj_conj (T : AdjointableMap A E E) : S.conj (S.conj T) = T :=
  AdjointableMap.ext fun x ↦ by simp [conj_apply]

/-- The grading `T ↦ S T S` of the adjointable operators induced by a grading `S` of `E`. -/
noncomputable def operatorGrading : StarGrading (AdjointableMap A E E) where
  toStarAlgEquiv :=
    { toFun := S.conj
      invFun := S.conj
      left_inv := S.conj_conj
      right_inv := S.conj_conj
      map_mul' T U := AdjointableMap.ext fun x ↦ by
        simp [conj_apply, AdjointableMap.mul_def]
      map_add' T U := AdjointableMap.ext fun x ↦ by simp [conj_apply]
      map_smul' c T := AdjointableMap.ext fun x ↦ by simp [conj_apply]
      map_star' T := AdjointableMap.ext fun x ↦ by
        simp only [conj_apply, AdjointableMap.star_eq_adjoint, adjoint_conj_apply] }
  apply_apply' := S.conj_conj

@[simp] theorem operatorGrading_apply (T : AdjointableMap A E E) (x : E) :
    S.operatorGrading T x = S (T (S x)) := (rfl)

variable {S}

/-- An adjointable operator is even exactly when it commutes with the grading operator. -/
theorem mem_even_operatorGrading_iff {T : AdjointableMap A E E} :
    T ∈ S.operatorGrading.even ↔ ∀ x, T (S x) = S (T x) := by
  rw [StarGrading.mem_even]
  refine ⟨fun h x ↦ ?_, fun h ↦ AdjointableMap.ext fun x ↦ ?_⟩
  · have hx := DFunLike.congr_fun h (S x)
    rw [operatorGrading_apply, apply_apply] at hx
    exact hx.symm
  · rw [operatorGrading_apply, h, apply_apply]

/-- An adjointable operator is odd exactly when it anticommutes with the grading operator. -/
theorem mem_odd_operatorGrading_iff {T : AdjointableMap A E E} :
    T ∈ S.operatorGrading.odd ↔ ∀ x, T (S x) = -S (T x) := by
  rw [StarGrading.mem_odd]
  refine ⟨fun h x ↦ ?_, fun h ↦ AdjointableMap.ext fun x ↦ ?_⟩
  · have hx := DFunLike.congr_fun h (S x)
    rw [operatorGrading_apply, apply_apply, IsNegApply.neg_apply] at hx
    rw [hx, neg_neg]
  · have hx := h (S x)
    rw [apply_apply] at hx
    rw [operatorGrading_apply, IsNegApply.neg_apply, hx, neg_neg]

/-- An even operator maps even vectors to even vectors. -/
theorem apply_mem_even_of_mem_even {T : AdjointableMap A E E} (hT : T ∈ S.operatorGrading.even)
    {x : E} (hx : x ∈ S.even) : T x ∈ S.even := by
  rw [mem_even, ← mem_even_operatorGrading_iff.mp hT, mem_even.mp hx]

/-- An even operator maps odd vectors to odd vectors. -/
theorem apply_mem_odd_of_mem_even_of_mem_odd {T : AdjointableMap A E E}
    (hT : T ∈ S.operatorGrading.even) {x : E} (hx : x ∈ S.odd) : T x ∈ S.odd := by
  rw [mem_odd, ← mem_even_operatorGrading_iff.mp hT, mem_odd.mp hx, map_neg]

/-- An odd operator maps even vectors to odd vectors. -/
theorem apply_mem_odd_of_mem_odd_of_mem_even {T : AdjointableMap A E E}
    (hT : T ∈ S.operatorGrading.odd) {x : E} (hx : x ∈ S.even) : T x ∈ S.odd := by
  rw [mem_odd, ← neg_eq_iff_eq_neg, ← mem_odd_operatorGrading_iff.mp hT, mem_even.mp hx]

/-- An odd operator maps odd vectors to even vectors. -/
theorem apply_mem_even_of_mem_odd {T : AdjointableMap A E E} (hT : T ∈ S.operatorGrading.odd)
    {x : E} (hx : x ∈ S.odd) : T x ∈ S.even := by
  rw [mem_even, ← neg_neg (S (T x)), ← mem_odd_operatorGrading_iff.mp hT, mem_odd.mp hx,
    map_neg, neg_neg]

variable (S)

/-- A grading and its opposite induce the same grading of the adjointable operators. -/
@[simp] theorem operatorGrading_neg : (-S).operatorGrading = S.operatorGrading :=
  StarGrading.ext fun T ↦ AdjointableMap.ext fun x ↦ by simp

/-- The trivial grading of `E` induces the trivial grading of the adjointable operators. -/
@[simp] theorem operatorGrading_trivial :
    (trivial A E).operatorGrading = StarGrading.trivial (AdjointableMap A E E) :=
  StarGrading.ext fun _ ↦ AdjointableMap.ext fun _ ↦ by simp

/-- Conjugating a rank-one operator by the grading: `S θ_{x,y} S = θ_{S x, S y}`. -/
@[simp] theorem operatorGrading_rankOne (x y : E) :
    S.operatorGrading (AdjointableMap.rankOne A x y) = AdjointableMap.rankOne A (S x) (S y) :=
  AdjointableMap.ext fun z ↦ by
    rw [operatorGrading_apply, AdjointableMap.rankOne_apply, AdjointableMap.rankOne_apply,
      S.map_smul_coeff, ← S.inner_map_map, apply_apply]

/-- The grading carries a Parseval frame to a Parseval frame: if `∑ i, θ_{ξ i, ξ i}` converges
strongly to the identity, so does `∑ i, θ_{S (ξ i), S (ξ i)}`. -/
theorem hasSum_rankOne_apply {ι : Type*} {ξ : ι → E}
    (hsum : ∀ x, HasSum (fun i ↦ AdjointableMap.rankOne A (ξ i) (ξ i) x) x) (x : E) :
    HasSum (fun i ↦ AdjointableMap.rankOne A (S (ξ i)) (S (ξ i)) x) x := by
  have h := (hsum (S x)).map S.toLinearIsometryEquiv S.toLinearIsometryEquiv.continuous
  simp only [coe_toLinearIsometryEquiv, S.apply_apply] at h
  refine h.congr_fun fun i ↦ ?_
  rw [Function.comp_apply, ← operatorGrading_rankOne, operatorGrading_apply]

/-- The rank-one operator `θ_{x,y}` of two even vectors is even. -/
theorem rankOne_mem_even_of_mem_even {x y : E} (hx : x ∈ S.even) (hy : y ∈ S.even) :
    AdjointableMap.rankOne A x y ∈ S.operatorGrading.even := by
  rw [StarGrading.mem_even, operatorGrading_rankOne, mem_even.mp hx, mem_even.mp hy]

/-- The rank-one operator `θ_{x,y}` of an even and an odd vector is odd. -/
theorem rankOne_mem_odd_of_mem_even_of_mem_odd {x y : E} (hx : x ∈ S.even) (hy : y ∈ S.odd) :
    AdjointableMap.rankOne A x y ∈ S.operatorGrading.odd := by
  rw [StarGrading.mem_odd, operatorGrading_rankOne, mem_even.mp hx, mem_odd.mp hy,
    AdjointableMap.rankOne_neg_right]

/-- The rank-one operator `θ_{x,y}` of an odd and an even vector is odd. -/
theorem rankOne_mem_odd_of_mem_odd_of_mem_even {x y : E} (hx : x ∈ S.odd) (hy : y ∈ S.even) :
    AdjointableMap.rankOne A x y ∈ S.operatorGrading.odd := by
  rw [StarGrading.mem_odd, operatorGrading_rankOne, mem_odd.mp hx, mem_even.mp hy,
    AdjointableMap.rankOne_neg_left]

/-- The rank-one operator `θ_{x,y}` of two odd vectors is even. -/
theorem rankOne_mem_even_of_mem_odd {x y : E} (hx : x ∈ S.odd) (hy : y ∈ S.odd) :
    AdjointableMap.rankOne A x y ∈ S.operatorGrading.even := by
  rw [StarGrading.mem_even, operatorGrading_rankOne, mem_odd.mp hx, mem_odd.mp hy,
    AdjointableMap.rankOne_neg_left, AdjointableMap.rankOne_neg_right, neg_neg]

/-- The grading operator conjugates adjointable operators isometrically. -/
@[simp] theorem norm_operatorGrading (T : AdjointableMap A E E) :
    ‖S.operatorGrading T‖ = ‖T‖ := by
  rw [AdjointableMap.norm_def, AdjointableMap.norm_def]
  exact (ContinuousLinearMap.opNorm_linearIsometryEquiv_comp _ _).trans
    (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _)

/-- The grading of the adjointable operators preserves the module-compact operators. -/
theorem operatorGrading_mem_compactOperator {T : AdjointableMap A E E}
    (hT : T ∈ AdjointableMap.compactOperator A E E) :
    S.operatorGrading T ∈ AdjointableMap.compactOperator A E E := by
  let f : AdjointableMap A E E →L[ℂ] AdjointableMap A E E :=
    (S.operatorGrading.toStarAlgEquiv.toLinearEquiv.toLinearMap).mkContinuous 1 fun U ↦ by
      simp [norm_operatorGrading]
  exact AdjointableMap.map_mem_compactOperator f.toLinearMap f.continuous
    (fun x y ↦ by simp [f, operatorGrading_rankOne]) hT

/-- An adjointable operator is module-compact if and only if its grading is. -/
@[simp] theorem operatorGrading_mem_compactOperator_iff {T : AdjointableMap A E E} :
    S.operatorGrading T ∈ AdjointableMap.compactOperator A E E ↔
      T ∈ AdjointableMap.compactOperator A E E :=
  ⟨fun hT ↦ by simpa using S.operatorGrading_mem_compactOperator hT,
    S.operatorGrading_mem_compactOperator⟩

end Operator

/-! ### Transport along module unitaries -/

section Map

variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [Norm A] {γ : StarGrading A} {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [SMul A G] [CStarModule A G]

/-- The grading `x ↦ U (S (U⁻¹ x))` of `F` transported from a grading `S` of `E` along a module
unitary `U : E → F`. -/
noncomputable def map (U : CStarModuleUnitary A E F) (S : CStarModuleGrading γ E) :
    CStarModuleGrading γ F where
  toLinearMap := U.toLinearIsometryEquiv.toLinearEquiv.toLinearMap ∘ₗ S.toLinearMap ∘ₗ
    U.symm.toLinearIsometryEquiv.toLinearEquiv.toLinearMap
  apply_apply' x := by simp
  map_smul_coeff' a x := by simp
  inner_map_map' x y := by simp

@[simp]
theorem map_apply (U : CStarModuleUnitary A E F) (S : CStarModuleGrading γ E) (x : F) :
    S.map U x = U (S (U.symm x)) := (rfl)

@[simp]
theorem map_refl (S : CStarModuleGrading γ E) : S.map (.refl A E) = S :=
  ext fun _ ↦ by simp

theorem map_map (U : CStarModuleUnitary A E F) (V : CStarModuleUnitary A F G)
    (S : CStarModuleGrading γ E) : (S.map U).map V = S.map (U.trans V) :=
  ext fun _ ↦ by simp [CStarModuleUnitary.symm_trans]

/-- Transporting the opposite grading gives the opposite of the transported grading. -/
@[simp]
theorem map_neg (U : CStarModuleUnitary A E F) (S : CStarModuleGrading γ E) :
    (-S).map U = -S.map U :=
  ext fun _ ↦ by simp

/-- Transporting the trivial grading gives the trivial grading. -/
@[simp]
theorem map_trivial (U : CStarModuleUnitary A E F) : (trivial A E).map U = trivial A F :=
  ext fun _ ↦ by simp

/-- The even vectors of the transported grading are the images under `U` of the even vectors. -/
theorem even_map (U : CStarModuleUnitary A E F) (S : CStarModuleGrading γ E) :
    (S.map U).even = S.even.map U.toLinearIsometryEquiv.toLinearEquiv.toLinearMap := by
  ext x
  simp [Submodule.mem_map_equiv, ← U.eq_symm_apply]

/-- The odd vectors of the transported grading are the images under `U` of the odd vectors. -/
theorem odd_map (U : CStarModuleUnitary A E F) (S : CStarModuleGrading γ E) :
    (S.map U).odd = S.odd.map U.toLinearIsometryEquiv.toLinearEquiv.toLinearMap := by
  ext x
  simp [Submodule.mem_map_equiv, ← U.eq_symm_apply]

end Map

section MapOperator

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {γ : StarGrading A} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

/-- Conjugation by a module unitary intertwines the gradings of the adjointable operators induced
by a grading and by its transport. -/
@[simp]
theorem operatorGrading_map (U : CStarModuleUnitary A E F) (S : CStarModuleGrading γ E)
    (T : AdjointableMap A E E) :
    (S.map U).operatorGrading (U.conjStarAlgEquiv T) =
      U.conjStarAlgEquiv (S.operatorGrading T) :=
  AdjointableMap.ext fun _ ↦ by simp

/-- Conjugation by a module unitary carries the even operators of a grading to the even operators
of its transport. -/
theorem conjStarAlgEquiv_mem_even_operatorGrading_map_iff (U : CStarModuleUnitary A E F)
    (S : CStarModuleGrading γ E) {T : AdjointableMap A E E} :
    U.conjStarAlgEquiv T ∈ (S.map U).operatorGrading.even ↔ T ∈ S.operatorGrading.even := by
  simp only [StarGrading.mem_even, operatorGrading_map, EmbeddingLike.apply_eq_iff_eq]

/-- Conjugation by a module unitary carries the odd operators of a grading to the odd operators
of its transport. -/
theorem conjStarAlgEquiv_mem_odd_operatorGrading_map_iff (U : CStarModuleUnitary A E F)
    (S : CStarModuleGrading γ E) {T : AdjointableMap A E E} :
    U.conjStarAlgEquiv T ∈ (S.map U).operatorGrading.odd ↔ T ∈ S.operatorGrading.odd := by
  simp only [StarGrading.mem_odd, operatorGrading_map, ← _root_.map_neg,
    EmbeddingLike.apply_eq_iff_eq]

end MapOperator

/-! ### Gradings by self-adjoint unitaries -/

section SelfAdjointUnitary

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- The grading `x ↦ u x` of a Hilbert C⋆-module `E` over the trivially graded `A` given by a
self-adjoint unitary adjointable operator `u`. -/
noncomputable def ofSelfAdjointUnitary (u : unitary (AdjointableMap A E E))
    (hu : IsSelfAdjoint (u : AdjointableMap A E E)) :
    CStarModuleGrading (StarGrading.trivial A) E where
  toLinearMap := (u : AdjointableMap A E E).toContinuousLinearMap.toLinearMap
  apply_apply' x := by
    simpa using DFunLike.congr_fun (Unitary.coe_mul_self_of_isSelfAdjoint u hu) x
  map_smul_coeff' a x := by simp [AdjointableMap.map_smul_coeff]
  inner_map_map' x y := by
    simpa using (AdjointableMap.mem_unitary_iff.mp u.property).2 x y

@[simp]
theorem ofSelfAdjointUnitary_apply (u : unitary (AdjointableMap A E E))
    (hu : IsSelfAdjoint (u : AdjointableMap A E E)) (x : E) :
    ofSelfAdjointUnitary u hu x = (u : AdjointableMap A E E) x :=
  (rfl)

/-- The grading of the adjointable operators induced by the grading of a self-adjoint unitary `u`
is the inner grading of `L(E)` by `u`. -/
@[simp]
theorem operatorGrading_ofSelfAdjointUnitary [StarOrderedRing A]
    (u : unitary (AdjointableMap A E E)) (hu : IsSelfAdjoint (u : AdjointableMap A E E)) :
    (ofSelfAdjointUnitary u hu).operatorGrading = StarGrading.ofSelfAdjointUnitary u hu :=
  StarGrading.ext fun T ↦ AdjointableMap.ext fun x ↦ by
    simp [StarGrading.ofSelfAdjointUnitary_apply]

end SelfAdjointUnitary

end CStarModuleGrading

/-! ### Graded commutators with a left action -/

namespace StarGrading

variable {A D F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalRing D] [StarRing D] [Module ℂ D]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  {γ : StarGrading D} {φ : D →⋆ₙₐ[ℂ] AdjointableMap A F F} {T : AdjointableMap A F F}

/-- If the graded commutators `T φ(d) - φ(γ d) T` of an adjointable operator `T` with a
`⋆`-homomorphism `φ : D → L_A(F)` are module-compact, so are those of `T*`. -/
theorem adjoint_mul_sub_mul_adjoint_mem_compactOperator
    (hT : ∀ d, T * φ d - φ (γ d) * T ∈ AdjointableMap.compactOperator A F F) (d : D) :
    T.adjoint * φ d - φ (γ d) * T.adjoint ∈ AdjointableMap.compactOperator A F F := by
  have h := AdjointableMap.adjoint_mem_compactOperator (hT (γ (star d)))
  simp only [← AdjointableMap.star_eq_adjoint, star_sub, star_mul, ← map_star, star_star,
    γ.apply_apply] at h
  rw [← AdjointableMap.star_eq_adjoint, ← neg_sub]
  exact neg_mem h

end StarGrading

end TauCeti
