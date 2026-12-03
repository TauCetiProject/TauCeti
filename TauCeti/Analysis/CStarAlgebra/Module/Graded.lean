/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Grading.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.Self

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

* `TauCeti.StarGrading.op`: the grading of `Aᵐᵒᵖ` induced by a grading of `A`.
* `TauCeti.CStarModuleGrading γ E`: gradings of `E` over `(A, γ)`, coerced to functions; with
  `apply_apply`, `map_smul_coeff`, `inner_map_map`, and, over a C⋆-algebra, `norm_map` and the
  bounded operator `toContinuousLinearMap`.
* `TauCeti.CStarModuleGrading.even`, `odd`, `evenPart`, `oddPart`: even and odd vectors, the
  projections `x ↦ (x ± S x) / 2`, and the decomposition `isCompl_even_odd`, with the parity rules
  `smul_mem_even_of_mem_even`, `smul_mem_odd_of_mem_even`, `smul_mem_odd_of_mem_odd_of_mem_even`,
  `smul_mem_even_of_mem_odd`, `inner_mem_even_of_mem_even`, `inner_mem_odd_of_mem_even_of_mem_odd`,
  `inner_mem_odd_of_mem_odd_of_mem_even`, `inner_mem_even_of_mem_odd`.
* `TauCeti.CStarModuleGrading.trivial` (every vector even, for the trivial grading of `A`),
  `TauCeti.CStarModuleGrading.neg` (the opposite grading `-S`, which swaps even and odd vectors),
  and `TauCeti.CStarModuleGrading.self` (the right module `A` over itself graded by `γ`).
* `TauCeti.CStarModuleGrading.operatorGrading`: the grading `T ↦ S T S` of the adjointable
  operators, with `mem_even_operatorGrading_iff` (commuting with `S`),
  `mem_odd_operatorGrading_iff` (anticommuting with `S`), the action of homogeneous operators on
  homogeneous vectors, `operatorGrading_neg` (`E` and its opposite grade `L(E)` alike),
  `operatorGrading_rankOne` (`S θ_{x,y} S = θ_{S x, S y}`) and
  `operatorGrading_mem_compactOperator` (the grading preserves the module-compact operators).

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Definition 14.1.1 (graded C⋆-algebras).
-/

public section

open CStarModule MulOpposite

namespace TauCeti

/-! ### The opposite grading -/

namespace StarGrading

variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]

/-- The grading `op a ↦ op (γ a)` of `Aᵐᵒᵖ`, the coefficient algebra of right `A`-modules. -/
def op (γ : StarGrading A) : StarGrading Aᵐᵒᵖ where
  toStarAlgEquiv :=
    { toFun a := MulOpposite.op (γ (unop a))
      invFun a := MulOpposite.op (γ (unop a))
      left_inv a := by simp
      right_inv a := by simp
      map_mul' a b := by simp
      map_add' a b := by simp
      map_smul' c a := by simp
      map_star' a := by rw [MulOpposite.unop_star, map_star, MulOpposite.op_star] }
  apply_apply' a := by simp

@[simp] theorem op_apply (γ : StarGrading A) (a : Aᵐᵒᵖ) :
    γ.op a = MulOpposite.op (γ (unop a)) := (rfl)

@[simp] theorem op_trivial : (trivial A).op = trivial Aᵐᵒᵖ := ext fun _ ↦ by simp

end StarGrading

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

@[ext] theorem ext {S₁ S₂ : CStarModuleGrading γ E} (h : ∀ x, S₁ x = S₂ x) : S₁ = S₂ :=
  DFunLike.ext _ _ h

@[simp] theorem apply_apply (x : E) : S (S x) = x := S.apply_apply' x

theorem map_smul_coeff (a : A) (x : E) : S (a • x) = γ a • S x := S.map_smul_coeff' a x

theorem inner_map_map (x y : E) : inner A (S x) (S y) = γ (inner A x y) := S.inner_map_map' x y

/-- Moving the grading operator across the inner product: `⟪S x, y⟫_A = γ ⟪x, S y⟫_A`. -/
theorem inner_map_left (x y : E) : inner A (S x) y = γ (inner A x (S y)) := by
  rw [← S.inner_map_map, apply_apply]

/-- Moving the grading operator across the inner product: `⟪x, S y⟫_A = γ ⟪S x, y⟫_A`. -/
theorem inner_map_right (x y : E) : inner A x (S y) = γ (inner A (S x) y) := by
  rw [← S.inner_map_map, apply_apply]

theorem injective : Function.Injective S := Function.LeftInverse.injective S.apply_apply

theorem surjective : Function.Surjective S := fun x ↦ ⟨S x, S.apply_apply x⟩

/-- The coefficient action commutes with negation of vectors, without requiring a unit. -/
private theorem smul_neg' (a : A) (x : E) : a • (-x) = -(a • x) :=
  ext_inner_left (A := A) fun z ↦ by simp [inner_neg_right']

/-! #### Even and odd vectors -/

/-- The even vectors `{x | S x = x}`. -/
def even : Submodule ℂ E := LinearMap.eqLocus S.toLinearMap LinearMap.id

/-- The odd vectors `{x | S x = -x}`. -/
def odd : Submodule ℂ E := LinearMap.eqLocus S.toLinearMap (-LinearMap.id)

variable {S}

@[simp] theorem mem_even {x : E} : x ∈ S.even ↔ S x = x := by
  simp [even, LinearMap.mem_eqLocus]

@[simp] theorem mem_odd {x : E} : x ∈ S.odd ↔ S x = -x := by
  simp [odd, LinearMap.mem_eqLocus]

/-- A vector both even and odd vanishes. -/
theorem eq_zero_of_mem_even_of_mem_odd {x : E} (he : x ∈ S.even) (ho : x ∈ S.odd) : x = 0 := by
  have h : x = -x := (mem_even.mp he).symm.trans (mem_odd.mp ho)
  have h2 : (2 : ℂ) • x = 0 := by linear_combination (norm := module) h
  simpa using h2

/-- An even coefficient acting on an even vector gives an even vector. -/
theorem smul_mem_even_of_mem_even {a : A} {x : E} (ha : a ∈ γ.even) (hx : x ∈ S.even) :
    a • x ∈ S.even := by
  rw [mem_even, map_smul_coeff, StarGrading.mem_even.mp ha, mem_even.mp hx]

/-- An even coefficient acting on an odd vector gives an odd vector. -/
theorem smul_mem_odd_of_mem_even {a : A} {x : E} (ha : a ∈ γ.even) (hx : x ∈ S.odd) :
    a • x ∈ S.odd := by
  rw [mem_odd, map_smul_coeff, StarGrading.mem_even.mp ha, mem_odd.mp hx, smul_neg']

/-- An odd coefficient acting on an even vector gives an odd vector. -/
theorem smul_mem_odd_of_mem_odd_of_mem_even {a : A} {x : E} (ha : a ∈ γ.odd)
    (hx : x ∈ S.even) : a • x ∈ S.odd := by
  rw [mem_odd, map_smul_coeff, StarGrading.mem_odd.mp ha, mem_even.mp hx, CStarModule.neg_smul]

/-- An odd coefficient acting on an odd vector gives an even vector. -/
theorem smul_mem_even_of_mem_odd {a : A} {x : E} (ha : a ∈ γ.odd) (hx : x ∈ S.odd) :
    a • x ∈ S.even := by
  rw [mem_even, map_smul_coeff, StarGrading.mem_odd.mp ha, mem_odd.mp hx, CStarModule.neg_smul,
    smul_neg', neg_neg]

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

/-- The even part `(x + S x) / 2` of a vector. -/
noncomputable def evenPart : E →ₗ[ℂ] E := (2 : ℂ)⁻¹ • (LinearMap.id + S.toLinearMap)

/-- The odd part `(x - S x) / 2` of a vector. -/
noncomputable def oddPart : E →ₗ[ℂ] E := (2 : ℂ)⁻¹ • (LinearMap.id - S.toLinearMap)

theorem evenPart_apply (x : E) : S.evenPart x = (2 : ℂ)⁻¹ • (x + S x) := (rfl)

theorem oddPart_apply (x : E) : S.oddPart x = (2 : ℂ)⁻¹ • (x - S x) := (rfl)

theorem evenPart_mem_even (x : E) : S.evenPart x ∈ S.even := by
  rw [mem_even, evenPart_apply, map_smul, map_add, apply_apply, add_comm]

theorem oddPart_mem_odd (x : E) : S.oddPart x ∈ S.odd := by
  rw [mem_odd, oddPart_apply, map_smul, map_sub, apply_apply, ← smul_neg, neg_sub]

/-- Every vector is the sum of its even and odd parts. -/
@[simp] theorem evenPart_add_oddPart (x : E) : S.evenPart x + S.oddPart x = x := by
  rw [evenPart_apply, oddPart_apply]
  module

theorem evenPart_eq_self_of_mem_even {x : E} (hx : x ∈ S.even) : S.evenPart x = x := by
  rw [evenPart_apply, mem_even.mp hx]
  module

theorem oddPart_eq_self_of_mem_odd {x : E} (hx : x ∈ S.odd) : S.oddPart x = x := by
  rw [oddPart_apply, mem_odd.mp hx]
  module

theorem evenPart_eq_zero_of_mem_odd {x : E} (hx : x ∈ S.odd) : S.evenPart x = 0 := by
  rw [evenPart_apply, mem_odd.mp hx, add_neg_cancel, smul_zero]

theorem oddPart_eq_zero_of_mem_even {x : E} (hx : x ∈ S.even) : S.oddPart x = 0 := by
  rw [oddPart_apply, mem_even.mp hx, sub_self, smul_zero]

/-- The even and odd vectors of a graded module are complementary subspaces. -/
theorem isCompl_even_odd : IsCompl S.even S.odd where
  disjoint := Submodule.disjoint_def.mpr fun _ he ho ↦ eq_zero_of_mem_even_of_mem_odd he ho
  codisjoint := codisjoint_iff.mpr <| Submodule.eq_top_iff'.mpr fun x ↦
    Submodule.mem_sup.mpr ⟨_, S.evenPart_mem_even x, _, S.oddPart_mem_odd x,
      S.evenPart_add_oddPart x⟩

/-- The even/odd decomposition is unique: the even summand is the even part. -/
theorem evenPart_eq_of_add {x e o : E} (he : e ∈ S.even) (ho : o ∈ S.odd) (h : e + o = x) :
    S.evenPart x = e := by
  rw [← h, map_add, S.evenPart_eq_self_of_mem_even he, S.evenPart_eq_zero_of_mem_odd ho, add_zero]

/-- The even/odd decomposition is unique: the odd summand is the odd part. -/
theorem oddPart_eq_of_add {x e o : E} (he : e ∈ S.even) (ho : o ∈ S.odd) (h : e + o = x) :
    S.oddPart x = o := by
  rw [← h, map_add, S.oddPart_eq_zero_of_mem_even he, S.oddPart_eq_self_of_mem_odd ho, zero_add]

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
def neg : CStarModuleGrading γ E where
  toLinearMap := -S.toLinearMap
  apply_apply' x := by simp
  map_smul_coeff' a x := by simp [S.map_smul_coeff, smul_neg']
  inner_map_map' x y := by simp [inner_neg_left', inner_neg_right', S.inner_map_map]

@[simp] theorem neg_apply (x : E) : S.neg x = -S x := (rfl)

@[simp] theorem neg_neg : S.neg.neg = S := ext fun x ↦ by simp

@[simp] theorem even_neg : S.neg.even = S.odd := by
  ext x; simp [neg_eq_iff_eq_neg]

@[simp] theorem odd_neg : S.neg.odd = S.even := by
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
  inner_map_map' a b := by
    change MulOpposite.op (star (γ a) * γ b) = MulOpposite.op (γ (star a * b))
    rw [map_mul, map_star]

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

/-- The grading operator as a bounded operator. -/
noncomputable def toContinuousLinearMap : E →L[ℂ] E :=
  S.toLinearMap.mkContinuous 1 fun x ↦ by simp

@[simp] theorem coe_toContinuousLinearMap : ⇑S.toContinuousLinearMap = S := (rfl)

/-- The conjugate `S T S` of an adjointable operator, with adjoint `S T* S`. -/
private noncomputable def conj (T : AdjointableMap A E E) : AdjointableMap A E E where
  toContinuousLinearMap :=
    S.toContinuousLinearMap.comp (T.toContinuousLinearMap.comp S.toContinuousLinearMap)
  adjoint' :=
    S.toContinuousLinearMap.comp (T.adjoint.toContinuousLinearMap.comp S.toContinuousLinearMap)
  inner_map_eq' x y := by
    simp only [ContinuousLinearMap.comp_apply, coe_toContinuousLinearMap,
      AdjointableMap.toContinuousLinearMap_apply]
    rw [S.inner_map_left (T (S x)) y, S.inner_map_right x (T.adjoint (S y))]
    have h := T.inner_map_eq' (S x) (S y)
    rw [AdjointableMap.adjoint'_eq] at h
    exact congrArg γ h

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
    rw [hx, _root_.neg_neg]
  · have hx := h (S x)
    rw [apply_apply] at hx
    rw [operatorGrading_apply, IsNegApply.neg_apply, hx, _root_.neg_neg]

/-- An even operator maps even vectors to even vectors. -/
theorem apply_mem_even_of_mem_even {T : AdjointableMap A E E} (hT : T ∈ S.operatorGrading.even)
    {x : E} (hx : x ∈ S.even) : T x ∈ S.even := by
  rw [mem_even, ← mem_even_operatorGrading_iff.mp hT, mem_even.mp hx]

/-- An even operator maps odd vectors to odd vectors. -/
theorem apply_mem_odd_of_mem_even {T : AdjointableMap A E E} (hT : T ∈ S.operatorGrading.even)
    {x : E} (hx : x ∈ S.odd) : T x ∈ S.odd := by
  rw [mem_odd, ← mem_even_operatorGrading_iff.mp hT, mem_odd.mp hx, map_neg]

/-- An odd operator maps even vectors to odd vectors. -/
theorem apply_mem_odd_of_mem_odd_of_mem_even {T : AdjointableMap A E E}
    (hT : T ∈ S.operatorGrading.odd) {x : E} (hx : x ∈ S.even) : T x ∈ S.odd := by
  rw [mem_odd, ← neg_eq_iff_eq_neg, ← mem_odd_operatorGrading_iff.mp hT, mem_even.mp hx]

/-- An odd operator maps odd vectors to even vectors. -/
theorem apply_mem_even_of_mem_odd {T : AdjointableMap A E E} (hT : T ∈ S.operatorGrading.odd)
    {x : E} (hx : x ∈ S.odd) : T x ∈ S.even := by
  rw [mem_even, ← _root_.neg_neg (S (T x)), ← mem_odd_operatorGrading_iff.mp hT, mem_odd.mp hx,
    map_neg, _root_.neg_neg]

variable (S)

/-- A grading and its opposite induce the same grading of the adjointable operators. -/
@[simp] theorem operatorGrading_neg : S.neg.operatorGrading = S.operatorGrading :=
  StarGrading.ext fun T ↦ AdjointableMap.ext fun x ↦ by simp

/-- The trivial grading of `E` induces the trivial grading of the adjointable operators. -/
@[simp] theorem operatorGrading_trivial :
    (trivial A E).operatorGrading = StarGrading.trivial (AdjointableMap A E E) :=
  StarGrading.ext fun _ ↦ AdjointableMap.ext fun _ ↦ by simp

/-- Conjugating a rank-one operator by the grading: `S θ_{x,y} S = θ_{S x, S y}`. -/
theorem operatorGrading_rankOne (x y : E) :
    S.operatorGrading (AdjointableMap.rankOne A x y) = AdjointableMap.rankOne A (S x) (S y) :=
  AdjointableMap.ext fun z ↦ by
    rw [operatorGrading_apply, AdjointableMap.rankOne_apply, AdjointableMap.rankOne_apply,
      S.map_smul_coeff, ← S.inner_map_map, apply_apply]

/-- The rank-one operator `θ_{x,y}` of homogeneous vectors of the same parity is even. -/
theorem rankOne_mem_even_of_mem_even {x y : E} (hx : x ∈ S.even) (hy : y ∈ S.even) :
    AdjointableMap.rankOne A x y ∈ S.operatorGrading.even := by
  rw [StarGrading.mem_even, operatorGrading_rankOne, mem_even.mp hx, mem_even.mp hy]

/-- The rank-one operator `θ_{x,y}` of an even and an odd vector is odd. -/
theorem rankOne_mem_odd_of_mem_even_of_mem_odd {x y : E} (hx : x ∈ S.even) (hy : y ∈ S.odd) :
    AdjointableMap.rankOne A x y ∈ S.operatorGrading.odd := by
  rw [StarGrading.mem_odd, operatorGrading_rankOne, mem_even.mp hx, mem_odd.mp hy]
  exact AdjointableMap.ext fun z ↦ by
    simp [AdjointableMap.rankOne_apply]

/-- The grading operator conjugates adjointable operators isometrically. -/
@[simp] theorem norm_operatorGrading (T : AdjointableMap A E E) :
    ‖S.operatorGrading T‖ = ‖T‖ := by
  have hle : ∀ U : AdjointableMap A E E, ‖S.operatorGrading U‖ ≤ ‖U‖ := fun U ↦ by
    rw [AdjointableMap.norm_def, AdjointableMap.norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [AdjointableMap.toContinuousLinearMap_apply, operatorGrading_apply, norm_map]
    exact (U.toContinuousLinearMap.le_opNorm (S x)).trans_eq (by rw [norm_map])
  refine le_antisymm (hle T) ?_
  simpa using hle (S.operatorGrading T)

/-- The grading of the adjointable operators preserves the module-compact operators. -/
theorem operatorGrading_mem_compactOperator {T : AdjointableMap A E E}
    (hT : T ∈ AdjointableMap.compactOperator A E E) :
    S.operatorGrading T ∈ AdjointableMap.compactOperator A E E := by
  let f : AdjointableMap A E E →L[ℂ] AdjointableMap A E E :=
    (S.operatorGrading.toStarAlgEquiv.toLinearEquiv.toLinearMap).mkContinuous 1 fun U ↦ by
      simp [norm_operatorGrading]
  have hle : AdjointableMap.compactOperator A E E ≤
      (AdjointableMap.compactOperator A E E).comap f.toLinearMap := by
    rw [AdjointableMap.compactOperator_le_iff
      (AdjointableMap.isClosed_compactOperator.preimage f.continuous)]
    intro x y
    simp [f, operatorGrading_rankOne]
  exact hle hT

end Operator

end CStarModuleGrading

end TauCeti
