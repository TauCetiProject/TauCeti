/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Restrict

/-!
# The Schur complement of a bilinear form

Let `B` be a bilinear form on a vector space `V` and `τ : V → X` a surjective linear map, thought of
as taking boundary or interface values. If `B` separates the finite-dimensional kernel of `τ` on the
left, every `x : X` has exactly one *harmonic extension* `E x : V`: it has `τ (E x) = x` and
`B (E x) w = 0` for all `w ∈ ker τ`. The *Schur complement* of `B` along `τ` is the form
`S x y = B (E x) (E y)` on `X`.

When `V` is a product and `τ` the projection onto one factor, this is the Schur complement of a
block matrix: for the matrix with blocks `A`, `B`, `C`, `D` it is `D - C A⁻¹ B`
(`Matrix.schurComplement_toBilin'_fromBlocks`). For a symmetric form that is nonnegative on `ker τ`,
`S x x` is the least value of `B v v` over all `v` with `τ v = x`. The equation `B u v = ℓ v` for
all `v` splits into the reduced equation `S (τ u) x = ℓ (E x)` on `X` and an equation on `ker τ`.
Elimination of the interior unknowns of a discretized elliptic problem has this form.

## Main definitions

* `LinearMap.BilinForm.harmonicExtension`: the extension `E`, as a linear map `X → V`.
* `LinearMap.BilinForm.schurComplement`: the form `S`.

## Main results

* `LinearMap.BilinForm.harmonicExtension_eq_iff`: the characterization of `E x`.
* `LinearMap.BilinForm.schurComplement_apply_apply`: `S x (τ v) = B (E x) v` for every `v`.
* `LinearMap.BilinForm.IsSymm.apply_self_eq_schurComplement_add`: the splitting
  `B v v = S (τ v) (τ v) + B w w`, where `w = v - E (τ v)`.
* `LinearMap.BilinForm.IsSymm.schurComplement_apply_self_le`: the minimum property.
* `LinearMap.BilinForm.IsSymm.forall_apply_eq_iff_schurComplement`: reduction of a variational
  equation to `X`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 7.5.
* A. Toselli and O. Widlund, *Domain Decomposition Methods – Algorithms and Theory*, Springer,
  2005, Section 4.3.
-/

public section

open Module

namespace LinearMap.BilinForm

variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
  (B : LinearMap.BilinForm K V) {τ : V →ₗ[K] X}

/-- The map `τ` restricts to a bijection from the vectors that are `B`-orthogonal to `ker τ` onto
its codomain. -/
private theorem bijective_domRestrict_orthogonalBilin_flip [FiniteDimensional K τ.ker]
    (hτ : Function.Surjective τ) (hB : ∀ w ∈ τ.ker, (∀ v ∈ τ.ker, B w v = 0) → w = 0) :
    Function.Bijective (τ.domRestrict (τ.ker.orthogonalBilin B.flip)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ Subtype.ext (hB v hv v.property), fun x ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hτ x
  -- Correct an arbitrary preimage by the solution of a variational problem on `ker τ`.
  obtain ⟨w, ⟨hw, hwv⟩, -⟩ := B.existsUnique_mem_forall_apply_eq τ.ker hB (B v)
  refine ⟨⟨v - w, fun z hz ↦ ?_⟩, ?_⟩
  · rw [flip_apply, map_sub₂, hwv z hz, sub_self]
  · rw [domRestrict_apply, map_sub, mem_ker.1 hw, sub_zero]

/-- The harmonic extension of a bilinear form `B` along a surjective linear map `τ : V → X`: the
linear map `E : X → V` with `τ (E x) = x` and `B (E x) w = 0` for all `w ∈ ker τ`. It exists and is
unique if `ker τ` is finite-dimensional and `B` separates it on the left. -/
noncomputable def harmonicExtension [FiniteDimensional K τ.ker] (hτ : Function.Surjective τ)
    (hB : ∀ w ∈ τ.ker, (∀ v ∈ τ.ker, B w v = 0) → w = 0) : X →ₗ[K] V :=
  (τ.ker.orthogonalBilin B.flip).subtype ∘ₗ
    (LinearEquiv.ofBijective _ (B.bijective_domRestrict_orthogonalBilin_flip hτ hB)).symm

section

variable [FiniteDimensional K τ.ker] (hτ : Function.Surjective τ)
  (hB : ∀ w ∈ τ.ker, (∀ v ∈ τ.ker, B w v = 0) → w = 0)

/-- The harmonic extension of `x` is a preimage of `x`. -/
@[simp]
theorem apply_harmonicExtension (x : X) : τ (B.harmonicExtension hτ hB x) = x :=
  (LinearEquiv.ofBijective _
    (B.bijective_domRestrict_orthogonalBilin_flip hτ hB)).apply_symm_apply x

/-- A harmonic extension is `B`-orthogonal to the kernel of `τ`. -/
theorem harmonicExtension_apply_eq_zero (x : X) {w : V} (hw : w ∈ τ.ker) :
    B (B.harmonicExtension hτ hB x) w = 0 :=
  ((LinearEquiv.ofBijective _
    (B.bijective_domRestrict_orthogonalBilin_flip hτ hB)).symm x).property w hw

/-- The harmonic extension of `x` is the only preimage of `x` that is `B`-orthogonal to the kernel
of `τ`. -/
theorem harmonicExtension_eq_iff {x : X} {v : V} :
    B.harmonicExtension hτ hB x = v ↔ τ v = x ∧ ∀ w ∈ τ.ker, B v w = 0 := by
  refine ⟨?_, fun ⟨hx, hv⟩ ↦ sub_eq_zero.1 (hB _ ?_ fun w hw ↦ ?_)⟩
  · rintro rfl
    exact ⟨B.apply_harmonicExtension hτ hB x, fun w ↦ B.harmonicExtension_apply_eq_zero hτ hB x⟩
  · rw [mem_ker, map_sub, apply_harmonicExtension, hx, sub_self]
  · rw [map_sub₂, B.harmonicExtension_apply_eq_zero hτ hB x hw, hv w hw, sub_self]

/-- The Schur complement of a bilinear form `B` along a surjective linear map `τ : V → X`: the form
`S x y = B (E x) (E y)` on `X`, where `E` is the harmonic extension. -/
noncomputable def schurComplement : LinearMap.BilinForm K X :=
  B.comp (B.harmonicExtension hτ hB) (B.harmonicExtension hτ hB)

/-- The Schur complement is the form `B` on harmonic extensions. -/
theorem schurComplement_apply (x y : X) :
    B.schurComplement hτ hB x y =
      B (B.harmonicExtension hτ hB x) (B.harmonicExtension hτ hB y) := (rfl)

/-- The second harmonic extension in `S x y = B (E x) (E y)` can be replaced by any preimage
of `y`. -/
@[simp]
theorem schurComplement_apply_apply (x : X) (v : V) :
    B.schurComplement hτ hB x (τ v) = B (B.harmonicExtension hτ hB x) v := by
  rw [schurComplement_apply, ← sub_eq_zero, ← map_sub]
  exact B.harmonicExtension_apply_eq_zero hτ hB x (by simp)

variable {B}

/-- The Schur complement of a symmetric form is symmetric. -/
theorem IsSymm.schurComplement (hs : B.IsSymm) : (B.schurComplement hτ hB).IsSymm :=
  ⟨fun x y ↦ by simpa only [schurComplement_apply] using hs.eq _ _⟩

/-- For a symmetric form, `B v v` is the sum of the value of the Schur complement at `τ v` and the
value of `B` at the difference of `v` and the harmonic extension of `τ v`. -/
theorem IsSymm.apply_self_eq_schurComplement_add (hs : B.IsSymm) (v : V) :
    B v v = B.schurComplement hτ hB (τ v) (τ v) +
      B (v - B.harmonicExtension hτ hB (τ v)) (v - B.harmonicExtension hτ hB (τ v)) := by
  have h : B (B.harmonicExtension hτ hB (τ v)) (v - B.harmonicExtension hτ hB (τ v)) = 0 :=
    B.harmonicExtension_apply_eq_zero hτ hB _ (by simp)
  rw [schurComplement_apply_apply, map_sub₂, h, sub_zero, map_sub,
    hs.eq v (B.harmonicExtension hτ hB (τ v)), add_sub_cancel]

/-- **Reduction of a variational equation to the Schur complement.** For a symmetric form, `u`
solves `B u v = ℓ v` for all `v` if and only if it solves this equation for the `v` in the kernel
of `τ`, and `τ u` solves the equation of the Schur complement with the functional `ℓ ∘ E`. -/
theorem IsSymm.forall_apply_eq_iff_schurComplement (hs : B.IsSymm) {u : V} {ℓ : V →ₗ[K] K} :
    (∀ v, B u v = ℓ v) ↔
      (∀ x, B.schurComplement hτ hB (τ u) x = ℓ (B.harmonicExtension hτ hB x)) ∧
        ∀ w ∈ τ.ker, B u w = ℓ w := by
  have hS (x : X) :
      B.schurComplement hτ hB (τ u) x = B u (B.harmonicExtension hτ hB x) := by
    rw [(hs.schurComplement hτ hB).eq, schurComplement_apply_apply, hs.eq]
  simp only [hS]
  refine ⟨fun h ↦ ⟨fun x ↦ h _, fun w _ ↦ h w⟩, fun ⟨hE, hw⟩ v ↦ ?_⟩
  have h := hw (v - B.harmonicExtension hτ hB (τ v)) (by simp)
  rwa [map_sub, map_sub, hE, sub_left_inj] at h

end

section Order

variable [PartialOrder K] [IsOrderedAddMonoid K] {B} [FiniteDimensional K τ.ker]
  (hτ : Function.Surjective τ) (hB : ∀ w ∈ τ.ker, (∀ v ∈ τ.ker, B w v = 0) → w = 0)

/-- **The minimum property of the Schur complement.** If a symmetric form is nonnegative on the
kernel of `τ`, the value `S x x` is at most `B v v` for every preimage `v` of `x`. Equality holds
for the harmonic extension of `x`, by `LinearMap.BilinForm.schurComplement_apply`. -/
theorem IsSymm.schurComplement_apply_self_le (hs : B.IsSymm) (hn : ∀ w ∈ τ.ker, 0 ≤ B w w)
    (v : V) : B.schurComplement hτ hB (τ v) (τ v) ≤ B v v := by
  rw [hs.apply_self_eq_schurComplement_add hτ hB v]
  exact le_add_of_nonneg_right (hn _ (by simp))

end Order

end LinearMap.BilinForm

namespace Matrix

open LinearMap (BilinForm)

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The Schur complement of a block matrix.** For the bilinear form of a block matrix, the Schur
complement along the restriction to the second block of coordinates is the bilinear form of the
matrix `D - C A⁻¹ B`. The hypothesis `hB`, under which the left side is defined, says that `A` is
invertible. -/
theorem schurComplement_toBilin'_fromBlocks {A : Matrix m m K} (B : Matrix m n K)
    (C : Matrix n m K) (D : Matrix n n K)
    (hτ : Function.Surjective (LinearMap.funLeft K K (Sum.inr : n → m ⊕ n)))
    (hB : ∀ w ∈ (LinearMap.funLeft K K (Sum.inr : n → m ⊕ n)).ker,
      (∀ v ∈ (LinearMap.funLeft K K (Sum.inr : n → m ⊕ n)).ker,
        toBilin' (fromBlocks A B C D) w v = 0) → w = 0) :
    (toBilin' (fromBlocks A B C D)).schurComplement hτ hB = toBilin' (D - C * A⁻¹ * B) := by
  -- Vectors in the kernel of the restriction are supported on the first block.
  have hker {w : m ⊕ n → K} (hw : w ∈ (LinearMap.funLeft K K (Sum.inr : n → m ⊕ n)).ker) :
      w = Sum.elim (w ∘ Sum.inl) 0 := by
    ext (i | i)
    · rfl
    · exact congrFun hw i
  have hdet : IsUnit A.det := by
    refine isUnit_iff_ne_zero.2 fun h ↦ ?_
    obtain ⟨z, hz, hzA⟩ := exists_vecMul_eq_zero_iff.2 h
    refine hz (funext fun i ↦ congrFun (hB (Sum.elim z 0) (by ext; simp) fun v hv ↦ ?_) (.inl i))
    rw [hker hv, toBilin'_apply', dotProduct_mulVec, vecMul_fromBlocks]
    simp [hzA]
  refine LinearMap.ext₂ fun x y ↦ ?_
  have hE : (toBilin' (fromBlocks A B C D)).harmonicExtension hτ hB x =
      Sum.elim (-(x ᵥ* (C * A⁻¹))) x := by
    refine (BilinForm.harmonicExtension_eq_iff _ hτ hB).2 ⟨by ext; simp, fun w hw ↦ ?_⟩
    rw [hker hw, toBilin'_apply', dotProduct_mulVec, vecMul_fromBlocks]
    simp [neg_vecMul, vecMul_vecMul, Matrix.mul_assoc, nonsing_inv_mul A hdet]
  have hy : LinearMap.funLeft K K (Sum.inr : n → m ⊕ n) (Sum.elim 0 y) = y := by ext; simp
  conv_lhs => rw [← hy]
  rw [BilinForm.schurComplement_apply_apply, hE, toBilin'_apply', toBilin'_apply',
    dotProduct_mulVec, vecMul_fromBlocks, dotProduct_mulVec]
  simp [neg_vecMul, vecMul_vecMul, vecMul_sub, sub_dotProduct, neg_add_eq_sub]

end Matrix
