/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.LinearAlgebra.TensorProduct.Congr

/-!
# The orthogonal–symplectic dual pair

Let `b` be a bilinear form on `V` and `ω` one on `W`, and give `V ⊗ W` the tensor product form
`b ⊗ ω`, `(v ⊗ w, v' ⊗ w') ↦ b(v, v') ω(w, w')`. For symmetric `b` and alternating `ω` it is
alternating (`LinearMap.BilinForm.IsSymm.tmul_isAlt`), and for nondegenerate `b`, `ω` on
finite-dimensional vector spaces it is nondegenerate (`LinearMap.BilinForm.Nondegenerate.tmul`).

The tensor action `(g, h) ↦ g ⊗ h` maps the product of the isometry groups of `b` and `ω` into
the isometry group of `b ⊗ ω` (`LinearMap.BilinForm.orthogonalSymplecticEmbedding`). For `b`
symmetric and `ω` alternating, both nondegenerate on finite-dimensional vector spaces, this is
the map `O(V) × Sp(W) → Sp(V ⊗ W)` of the orthogonal–symplectic dual pair. It is called an
embedding by convention, but it is not injective. The images of the two factors commute. Over a
field and for nonzero `V` and `W`, its kernel consists of the scalar pairs `(a, a⁻¹)` lying in
both groups (`LinearMap.BilinForm.mem_ker_orthogonalSymplecticEmbedding_iff`), because
`g ⊗ h = 1` forces `g` and `h` to be scalars (`TensorProduct.congr_eq_refl_iff`). In particular
`(-1, -1)` acts trivially.

Tensoring two alternating forms instead gives a symmetric form
(`LinearMap.BilinForm.IsAlt.tmul_isSymm`), and it pairs `x ⊗ y - y ⊗ x` with itself to
`2 ω(x, y)²` (`LinearMap.BilinForm.tmul_apply_tmul_sub_tmul_self`). So when `2 ≠ 0` and
`ω(x, y) ≠ 0` this form is not alternating.

## Main definitions

* `LinearMap.BilinForm.orthogonalSymplecticEmbedding`: the tensor action of the product of the
  isometry groups on `V ⊗ W`.

## Main results

* `LinearMap.BilinForm.commute_orthogonalSymplecticEmbedding`: the two factors commute.
* `LinearMap.BilinForm.mem_ker_orthogonalSymplecticEmbedding_iff`: the kernel is the scalar
  pairs `(a, a⁻¹)`.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), II.1.
-/

public section

open TensorProduct
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

section CommSemiring

variable {K V W : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W]
  [Module K W] (b : BilinForm K V) (ω : BilinForm K W)

/-- The tensor product of two isometries is an isometry of the tensor product form. -/
theorem congr_mem_isometryGroup_tmul {g : V ≃ₗ[K] V} {h : W ≃ₗ[K] W}
    (hg : g ∈ b.isometryGroup) (hh : h ∈ ω.isometryGroup) :
    TensorProduct.congr g h ∈ (b.tmul ω).isometryGroup := by
  have : (b.tmul ω).compl₁₂ (TensorProduct.congr g h).toLinearMap
      (TensorProduct.congr g h).toLinearMap = b.tmul ω := by
    refine TensorProduct.ext' fun v w ↦ TensorProduct.ext' fun v' w' ↦ ?_
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, congr_tmul, tmul_apply_tmul,
      LinearMap.mem_isometryGroup_iff.mp hg, LinearMap.mem_isometryGroup_iff.mp hh]
  exact LinearMap.mem_isometryGroup_iff.mpr fun x y ↦ congr($this x y)

/-- The **orthogonal–symplectic embedding**: the tensor action `(g, h) ↦ g ⊗ h` of the product of
the isometry groups of `b` and `ω` on `V ⊗ W`, as a homomorphism into the isometry group of
`b ⊗ ω`. For symmetric `b` and alternating `ω`, both nondegenerate on finite-dimensional vector
spaces, this is `O(V) × Sp(W) → Sp(V ⊗ W)`. The name is conventional: the map is not injective,
since `(-1, -1)` lies in its kernel. -/
noncomputable def orthogonalSymplecticEmbedding :
    b.isometryGroup × ω.isometryGroup →* (b.tmul ω).isometryGroup where
  toFun p :=
    ⟨TensorProduct.congr p.1 p.2, congr_mem_isometryGroup_tmul b ω p.1.property p.2.property⟩
  map_one' := Subtype.ext TensorProduct.congr_refl_refl
  map_mul' _ _ := Subtype.ext (TensorProduct.congr_mul ..)

/-- The underlying automorphism of `orthogonalSymplecticEmbedding b ω p` is `p.1 ⊗ p.2`. -/
@[simp]
theorem coe_orthogonalSymplecticEmbedding (p : b.isometryGroup × ω.isometryGroup) :
    (orthogonalSymplecticEmbedding b ω p : V ⊗[K] W ≃ₗ[K] V ⊗[K] W) =
      TensorProduct.congr (p.1 : V ≃ₗ[K] V) (p.2 : W ≃ₗ[K] W) :=
  (rfl)

/-- The tensor action on pure tensors: `(g, h)` sends `v ⊗ w` to `g v ⊗ h w`. -/
theorem orthogonalSymplecticEmbedding_apply_tmul (p : b.isometryGroup × ω.isometryGroup)
    (v : V) (w : W) :
    (orthogonalSymplecticEmbedding b ω p : V ⊗[K] W ≃ₗ[K] V ⊗[K] W) (v ⊗ₜ w) =
      (p.1 : V ≃ₗ[K] V) v ⊗ₜ (p.2 : W ≃ₗ[K] W) w := by
  simp

/-- The images of the two factors of the dual pair commute. -/
theorem commute_orthogonalSymplecticEmbedding (g : b.isometryGroup) (h : ω.isometryGroup) :
    Commute (orthogonalSymplecticEmbedding b ω (g, 1))
      (orthogonalSymplecticEmbedding b ω (1, h)) :=
  (Commute.prod (Commute.one_right g) (Commute.one_left h)).map _

end CommSemiring

section CommRing

variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

/-- For an alternating form `ω`, the tensor square `ω ⊗ ω` pairs `x ⊗ y - y ⊗ x` with itself
to `2 ω(x, y)²`. -/
theorem tmul_apply_tmul_sub_tmul_self {ω : BilinForm K W} (hω : ω.IsAlt) (x y : W) :
    ω.tmul ω (x ⊗ₜ y - y ⊗ₜ x) (x ⊗ₜ y - y ⊗ₜ x) = 2 * ω x y ^ 2 := by
  have hyx : ω y x = -ω x y := (LinearMap.IsAlt.neg hω x y).symm
  simp only [map_sub, LinearMap.sub_apply, tmul_apply_tmul, hω.self_eq_zero, hyx]
  ring

variable (b : BilinForm K V) (ω : BilinForm K W)

/-- The pair `(-1, -1)` acts trivially on `V ⊗ W`. -/
theorem neg_one_mem_ker_orthogonalSymplecticEmbedding :
    (⟨LinearEquiv.neg K, b.neg_mem_isometryGroup⟩, ⟨LinearEquiv.neg K, ω.neg_mem_isometryGroup⟩) ∈
      (orthogonalSymplecticEmbedding b ω).ker := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_orthogonalSymplecticEmbedding]
  refine LinearEquiv.toLinearMap_injective <| TensorProduct.ext' fun v w ↦ ?_
  simp [neg_tmul, tmul_neg]

end CommRing

section Field

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (b : BilinForm K V) (ω : BilinForm K W)

/-- **Kernel of the dual pair.** For nonzero `V` and `W`, `(g, h)` acts trivially on `V ⊗ W`
exactly when `g = a` and `h = a⁻¹` for a unit scalar `a`. -/
theorem mem_ker_orthogonalSymplecticEmbedding_iff [Nontrivial V] [Nontrivial W]
    (p : b.isometryGroup × ω.isometryGroup) :
    p ∈ (orthogonalSymplecticEmbedding b ω).ker ↔
      ∃ a : Kˣ, (∀ v, (p.1 : V ≃ₗ[K] V) v = (a : K) • v) ∧
        ∀ w, (p.2 : W ≃ₗ[K] W) w = (a : K)⁻¹ • w := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_orthogonalSymplecticEmbedding, Subgroup.coe_one,
    LinearEquiv.one_eq_refl, TensorProduct.congr_eq_refl_iff]

end Field

end LinearMap.BilinForm
