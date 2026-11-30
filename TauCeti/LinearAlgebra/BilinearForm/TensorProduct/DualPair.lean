/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# The orthogonal–symplectic dual pair

Let `b` be a bilinear form on `V` and `ω` one on `W`, over a field `K`, and give `V ⊗ W` the
tensor product form `b ⊗ ω`, `(v ⊗ w, v' ⊗ w') ↦ b(v, v') ω(w, w')`. For symmetric `b` and
alternating `ω` it is alternating (`LinearMap.BilinForm.IsSymm.tmul_isAlt`), and for finite
dimensional `V`, `W` and nondegenerate `b`, `ω` it is nondegenerate
(`LinearMap.BilinForm.Nondegenerate.tmul`): its Gram matrix in a product basis is the Kronecker
product of the Gram matrices.

The tensor action `(g, h) ↦ g ⊗ h` maps the product of the isometry groups of `b` and `ω` into
the isometry group of `b ⊗ ω` (`LinearMap.BilinForm.orthogonalSymplecticEmbedding`). For `b`
symmetric and `ω` alternating, this is the map `O(V) × Sp(W) → Sp(V ⊗ W)` of the
orthogonal–symplectic dual pair. The images of the two factors commute. For nonzero `V` and `W`
its kernel consists of the scalar pairs `(a, a⁻¹)` lying in both groups
(`LinearMap.BilinForm.mem_ker_orthogonalSymplecticEmbedding_iff`), because `g ⊗ h = 1` forces
`g` and `h` to be scalars (`TensorProduct.congr_eq_refl_iff`). In particular `(-1, -1)` acts
trivially.

Tensoring two alternating forms instead gives a symmetric form, which is not alternating:
`(ω ⊗ ω)(x ⊗ y - y ⊗ x, x ⊗ y - y ⊗ x) = 2 ω(x, y)²`
(`LinearMap.BilinForm.tmul_apply_tmul_sub_tmul_self`).

## Main definitions

* `LinearMap.BilinForm.orthogonalSymplecticEmbedding`: the tensor action of the product of the
  isometry groups on `V ⊗ W`.

## Main results

* `LinearMap.BilinForm.toMatrix_tmul`: the Gram matrix of `b ⊗ ω` is a Kronecker product.
* `LinearMap.BilinForm.Nondegenerate.tmul`: tensor products of nondegenerate forms are
  nondegenerate.
* `TensorProduct.congr_eq_refl_iff`: `g ⊗ h = 1` exactly when `g = a` and `h = a⁻¹` for a unit
  scalar `a`, for nonzero factors.
* `LinearMap.BilinForm.commute_orthogonalSymplecticEmbedding`: the two factors commute.
* `LinearMap.BilinForm.mem_ker_orthogonalSymplecticEmbedding_iff`: the kernel is the scalar
  pairs `(a, a⁻¹)`.

## References

* S. Kudla, *Notes on the local theta correspondence* (1996), II.1.
-/

public section

open Module TensorProduct
open scoped Kronecker
open LinearMap (BilinForm)

namespace TensorProduct

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- For nonzero vector spaces `V` and `W`, the tensor product `g ⊗ h` of two automorphisms is the
identity exactly when `g` and `h` are mutually inverse scalars. -/
theorem congr_eq_refl_iff [Nontrivial V] [Nontrivial W] {g : V ≃ₗ[K] V} {h : W ≃ₗ[K] W} :
    TensorProduct.congr g h = LinearEquiv.refl K (V ⊗[K] W) ↔
      ∃ a : Kˣ, (∀ v, g v = (a : K) • v) ∧ ∀ w, h w = (a : K)⁻¹ • w := by
  refine ⟨fun hgh ↦ ?_, fun ⟨a, hg, hh⟩ ↦ ?_⟩
  · have key : ∀ v w, g v ⊗ₜ[K] h w = v ⊗ₜ w := fun v w ↦ by
      simpa using congr($hgh (v ⊗ₜ w))
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    obtain ⟨φ, hφ⟩ := Projective.exists_dual_eq_one K hv₀
    obtain ⟨χ, hχ⟩ := Projective.exists_dual_eq_one K hw₀
    -- Contract the first and the second factor against `φ` and `χ`.
    have hh : ∀ w, φ (g v₀) • h w = w := fun w ↦ by
      simpa [hφ] using congr(TensorProduct.lid K W (TensorProduct.map φ LinearMap.id $(key v₀ w)))
    have hg : ∀ v, χ (h w₀) • g v = v := fun v ↦ by
      simpa [hχ] using congr(TensorProduct.rid K V (TensorProduct.map LinearMap.id χ $(key v w₀)))
    set c := φ (g v₀)
    set d := χ (h w₀)
    have hc : c ≠ 0 := fun h0 ↦ hw₀ (by simpa [h0] using (hh w₀).symm)
    have hd : d ≠ 0 := fun h0 ↦ hv₀ (by simpa [h0] using (hg v₀).symm)
    have hg' : ∀ v, g v = d⁻¹ • v := fun v ↦ by
      conv_rhs => rw [← hg v]
      rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
    have hh' : ∀ w, h w = c⁻¹ • w := fun w ↦ by
      conv_rhs => rw [← hh w]
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    -- The two scalars are mutually inverse, since `v₀ ⊗ w₀ ≠ 0`.
    have hdc : d = c⁻¹ := by
      have h1 := key v₀ w₀
      rw [hg', hh', smul_tmul_smul] at h1
      have h2 := congr(TensorProduct.lid K K (TensorProduct.map φ χ $h1))
      simp only [map_smul, map_tmul, lid_tmul, hφ, hχ, smul_eq_mul, mul_one] at h2
      exact (inv_mul_eq_one₀ hd).mp h2
    refine ⟨Units.mk0 _ (inv_ne_zero hd), fun v ↦ by rw [Units.val_mk0, hg'], fun w ↦ ?_⟩
    rw [Units.val_mk0, inv_inv, hh', hdc]
  · refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun v w ↦ ?_)
    simp only [LinearEquiv.coe_coe, congr_tmul, LinearEquiv.refl_apply, hg, hh]
    rw [smul_tmul_smul, mul_inv_cancel₀ a.ne_zero, one_smul]

end TensorProduct

namespace LinearMap.BilinForm

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The tensor product form on pure tensors. -/
theorem tmul_apply_tmul (b : BilinForm K V) (ω : BilinForm K W) (v v' : V) (w w' : W) :
    b.tmul ω (v ⊗ₜ w) (v' ⊗ₜ w') = b v v' * ω w w' := by
  rw [BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

/-- **Check.** The tensor square of an alternating form is not alternating:
`(ω ⊗ ω)(x ⊗ y - y ⊗ x, x ⊗ y - y ⊗ x) = 2 ω(x, y)²`. For the standard form on `K²` and the
standard basis this is `2`. -/
theorem tmul_apply_tmul_sub_tmul_self {ω : BilinForm K W} (hω : ω.IsAlt) (x y : W) :
    ω.tmul ω (x ⊗ₜ y - y ⊗ₜ x) (x ⊗ₜ y - y ⊗ₜ x) = 2 * ω x y ^ 2 := by
  have hyx : ω y x = -ω x y := (LinearMap.IsAlt.neg hω x y).symm
  simp only [map_sub, LinearMap.sub_apply, tmul_apply_tmul, hω.self_eq_zero, hyx]
  ring

/-- The Gram matrix of a tensor product of bilinear forms in a product basis is the Kronecker
product of the Gram matrices. -/
theorem toMatrix_tmul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b₁ : Basis ι K V) (b₂ : Basis κ K W) (b : BilinForm K V) (ω : BilinForm K W) :
    BilinForm.toMatrix (b₁.tensorProduct b₂) (b.tmul ω) =
      BilinForm.toMatrix b₁ b ⊗ₖ BilinForm.toMatrix b₂ ω := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [BilinForm.toMatrix_apply, Basis.tensorProduct_apply, mul_comm]

/-- The tensor product of nondegenerate bilinear forms on finite-dimensional spaces is
nondegenerate. -/
theorem Nondegenerate.tmul [FiniteDimensional K V] [FiniteDimensional K W]
    {b : BilinForm K V} {ω : BilinForm K W} (hb : b.Nondegenerate) (hω : ω.Nondegenerate) :
    (b.tmul ω).Nondegenerate := by
  classical
  let b₁ := Module.finBasis K V
  let b₂ := Module.finBasis K W
  refine (nondegenerate_iff_det_ne_zero (b₁.tensorProduct b₂)).mpr ?_
  rw [toMatrix_tmul, Matrix.det_kronecker]
  replace hb := (nondegenerate_iff_det_ne_zero b₁).mp hb
  replace hω := (nondegenerate_iff_det_ne_zero b₂).mp hω
  exact mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hω)

variable (b : BilinForm K V) (ω : BilinForm K W)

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
`b ⊗ ω`. For symmetric `b` and alternating `ω` this is `O(V) × Sp(W) → Sp(V ⊗ W)`. -/
noncomputable def orthogonalSymplecticEmbedding :
    b.isometryGroup × ω.isometryGroup →* (b.tmul ω).isometryGroup where
  toFun p :=
    ⟨TensorProduct.congr p.1 p.2, congr_mem_isometryGroup_tmul b ω p.1.property p.2.property⟩
  map_one' := Subtype.ext <| LinearEquiv.toLinearMap_injective <|
    TensorProduct.ext' fun _ _ ↦ rfl
  map_mul' _ _ := Subtype.ext <| LinearEquiv.toLinearMap_injective <|
    TensorProduct.ext' fun _ _ ↦ rfl

@[simp]
theorem orthogonalSymplecticEmbedding_apply_tmul (p : b.isometryGroup × ω.isometryGroup)
    (v : V) (w : W) :
    (orthogonalSymplecticEmbedding b ω p : V ⊗[K] W ≃ₗ[K] V ⊗[K] W) (v ⊗ₜ w) =
      (p.1 : V ≃ₗ[K] V) v ⊗ₜ (p.2 : W ≃ₗ[K] W) w := by
  rw [orthogonalSymplecticEmbedding]
  rfl

/-- The images of the two factors of the dual pair commute. -/
theorem commute_orthogonalSymplecticEmbedding (g : b.isometryGroup) (h : ω.isometryGroup) :
    Commute (orthogonalSymplecticEmbedding b ω (g, 1))
      (orthogonalSymplecticEmbedding b ω (1, h)) :=
  (Commute.prod (Commute.one_right g) (Commute.one_left h)).map _

/-- **Kernel of the dual pair.** For nonzero `V` and `W`, `(g, h)` acts trivially on `V ⊗ W`
exactly when `g = a` and `h = a⁻¹` for a unit scalar `a`. -/
theorem mem_ker_orthogonalSymplecticEmbedding_iff [Nontrivial V] [Nontrivial W]
    (p : b.isometryGroup × ω.isometryGroup) :
    p ∈ (orthogonalSymplecticEmbedding b ω).ker ↔
      ∃ a : Kˣ, (∀ v, (p.1 : V ≃ₗ[K] V) v = (a : K) • v) ∧
        ∀ w, (p.2 : W ≃ₗ[K] W) w = (a : K)⁻¹ • w := by
  rw [MonoidHom.mem_ker, ← TensorProduct.congr_eq_refl_iff, Subtype.ext_iff]
  rfl

/-- **Check.** The pair `(-1, -1)` acts trivially on `V ⊗ W`. -/
theorem neg_one_mem_ker_orthogonalSymplecticEmbedding :
    (⟨LinearEquiv.neg K, LinearMap.mem_isometryGroup_iff.mpr fun x y ↦ by simp⟩,
      ⟨LinearEquiv.neg K, LinearMap.mem_isometryGroup_iff.mpr fun x y ↦ by simp⟩) ∈
      (orthogonalSymplecticEmbedding b ω).ker := by
  rw [MonoidHom.mem_ker]
  refine Subtype.ext <| LinearEquiv.toLinearMap_injective <| TensorProduct.ext' fun v w ↦ ?_
  simp [orthogonalSymplecticEmbedding, neg_tmul, tmul_neg]

end LinearMap.BilinForm
