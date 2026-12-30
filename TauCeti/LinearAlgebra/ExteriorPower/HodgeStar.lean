/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.HodgeStar
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.BilinearForm.Isometry
import TauCeti.LinearAlgebra.ExteriorPower.ExteriorStar

/-!
# Functoriality and the square of the Hodge star

Let `M` be a finite free module over a commutative ring `R`, with a trivialisation
`vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R` of its top exterior power and a bilinear form `B` with
bijective Gram map `M → M^*`. For `k + l = finrank R M`, Mathlib's Hodge star
`⋆ : ⋀[R]^k M ≃ₗ[R] ⋀[R]^l M` is the linear map with `⟨⋆x, y⟩ = vol (x ∧ y)`, where `⟨·, ·⟩` is the
form induced by `B`. This file determines its square, its behaviour under isometries and its value
on the wedge of a part of a basis.

## Main results

* `exteriorPower.exteriorPower_hodgeStar_apply`: the characterization `⟨⋆x, y⟩ = vol (x ∧ y)`.
* `exteriorPower.discr_smul_hodgeStar_hodgeStar`: for a symmetric form, `⋆⋆x` multiplied by the
  discriminant is `(-1) ^ (k * l) • x`.
* `exteriorPower.discr_mul_wedgePairing_hodgeStar`: `vol (x ∧ ⋆y)` multiplied by the discriminant
  is `⟨x, y⟩`.
* `exteriorPower.hodgeStar_map_of_isIsometry`: an isometry `f` satisfies `⋆ ∘ ⋀f = det f • ⋀f ∘ ⋆`.
* `exteriorPower.hodgeStar_ιMulti_basis_inl`: the Hodge star of the wedge of the first `k` vectors
  of a basis is a multiple of the wedge of the vectors dual to the remaining ones.
-/

public section

open Module Function

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Free R M] (B : LinearMap.BilinForm R M) (hB : Bijective B)
  (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) {k l : ℕ}

/-- **The characterization of the Hodge star**: `⟨⋆x, y⟩ = vol (x ∧ y)`, where `⟨·, ·⟩` is the form
induced by `B` on `⋀[R]^l M`. -/
theorem exteriorPower_hodgeStar_apply (hkl : k + l = finrank R M) (x : ⋀[R]^k M)
    (y : ⋀[R]^l M) :
    B.exteriorPower l (hodgeStar B hB vol hkl x) y = wedgePairing vol hkl x y := by
  simp

/-- **The square of the Hodge star**: for a symmetric form,
`B.discr vol • ⋆⋆x = (-1) ^ (k * l) • x` for `x` of degree `k` and `k + l = finrank R M`. -/
theorem discr_smul_hodgeStar_hodgeStar (hsymm : B.IsSymm) (hkl : k + l = finrank R M)
    (hlk : l + k = finrank R M) (x : ⋀[R]^k M) :
    B.discr vol • hodgeStar B hB vol hlk (hodgeStar B hB vol hkl x) = (-1 : R) ^ (k * l) • x := by
  have h := LinearMap.IsSymm.exteriorStar_exteriorStar (σ := RingHom.id R) (fun _ ↦ rfl)
    (LinearMap.BilinForm.isSymm_iff.mp hsymm) vol hlk hkl
    (hodgeStar B hB vol hlk (hodgeStar B hB vol hkl x))
  simp only [LinearMap.BilinForm.exteriorStar_eq_hodgeStar_symm B hB, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] at h
  rw [LinearMap.sesqVolume_def, LinearMap.BilinForm.sesqExteriorPower_eq_exteriorPower,
    ← LinearMap.BilinForm.discr_def, mul_smul] at h
  conv_rhs => rw [h]
  rw [smul_smul, mul_comm l k, ← mul_pow]
  simp

/-- **The Hodge star of the second argument of the wedge pairing**:
`B.discr vol * vol (x ∧ ⋆y) = ⟨x, y⟩`, where `⟨x, y⟩` is the form induced by `B`. For a form of
discriminant one this is the identity `x ∧ ⋆y = ⟨x, y⟩ vol`. -/
theorem discr_mul_wedgePairing_hodgeStar (hkl : k + l = finrank R M) (x y : ⋀[R]^k M) :
    B.discr vol * wedgePairing vol hkl x (hodgeStar B hB vol hkl y) = B.exteriorPower k x y := by
  rw [← exteriorPower_hodgeStar_apply B hB, discr_mul_exteriorPower_hodgeStar_hodgeStar]

variable {B} in
/-- **Isometries commute with the Hodge star up to their determinant**: if `B (f x) (f y) = B x y`
for all `x` and `y`, then `⋆(⋀f x) = det f • ⋀f (⋆x)`. The form need not be symmetric. -/
theorem hodgeStar_map_of_isIsometry {f : M →ₗ[R] M} (hf : TauCeti.BilinForm.IsIsometry B f)
    (hkl : k + l = finrank R M) (x : ⋀[R]^k M) :
    hodgeStar B hB vol hkl (map k f x) =
      LinearMap.det f • map l f (hodgeStar B hB vol hkl x) := by
  -- `f` has the left inverse `B⁻¹ fᵀ B`, hence is surjective.
  have hsurj : Surjective f := by
    let e : M ≃ₗ[R] Dual R M := .ofBijective B hB
    have hinv : (e.symm.toLinearMap ∘ₗ f.dualMap ∘ₗ e.toLinearMap) * f = 1 := by
      ext x
      apply e.injective
      ext y
      simp [e, hf.apply x y]
    exact fun x ↦ ⟨_, LinearMap.congr_fun (mul_eq_one_comm.mp hinv) x⟩
  -- The inverse of the Hodge star is the exterior operator, whose equivariance is known.
  have hstar : LinearMap.IsExteriorStar B vol hkl
      ((hodgeStar B hB vol hkl).symm : ⋀[R]^l M →ₗ[R] ⋀[R]^k M) :=
    LinearMap.isExteriorStar_iff_eq.mpr
      (LinearMap.BilinForm.exteriorStar_eq_hodgeStar_symm B hB vol hkl).symm
  have h := hstar.det_smul_map_similitude hsurj (1 : R) (fun x y ↦ by rw [hf.apply x y, one_smul])
    (hodgeStar B hB vol hkl x)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, one_pow, one_smul] at h
  rw [← h, map_smul, LinearEquiv.apply_symm_apply]

/-- **The Hodge star of the wedge of a part of a basis**. Let `b` be a basis of `M` indexed by
`Fin k ⊕ Fin l`, and let `c` be a family of `l` vectors with `B (c j) (b (inl i)) = 0` and
`B (c j) (b (inr i)) = δᵢⱼ`. Then the Hodge star of the wedge of the vectors `b (inl i)` is the
wedge of `c`, multiplied by the volume of the wedge of all the basis vectors. -/
theorem hodgeStar_ιMulti_basis_inl (b : Basis (Fin k ⊕ Fin l) R M) {c : Fin l → M}
    (hinl : ∀ i j, B (c j) (b (.inl i)) = 0)
    (hinr : ∀ i j, B (c j) (b (.inr i)) = if j = i then 1 else 0) (hkl : k + l = finrank R M) :
    hodgeStar B hB vol hkl (ιMulti R k (b ∘ Sum.inl)) =
      wedgePairing vol hkl (ιMulti R k (b ∘ Sum.inl)) (ιMulti R l (b ∘ Sum.inr)) •
        ιMulti R l c := by
  refine (B.bijective_exteriorPower l hB).injective ?_
  -- Compare the two functionals on the wedges of `l` distinct vectors of the basis `b`.
  refine linearMap_ext (b.ext_alternating fun v hv ↦ ?_)
  simp only [LinearMap.compAlternatingMap_apply, exteriorPower_hodgeStar_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.BilinForm.bilinForm_ιMulti_ιMulti]
  by_cases h : ∃ i j, v i = .inl j
  · -- If a vector `b (inl j)` occurs, both sides vanish.
    obtain ⟨i, j, hij⟩ := h
    rw [Matrix.det_eq_zero_of_row_eq_zero i fun a ↦ by simp [hij, hinl], mul_zero]
    refine wedgePairing_eq_zero_of_wedge_eq_zero vol hkl ?_
    rw [wedge_ιMulti]
    exact AlternatingMap.map_eq_zero_of_eq _ _ (i := Fin.castAdd l j) (j := Fin.natAdd k i)
      (by simp [hij]) (by simp [Fin.ext_iff]; omega)
  · -- Otherwise `v` is a permutation of the indices `inr j`.
    have hinr' (i : Fin l) : ∃ j, v i = .inr j := by
      rcases hvi : v i with j | j
      · exact (h ⟨i, j, hvi⟩).elim
      · exact ⟨j, rfl⟩
    choose w hw using hinr'
    have hwinj : Injective w := fun i j hij ↦ hv (by rw [hw, hw, hij])
    let σ : Equiv.Perm (Fin l) := .ofBijective w (Finite.injective_iff_bijective.mp hwinj)
    have hvσ : (fun i ↦ b (v i)) = (b ∘ Sum.inr) ∘ σ := funext fun i ↦ by simp [hw, σ]
    have hdet : (Matrix.of fun i j ↦ B (c j) (b (v i))) =
        (1 : Matrix (Fin l) (Fin l) R).submatrix σ id := by
      ext i j
      simp [hw, hinr, σ, Matrix.one_apply, eq_comm]
    rw [hdet, Matrix.det_permute, Matrix.det_one, mul_one, hvσ, AlternatingMap.map_perm,
      map_zsmul_unit, Units.smul_def, zsmul_eq_mul, mul_comm]

end exteriorPower
