/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.ExteriorStar

import TauCeti.LinearAlgebra.Alternating.TopDegree
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# The exterior operator of a sesquilinear form on a plane

Let `M` be a free module of rank two over a commutative ring `R`, `σ : R →+* R` a ring
endomorphism, `H : M →ₛₗ[σ] M →ₗ[R] R` a `σ`-sesquilinear form and `vol : ⋀[R]^2 M ≃ₗ[R] R` a
trivialisation of the second exterior power. The exterior operator of `H` in degrees `(1, 1)`
(`LinearMap.exteriorStar`), read on `M = ⋀[R]^1 M`, is the plane operator
`LinearMap.planeStar H vol : M →ₛₗ[σ] M`: the unique `σ`-semilinear map with

  `vol (L u ∧ y) = H u y`

for all `u, y ∈ M`. In a basis `b₀, b₁` it is `vol (b₀ ∧ b₁) • L u = H u b₁ • b₀ - H u b₀ • b₁`; so
for a basis with `H b₀ b₁ = H b₁ b₀ = 0`, `H = diag(a₀, a₁)`, and `vol (b₀ ∧ b₁) = 1` one has
`L b₀ = -a₀ b₁` and `L b₁ = a₁ b₀`. For Hermitian `H` the plane operator squares to minus the
volume `LinearMap.sesqVolume H vol`, which for `diag(a₀, a₁)` gives `L ∘ L = -a₀ a₁`; this needs
no assumption on `σ` or on `R`.
The Gram form of a Hermitian `H` against `L` is `H (L x) y = -(vol(H) * vol (x ∧ y))`, so
`(x, y) ↦ H (L x) y` is alternating, whereas on the middle exterior power of a four-dimensional
space the corresponding form is symmetric.

On the quaternionic Hermitian plane `E ⊕ jE` of Ichino and Prasanna, the plane operator is right
multiplication by `-j` (`TauCeti.QuaternionAlgebra.planeStar_hermitianForm_of`).

## Main definitions

* `LinearMap.planeStar H vol hM`: the plane operator of `H` relative to `vol`, for a module `M` of
  rank `2` (`hM : finrank R M = 2`).

## Main results

* `LinearMap.apply_ιMulti_planeStar`: the defining identity `vol (L u ∧ y) = H u y`.
* `LinearMap.eq_planeStar_iff`: the plane operator is the only map satisfying it.
* `LinearMap.smul_planeStar`: the plane operator in a basis.
* `LinearMap.planeStar_basis_zero`, `LinearMap.planeStar_basis_one`: for a basis orthogonal for
  `H` with `vol (b₀ ∧ b₁) = 1`, `L b₀ = -a₀ b₁` and `L b₁ = a₁ b₀`, where `aᵢ = H bᵢ bᵢ`.
* `LinearMap.IsSymm.planeStar_planeStar`: **the square of the plane operator** is minus the volume
  of a Hermitian form.
* `LinearMap.IsSymm.planeStar_planeStar_of_apply_eq_zero`: for `diag(a₀, a₁)` the square is
  `-a₀ a₁`.
* `LinearMap.IsSymm.apply_planeStar_apply`: the Gram form of a Hermitian form against the plane
  operator.

## References

* A. Ichino and K. Prasanna, *Hodge classes and the Jacquet–Langlands correspondence*, §4.1,
  Lemma 5.12 and (5.14)–(5.15), §5.3.1.
-/

public section

noncomputable section

open Module exteriorPower

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {σ : R →+* R}

/-- The trivialisation of the top exterior power `⋀[R]^(finrank R M) M` given by a trivialisation
of `⋀[R]^2 M`, for `M` of rank two. -/
private def planeTopEquiv (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) :
    ⋀[R]^(finrank R M) M ≃ₗ[R] R :=
  (LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[R]^d M) hM)).trans vol

/-- `planeTopEquiv hM vol` is `vol`, read on `⋀[R]^(finrank R M) M = ⋀[R]^2 M`. -/
private theorem planeTopEquiv_apply (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R)
    (x : ⋀[R]^(finrank R M) M) :
    planeTopEquiv hM vol x = vol ⟨x, hM ▸ x.property⟩ := by
  rw [planeTopEquiv, LinearEquiv.trans_apply]
  exact congrArg vol (Subtype.ext (LinearEquiv.coe_ofEq_apply _ x))

/-- In degree one, the induced form `sesqExteriorPower` is `H` itself. -/
private theorem sesqExteriorPower_one_oneEquiv_symm (H : M →ₛₗ[σ] M →ₗ[R] R) (u y : M) :
    H.sesqExteriorPower 1 ((oneEquiv R M).symm u) ((oneEquiv R M).symm y) = H u y := by
  simp [oneEquiv_symm_apply, sesqExteriorPower_ιMulti_ιMulti]

/-- In degrees `(1, 1)`, the wedge pairing for `planeTopEquiv hM vol` is `vol` of the wedge of
the two vectors. -/
private theorem wedgePairing_planeTopEquiv (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R)
    (hkl : 1 + 1 = finrank R M) (x y : M) :
    wedgePairing (planeTopEquiv hM vol) hkl ((oneEquiv R M).symm x) ((oneEquiv R M).symm y) =
      vol (ιMulti R 2 ![x, y]) := by
  have hmem : (ιMulti R 2 ![x, y] : ExteriorAlgebra R M) ∈ ⋀[R]^(finrank R M) M :=
    by rw [hM]; exact (ιMulti R 2 ![x, y]).property
  -- The main goal closes once `planeTopEquiv` is unfolded; the side goal is the wedge product.
  rw [wedgePairing_apply_eq_of_coe_mul_eq _ hkl _ _ ⟨_, hmem⟩, planeTopEquiv_apply]
  rw [oneEquiv_symm_apply, oneEquiv_symm_apply, ιMulti_apply_coe, ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_mul_ιMulti, ιMulti_apply_coe]
  congr 1
  ext i
  fin_cases i <;> rfl

variable [Module.Finite R M] [Module.Free R M]

/-- The *plane operator* of a `σ`-sesquilinear form `H` on a module `M` of rank two, relative to a
trivialisation `vol` of `⋀[R]^2 M`: the unique `σ`-semilinear map `L : M → M` with
`vol (L u ∧ y) = H u y` (`LinearMap.apply_ιMulti_planeStar`, `LinearMap.eq_planeStar_iff`). It is
the exterior operator `LinearMap.exteriorStar` of `H` in degrees `(1, 1)`, read on
`⋀[R]^1 M = M`. -/
def planeStar (H : M →ₛₗ[σ] M →ₗ[R] R) (vol : ⋀[R]^2 M ≃ₗ[R] R) (hM : finrank R M = 2) :
    M →ₛₗ[σ] M :=
  (oneEquiv R M).toLinearMap ∘ₛₗ H.exteriorStar (planeTopEquiv hM vol) (k := 1) (l := 1)
    (by omega) ∘ₛₗ (oneEquiv R M).symm.toLinearMap

/-- **The defining identity of the plane operator**: `vol (L u ∧ y) = H u y`. -/
@[simp]
theorem apply_ιMulti_planeStar (H : M →ₛₗ[σ] M →ₗ[R] R) (vol : ⋀[R]^2 M ≃ₗ[R] R)
    (hM : finrank R M = 2) (u y : M) :
    vol (ιMulti R 2 ![H.planeStar vol hM u, y]) = H u y := by
  rw [← wedgePairing_planeTopEquiv hM vol (by omega), planeStar, comp_apply, comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    wedgePairing_exteriorStar_apply, sesqExteriorPower_one_oneEquiv_symm]

/-- **Uniqueness of the plane operator**: a `σ`-semilinear map `L` is the plane operator of `H`
if and only if `vol (L u ∧ y) = H u y` for all `u, y`. -/
theorem eq_planeStar_iff {H : M →ₛₗ[σ] M →ₗ[R] R} {vol : ⋀[R]^2 M ≃ₗ[R] R}
    {hM : finrank R M = 2} {L : M →ₛₗ[σ] M} :
    L = H.planeStar vol hM ↔ ∀ u y, vol (ιMulti R 2 ![L u, y]) = H u y := by
  refine ⟨fun h ↦ h ▸ H.apply_ιMulti_planeStar vol hM, fun h ↦ ?_⟩
  -- Transport `L` to `⋀[R]^1 M` and use the uniqueness of the exterior operator.
  have hL : IsExteriorStar H (planeTopEquiv hM vol) (by omega)
      ((oneEquiv R M).symm.toLinearMap ∘ₛₗ L ∘ₛₗ (oneEquiv R M).toLinearMap) := by
    refine isExteriorStar_iff.2 fun x y ↦ ?_
    obtain ⟨u, rfl⟩ := (oneEquiv R M).symm.surjective x
    obtain ⟨v, rfl⟩ := (oneEquiv R M).symm.surjective y
    rw [comp_apply, comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, wedgePairing_planeTopEquiv, h,
      sesqExteriorPower_one_oneEquiv_symm]
  ext u
  rw [planeStar, ← isExteriorStar_iff_eq.1 hL]
  simp

/-- **The plane operator in a basis**: for a basis `b₀, b₁` of `M`,
`vol (b₀ ∧ b₁) • L u = H u b₁ • b₀ - H u b₀ • b₁`. As `vol (b₀ ∧ b₁)` is a unit, this determines
`L`. -/
theorem smul_planeStar (H : M →ₛₗ[σ] M →ₗ[R] R) (vol : ⋀[R]^2 M ≃ₗ[R] R) (hM : finrank R M = 2)
    (b : Basis (Fin 2) R M) (u : M) :
    vol (ιMulti R 2 b) • H.planeStar vol hM u = H u (b 1) • b 0 - H u (b 0) • b 1 := by
  have hb : ιMulti R 2 b = ιMulti R 2 ![b 0, b 1] := by
    congr 1
    ext i
    fin_cases i <;> rfl
  have h := AlternatingMap.smul_add_smul_eq_smul_of_finrank_eq_two
    (vol.toLinearMap.compAlternatingMap (ιMulti R 2)) hM (b 0) (b 1) (H.planeStar vol hM u)
  rw [compAlternatingMap_apply, compAlternatingMap_apply, compAlternatingMap_apply,
    LinearEquiv.coe_toLinearMap, apply_ιMulti_planeStar,
    ιMulti_two_swap (H.planeStar vol hM u) (b 0), map_neg, apply_ιMulti_planeStar] at h
  rw [hb, ← h, neg_smul, sub_eq_add_neg]

/-- **The plane operator of an orthogonal basis on its first vector**: if `H b₀ b₁ = 0` and
`vol (b₀ ∧ b₁) = 1`, then `L b₀ = -H b₀ b₀ • b₁`. -/
theorem planeStar_basis_zero (H : M →ₛₗ[σ] M →ₗ[R] R) (vol : ⋀[R]^2 M ≃ₗ[R] R)
    (hM : finrank R M = 2) (b : Basis (Fin 2) R M) (hvol : vol (ιMulti R 2 b) = 1)
    (h : H (b 0) (b 1) = 0) : H.planeStar vol hM (b 0) = -H (b 0) (b 0) • b 1 := by
  simpa [hvol, h, neg_smul] using H.smul_planeStar vol hM b (b 0)

/-- **The plane operator of an orthogonal basis on its second vector**: if `H b₁ b₀ = 0` and
`vol (b₀ ∧ b₁) = 1`, then `L b₁ = H b₁ b₁ • b₀`. -/
theorem planeStar_basis_one (H : M →ₛₗ[σ] M →ₗ[R] R) (vol : ⋀[R]^2 M ≃ₗ[R] R)
    (hM : finrank R M = 2) (b : Basis (Fin 2) R M) (hvol : vol (ιMulti R 2 b) = 1)
    (h : H (b 1) (b 0) = 0) : H.planeStar vol hM (b 1) = H (b 1) (b 1) • b 0 := by
  simpa [hvol, h] using H.smul_planeStar vol hM b (b 1)

/-- **The square of the plane operator**: if `H` is `σ`-Hermitian, then `L (L x) = -vol(H) • x`,
where `vol(H) = LinearMap.sesqVolume H vol` is the volume of `H`. No assumption on `R` or `σ`
is needed. Over a field, by `LinearMap.sesqVolume_eq_det_div` the volume is
`det (H (b i) (b j)) / (σ c * c)` for any basis `b`, with `c = vol (b₀ ∧ b₁)`. -/
theorem IsSymm.planeStar_planeStar {H : M →ₛₗ[σ] M →ₗ[R] R} (hH : H.IsSymm)
    (vol : ⋀[R]^2 M ≃ₗ[R] R) (hM : finrank R M = 2) (x : M) :
    H.planeStar vol hM (H.planeStar vol hM x) = -H.sesqVolume vol • x := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R M
    exact Subsingleton.elim _ _
  set L := H.planeStar vol hM
  let b : Basis (Fin 2) R M := finBasisOfFinrankEq R M hM
  set d := vol (ιMulti R 2 b)
  -- Write `x = p b₀ + q b₁`, so that `H bᵢ x = p H bᵢ b₀ + q H bᵢ b₁`.
  set p := b.repr x 0
  set q := b.repr x 1
  have hx : x = p • b 0 + q • b 1 := by
    rw [← b.sum_repr x, Fin.sum_univ_two]
  have hHx (i : Fin 2) : H (b i) x = p * H (b i) (b 0) + q * H (b i) (b 1) := by
    conv_lhs => rw [hx]
    simp
  -- Pairing `d • L x = H x b₁ • b₀ - H x b₀ • b₁` against `y` gives `σ d * H (L x) y`.
  have hLx (y : M) : σ d * H (L x) y = H (b 1) x * H (b 0) y - H (b 0) x * H (b 1) y := by
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smulₛₗ, H.smul_planeStar vol hM b x]
    simp [← hH.eq x (b 1), ← hH.eq x (b 0)]
  have hvol : σ d * d * H.sesqVolume vol = _ := H.mul_sesqVolume_eq_det_toMatrix₂ vol b
  rw [Matrix.det_fin_two] at hvol
  simp only [toMatrix₂_apply] at hvol
  have hd : IsUnit (σ d * d) := ((b.isUnit_apply_ιMulti vol).map σ).mul (b.isUnit_apply_ιMulti vol)
  refine (hd.smul_left_cancel).1 ?_
  simp only [hHx] at hLx
  rw [mul_smul, H.smul_planeStar vol hM b (L x)]
  linear_combination (norm := module) hLx (b 1) • b 0 - hLx (b 0) • b 1 + hvol • x +
    (H (b 0) (b 0) * H (b 1) (b 1) - H (b 0) (b 1) * H (b 1) (b 0)) • hx

/-- **The Gram form against the plane operator**: if `H` is `σ`-Hermitian, then
`H (L x) y = -(vol(H) * vol (x ∧ y))`. In particular `(x, y) ↦ H (L x) y` is alternating. -/
theorem IsSymm.apply_planeStar_apply {H : M →ₛₗ[σ] M →ₗ[R] R} (hH : H.IsSymm)
    (vol : ⋀[R]^2 M ≃ₗ[R] R) (hM : finrank R M = 2) (x y : M) :
    H (H.planeStar vol hM x) y = -(H.sesqVolume vol * vol (ιMulti R 2 ![x, y])) := by
  rw [← apply_ιMulti_planeStar H vol hM, hH.planeStar_planeStar, ιMulti_two_smul_left, map_smul,
    smul_eq_mul, neg_mul]

/-- **The square of the plane operator of a diagonal form**: if `H` is `σ`-Hermitian with
`H b₀ b₁ = 0` and `vol (b₀ ∧ b₁) = 1`, so that `H = diag(a₀, a₁)` in the basis `b`, then
`L (L x) = -(a₀ * a₁) • x`. -/
theorem IsSymm.planeStar_planeStar_of_apply_eq_zero {H : M →ₛₗ[σ] M →ₗ[R] R} (hH : H.IsSymm)
    (vol : ⋀[R]^2 M ≃ₗ[R] R) (hM : finrank R M = 2) (b : Basis (Fin 2) R M)
    (hvol : vol (ιMulti R 2 b) = 1) (h : H (b 0) (b 1) = 0) (x : M) :
    H.planeStar vol hM (H.planeStar vol hM x) = -(H (b 0) (b 0) * H (b 1) (b 1)) • x := by
  have h' : H (b 1) (b 0) = 0 := by rw [← hH.eq, h, map_zero]
  have hdet := H.mul_sesqVolume_eq_det_toMatrix₂ vol b
  rw [hvol, map_one, one_mul, one_mul, Matrix.det_fin_two] at hdet
  simp only [toMatrix₂_apply, h, h', mul_zero, sub_zero] at hdet
  rw [hH.planeStar_planeStar, hdet]

end LinearMap
