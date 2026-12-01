/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscreteSeries
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Kernel
public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Bergman.Nonzero
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Irreducibility of the holomorphic discrete series

Let `π_n` be the weight-`n` action of `SL(2, ℝ)` on the weighted Bergman space `A²_n` of the upper
half-plane (`TauCeti.holomorphicDiscreteSeries`). Every closed subspace of `A²_n` invariant under
`π_n` is `⊥` or `⊤` (`TauCeti.holomorphicDiscreteSeries_eq_bot_or_eq_top`), so for `n ≥ 2`, where
`A²_n ≠ 0`, the representation is topologically irreducible
(`TauCeti.isTopologicallyIrreducible_holomorphicDiscreteSeriesContRep`).

The proof uses the rotations `k_θ = rotation θ` fixing `i` and the reproducing kernel vector
`K_i` of the point `i`, with `⟪K_i, u⟫ = u(i)`.

* **Lowest `K`-type.** Since `j(k_θ, i) = e^{-iθ}`, the kernel vector is an eigenvector,
  `π_n(k_θ) K_i = e^{-inθ} K_i`. If `w` satisfies the same equations, the function
  `H(z) = w(z) (z + i) ^ n` is invariant under the rotations, because
  `k_θ⁻¹ • z + i = e^{iθ} (z + i) / j(k_θ⁻¹, z)`. Differentiating
  `θ ↦ H(k_θ⁻¹ • z)` at `θ = 0` gives `H'(z) (1 + z²) = 0`, so `H' = 0` off `i`, hence everywhere,
  and `H` is constant: `w(z) = w(i) (2 i) ^ n (z + i) ^ (-n)`
  (`TauCeti.representative_mul_add_I_pow_eq_of_forall_rotation`). So the eigenvectors are the
  multiples of `K_i`.
* **Schur's argument.** For a closed invariant subspace `V`, the orthogonal projection `P` onto
  `V` commutes with `π_n` (unitary operators preserving `V` also preserve `Vᗮ`). So `P K_i` is
  again an eigenvector, `P K_i = c K_i`, and then `⟪K_i, π_n(g) (P u - conj c u)⟫ = 0` for all `g`.
  Since `⟪K_i, π_n(g) x⟫ = j(g⁻¹, i) ^ (-n) x(g⁻¹ • i)` and `SL(2, ℝ)` is transitive on `ℍ`,
  this forces `P = conj c`, and as `P` is idempotent, `P = 0` or `P = 1`.

## Main results

* `TauCeti.representative_mul_add_I_pow_eq_of_forall_rotation`: the lowest `K`-type is spanned by
  `(z + i) ^ (-n)`.
* `TauCeti.holomorphicDiscreteSeries_eq_bot_or_eq_top`: closed invariant subspaces of `A²_n` are
  trivial.
* `TauCeti.holomorphicDiscreteSeriesContRep n`: `π_n` as a `ContRepresentation`, and
  `TauCeti.isTopologicallyIrreducible_holomorphicDiscreteSeriesContRep`: it is topologically
  irreducible for `n ≥ 2`.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (the holomorphic discrete series of `PSL₂(ℝ)`).
-/

public noncomputable section

open Complex Set Matrix.SpecialLinearGroup Filter
open UpperHalfPlane (denom num denom_ne_zero coe_smul_of_det_pos upperHalfPlaneSet)
open scoped InnerProductSpace ComplexConjugate MatrixGroups Topology

namespace TauCeti

variable {n : ℕ}

/-! ### The rotations about `i` -/

/-- The automorphy factor of the inverse rotation: `j(k_θ⁻¹, z) = sin θ z + cos θ`. -/
private theorem denom_rotation_inv (θ : ℝ) (z : ℂ) :
    denom (mapGL ℝ (rotation θ)⁻¹) z = Real.sin θ * z + Real.cos θ := by
  simp [denom, rotation_inv, mapGL_coe_matrix]

/-- The inverse rotation acts by `k_θ⁻¹ • z = (cos θ z - sin θ) / (sin θ z + cos θ)`. -/
private theorem coe_rotation_inv_smul (θ : ℝ) (τ : UpperHalfPlane) :
    (((rotation θ)⁻¹ • τ : UpperHalfPlane) : ℂ) =
      (Real.cos θ * τ - Real.sin θ) / (Real.sin θ * τ + Real.cos θ) := by
  rw [← mapGL_smul, coe_smul_of_det_pos (val_det_mapGL_pos ℝ _)]
  simp [num, denom, rotation_inv, mapGL_coe_matrix, sub_eq_add_neg]

/-- `k_θ⁻¹ • z + i = e^{iθ} (z + i) / j(k_θ⁻¹, z)`. -/
private theorem coe_rotation_inv_smul_add_I (θ : ℝ) (τ : UpperHalfPlane) :
    (((rotation θ)⁻¹ • τ : UpperHalfPlane) : ℂ) + I =
      exp (θ * I) * (τ + I) / (Real.sin θ * τ + Real.cos θ) := by
  have hD : (Real.sin θ * (τ : ℂ) + Real.cos θ) ≠ 0 := by
    rw [← denom_rotation_inv]
    exact denom_ne_zero _ τ
  rw [coe_rotation_inv_smul, div_add' _ _ _ hD, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  congr 1
  ring_nf
  rw [I_sq]
  ring

/-- The rotations fix `i`. -/
private theorem rotation_smul_I (θ : ℝ) : rotation θ • UpperHalfPlane.I = UpperHalfPlane.I := by
  have h := coe_rotation_inv_smul (-θ) UpperHalfPlane.I
  rw [rotation_inv, neg_neg] at h
  ext
  rw [h, UpperHalfPlane.coe_I, Real.cos_neg, Real.sin_neg]
  have hD : (-(Real.sin θ : ℂ) * I + Real.cos θ) ≠ 0 := by
    have := denom_rotation_inv (-θ) Complex.I
    rw [Real.sin_neg, Real.cos_neg, ofReal_neg] at this
    rw [← this]
    exact denom_ne_zero _ UpperHalfPlane.I
  simp only [ofReal_neg]
  rw [div_eq_iff hD]
  ring_nf
  rw [I_sq]
  ring

/-- The automorphy factor of a rotation at `i` is `j(k_θ, i) = e^{-iθ}`. -/
private theorem denom_rotation_I (θ : ℝ) :
    denom (mapGL ℝ (rotation θ)) Complex.I = exp (-(θ * I)) := by
  have h := denom_rotation_inv (-θ) Complex.I
  rw [rotation_inv, neg_neg, Real.sin_neg, Real.cos_neg] at h
  rw [h, ← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg,
    Real.sin_neg, ofReal_neg]
  ring

/-- The derivative of `θ ↦ k_θ⁻¹ • z = (cos θ z - sin θ) / (sin θ z + cos θ)` at `θ = 0` is
`-(1 + z ^ 2)`. -/
private theorem hasDerivAt_rotation_inv_smul (z : ℂ) :
    HasDerivAt (fun θ : ℝ ↦ (Real.cos θ * z - Real.sin θ) / (Real.sin θ * z + Real.cos θ))
      (-(1 + z ^ 2)) 0 := by
  have hc : HasDerivAt (fun θ : ℝ ↦ (Real.cos θ : ℂ)) (-Real.sin 0 : ℝ) 0 :=
    (Real.hasDerivAt_cos 0).ofReal_comp
  have hs : HasDerivAt (fun θ : ℝ ↦ (Real.sin θ : ℂ)) (Real.cos 0 : ℝ) 0 :=
    (Real.hasDerivAt_sin 0).ofReal_comp
  have h := ((hc.mul_const z).sub hs).div ((hs.mul_const z).add hc) (by simp)
  convert h using 1
  simp only [Pi.sub_apply, Pi.add_apply, Real.sin_zero, Real.cos_zero, ofReal_zero, ofReal_one,
    neg_zero, zero_mul, zero_add, sub_zero, mul_one, one_pow, div_one]
  ring

/-! ### The lowest `K`-type -/

/-- If `π_n(k_θ) w = e^{-inθ} w` for every rotation, then `H(z) = w(z) (z + i) ^ n` satisfies
`H(k_θ⁻¹ • τ) = H(τ)`. -/
private theorem representative_rotation_inv_smul_mul (w : discreteSeriesSpace n)
    (hw : ∀ θ : ℝ, holomorphicDiscreteSeries n (rotation θ) w = exp (-(n * θ * I)) • w)
    (θ : ℝ) (τ : UpperHalfPlane) :
    WeightedBergmanSpace.representative w ((rotation θ)⁻¹ • τ : UpperHalfPlane) *
        ((((rotation θ)⁻¹ • τ : UpperHalfPlane) : ℂ) + I) ^ n =
      WeightedBergmanSpace.representative w τ * ((τ : ℂ) + I) ^ n := by
  have hD : (Real.sin θ * (τ : ℂ) + Real.cos θ) ≠ 0 := by
    rw [← denom_rotation_inv]
    exact denom_ne_zero _ τ
  have h := congrArg (fun v ↦ WeightedBergmanSpace.representative v τ) (hw θ)
  rw [representative_holomorphicDiscreteSeries,
    WeightedBergmanSpace.representative_smul _ _ (mem_upperHalfPlaneOpens.2 τ.im_pos),
    denom_rotation_inv, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero n hD)] at h
  have hexp : exp (θ * I) ^ n * exp (-(n * θ * I)) = 1 := by
    rw [← exp_natCast_mul, ← exp_add]
    ring_nf
    exact exp_zero
  rw [h, coe_rotation_inv_smul_add_I, div_pow, mul_pow]
  field_simp
  linear_combination (WeightedBergmanSpace.representative w τ * ((τ : ℂ) + I) ^ n) * hexp

/-- If `π_n(k_θ) w = e^{-inθ} w` for every rotation, then `H(z) = w(z) (z + i) ^ n` has derivative
zero at every point `τ ≠ i` of the upper half-plane: differentiating `θ ↦ H(k_θ⁻¹ • τ) = H(τ)` at
`θ = 0` gives `H'(τ) (1 + τ ^ 2) = 0`. -/
private theorem deriv_representative_mul_add_I_pow_eq_zero (w : discreteSeriesSpace n)
    (hw : ∀ θ : ℝ, holomorphicDiscreteSeries n (rotation θ) w = exp (-(n * θ * I)) • w)
    (τ : UpperHalfPlane) (hτ : (τ : ℂ) ≠ I) :
    deriv (fun z ↦ WeightedBergmanSpace.representative w z * (z + I) ^ n) τ = 0 := by
  set H : ℂ → ℂ := fun z ↦ WeightedBergmanSpace.representative w z * (z + I) ^ n
  have hHd : DifferentiableOn ℂ H upperHalfPlaneSet :=
    (WeightedBergmanSpace.differentiableOn_representative_upperHalfPlane w).mul
      (by fun_prop : Differentiable ℂ fun z : ℂ ↦ (z + I) ^ n).differentiableOn
  have hH : HasDerivAt H (deriv H τ)
      ((Real.cos 0 * (τ : ℂ) - Real.sin 0) / (Real.sin 0 * τ + Real.cos 0)) := by
    simp only [Real.cos_zero, Real.sin_zero, ofReal_one, ofReal_zero, one_mul, sub_zero,
      zero_mul, zero_add, div_one]
    exact (hHd.differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)).hasDerivAt
  have hconst : (fun θ : ℝ ↦ H ((Real.cos θ * (τ : ℂ) - Real.sin θ) /
      (Real.sin θ * τ + Real.cos θ))) = fun _ ↦ H τ := by
    funext θ
    rw [← coe_rotation_inv_smul]
    exact representative_rotation_inv_smul_mul w hw θ τ
  have h := (hH.comp (0 : ℝ) (hasDerivAt_rotation_inv_smul (τ : ℂ))).unique
    (hconst ▸ hasDerivAt_const (0 : ℝ) (H τ))
  have hne : 1 + (τ : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have h1 : ((τ : ℂ) - I) * ((τ : ℂ) + I) = 0 := by
      ring_nf
      rw [I_sq]
      linear_combination h0
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hτ (sub_eq_zero.1 h2)
    · exact add_I_ne_zero_of_im_nonneg τ.im_pos.le h2
  exact (mul_eq_zero.1 h).resolve_right (neg_ne_zero.2 hne)

/-- **The lowest `K`-type of `π_n`.** If `π_n(k_θ) w = e^{-inθ} w` for every rotation `k_θ` about
`i`, then `w(z) (z + i) ^ n` is constant on the upper half-plane: `w` is a multiple of
`(z + i) ^ (-n)`. -/
theorem representative_mul_add_I_pow_eq_of_forall_rotation (w : discreteSeriesSpace n)
    (hw : ∀ θ : ℝ, holomorphicDiscreteSeries n (rotation θ) w = exp (-(n * θ * I)) • w)
    {z : ℂ} (hz : 0 < z.im) :
    WeightedBergmanSpace.representative w z * (z + I) ^ n =
      WeightedBergmanSpace.representative w I * (2 * I) ^ n := by
  set H : ℂ → ℂ := fun z ↦ WeightedBergmanSpace.representative w z * (z + I) ^ n with hH_def
  have hHd : DifferentiableOn ℂ H upperHalfPlaneSet :=
    (WeightedBergmanSpace.differentiableOn_representative_upperHalfPlane w).mul
      (by fun_prop : Differentiable ℂ fun z : ℂ ↦ (z + I) ^ n).differentiableOn
  have hopen := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hI : I ∈ upperHalfPlaneSet := by simp
  -- at `i` the derivative vanishes by continuity
  have hderivI : deriv H I = 0 := by
    have hc : Tendsto (deriv H) (𝓝[≠] I) (𝓝 (deriv H I)) :=
      ((hHd.deriv hopen).continuousOn.continuousAt (hopen.mem_nhds hI)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h0 : deriv H =ᶠ[𝓝[≠] I] fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hI), self_mem_nhdsWithin]
        with z hz hzI
      exact deriv_representative_mul_add_I_pow_eq_zero w hw ⟨z, hz⟩ hzI
    exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' h0.symm)
  have hEq : EqOn (deriv H) 0 upperHalfPlaneSet := fun z hz ↦ by
    by_cases hzI : z = I
    · rw [hzI, hderivI, Pi.zero_apply]
    · exact deriv_representative_mul_add_I_pow_eq_zero w hw ⟨z, hz⟩ hzI
  have := hopen.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected hHd hEq
    (show z ∈ upperHalfPlaneSet from hz) hI
  simpa [hH_def, two_mul] using this

/-! ### The kernel vector of `i` -/

/-- The point `i` of the upper half-plane, as a point of `upperHalfPlaneOpens`. -/
private abbrev pointI : upperHalfPlaneOpens := ⟨I, mem_upperHalfPlaneOpens.2 (by simp)⟩

/-- The reproducing kernel vector `K_i` of the point `i` in `A²_n`. -/
private abbrev kerI (n : ℕ) : discreteSeriesSpace n := RKHS.kerFun (discreteSeriesSpace n) pointI 1

/-- The reproducing property of `K_i`: `⟪K_i, x⟫ = x(i)`. -/
private theorem inner_kerI (x : discreteSeriesSpace n) :
    ⟪kerI n, x⟫_ℂ = WeightedBergmanSpace.representative x I :=
  WeightedBergmanSpace.kerFun_one_inner _ x

/-- Scalars pull out of the right argument of the inner product of `A²_n`. -/
private theorem inner_smul_right_discreteSeriesSpace (x y : discreteSeriesSpace n) (c : ℂ) :
    ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_smul, inner_smul_right, ← Submodule.coe_inner]

/-- Scalars pull out of the left argument of the inner product of `A²_n` as conjugates. -/
private theorem inner_smul_left_discreteSeriesSpace (x y : discreteSeriesSpace n) (c : ℂ) :
    ⟪c • x, y⟫_ℂ = conj c * ⟪x, y⟫_ℂ := by
  rw [Submodule.coe_inner, Submodule.coe_smul, inner_smul_left, ← Submodule.coe_inner]

/-- The matrix coefficients of `K_i` are `⟪K_i, π_n(g) x⟫ = j(g⁻¹, i) ^ (-n) x(g⁻¹ • i)`. -/
private theorem inner_kerI_holomorphicDiscreteSeries (g : SL(2, ℝ)) (x : discreteSeriesSpace n) :
    ⟪kerI n, holomorphicDiscreteSeries n g x⟫_ℂ =
      (denom (mapGL ℝ g⁻¹) I ^ n)⁻¹ *
        WeightedBergmanSpace.representative x (g⁻¹ • UpperHalfPlane.I : UpperHalfPlane) := by
  rw [WeightedBergmanSpace.kerFun_one_inner]
  exact representative_holomorphicDiscreteSeries g x UpperHalfPlane.I

/-- A vector whose matrix coefficients against `K_i` all vanish is zero, since `SL(2, ℝ)` is
transitive on the upper half-plane. -/
private theorem eq_zero_of_forall_inner_kerI {x : discreteSeriesSpace n}
    (hx : ∀ g : SL(2, ℝ), ⟪kerI n, holomorphicDiscreteSeries n g x⟫_ℂ = 0) : x = 0 := by
  refine WeightedBergmanSpace.ext_upperHalfPlane fun τ ↦ ?_
  rw [WeightedBergmanSpace.representative_zero (mem_upperHalfPlaneOpens.2 τ.im_pos)]
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I τ
  have h0 := hx h⁻¹
  rw [inner_kerI_holomorphicDiscreteSeries, inv_inv, hh] at h0
  have hd : denom (mapGL ℝ h) I ≠ 0 := by
    simpa using denom_ne_zero (mapGL ℝ h) UpperHalfPlane.I
  exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (pow_ne_zero n hd))

/-- `K_i` spans the lowest `K`-type: `π_n(k_θ) K_i = e^{-inθ} K_i`. -/
private theorem holomorphicDiscreteSeries_rotation_kerI (θ : ℝ) :
    holomorphicDiscreteSeries n (rotation θ) (kerI n) = exp (-(n * θ * I)) • kerI n := by
  refine ext_inner_right ℂ fun u ↦ ?_
  have hsymm : (holomorphicDiscreteSeries n (rotation θ)).symm =
      holomorphicDiscreteSeries n (rotation θ)⁻¹ := by
    rw [map_inv, LinearIsometryEquiv.inv_def]
  rw [LinearIsometryEquiv.inner_map_eq_flip, hsymm, inner_smul_left_discreteSeriesSpace,
    inner_kerI_holomorphicDiscreteSeries, inv_inv, rotation_smul_I, denom_rotation_I, inner_kerI,
    ← exp_natCast_mul, ← exp_neg, ← exp_conj]
  congr 2
  simp only [map_neg, map_mul, conj_natCast, conj_ofReal, conj_I]
  ring_nf

/-! ### Irreducibility -/

/-- The orthogonal projection onto a closed invariant subspace commutes with `π_n`. -/
private theorem starProjection_holomorphicDiscreteSeries (V : Submodule ℂ (discreteSeriesSpace n))
    [V.HasOrthogonalProjection]
    (hinv : ∀ g : SL(2, ℝ), ∀ v ∈ V, holomorphicDiscreteSeries n g v ∈ V) (g : SL(2, ℝ))
    (x : discreteSeriesSpace n) :
    V.starProjection (holomorphicDiscreteSeries n g x) =
      holomorphicDiscreteSeries n g (V.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hinv g _ (V.starProjection_apply_mem x)) fun v hv ↦ ?_
  rw [← map_sub, LinearIsometryEquiv.inner_map_eq_flip]
  have hsymm : (holomorphicDiscreteSeries n g).symm v ∈ V := by
    rw [← LinearIsometryEquiv.inv_def, ← map_inv]
    exact hinv _ v hv
  exact V.inner_left_of_mem_orthogonal hsymm (V.sub_starProjection_mem_orthogonal x)

/-- If the orthogonal projection `P` onto a closed invariant subspace maps `K_i` to `c K_i`, then
`P` is the scalar `conj c`. -/
private theorem starProjection_eq_smul_of_kerI (V : Submodule ℂ (discreteSeriesSpace n))
    [V.HasOrthogonalProjection]
    (hinv : ∀ g : SL(2, ℝ), ∀ v ∈ V, holomorphicDiscreteSeries n g v ∈ V) {c : ℂ}
    (hc : V.starProjection (kerI n) = c • kerI n) (u : discreteSeriesSpace n) :
    V.starProjection u = conj c • u := by
  refine sub_eq_zero.1 (eq_zero_of_forall_inner_kerI fun g ↦ ?_)
  rw [map_sub, map_smul, inner_sub_right, inner_smul_right_discreteSeriesSpace,
    ← starProjection_holomorphicDiscreteSeries V hinv,
    ← Submodule.inner_starProjection_left_eq_right, hc, inner_smul_left_discreteSeriesSpace,
    sub_self]

/-- The orthogonal projection onto a closed invariant subspace maps `K_i` to a multiple of `K_i`,
by the lowest `K`-type. -/
private theorem exists_starProjection_kerI_eq_smul (V : Submodule ℂ (discreteSeriesSpace n))
    [V.HasOrthogonalProjection]
    (hinv : ∀ g : SL(2, ℝ), ∀ v ∈ V, holomorphicDiscreteSeries n g v ∈ V)
    (hK : WeightedBergmanSpace.representative (kerI n) I ≠ 0) :
    ∃ c : ℂ, V.starProjection (kerI n) = c • kerI n := by
  have hP : ∀ θ : ℝ, holomorphicDiscreteSeries n (rotation θ) (V.starProjection (kerI n)) =
      exp (-(n * θ * I)) • V.starProjection (kerI n) := fun θ ↦ by
    rw [← starProjection_holomorphicDiscreteSeries V hinv, holomorphicDiscreteSeries_rotation_kerI,
      map_smul]
  refine ⟨WeightedBergmanSpace.representative (V.starProjection (kerI n)) I /
    WeightedBergmanSpace.representative (kerI n) I,
    WeightedBergmanSpace.ext_upperHalfPlane fun τ ↦ ?_⟩
  have hτ : (τ : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg τ.im_pos.le
  have h1 := representative_mul_add_I_pow_eq_of_forall_rotation _ hP τ.im_pos
  have h2 := representative_mul_add_I_pow_eq_of_forall_rotation _
    (holomorphicDiscreteSeries_rotation_kerI (n := n)) τ.im_pos
  rw [WeightedBergmanSpace.representative_smul _ _ (mem_upperHalfPlaneOpens.2 τ.im_pos)]
  refine mul_right_cancel₀ (pow_ne_zero n hτ) ?_
  rw [h1, smul_eq_mul, mul_assoc, h2]
  field_simp

/-- **Irreducibility of the holomorphic discrete series.** Every closed subspace of `A²_n`
invariant under the weight-`n` action `π_n` of `SL(2, ℝ)` is `⊥` or `⊤`. -/
theorem holomorphicDiscreteSeries_eq_bot_or_eq_top (V : Submodule ℂ (discreteSeriesSpace n))
    (hV : IsClosed (V : Set (discreteSeriesSpace n)))
    (hinv : ∀ g : SL(2, ℝ), ∀ v ∈ V, holomorphicDiscreteSeries n g v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have : CompleteSpace V := hV.completeSpace_coe
  by_cases hK : WeightedBergmanSpace.representative (kerI n) I = 0
  · -- then `K_i = 0`, so every vector vanishes
    left
    refine (Submodule.eq_bot_iff V).2 fun x _ ↦ eq_zero_of_forall_inner_kerI fun g ↦ ?_
    have h0 : kerI n = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), inner_kerI]
      exact hK
    rw [h0, inner_zero_left]
  obtain ⟨c, hc⟩ := exists_starProjection_kerI_eq_smul V hinv hK
  have hP := starProjection_eq_smul_of_kerI V hinv hc
  have hK0 : kerI n ≠ 0 := fun h0 ↦ hK (by rw [← inner_kerI, h0, inner_zero_left])
  -- `P` is idempotent, so `conj c ∈ {0, 1}`
  have hidem : conj c * conj c = conj c := by
    have h := V.starProjection_eq_self_iff.2 (V.starProjection_apply_mem (kerI n))
    rw [hP, hP, smul_smul] at h
    exact smul_left_injective ℂ hK0 h
  rcases eq_or_ne (conj c) 0 with h0 | h0
  · left
    refine (Submodule.eq_bot_iff V).2 fun v hv ↦ ?_
    rw [← V.starProjection_eq_self_iff.2 hv, hP, h0, zero_smul]
  · right
    have h1 : conj c = 1 := mul_left_cancel₀ h0 (by rw [hidem, mul_one])
    refine Submodule.eq_top_iff'.2 fun u ↦ ?_
    have := V.starProjection_apply_mem u
    rwa [hP, h1, one_smul] at this

/-- **The holomorphic discrete series as a continuous representation**: the weight-`n` action of
`SL(2, ℝ)` on `A²_n` by continuous linear maps. -/
def holomorphicDiscreteSeriesContRep (n : ℕ) :
    ContRepresentation ℂ SL(2, ℝ) (discreteSeriesSpace n) :=
  .ofMonoidHom
    { toFun g := (holomorphicDiscreteSeries n g).toContinuousLinearEquiv
      map_one' := by ext; simp
      map_mul' g h := by ext; simp }

/-- `TauCeti.holomorphicDiscreteSeriesContRep n g` acts as `π_n(g)`. -/
@[simp]
theorem holomorphicDiscreteSeriesContRep_apply (g : SL(2, ℝ)) (u : discreteSeriesSpace n) :
    holomorphicDiscreteSeriesContRep n g u = holomorphicDiscreteSeries n g u :=
  (rfl)

/-- **The holomorphic discrete series is topologically irreducible** for `n ≥ 2`. -/
theorem isTopologicallyIrreducible_holomorphicDiscreteSeriesContRep (hn : 2 ≤ n) :
    (holomorphicDiscreteSeriesContRep n).IsTopologicallyIrreducible := by
  rw [ContRepresentation.isTopologicallyIrreducible_iff_forall_closed_invariant]
  refine ⟨Submodule.nontrivial_iff_ne_bot.2
    (weightedBergmanSpace_upperHalfPlaneWeightedMeasure_natCast_sub_two_ne_bot ℂ hn),
    fun V hV hinv ↦ holomorphicDiscreteSeries_eq_bot_or_eq_top V hV fun g v hv ↦ ?_⟩
  simpa using hinv g v hv

end TauCeti
