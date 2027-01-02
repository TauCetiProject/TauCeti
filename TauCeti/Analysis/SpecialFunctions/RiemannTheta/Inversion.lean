/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gaussian.SqrtDet
public import TauCeti.Analysis.SpecialFunctions.RiemannTheta.Basic
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.Poisson.Lattice

/-!
# The inversion law of the Riemann theta function

For a complex symmetric matrix `Ω` with positive-definite imaginary part, that is `Ω ∈ 𝔥_g`, the
Riemann theta function with real characteristics satisfies
`θ[-b, a](Ω⁻¹z | -Ω⁻¹) = s(Ω) exp (πi z·Ω⁻¹z - 2πi a·b) θ[a, b](z | Ω)`.
Here `s(Ω) = sqrtDet (-iΩ)` (`TauCeti.sqrtDet`) is the continuous square root of `det (-iΩ)` on
`𝔥_g` with the value `1` at `Ω = i`. It is the principal square root for `g ≤ 2`, but not for
`g ≥ 3`. This is the transformation law for the generator `[[0, -1], [1, 0]]` of `Sp_{2g}(ℤ)`.

The proof is Poisson summation over `ℤ^g` for the Gaussian `x ↦ exp (πi x·Ωx + 2πi b·x)`, which is a
Schwartz function for every `Ω ∈ 𝔥_g`. It gives the law at `z = 0` for all real characteristics.
Every `z` is `q + Ωp` with real `p` and `q`, and such a translation only changes the characteristic
(`TauCeti.riemannThetaChar_add_ofReal_add_mulVec_ofReal`), so the law at `z = 0` is the general one.
For the other symmetric `Ω` neither series converges
(`TauCeti.summable_riemannThetaCharTerm_iff`) and the law reads `0 = 0`, so the theorems below
assume only that `Ω` is symmetric.

## Main results

* `TauCeti.eqOn_sqrtDet_neg_I_smul_of_continuousOn`: the characterization of the branch `s`.
* `TauCeti.riemannThetaChar_inversion`: the inversion law with characteristics.
* `TauCeti.riemannTheta_inversion`: the inversion law of the Riemann theta function,
  `θ(Ω⁻¹z | -Ω⁻¹) = s(Ω) exp (πi z·Ω⁻¹z) θ(z | Ω)`.
* `TauCeti.riemannTheta_inversion_of_card_le_two`: for `g ≤ 2`, with the principal root.

The inversion law without characteristics, with the condition on the branch of the square root and
its principal form for `g ≤ 2`, is `riemannTheta_inversion` in
`DLMF/RiemannTheta/Modular/Inversion.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>, Apache-2.0). There it is proved for purely imaginary `Ω`
and continued analytically; the proof here is different.

## References

* D. Mumford, *Tata Lectures on Theta I*, Birkhäuser, 1983, Ch. II §5, (5.1), p. 189.
* J.-I. Igusa, *Theta Functions*, Springer, 1972, Ch. II, Theorem 6, p. 84.
* NIST *Digital Library of Mathematical Functions*, 21.5.8, where the principal square root is
  prescribed for every `g`.
-/

public section

open Complex Matrix MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace Real SchwartzMap

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℂ}

omit [DecidableEq ι] in
/-- The real part of `-iΩ` is the imaginary part of `Ω`. -/
private theorem posDef_re_neg_I_smul (hΩ : Ω.IsSymm)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    ((-I • Ω).map re).PosDef := by
  have hmap : (-I • Ω).map re = Ω.map Complex.im := by
    ext i j
    simp
  rw [hmap]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ by simpa using hpos x hx
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hΩ.eq]

/-- **The branch of the square root.** On the symmetric matrices `Ω` with positive-definite
imaginary part, `Ω ↦ sqrtDet (-iΩ)` is the only continuous square root of `det (-iΩ)` with the value
`1` at `Ω = i`. -/
theorem eqOn_sqrtDet_neg_I_smul_of_continuousOn {s : Matrix ι ι ℂ → ℂ}
    (hs : ContinuousOn s {Ω | Ω.IsSymm ∧ (Ω.map Complex.im).PosDef})
    (hsq : ∀ Ω : Matrix ι ι ℂ, Ω.IsSymm → (Ω.map Complex.im).PosDef → s Ω ^ 2 = (-I • Ω).det)
    (h1 : s (I • 1) = 1) :
    EqOn s (fun Ω ↦ sqrtDet (-I • Ω)) {Ω | Ω.IsSymm ∧ (Ω.map Complex.im).PosDef} := by
  have him (M : Matrix ι ι ℂ) : (I • M).map Complex.im = M.map re := by
    ext i j
    simp
  have hI (M : Matrix ι ι ℂ) : -I • I • M = M := by simp [smul_smul]
  have hI' (M : Matrix ι ι ℂ) : I • -I • M = M := by simp [smul_smul]
  have hc : ContinuousOn (fun M : Matrix ι ι ℂ ↦ s (I • M))
      {M | M.IsSymm ∧ (M.map re).PosDef} :=
    ContinuousOn.comp (g := s) (f := fun M ↦ I • M) hs (continuous_const_smul I).continuousOn
      fun M hM ↦ ⟨hM.1.smul I, (him M).symm ▸ hM.2⟩
  intro Ω hΩ
  have h := eqOn_sqrtDet_of_continuousOn hc
    (fun M hM hre ↦ by rw [hsq _ (hM.smul I) ((him M).symm ▸ hre), hI]) h1
    (x := -I • Ω) ⟨hΩ.1.smul (-I), by rw [← him, hI']; exact hΩ.2⟩
  simpa only [hI'] using h

/-- The matrices of the Siegel upper half space are invertible. -/
private theorem isUnit_det (hΩ : Ω.IsSymm)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) : IsUnit Ω.det := by
  have h := det_ne_zero_of_isSymm_of_posDef_re (hΩ.smul (-I))
    (posDef_re_neg_I_smul hΩ hpos)
  rw [det_smul] at h
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h)

/-- The Fourier transform of the modulated Gaussian `x ↦ exp (πi x·Ωx + 2πi b·x)`. -/
private theorem fourier_modulated (hΩ : Ω.IsSymm)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) (b : ι → ℝ)
    (y : EuclideanSpace ℝ ι) :
    𝓕 (fun x : EuclideanSpace ℝ ι ↦ cexp (π * I * ((fun i ↦ (x i : ℂ)) ⬝ᵥ
        (Ω *ᵥ fun i ↦ (x i : ℂ))) + 2 * π * I * ((fun i ↦ (x i : ℂ)) ⬝ᵥ fun i ↦ (b i : ℂ)))) y =
      (sqrtDet (-I • Ω))⁻¹ * cexp (π * I * ((fun i ↦ (y i : ℂ) - b i) ⬝ᵥ
        (-Ω⁻¹ *ᵥ fun i ↦ (y i : ℂ) - b i))) := by
  have hu := isUnit_det hΩ hpos
  have hinv : (-I • Ω)⁻¹ = I • Ω⁻¹ := by
    refine inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_nonsing_inv _ hu]
    simp
  have hG := integral_cexp_neg_pi_quadratic_add (hΩ.smul (-I))
    (posDef_re_neg_I_smul hΩ hpos) (-I • fun i ↦ (y i : ℂ) - b i)
  rw [Real.fourier_eq', ← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding]
  convert hG using 2
  · funext x
    rw [smul_eq_mul, ← exp_add]
    congr 1
    simp only [PiLp.inner_apply, dotProduct, smul_mulVec, Pi.smul_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, ofReal_mul, ofReal_sum, ofReal_neg, ofReal_ofNat,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · rw [hinv, smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      neg_mulVec, dotProduct_neg]
    simp only [smul_eq_mul]
    congr 1
    linear_combination (-π * I * ((fun i ↦ (y i : ℂ) - b i) ⬝ᵥ
        (Ω⁻¹ *ᵥ fun i ↦ (y i : ℂ) - b i))) * I_sq

/-- The inversion law at `z = 0`. -/
private theorem riemannThetaChar_zero_eq (hΩ : Ω.IsSymm)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) (a b : ι → ℝ) :
    riemannThetaChar a b 0 Ω = (sqrtDet (-I • Ω))⁻¹ *
      cexp (2 * π * I * ((fun i ↦ (a i : ℂ)) ⬝ᵥ fun i ↦ (b i : ℂ))) *
        riemannThetaChar (-b) a 0 (-Ω⁻¹) := by
  obtain ⟨g, hg⟩ := exists_schwartzMap_eq_cexp_neg_pi_quadratic (M := -I • Ω)
    fun x hx ↦ by simpa using (posDef_re_neg_I_smul hΩ hpos).dotProduct_mulVec_pos hx
  let χ : EuclideanSpace ℝ ι → ℂ := fun x ↦ cexp (⟪x, (2 * π) • WithLp.toLp 2 b⟫ * I)
  have hχ : χ.HasTemperateGrowth := Function.hasTemperateGrowth_exp_inner_mul_I _
  let f := SchwartzMap.smulLeftCLM ℂ χ g
  have hf : (f : EuclideanSpace ℝ ι → ℂ) = fun x ↦ cexp (π * I * ((fun i ↦ (x i : ℂ)) ⬝ᵥ
        (Ω *ᵥ fun i ↦ (x i : ℂ))) + 2 * π * I * ((fun i ↦ (x i : ℂ)) ⬝ᵥ fun i ↦ (b i : ℂ))) := by
    funext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hχ, hg, smul_eq_mul, ← exp_add]
    congr 1
    simp only [inner_smul_right, PiLp.inner_apply, dotProduct, smul_mulVec, Pi.smul_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial, ofReal_mul, ofReal_sum, ofReal_ofNat,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  let o := EuclideanSpace.basisFun ι ℝ
  have hcoord (n : ι → ℤ) (i : ι) : (o.latticeEquiv n : EuclideanSpace ℝ ι) i = n i := by
    rw [← o.repr_latticeEquiv n i, EuclideanSpace.basisFun_repr]
  have hP := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis f o (WithLp.toLp 2 a)
  rw [← o.coe_toBasis, ← o.latticeEquiv.toEquiv.tsum_eq, ← o.latticeEquiv.toEquiv.tsum_eq] at hP
  rw [riemannThetaChar_def, riemannThetaChar_def, ← tsum_mul_left]
  convert hP using 2
  · funext n
    rw [hf, riemannThetaCharTerm_def, LinearEquiv.coe_toEquiv]
    simp only [PiLp.add_apply, hcoord, ofReal_add, ofReal_intCast, Pi.zero_apply, zero_add,
      add_comm (a _ : ℂ)]
  · funext n
    rw [hf, fourier_modulated hΩ hpos, riemannThetaCharTerm_def, LinearEquiv.coe_toEquiv]
    simp only [hcoord, Pi.neg_apply, ofReal_neg, ← sub_eq_add_neg, Pi.zero_apply, zero_add,
      ofReal_intCast]
    rw [mul_assoc (sqrtDet _)⁻¹, mul_assoc (sqrtDet _)⁻¹, ← exp_add, ← exp_add]
    congr 2
    simp only [PiLp.inner_apply, dotProduct, RCLike.inner_apply, conj_trivial, hcoord,
      ofReal_sum, ofReal_mul, ofReal_intCast, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun i _ ↦ mul_comm (a i : ℂ) (b i)]
    ring

omit [DecidableEq ι] in
/-- For `Ω` symmetric with positive-definite imaginary part, every complex vector is `q + Ωp` with
real `p` and `q`. -/
private theorem exists_eq_ofReal_add_mulVec_ofReal (hΩ : Ω.IsSymm)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) (z : ι → ℂ) :
    ∃ p q : ι → ℝ, z = (fun i ↦ (q i : ℂ)) + Ω *ᵥ fun i ↦ (p i : ℂ) := by
  classical
  have hY : IsUnit (Ω.map Complex.im).det := by
    have h := posDef_re_neg_I_smul hΩ hpos
    have hmap : (-I • Ω).map re = Ω.map Complex.im := by
      ext i j
      simp
    exact isUnit_iff_ne_zero.mpr (hmap ▸ h).det_pos.ne'
  let p := (Ω.map Complex.im)⁻¹ *ᵥ fun i ↦ (z i).im
  have hp : Ω.map Complex.im *ᵥ p = fun i ↦ (z i).im := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨p, fun i ↦ (z i).re - (Ω.map re *ᵥ p) i, funext fun i ↦ Complex.ext ?_ ?_⟩
  · simp [mulVec, dotProduct]
  · have := congrFun hp i
    simp only [mulVec, dotProduct, map_apply] at this
    simp [mulVec, dotProduct, this]

/-- The quadratic form of `Ω⁻¹` at `Q + ΩP`. -/
private theorem dotProduct_inv_mulVec_add_mulVec (hΩ : Ω.IsSymm) (hu : IsUnit Ω.det)
    (P Q : ι → ℂ) :
    (Q + Ω *ᵥ P) ⬝ᵥ (Ω⁻¹ *ᵥ (Q + Ω *ᵥ P)) =
      Q ⬝ᵥ (Ω⁻¹ *ᵥ Q) + 2 * (P ⬝ᵥ Q) + P ⬝ᵥ (Ω *ᵥ P) := by
  have h : (Ω *ᵥ P) ⬝ᵥ (Ω⁻¹ *ᵥ Q) = P ⬝ᵥ Q := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hΩ.eq, mulVec_mulVec,
      nonsing_inv_mul _ hu, one_mulVec]
  rw [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, add_dotProduct, dotProduct_add,
    dotProduct_add, h, dotProduct_comm Q P, dotProduct_comm (Ω *ᵥ P) P]
  ring

/-- The inversion law on the Siegel upper half space. -/
private theorem riemannThetaChar_inversion_of_pos (hΩ : Ω.IsSymm)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) (a b : ι → ℝ) (z : ι → ℂ) :
    riemannThetaChar (-b) a (Ω⁻¹ *ᵥ z) (-Ω⁻¹) =
      sqrtDet (-I • Ω) * cexp (π * I * (z ⬝ᵥ (Ω⁻¹ *ᵥ z)) -
        2 * π * I * ((fun i ↦ (a i : ℂ)) ⬝ᵥ fun i ↦ (b i : ℂ))) * riemannThetaChar a b z Ω := by
  have hu := isUnit_det hΩ hpos
  have hs := sqrtDet_ne_zero (M := -I • Ω) fun x hx ↦ by
    simpa using (posDef_re_neg_I_smul hΩ hpos).dotProduct_mulVec_pos hx
  have hΩi : (Ω⁻¹)ᵀ = Ω⁻¹ := by rw [transpose_nonsing_inv, hΩ.eq]
  obtain ⟨p, q, hz⟩ := exists_eq_ofReal_add_mulVec_ofReal hΩ hpos z
  set P : ι → ℂ := fun i ↦ (p i : ℂ)
  set Q : ι → ℂ := fun i ↦ (q i : ℂ)
  have hQ : (fun i ↦ (((-q) i : ℝ) : ℂ)) = -Q :=
    funext fun i ↦ by simp [Q]
  have hz' : Ω⁻¹ *ᵥ z = 0 + P + -Ω⁻¹ *ᵥ fun i ↦ (((-q) i : ℝ) : ℂ) := by
    rw [hz, hQ, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, neg_mulVec,
      mulVec_neg, neg_neg, zero_add, add_comm]
  have h1 := riemannThetaChar_add_ofReal_add_mulVec_ofReal a b p q 0 (Ω := Ω) (by rw [hΩ.eq])
  have h2 := riemannThetaChar_add_ofReal_add_mulVec_ofReal (-b) a (-q) p 0 (Ω := -Ω⁻¹)
    (by rw [transpose_neg, hΩi])
  have h3 := riemannThetaChar_zero_eq hΩ hpos (a + p) (b + q)
  set A : ι → ℂ := fun i ↦ (a i : ℂ)
  set B : ι → ℂ := fun i ↦ (b i : ℂ)
  have e1 : (fun i ↦ (0 : ι → ℂ) i + b i + q i) = B + Q :=
    funext fun i ↦ by simp [B, Q]
  have e2 : (fun i ↦ (0 : ι → ℂ) i + a i + p i) = A + P :=
    funext fun i ↦ by simp [A, P]
  have e3 : (fun i ↦ (((a + p) i : ℝ) : ℂ)) = A + P :=
    funext fun i ↦ by simp [A, P]
  have e4 : (fun i ↦ (((b + q) i : ℝ) : ℂ)) = B + Q :=
    funext fun i ↦ by simp [B, Q]
  rw [zero_add, e1] at h1
  rw [← neg_add, e2, hQ] at h2
  rw [e3, e4] at h3
  have hzz := dotProduct_inv_mulVec_add_mulVec hΩ hu P Q
  rw [← hz] at hzz
  rw [hzz, hz', hQ, h2, hz, h1, h3]
  set T := riemannThetaChar (-(b + q)) (a + p) 0 (-Ω⁻¹)
  have hs' (x y w : ℂ) : sqrtDet (-I • Ω) * cexp x *
      (cexp y * ((sqrtDet (-I • Ω))⁻¹ * cexp w * T)) = cexp (x + y + w) * T := by
    rw [exp_add, exp_add]
    field_simp
  rw [hs']
  congr 2
  simp only [dotProduct_add, add_dotProduct, neg_mulVec, mulVec_neg, neg_neg, neg_dotProduct]
  rw [dotProduct_comm Q A, dotProduct_comm Q P]
  ring

omit [DecidableEq ι] in
/-- The quadratic form of `Im M` at a real vector. -/
private theorem im_dotProduct_mulVec_ofReal (y : ι → ℝ) (M : Matrix ι ι ℂ) :
    y ⬝ᵥ (M.map Complex.im *ᵥ y) =
      ((fun i ↦ (y i : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (y i : ℂ))).im := by
  simp [dotProduct, mulVec]

omit [DecidableEq ι] in
/-- For `N` symmetric and `u`, `v` real, the imaginary part of `(u - iv)·N(u + iv)` is
`u·(Im N)u + v·(Im N)v`. -/
private theorem im_dotProduct_mulVec_add_I_smul {N : Matrix ι ι ℂ} (hN : Nᵀ = N) (u v : ι → ℝ) :
    (((fun i ↦ (u i : ℂ)) - I • fun i ↦ (v i : ℂ)) ⬝ᵥ
      (N *ᵥ ((fun i ↦ (u i : ℂ)) + I • fun i ↦ (v i : ℂ)))).im =
      u ⬝ᵥ (N.map Complex.im *ᵥ u) + v ⬝ᵥ (N.map Complex.im *ᵥ v) := by
  have hcross : (fun i ↦ (u i : ℂ)) ⬝ᵥ (N *ᵥ fun i ↦ (v i : ℂ)) =
      (fun i ↦ (v i : ℂ)) ⬝ᵥ (N *ᵥ fun i ↦ (u i : ℂ)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hN, dotProduct_comm]
  rw [im_dotProduct_mulVec_ofReal u, im_dotProduct_mulVec_ofReal v, ← add_im]
  congr 1
  rw [mulVec_add, mulVec_smul, sub_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hcross]
  simp only [smul_eq_mul]
  linear_combination -((fun i ↦ (v i : ℂ)) ⬝ᵥ (N *ᵥ fun i ↦ (v i : ℂ))) * I_mul_I

/-- If `-Ω⁻¹` lies in the Siegel upper half space, so does `Ω`. -/
private theorem forall_pos_of_neg_inv (hΩ : Ω.IsSymm)
    (h : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ ((-Ω⁻¹).map Complex.im *ᵥ x)) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x) := by
  have hu : IsUnit Ω.det := by
    have h' := isUnit_det (Ω := -Ω⁻¹)
      (by rw [IsSymm, transpose_neg, transpose_nonsing_inv, hΩ.eq]) h
    rwa [← isUnit_iff_isUnit_det, IsUnit.neg_iff, isUnit_iff_isUnit_det,
      isUnit_nonsing_inv_det_iff] at h'
  -- For `w = Ωx = u + iv` the number `conj w·(-Ω⁻¹)w = -conj (x·Ωx)` has imaginary part
  -- `u·Yu + v·Yv` with `Y = Im (-Ω⁻¹)`.
  set N := -Ω⁻¹ with hN
  have hNs : Nᵀ = N := by rw [hN, transpose_neg, transpose_nonsing_inv, hΩ.eq]
  set X : ι → ℂ := fun i ↦ (x i : ℂ) with hX
  set u : ι → ℝ := fun i ↦ ((Ω *ᵥ X) i).re
  set v : ι → ℝ := fun i ↦ ((Ω *ᵥ X) i).im
  have hw : Ω *ᵥ X = (fun i ↦ (u i : ℂ)) + I • fun i ↦ (v i : ℂ) := by
    funext i
    simp [u, v, mul_comm I, re_add_im]
  have hNw : N *ᵥ ((fun i ↦ (u i : ℂ)) + I • fun i ↦ (v i : ℂ)) = -X := by
    rw [← hw, hN, neg_mulVec, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have hval : x ⬝ᵥ (Ω.map Complex.im *ᵥ x) =
      u ⬝ᵥ (N.map Complex.im *ᵥ u) + v ⬝ᵥ (N.map Complex.im *ᵥ v) := by
    rw [← im_dotProduct_mulVec_add_I_smul hNs, hNw, im_dotProduct_mulVec_ofReal, ← hX, hw]
    simp [dotProduct, X, mul_comm]
  have hnonneg (y : ι → ℝ) : 0 ≤ y ⬝ᵥ (N.map Complex.im *ᵥ y) := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · exact (h y hy).le
  rw [hval]
  by_cases hu0 : u = 0
  · refine add_pos_of_nonneg_of_pos (hnonneg u) (h v fun hv0 ↦ hx ?_)
    have hX0 : X = 0 := by
      rw [← neg_eq_zero, ← hNw, hu0, hv0]
      simp [← Pi.zero_def]
    funext i
    simpa [X] using congrFun hX0 i
  · exact add_pos_of_pos_of_nonneg (h u hu0) (hnonneg v)

/-- **Inversion law with characteristics.** For `Ω` symmetric and real characteristics `a`, `b`,
`θ[-b, a](Ω⁻¹z | -Ω⁻¹) = s(Ω) exp (πi z·Ω⁻¹z - 2πi a·b) θ[a, b](z | Ω)`, where
`s(Ω) = sqrtDet (-iΩ)` is the continuous square root of `det (-iΩ)` with `s(i) = 1`. The
law is about `Ω` with positive-definite imaginary part; for other `Ω` neither theta series converges
and both sides are `0`. -/
theorem riemannThetaChar_inversion (hΩ : Ω.IsSymm) (a b : ι → ℝ) (z : ι → ℂ) :
    riemannThetaChar (-b) a (Ω⁻¹ *ᵥ z) (-Ω⁻¹) =
      sqrtDet (-I • Ω) * cexp (π * I * (z ⬝ᵥ (Ω⁻¹ *ᵥ z)) -
        2 * π * I * ((fun i ↦ (a i : ℂ)) ⬝ᵥ fun i ↦ (b i : ℂ))) * riemannThetaChar a b z Ω := by
  by_cases hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)
  · exact riemannThetaChar_inversion_of_pos hΩ hpos a b z
  · rw [riemannThetaChar_def, riemannThetaChar_def, tsum_eq_zero_of_not_summable,
      tsum_eq_zero_of_not_summable (summable_riemannThetaCharTerm_iff.not.mpr hpos), mul_zero]
    exact summable_riemannThetaCharTerm_iff.not.mpr fun h ↦ hpos (forall_pos_of_neg_inv hΩ h)

/-- **Inversion law** of the Riemann theta function: for `Ω` symmetric,
`θ(Ω⁻¹z | -Ω⁻¹) = s(Ω) exp (πi z·Ω⁻¹z) θ(z | Ω)`, where `s(Ω) = sqrtDet (-iΩ)` is the continuous
square root of `det (-iΩ)` with `s(i) = 1`. If `Im Ω` is not positive definite, both
sides are `0`. -/
theorem riemannTheta_inversion (hΩ : Ω.IsSymm) (z : ι → ℂ) :
    riemannTheta (Ω⁻¹ *ᵥ z) (-Ω⁻¹) =
      sqrtDet (-I • Ω) * cexp (π * I * (z ⬝ᵥ (Ω⁻¹ *ᵥ z))) * riemannTheta z Ω := by
  simpa [riemannTheta_def, dotProduct] using riemannThetaChar_inversion hΩ 0 0 z

/-- The inversion law in genus at most two, with the principal square root of `det (-iΩ)`. -/
theorem riemannTheta_inversion_of_card_le_two (hι : Fintype.card ι ≤ 2) (hΩ : Ω.IsSymm)
    (z : ι → ℂ) :
    riemannTheta (Ω⁻¹ *ᵥ z) (-Ω⁻¹) =
      (-I • Ω).det ^ (2⁻¹ : ℂ) * cexp (π * I * (z ⬝ᵥ (Ω⁻¹ *ᵥ z))) * riemannTheta z Ω := by
  rw [riemannTheta_inversion hΩ]
  by_cases hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)
  · rw [sqrtDet_eq_cpow_of_card_le_two hι (hΩ.smul (-I)) (posDef_re_neg_I_smul hΩ hpos)]
  · rw [riemannTheta_def, riemannThetaChar_def,
      tsum_eq_zero_of_not_summable (summable_riemannThetaCharTerm_iff.not.mpr hpos), mul_zero,
      mul_zero]

end TauCeti
