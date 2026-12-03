/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Analysis.Complex.UnitDisc.Manifold
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Zero charges of pseudoholomorphic discs through a regular zero

Let `F` be a complex normed space, `J : F → (F →L[ℝ] F)` a field of real endomorphisms with
`J(0) v = i v`, such as an almost complex structure in coordinates centred at a point where it is
standard, and let `f : F → ℂ` be continuous, vanishing at `0`, with a real derivative `L` at `0`
which is onto. Near `0` the zero set `Z = f⁻¹(0)` is then a surface with tangent plane `ker L`.
This file compares the zero charges `ContinuousMap.zeroCharge f σ` of the `J`-holomorphic discs
`σ` through `0` with the position of `ker L` relative to `J(0) = i`.

**The zero charge of a disc through a regular zero.** A disc `u` with `u(0) = 0` solving
`∂ₛu + J(u) ∂ₜu = 0` has a complex-linear first jet, `du(0) w = w • ξ` with `ξ = ∂ₛu(0)`
(`TauCeti.fderiv_eq_restrictScalars_toSpanSingleton_of_add_apply_eq_zero`). So `f ∘ u` has the
real derivative `w ↦ L (w • ξ)` at `0`, of determinant the oriented area
`Im (conj (L ξ) L (I • ξ))`. When this area is nonzero, `0` is an isolated zero of `f ∘ u`, and
the discs `z ↦ u (r z)` of small radius `r` meet `Z` only at their centre, with zero charge the
sign of the area (`TauCeti.preimage_eq_singleton_and_zeroCharge_eq_sign`): `+1` if the disc
crosses `Z` positively, `-1` if negatively.

**Negative charges detect non-complex tangent planes.** If `ker L` is not a complex line, the
oriented area is negative in some direction `ξ`
(`TauCeti.exists_im_conj_mul_apply_I_smul_neg`), and for a structure `J` of class `C²` near `0`
a `J`-holomorphic disc with first jet `ξ` exists
(`TauCeti.exists_fderiv_one_add_apply_fderiv_I_eq_zero_of_contDiffAt`). Such a disc has zero
charge `-1` (`TauCeti.exists_zeroCharge_eq_neg_one`). Contrapositively, if every
`J`-holomorphic disc through `0` meeting `Z` in a compact set has nonnegative zero charge, as the
integers of a positive cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) do, then
`ker L` is stable under `i`: the tangent plane of `Z` at `0` is a complex line
(`TauCeti.apply_I_smul_eq_zero_of_forall_zeroCharge_nonneg`). This is the first-order part of
the regularity of the support of a positive cohomology assignment where it is a smooth surface,
in Taubes's reconstruction of pseudoholomorphic curves from such assignments.

The orientation matters: for the conjugate `conj ∘ f` of a function with complex tangent plane,
every transverse `J`-disc has zero charge `-1`, although the zero set is the same.

## Main results

* `TauCeti.preimage_eq_singleton_and_zeroCharge_eq_sign`: a small disc through a regular zero
  with complex-linear first jet `ξ` meets `Z` only at its centre, with zero charge
  `sign Im (conj (L ξ) L (I • ξ))`.
* `TauCeti.exists_zeroCharge_eq_neg_one`: if `ker L` is not a complex line, some `J`-holomorphic
  disc through `0` has zero charge `-1`.
* `TauCeti.apply_I_smul_eq_zero_of_forall_zeroCharge_nonneg`: if all `J`-holomorphic discs
  through `0` have nonnegative zero charges, `ker L` is a complex line.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Function Metric Set Topology
open scoped Complex.UnitDisc

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The first jet of a pseudoholomorphic disc at a point where the structure is standard.** If
`u` solves `∂ₛu + J(u) ∂ₜu = 0` at `z` and `J(u z)` is multiplication by `i`, then the real
derivative of `u` at `z` is complex linear: `du(z) w = w • ∂ₛu(z)`. -/
theorem fderiv_eq_restrictScalars_toSpanSingleton_of_add_apply_eq_zero {u : ℂ → F}
    {J : F → F →L[ℝ] F} {z : ℂ} (hJ : ∀ v, J (u z) v = I • v)
    (hu : fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) :
    fderiv ℝ u z =
      (ContinuousLinearMap.toSpanSingleton ℂ (fderiv ℝ u z 1)).restrictScalars ℝ := by
  set T := fderiv ℝ u z
  -- Multiplying `T 1 + i T i = 0` by `i` gives `T i = i T 1`.
  have hI : T I = I • T 1 := by
    rw [hJ] at hu
    have := congrArg (I • ·) hu
    simp only [smul_add, smul_smul, I_mul_I, neg_one_smul, smul_zero] at this
    exact (eq_of_sub_eq_zero (by rw [sub_eq_neg_add, add_comm]; exact this)).symm
  refine ContinuousLinearMap.coe_injective (Complex.basisOneI.ext fun i ↦ ?_)
  fin_cases i <;> simp [Complex.coe_basisOneI, hI]

/-- **The zero charge of a small disc through a regular zero.** Let `f : F → ℂ` vanish at `x`
with real derivative `L` there, and let `u : ℂ → F` pass through `x` at `0` with complex-linear
first jet `w ↦ w • ξ`. If the oriented area `a = Im (conj (L ξ) L (I • ξ))` is nonzero, then every
disc `σ(z) = u (r z)` of small radius `r > 0` meets `f⁻¹(0)` only at its centre, with zero charge
`sign a`. -/
theorem preimage_eq_singleton_and_zeroCharge_eq_sign {f : C(F, ℂ)} {L : F →L[ℝ] ℂ} {x : F}
    (hf : HasFDerivAt f L x) (hfx : f x = 0) {u : ℂ → F} {ξ : F}
    (hu : HasFDerivAt u ((ContinuousLinearMap.toSpanSingleton ℂ ξ).restrictScalars ℝ) 0)
    (hux : u 0 = x) (ha : (conj (L ξ) * L (I • ξ)).im ≠ 0) :
    ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ σ : C(𝔻, F), (∀ z : 𝔻, σ z = u (r * z)) →
      σ ⁻¹' (f ⁻¹' {0}) = {0} ∧
        f.zeroCharge σ = SignType.sign (conj (L ξ) * L (I • ξ)).im := by
  set a := (conj (L ξ) * L (I • ξ)).im
  set D := L.comp ((ContinuousLinearMap.toSpanSingleton ℂ ξ).restrictScalars ℝ)
  have hD : HasFDerivAt (fun w ↦ f (u w)) D 0 := (hux ▸ hf).comp 0 hu
  -- The determinant of `w ↦ r • D w` is `r² a`, through the values at `1` and `I`.
  have hdet : ∀ r : ℝ, (r • D).det = r ^ 2 * a := fun r ↦ by
    rw [ContinuousLinearMap.det, LinearMap.det_complex]
    simp [D, a, Complex.mul_im]
    ring
  have hD0 : D.det ≠ 0 := by simpa using (hdet 1).trans_ne (by simpa using ha)
  -- `0` is an isolated zero of `f ∘ u`.
  obtain ⟨δ, hδ, hne⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (hD.eventually_ne (c := 0) ⟨_, (D.toContinuousLinearEquivOfDetNeZero hD0).antilipschitzWith⟩))
  refine ⟨δ, hδ, fun r hr hrδ σ hσ ↦ ?_⟩
  have hfib : σ ⁻¹' (f ⁻¹' {0}) = {0} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, hσ]
    refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz, Complex.UnitDisc.coe_zero, mul_zero, hux, hfx]⟩
    by_contra h0
    refine hne (y := (r : ℂ) * z) ?_ ?_ hz
    · rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (mul_lt_of_lt_one_right hr z.norm_lt_one).trans hrδ
    · exact mul_ne_zero (ofReal_ne_zero.2 hr.ne') (Complex.UnitDisc.coe_eq_zero.not.2 h0)
  refine ⟨hfib, ?_⟩
  have hfib' : (f.comp σ) ⁻¹' {0} = {0} := by
    rw [ContinuousMap.coe_comp, preimage_comp, hfib]
  -- The disc map `z ↦ f (u (r z))` has derivative `r • D` at the centre, of determinant `r² a`.
  have hφ : HasFDerivAt (fun w : ℂ ↦ f (u (r * w))) (r • D) ((0 : 𝔻) : ℂ) := by
    have hr' : HasFDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r • ContinuousLinearMap.id ℝ ℂ) 0 := by
      convert (hasFDerivAt_id (0 : ℂ)).const_smul r using 1
      funext w
      simp [real_smul]
    have hD' : HasFDerivAt (fun w ↦ f (u w)) D ((r : ℂ) * 0) := by rwa [mul_zero]
    rw [Complex.UnitDisc.coe_zero]
    have h := hD'.comp (0 : ℂ) hr'
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h
    exact h
  have h := (complexHomologicalOrientation ℂ).localIndex_comap_eq_sign_det
    Complex.finrank_real_complex Complex.UnitDisc.isOpenEmbedding_coe IsOpenEmbedding.id
    (f := f.comp σ) (x := 0) (.of_forall fun z ↦ by simp [hσ]) hφ
    (by rw [hdet]; exact mul_ne_zero (by positivity) ha)
  rw [HomologicalOrientation.comap_id, hdet, sign_mul, sign_pos (by positivity : 0 < r ^ 2),
    one_mul] at h
  rw [ContinuousMap.zeroCharge_eq_localDegree (complexHomologicalOrientation ℂ),
    HomologicalOrientation.localDegree_eq_localIndex _ _
    Complex.finrank_real_complex Complex.finrank_real_complex _ hfib', h]

variable [FiniteDimensional ℂ F] {J : F → F →L[ℝ] F} {f : C(F, ℂ)} {L : F →L[ℝ] ℂ}

/-- **A pseudoholomorphic disc of zero charge `-1`.** Let `J` be of class `C²` near `0` with
`J(0) v = i v`, and let `f` vanish at `0` with real derivative `L` there, onto `ℂ`. If the kernel
of `L`, the tangent plane of `f⁻¹(0)` at `0`, is not a complex line, there is a disc `u` through
`0` solving `∂ₛu + J(u) ∂ₜu = 0` such that, for some radius `r`, the disc `σ(z) = u (r z)` meets
`f⁻¹(0)` only at its centre and has zero charge `-1`. -/
theorem exists_zeroCharge_eq_neg_one (hJ : ContDiffAt ℝ 2 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hf : HasFDerivAt f L 0) (hf0 : f 0 = 0) (hL : Surjective L) {k : F} (hk : L k = 0)
    (hIk : L (I • k) ≠ 0) :
    ∃ ε > 0, ∃ u : ℂ → F, ContDiffOn ℝ 1 u (ball 0 ε) ∧ u 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) ε, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) ∧
      ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∃ σ : C(𝔻, F), (∀ z : 𝔻, σ z = u (r * z)) ∧
        σ ⁻¹' (f ⁻¹' {0}) = {0} ∧ f.zeroCharge σ = -1 := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ, (conj (L ξ) * L (I • ξ)).im < 0 :=
    exists_im_conj_mul_apply_I_smul_neg (L := (L : F →ₗ[ℝ] ℂ)) hL hk hIk
  obtain ⟨ε, hε, u, huC, hu0, hu1, hCR⟩ :=
    exists_fderiv_one_add_apply_fderiv_I_eq_zero_of_contDiffAt hJ hJ0 ξ
  have hu : HasFDerivAt u ((ContinuousLinearMap.toSpanSingleton ℂ ξ).restrictScalars ℝ) 0 := by
    have hd := ((huC.differentiableOn one_ne_zero).differentiableAt
      (ball_mem_nhds 0 hε)).hasFDerivAt
    rwa [fderiv_eq_restrictScalars_toSpanSingleton_of_add_apply_eq_zero (by rwa [hu0])
      (hCR 0 (mem_ball_self hε)), hu1] at hd
  obtain ⟨δ, hδ, hσ⟩ := preimage_eq_singleton_and_zeroCharge_eq_sign hf hf0 hu hu0 hξ.ne
  set r := min δ ε / 2
  have hr : 0 < r := by positivity
  have hrδ : r < δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)
  have hrε : r < ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)
  -- The disc of radius `r` lies in the domain `ball 0 ε` of `u`.
  have hmaps : ∀ z : 𝔻, (r : ℂ) * z ∈ ball (0 : ℂ) ε := fun z ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_lt_of_lt_one_right hr z.norm_lt_one).trans hrε
  let σ : C(𝔻, F) := ⟨fun z ↦ u (r * z), huC.continuousOn.comp_continuous (by fun_prop) hmaps⟩
  obtain ⟨hfib, hcharge⟩ := hσ r hr hrδ σ fun _ ↦ rfl
  refine ⟨ε, hε, u, huC, hu0, hCR, r, hr, hrε, σ, fun _ ↦ rfl, hfib, ?_⟩
  rw [hcharge, sign_neg hξ]
  rfl

/-- **Nonnegative zero charges force a complex tangent plane.** Let `J` be of class `C²` near `0`
with `J(0) v = i v`, and let `f` vanish at `0` with real derivative `L` there, onto `ℂ`. Suppose
every disc `σ(z) = u (r z)`, for `u` solving `∂ₛu + J(u) ∂ₜu = 0` on a ball about `0` with
`u(0) = 0` and `r` smaller than its radius, which meets `f⁻¹(0)` in a compact set, has nonnegative
zero charge. Then the kernel of `L`, the tangent plane of `f⁻¹(0)` at `0`, is stable under `i`. -/
theorem apply_I_smul_eq_zero_of_forall_zeroCharge_nonneg (hJ : ContDiffAt ℝ 2 J 0)
    (hJ0 : ∀ v, J 0 v = I • v) (hf : HasFDerivAt f L 0) (hf0 : f 0 = 0) (hL : Surjective L)
    (hpos : ∀ ε > 0, ∀ u : ℂ → F, ContDiffOn ℝ 1 u (ball 0 ε) → u 0 = 0 →
      (∀ z ∈ ball (0 : ℂ) ε, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) →
      ∀ r : ℝ, 0 < r → r < ε → ∀ σ : C(𝔻, F), (∀ z : 𝔻, σ z = u (r * z)) →
        IsCompact (σ ⁻¹' (f ⁻¹' {0})) → 0 ≤ f.zeroCharge σ)
    {k : F} (hk : L k = 0) : L (I • k) = 0 := by
  by_contra hIk
  obtain ⟨ε, hε, u, huC, hu0, hCR, r, hr, hrε, σ, hσ, hfib, hcharge⟩ :=
    exists_zeroCharge_eq_neg_one hJ hJ0 hf hf0 hL hk hIk
  have := hpos ε hε u huC hu0 hCR r hr hrε σ hσ (hfib ▸ isCompact_singleton)
  omega

end TauCeti
