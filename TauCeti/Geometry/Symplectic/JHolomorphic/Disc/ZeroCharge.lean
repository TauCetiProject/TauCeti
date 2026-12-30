/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ZeroCharge
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Rescaling
import TauCeti.Analysis.Calculus.FDeriv.Comp

/-!
# Zero charges of pseudoholomorphic discs through a regular zero

Let `F` be a complex normed space, `J : F → (F →L[ℝ] F)` a field of real endomorphisms with
`J(0) v = i v`, such as an almost complex structure in coordinates centred at a point where it is
standard, and let `f : F → ℂ` be continuous, vanishing at `0`, with a real derivative `L` at `0`
which is onto. The kernel `ker L` has real codimension `2`, and when `f` is `C¹` near `0`, the
zero set `Z = f⁻¹(0)` is near `0` a submanifold of real codimension `2` with tangent space
`ker L` at `0`. This file compares the zero charges `ContinuousMap.zeroCharge f σ` of the
`J`-holomorphic discs `σ` through `0` with the position of `ker L` relative to `J(0) = i`.

**The zero charge of a disc through a regular zero.** A disc `u` with `u(0) = 0` solving
`∂ₛu + J(u) ∂ₜu = 0` has a complex-linear first jet, `du(0) w = w • ξ` with `ξ = ∂ₛu(0)`
(`TauCeti.fderiv_eq_restrictScalars_toSpanSingleton_of_add_apply_eq_zero`). So `f ∘ u` has the
real derivative `w ↦ L (w • ξ)` at `0`, of determinant the oriented area
`Im (conj (L ξ) L (I • ξ))`. When this area is nonzero, `0` is an isolated zero of `f ∘ u`, and
the discs `z ↦ u (r z)` of small radius `r` meet `Z` only at their centre, with zero charge the
sign of the area: `+1` if the disc crosses `Z` positively, `-1` if negatively. This holds for any
disc `u` through a zero `p` of a function `g` on a real normed space, with real derivative `D` at
the centre, the area being `Im (conj (L (D 1)) L (D I))`
(`TauCeti.preimage_eq_singleton_and_zeroCharge_eq_sign`).

**Negative charges detect non-complex tangent planes.** If `ker L` is not a complex subspace, the
oriented area is negative in some direction `ξ`
(`TauCeti.exists_im_conj_mul_apply_neg`), and for a structure `J` of class `C²` near `0`
a `J`-holomorphic disc with first jet `ξ` exists
(`TauCeti.exists_fderiv_one_add_apply_fderiv_I_eq_zero_of_contDiffAt`). Such a disc has zero
charge `-1` (`TauCeti.exists_zeroCharge_eq_neg_one`), as the case `J(0) = i` of the general
statement below. Contrapositively, if every
`J`-holomorphic disc through `0` meeting `Z` in a compact set has nonnegative zero charge, then
`ker L` is stable under `i`: it is a complex hyperplane
(`TauCeti.apply_I_smul_eq_zero_of_forall_zeroCharge_nonneg`). The integers of a positive
cohomology assignment (`TauCeti.PositiveCohomologyAssignment`) are abstract charges, not zero
charges of `f`, but near a piece of its support cut out by a `C¹` submersion `f` to `ℂ` they are a
fixed multiple of the zero charges of `f`; the discs of this file then determine the sign of the
multiple, and give the first-order part of the regularity of that support, in Taubes's
reconstruction of pseudoholomorphic curves from such assignments. For this, the structure is not
assumed standard at the base point: for `J` on a real space `E` with `J(p)² = -1`, and a direction
`ξ` in which the oriented area `Im (conj (L ξ) L (J(p) ξ))` is nonzero, there is a `J`-holomorphic
disc through `p`, in any given neighbourhood of `p`, whose zero charge is the sign of this area
(`TauCeti.exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_zeroCharge_eq_sign`). All these zero
charges come from `TauCeti.preimage_eq_singleton_and_zeroCharge_eq_sign_det`: near a nondegenerate
zero of `g : ℂ → ℂ`, with real derivative `D`, the zero charge of `z ↦ g (r z)` is
`sign (det D)`.

The orientation matters: replacing `f` by its conjugate `conj ∘ f` keeps the zero set but flips
the sign of every transverse zero charge. For instance, if `L` is complex linear, every transverse
`J`-disc has zero charge `+1` for `f` and `-1` for `conj ∘ f`.

## Main results

* `TauCeti.exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_zeroCharge_eq_sign`: a
  `J`-holomorphic disc through a regular zero `p` whose zero charge is the sign of the oriented
  area `Im (conj (L ξ) L (J(p) ξ))` in a given direction `ξ`.
* `TauCeti.exists_zeroCharge_eq_neg_one`: if `ker L` is not a complex subspace, some `J`-holomorphic
  disc through `0` has zero charge `-1`.
* `TauCeti.apply_I_smul_eq_zero_of_forall_zeroCharge_nonneg`: if all `J`-holomorphic discs
  through `0` have nonnegative zero charges, `ker L` is a complex subspace.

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
    linear_combination (norm := match_scalars <;> simp) (-I) • hu
  refine ContinuousLinearMap.coe_injective (Complex.basisOneI.ext fun i ↦ ?_)
  fin_cases i <;> simp [Complex.coe_basisOneI, hI]

section PrescribedDirection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {J : E → E →L[ℝ] E} {p : E} {W : Set E} {g : E → ℂ} {L : E →L[ℝ] ℂ} {ξ : E}

/-- A pseudoholomorphic disc `u` on a ball `B(0, ε)` through a regular zero `p` of `g`, with image
in `W`, and a radius `r < ε` such that `z ↦ g (u (r z))` vanishes only at the centre of the unit
disc, with zero charge the sign of the oriented area `Im (conj (L ξ) L (J(p) ξ))`. -/
private theorem exists_ball_fderiv_one_add_apply_fderiv_I_eq_zero_and_zeroCharge_eq_sign
    (hJ : ContDiffAt ℝ 2 J p) (hJp : ∀ v, J p (J p v) = -v) (hW : W ∈ 𝓝 p)
    (hg : HasFDerivAt g L p) (hgp : g p = 0) (ha : (conj (L ξ) * L (J p ξ)).im ≠ 0) :
    ∃ ε > 0, ∃ u : ℂ → E, ContDiffOn ℝ 1 u (ball 0 ε) ∧ u 0 = p ∧ MapsTo u (ball 0 ε) W ∧
      (∀ z ∈ ball (0 : ℂ) ε, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) ∧
      ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∀ b : C(𝔻, ℂ), (∀ z : 𝔻, b z = g (u (r * z))) →
        b ⁻¹' {0} = {0} ∧
          (ContinuousMap.id ℂ).zeroCharge b = SignType.sign (conj (L ξ) * L (J p ξ)).im := by
  obtain ⟨ε, hε, u, huC, hu0, hu1, hCR⟩ :=
    exists_fderiv_one_add_apply_fderiv_I_eq_zero_of_apply_apply_eq_neg hJ hJp ξ
  have hud (z : ℂ) (hz : z ∈ ball (0 : ℂ) ε) : DifferentiableAt ℝ u z :=
    (huC.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hz)
  have h0 := mem_ball_self (x := (0 : ℂ)) hε
  -- The first jet of `u` at `0` is `ξ`, `J(p) ξ`.
  have hI : fderiv ℝ u 0 I = J p ξ := by
    have h := congrArg (J p) (hCR 0 h0)
    rw [hu0, hu1, map_add, hJp, map_zero, add_neg_eq_zero] at h
    exact h.symm
  obtain ⟨δ, hδ, hcharge⟩ := preimage_eq_singleton_and_zeroCharge_eq_sign hg hgp
    (hud 0 h0).hasFDerivAt hu0 (by rwa [hu1, hI])
  rw [hu1, hI] at hcharge
  -- Shrink the ball so that `u` maps it into `W`, and choose a radius below `δ`.
  obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.1
    (inter_mem (ball_mem_nhds 0 hε) ((hud 0 h0).continuousAt.preimage_mem_nhds (hu0.symm ▸ hW)))
  set r := min δ η / 2
  have hr : 0 < r := by positivity
  have hrδ : r < δ := (half_lt_self (lt_min hδ hη)).trans_le (min_le_left _ _)
  have hrη : r < η := (half_lt_self (lt_min hδ hη)).trans_le (min_le_right _ _)
  exact ⟨η, hη, u, huC.mono fun z hz ↦ (hηW hz).1, hu0, fun z hz ↦ (hηW hz).2,
    fun z hz ↦ hCR z (hηW hz).1, r, hr, hrη, hcharge r hr hrδ⟩

/-- **A pseudoholomorphic disc through a regular zero with zero charge the sign of an oriented
area.** Let `J`, on a finite-dimensional real normed space `E`, be of class `C²` near `p` with
`J(p)² = -1`, let `W` be a neighbourhood of `p`, and let `g : E → ℂ` vanish at `p` with real
derivative `L` there. If the oriented area `a = Im (conj (L ξ) L (J(p) ξ))` in the direction `ξ` is
nonzero, there is a disc `u` through `p` with image in `W`, solving `∂ₛu + J(u) ∂ₜu = 0` on the
unit disc, on which `g ∘ u` vanishes only at the centre, with zero charge `sign a`. -/
theorem exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_zeroCharge_eq_sign
    (hJ : ContDiffAt ℝ 2 J p) (hJp : ∀ v, J p (J p v) = -v) (hW : W ∈ 𝓝 p)
    (hg : HasFDerivAt g L p) (hgp : g p = 0) (ha : (conj (L ξ) * L (J p ξ)).im ≠ 0) :
    ∃ u : ℂ → E, u 0 = p ∧ DifferentiableOn ℝ u (ball 0 1) ∧ MapsTo u (ball 0 1) W ∧
      (∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) ∧
      ∀ b : C(𝔻, ℂ), (∀ z : 𝔻, b z = g (u z)) → b ⁻¹' {0} = {0} ∧
        (ContinuousMap.id ℂ).zeroCharge b = SignType.sign (conj (L ξ) * L (J p ξ)).im := by
  obtain ⟨ε, -, u, huC, hu0, huW, hCR, r, hr, hrε, hcharge⟩ :=
    exists_ball_fderiv_one_add_apply_fderiv_I_eq_zero_and_zeroCharge_eq_sign hJ hJp hW hg hgp ha
  -- Rescale `u` to the unit disc: `z ↦ u (r z)`.
  have hmaps (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (r : ℂ) * z ∈ ball (0 : ℂ) ε :=
    Complex.UnitDisc.mul_coe_mem_ball ((Complex.norm_of_nonneg hr.le).trans_lt hrε)
      (.mk z (mem_ball_zero_iff.1 hz))
  have hud (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : DifferentiableAt ℝ u (r * z) :=
    (huC.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hmaps z hz))
  refine ⟨fun z ↦ u (r * z), by simp [hu0],
    fun z hz ↦ ((hud z hz).comp z (by fun_prop)).differentiableWithinAt,
    fun z hz ↦ huW (hmaps z hz), fun z hz ↦ ?_, hcharge⟩
  -- The real rescaling multiplies the Cauchy–Riemann expression by `r`.
  have h (v : ℂ) : fderiv ℝ (fun w ↦ u (r * w)) z v = r • fderiv ℝ u (r * z) v := by
    have h := fderiv_comp_smul_apply (𝕜 := ℝ) u r z v
    rw [map_smul] at h
    simpa only [real_smul] using h
  rw [h, h, map_smul, ← smul_add, hCR _ (hmaps z hz), smul_zero]

end PrescribedDirection

variable [FiniteDimensional ℂ F] {J : F → F →L[ℝ] F} {f : C(F, ℂ)} {L : F →L[ℝ] ℂ}

/-- **A pseudoholomorphic disc of zero charge `-1`.** Let `J` be of class `C²` near `0` with
`J(0) v = i v`, and let `f` vanish at `0` with real derivative `L` there, onto `ℂ`. If the kernel
of `L` (the tangent space of `f⁻¹(0)` at `0` when `f` is `C¹` near `0`) is not a complex subspace,
there is a disc `u` through `0` solving `∂ₛu + J(u) ∂ₜu = 0` such that, for some radius `r`, the
disc `σ(z) = u (r z)` meets `f⁻¹(0)` only at its centre and has zero charge `-1`. -/
theorem exists_zeroCharge_eq_neg_one (hJ : ContDiffAt ℝ 2 J 0) (hJ0 : ∀ v, J 0 v = I • v)
    (hf : HasFDerivAt f L 0) (hf0 : f 0 = 0) (hL : Surjective L) {k : F} (hk : L k = 0)
    (hIk : L (I • k) ≠ 0) :
    ∃ ε > 0, ∃ u : ℂ → F, ContDiffOn ℝ 1 u (ball 0 ε) ∧ u 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) ε, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) ∧
      ∃ r : ℝ, 0 < r ∧ r < ε ∧ ∃ σ : C(𝔻, F), (∀ z : 𝔻, σ z = u (r * z)) ∧
        σ ⁻¹' (f ⁻¹' {0}) = {0} ∧ f.zeroCharge σ = -1 := by
  obtain ⟨ξ, hξ⟩ := exists_im_conj_mul_apply_neg (L := (L : F →ₗ[ℝ] ℂ))
    (A := DistribSMul.toLinearMap ℝ F I) hL hk (by simpa using hIk)
  simp only [DistribSMul.toLinearMap_apply, ContinuousLinearMap.coe_coe] at hξ
  have hJp (v : F) : J 0 (J 0 v) = -v := by rw [hJ0, hJ0, smul_smul, I_mul_I, neg_one_smul]
  obtain ⟨ε, hε, u, huC, hu0, -, hCR, r, hr, hrε, hcharge⟩ :=
    exists_ball_fderiv_one_add_apply_fderiv_I_eq_zero_and_zeroCharge_eq_sign hJ hJp univ_mem hf
      hf0 (ξ := ξ) (by rw [hJ0]; exact hξ.ne)
  -- The disc of radius `r` lies in the domain `ball 0 ε` of `u`.
  have hmaps : ∀ z : 𝔻, (r : ℂ) * z ∈ ball (0 : ℂ) ε :=
    Complex.UnitDisc.mul_coe_mem_ball ((Complex.norm_of_nonneg hr.le).trans_lt hrε)
  let σ : C(𝔻, F) := ⟨fun z ↦ u (r * z), huC.continuousOn.comp_continuous (by fun_prop) hmaps⟩
  obtain ⟨hfib, hσ⟩ := hcharge (f.comp σ) fun _ ↦ rfl
  refine ⟨ε, hε, u, huC, hu0, hCR, r, hr, hrε, σ, fun _ ↦ rfl, ?_, ?_⟩
  · rwa [ContinuousMap.coe_comp, preimage_comp] at hfib
  · rw [← ContinuousMap.id_zeroCharge_comp, hσ, hJ0, sign_neg hξ, SignType.coe_neg_one]

/-- **Nonnegative zero charges force a complex tangent plane.** Let `J` be of class `C²` near `0`
with `J(0) v = i v`, and let `f` vanish at `0` with real derivative `L` there, onto `ℂ`. Suppose
every disc `σ(z) = u (r z)`, for `u` solving `∂ₛu + J(u) ∂ₜu = 0` on a ball about `0` with
`u(0) = 0` and `r` smaller than its radius, which meets `f⁻¹(0)` in a compact set, has nonnegative
zero charge. Then the kernel of `L` (the tangent space of `f⁻¹(0)` at `0` when `f` is `C¹` near
`0`) is stable under `i`. -/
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
