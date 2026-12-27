/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Helmholtz.Kernel
public import TauCeti.Analysis.PDE.Helmholtz.Radiation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.GreenShell
import TauCeti.Analysis.PDE.Helmholtz.Distribution
import TauCeti.Analysis.PDE.Helmholtz.Infinity

/-!
# Green's representation of a radiating solution outside a ball

Let `V` have dimension `d ≥ 2`, let `k > 0`, and let `u` be a radiating solution of the Helmholtz
equation `Δu + k²u = 0` on the exterior `|y| > R₀` of a ball (`TauCeti.IsHelmholtzOn`,
`TauCeti.IsRadiating`). Write `Φ_k` for the outgoing fundamental solution
`TauCeti.helmholtzKernel`, `n(y) = y/|y|` for the outward normal of a sphere,
`∂_r u(y) = Du(y) n(y)`, and `ds` for the surface measure `TauCeti.boundaryMeasure` of a ball.
For every radius `r > R₀`:

* `u(x) = ∫_{|y| = r} (−u(y) DΦ_k(x − y) n(y) − ∂_r u(y) Φ_k(x − y)) ds(y)` for `|x| > r`
  (`TauCeti.IsHelmholtzOn.eq_integral_sphere_helmholtzKernel`);
* the same integral is `0` for `|x| < r`
  (`TauCeti.IsHelmholtzOn.integral_sphere_helmholtzKernel_eq_zero`).

Since `−DΦ_k(x − y) n(y)` is the derivative of `y ↦ Φ_k(x − y)` along `n(y)`, this is Green's
representation `u(x) = ∫ (u ∂_n Φ_k(x − ·) − ∂_n u Φ_k(x − ·)) ds` for the exterior of the sphere.
It recovers `u` outside a sphere from its values and normal derivatives on that sphere. In
particular a radiating solution on the whole space is zero
(`TauCeti.IsHelmholtzOn.eq_zero_of_isRadiating`). Inserting the far-field asymptotics of the kernel
(`TauCeti.isBigO_helmholtzKernel_sub_sub_farFieldConst_mul`) into the formula gives the far-field
pattern of `u`, and expanding the kernel by addition theorems gives the expansion of `u` in
spherical waves.

## The argument

Fix `R₀ < r < |x|` with `r > 0`. A smooth cut-off `χ` that is `0` near `|y| ≤ max R₀ 0` and for
large `|y|`, and `1` on a neighbourhood of `r ≤ |y| ≤ |x| + 1`, makes `φ = χu` a compactly
supported `C²` function with `φ(x) = u(x)`. Since `Φ_k(· − x)` is a fundamental solution of
`−(Δ + k²)` (`TauCeti.integral_helmholtzKernel_sub_mul_helmholtz`),
`−u(x) = ∫ Φ_k(y − x) (Δφ + k²φ)(y) dy`. The integrand vanishes off the two shells where `χ` is not
locally constant. On each of them Green's second identity
(`TauCeti.setIntegral_ball_sdiff_closedBall_mul_laplacian_sub_mul_laplacian`) leaves only the flux
`∫ (Φ_k(· − x) ∂_r u − u ∂_r Φ_k(· − x)) ds` through the bounding sphere on which `χ = 1`. Hence
`−u(x)` is the flux through `|y| = r` minus the flux through `|y| = |x| + 1`. The latter vanishes,
because `u` and `Φ_k(· − x)` are both radiating solutions on `|y| > |x|`
(`TauCeti.IsHelmholtzOn.integral_mul_radialDeriv_sub_mul_radialDeriv_eq_zero`). The same fact gives
the vanishing for `|x| < r`.

The cut-off replaces Green's identity on a shell punctured at `x`, which is not concentric with the
spheres.

## References

* D. Colton, R. Kress, *Inverse Acoustic and Electromagnetic Scattering Theory*, 4th ed.,
  Springer, 2019, Theorem 2.5.
-/

public section

open Filter Topology Module MeasureTheory Metric Set
open scoped Laplacian

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k R₀ r : ℝ} {u : V → ℂ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The derivative in `y` of the kernel `Φ_k(y − x)` is `−DΦ_k(x − y)`, since `Φ_k` is even. -/
private theorem fderiv_helmholtzKernel_sub_apply (x y v : V) :
    fderiv ℝ (fun z ↦ helmholtzKernel V k (z - x)) y v =
      -fderiv ℝ (helmholtzKernel V k) (x - y) v := by
  have h := fderiv_comp_neg (𝕜 := ℝ) (helmholtzKernel V k) (x - y)
  simp only [helmholtzKernel_neg, neg_sub] at h
  rw [fderiv_comp_sub, h]
  simp

/-- The flux `∫_{|y| = s} (K ∂_r φ − φ ∂_r K)` of the kernel `K = Φ_k(· − x)` with pole `x` and of
`φ` through the sphere of radius `s`, against the surface measure. -/
private noncomputable def kernelFlux (k : ℝ) (x : V) (φ : V → ℂ) (s : ℝ) : ℂ :=
  ∫ y in sphere (0 : V) s, (helmholtzKernel V k (y - x) * fderiv ℝ φ y (‖y‖⁻¹ • y) -
    φ y * fderiv ℝ (fun z ↦ helmholtzKernel V k (z - x)) y (‖y‖⁻¹ • y)) ∂μHE[finrank ℝ V - 1]

omit [FiniteDimensional ℝ V] in
/-- The flux only depends on the germs of `φ` at the points of the sphere. -/
private theorem kernelFlux_congr {x : V} {φ ψ : V → ℂ} {s : ℝ}
    (h : ∀ y ∈ sphere (0 : V) s, φ =ᶠ[𝓝 y] ψ) : kernelFlux k x φ s = kernelFlux k x ψ s :=
  setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
    simp only [(h y hy).eq_of_nhds, (h y hy).fderiv_eq]

omit [FiniteDimensional ℝ V] in
private theorem kernelFlux_zero (x : V) (s : ℝ) : kernelFlux k x 0 s = 0 := by
  simp [kernelFlux]

omit [FiniteDimensional ℝ V] in
/-- At radius `0` the sphere is the origin, where the radial derivative is zero. -/
private theorem kernelFlux_radius_zero (x : V) (φ : V → ℂ) : kernelFlux k x φ 0 = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
    rw [sphere_zero, mem_singleton_iff] at hy
    simp [hy]

/-- Green's second identity for the kernel `Φ_k(· − x)` and a function `φ` that is `C²` on a closed
shell `s₁ ≤ |y| ≤ s₂` not containing the pole `x`. -/
private theorem setIntegral_shell_eq_kernelFlux_sub (hk : 0 < k) {x : V} {φ : V → ℂ}
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hx : x ∉ closedBall (0 : V) s₂ \ ball 0 s₁)
    (hφ : ∀ y ∈ closedBall (0 : V) s₂ \ ball 0 s₁, ContDiffAt ℝ 2 φ y) :
    ∫ y in ball (0 : V) s₂ \ closedBall 0 s₁,
        helmholtzKernel V k (y - x) * (Δ φ y + (k : ℂ) ^ 2 * φ y) =
      kernelFlux k x φ s₂ - kernelFlux k x φ s₁ := by
  have hK := isHelmholtzOn_helmholtzKernel_sub hk x
  have hne {y : V} (hy : y ∈ closedBall (0 : V) s₂ \ ball 0 s₁) : y ≠ x :=
    fun h ↦ hx (h ▸ hy)
  have h := setIntegral_ball_sdiff_closedBall_mul_laplacian_sub_mul_laplacian (c := (0 : V))
    (u := fun y ↦ helmholtzKernel V k (y - x)) (w := φ) hs₁ hs
    (fun y hy ↦ hK.contDiffAt isOpen_compl_singleton (hne hy)) hφ
  simp only [sub_zero] at h
  rw [kernelFlux, kernelFlux, ← h]
  refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall) fun y hy ↦ ?_
  have hy' : y ≠ x := hne ⟨ball_subset_closedBall hy.1, fun h' ↦ hy.2 (ball_subset_closedBall h')⟩
  simp only [hK.laplacian y hy']
  ring

/-- Let `φ` be a compactly supported `C²` function, and `ρ ≤ r < |x| < s ≤ S`. If `Δφ + k²φ`
vanishes off the shells `ρ < |y| < r` and `s < |y| < S`, then `−φ(x)` is the sum of the fluxes of
`Φ_k(· − x)` and `φ` through the boundaries of the two shells. -/
private theorem neg_eq_kernelFlux_add (hd : 2 ≤ finrank ℝ V) (hk : 0 < k) {x : V} {φ : V → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) {ρ r s S : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ ≤ r)
    (hrx : r < ‖x‖) (hxs : ‖x‖ < s) (hsS : s ≤ S)
    (hz : ∀ y, y ∉ (ball 0 r \ closedBall 0 ρ) ∪ (ball 0 S \ closedBall 0 s) →
      Δ φ y + (k : ℂ) ^ 2 * φ y = 0) :
    -φ x = (kernelFlux k x φ r - kernelFlux k x φ ρ) +
      (kernelFlux k x φ S - kernelFlux k x φ s) := by
  set F : V → ℂ := fun y ↦ helmholtzKernel V k (y - x) * (Δ φ y + (k : ℂ) ^ 2 * φ y)
  have hF {a b : ℝ} (hx : x ∉ closedBall (0 : V) b \ ball 0 a) :
      IntegrableOn F (ball 0 b \ closedBall 0 a) := by
    refine (ContinuousOn.integrableOn_compact ((isCompact_closedBall 0 b).diff isOpen_ball)
      ?_).mono_set (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
    exact ((isHelmholtzOn_helmholtzKernel_sub hk x).contDiffOn.continuousOn.mono
      fun y hy h ↦ hx (h ▸ hy)).mul
        (hφ.continuous_laplacian.add (continuous_const.mul hφ.continuous)).continuousOn
  have hxi : x ∉ closedBall (0 : V) r \ ball 0 ρ :=
    fun h ↦ (mem_closedBall_zero_iff.1 h.1).not_gt hrx
  have hxo : x ∉ closedBall (0 : V) S \ ball 0 s := fun h ↦ h.2 (mem_ball_zero_iff.2 hxs)
  have hdisj : Disjoint (ball (0 : V) r \ closedBall 0 ρ) (ball 0 S \ closedBall 0 s) := by
    refine Set.disjoint_left.2 fun y hy hy' ↦ hy'.2 (mem_closedBall_zero_iff.2 ?_)
    exact (mem_ball_zero_iff.1 hy.1).le.trans (hrx.trans hxs).le
  rw [← integral_helmholtzKernel_sub_mul_helmholtz hd hk hφ hc x,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [hz y hy],
    setIntegral_union hdisj (measurableSet_ball.diff measurableSet_closedBall) (hF hxi) (hF hxo),
    setIntegral_shell_eq_kernelFlux_sub hk hρ hρr hxi fun y _ ↦ hφ.contDiffAt,
    setIntegral_shell_eq_kernelFlux_sub hk (hρ.trans (hρr.trans (hrx.trans hxs).le)) hsS hxo
      fun y _ ↦ hφ.contDiffAt]

omit [MeasurableSpace V] [BorelSpace V] in
/-- Cutting off a solution outside a ball: for `max R₀ 0 < a < b < c < e` there is a compactly
supported `C²` function equal to `u` near `b < |y| < c` and to `0` near `|y| < a` and `|y| > e`,
namely `u` times a smooth radial cut-off. -/
private theorem IsHelmholtzOn.exists_cutoff (hu : IsHelmholtzOn k u {y | R₀ < ‖y‖})
    {a b c e : ℝ} (hR₀a : R₀ < a) (ha : 0 < a) (hab : a < b) (hbc : b < c) (hce : c < e) :
    ∃ φ : V → ℂ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧ (∀ y : V, ‖y‖ < a → φ =ᶠ[𝓝 y] 0) ∧
      (∀ y : V, b < ‖y‖ → ‖y‖ < c → φ =ᶠ[𝓝 y] u) ∧ ∀ y : V, e < ‖y‖ → φ =ᶠ[𝓝 y] 0 := by
  -- The cut-off `fo - fi` is `0` on `|y| ≤ a`, `1` on `b ≤ |y| ≤ c` and `0` on `|y| ≥ e`.
  let fi : ContDiffBump (0 : V) := ⟨a, b, ha, hab⟩
  let fo : ContDiffBump (0 : V) := ⟨c, e, ha.trans (hab.trans hbc), hce⟩
  set φ : V → ℂ := fun y ↦ ((fo y - fi y : ℝ) : ℂ) * u y
  have h0 (y : V) (hy : ‖y‖ < a) : φ =ᶠ[𝓝 y] 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
    have hz' : z ∈ closedBall (0 : V) a := ball_subset_closedBall hz
    have hz'' : z ∈ closedBall (0 : V) c :=
      closedBall_subset_closedBall (hab.trans hbc).le hz'
    simp only [φ, fi.one_of_mem_closedBall hz', fo.one_of_mem_closedBall hz'', sub_self,
      Complex.ofReal_zero, zero_mul, Pi.zero_apply]
  have h1 (y : V) (hy₁ : b < ‖y‖) (hy₂ : ‖y‖ < c) : φ =ᶠ[𝓝 y] u := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy₁,
      (isOpen_lt continuous_norm continuous_const).mem_nhds hy₂] with z hz₁ hz₂
    have hi : fi z = 0 := fi.zero_of_le_dist (by rw [dist_zero_right]; exact hz₁.le)
    have ho : fo z = 1 := fo.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz₂.le)
    simp only [φ, hi, ho, sub_zero, Complex.ofReal_one, one_mul]
  have h2 (y : V) (hy : e < ‖y‖) : φ =ᶠ[𝓝 y] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    have hz' : e < ‖z‖ := hz
    have hi : fi z = 0 := fi.zero_of_le_dist (by
      rw [dist_zero_right]
      exact ((hbc.trans hce).trans hz').le)
    have ho : fo z = 0 := fo.zero_of_le_dist (by rw [dist_zero_right]; exact hz'.le)
    simp only [φ, hi, ho, sub_zero, Complex.ofReal_zero, zero_mul, Pi.zero_apply]
  have hU : IsOpen {y : V | R₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
  refine ⟨φ, contDiff_iff_contDiffAt.2 fun y ↦ ?_, HasCompactSupport.intro
    (isCompact_closedBall 0 e) fun y hy ↦ (h2 y (by simpa using hy)).self_of_nhds, h0, h1, h2⟩
  rcases lt_or_ge ‖y‖ a with hy | hy
  · exact contDiffAt_const.congr_of_eventuallyEq (h0 y hy)
  · exact (Complex.ofRealCLM.contDiff.comp (fo.contDiff.sub fi.contDiff)).contDiffAt.mul
      (hu.contDiffAt hU (hR₀a.trans_le hy))

/-- Green's representation formula as an identity of fluxes: for `max R₀ 0 < r < |x|`, `−u(x)` is
the flux of `Φ_k(· − x)` and `u` through the sphere of radius `r`. -/
private theorem neg_eq_kernelFlux (hd : 2 ≤ finrank ℝ V) (hk : 0 < k)
    (hu : IsHelmholtzOn k u {y | R₀ < ‖y‖}) (hrad : IsRadiating k u) (hr : R₀ < r) (hr₀ : 0 < r)
    {x : V} (hx : r < ‖x‖) : -u x = kernelFlux k x u r := by
  set ρ := max R₀ 0
  have hρr : ρ < r := max_lt hr hr₀
  have hρa : ρ < ρ + (r - ρ) / 3 := by linarith
  have hbr : ρ + 2 * (r - ρ) / 3 < r := by linarith
  obtain ⟨φ, hφ, hc, h0, h1, h2⟩ := hu.exists_cutoff (c := ‖x‖ + 2) (e := ‖x‖ + 3)
    ((le_max_left R₀ 0).trans_lt hρa) ((le_max_right R₀ 0).trans_lt hρa)
    (by linarith : ρ + (r - ρ) / 3 < ρ + 2 * (r - ρ) / 3) (by linarith) (by linarith)
  -- `Δφ + k²φ` vanishes off the shells `ρ < |y| < r` and `|x| + 1 < |y| < |x| + 4`.
  have hz (y : V) (hy : y ∉ (ball 0 r \ closedBall 0 ρ) ∪
      (ball 0 (‖x‖ + 4) \ closedBall 0 (‖x‖ + 1))) : Δ φ y + (k : ℂ) ^ 2 * φ y = 0 := by
    simp only [mem_union, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_or,
      not_and, not_le, not_lt] at hy
    have hzero (h : φ =ᶠ[𝓝 y] 0) : Δ φ y + (k : ℂ) ^ 2 * φ y = 0 := by
      rw [(InnerProductSpace.laplacian_congr_nhds h).self_of_nhds, h.self_of_nhds]
      simp
    rcases lt_or_ge ‖y‖ r with h | h
    · exact hzero (h0 y ((hy.1 h).trans_lt hρa))
    rcases lt_or_ge ‖y‖ (‖x‖ + 4) with h' | h'
    · have he := h1 y (hbr.trans_le h) (by linarith [hy.2 h'])
      rw [(InnerProductSpace.laplacian_congr_nhds he).self_of_nhds, he.self_of_nhds,
        hu.laplacian y ((le_max_left R₀ 0).trans_lt (hρr.trans_le h))]
      ring
    · exact hzero (h2 y (by linarith))
  have hcore := neg_eq_kernelFlux_add hd hk hφ hc (le_max_right R₀ 0) hρr.le hx
    (lt_add_one ‖x‖) (by linarith) hz
  -- Read off the fluxes: `φ = u` near the spheres of radii `r` and `|x| + 1`, and `φ = 0` near
  -- those of radii `ρ` and `|x| + 4`.
  have hsph {s : ℝ} {y : V} (hy : y ∈ sphere (0 : V) s) : ‖y‖ = s := mem_sphere_zero_iff_norm.1 hy
  rw [(h1 x (by linarith) (by linarith)).self_of_nhds,
    kernelFlux_congr fun y hy ↦ h1 y (by rw [hsph hy]; exact hbr) (by rw [hsph hy]; linarith),
    kernelFlux_congr (s := ρ) fun y hy ↦ h0 y (by rw [hsph hy]; exact hρa),
    kernelFlux_congr (s := ‖x‖ + 4) fun y hy ↦ h2 y (by rw [hsph hy]; linarith),
    kernelFlux_congr (s := ‖x‖ + 1) fun y hy ↦ h1 y (by rw [hsph hy]; linarith)
      (by rw [hsph hy]; linarith), kernelFlux_zero, kernelFlux_zero] at hcore
  -- The flux through `|y| = |x| + 1` vanishes, since `u` and `Φ_k(· − x)` both radiate.
  have hK := (isHelmholtzOn_helmholtzKernel_sub hk x).mono (W := {y : V | max R₀ ‖x‖ < ‖y‖})
    fun y (hy : max R₀ ‖x‖ < ‖y‖) (h : y = x) ↦ by
      subst h
      exact lt_irrefl _ ((le_max_right _ _).trans_lt hy)
  have hflux := hK.integral_mul_radialDeriv_sub_mul_radialDeriv_eq_zero
    (hu.mono (W := {y : V | max R₀ ‖x‖ < ‖y‖}) fun y (hy : max R₀ ‖x‖ < ‖y‖) ↦
      (le_max_left _ _).trans_lt hy)
    (isRadiating_helmholtzKernel_sub hk x) hrad hk.ne' (max_lt (by linarith) (lt_add_one ‖x‖))
  rw [boundaryMeasure_ball _ (by positivity : ‖x‖ + 1 ≠ 0)] at hflux
  have hflux' : kernelFlux k x u (‖x‖ + 1) = 0 := hflux
  rw [hcore, hflux']
  ring

/-- **A radiating solution on the whole space is zero.** If `d ≥ 2`, `k > 0`, and `u` solves the
Helmholtz equation on all of `V` and satisfies the Sommerfeld radiation condition, then `u = 0`. -/
theorem IsHelmholtzOn.eq_zero_of_isRadiating (hd : 2 ≤ finrank ℝ V) (hk : 0 < k)
    (hu : IsHelmholtzOn k u univ) (hrad : IsRadiating k u) : u = 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine Continuous.ext_on (dense_compl_singleton (0 : V))
    (continuousOn_univ.1 hu.contDiffOn.continuousOn) continuous_const fun x (hx : x ≠ 0) ↦ ?_
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := neg_eq_kernelFlux (R₀ := -1) hd hk (hu.mono (subset_univ _)) hrad
    (by linarith [half_pos hx']) (half_pos hx') (half_lt_self hx')
  -- The flux through `|y| = |x|/2` vanishes: on that ball `u` and `Φ_k(· − x)` both solve the
  -- equation, so Green's identity has no volume term.
  have hz := setIntegral_shell_eq_kernelFlux_sub hk le_rfl (half_pos hx').le (φ := u)
    (fun h ↦ (mem_closedBall_zero_iff.1 h.1).not_gt (half_lt_self hx'))
    fun y _ ↦ hu.contDiffAt isOpen_univ (mem_univ y)
  rw [setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ by
    rw [hu.laplacian y (mem_univ y)]
    ring, kernelFlux_radius_zero, sub_zero] at hz
  rw [← hz, neg_eq_zero] at h
  exact h

/-- **Green's representation outside a sphere.** Let `d ≥ 2`, `k > 0`, and let `u` be a radiating
solution of the Helmholtz equation on `|y| > R₀`. For `R₀ < r < |x|`,
`u(x) = ∫_{|y| = r} (−u(y) DΦ_k(x − y) n(y) − ∂_r u(y) Φ_k(x − y)) ds(y)`, where `n(y) = y/|y|`,
`∂_r u(y) = Du(y) n(y)`, and `ds` is the boundary measure of the ball of radius `r`. The integrand
is `u ∂_n Φ_k(x − ·) − ∂_n u Φ_k(x − ·)` for the outward normal `n` of the ball. -/
theorem IsHelmholtzOn.eq_integral_sphere_helmholtzKernel (hd : 2 ≤ finrank ℝ V) (hk : 0 < k)
    (hu : IsHelmholtzOn k u {y | R₀ < ‖y‖}) (hrad : IsRadiating k u) (hr : R₀ < r) {x : V}
    (hx : r < ‖x‖) :
    u x = ∫ y, (-(u y * fderiv ℝ (helmholtzKernel V k) (x - y) (‖y‖⁻¹ • y)) -
      fderiv ℝ u y (‖y‖⁻¹ • y) * helmholtzKernel V k (x - y)) ∂boundaryMeasure (ball 0 r) := by
  rcases le_or_gt r 0 with h | h
  · -- Then `u` solves the equation on the whole space, so it vanishes.
    rw [boundaryMeasure_ball_of_nonpos _ h, integral_zero_measure,
      (hu.mono fun y _ ↦ (hr.trans_le h).trans_le (norm_nonneg y)).eq_zero_of_isRadiating hd hk
        hrad, Pi.zero_apply]
  rw [← neg_neg (u x), neg_eq_kernelFlux hd hk hu hrad hr h hx, kernelFlux,
    boundaryMeasure_ball _ h.ne', ← integral_neg]
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y _ ↦ ?_
  simp only [fderiv_helmholtzKernel_sub_apply, ← neg_sub x y, helmholtzKernel_neg]
  ring

/-- **Green's formula inside a sphere.** Let `k > 0` and let `u` be a radiating solution of the
Helmholtz equation on `|y| > R₀`. For `R₀ < r` and `|x| < r`,
`∫_{|y| = r} (−u(y) DΦ_k(x − y) n(y) − ∂_r u(y) Φ_k(x − y)) ds(y) = 0`, with `n(y) = y/|y|`: the
integral of `TauCeti.IsHelmholtzOn.eq_integral_sphere_helmholtzKernel` vanishes inside the
sphere. -/
theorem IsHelmholtzOn.integral_sphere_helmholtzKernel_eq_zero (hk : 0 < k)
    (hu : IsHelmholtzOn k u {y | R₀ < ‖y‖}) (hrad : IsRadiating k u) (hr : R₀ < r) {x : V}
    (hx : ‖x‖ < r) :
    ∫ y, (-(u y * fderiv ℝ (helmholtzKernel V k) (x - y) (‖y‖⁻¹ • y)) -
      fderiv ℝ u y (‖y‖⁻¹ • y) * helmholtzKernel V k (x - y)) ∂boundaryMeasure (ball 0 r) = 0 := by
  have hK := (isHelmholtzOn_helmholtzKernel_sub hk x).mono (W := {y : V | max R₀ ‖x‖ < ‖y‖})
    fun y (hy : max R₀ ‖x‖ < ‖y‖) (h : y = x) ↦ by
      subst h
      exact lt_irrefl _ ((le_max_right _ _).trans_lt hy)
  rw [← (hu.mono (W := {y : V | max R₀ ‖x‖ < ‖y‖}) fun y (hy : max R₀ ‖x‖ < ‖y‖) ↦
    (le_max_left _ _).trans_lt hy).integral_mul_radialDeriv_sub_mul_radialDeriv_eq_zero hK hrad
      (isRadiating_helmholtzKernel_sub hk x) hk.ne' (max_lt hr hx)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [fderiv_helmholtzKernel_sub_apply, ← neg_sub x y, helmholtzKernel_neg]
  ring

end TauCeti
