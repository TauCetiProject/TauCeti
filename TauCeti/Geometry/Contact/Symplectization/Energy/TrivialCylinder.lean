/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.HolomorphicCylinder
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Bloch
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Geometry.Contact.Symplectization.Energy.Stokes
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.Translation

/-!
# Holomorphic planes and cylinders without ω-energy

Let `(α, ω)` be a stable Hamiltonian structure on a manifold `V`, with characteristic vector field
`R`, and let `J` be a cylindrical almost complex structure on `ℝ × V`. A holomorphic map
`u = (a, f)` into `ℝ × V` has an ω-energy `E_ω(u) = ∫ f^*ω` and an end energy `E_λ(u)`
(`TauCeti.SmoothForm.omegaEnergy`, `TauCeti.SmoothForm.endEnergy`). This file determines the planes
and the cylinders with `E_ω(u) = 0` and `E_λ(u) < ∞`.

* A holomorphic plane with these energies is constant
  (`TauCeti.SmoothForm.IsStableHamiltonian.apply_eq_of_omegaEnergy_eq_zero`). So a nonconstant
  holomorphic plane of finite end energy has positive ω-energy.
* A holomorphic cylinder over `ℝ` with these energies is constant or a trivial cylinder
  `(s, t) ↦ (T s + c, γ (T t))` over an integral curve `γ` of `R` with period `T ≠ 0`
  (`TauCeti.SmoothForm.IsStableHamiltonian.eq_const_or_exists_eq_trivialCylinder`). For `T < 0` the
  cylinder runs over the closed orbit backwards, with `a → -∞` as `s → ∞`.

Finiteness of the end energy cannot be dropped: if `γ` is an integral curve of `R` and `F` is an
entire function, then `(Re F, γ (Im F))` is holomorphic and has no ω-energy. The first step of the
proof is a converse. Where the ω-energy density vanishes, the differential of `f` has values in the
line of `R` (`TauCeti.SmoothForm.apply_snd_eq_smul_of_omegaEnergyDensity_eq_zero`), so
`f^*dα = 0` (`TauCeti.SmoothForm.IsStableHamiltonian.omegaEnergyDensity_mextDerivₗ_eq_zero`), and
`da + i f^*α` is the differential of an entire function `F`
(`TauCeti.SmoothForm.IsStableHamiltonian.exists_hasDerivAt_re_eq`).

The end-energy density is then `‖F'‖²`, and the second step bounds `F'` by the end energy. By
Bloch's theorem (`DifferentiableOn.exists_ball_subset_image_ball`), `F` maps the disc of radius `r`
about `c` onto a set containing a disc of radius `ρ = r ‖F'(c)‖ / 128`. A test function `φ` which is
at least `1 / (4 ρ)` on the real parts of this disc has `∫ φ(Re F) ‖F'‖² ≥ π ρ / 4`, so `r ‖F'(c)‖`
is bounded by a multiple of the end energy over the disc
(`TauCeti.exists_mem_endEnergyTestFunctions_ofReal_le_setLIntegral`). On the plane `r` is arbitrary,
so `F' = 0`. On a cylinder `r = 1 / 2` gives a bound for `F'`, which is constant by Liouville's
theorem.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §5.3.
* H. Hofer, *Pseudoholomorphic curves in symplectizations with applications to the Weinstein
  conjecture in dimension three*, Invent. Math. 114 (1993), 515–563 (planes of finite energy in
  the contact case).
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped Manifold ENNReal

namespace TauCeti

/-! ### Holomorphic functions of finite end energy -/

/-- **The end energy controls the derivative.** For a function `F` holomorphic on the disc of radius
`R` about `c` there is a test function `φ` with `R ‖F'(c)‖ / 256 ≤ ∫ φ(Re F) ‖F'‖²`, the integral
being over the disc. -/
theorem exists_mem_endEnergyTestFunctions_ofReal_le_setLIntegral {F : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hF : DifferentiableOn ℂ F (ball c R)) :
    ∃ φ ∈ endEnergyTestFunctions, ENNReal.ofReal (R * ‖deriv F c‖ / 256) ≤
      ∫⁻ z in ball c R, ENNReal.ofReal (φ (F z).re * ‖deriv F z‖ ^ 2) := by
  rcases (norm_nonneg (deriv F c)).eq_or_lt with h0 | h0
  · obtain ⟨φ, hφ⟩ := endEnergyTestFunctions_nonempty
    exact ⟨φ, hφ, by simp [← h0]⟩
  obtain ⟨z₀, -, hz₀⟩ := hF.exists_ball_subset_image_ball hR
  set ρ := R * ‖deriv F c‖ / 128
  have hρ : 0 < ρ := by positivity
  obtain ⟨φ, hφ, hφρ⟩ := exists_mem_endEnergyTestFunctions_le (F z₀).re hρ
  refine ⟨φ, hφ, ?_⟩
  -- On the part `S` of the disc mapped into the Bloch disc, `φ (Re F)` is at least `1 / (4 ρ)`.
  set S := ball c R ∩ F ⁻¹' ball (F z₀) ρ
  have hS : MeasurableSet S := (hF.continuousOn.isOpen_inter_preimage isOpen_ball
    isOpen_ball).measurableSet
  have himage : F '' S = ball (F z₀) ρ := by
    rw [image_inter_preimage, inter_eq_right.2 hz₀]
  have hle : ∀ z ∈ S, ENNReal.ofReal (1 / (4 * ρ)) * ‖deriv F z‖ₑ ^ 2 ≤
      ENNReal.ofReal (φ (F z).re * ‖deriv F z‖ ^ 2) := fun z hz ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hφρ _ ?_) (by positivity))
    rw [mem_closedBall, Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (mem_ball_iff_norm.1 hz.2).le
  calc ENNReal.ofReal (R * ‖deriv F c‖ / 256)
      ≤ ENNReal.ofReal (1 / (4 * ρ)) * volume (F '' S) := by
        rw [himage, Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
          ← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h : 1 / (4 * ρ) * (ρ ^ 2 * Real.pi) = ρ * Real.pi / 4 := by field_simp
        rw [h]
        have : R * ‖deriv F c‖ / 256 = ρ / 2 := by ring
        nlinarith [Real.pi_gt_three]
    _ ≤ ENNReal.ofReal (1 / (4 * ρ)) * ∫⁻ z in S, ‖deriv F z‖ₑ ^ 2 := by
        gcongr
        exact volume_image_le_lintegral_enorm_deriv_sq
          (fun z hz ↦ hF.differentiableAt (isOpen_ball.mem_nhds hz.1)) hS
    _ = ∫⁻ z in S, ENNReal.ofReal (1 / (4 * ρ)) * ‖deriv F z‖ₑ ^ 2 :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ z in S, ENNReal.ofReal (φ (F z).re * ‖deriv F z‖ ^ 2) := setLIntegral_mono' hS hle
    _ ≤ _ := lintegral_mono_set inter_subset_left

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Points of zero ω-energy density -/

section Pointwise

variable [IsManifold I 2 M] {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}
  {f : ℝ × ℝ → M} {a : ℝ × ℝ → ℝ}

/-- **Where the ω-energy density of a holomorphic map vanishes, the map is tangent to the
characteristic line.** If `du(∂_t) = J du(∂_s)` at `z` for a cylindrical complex structure `J` and
the ω-energy density vanishes at `z`, then the `V`-component of `du(v)` is a multiple of the
characteristic vector field, for every `v`. -/
theorem apply_snd_eq_smul_of_omegaEnergyDensity_eq_zero
    {du : ∀ z, (ℝ × ℝ) →ₗ[ℝ] ℝ × TangentSpace I (f z)} {z : ℝ × ℝ}
    {J : AlmostComplexStructure (ℝ × TangentSpace I (f z))}
    (hc : Module.Dual.IsContact (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ)
      (ω.bilinFormAt (f z)))
    (hJ : Module.Dual.IsCylindricalComplexStructure
      (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ) (ω.bilinFormAt (f z)) J)
    (hdu : du z stdComplexLineImag = J (du z stdComplexLineReal))
    (h0 : ω.omegaEnergyDensity f du z = 0) (v : ℝ × ℝ) :
    (du z v).2 = α.val (f z) ![(du z v).2] • α.characteristicVectorField ω (f z) := by
  obtain ⟨⟨s, w⟩, hx⟩ : ∃ x : ℝ × TangentSpace I (f z), du z stdComplexLineReal = x := ⟨_, rfl⟩
  rw [omegaEnergyDensity_def, hdu, hx,
    hJ.apply_apply_snd_eq_zero_iff (isAlt_bilinFormAt ω (f z)) hc,
    ← characteristicVectorField_def] at h0
  have hreal : (du z stdComplexLineReal).2 ∈ ℝ ∙ α.characteristicVectorField ω (f z) :=
    Submodule.mem_span_singleton.2 ⟨_, by rw [hx]; exact h0.symm⟩
  have himag : (du z stdComplexLineImag).2 ∈ ℝ ∙ α.characteristicVectorField ω (f z) := by
    refine Submodule.mem_span_singleton.2 ⟨s, ?_⟩
    rw [hdu, hx, hJ.apply_eq hc s w, ← characteristicVectorField_def, sub_eq_zero.2 h0,
      Prod.mk_zero_zero, map_zero, Prod.snd_zero, add_zero]
  have hmem : (du z v).2 ∈ ℝ ∙ α.characteristicVectorField ω (f z) := by
    rw [(du z).apply_stdComplexLine v, Prod.snd_add, Prod.smul_snd, Prod.smul_snd]
    exact add_mem (Submodule.smul_mem _ _ hreal) (Submodule.smul_mem _ _ himag)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
  rw [← hr, ← degreeOneEquiv_coe_apply, map_smul, degreeOneEquiv_coe_apply,
    apply_characteristicVectorField hc, smul_eq_mul, mul_one]

/-- **Where the ω-energy density of a holomorphic map vanishes, so does the density of `f^*dα`**,
for a stable Hamiltonian structure `(α, ω)`: the kernel of `ω` lies in the kernel of `dα`. -/
theorem IsStableHamiltonian.omegaEnergyDensity_mextDerivₗ_eq_zero (h : α.IsStableHamiltonian ω)
    {du : ∀ z, (ℝ × ℝ) →ₗ[ℝ] ℝ × TangentSpace I (f z)} {z : ℝ × ℝ}
    {J : AlmostComplexStructure (ℝ × TangentSpace I (f z))}
    (hJ : Module.Dual.IsCylindricalComplexStructure
      (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ) (ω.bilinFormAt (f z)) J)
    (hdu : du z stdComplexLineImag = J (du z stdComplexLineReal))
    (h0 : ω.omegaEnergyDensity f du z = 0) :
    (mextDerivₗ I 1 α).omegaEnergyDensity f du z = 0 := by
  have hker : (du z stdComplexLineReal).2 ∈ LinearMap.ker (ω.bilinFormAt (f z)) := by
    rw [ker_bilinFormAt_eq_span_characteristicVectorField (h.isContact _)]
    exact Submodule.mem_span_singleton.2 ⟨_, (apply_snd_eq_smul_of_omegaEnergyDensity_eq_zero
      (h.isContact _) hJ hdu h0 _).symm⟩
  rw [omegaEnergyDensity_def, LinearMap.mem_ker.1 (h.ker_le_ker _ hker), LinearMap.zero_apply]

/-- At a point where the ω-energy density of a holomorphic map `(a, f)` vanishes, the differential
of `f` is `v ↦ (v₂ ∂_s a - v₁ ∂_t a) R`. -/
theorem mfderiv_eq_of_omegaEnergyDensity_eq_zero {z : ℝ × ℝ}
    {J : AlmostComplexStructure (ℝ × TangentSpace I (f z))}
    (hc : Module.Dual.IsContact (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ)
      (ω.bilinFormAt (f z)))
    (hJ : Module.Dual.IsCylindricalComplexStructure
      (degreeOneEquiv α (f z) : TangentSpace I (f z) →ₗ[ℝ] ℝ) (ω.bilinFormAt (f z)) J)
    (hu : cylinderMapDeriv I a f z stdComplexLineImag =
      J (cylinderMapDeriv I a f z stdComplexLineReal))
    (h0 : ω.omegaEnergyDensity f (cylinderMapDeriv I a f) z = 0) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I f z v =
      (v.2 * fderiv ℝ a z (1, 0) - v.1 * fderiv ℝ a z (0, 1)) •
        α.characteristicVectorField ω (f z) := by
  have hv (w : ℝ × ℝ) := apply_snd_eq_smul_of_omegaEnergyDensity_eq_zero hc hJ hu h0 w
  have hs := hv (1, 0)
  have ht := hv (0, 1)
  rw [cylinderMapDeriv_apply] at hs ht
  dsimp only at hs ht
  rw [apply_mfderiv_real_eq_neg_fderiv hc hJ hu] at hs
  rw [apply_mfderiv_imag_eq_fderiv hc hJ hu] at ht
  have hsum := congrArg Prod.snd ((cylinderMapDeriv I a f z).apply_stdComplexLine v)
  rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, stdComplexLineReal_eq, stdComplexLineImag_eq,
    cylinderMapDeriv_apply, cylinderMapDeriv_apply, cylinderMapDeriv_apply] at hsum
  dsimp only at hsum
  rw [hsum, hs, ht]
  module

end Pointwise

/-! ### The holomorphic function of a map without ω-energy -/

section Plane

variable [IsManifold I 2 M] {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}
  {J : ∀ x : M, AlmostComplexStructure (ℝ × TangentSpace I x)} {f : ℝ × ℝ → M} {a : ℝ × ℝ → ℝ}

/-- **A holomorphic plane without ω-energy is governed by an entire function.** If the ω-energy
density of a holomorphic map `(a, f)` of the plane vanishes, then `a` is the real part of an entire
function `F` with derivative `F' = ∂_s a - i ∂_t a`. By the Cauchy–Riemann equations
(`TauCeti.SmoothForm.apply_mfderiv_real_eq_neg_fderiv`,
`TauCeti.SmoothForm.apply_mfderiv_imag_eq_fderiv`), this says that `dF = da + i f^*α`. -/
theorem IsStableHamiltonian.exists_hasDerivAt_re_eq (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (ha : Differentiable ℝ a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f)
    (hu : ∀ z, cylinderMapDeriv I a f z stdComplexLineImag =
      J (f z) (cylinderMapDeriv I a f z stdComplexLineReal))
    (h0 : ∀ z, ω.omegaEnergyDensity f (cylinderMapDeriv I a f) z = 0) :
    ∃ F : ℂ → ℂ, ∀ w, (F w).re = a (w.re, w.im) ∧
      HasDerivAt F ⟨fderiv ℝ a (w.re, w.im) (1, 0), -fderiv ℝ a (w.re, w.im) (0, 1)⟩ w := by
  have hcoeff (v : ℝ × ℝ) :
      Differentiable ℝ fun z ↦ α.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z v] :=
    ((α.isSmoothForm.of_le (by simp)).contDiff_apply_mfderiv (m := 1)
      (by simpa [one_add_one_eq_two] using hf) v).differentiable one_ne_zero
  -- The one-form `f^*α = P ds + Q dt` is closed, so it has a primitive `k` on the plane.
  set P : ℝ × ℝ → ℝ := fun z ↦ α.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z ((1, 0) : ℝ × ℝ)]
  set Q : ℝ × ℝ → ℝ := fun z ↦ α.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z ((0, 1) : ℝ × ℝ)]
  have hPd : Differentiable ℝ P := hcoeff (1, 0)
  have hQd : Differentiable ℝ Q := hcoeff (0, 1)
  have hcurl (z : ℝ × ℝ) : fderiv ℝ Q z (1, 0) = fderiv ℝ P z (0, 1) := by
    rw [← sub_eq_zero, ← omegaEnergyDensity_mextDerivₗ_cylinderMapDeriv (a := a) hf z]
    exact h.omegaEnergyDensity_mextDerivₗ_eq_zero (isCylindricalComplexStructure_def.1 hJ _) (hu z)
      (h0 z)
  let η : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun z ↦
    P z • ContinuousLinearMap.fst ℝ ℝ ℝ + Q z • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hη (z : ℝ × ℝ) : HasFDerivAt η
      ((fderiv ℝ P z).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (fderiv ℝ Q z).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    ((hPd z).hasFDerivAt.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      ((hQd z).hasFDerivAt.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hbasis (L : (ℝ × ℝ) →L[ℝ] ℝ) (x : ℝ × ℝ) : L x = x.1 * L (1, 0) + x.2 * L (0, 1) := by
    simpa only [stdComplexLineReal_eq, stdComplexLineImag_eq, smul_eq_mul] using
      L.apply_stdComplexLine x
  obtain ⟨k, hk⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (fun z _ ↦ (hη z).differentiableAt.differentiableWithinAt) fun z _ x y ↦ by
      rw [(hη z).fderiv]
      simp [hbasis (fderiv ℝ P z) x, hbasis (fderiv ℝ P z) y, hbasis (fderiv ℝ Q z) x,
        hbasis (fderiv ℝ Q z) y, hcurl z]
      ring
  -- `F = a + i k` has the complex-linear differential `da + i f^*α`.
  refine ⟨fun w ↦ Complex.equivRealProdCLM.symm (a (Complex.equivRealProdCLM w),
    k (Complex.equivRealProdCLM w)), fun w ↦ ⟨by simp, ?_⟩⟩
  have hre := ((ha (Complex.equivRealProdCLM w)).hasFDerivAt.comp w
    Complex.equivRealProdCLM.hasFDerivAt)
  have him := (hk (Complex.equivRealProdCLM w) (mem_univ _)).comp w
    Complex.equivRealProdCLM.hasFDerivAt
  refine hasFDerivAt_of_restrictScalars ℝ
    (Complex.equivRealProdCLM.symm.hasFDerivAt.comp w (hre.prodMk him)) ?_
  ext v
  have hP : P (w.re, w.im) = -fderiv ℝ a (w.re, w.im) (0, 1) :=
    apply_mfderiv_real_eq_neg_fderiv (h.isContact _) (isCylindricalComplexStructure_def.1 hJ _)
      (hu _)
  have hQ : Q (w.re, w.im) = fderiv ℝ a (w.re, w.im) (1, 0) :=
    apply_mfderiv_imag_eq_fderiv (h.isContact _) (isCylindricalComplexStructure_def.1 hJ _) (hu _)
  apply Complex.ext
  · simp [hbasis (fderiv ℝ a (w.re, w.im)) (v.re, v.im)]
  · simp [η, hP, hQ, mul_comm]

/-- The bound of `TauCeti.exists_mem_endEnergyTestFunctions_ofReal_le_setLIntegral` for a
holomorphic map `(a, f)`, where `a` is the real part of the entire function `F`. -/
private theorem ofReal_mul_norm_deriv_le_endEnergy (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J)
    (hu : ∀ z, cylinderMapDeriv I a f z stdComplexLineImag =
      J (f z) (cylinderMapDeriv I a f z stdComplexLineReal))
    {F : ℂ → ℂ} (hF : ∀ w, (F w).re = a (w.re, w.im) ∧
      HasDerivAt F ⟨fderiv ℝ a (w.re, w.im) (1, 0), -fderiv ℝ a (w.re, w.im) (0, 1)⟩ w)
    (c : ℂ) {R : ℝ} (hR : 0 < R) {S : Set (ℝ × ℝ)}
    (hS : ∀ w ∈ ball c R, (w.re, w.im) ∈ S) :
    ENNReal.ofReal (R * ‖deriv F c‖ / 256) ≤
      α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict S) := by
  obtain ⟨φ, hφ, hle⟩ := exists_mem_endEnergyTestFunctions_ofReal_le_setLIntegral hR
    (c := c) fun w _ ↦ (hF w).2.differentiableAt.differentiableWithinAt
  rw [endEnergy_def]
  refine le_iSup₂_of_le φ hφ (hle.trans ?_)
  have hdensity (w : ℂ) : ENNReal.ofReal (φ (F w).re * ‖deriv F w‖ ^ 2) =
      ENNReal.ofReal (φ (a (Complex.measurableEquivRealProd w)) *
        α.endEnergyDensity f (cylinderMapDeriv I a f) (Complex.measurableEquivRealProd w)) := by
    rw [Complex.measurableEquivRealProd_apply, endEnergyDensity_cylinderMapDeriv_eq_sq_add_sq
      (h.isContact _) (isCylindricalComplexStructure_def.1 hJ _) (hu _), (hF w).1,
      (hF w).2.deriv, Complex.sq_norm, Complex.normSq_mk]
    ring_nf
  simp_rw [hdensity]
  refine (lintegral_mono_set (t := Complex.measurableEquivRealProd ⁻¹' S) fun w hw ↦
    hS w hw).trans_eq ?_
  exact Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun z ↦ ENNReal.ofReal (φ (a z) * α.endEnergyDensity f (cylinderMapDeriv I a f) z)) S

/-- **Holomorphic planes without ω-energy are constant.** A holomorphic map `(a, f)` of the plane
into `ℝ × V` with vanishing ω-energy and finite end energy is constant. -/
theorem IsStableHamiltonian.apply_eq_of_omegaEnergy_eq_zero (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (ha : Differentiable ℝ a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f)
    (hu : ∀ z, cylinderMapDeriv I a f z stdComplexLineImag =
      J (f z) (cylinderMapDeriv I a f z stdComplexLineReal))
    (hω : ω.omegaEnergy f (cylinderMapDeriv I a f) volume = 0)
    (hE : α.endEnergy f (cylinderMapDeriv I a f) a volume ≠ ∞) (z w : ℝ × ℝ) :
    a z = a w ∧ f z = f w := by
  have h0 (z : ℝ × ℝ) : ω.omegaEnergyDensity f (cylinderMapDeriv I a f) z = 0 :=
    (omegaEnergy_restrict_eq_zero_iff (hf.of_le one_le_two) isOpen_univ fun z _ ↦
      omegaEnergyDensity_nonneg (h.isContact _) (isCylindricalComplexStructure_def.1 hJ _)
        (hu z)).1 (by rwa [Measure.restrict_univ]) z (mem_univ z)
  obtain ⟨F, hF⟩ := h.exists_hasDerivAt_re_eq hJ ha hf hu h0
  -- The end energy bounds `R ‖F'‖` for every radius `R`, so `F' = 0`.
  have hderiv (c : ℂ) : deriv F c = 0 := by
    by_contra hne
    have : 0 < ‖deriv F c‖ := norm_pos_iff.2 hne
    set K := (α.endEnergy f (cylinderMapDeriv I a f) a volume).toReal
    have hle := ofReal_mul_norm_deriv_le_endEnergy h hJ hu hF c
      (R := 256 * (K + 1) / ‖deriv F c‖) (by positivity) (S := univ) fun _ _ ↦ mem_univ _
    rw [Measure.restrict_univ, ENNReal.ofReal_le_iff_le_toReal hE] at hle
    field_simp at hle
    linarith
  have hpartial (z : ℝ × ℝ) : fderiv ℝ a z (1, 0) = 0 ∧ fderiv ℝ a z (0, 1) = 0 := by
    have hz := (hF ⟨z.1, z.2⟩).2.deriv.symm.trans (hderiv _)
    exact ⟨congrArg Complex.re hz, neg_eq_zero.1 (congrArg Complex.im hz)⟩
  refine ⟨is_const_of_fderiv_eq_zero (𝕜 := ℝ) ha
    (fun z ↦ ?_) z w, MDifferentiable.apply_eq_of_mfderiv_eq_zero
      (hf.mdifferentiable two_ne_zero) (fun z ↦ ContinuousLinearMap.ext fun v ↦
        (mfderiv_eq_of_omegaEnergyDensity_eq_zero (h.isContact _)
          (isCylindricalComplexStructure_def.1 hJ _) (hu z) (h0 z) v).trans ?_) z w⟩
  · ext <;> simp [hpartial z]
  · rw [(hpartial z).1, (hpartial z).2, mul_zero, mul_zero, sub_zero, zero_smul]
    -- The zero map is typed between tangent spaces, so its value at `v` is `0` by `rfl`.
    rfl

end Plane

/-! ### Cylinders without ω-energy -/

section Cylinder

variable [IsManifold I 2 M] {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}
  {J : ∀ x : M, AlmostComplexStructure (ℝ × TangentSpace I x)} {f : ℝ × ℝ → M} {a : ℝ × ℝ → ℝ}

/-- For a holomorphic cylinder `(a, f)` with vanishing ω-energy and finite end energy there are
constants `T` and `c` with `a(s, t) = T s + c` and `df = T dt ⊗ R`. -/
private theorem exists_forall_eq_and_mfderiv_eq (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hu : IsHolomorphicCylinderOn I J a f univ)
    (hω : ω.omegaEnergy f (cylinderMapDeriv I a f) (volume.restrict (univ ×ˢ Icc 0 1)) = 0)
    (hE : α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) ≠ ∞) :
    ∃ T c : ℝ, (∀ z, a z = T * z.1 + c) ∧ ∀ (z v : ℝ × ℝ), mfderiv 𝓘(ℝ, ℝ × ℝ) I f z v =
      (v.2 * T) • α.characteristicVectorField ω (f z) := by
  have ha := hu.contDiff_fst
  have hf := hu.contMDiff_snd
  have hCR (z : ℝ × ℝ) := hu.apply_imag z.1 (mem_univ _) z.2
  have h0 (z : ℝ × ℝ) : ω.omegaEnergyDensity f (cylinderMapDeriv I a f) z = 0 := by
    rw [← hu.omegaEnergy_restrict_Icc_add (z.2 - 1 / 2)] at hω
    refine (omegaEnergy_restrict_eq_zero_iff (hf.of_le one_le_two) (isOpen_univ.prod isOpen_Ioo)
      fun z _ ↦ omegaEnergyDensity_nonneg (h.isContact _)
        (isCylindricalComplexStructure_def.1 hJ _) (hCR z)).1
      (nonpos_iff_eq_zero.1 (hω ▸ omegaEnergy_mono_measure (Measure.restrict_mono
        (prod_mono subset_rfl Ioo_subset_Icc_self) le_rfl))) z
      ⟨mem_univ _, by constructor <;> linarith⟩
  obtain ⟨F, hF⟩ := h.exists_hasDerivAt_re_eq hJ (ha.differentiable one_ne_zero) hf hCR h0
  -- The end energy over a period bounds `‖F'‖`, which is constant by Liouville's theorem.
  have hbound (c : ℂ) : ‖deriv F c‖ ≤ 512 *
      (α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1))).toReal := by
    have hle := ofReal_mul_norm_deriv_le_endEnergy h hJ hCR hF c one_half_pos
      (S := univ ×ˢ Icc (c.im - 1 / 2) (c.im - 1 / 2 + 1)) fun w hw ↦ by
        have := (Complex.abs_im_le_norm (w - c)).trans_lt (mem_ball_iff_norm.1 hw)
        rw [Complex.sub_im, abs_lt] at this
        exact ⟨mem_univ _, by constructor <;> linarith⟩
    rw [hu.endEnergy_restrict_Icc_add, ENNReal.ofReal_le_iff_le_toReal hE] at hle
    linarith
  have hFd : Differentiable ℂ F := fun w ↦ (hF w).2.differentiableAt
  have hconst (z : ℝ × ℝ) : fderiv ℝ a z (1, 0) = (deriv F 0).re ∧
      fderiv ℝ a z (0, 1) = -(deriv F 0).im := by
    have hz := (hF ⟨z.1, z.2⟩).2.deriv.symm.trans (hFd.deriv.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.2 ⟨_, forall_mem_range.2 hbound⟩) _ 0)
    exact ⟨congrArg Complex.re hz, neg_eq_iff_eq_neg.1 (congrArg Complex.im hz)⟩
  set T := (deriv F 0).re
  set κ := -(deriv F 0).im
  -- So `a` is affine, and it is periodic in `t`.
  have haff (z : ℝ × ℝ) : a z = T * z.1 + κ * z.2 + a 0 := by
    have hd : a z - (T * z.1 + κ * z.2) = a 0 := by
      simpa using is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := fun z : ℝ × ℝ ↦
        a z - (T • ContinuousLinearMap.fst ℝ ℝ ℝ + κ • ContinuousLinearMap.snd ℝ ℝ ℝ) z)
        ((ha.differentiable one_ne_zero).sub (ContinuousLinearMap.differentiable _)) (fun z ↦ by
          rw [fderiv_fun_sub (ha.differentiable one_ne_zero z)
            (ContinuousLinearMap.differentiableAt _), ContinuousLinearMap.fderiv]
          ext <;> simp [hconst z]) z 0
    linarith
  have hκ : κ = 0 := by
    have hp := hu.periodic_fst 0 (mem_univ _) 0
    rw [haff, haff (0, 0)] at hp
    simpa using hp
  refine ⟨T, a 0, fun z ↦ by rw [haff z, hκ]; ring, fun z v ↦ ?_⟩
  refine (mfderiv_eq_of_omegaEnergyDensity_eq_zero (h.isContact _)
    (isCylindricalComplexStructure_def.1 hJ _) (hCR z) (h0 z) v).trans ?_
  rw [(hconst z).1, (hconst z).2, hκ, mul_zero, sub_zero]

/-- **Holomorphic cylinders without ω-energy are trivial.** A holomorphic cylinder `(a, f)` over `ℝ`
with vanishing ω-energy and finite end energy is either constant or, up to a translation of the
`ℝ`-coordinate, the trivial cylinder `(s, t) ↦ (T s, γ (T t))` over an integral curve `γ` of the
characteristic vector field with period `T ≠ 0`. -/
theorem IsStableHamiltonian.eq_const_or_exists_eq_trivialCylinder (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hu : IsHolomorphicCylinderOn I J a f univ)
    (hω : ω.omegaEnergy f (cylinderMapDeriv I a f) (volume.restrict (univ ×ˢ Icc 0 1)) = 0)
    (hE : α.endEnergy f (cylinderMapDeriv I a f) a (volume.restrict (univ ×ˢ Icc 0 1)) ≠ ∞) :
    (∃ c x, ∀ z, a z = c ∧ f z = x) ∨
      ∃ (T c : ℝ) (γ : ℝ → M), T ≠ 0 ∧ IsMIntegralCurve γ (α.characteristicVectorField ω) ∧
        Function.Periodic γ T ∧ ∀ z, a z = T * z.1 + c ∧ f z = γ (T * z.2) := by
  have hfd := hu.contMDiff_snd.mdifferentiable two_ne_zero
  obtain ⟨T, c, haT, hfT⟩ := exists_forall_eq_and_mfderiv_eq h hJ hu hω hE
  rcases eq_or_ne T 0 with rfl | hT
  · refine .inl ⟨c, f 0, fun z ↦ ⟨by simp [haT z], hfd.apply_eq_of_mfderiv_eq_zero
      (fun z ↦ ContinuousLinearMap.ext fun v ↦ (hfT z v).trans ?_) z 0⟩⟩
    rw [mul_zero, zero_smul]
    -- The zero map is typed between tangent spaces, so its value at `v` is `0` by `rfl`.
    rfl
  -- `f` does not depend on `s`.
  have hper := (hfd.forall_periodic_smul_iff (v := ((1, 0) : ℝ × ℝ))).2 fun z ↦
    (hfT z (1, 0)).trans (by rw [zero_mul, zero_smul])
  have hfs (s t : ℝ) : f (s, t) = f (0, t) := by simpa using hper s (0, t)
  refine .inr ⟨T, c, fun r ↦ f (0, T⁻¹ * r), hT, fun r ↦ ?_, fun r ↦ ?_, fun z ↦ ⟨haT z, ?_⟩⟩
  · have hline : HasFDerivAt (fun r : ℝ ↦ ((0 : ℝ), T⁻¹ * r))
        ((0 : ℝ →L[ℝ] ℝ).prod (T⁻¹ • ContinuousLinearMap.id ℝ ℝ)) r :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id r).const_mul _)
    refine ((hfd _).hasMFDerivAt.comp r hline.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext fun (v : ℝ) ↦ (hfT (0, T⁻¹ * r) (0, T⁻¹ * v)).trans ?_)
    rw [mul_right_comm, inv_mul_cancel₀ hT, one_mul]
    -- `v • R` is the value at `v` of the derivative `1.smulRight R` of an integral curve, which is
    -- typed on the tangent space of `ℝ`.
    rfl
  · have := hu.periodic_snd 0 (mem_univ _) (T⁻¹ * r)
    simpa [mul_add, hT] using this
  · simp [hT, ← hfs z.1 z.2]

end Cylinder

end SmoothForm

end TauCeti
