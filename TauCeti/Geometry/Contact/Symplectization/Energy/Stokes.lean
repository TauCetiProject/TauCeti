/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.Energy
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# Stokes' formula and the ω-energy of maps into a cylinder `ℝ × V`

Let `u = (a, f)` be a map from the strip `ℝ × [0, 1]`, with coordinates `(s, t)`, into the cylinder
`ℝ × V` over a manifold with a one-form `α` and a two-form `ω`, such as a stable Hamiltonian
structure. Suppose that `u` takes the same values on the sides `t = 0` and `t = 1`, so that it is a
map of the cylinder `ℝ × S¹`. The **action** of the loop `f(s, ·)` is `A(s) = ∫₀¹ f(s, ·)^*α`
(`TauCeti.pathIntegral`). This file relates the action to the two energies
`TauCeti.SmoothForm.omegaEnergy` and `TauCeti.SmoothForm.endEnergy`, by Stokes' formula.

* **Weighted Stokes formula.** For a `C¹` function `Φ : ℝ → ℝ`,
  `d(Φ(a) f^*α) = Φ'(a) da ∧ f^*α + Φ(a) f^*dα`. Integrating over a rectangle
  `[s₀, s₁] × [0, 1]` gives the difference of the integrals of `Φ(a) f^*α` over the loops `s = s₁`
  and `s = s₀` (`TauCeti.SmoothForm.setIntegral_deriv_mul_endEnergyDensity_add`). When `Φ'` is a
  test function, its first term is the integrand of the end energy. For `Φ = 1` the formula is
  `∫ f^*dα = A(s₁) - A(s₀)` (`TauCeti.SmoothForm.setIntegral_omegaEnergyDensity_mextDerivₗ`).
* **Contact case.** If `f^*dα ≥ 0`, as for holomorphic maps when `ω = dα`, the action increases with
  `s` (`TauCeti.SmoothForm.monotone_pathIntegral_of_omegaEnergyDensity_nonneg`), and the ω-energy
  for `ω = dα` is the difference of its limits
  (`TauCeti.SmoothForm.omegaEnergy_mextDerivₗ_eq_ofReal_sub`).
* **General case.** If `|f^*dα| ≤ C f^*ω`, the variation of the action over `[s₀, s₁]` is at most
  `C` times the ω-energy over `[s₀, s₁] × [0, 1]`
  (`TauCeti.SmoothForm.ofReal_abs_pathIntegral_sub_le`). When the ω-energy is finite, `f^*dα` is
  integrable (`TauCeti.SmoothForm.integrableOn_omegaEnergyDensity_mextDerivₗ`), and then the action
  converges at both ends (`TauCeti.SmoothForm.exists_tendsto_pathIntegral`).
* **Levi-flat case.** If `α` is closed, the action is constant
  (`TauCeti.SmoothForm.pathIntegral_eq_of_isClosed`).

The energies take a field of candidate differentials. The field of an actual map `(a, f)` is
`TauCeti.cylinderMapDeriv I a f`, with components the differentials of `a` and `f`.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §5.3.
* H. Hofer, *Pseudoholomorphic curves in symplectizations with applications to the Weinstein
  conjecture in dimension three*, Invent. Math. 114 (1993), 515–563.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Manifold ENNReal NNReal Topology

namespace TauCeti

/-! ### The differential of a map into the cylinder -/

section Deriv

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The differential of a map `(a, f)` from the plane into `ℝ × M`, as a linear map into
`ℝ × T_{f z} M`: its components are the differentials of `a` and `f`. This is the differential
field to use in `TauCeti.SmoothForm.omegaEnergy` and `TauCeti.SmoothForm.endEnergy` for a
differentiable map. -/
def cylinderMapDeriv (a : ℝ × ℝ → ℝ) (f : ℝ × ℝ → M) (z : ℝ × ℝ) :
    (ℝ × ℝ) →ₗ[ℝ] ℝ × TangentSpace I (f z) :=
  (fderiv ℝ a z : (ℝ × ℝ) →ₗ[ℝ] ℝ).prod
    (ContinuousLinearMap.toLinearMap (M := ℝ × ℝ) (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z))

variable {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M}

@[simp]
theorem cylinderMapDeriv_apply (z v : ℝ × ℝ) :
    cylinderMapDeriv I a f z v = (fderiv ℝ a z v, mfderiv 𝓘(ℝ, ℝ × ℝ) I f z v) :=
  (rfl)

/-- If the map `(a, f)` into `ℝ × M` has manifold derivative `L` at `z`, then
`TauCeti.cylinderMapDeriv I a f z` is `L`. -/
theorem cylinderMapDeriv_eq_of_hasMFDerivAt {z : ℝ × ℝ}
    {L : (ℝ × ℝ) →L[ℝ] ℝ × TangentSpace I (f z)}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) (fun z ↦ (a z, f z)) z L) :
    cylinderMapDeriv I a f z = L := by
  have h₁ : HasFDerivAt a ((ContinuousLinearMap.fst ℝ ℝ (TangentSpace I (f z))).comp L) z :=
    hasMFDerivAt_iff_hasFDerivAt.1
      (HasMFDerivAt.comp (g := Prod.fst) z (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) _) h)
  have h₂ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I f z
      ((ContinuousLinearMap.snd ℝ ℝ (TangentSpace I (f z))).comp L) :=
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) (a z, f z)).comp z h
  refine LinearMap.ext fun v ↦ ?_
  rw [cylinderMapDeriv_apply, h₁.fderiv, h₂.mfderiv]
  -- The right-hand side is `(fst (L v), snd (L v))`, which is `L v`.
  rfl

end Deriv

/-! ### Stokes' formula on rectangles -/

namespace SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

section Densities

variable [IsManifold I 1 M]
  {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2} {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M}

/-- The end-energy density of a map `(a, f)` in terms of the partial derivatives of `a` and `f`:
`∂_s a α(∂_t f) - ∂_t a α(∂_s f)`. -/
theorem endEnergyDensity_cylinderMapDeriv (z : ℝ × ℝ) :
    α.endEnergyDensity f (cylinderMapDeriv I a f) z =
      fderiv ℝ a z (1, 0) * α.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z ((0, 1) : ℝ × ℝ)] -
        fderiv ℝ a z (0, 1) * α.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z ((1, 0) : ℝ × ℝ)] := by
  simp only [endEnergyDensity_def, stdComplexLineReal_eq, stdComplexLineImag_eq,
    cylinderMapDeriv_apply, degreeOneEquiv_coe_apply]

/-- The ω-energy density of a map `(a, f)` is `ω(∂_s f, ∂_t f)`; it does not depend on `a`. -/
theorem omegaEnergyDensity_cylinderMapDeriv (z : ℝ × ℝ) :
    ω.omegaEnergyDensity f (cylinderMapDeriv I a f) z =
      ω.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z ((1, 0) : ℝ × ℝ),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I f z ((0, 1) : ℝ × ℝ)] := by
  simp only [omegaEnergyDensity_def, stdComplexLineReal_eq, stdComplexLineImag_eq,
    cylinderMapDeriv_apply, bilinFormAt_apply, SmoothBundleForm.eval₂_apply]

private theorem contDiff_apply_mfderiv (α : SmoothForm I M ℝ 1)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (v : ℝ × ℝ) :
    ContDiff ℝ 1 fun z ↦ α.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z v] :=
  (α.isSmoothForm.of_le (by simp)).contDiff_apply_mfderiv
    (by simpa [one_add_one_eq_two] using hf) v

/-- The end-energy density of a `C¹` map `(a, f)` is continuous. -/
theorem continuous_endEnergyDensity (α : SmoothForm I M ℝ 1) (ha : ContDiff ℝ 1 a)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 f) :
    Continuous (α.endEnergyDensity f (cylinderMapDeriv I a f)) := by
  rw [funext (endEnergyDensity_cylinderMapDeriv (α := α) (a := a) (f := f))]
  have h (v : ℝ × ℝ) : Continuous fun z ↦ fderiv ℝ a z v :=
    (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hα (v : ℝ × ℝ) : Continuous fun z ↦ α.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z v] :=
    ((α.isSmoothForm.of_le (by simp)).contDiff_apply_mfderiv (m := 0) (by simpa using hf)
      v).continuous
  exact ((h _).mul (hα _)).sub ((h _).mul (hα _))

/-- The ω-energy density of a map whose component `f` is `C¹` is continuous. -/
theorem continuous_omegaEnergyDensity (ω : SmoothForm I M ℝ 2) (a : ℝ × ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 f) :
    Continuous (ω.omegaEnergyDensity f (cylinderMapDeriv I a f)) := by
  rw [funext (omegaEnergyDensity_cylinderMapDeriv (ω := ω) (a := a) (f := f))]
  exact (ω.isSmoothForm.of_le (by simp)).continuous_apply_mfderiv hf _ _

end Densities

variable [IsManifold I 2 M] {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2} {a : ℝ × ℝ → ℝ}
  {f : ℝ × ℝ → M}

/-- The density of `f^*dα` is the curl `∂_s (f^*α)(∂_t) - ∂_t (f^*α)(∂_s)`. -/
private theorem omegaEnergyDensity_mextDerivₗ_eq (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (z : ℝ × ℝ) :
    (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z =
      fderiv ℝ (fun w ↦ α.val (f w) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f w ((0, 1) : ℝ × ℝ)]) z (1, 0) -
        fderiv ℝ (fun w ↦ α.val (f w) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f w ((1, 0) : ℝ × ℝ)]) z (0, 1) := by
  have hα : IsSmoothForm I 1 α.val := α.isSmoothForm.of_le (by simp)
  have hψ : ContDiff ℝ 1 (TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val) :=
    isSmoothForm_modelSpace_iff.mp (hα.mpullback (by simpa [one_add_one_eq_two] using hf))
  -- The coefficients of the flat one-form `f^*α`.
  have hcoeff (v : ℝ × ℝ) : (fun w ↦ TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val w fun _ ↦ v) =
      fun w ↦ α.val (f w) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f w v] := funext fun w ↦ by
    rw [Matrix.vec_single_eq_const]
    exact TauCeti.mpullback_apply f α.val w _
  have hd : TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f (mextDeriv α.val) z =
      extDeriv (TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val) z := by
    rw [mpullback_mextDeriv hf ((isSmoothBundleForm_def _ _).mpr hα.contMDiff),
      mextDeriv_eq_extDeriv]
  rw [omegaEnergyDensity_cylinderMapDeriv, mextDerivₗ_apply]
  refine (mpullback_apply_pair f (mextDeriv α.val) z (1, 0) (0, 1)).symm.trans ?_
  rw [hd, ← hcoeff, ← hcoeff]
  exact extDeriv_apply_pair_of_differentiableAt (hψ.differentiable one_ne_zero z) (1, 0) (0, 1)

/-- **The weighted Stokes formula on a rectangle.** Let `Φ : ℝ → ℝ` be `C¹` and let `(a, f)` be a
map into `ℝ × M`, with `a` of class `C¹` and `f` of class `C²`, which is equal on the two sides
`t = 0` and `t = 1` of the strip. Since `d(Φ(a) f^*α) = Φ'(a) da ∧ f^*α + Φ(a) f^*dα`, the integral
over `[s₀, s₁] × [0, 1]` of the right-hand side is the difference of the integrals of `Φ(a) f^*α`
over the loops `s = s₁` and `s = s₀`. -/
theorem setIntegral_deriv_mul_endEnergyDensity_add (α : SmoothForm I M ℝ 1) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (ha : ContDiff ℝ 1 a) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f)
    (hpa : ∀ s, a (s, 1) = a (s, 0)) (hpf : ∀ s, f (s, 1) = f (s, 0)) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) :
    ∫ z in Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1,
        (deriv Φ (a z) * α.endEnergyDensity f (cylinderMapDeriv I a f) z +
          Φ (a z) * (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z) =
      (∫ t in 0..1, Φ (a (s₁, t)) *
          α.val (f (s₁, t)) ![Manifold.curveVelocity I (fun t ↦ f (s₁, t)) t]) -
        ∫ t in 0..1, Φ (a (s₀, t)) *
          α.val (f (s₀, t)) ![Manifold.curveVelocity I (fun t ↦ f (s₀, t)) t] := by
  set P : ℝ × ℝ → ℝ := fun z ↦ α.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z ((1, 0) : ℝ × ℝ)]
  set Q : ℝ × ℝ → ℝ := fun z ↦ α.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z ((0, 1) : ℝ × ℝ)]
  have hP1 : ContDiff ℝ 1 P := contDiff_apply_mfderiv α hf _
  have hQ1 : ContDiff ℝ 1 Q := contDiff_apply_mfderiv α hf _
  have hF : ContDiff ℝ 1 fun z ↦ Φ (a z) := hΦ.comp ha
  have hdF (z v : ℝ × ℝ) : fderiv ℝ (fun z ↦ Φ (a z)) z v = deriv Φ (a z) * fderiv ℝ a z v := by
    have h := ((hΦ.differentiable one_ne_zero (a z)).hasDerivAt.comp_hasFDerivAt z
      (ha.differentiable one_ne_zero z).hasFDerivAt).fderiv
    simpa [Function.comp_def] using congrArg (fun L ↦ L v) h
  have hprod {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) (z v : ℝ × ℝ) :
      fderiv ℝ (fun z ↦ Φ (a z) * G z) z v =
        Φ (a z) * fderiv ℝ G z v + G z * (deriv Φ (a z) * fderiv ℝ a z v) := by
    rw [fderiv_fun_mul (hF.differentiable one_ne_zero z) (hG.differentiable one_ne_zero z)]
    simp [hdF]
  -- The velocities of the coordinate curves are the partial derivatives of `f`.
  have hvt (s t : ℝ) : α.val (f (s, t)) ![Manifold.curveVelocity I (fun t ↦ f (s, t)) t] =
      Q (s, t) := by
    rw [Manifold.curveVelocity_eq_mfderiv_snd (f := fun s t ↦ f (s, t))
      ((hf (s, t)).mdifferentiableAt two_ne_zero)]
  have hvs (s t : ℝ) : P (s, t) =
      α.val (f (s, t)) ![Manifold.curveVelocity I (fun s ↦ f (s, t)) s] := by
    rw [Manifold.curveVelocity_eq_mfderiv_fst (f := fun s t ↦ f (s, t))
      ((hf (s, t)).mdifferentiableAt two_ne_zero)]
  have hside (s : ℝ) : Φ (a (s, 1)) * P (s, 1) = Φ (a (s, 0)) * P (s, 0) := by
    rw [hvs, hvs, hpa, funext hpf, hpf]
  have h := integral_fderiv_sub_fderiv_Icc (a := (s₀, 0)) (b := (s₁, 1)) isOpen_univ
    (hF.mul hP1).contDiffOn (hF.mul hQ1).contDiffOn ⟨hs, zero_le_one⟩ (subset_univ _)
  simp only [hside, ← Icc_prod_Icc] at h
  simp only [hvt]
  rw [add_sub_right_comm, sub_self, zero_add] at h
  rw [← h]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z _ ↦ ?_
  simp only [hprod hP1, hprod hQ1, endEnergyDensity_cylinderMapDeriv,
    omegaEnergyDensity_mextDerivₗ_eq hf]
  ring

/-- **Stokes' formula for the action.** For a `C²` map `f` with `f(s, 1) = f(s, 0)`, the integral
of `f^*dα` over `[s₀, s₁] × [0, 1]` is the difference of the actions `∫ α` of the loops `f(s₁, ·)`
and `f(s₀, ·)`. -/
theorem setIntegral_omegaEnergyDensity_mextDerivₗ (α : SmoothForm I M ℝ 1) (a : ℝ × ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpf : ∀ s, f (s, 1) = f (s, 0)) {s₀ s₁ : ℝ}
    (hs : s₀ ≤ s₁) :
    ∫ z in Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1,
        (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z =
      pathIntegral α.val (fun t ↦ f (s₁, t)) 0 1 - pathIntegral α.val (fun t ↦ f (s₀, t)) 0 1 := by
  have h := setIntegral_deriv_mul_endEnergyDensity_add α (Φ := fun _ ↦ 1) (a := 0) contDiff_const
    contDiff_const hf (fun _ ↦ rfl) hpf hs
  simpa only [deriv_const, zero_mul, zero_add, one_mul, omegaEnergyDensity_cylinderMapDeriv,
    pathIntegral_def, Matrix.vec_single_eq_const] using h

/-- **The action increases along a map with `f^*dα ≥ 0`.** If `f^*dα` has nonnegative density on the
strip, as for a holomorphic map into the symplectization of a contact form, then the action
`∫ α` of the loops `f(s, ·)` is monotone in `s`. -/
theorem monotone_pathIntegral_of_omegaEnergyDensity_nonneg
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f) (hpf : ∀ s, f (s, 1) = f (s, 0))
    (hd0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      0 ≤ (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z) :
    Monotone fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1 := fun s₀ s₁ hs ↦ by
  rw [← sub_nonneg, ← setIntegral_omegaEnergyDensity_mextDerivₗ α a hf hpf hs]
  exact setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦
    hd0 z ⟨mem_univ _, hz.2⟩

/-! ### Control of the action by the ω-energy -/

/-- Where `|f^*dα| ≤ C f^*ω`, the integral of `|f^*dα|` is at most `C` times the ω-energy. -/
theorem lintegral_eNorm_omegaEnergyDensity_mextDerivₗ_le {C : ℝ≥0} {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S)
    (hC : ∀ z ∈ S, |(mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z| ≤
      C * ω.omegaEnergyDensity f (cylinderMapDeriv I a f) z) :
    ∫⁻ z in S, ‖(mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z‖ₑ ≤
      C * ω.omegaEnergy f (cylinderMapDeriv I a f) (volume.restrict S) := by
  rw [omegaEnergy_def, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' hS fun z hz ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (hC z hz)

/-- **Integrability of `f^*dα` from finite ω-energy.** If `|f^*dα| ≤ C f^*ω` pointwise on a
measurable set and the ω-energy over that set is finite, then `f^*dα` is integrable over it. -/
theorem integrableOn_omegaEnergyDensity_mextDerivₗ {C : ℝ≥0} {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 f)
    (hC : ∀ z ∈ S, |(mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z| ≤
      C * ω.omegaEnergyDensity f (cylinderMapDeriv I a f) z)
    (hE : ω.omegaEnergy f (cylinderMapDeriv I a f) (volume.restrict S) ≠ ∞) :
    IntegrableOn ((mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f)) S :=
  ⟨(continuous_omegaEnergyDensity _ a hf).aestronglyMeasurable,
    (lintegral_eNorm_omegaEnergyDensity_mextDerivₗ_le hS hC).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hE.lt_top)⟩

/-- **The variation of the action is controlled by the ω-energy.** If `|f^*dα| ≤ C f^*ω` pointwise
on `[s₀, s₁] × [0, 1]`, then the actions of the loops `f(s₀, ·)` and `f(s₁, ·)` differ by at most
`C` times the ω-energy of the map over this rectangle. -/
theorem ofReal_abs_pathIntegral_sub_le (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f)
    (hpf : ∀ s, f (s, 1) = f (s, 0)) {C : ℝ≥0} {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (hC : ∀ z ∈ Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1,
      |(mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z| ≤
        C * ω.omegaEnergyDensity f (cylinderMapDeriv I a f) z) :
    ENNReal.ofReal |pathIntegral α.val (fun t ↦ f (s₁, t)) 0 1 -
        pathIntegral α.val (fun t ↦ f (s₀, t)) 0 1| ≤
      C * ω.omegaEnergy f (cylinderMapDeriv I a f)
        (volume.restrict (Icc s₀ s₁ ×ˢ Icc 0 1)) := by
  rw [← setIntegral_omegaEnergyDensity_mextDerivₗ α a hf hpf hs, ← Real.eNorm_eq_ofReal_abs]
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_eNorm_omegaEnergyDensity_mextDerivₗ_le (measurableSet_Icc.prod measurableSet_Icc) hC)

/-- **The action converges at the ends.** If `f^*dα` is integrable over the strip, then the actions
of the loops `f(s, ·)` have a limit as `s → -∞` and a limit as `s → ∞`. -/
theorem exists_tendsto_pathIntegral (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f)
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (hd : IntegrableOn ((mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f))
      (univ ×ˢ Icc 0 1)) :
    (∃ A₁, Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atBot (𝓝 A₁)) ∧
      ∃ A₂, Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atTop (𝓝 A₂) := by
  have hmeas (b c : ℝ) : MeasurableSet (Icc b c ×ˢ Icc (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Icc
  constructor
  · have h := (tendsto_setIntegral_of_monotone (ι := ℝ) (fun s ↦ hmeas (-s) 0)
      (fun s s' hs ↦ prod_mono (Icc_subset_Icc (neg_le_neg hs) le_rfl) le_rfl)
      (hd.mono_set (iUnion_subset fun s ↦ prod_mono (subset_univ _) le_rfl))).comp
        tendsto_neg_atBot_atTop
    refine ⟨_, (h.const_sub (pathIntegral α.val (fun t ↦ f (0, t)) 0 1)).congr' ?_⟩
    filter_upwards [eventually_le_atBot 0] with s hs
    simp only [Function.comp_apply, neg_neg,
      setIntegral_omegaEnergyDensity_mextDerivₗ α a hf hpf hs, sub_sub_cancel]
  · have h := tendsto_setIntegral_of_monotone (ι := ℝ) (fun s ↦ hmeas 0 s)
      (fun s s' hs ↦ prod_mono (Icc_subset_Icc le_rfl hs) le_rfl)
      (hd.mono_set (iUnion_subset fun s ↦ prod_mono (subset_univ _) le_rfl))
    refine ⟨_, (h.add_const (pathIntegral α.val (fun t ↦ f (0, t)) 0 1)).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with s hs
    simp only [setIntegral_omegaEnergyDensity_mextDerivₗ α a hf hpf hs, sub_add_cancel]

section Cylinder

variable {A₁ A₂ : ℝ}

/-- **Stokes' formula for the limits of the action.** If `f^*dα` is integrable over the strip, its
integral is the difference of the limits `A₂` and `A₁` of the actions of the loops `f(s, ·)` as
`s → ∞` and `s → -∞`. -/
theorem setIntegral_univ_omegaEnergyDensity_mextDerivₗ (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f)
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (hd : IntegrableOn ((mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f))
      (univ ×ˢ Icc 0 1))
    (hA₁ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atBot (𝓝 A₁))
    (hA₂ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atTop (𝓝 A₂)) :
    ∫ z in univ ×ˢ Icc (0 : ℝ) 1,
      (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z = A₂ - A₁ := by
  refine tendsto_nhds_unique (tendsto_setIntegral_Icc_neg_prod measurableSet_Icc hd)
    (((hA₂.comp tendsto_natCast_atTop_atTop).sub
      (hA₁.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))).congr fun n ↦ ?_)
  exact (setIntegral_omegaEnergyDensity_mextDerivₗ α a hf hpf
    (neg_le_self n.cast_nonneg)).symm

/-- **The `dα`-energy is the difference of the actions.** Suppose that `f^*dα` has nonnegative
density on the strip, as for a holomorphic map into the symplectization of a contact form `α`. If
the actions of the loops `f(s, ·)` tend to `A₁` as `s → -∞` and to `A₂` as `s → ∞`, then the
ω-energy of the map for `ω = dα` is `A₂ - A₁`; in particular it is finite. -/
theorem omegaEnergy_mextDerivₗ_eq_ofReal_sub (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f)
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (hd0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      0 ≤ (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z)
    (hA₁ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atBot (𝓝 A₁))
    (hA₂ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atTop (𝓝 A₂)) :
    (mextDerivₗ I 1 α).omegaEnergy f (cylinderMapDeriv I a f)
      (volume.restrict (univ ×ˢ Icc 0 1)) = ENNReal.ofReal (A₂ - A₁) := by
  rw [omegaEnergy_def]
  refine setLIntegral_univ_prod_eq_ofReal_of_tendsto (fun n ↦ ?_) hA₁ hA₂
  have hK : IsCompact (Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  rw [← setIntegral_omegaEnergyDensity_mextDerivₗ α a hf hpf (neg_le_self n.cast_nonneg),
    ofReal_integral_eq_lintegral_ofReal
      ((continuous_omegaEnergyDensity _ a
        (hf.of_le one_le_two)).continuousOn.integrableOn_compact hK)]
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz using hd0 z ⟨mem_univ _, hz.2⟩

/-- If `f^*dα ≥ 0` on the strip and the action converges at both ends, then `f^*dα` is
integrable. -/
theorem integrableOn_omegaEnergyDensity_mextDerivₗ_of_nonneg (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f)
    (hpf : ∀ s, f (s, 1) = f (s, 0))
    (hd0 : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      0 ≤ (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z)
    (hA₁ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atBot (𝓝 A₁))
    (hA₂ : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atTop (𝓝 A₂)) :
    IntegrableOn ((mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f))
      (univ ×ˢ Icc 0 1) :=
  integrableOn_omegaEnergyDensity_mextDerivₗ (ω := mextDerivₗ I 1 α) (C := 1)
    (MeasurableSet.univ.prod measurableSet_Icc) (hf.of_le one_le_two)
    (fun z hz ↦ by simp [abs_of_nonneg (hd0 z hz)])
    (by rw [omegaEnergy_mextDerivₗ_eq_ofReal_sub hf hpf hd0 hA₁ hA₂]; exact ENNReal.ofReal_ne_top)

end Cylinder

/-! ### Closed one-forms -/

/-- For a closed one-form `α`, the density of `f^*dα` vanishes. -/
theorem omegaEnergyDensity_mextDerivₗ_eq_zero (hα : α.IsClosed) (z : ℝ × ℝ) :
    (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderMapDeriv I a f) z = 0 := by
  simp [omegaEnergyDensity_cylinderMapDeriv, (isClosed_def α).1 hα]

/-- For a closed one-form `α`, the action of the loops `f(s, ·)` does not depend on `s`. -/
theorem pathIntegral_eq_of_isClosed (hα : α.IsClosed) (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 f)
    (hpf : ∀ s, f (s, 1) = f (s, 0)) (s s' : ℝ) :
    pathIntegral α.val (fun t ↦ f (s, t)) 0 1 = pathIntegral α.val (fun t ↦ f (s', t)) 0 1 := by
  wlog hs : s ≤ s' generalizing s s'
  · exact (this s' s (le_of_not_ge hs)).symm
  have h := setIntegral_omegaEnergyDensity_mextDerivₗ α 0 hf hpf hs
  simp only [omegaEnergyDensity_mextDerivₗ_eq_zero hα, integral_zero] at h
  exact (sub_eq_zero.1 h.symm).symm

end SmoothForm

end TauCeti
