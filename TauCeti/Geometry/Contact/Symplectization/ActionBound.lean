/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.DerivBound
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Action bounds for holomorphic cylinders in `ℝ × V`

Let `(α, ω)` be a stable Hamiltonian structure on a manifold `V`
(`TauCeti.SmoothForm.IsStableHamiltonian`) and `J` a cylindrical almost complex structure on
`ℝ × V` (`TauCeti.SmoothForm.IsCylindricalComplexStructure`). A holomorphic cylinder over a set `S`
of values of `s` (`TauCeti.IsHolomorphicCylinderOn`) is a map `u = (a, f)` of `(s, t)`, `1`-periodic
in `t`, with `∂_t u = J ∂_s u`. The **action** of its loop at `s` is

`A(s) = ∫₀¹ f(s, ·)^*α`.

This file bounds the actions `A(s)` by the two energies `E_ω` and `E_λ` of `u`
(`TauCeti.SmoothForm.omegaEnergy`, `TauCeti.SmoothForm.endEnergy`), and bounds `E_λ` by the loops
at the two ends of the cylinder and `E_ω`. The energies are taken over one period
`[s₀, s₁] × [0, 1]`, and `C` is a constant with `|dα(v, J v)| ≤ C ω(v, J v)` on `ker α`
(`TauCeti.SmoothForm.IsDerivBound`); it is `1` in the contact case `ω = dα`, and exists whenever
`V` is compact and `J` is continuous.

Everything follows from Stokes' formula for the one-form `Φ(a) f^*α` on the cylinder, where `Φ` is
a function on `ℝ` (`TauCeti.SmoothForm.integral_deriv_mul_endEnergyDensity_add`):

`∫ Φ'(a) da ∧ f^*α + ∫ Φ(a) f^*dα = ∫₀¹ Φ(a) f^*α |_{s = s₁} - ∫₀¹ Φ(a) f^*α |_{s = s₀}`.

* For `Φ = 1` the right-hand side is `A(s₁) - A(s₀)`. Hence `|A(s₁) - A(s₀)| ≤ C E_ω`
  (`TauCeti.SmoothForm.IsStableHamiltonian.eNorm_pathIntegral_sub_le`). In the contact case
  `E_ω = A(s₁) - A(s₀)` (`TauCeti.SmoothForm.IsContactForm.omegaEnergy_eq`), so the action is
  nondecreasing in `s` (`TauCeti.SmoothForm.IsContactForm.monotoneOn_pathIntegral`).
* If `Φ'` is a test function of the end energy and `0 ≤ Φ ≤ 1`, the first integral is one of those
  whose supremum is `E_λ`. Hence `E_λ` is at most `∫₀¹ |α(∂_t f)| dt` at `s₁` plus the same integral
  at `s₀` plus `C E_ω` (`TauCeti.SmoothForm.IsStableHamiltonian.endEnergy_le`).
* If `a` takes values `≤ m` on one boundary loop and `≥ m' > m` on the other, choose `Φ` equal to
  `0` below `m` and to `1` above `m'`. The weights `Φ` and `Φ - 1` isolate the two boundary loops,
  and `|A(s₀)|, |A(s₁)| ≤ E_λ + C E_ω`
  (`TauCeti.SmoothForm.IsStableHamiltonian.eNorm_pathIntegral_le`).

On a half-cylinder `[s₀, ∞) × S¹`, the neighbourhood of a puncture, these give:

* if `E_ω` is finite, the action `A(s)` converges as `s → ∞`
  (`TauCeti.SmoothForm.IsStableHamiltonian.exists_tendsto_pathIntegral`);
* if `a → ∞` or `a → -∞` at the puncture, then `|A(s)| ≤ E_λ + C E_ω` for every `s`
  (`TauCeti.SmoothForm.IsStableHamiltonian.eNorm_pathIntegral_le_of_tendsto`), and the limit `T` of
  the actions satisfies the same bound
  (`TauCeti.SmoothForm.IsStableHamiltonian.eNorm_le_of_tendsto_pathIntegral`). When the loops
  converge to a closed characteristic, `|T|` is its period, so the energies bound the periods of the
  asymptotic orbits;
* if `∫₀¹ |α(∂_t f)| dt` does not tend to infinity, then `E_λ` is bounded in terms of it, the loop
  at `s₀` and `E_ω`
  (`TauCeti.SmoothForm.IsStableHamiltonian.endEnergy_le_of_frequently`).

Bounds are stated in `ℝ≥0∞`, with `‖x‖ₑ` for the absolute value of a real number `x`, so that they
need no finiteness assumption.

The trivial cylinder over a closed orbit is an example
(`TauCeti.SmoothForm.isHolomorphicCylinderOn_trivialCylinder`).

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder, *Compactness results in
  symplectic field theory*, Geom. Topol. 7 (2003), 799–888, arXiv:math/0308183, §5.3.
* H. Hofer, *Pseudoholomorphic curves in symplectizations with applications to the Weinstein
  conjecture in dimension three*, Invent. Math. 114 (1993), 515–563, §3.
-/

public section

noncomputable section

open Filter MeasureTheory Set Module
open scoped Manifold ENNReal NNReal Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The differential of a map `u = (a, f)` of the plane into `ℝ × M`, as a field of linear maps
`ℝ × ℝ → ℝ × T_{f z} M`: its components are the differentials of `a` and of `f`. -/
def cylinderDeriv (a : ℝ × ℝ → ℝ) (f : ℝ × ℝ → M) (z : ℝ × ℝ) :
    (ℝ × ℝ) →ₗ[ℝ] ℝ × TangentSpace I (f z) :=
  ((fderiv ℝ a z).prod (mfderiv 𝓘(ℝ, ℝ × ℝ) I f z) : (ℝ × ℝ) →L[ℝ] ℝ × TangentSpace I (f z))

@[simp]
theorem cylinderDeriv_apply (a : ℝ × ℝ → ℝ) (f : ℝ × ℝ → M) (z v : ℝ × ℝ) :
    cylinderDeriv I a f z v = (fderiv ℝ a z v, mfderiv 𝓘(ℝ, ℝ × ℝ) I f z v) :=
  (rfl)

/-- `TauCeti.cylinderDeriv I a f` is the manifold derivative of the map `z ↦ (a z, f z)` into
`ℝ × M`, where `a` and `f` are differentiable. -/
theorem cylinderDeriv_eq_mfderiv {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M} {z : ℝ × ℝ}
    (ha : DifferentiableAt ℝ a z) (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f z) (v : ℝ × ℝ) :
    cylinderDeriv I a f z v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) (fun z ↦ (a z, f z)) z v := by
  rw [mfderiv_prodMk ha.mdifferentiableAt hf, mfderiv_eq_fderiv]
  rfl

/-- The differential field of the cylinder `(s, t) ↦ (c s, γ (c t))` over an integral curve `γ` of
`R` is `TauCeti.trivialCylinderDeriv R γ c`. -/
theorem cylinderDeriv_trivialCylinder {R : (x : M) → TangentSpace I x} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ R) (c : ℝ) (z : ℝ × ℝ) :
    cylinderDeriv I (fun z ↦ c * z.1) (fun z ↦ γ (c * z.2)) z = trivialCylinderDeriv R γ c z := by
  have ha : HasFDerivAt (fun z : ℝ × ℝ ↦ c * z.1) (c • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst.const_mul c
  have hc : HasFDerivAt (fun z : ℝ × ℝ ↦ c * z.2) (c • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd.const_mul c
  have hf : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ γ (c * z.2)) z
      ((c • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (R (γ (c * z.2)))) :=
    ((hγ (c * z.2)).comp z hc.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  refine LinearMap.ext fun v ↦ ?_
  rw [cylinderDeriv_apply, ha.fderiv, hf.mfderiv, ContinuousLinearMap.coe_coe,
    trivialCylinderDeriv_apply]
  rfl

/-! ### Primitives of test functions -/

/-- The primitive `Φ(r) = ∫_{x ≤ r} φ(x) dx` of a test function `φ` of the end energy is `C¹`, has
derivative `φ`, and takes values in `[0, 1]`. -/
private theorem contDiff_primitive_of_mem_endEnergyTestFunctions {φ : ℝ → ℝ}
    (hφ : φ ∈ endEnergyTestFunctions) :
    ContDiff ℝ 1 (fun r ↦ ∫ x in Iic r, φ x) ∧ (deriv fun r ↦ ∫ x in Iic r, φ x) = φ ∧
      ∀ r, (∫ x in Iic r, φ x) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hs, h0, hc, h1⟩ := mem_endEnergyTestFunctions.1 hφ
  have hint : Integrable φ := hs.continuous.integrable_of_hasCompactSupport hc
  have hd (r : ℝ) : HasDerivAt (fun r ↦ ∫ x in Iic r, φ x) (φ r) r := by
    have h := (intervalIntegral.integral_hasDerivAt_right
      (hint.intervalIntegrable (a := 0) (b := r))
      (hs.continuous.stronglyMeasurableAtFilter _ _) hs.continuous.continuousAt).const_add
        (∫ x in Iic (0 : ℝ), φ x)
    refine h.congr_of_eventuallyEq (.of_forall fun r ↦ ?_)
    simp only [← intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn,
      add_sub_cancel]
  have hderiv : (deriv fun r ↦ ∫ x in Iic r, φ x) = φ := funext fun r ↦ (hd r).deriv
  refine ⟨contDiff_one_iff_deriv.2
      ⟨fun r ↦ (hd r).differentiableAt, by rw [hderiv]; exact hs.continuous⟩, hderiv,
    fun r ↦ ⟨integral_nonneg h0, ?_⟩⟩
  rw [← h1]
  exact setIntegral_le_integral hint (.of_forall h0)

/-- For `m < m'` there is a test function of the end energy whose primitive is `0` below `m` and `1`
above `m'`. -/
private theorem exists_mem_endEnergyTestFunctions_separating {m m' : ℝ} (hm : m < m') :
    ∃ φ ∈ endEnergyTestFunctions, (∀ r ≤ m, ∫ x in Iic r, φ x = 0) ∧
      ∀ r, m' ≤ r → ∫ x in Iic r, φ x = 1 := by
  let b : ContDiffBump ((m + m') / 2) :=
    ⟨(m' - m) / 4, (m' - m) / 2, by linarith, by linarith⟩
  have hφ : b.normed volume ∈ endEnergyTestFunctions :=
    mem_endEnergyTestFunctions.2 ⟨b.contDiff_normed (n := ⊤), b.nonneg_normed,
      b.hasCompactSupport_normed, b.integral_normed⟩
  have hsupp {x : ℝ} (hx : x ≤ m ∨ m' ≤ x) : b.normed volume x = 0 := by
    rw [← Function.notMem_support, b.support_normed_eq, Real.ball_eq_Ioo, mem_Ioo, not_and_or,
      not_lt, not_lt]
    change x ≤ (m + m') / 2 - (m' - m) / 2 ∨ (m + m') / 2 + (m' - m) / 2 ≤ x
    exact hx.imp (fun h ↦ by linarith) fun h ↦ by linarith
  refine ⟨_, hφ, fun r hr ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
    hsupp (.inl (hx.trans hr)), fun r hr ↦ ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    hsupp (.inr (hr.trans (not_le.1 hx).le)), b.integral_normed]

variable (I) in
/-- `u = (a, f)` is a **periodic `C¹ × C²` cylinder over `S`**: at the points `(s, t)` with `s ∈ S`,
the function `a` is `C¹`, the map `f` into `M` is `C²`, and both are `1`-periodic in `t`. So `u` is
a map of `S × S¹` into `ℝ × M`. The regularity is that of a map on a neighbourhood of the points of
`S × ℝ`. -/
structure IsContDiffCylinderOn (a : ℝ × ℝ → ℝ) (f : ℝ × ℝ → M) (S : Set ℝ) : Prop where
  /-- The function `a` is `C¹`. -/
  contDiffAt : ∀ s ∈ S, ∀ t, ContDiffAt ℝ 1 a (s, t)
  /-- The map `f` is `C²`. -/
  contMDiffAt : ∀ s ∈ S, ∀ t, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 f (s, t)
  /-- The function `a` is `1`-periodic in `t`. -/
  periodic_fst : ∀ s ∈ S, ∀ t, a (s, t + 1) = a (s, t)
  /-- The map `f` is `1`-periodic in `t`. -/
  periodic_snd : ∀ s ∈ S, ∀ t, f (s, t + 1) = f (s, t)

/-- A cylinder over `T` restricts to a cylinder over every subset of `T`. -/
theorem IsContDiffCylinderOn.mono {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M} {S T : Set ℝ}
    (h : IsContDiffCylinderOn I a f T) (hST : S ⊆ T) : IsContDiffCylinderOn I a f S where
  contDiffAt s hs := h.contDiffAt s (hST hs)
  contMDiffAt s hs := h.contMDiffAt s (hST hs)
  periodic_fst s hs := h.periodic_fst s (hST hs)
  periodic_snd s hs := h.periodic_snd s (hST hs)

variable (I) in
/-- `u = (a, f)` is a **holomorphic cylinder over `S`** for a family `J` of complex structures on
the spaces `ℝ × T_x M`: it is a periodic cylinder over `S` with `∂_t u = J ∂_s u` at the points
`(s, t)` with `s ∈ S`. The family `J`, read as an almost complex structure on `ℝ × M`, does not
depend on the `ℝ`-coordinate. -/
structure IsHolomorphicCylinderOn (J : ∀ x : M, AlmostComplexStructure (ℝ × TangentSpace I x))
    (a : ℝ × ℝ → ℝ) (f : ℝ × ℝ → M) (S : Set ℝ) : Prop extends IsContDiffCylinderOn I a f S where
  /-- The Cauchy–Riemann equation `∂_t u = J ∂_s u`. -/
  apply_imag : ∀ s ∈ S, ∀ t, cylinderDeriv I a f (s, t) stdComplexLineImag =
    J (f (s, t)) (cylinderDeriv I a f (s, t) stdComplexLineReal)

/-- A holomorphic cylinder over `T` restricts to one over every subset of `T`. -/
theorem IsHolomorphicCylinderOn.mono {J : ∀ x : M, AlmostComplexStructure (ℝ × TangentSpace I x)}
    {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M} {S T : Set ℝ}
    (h : IsHolomorphicCylinderOn I J a f T) (hST : S ⊆ T) :
    IsHolomorphicCylinderOn I J a f S where
  toIsContDiffCylinderOn := h.toIsContDiffCylinderOn.mono hST
  apply_imag s hs := h.apply_imag s (hST hs)

/-- One period of the cylinder over `[s₀, s₁]` is measurable. -/
private theorem measurableSet_annulus {s₀ s₁ : ℝ} : MeasurableSet (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- One period of the cylinder over `[s₀, s₁]` lies in `[s₀, s₁] × ℝ`. -/
private theorem annulus_subset {s₀ s₁ : ℝ} : Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1 ⊆ Icc s₀ s₁ ×ˢ univ :=
  prod_mono subset_rfl (subset_univ _)

/-- The product of `g(a)` and a continuous density is continuous on one period of a cylinder. -/
private theorem continuousOn_mul {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M}
    {s₀ s₁ : ℝ} (hu : IsContDiffCylinderOn I a f (Icc s₀ s₁)) {g : ℝ → ℝ}
    (hg : Continuous g) {η : ℝ × ℝ → ℝ} (hη : ContinuousOn η (Icc s₀ s₁ ×ˢ univ)) :
    ContinuousOn (fun z ↦ g (a z) * η z) (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1) :=
  ContinuousOn.mul (hg.comp_continuousOn fun z (hz : z ∈ Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1) ↦
    (hu.contDiffAt z.1 hz.1 z.2).continuousAt.continuousWithinAt) (hη.mono annulus_subset)

namespace SmoothForm

variable [IsManifold I 2 M] {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}
  {a : ℝ × ℝ → ℝ} {f : ℝ × ℝ → M} {S : Set ℝ} {s₀ s₁ : ℝ}

/-! ### The densities of a map -/

variable (α a f) in
/-- The end-energy density of `(a, f)` in terms of the partial derivatives of `a` and the pullback
`f^*α`. -/
theorem endEnergyDensity_cylinderDeriv (z : ℝ × ℝ) :
    α.endEnergyDensity f (cylinderDeriv I a f) z =
      fderiv ℝ a z (1, 0) * TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val z ![(0, 1)] -
        fderiv ℝ a z (0, 1) * TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val z ![(1, 0)] := by
  have h (v : ℝ × ℝ) : TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val z ![v] =
      α.val (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z v] := by
    refine (TauCeti.mpullback_apply f α.val z _).trans (congrArg (α.val (f z)) (funext fun i ↦ ?_))
    fin_cases i
    rfl
  rw [endEnergyDensity_def, h, h]
  simp only [stdComplexLineReal_eq, stdComplexLineImag_eq, cylinderDeriv_apply,
    degreeOneEquiv_coe_apply]

variable (ω a f) in
/-- The ω-energy density of `(a, f)` is the coefficient of the pullback `f^*ω`. -/
theorem omegaEnergyDensity_cylinderDeriv (z : ℝ × ℝ) :
    ω.omegaEnergyDensity f (cylinderDeriv I a f) z =
      TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f ω.val z ![(1, 0), (0, 1)] := by
  rw [omegaEnergyDensity_def, bilinFormAt_apply, SmoothBundleForm.eval₂_apply]
  refine ((TauCeti.mpullback_apply f ω.val z _).trans
    (congrArg (ω.val (f z)) (funext fun i ↦ ?_))).symm
  fin_cases i <;> rfl

/-- The pullback `f^*α` of a smooth one-form by a `C²` map is `C¹`. -/
private theorem contDiffAt_mpullback {z : ℝ × ℝ} (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 f z) :
    ContDiffAt ℝ (F := (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) 1 (TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val) z :=
  (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (s := univ)
    ((((α.isSmoothForm.of_le (m := 1) (by simp)).contMDiff _).mpullback_form hf
      (by norm_num)).contMDiffWithinAt)).contDiffAt univ_mem

/-- The ω-energy density of `(a, f)` is continuous where `f` is `C¹`. -/
theorem continuousAt_omegaEnergyDensity_cylinderDeriv {z : ℝ × ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 f z) :
    ContinuousAt (ω.omegaEnergyDensity f (cylinderDeriv I a f)) z := by
  have h := ((RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (s := univ)
    ((((ω.isSmoothForm.of_le (m := 0) (by simp)).contMDiff _).mpullback_form hf
      (by norm_num)).contMDiffWithinAt)).contDiffAt univ_mem).continuousAt
  exact (h.eval_const ![(1, 0), (0, 1)]).congr
    (.of_forall fun z ↦ (omegaEnergyDensity_cylinderDeriv ω a f z).symm)

/-- The end-energy density of `(a, f)` is continuous where `a` and `f` are `C¹`. -/
theorem continuousAt_endEnergyDensity_cylinderDeriv {z : ℝ × ℝ} (ha : ContDiffAt ℝ 1 a z)
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 f z) :
    ContinuousAt (α.endEnergyDensity f (cylinderDeriv I a f)) z := by
  have h := ((RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (s := univ)
    ((((α.isSmoothForm.of_le (m := 0) (by simp)).contMDiff _).mpullback_form hf
      (by norm_num)).contMDiffWithinAt)).contDiffAt univ_mem).continuousAt
  have h' := ha.continuousAt_fderiv one_ne_zero
  exact (((h'.clm_apply continuousAt_const).mul (h.eval_const ![(0, 1)])).sub
    ((h'.clm_apply continuousAt_const).mul (h.eval_const ![(1, 0)]))).congr
    (.of_forall fun z ↦ (endEnergyDensity_cylinderDeriv α a f z).symm)

/-- `d(Φ(a) f^*α) = Φ'(a) da ∧ f^*α + Φ(a) f^*dα`, evaluated on `(∂_s, ∂_t)`. -/
private theorem extDeriv_smul_mpullback {z : ℝ × ℝ} {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (ha : ContDiffAt ℝ 1 a z) (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 f z) :
    extDeriv (F := ℝ) (fun z ↦ Φ (a z) • TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val z) z
        ![(1, 0), (0, 1)] =
      deriv Φ (a z) * α.endEnergyDensity f (cylinderDeriv I a f) z +
        Φ (a z) * (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderDeriv I a f) z := by
  have hda : HasFDerivAt (fun z ↦ Φ (a z)) (deriv Φ (a z) • fderiv ℝ a z) z :=
    ((hΦ.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt z
      (ha.differentiableAt one_ne_zero).hasFDerivAt
  have hα := (α.isSmoothForm.of_le (m := 1) (by simp)).contMDiff (f z)
  rw [← mextDeriv_eq_extDeriv]
  refine (mextDeriv_fun_smul_apply (I := 𝓘(ℝ, ℝ × ℝ)) (f := fun z ↦ Φ (a z))
    hda.differentiableAt.mdifferentiableAt
    ((hα.mpullback_form hf (by norm_num)).mdifferentiableAt one_ne_zero) (1, 0) (0, 1)).trans ?_
  rw [← mpullback_mextDeriv_at hf hα, omegaEnergyDensity_cylinderDeriv,
    endEnergyDensity_cylinderDeriv, mextDerivₗ_apply]
  have hv (v : ℝ × ℝ) : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun z ↦ Φ (a z)) z v =
      deriv Φ (a z) * fderiv ℝ a z v := by
    rw [mvfderiv_eq_fderiv, hda.fderiv]
    rfl
  rw [hv, hv]
  ring

/-! ### Stokes' formula with a weight -/

/-- The value of `α` on the velocity of a curve `f ∘ g` is the value of `f^*α` on that of `g`. -/
private theorem apply_curveVelocity_comp {g : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {r : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (g r)) (hg : HasDerivAt g w r) :
    (α.val (f (g r)) fun _ ↦ Manifold.curveVelocity I (fun r ↦ f (g r)) r) =
      TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val (g r) fun _ ↦ w := by
  have h : Manifold.curveVelocity I (fun r ↦ f (g r)) r = mfderiv 𝓘(ℝ, ℝ × ℝ) I f (g r) w :=
    hf.curveVelocity_comp_mfderiv hg
  rw [h]
  exact (TauCeti.mpullback_apply f α.val (g r) _).symm

variable (α a f) in
/-- The **weighted action** `∫₀¹ Φ(a(s, t)) α(∂_t f(s, t)) dt` of the loop of `(a, f)` at `s`, for a
weight `Φ` on `ℝ`. For `Φ = 1` it is the action `∫₀¹ f(s, ·)^*α`
(`TauCeti.SmoothForm.weightedAction_of_forall_eq`). -/
def weightedAction (Φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Φ (a (s, t)) *
    α.val (f (s, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ f (s, t)) t

variable (α a f) in
/-- The defining formula of `TauCeti.SmoothForm.weightedAction`. -/
theorem weightedAction_def (Φ : ℝ → ℝ) (s : ℝ) :
    α.weightedAction a f Φ s = ∫ t in (0 : ℝ)..1, Φ (a (s, t)) *
      α.val (f (s, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ f (s, t)) t :=
  (rfl)

/-- If the weight is constant equal to `c` on the loop at `s`, the weighted action is `c` times the
action. -/
theorem weightedAction_of_forall_eq {Φ : ℝ → ℝ} {s c : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Φ (a (s, t)) = c) :
    α.weightedAction a f Φ s = c * pathIntegral α.val (fun t ↦ f (s, t)) 0 1 := by
  rw [weightedAction_def, pathIntegral_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [h t ht]

/-- **Stokes' formula with a weight.** For a cylinder `(a, f)` over `[s₀, s₁]` and a `C¹` function
`Φ` on `ℝ`, the integral over `[s₀, s₁] × [0, 1]` of `d(Φ(a) f^*α) = Φ'(a) da ∧ f^*α + Φ(a) f^*dα`
is the difference of the weighted actions of the loops at `s₁` and `s₀`. -/
theorem integral_deriv_mul_endEnergyDensity_add (h : IsContDiffCylinderOn I a f (Icc s₀ s₁))
    (hs : s₀ ≤ s₁) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) :
    ∫ z in Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1,
        (deriv Φ (a z) * α.endEnergyDensity f (cylinderDeriv I a f) z +
          Φ (a z) * (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderDeriv I a f) z) =
      α.weightedAction a f Φ s₁ - α.weightedAction a f Φ s₀ := by
  let χ : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun z ↦ Φ (a z) • TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val z
  have hχ : ∀ z ∈ Icc ((s₀, 0) : ℝ × ℝ) (s₁, 1), ContDiffAt ℝ 1 χ z := fun z hz ↦
    (hΦ.contDiffAt.comp z (h.contDiffAt z.1 ⟨hz.1.1, hz.2.1⟩ z.2)).smul
      (contDiffAt_mpullback (h.contMDiffAt z.1 ⟨hz.1.1, hz.2.1⟩ z.2))
  have hdiff (s : ℝ) (hs : s ∈ Icc s₀ s₁) (t : ℝ) :
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (s, t) :=
    (h.contMDiffAt s hs t).mdifferentiableAt two_ne_zero
  -- The vertical edges are the weighted actions.
  have hv (s : ℝ) (hs : s ∈ Icc s₀ s₁) :
      ∫ t in (0 : ℝ)..1, χ (s, t) (fun _ ↦ (0, 1)) = α.weightedAction a f Φ s := by
    rw [weightedAction_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [apply_curveVelocity_comp (α := α) (g := fun t ↦ (s, t)) (hdiff s hs t)
      (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id' t))]
    rfl
  -- The horizontal edges agree by periodicity.
  have hh : ∫ s in s₀..s₁, χ (s, 1) (fun _ ↦ (1, 0)) = ∫ s in s₀..s₁, χ (s, 0) fun _ ↦ (1, 0) := by
    refine intervalIntegral.integral_congr_uIoo fun s hs' ↦ ?_
    rw [uIoo_of_le hs] at hs'
    have hsI := Ioo_subset_Icc_self hs'
    have key (y : ℝ) := apply_curveVelocity_comp (α := α) (g := fun s ↦ (s, y)) (hdiff s hsI y)
      (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s y))
    have hloc : (fun s ↦ f (s, 1)) =ᶠ[𝓝 s] fun s ↦ f (s, 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs'] with r hr
      simpa using h.periodic_snd r (Ioo_subset_Icc_self hr) 0
    have ha : a (s, 1) = a (s, 0) := by simpa using h.periodic_fst s hsI 0
    have hφ := hloc.apply_curveVelocity_eq (φ := α.val)
    rw [key, key] at hφ
    change Φ (a (s, 1)) * _ = Φ (a (s, 0)) * _
    rw [ha]
    exact congrArg _ hφ
  have hst := integral_extDeriv_prod_Icc (a := (s₀, 0)) (b := (s₁, 1)) ⟨hs, zero_le_one⟩ hχ
  rw [hv s₁ ⟨hs, le_rfl⟩, hv s₀ ⟨le_rfl, hs⟩, hh, sub_self, sub_zero] at hst
  rw [← hst, Icc_prod_eq]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_
  exact (extDeriv_smul_mpullback hΦ (h.contDiffAt z.1 hz.1 z.2) (h.contMDiffAt z.1 hz.1 z.2)).symm

/-- **Stokes' formula for the action.** The integral of `f^*dα` over `[s₀, s₁] × [0, 1]` is the
difference of the actions of the loops at `s₁` and `s₀`. -/
theorem setIntegral_omegaEnergyDensity_mextDerivₗ (h : IsContDiffCylinderOn I a f (Icc s₀ s₁))
    (hs : s₀ ≤ s₁) :
    ∫ z in Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1,
        (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderDeriv I a f) z =
      pathIntegral α.val (fun t ↦ f (s₁, t)) 0 1 - pathIntegral α.val (fun t ↦ f (s₀, t)) 0 1 := by
  have key := integral_deriv_mul_endEnergyDensity_add (α := α) h hs (contDiff_const (c := 1))
  simpa [weightedAction_of_forall_eq (Φ := fun _ ↦ (1 : ℝ)) (c := 1) fun _ _ ↦ rfl] using key

/-- The ω-energy density of a cylinder over `S` is continuous on `S × ℝ`. -/
theorem continuousOn_omegaEnergyDensity_cylinderDeriv (h : IsContDiffCylinderOn I a f S) :
    ContinuousOn (ω.omegaEnergyDensity f (cylinderDeriv I a f)) (S ×ˢ univ) := fun z hz ↦
  (continuousAt_omegaEnergyDensity_cylinderDeriv
    ((h.contMDiffAt z.1 hz.1 z.2).of_le one_le_two)).continuousWithinAt

/-- The end-energy density of a cylinder over `S` is continuous on `S × ℝ`. -/
theorem continuousOn_endEnergyDensity_cylinderDeriv (h : IsContDiffCylinderOn I a f S) :
    ContinuousOn (α.endEnergyDensity f (cylinderDeriv I a f)) (S ×ˢ univ) := fun z hz ↦
  (continuousAt_endEnergyDensity_cylinderDeriv (h.contDiffAt z.1 hz.1 z.2)
    ((h.contMDiffAt z.1 hz.1 z.2).of_le one_le_two)).continuousWithinAt

variable {J : ∀ x : M, AlmostComplexStructure (ℝ × TangentSpace I x)} {C : ℝ≥0}

/-! ### Trivial cylinders -/

/-- **Trivial cylinders are holomorphic.** Let `γ` be a `C²` integral curve of the characteristic
vector field of `(α, ω)` with period `T`. Then `(s, t) ↦ (T s, γ (T t))` is a holomorphic cylinder
over `ℝ` for every cylindrical `J`. -/
theorem isHolomorphicCylinderOn_trivialCylinder (hJ : α.IsCylindricalComplexStructure ω J)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ (α.characteristicVectorField ω))
    (hγ2 : ContMDiff 𝓘(ℝ, ℝ) I 2 γ) {T : ℝ} (hT : Function.Periodic γ T) :
    IsHolomorphicCylinderOn I J (fun z ↦ T * z.1) (fun z ↦ γ (T * z.2)) univ where
  contDiffAt s _ t := by fun_prop
  contMDiffAt s _ t := (hγ2.comp (ContDiff.contMDiff (by fun_prop :
    ContDiff ℝ 2 fun z : ℝ × ℝ ↦ T * z.2))).contMDiffAt
  periodic_fst s _ t := rfl
  periodic_snd s _ t := by simp only [mul_add, mul_one, hT (T * t)]
  apply_imag s _ t := by
    have h1 : ((T, 0) : ℝ × TangentSpace I (γ (T * t))) = T • (1, 0) := by simp
    have hJ' := (isCylindricalComplexStructure_def.1 hJ (γ (T * t))).apply_one_zero
    rw [cylinderDeriv_trivialCylinder hγ]
    simp only [ContinuousLinearMap.coe_coe, trivialCylinderDeriv_apply, stdComplexLineReal_eq,
      stdComplexLineImag_eq, mul_one, mul_zero, zero_smul]
    rw [h1, AlmostComplexStructure.apply_smul, hJ', characteristicVectorField_def, Prod.smul_mk,
      smul_zero]

/-! ### Bounds on finite cylinders -/

/-- A weighted action with weight bounded by `1` is at most `∫₀¹ |α(∂_t f)| dt`. -/
private theorem eNorm_weightedAction_le {Φ : ℝ → ℝ} (hΦ1 : ∀ r, |Φ r| ≤ 1) (s : ℝ) :
    ‖α.weightedAction a f Φ s‖ₑ ≤ ∫⁻ t in Icc (0 : ℝ) 1,
      ‖α.val (f (s, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ f (s, t)) t‖ₑ := by
  rw [weightedAction_def, intervalIntegral.integral_of_le zero_le_one]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    ((lintegral_mono fun t ↦ ?_).trans (lintegral_mono_set Ioc_subset_Icc_self))
  rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _) (hΦ1 _))

/-- The tails of a finite ω-energy over a half-cylinder tend to zero. -/
private theorem tendsto_omegaEnergy_tail {du : ∀ z, (ℝ × ℝ) →ₗ[ℝ] ℝ × TangentSpace I (f z)}
    (hE : ω.omegaEnergy f du (volume.restrict (Ici s₀ ×ˢ Icc (0 : ℝ) 1)) ≠ ∞) :
    Tendsto (fun s ↦ ω.omegaEnergy f du (volume.restrict ((Ici s₀ ∩ Ici s) ×ˢ Icc (0 : ℝ) 1)))
      atTop (𝓝 0) := by
  have hm (s : ℝ) : MeasurableSet ((Ici s₀ ∩ Ici s) ×ˢ Icc (0 : ℝ) 1) :=
    (measurableSet_Ici.inter measurableSet_Ici).prod measurableSet_Icc
  let ν := volume.withDensity fun z ↦ ENNReal.ofReal (ω.omegaEnergyDensity f du z)
  have hν (s : ℝ) : ω.omegaEnergy f du (volume.restrict ((Ici s₀ ∩ Ici s) ×ˢ Icc (0 : ℝ) 1)) =
      ν ((Ici s₀ ∩ Ici s) ×ˢ Icc (0 : ℝ) 1) := by
    rw [omegaEnergy_def, withDensity_apply _ (hm s)]
  have hempty : ⋂ s : ℝ, (Ici s₀ ∩ Ici s) ×ˢ Icc (0 : ℝ) 1 = ∅ :=
    eq_empty_of_forall_notMem fun z hz ↦ by
      have := (mem_iInter.1 hz (z.1 + 1)).1.2
      simp only [mem_Ici] at this
      linarith
  have h := tendsto_measure_iInter_atTop (μ := ν) (fun s ↦ (hm s).nullMeasurableSet)
    (fun s s' hss' ↦ prod_mono (inter_subset_inter_right _ (Ici_subset_Ici.2 hss')) subset_rfl)
    ⟨s₀, by rwa [← hν, inter_self]⟩
  rw [hempty, measure_empty] at h
  exact h.congr fun s ↦ (hν s).symm

variable [FiniteDimensional ℝ E]

/-- The end-energy density of a holomorphic cylinder is nonnegative. -/
private theorem endEnergyDensity_nonneg_of_mem (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hu : IsHolomorphicCylinderOn I J a f S)
    {z : ℝ × ℝ} (hz : z.1 ∈ S) : 0 ≤ α.endEnergyDensity f (cylinderDeriv I a f) z :=
  endEnergyDensity_nonneg (h.isContact _) (isCylindricalComplexStructure_def.1 hJ _)
    (hu.apply_imag z.1 hz z.2)

/-- For a function `g` bounded by `1`, the integral of `|g f^*dα|` is at most `C E_ω`. -/
private theorem setLIntegral_eNorm_mul_le (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsDerivBound ω J C)
    (hu : IsHolomorphicCylinderOn I J a f (Icc s₀ s₁)) {g : ℝ × ℝ → ℝ} (hg : ∀ z, |g z| ≤ 1) :
    ∫⁻ z in Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1,
        ‖g z * (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderDeriv I a f) z‖ₑ ≤
      C * ω.omegaEnergy f (cylinderDeriv I a f)
        (volume.restrict (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1)) := by
  rw [omegaEnergy_def, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_annulus fun z hz ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    abs_mul]
  exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (abs_nonneg _) (hg z)).trans
    (h.abs_omegaEnergyDensity_mextDerivₗ_le hJ hC (hu.apply_imag z.1 hz.1 z.2)))

/-- **The ω-energy bounds the variation of the action.** For a holomorphic cylinder over `[s₀, s₁]`,
`|A(s₁) - A(s₀)| ≤ C E_ω`, where `A(s) = ∫₀¹ f(s, ·)^*α` and `C` is a derivative bound. -/
theorem IsStableHamiltonian.eNorm_pathIntegral_sub_le (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsDerivBound ω J C)
    (hu : IsHolomorphicCylinderOn I J a f (Icc s₀ s₁)) (hs : s₀ ≤ s₁) :
    ‖pathIntegral α.val (fun t ↦ f (s₁, t)) 0 1 -
        pathIntegral α.val (fun t ↦ f (s₀, t)) 0 1‖ₑ ≤
      C * ω.omegaEnergy f (cylinderDeriv I a f)
        (volume.restrict (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1)) := by
  rw [← setIntegral_omegaEnergyDensity_mextDerivₗ hu.toIsContDiffCylinderOn hs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simpa using setLIntegral_eNorm_mul_le h hJ hC hu (g := fun _ ↦ 1) (by simp)

/-- For a weight `Φ` with `|Φ| ≤ 1` whose derivative is a test function, the weighted actions of the
two boundary loops differ by at most `E_λ + C E_ω`. -/
private theorem eNorm_weightedAction_sub_le (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsDerivBound ω J C)
    (hu : IsHolomorphicCylinderOn I J a f (Icc s₀ s₁)) (hs : s₀ ≤ s₁)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hΦ' : deriv Φ ∈ endEnergyTestFunctions)
    (hΦ1 : ∀ r, |Φ r| ≤ 1) :
    ‖α.weightedAction a f Φ s₁ - α.weightedAction a f Φ s₀‖ₑ ≤
      α.endEnergy f (cylinderDeriv I a f) a (volume.restrict (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1)) +
        C * ω.omegaEnergy f (cylinderDeriv I a f)
          (volume.restrict (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1)) := by
  have hu' := hu.toIsContDiffCylinderOn
  rw [← integral_deriv_mul_endEnergyDensity_add hu' hs hΦ]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    ((lintegral_mono fun z ↦ eNorm_add_le _ _).trans ?_)
  rw [lintegral_add_left' ((continuousOn_mul hu' hΦ.continuous_deriv_one
    (continuousOn_endEnergyDensity_cylinderDeriv hu')).aemeasurable measurableSet_annulus).eNorm]
  refine add_le_add ?_ (setLIntegral_eNorm_mul_le h hJ hC hu fun z ↦ hΦ1 _)
  rw [endEnergy_def]
  refine le_iSup₂_of_le _ hΦ' (setLIntegral_mono' measurableSet_annulus fun z hz ↦ ?_)
  rw [Real.eNorm_of_nonneg (mul_nonneg ((mem_endEnergyTestFunctions.1 hΦ').2.1 _)
    (endEnergyDensity_nonneg_of_mem h hJ hu hz.1))]

/-- **Action bounds.** Let `(a, f)` be a holomorphic cylinder over `[s₀, s₁]` such that `a ≤ m` on
one boundary loop and `a ≥ m'` on the other, where `m < m'`. Then the actions of both boundary loops
are at most `E_λ + C E_ω` in absolute value. -/
theorem IsStableHamiltonian.eNorm_pathIntegral_le (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsDerivBound ω J C)
    (hu : IsHolomorphicCylinderOn I J a f (Icc s₀ s₁)) (hs : s₀ ≤ s₁) {m m' : ℝ} (hm : m < m')
    (hsep : (∀ t ∈ Icc (0 : ℝ) 1, a (s₀, t) ≤ m ∧ m' ≤ a (s₁, t)) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, a (s₁, t) ≤ m ∧ m' ≤ a (s₀, t)) :
    ∀ s ∈ ({s₀, s₁} : Set ℝ), ‖pathIntegral α.val (fun t ↦ f (s, t)) 0 1‖ₑ ≤
      α.endEnergy f (cylinderDeriv I a f) a (volume.restrict (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1)) +
        C * ω.omegaEnergy f (cylinderDeriv I a f)
          (volume.restrict (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨φ, hφ, h0, h1⟩ := exists_mem_endEnergyTestFunctions_separating hm
  obtain ⟨hΦ, hΦ', hΦ1⟩ := contDiff_primitive_of_mem_endEnergyTestFunctions hφ
  set Φ : ℝ → ℝ := fun r ↦ ∫ x in Iic r, φ x
  -- The weights `Φ` and `Φ - 1` are both primitives of `φ` with values in `[-1, 1]`.
  have key := eNorm_weightedAction_sub_le h hJ hC hu hs hΦ (hΦ' ▸ hφ) fun r ↦
    abs_le.2 ⟨by linarith [(hΦ1 r).1], (hΦ1 r).2⟩
  have key' := eNorm_weightedAction_sub_le h hJ hC hu hs (Φ := fun r ↦ Φ r - 1)
    (hΦ.sub contDiff_const) (by rwa [deriv_sub_const_fun, hΦ']) fun r ↦
      abs_le.2 ⟨by linarith [(hΦ1 r).1], by linarith [(hΦ1 r).2]⟩
  simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rcases hsep with hsep | hsep
  · have h₀ t ht : Φ (a (s₀, t)) = 0 := h0 _ (hsep t ht).1
    have h₁ t ht : Φ (a (s₁, t)) = 1 := h1 _ (hsep t ht).2
    rw [weightedAction_of_forall_eq (s := s₁) h₁, weightedAction_of_forall_eq (s := s₀) h₀] at key
    rw [weightedAction_of_forall_eq (s := s₁) (c := 0) fun t ht ↦ by simp [h₁ t ht],
      weightedAction_of_forall_eq (s := s₀) (c := -1) fun t ht ↦ by simp [h₀ t ht]] at key'
    exact ⟨by simpa only [zero_mul, neg_one_mul, zero_sub, neg_neg] using key',
      by simpa only [zero_mul, one_mul, sub_zero] using key⟩
  · have h₀ t ht : Φ (a (s₀, t)) = 1 := h1 _ (hsep t ht).2
    have h₁ t ht : Φ (a (s₁, t)) = 0 := h0 _ (hsep t ht).1
    rw [weightedAction_of_forall_eq (s := s₁) h₁, weightedAction_of_forall_eq (s := s₀) h₀] at key
    rw [weightedAction_of_forall_eq (s := s₁) (c := -1) fun t ht ↦ by simp [h₁ t ht],
      weightedAction_of_forall_eq (s := s₀) (c := 0) fun t ht ↦ by simp [h₀ t ht]] at key'
    exact ⟨by simpa only [zero_mul, one_mul, zero_sub, eNorm_neg] using key,
      by simpa only [zero_mul, neg_one_mul, sub_zero, eNorm_neg] using key'⟩

/-- **The end energy is bounded by the boundary loops and the ω-energy.** For a holomorphic cylinder
over `[s₀, s₁]`, `E_λ ≤ ∫₀¹ |α(∂_t f(s₁, t))| dt + ∫₀¹ |α(∂_t f(s₀, t))| dt + C E_ω`. -/
theorem IsStableHamiltonian.endEnergy_le (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsDerivBound ω J C)
    (hu : IsHolomorphicCylinderOn I J a f (Icc s₀ s₁)) (hs : s₀ ≤ s₁) :
    α.endEnergy f (cylinderDeriv I a f) a (volume.restrict (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1)) ≤
      (∫⁻ t in Icc (0 : ℝ) 1,
        ‖α.val (f (s₁, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ f (s₁, t)) t‖ₑ) +
      (∫⁻ t in Icc (0 : ℝ) 1,
        ‖α.val (f (s₀, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ f (s₀, t)) t‖ₑ) +
        C * ω.omegaEnergy f (cylinderDeriv I a f)
          (volume.restrict (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1)) := by
  have hu' := hu.toIsContDiffCylinderOn
  rw [endEnergy_def]
  refine iSup₂_le fun φ hφ ↦ ?_
  obtain ⟨hΦ, hΦ', hΦ1⟩ := contDiff_primitive_of_mem_endEnergyTestFunctions hφ
  set Φ : ℝ → ℝ := fun r ↦ ∫ x in Iic r, φ x
  have hΦ1' (r : ℝ) : |Φ r| ≤ 1 := abs_le.2 ⟨by linarith [(hΦ1 r).1], (hΦ1 r).2⟩
  have hcpt : IsCompact (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hint₁ := (continuousOn_mul hu' (hΦ' ▸ hΦ.continuous_deriv_one)
    (continuousOn_endEnergyDensity_cylinderDeriv (α := α) hu')).integrableOn_compact
      (μ := volume) hcpt
  have hint₂ := (continuousOn_mul hu' hΦ.continuous (continuousOn_omegaEnergyDensity_cylinderDeriv
    (ω := mextDerivₗ I 1 α) hu')).integrableOn_compact (μ := volume) hcpt
  have hst := integral_deriv_mul_endEnergyDensity_add (α := α) hu' hs hΦ
  rw [hΦ', integral_add hint₁ hint₂, ← eq_sub_iff_add_eq] at hst
  rw [← ofReal_integral_eq_lintegral_ofReal hint₁
    ((ae_restrict_iff' measurableSet_annulus).2 (.of_forall fun z hz ↦
      mul_nonneg ((mem_endEnergyTestFunctions.1 hφ).2.1 _)
        (endEnergyDensity_nonneg_of_mem h hJ hu hz.1))), hst]
  refine (Real.ofReal_le_eNorm _).trans (eNorm_sub_le.trans (add_le_add
    (eNorm_sub_le.trans (add_le_add (eNorm_weightedAction_le hΦ1' _)
      (eNorm_weightedAction_le hΦ1' _))) ?_))
  exact (eNorm_integral_le_lintegral_eNorm _).trans
    (setLIntegral_eNorm_mul_le h hJ hC hu fun z ↦ hΦ1' _)

/-- **The ω-energy in the contact case is the difference of the actions.** For a holomorphic
cylinder over `[s₀, s₁]` in the symplectization of a contact form `α`, `E_{dα} = A(s₁) - A(s₀)`. -/
theorem IsContactForm.omegaEnergy_eq (hα : α.IsContactForm)
    (hJ : α.IsCylindricalComplexStructure (mextDerivₗ I 1 α) J)
    (hu : IsHolomorphicCylinderOn I J a f (Icc s₀ s₁)) (hs : s₀ ≤ s₁) :
    (mextDerivₗ I 1 α).omegaEnergy f (cylinderDeriv I a f)
        (volume.restrict (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1)) =
      ENNReal.ofReal (pathIntegral α.val (fun t ↦ f (s₁, t)) 0 1 -
        pathIntegral α.val (fun t ↦ f (s₀, t)) 0 1) := by
  have hu' := hu.toIsContDiffCylinderOn
  rw [← setIntegral_omegaEnergyDensity_mextDerivₗ hu' hs, omegaEnergy_def]
  refine (ofReal_integral_eq_lintegral_ofReal
    (((continuousOn_omegaEnergyDensity_cylinderDeriv hu').mono annulus_subset).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)) ((ae_restrict_iff' measurableSet_annulus).2
        (.of_forall fun z hz ↦ ?_))).symm
  exact omegaEnergyDensity_nonneg (hα.isStableHamiltonian.isContact _)
    (isCylindricalComplexStructure_def.1 hJ _) (hu.apply_imag z.1 hz.1 z.2)

/-- **In the contact case the action is nondecreasing** along a holomorphic cylinder. -/
theorem IsContactForm.monotoneOn_pathIntegral (hα : α.IsContactForm)
    (hJ : α.IsCylindricalComplexStructure (mextDerivₗ I 1 α) J) (hS : S.OrdConnected)
    (hu : IsHolomorphicCylinderOn I J a f S) :
    MonotoneOn (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) S := fun s hs s' hs' hss' ↦ by
  have hu' := hu.mono (hS.out hs hs')
  rw [← sub_nonneg, ← setIntegral_omegaEnergyDensity_mextDerivₗ hu'.toIsContDiffCylinderOn hss']
  exact setIntegral_nonneg measurableSet_annulus fun z hz ↦
    omegaEnergyDensity_nonneg (hα.isStableHamiltonian.isContact _)
      (isCylindricalComplexStructure_def.1 hJ _) (hu'.apply_imag z.1 hz.1 z.2)

/-! ### Half-cylinders -/

/-- **The action converges at a puncture of finite ω-energy.** For a holomorphic half-cylinder over
`[s₀, ∞)` with `E_ω < ∞`, the actions `∫₀¹ f(s, ·)^*α` converge as `s → ∞`. -/
theorem IsStableHamiltonian.exists_tendsto_pathIntegral (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsDerivBound ω J C)
    (hu : IsHolomorphicCylinderOn I J a f (Ici s₀))
    (hE : ω.omegaEnergy f (cylinderDeriv I a f) (volume.restrict (Ici s₀ ×ˢ Icc (0 : ℝ) 1)) ≠ ∞) :
    ∃ T : ℝ, Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atTop (𝓝 T) := by
  set A : ℝ → ℝ := fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1
  let b : ℝ → ℝ≥0∞ := fun s ↦ C * ω.omegaEnergy f (cylinderDeriv I a f)
    (volume.restrict ((Ici s₀ ∩ Ici s) ×ˢ Icc (0 : ℝ) 1))
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (tendsto_omegaEnergy_tail hE)
      (.inr (ENNReal.coe_ne_top (r := C)))
  have hle {N s s' : ℝ} (hN : N ≤ s) (hs : s₀ ≤ s) (hss' : s ≤ s') : edist (A s') (A s) ≤ b N := by
    rw [eDist_eq_eNorm_sub]
    refine (h.eNorm_pathIntegral_sub_le hJ hC (hu.mono fun r hr ↦ hs.trans hr.1) hss').trans ?_
    have hsub : Icc s s' ⊆ Ici s₀ ∩ Ici N := fun r hr ↦ ⟨hs.trans hr.1, hN.trans hr.1⟩
    have hμ := Measure.restrict_mono_set (volume : Measure (ℝ × ℝ))
      (prod_mono hsub (subset_refl (Icc (0 : ℝ) 1)))
    exact mul_le_mul_right (omegaEnergy_mono_measure hμ) _
  have hcauchy : CauchySeq fun s ↦ A (max s s₀) := by
    refine EMetric.cauchySeq_iff_le_tendsto_0.2 ⟨b, fun n m N hn hm ↦ ?_, hb⟩
    rcases le_total (max n s₀) (max m s₀) with hnm | hnm
    · rw [edist_comm]
      exact hle (hn.trans (le_max_left _ _)) (le_max_right _ _) hnm
    · exact hle (hm.trans (le_max_left _ _)) (le_max_right _ _) hnm
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨T, hT.congr' ?_⟩
  filter_upwards [eventually_ge_atTop s₀] with s hs
  rw [max_eq_left hs]

/-- **Action bounds at a puncture.** For a holomorphic half-cylinder over `[s₀, ∞)` with `a → ∞` or
`a → -∞` as `s → ∞`, uniformly in `t`, the action of the loop at every `s ≥ s₀` is at most
`E_λ + C E_ω` in absolute value. -/
theorem IsStableHamiltonian.eNorm_pathIntegral_le_of_tendsto (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsDerivBound ω J C)
    (hu : IsHolomorphicCylinderOn I J a f (Ici s₀))
    (ha : Tendsto a (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) atTop ∨
      Tendsto a (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) atBot) {s : ℝ} (hs : s₀ ≤ s) :
    ‖pathIntegral α.val (fun t ↦ f (s, t)) 0 1‖ₑ ≤
      α.endEnergy f (cylinderDeriv I a f) a (volume.restrict (Ici s₀ ×ˢ Icc (0 : ℝ) 1)) +
        C * ω.omegaEnergy f (cylinderDeriv I a f)
          (volume.restrict (Ici s₀ ×ˢ Icc (0 : ℝ) 1)) := by
  -- `a` is bounded on the loop `{s} × [0, 1]`.
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := fun t ↦ a (s, t)) fun t _ ↦ ((hu.contDiffAt s hs t).continuousAt.comp
      (Continuous.prodMk_right s).continuousAt).continuousWithinAt
  have hK' t (ht : t ∈ Icc (0 : ℝ) 1) : -K ≤ a (s, t) ∧ a (s, t) ≤ K := abs_le.1 (hK t ht)
  -- Hence the loops at `s` and at some `s₁ ≥ s` are separated by `a`.
  obtain ⟨s₁, hs₁, m, hsep⟩ : ∃ s₁, s ≤ s₁ ∧ ∃ m : ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, a (s, t) ≤ m ∧ m + 1 ≤ a (s₁, t)) ∨
        ∀ t ∈ Icc (0 : ℝ) 1, a (s₁, t) ≤ m ∧ m + 1 ≤ a (s, t) := by
    rcases ha with ha | ha
    · obtain ⟨s₁, h₁, h₂⟩ := (((eventually_prod_principal_iff.1
        (ha.eventually_ge_atTop (K + 1)))).and (eventually_ge_atTop s)).exists
      exact ⟨s₁, h₂, K, .inl fun t ht ↦ ⟨(hK' t ht).2, h₁ t ht⟩⟩
    · obtain ⟨s₁, h₁, h₂⟩ := (((eventually_prod_principal_iff.1
        (ha.eventually_le_atBot (-K - 1)))).and (eventually_ge_atTop s)).exists
      exact ⟨s₁, h₂, -K - 1, .inr fun t ht ↦ ⟨h₁ t ht, by linarith [(hK' t ht).1]⟩⟩
  refine (h.eNorm_pathIntegral_le hJ hC (hu.mono fun r hr ↦ hs.trans hr.1) hs₁ (lt_add_one m)
    hsep s (.inl rfl)).trans ?_
  have hsub : volume.restrict (Icc s s₁ ×ˢ Icc (0 : ℝ) 1) ≤
      volume.restrict (Ici s₀ ×ˢ Icc (0 : ℝ) 1) :=
    Measure.restrict_mono_set _ (prod_mono (fun r hr ↦ hs.trans hr.1) subset_rfl)
  gcongr

/-- **The asymptotic action is bounded by the energies.** For a holomorphic half-cylinder over
`[s₀, ∞)` with `a → ∞` or `a → -∞` as `s → ∞`, uniformly in `t`, a limit `T` of the actions of its
loops satisfies `|T| ≤ E_λ + C E_ω`. -/
theorem IsStableHamiltonian.eNorm_le_of_tendsto_pathIntegral (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsDerivBound ω J C)
    (hu : IsHolomorphicCylinderOn I J a f (Ici s₀))
    (ha : Tendsto a (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) atTop ∨
      Tendsto a (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) atBot) {T : ℝ}
    (hT : Tendsto (fun s ↦ pathIntegral α.val (fun t ↦ f (s, t)) 0 1) atTop (𝓝 T)) :
    ‖T‖ₑ ≤
      α.endEnergy f (cylinderDeriv I a f) a (volume.restrict (Ici s₀ ×ˢ Icc (0 : ℝ) 1)) +
        C * ω.omegaEnergy f (cylinderDeriv I a f)
          (volume.restrict (Ici s₀ ×ˢ Icc (0 : ℝ) 1)) :=
  le_of_tendsto hT.eNorm ((eventually_ge_atTop s₀).mono fun _ hs ↦
    h.eNorm_pathIntegral_le_of_tendsto hJ hC hu ha hs)

/-- **The end energy of a half-cylinder.** For a holomorphic half-cylinder over `[s₀, ∞)` with
`∫₀¹ |α(∂_t f(s, t))| dt ≤ K` for arbitrarily large `s`,
`E_λ ≤ K + ∫₀¹ |α(∂_t f(s₀, t))| dt + C E_ω`. In particular a half-cylinder of finite ω-energy whose
loops converge in `C¹` has finite end energy. -/
theorem IsStableHamiltonian.endEnergy_le_of_frequently (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsDerivBound ω J C)
    (hu : IsHolomorphicCylinderOn I J a f (Ici s₀)) {K : ℝ≥0∞}
    (hK : ∃ᶠ s in atTop, ∫⁻ t in Icc (0 : ℝ) 1,
      ‖α.val (f (s, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ f (s, t)) t‖ₑ ≤ K) :
    α.endEnergy f (cylinderDeriv I a f) a (volume.restrict (Ici s₀ ×ˢ Icc (0 : ℝ) 1)) ≤
      K + (∫⁻ t in Icc (0 : ℝ) 1,
        ‖α.val (f (s₀, t)) fun _ ↦ Manifold.curveVelocity I (fun t ↦ f (s₀, t)) t‖ₑ) +
        C * ω.omegaEnergy f (cylinderDeriv I a f)
          (volume.restrict (Ici s₀ ×ˢ Icc (0 : ℝ) 1)) := by
  rw [endEnergy_def]
  refine iSup₂_le fun φ hφ ↦ ?_
  have hmono : Monotone fun n : ℕ ↦ Icc s₀ (s₀ + n) ×ˢ Icc (0 : ℝ) 1 := fun n n' hn ↦
    prod_mono (Icc_subset_Icc_right (by gcongr)) subset_rfl
  have hunion : Ici s₀ ×ˢ Icc (0 : ℝ) 1 = ⋃ n : ℕ, Icc s₀ (s₀ + n) ×ˢ Icc (0 : ℝ) 1 := by
    rw [← iUnion_prod_const]
    congr 1
    ext s
    simp only [mem_Ici, mem_iUnion, mem_Icc]
    refine ⟨fun hs ↦ ?_, fun ⟨_, hs, _⟩ ↦ hs⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (s - s₀)
    exact ⟨n, hs, by linarith⟩
  rw [hunion, setLIntegral_iUnion_of_directed _ hmono.directed_le, ← hunion]
  refine iSup_le fun n ↦ ?_
  obtain ⟨s₁, h₁, h₂⟩ := (hK.and_eventually (eventually_ge_atTop (s₀ + n))).exists
  have hs₁ : s₀ ≤ s₁ := (le_add_of_nonneg_right n.cast_nonneg).trans h₂
  refine (lintegral_mono_set (prod_mono (Icc_subset_Icc_right h₂) subset_rfl)).trans ?_
  have hle := h.endEnergy_le hJ hC (hu.mono fun r hr ↦ hr.1 : IsHolomorphicCylinderOn I J a f
    (Icc s₀ s₁)) hs₁
  rw [endEnergy_def] at hle
  refine ((le_iSup₂_of_le φ hφ le_rfl).trans hle).trans ?_
  have hsub : volume.restrict (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1) ≤
      volume.restrict (Ici s₀ ×ˢ Icc (0 : ℝ) 1) :=
    Measure.restrict_mono_set _ (prod_mono (fun r hr ↦ hr.1) subset_rfl)
  gcongr

end SmoothForm

end TauCeti
