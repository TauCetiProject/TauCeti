/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Symplectization.ExtDerivBound
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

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
(`TauCeti.SmoothForm.IsExtDerivBound`); it is `1` in the contact case `ω = dα`, and exists whenever
`V` is compact and `J` is continuous.

Everything follows from Stokes' formula for the one-form `Φ(a) f^*α` on the cylinder, where `Φ` is
a function on `ℝ` (`TauCeti.SmoothForm.setIntegral_deriv_mul_endEnergyDensity_add`):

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
* if `a → ∞` or `a → -∞` at the puncture, then `|A(s)| ≤ E_λ + C E_ω` for every `s ≥ s₀`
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
    -- The left side is `(Φ'(a z) • da_z) v`, read through the identification
    -- `NormedSpace.fromTangentSpace z` of `ℝ × ℝ` with its tangent space, which is the identity.
    -- It is typed on the `TangentSpace` synonym of `ℝ × ℝ`, where `smul_apply` does not match, so
    -- `(c • L) v = c * L v` holds here by `rfl`.
    rfl
  rw [hv, hv]
  ring

/-! ### Stokes' formula with a weight -/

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
theorem setIntegral_deriv_mul_endEnergyDensity_add (h : IsContDiffCylinderOn I a f (Icc s₀ s₁))
    (hs : s₀ ≤ s₁) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) :
    ∫ z in Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1,
        (deriv Φ (a z) * α.endEnergyDensity f (cylinderDeriv I a f) z +
          Φ (a z) * (mextDerivₗ I 1 α).omegaEnergyDensity f (cylinderDeriv I a f) z) =
      α.weightedAction a f Φ s₁ - α.weightedAction a f Φ s₀ := by
  let χ : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun z ↦ Φ (a z) • TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val z
  have hχ : ∀ z ∈ Icc ((s₀, 0) : ℝ × ℝ) (s₁, 1), ContDiffAt ℝ 1 χ z := fun z hz ↦
    (hΦ.contDiffAt.comp z (h.contDiffAt z.1 ⟨hz.1.1, hz.2.1⟩ z.2)).smul
      ((α.isSmoothForm.of_le (m := 1) (by simp)).contDiffAt_mpullback
        (h.contMDiffAt z.1 ⟨hz.1.1, hz.2.1⟩ z.2))
  -- The values of `χ z` are `Φ (a z)` times those of `f^*α`, by definition of `χ` and of the
  -- scalar multiplication of alternating maps. The pullback is typed on the `TangentSpace` synonym
  -- of `ℝ × ℝ`, where `smul_apply` does not match, so this holds by `rfl`.
  have hχv (z : ℝ × ℝ) (v : Fin 1 → ℝ × ℝ) :
      χ z v = Φ (a z) * TauCeti.mpullback 𝓘(ℝ, ℝ × ℝ) I f α.val z v := rfl
  have hdiff (s : ℝ) (hs : s ∈ Icc s₀ s₁) (t : ℝ) :
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (s, t) :=
    (h.contMDiffAt s hs t).mdifferentiableAt two_ne_zero
  -- The vertical edges are the weighted actions.
  have hv (s : ℝ) (hs : s ∈ Icc s₀ s₁) :
      ∫ t in (0 : ℝ)..1, χ (s, t) (fun _ ↦ (0, 1)) = α.weightedAction a f Φ s := by
    rw [weightedAction_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hχv, apply_curveVelocity_comp (φ := α.val) (g := fun t ↦ (s, t)) (hdiff s hs t)
        (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id' t))]
  -- The horizontal edges agree by periodicity.
  have hh : ∫ s in s₀..s₁, χ (s, 1) (fun _ ↦ (1, 0)) = ∫ s in s₀..s₁, χ (s, 0) fun _ ↦ (1, 0) := by
    refine intervalIntegral.integral_congr_uIoo fun s hs' ↦ ?_
    rw [uIoo_of_le hs] at hs'
    have hsI := Ioo_subset_Icc_self hs'
    have key (y : ℝ) := apply_curveVelocity_comp (φ := α.val) (g := fun s ↦ (s, y)) (hdiff s hsI y)
      (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s y))
    have hloc : (fun s ↦ f (s, 1)) =ᶠ[𝓝 s] fun s ↦ f (s, 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs'] with r hr
      simpa using h.periodic_snd r (Ioo_subset_Icc_self hr) 0
    have ha : a (s, 1) = a (s, 0) := by simpa using h.periodic_fst s hsI 0
    have hφ := hloc.apply_curveVelocity_eq (φ := α.val)
    rw [key, key] at hφ
    rw [hχv, hχv, ha]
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
  have key := setIntegral_deriv_mul_endEnergyDensity_add (α := α) h hs (contDiff_const (c := 1))
  simpa [weightedAction_of_forall_eq (Φ := fun _ ↦ (1 : ℝ)) (c := 1) fun _ _ ↦ rfl] using key

variable {J : ∀ x : M, AlmostComplexStructure (ℝ × TangentSpace I x)} {C : ℝ≥0}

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

variable [FiniteDimensional ℝ E]

/-- The end-energy density of a holomorphic cylinder is nonnegative. -/
private theorem endEnergyDensity_nonneg_of_mem (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hu : IsHolomorphicCylinderOn I J a f S)
    {z : ℝ × ℝ} (hz : z.1 ∈ S) : 0 ≤ α.endEnergyDensity f (cylinderDeriv I a f) z :=
  endEnergyDensity_nonneg (h.isContact _) (isCylindricalComplexStructure_def.1 hJ _)
    (hu.apply_imag z.1 hz z.2)

/-- For a function `g` bounded by `1`, the integral of `|g f^*dα|` is at most `C E_ω`. -/
private theorem setLIntegral_eNorm_mul_le (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsExtDerivBound ω J C)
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
`|A(s₁) - A(s₀)| ≤ C E_ω`, where `A(s) = ∫₀¹ f(s, ·)^*α` and `C` is an exterior derivative
bound. -/
theorem IsStableHamiltonian.eNorm_pathIntegral_sub_le (h : α.IsStableHamiltonian ω)
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsExtDerivBound ω J C)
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
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsExtDerivBound ω J C)
    (hu : IsHolomorphicCylinderOn I J a f (Icc s₀ s₁)) (hs : s₀ ≤ s₁)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hΦ' : deriv Φ ∈ endEnergyTestFunctions)
    (hΦ1 : ∀ r, |Φ r| ≤ 1) :
    ‖α.weightedAction a f Φ s₁ - α.weightedAction a f Φ s₀‖ₑ ≤
      α.endEnergy f (cylinderDeriv I a f) a (volume.restrict (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1)) +
        C * ω.omegaEnergy f (cylinderDeriv I a f)
          (volume.restrict (Icc s₀ s₁ ×ˢ Icc (0 : ℝ) 1)) := by
  have hu' := hu.toIsContDiffCylinderOn
  rw [← setIntegral_deriv_mul_endEnergyDensity_add hu' hs hΦ]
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
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsExtDerivBound ω J C)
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
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsExtDerivBound ω J C)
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
  have hst := setIntegral_deriv_mul_endEnergyDensity_add (α := α) hu' hs hΦ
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
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsExtDerivBound ω J C)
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
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsExtDerivBound ω J C)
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
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsExtDerivBound ω J C)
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
    (hJ : α.IsCylindricalComplexStructure ω J) (hC : α.IsExtDerivBound ω J C)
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
