/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.ODE.Regularity
import TauCeti.Analysis.Sobolev.Cylinder.Slice.Basic

/-!
# The stationary cylinder operator at a nondegenerate orbit has dense range

Let `F` be a finite-dimensional complex inner product space, such as `ℂⁿ`, with its standard
complex structure `J₀ = i`, and let `S` be a loop of real-linear maps of `F` of period one, of
class `C¹`, infinitesimally symplectic for `ω₀ = Im ⟪·, ·⟫` and nondegenerate: the linear equation
`ζ' = S_t ζ` has no nonzero periodic solution. The stationary cylinder operator

`D ξ = ∂s ξ + J₀ (∂t ξ - S_t ξ)`

(`TauCeti.Floer.stationaryCylinderOperator` for the constant structure
`AlmostComplexStructure.ofComplexModule F`) is the linearized Floer operator along the stationary
cylinder over a nondegenerate orbit, written in a unitary trivialization. This file proves that
the image of the test sections under `D` has trivial annihilator in `Lᵠ` of the cylinder for every
`1 ≤ q ≤ ∞`: a section `η ∈ Lᵠ` with `∫ Re ⟪D ξ, η⟫ = 0` for every test section `ξ` vanishes
almost everywhere
(`TauCeti.Floer.ae_eq_zero_of_forall_integral_re_inner_stationaryCylinderOperator_eq_zero`). For
`q = 2` this says that the image is dense in `L²`; for the conjugate exponent `q` of `1 < p < ∞`,
by duality, that it is dense in `Lᵖ`. Together with the a priori estimates of
`TauCeti.Geometry.Symplectic.Floer.SpectralGap` and
`TauCeti.Analysis.Sobolev.Cylinder.LpEstimate`, which make `D` injective with closed range on the
Sobolev completions, this is the surjectivity half of the invertibility of `D` on `W^{1,2}` and on
`W^{1,p}`, `p > 2`, the invertible block of a stationary cylinder.

The proof uses the eigenbasis of the asymptotic operator `A = J₀ (d/dt - S_t)`
(`TauCeti.CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul`): eigenfunctions `e` of
class `H¹`, with real eigenvalues `λ ≠ 0`, forming a Hilbert basis of `H⁰ = L²(S¹, F)`. It does not
use any regularity theory for weak solutions of the adjoint equation.

* **Eigenmodes.** An eigenfunction solves `e' = S_t e - λ J₀ e`, so it is of class `C²` when `S`
  is `C¹`. On the product section `φ(s) e(t)`, `D` acts as the scalar operator
  `(φ' + λ φ) e`.
* **The weak equation of a mode.** Testing against these sections shows that the slice pairing
  `A(s) = ∫₀¹ Re ⟪e, η(s, ·)⟫` is a distributional solution of `A' = λ A`, so `A = c e^{λ s}` on
  every bounded interval, by the du Bois-Reymond lemma
  (`LocallyIntegrableOn.exists_ae_eq_exp_smul_Ioo_of_integral_deriv_add_mul_smul_eq_zero`, in the
  namespace `MeasureTheory`).
  The integrals of `|A|` over unit intervals are bounded by `‖e‖_∞ ‖η‖_{Lᵠ}`, since the windows
  `[n, n + 1] × [0, 1]` have measure one, while those of `e^{λ s}` are not, so `c = 0`.
* **All loops.** Since `A` is invertible from `H¹` onto `H⁰`, the eigenfunctions span a dense
  subspace of `H¹`. For a test function `φ`, the functional `ψ ↦ ∫ φ(s) ∫₀¹ Re ⟪ψ, η(s, ·)⟫` is
  continuous for the uniform norm, hence on `H¹`, and it vanishes on the eigenfunctions; so the
  slice pairing of `η` with every continuous loop vanishes almost everywhere
  (`TauCeti.CylinderSobolev.slice_re_inner_ae_eq_zero_of_dense_span`).
* **Slices.** By separability of the space of loops, for almost every `s` the slice pairing
  vanishes for all loops at once; testing against loops `g(t) v` with `g` supported in `(0, 1)`
  shows that the slice `η(s, ·)` vanishes, and Fubini's theorem gives `η = 0`
  (`TauCeti.CylinderSobolev.ae_eq_zero_of_forall_slice_re_inner_ae_eq_zero`).

## Main results

* `TauCeti.Floer.ae_eq_zero_of_forall_integral_re_inner_stationaryCylinderOperator_eq_zero`: a
  section in `Lᵠ`, `1 ≤ q ≤ ∞`, annihilating the image of the test sections under the stationary
  cylinder operator at a nondegenerate orbit vanishes.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the invertibility of `∂s + A` at a nondegenerate orbit via the
  spectral decomposition of `A`).
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc. 27
  (1995), 1–33.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff ENNReal

namespace TauCeti.Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

open CylinderSobolev
open StripSobolev (stripMeasure)

omit [FiniteDimensional ℂ F] in
/-- **The slice pairing with an eigenmode vanishes.** If `e` solves `e' = S_t e - λ J₀ e` with
`λ ≠ 0` and `η` annihilates the image of the test sections under `D`, then the slice pairing
`A(s) = ∫₀¹ Re ⟪e, η(s, ·)⟫` vanishes almost everywhere: on product sections `φ(s) e(t)` the
orthogonality says that `A` solves `A' = λ A` weakly, and `A` has uniformly bounded integrals
over unit intervals, since `η` does on the windows `[n, n + 1] × [0, 1]`. -/
private theorem slice_re_inner_ae_eq_zero_of_hasDerivAt {S : ℝ → F →L[ℝ] F}
    (hS₁ : ContDiff ℝ 1 S) {e : C(AddCircle (1 : ℝ), F)} {lam : ℝ} (hlam : lam ≠ 0)
    (he : ∀ y : ℝ, HasDerivAt (fun y : ℝ ↦ e y) (S y (e y) - lam • I • e y) y)
    {η : ℝ × ℝ → F} (hη : LocallyIntegrable η stripMeasure) {M : ℝ}
    (hM : ∀ a : ℝ, ∫ z in Icc a (a + 1) ×ˢ Icc (0 : ℝ) 1, ‖η z‖ ∂stripMeasure ≤ M)
    (h : ∀ ξ ∈ testSection F, ∫ z, (inner ℂ (stationaryCylinderOperator
      (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S ξ z) (η z)).re ∂stripMeasure = 0) :
    (fun s ↦ ∫ t in Icc (0 : ℝ) 1, (inner ℂ (e t) (η (s, t))).re) =ᵐ[volume] 0 := by
  -- `e` solves `e' = S_t e - λ J₀ e` for `J₀ = ofComplexModule F`, so it is of class `C²`.
  have heJ (y : ℝ) : HasDerivAt (fun y : ℝ ↦ e y)
      (S y (e y) - lam • AlmostComplexStructure.ofComplexModule F (e y)) y := by
    simpa only [AlmostComplexStructure.ofComplexModule_apply] using he y
  have he2 : ContDiff ℝ 2 fun t : ℝ ↦ e t :=
    contDiff_succ_of_hasDerivAt_clm_apply (n := 1)
      (A := fun y ↦ S y - lam • (I • ContinuousLinearMap.id ℝ F)) (hS₁.sub contDiff_const)
      fun y ↦ by simpa using he y
  have hbd (t : ℝ) : ‖e t‖ ≤ ‖e‖ := e.norm_coe_le_norm _
  have he' : Continuous fun t : ℝ ↦ e t := e.continuous.comp (AddCircle.continuous_mk' 1)
  refine (locallyIntegrable_slice_re_inner hη e).ae_eq_zero_of_integral_deriv_add_mul_smul_eq_zero
    hlam (M := ‖e‖ * M)
    (fun a ↦ by
      simpa [Real.norm_eq_abs] using (integral_abs_slice_re_inner_le hη he' hbd a (a + 1)).trans
        (mul_le_mul_of_nonneg_left (hM a) (norm_nonneg e)))
    fun φ hφ hφc ↦ ?_
  -- Test the orthogonality against the product section `φ(s) e(t)`.
  obtain ⟨R, -, hR⟩ := hφc.exists_pos_le_norm
  have hξ : (fun z : ℝ × ℝ ↦ φ z.1 • e z.2) ∈ testSection F := by
    refine mem_testSection_iff.2 ⟨((hφ.of_le (by simp)).comp contDiff_fst).smul
      (he2.comp contDiff_snd), fun s t ↦ ?_, R,
      fun s t hs ↦ ?_⟩
    · simp only [AddCircle.coe_add_period]
    · simp [hR s (by rwa [Real.norm_eq_abs])]
  have h0 := h _ hξ
  simp_rw [stationaryCylinderOperator_smul_of_hasDerivAt heJ (hφ.differentiable (by simp))] at h0
  simp_rw [smul_eq_mul]
  rw [← integral_re_inner_smul_eq_integral_mul_slice hη (φ := fun s ↦ deriv φ s + lam * φ s)
    ((hφ.continuous_deriv (by simp)).add (continuous_const.mul hφ.continuous))
    (hφc.deriv.add (hφc.smul_left (f := fun _ ↦ lam))) he']
  exact h0

/-- **The stationary cylinder operator at a nondegenerate orbit has dense range.** Let `S` be a
loop of real-linear maps of `F`, of class `C¹` and infinitesimally symplectic for
`ω₀ = Im ⟪·, ·⟫`, such that `ζ' = S_t ζ` has no nonzero periodic solution, and let `1 ≤ q ≤ ∞`.
If a section `η ∈ Lᵠ` of the cylinder annihilates `D ξ = ∂s ξ + J₀ (∂t ξ - S_t ξ)` for every
test section `ξ`, in the sense that `∫ Re ⟪D ξ, η⟫ = 0`, where `J₀ = i`, then `η = 0` almost
everywhere. -/
theorem ae_eq_zero_of_forall_integral_re_inner_stationaryCylinderOperator_eq_zero
    {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS₁ : ContDiff ℝ 1 fun t : ℝ ↦ S t)
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hnd : ∀ ζ : C(AddCircle (1 : ℝ), F),
      (∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ ζ y) (S x (ζ x)) x) → ζ = 0)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {η : ℝ × ℝ → F} (hη : MemLp η q stripMeasure)
    (h : ∀ ξ ∈ testSection F, ∫ z, (inner ℂ (stationaryCylinderOperator
      (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t ↦ S t) ξ z) (η z)).re
        ∂stripMeasure = 0) :
    η =ᵐ[stripMeasure] 0 := by
  have hL := (CircleSobolev.isInvertible_loopOperator_iff 1 S).2 hnd
  -- The eigenfunctions `a i` of the asymptotic operator, with eigenvalues `λ i ≠ 0`, and the
  -- Hilbert basis `b i` of `H⁰` they form.
  obtain ⟨ι, b, a, lam, c, hc, hab⟩ :=
    CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul 1 S hS hL
  have hlam (i : ι) : lam i ≠ 0 := fun h0 ↦ by
    have := (hab i).2.1
    rw [h0, abs_zero] at this
    linarith
  -- They span a dense subspace of `H¹`: the inverse `x ↦ L_S⁻¹ (-i x)` of `A` is a
  -- homeomorphism `H⁰ → H¹`, and it sends `b i` to `(λ i)⁻¹ a i`.
  obtain ⟨E, hE⟩ := hL
  set N : CircleSobolev 0 F ≃L[ℝ] CircleSobolev 0 F := .ofContinuousLinearMap
    ((-I) • ContinuousLinearMap.id ℝ (CircleSobolev 0 F))
    (I • ContinuousLinearMap.id ℝ (CircleSobolev 0 F)) (by ext x; simp [smul_smul])
    (by ext x; simp [smul_smul])
  set G : CircleSobolev 0 F ≃L[ℝ] CircleSobolev 1 F := N.trans E.symm
  have hG (i : ι) : G (b i) = (lam i)⁻¹ • a i := by
    have h2 : E (a i) = (-I) • (lam i • b i) := by
      rw [← (hab i).2.2, smul_smul, ← ContinuousLinearEquiv.coe_coe, hE]
      simp
    rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_eq, map_smul, h2,
      smul_comm (lam i)⁻¹ (-I), inv_smul_smul₀ (hlam i)]
    simp [N]
  have ha : Dense (Submodule.span ℝ (Set.range a) : Set (CircleSobolev 1 F)) := by
    refine (G.surjective.denseRange.dense_image G.continuous
      (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span)).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    refine (Submodule.map_span_le (G : CircleSobolev 0 F →ₗ[ℝ] CircleSobolev 1 F) _ _).2 ?_
      ⟨x, hx, rfl⟩
    rintro _ ⟨i, rfl⟩
    simpa [hG] using Submodule.smul_mem _ (lam i)⁻¹
      (Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := a) i))
  have hηl := hη.locallyIntegrable hq
  refine ae_eq_zero_of_forall_slice_re_inner_ae_eq_zero hηl
    (slice_re_inner_ae_eq_zero_of_dense_span hηl a ha fun i ↦ ?_)
  exact slice_re_inner_ae_eq_zero_of_hasDerivAt hS₁ (hlam i)
    ((CircleSobolev.I_smul_loopOperator_eq_smul_iff 1 S (a i) (lam i)).1
      (by rw [(hab i).2.2, (hab i).1])) hηl
    (StripSobolev.setIntegral_norm_Icc_prod_Icc_le_toReal_eLpNorm hq hη) h

end TauCeti.Floer
