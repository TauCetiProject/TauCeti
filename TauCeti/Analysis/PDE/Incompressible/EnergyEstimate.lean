/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PDE.Incompressible.Convective.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.KatoPonce
import TauCeti.Analysis.Sobolev.BesselPotential.LineDeriv
import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# The `Hˢ` energy estimate for transport by a solenoidal field

Let `u` be a bounded Lipschitz solenoidal velocity field on a finite-dimensional real inner product
space `E`, and let `v` be a field with values in a complex Hilbert space `H` whose derivative `∇v`
is bounded. The transport term `(u · ∇) v` loses one derivative, but its `Hˢ` pairing with `v` does
not: for every `s > 0` there is a constant `C`, depending only on `E`, `H` and `s`, with

`|Re ⟪(u · ∇) v, v⟫_{Hˢ}| ≤ C (‖∇u‖_∞ ‖v‖_{Hˢ} + ‖u‖_{Hˢ} ‖∇v‖_∞) ‖v‖_{Hˢ}`

whenever `v ∈ H^{s+1}`, so that the left-hand side is defined
(`TauCeti.exists_toDistr_eq_and_abs_re_inner_le`). The right-hand side involves only `s`
derivatives of `u` and `v`. For `v = u`, this is the static form of the energy estimate
`d/dt ‖u‖_{Hˢ} ≤ C ‖∇u‖_∞ ‖u‖_{Hˢ}` of the Euler and Navier–Stokes equations, whose pressure term
drops out of the `Hˢ` pairing with a solenoidal field and whose viscous term is dissipative. Used
with a bound for `‖∇u‖_∞`, such as the Sobolev embedding for `s > d / 2 + 1` or the logarithmic
estimate of Beale, Kato and Majda, it controls the growth of `‖u‖_{Hˢ}`.

## Main statements

* `TauCeti.exists_toDistr_eq_and_abs_re_inner_le`: the estimate for transport of `v` by `u`.
* `TauCeti.exists_toDistr_eq_and_abs_re_inner_self_le`: the case `v = u` for a real
  divergence-free `C¹` field, `|Re ⟪(u · ∇) u, u⟫_{Hˢ}| ≤ C ‖∇u‖_∞ ‖u‖²_{Hˢ}`.

## The argument

With `J^s` the Bessel potential and `(bᵢ)` an orthonormal basis of `E`, write
`(u · ∇) v = ∑ᵢ uᵢ ∂ᵢ v` with `uᵢ = ⟪bᵢ, u⟫`. The Kato–Ponce commutator estimate
`TemperedDistribution.exists_besselPotential_smul_eq_and_norm_sub_smul_le` bounds

`‖J^s (uᵢ ∂ᵢ v) - uᵢ J^s ∂ᵢ v‖₂ ≤ C (‖∇u‖_∞ ‖J^{s-1} ∂ᵢ v‖₂ + ‖J^s uᵢ‖₂ ‖∂ᵢ v‖_∞)`,

and `‖J^{s-1} ∂ᵢ v‖₂ ≤ 2π ‖v‖_{Hˢ}`. The remaining term is `Re ⟪(u · ∇) J^s v, J^s v⟫_{L²}`,
which vanishes because `u` is solenoidal and `J^s v ∈ H¹`
(`TauCeti.IsSolenoidalOn.integral_inner_apply_self_eq_zero_of_memLp_top`).

## References

* T. Kato and G. Ponce, *Commutator estimates and the Euler and Navier–Stokes equations*, Comm.
  Pure Appl. Math. **41** (1988), 891–907.
* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Section 3.2.
* J. Bedrossian and V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, American Mathematical Society, 2022, Chapter 2.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution BesselPotentialSpace
open scoped ENNReal NNReal BesselPotentialSpace LineDeriv Real InnerProductSpace SchwartzMap

variable {E H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

namespace TauCeti

/-- The transport term of a bounded solenoidal field drops out of the `L²` energy. Let `u ∈ L^∞`
be solenoidal, with components `fᵢ = ⟪bᵢ, u⟫` in an orthonormal basis `(bᵢ)`, and let `Z ∈ L²`
have weak derivatives `Gᵢ ∈ L²` along `bᵢ`. Then `Re ⟪∑ᵢ fᵢ Gᵢ, Z⟫ = 0`. -/
private theorem re_inner_sum_smul_eq_zero {u : E → E} (hu : MemLp u ∞ volume)
    (hdiv : IsSolenoidalOn volume ⊤ u) (b : OrthonormalBasis ι ℝ E)
    {Z : Lp H 2 (volume : Measure E)}
    {G : ι → Lp H 2 (volume : Measure E)} (hG : ∀ i, HasWeakLineDerivOn volume ⊤ Z (G i) (b i))
    {f : ι → Lp ℂ ∞ (volume : Measure E)}
    (hf : ∀ i, f i =ᵐ[volume] fun x ↦ ((⟪b i, u x⟫_ℝ : ℝ) : ℂ)) :
    (⟪∑ i, (f i • G i : Lp H 2 (volume : Measure E)), Z⟫_ℂ).re = 0 := by
  classical
  -- The weak derivative of `Z`, assembled from its derivatives along the basis.
  let L (i : ι) : H →L[ℝ] E →L[ℝ] H := ContinuousLinearMap.smulRightL ℝ ℝ ℝ E H (innerSL ℝ (b i))
  let D : E → E →L[ℝ] H := fun x ↦ ∑ i, L i (G i x)
  have hDb (x : E) (i : ι) : D x (b i) = G i x := by
    simp [D, L, b.inner_eq_ite]
  have hD : HasWeakFDerivOn volume ⊤ Z D :=
    b.toBasis.hasWeakFDerivOn_of_forall
      (((Lp.memLp Z).locallyIntegrable one_le_two).locallyIntegrableOn _)
      fun i ↦ by simpa only [OrthonormalBasis.coe_toBasis, hDb] using hG i
  have hD2 : MemLp D 2 volume := by
    refine memLp_finsetSum Finset.univ (f := fun i x ↦ L i (G i x)) fun i _ ↦ ?_
    exact (L i).comp_memLp (G i)
  -- `H` is a real inner product space, with real inner product `Re ⟪·, ·⟫_ℂ`.
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have h0 := hdiv.integral_inner_apply_self_eq_zero_of_memLp_top hD hu (Lp.memLp Z) hD2
  rw [L2.inner_def, ← h0, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ (f i • G i : Lp H 2 volume),
    ae_all_iff.2 fun i ↦ Lp.coeFn_lpSMul (r := 2) (f i) (G i), ae_all_iff.2 hf]
    with x hsum hsmul hfx
  simp only [hsum, Finset.sum_apply, hsmul, hfx, Pi.smul_apply', D, L,
    sum_apply, ContinuousLinearMap.smulRightL_apply_apply, Complex.coe_smul]
  -- The real inner product of `InnerProductSpace.complexToReal` is `Re ⟪·, ·⟫_ℂ` by definition.
  exact (real_inner_eq_re_inner ℂ _ _).symm

/-- A component `⟪e, u⟫` of a bounded real field `u` whose complexification lies in `Hˢ`, along a
unit vector `e`, is an `L^∞` function whose Bessel potential `J^s` is an `L²` function of norm at
most `‖u‖_{Hˢ}`. -/
private theorem exists_ae_eq_inner_and_besselPotential_eq {s : ℝ} {u : E → E}
    (hu : MemLp u ∞ volume) {U : H^{s}(E, WithLp 2 (Complexification E))}
    (hU : U.toDistr = ((WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp
      (hu.toLp u) : Lp (WithLp 2 (Complexification E)) ∞ volume)) {e : E} (he : ‖e‖ = 1) :
    ∃ f : Lp ℂ ∞ (volume : Measure E), f =ᵐ[volume] (fun x ↦ ((⟪e, u x⟫_ℝ : ℝ) : ℂ)) ∧
      ∃ fs : Lp ℂ 2 (volume : Measure E), besselPotential E ℂ s (f : 𝓢'(E, ℂ)) = fs ∧
        ‖fs‖ ≤ ‖U‖ := by
  let κ : E →L[ℝ] WithLp 2 (Complexification E) :=
    (WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap
  let c : WithLp 2 (Complexification E) →L[ℂ] ℂ := innerSL ℂ (κ e)
  have hc : ‖c‖ = 1 := by
    simp [c, κ, he]
  refine ⟨c.compLp (κ.compLp (hu.toLp u)), ?_, (postcomp E s 2 c U).toLp, ?_, ?_⟩
  · filter_upwards [c.coeFn_compLp (κ.compLp (hu.toLp u)), κ.coeFn_compLp (hu.toLp u),
      hu.coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    exact WithLp.inner_complexificationOfRealₗᵢ e (u x)
  · rw [← bessel_toDistr_eq_toLp]
    congr 1
    ext φ
    rw [toDistr_postcomp_apply, hU, Lp.toTemperedDistribution_compLp_apply]
  · rw [norm_toLp_eq]
    refine ((postcomp E s 2 c).le_opNorm U).trans ?_
    calc ‖postcomp E s 2 c‖ * ‖U‖ ≤ ‖c‖ * ‖U‖ := by gcongr; exact norm_postcomp_le c
      _ = ‖U‖ := by rw [hc, one_mul]

/-- The component `x ↦ V x e` of a bounded weak derivative `V` of `v ∈ L²`, along a unit vector
`e`, is an `L^∞` function, the distributional derivative of `v` along `e`. -/
private theorem exists_ae_eq_apply_and_lineDerivOp_eq {v : E → H} {V : E → E →L[ℝ] H} {L : ℝ≥0}
    (hv : MemLp v 2 volume) (hV : HasWeakFDerivOn volume ⊤ v V) (hL : ∀ᵐ x, ‖V x‖ ≤ L) {e : E}
    (he : ‖e‖ = 1) :
    ∃ g : Lp H ∞ (volume : Measure E), g =ᵐ[volume] (fun x ↦ V x e) ∧ ‖g‖ ≤ L ∧
      ∂_{e} ((hv.toLp v : Lp H 2 (volume : Measure E)) : 𝓢'(E, H)) = g := by
  have hVm : AEStronglyMeasurable V volume := by
    simpa using hV.locallyIntegrableOn_deriv.aestronglyMeasurable
  have hbound : ∀ᵐ x, ‖V x e‖ ≤ L := hL.mono fun x hx ↦
    ((V x).le_opNorm e).trans (by rw [he, mul_one]; exact hx)
  have hVe : MemLp (fun x ↦ V x e) ∞ volume :=
    memLp_top_of_bound ((ContinuousLinearMap.apply ℝ H e).continuous.comp_aestronglyMeasurable hVm)
      L hbound
  refine ⟨hVe.toLp _, hVe.coeFn_toLp, Lp.norm_le_of_ae_bound_top L.coe_nonneg ?_, ?_⟩
  · filter_upwards [hVe.coeFn_toLp, hbound] with x h₁ h₂
    rwa [h₁]
  · exact HasWeakLineDerivOn.lineDerivOp_toTemperedDistribution_eq
      (((hV.hasWeakLineDerivOn e).congr_ae (ae_restrict_of_ae hv.coeFn_toLp.symm)).congr_ae_deriv
        (ae_restrict_of_ae hVe.coeFn_toLp.symm))

/-- The bound for the transport terms. In the setting of `re_inner_sum_smul_eq_zero`, if each
`wᵢ ∈ L²` is within `c` of `fᵢ Gᵢ`, then `|Re ⟪∑ᵢ wᵢ, Z⟫| ≤ n c ‖Z‖`, where `n` is the number of
basis vectors. -/
private theorem abs_re_inner_sum_le {u : E → E} (hu : MemLp u ∞ volume)
    (hdiv : IsSolenoidalOn volume ⊤ u) (b : OrthonormalBasis ι ℝ E)
    {Z : Lp H 2 (volume : Measure E)} {G : ι → Lp H 2 (volume : Measure E)}
    (hG : ∀ i, HasWeakLineDerivOn volume ⊤ Z (G i) (b i)) {f : ι → Lp ℂ ∞ (volume : Measure E)}
    (hf : ∀ i, f i =ᵐ[volume] fun x ↦ ((⟪b i, u x⟫_ℝ : ℝ) : ℂ))
    {w : ι → Lp H 2 (volume : Measure E)} {c : ℝ} (hw : ∀ i, ‖w i - f i • G i‖ ≤ c) :
    |(⟪∑ i, w i, Z⟫_ℂ).re| ≤ Fintype.card ι * c * ‖Z‖ := by
  have hsplit : ∑ i, w i = ∑ i, (w i - f i • G i) + ∑ i, (f i • G i : Lp H 2 volume) := by
    rw [← Finset.sum_add_distrib]
    simp
  rw [hsplit, inner_add_left, Complex.add_re, re_inner_sum_smul_eq_zero hu hdiv b hG hf, add_zero]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hw i).trans_eq ?_)
  simp

/-- The Kato–Ponce commutator estimate for one summand `uₑ ∂ₑ v` of the transport term, along a
unit vector `e`, where `uₑ = ⟪e, u⟫`: with `fₑ` and `gₑ` the `L^∞` functions `uₑ` and `∂ₑ v`, the
Bessel potential `J^s (fₑ gₑ)` is an `L²` function `w` with
`‖w - fₑ J^s ∂ₑ v‖₂ ≤ C (2π K ‖v‖_{Hˢ} + ‖u‖_{Hˢ} L)`. -/
private theorem exists_besselPotential_smul_eq_and_norm_sub_le {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → E} {v : E → H} {V : E → E →L[ℝ] H} {K L : ℝ≥0}
      (hu : MemLp u ∞ volume) (hv : MemLp v 2 volume)
      {U : H^{s}(E, WithLp 2 (Complexification E))} {W : H^{s}(E, H)}
      (hmem : MemSobolev (s + 1) 2 W.toDistr) {e : E},
      LipschitzWith K u → HasWeakFDerivOn volume ⊤ v V → (∀ᵐ x, ‖V x‖ ≤ L) →
      U.toDistr = ((WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp
        (hu.toLp u) : Lp (WithLp 2 (Complexification E)) ∞ volume) →
      W.toDistr = (hv.toLp v : Lp H 2 (volume : Measure E)) → ‖e‖ = 1 →
      ∃ f : Lp ℂ ∞ (volume : Measure E), f =ᵐ[volume] (fun x ↦ ((⟪e, u x⟫_ℝ : ℝ) : ℂ)) ∧
      ∃ g : Lp H ∞ (volume : Measure E), g =ᵐ[volume] (fun x ↦ V x e) ∧
      ∃ w : Lp H 2 (volume : Measure E),
        besselPotential E H s ((f • g : Lp H ∞ (volume : Measure E)) : 𝓢'(E, H)) = w ∧
        ‖w - f • (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top e
          hmem.toBesselPotentialSpace).toLp‖ ≤ C * (2 * π * K * ‖W‖ + ‖U‖ * L) := by
  obtain ⟨C, hC, hKP⟩ := exists_besselPotential_smul_eq_and_norm_sub_smul_le (E := E) (H := H) hs
  refine ⟨C, hC, fun {u v V K L} hu hv {U W} hmem {e} hK hV hL hU hW he ↦ ?_⟩
  -- `W'` is `W` regarded in `H^{(s-1)+1}`.
  let W' : H^{(s - 1) + 1}(E, H) := W.copy _ (by ring)
  obtain ⟨f, hf, fs, hfs, hfsn⟩ := exists_ae_eq_inner_and_besselPotential_eq hu hU he
  obtain ⟨g, hg, hgn, hgd⟩ := exists_ae_eq_apply_and_lineDerivOp_eq hv hV hL he
  have hgs : besselPotential E H s (g : 𝓢'(E, H)) =
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top e
        hmem.toBesselPotentialSpace).toLp := by
    rw [← bessel_toDistr_eq_toLp, toDistr_lineDerivCLM, ← hgd,
      MemSobolev.toBesselPotentialSpace_toDistr, hW]
  have hgs' : besselPotential E H (s - 1) (g : 𝓢'(E, H)) =
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top e W').toLp := by
    rw [← bessel_toDistr_eq_toLp, toDistr_lineDerivCLM, ← hgd, toDistr_copy _ (by ring), hW]
  have ha : LipschitzWith K (fun x ↦ ((⟪e, u x⟫_ℝ : ℝ) : ℂ)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← inner_sub_right]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [he, one_mul, ← dist_eq_norm]
      exact hK.dist_le_mul x y
  obtain ⟨w, hw, hwn⟩ := hKP ha hf hfs hgs hgs'
  refine ⟨f, hf, g, hg, w, hw, (hwn.trans (mul_le_mul_of_nonneg_left ?_ hC))⟩
  -- `‖J^{s-1} ∂ₑ v‖₂ ≤ 2π ‖v‖_{Hˢ}`.
  have hW' : ‖(lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top e W').toLp‖ ≤
      2 * π * ‖W‖ := by
    rw [norm_toLp_eq]
    refine (norm_lineDerivCLM_apply_le e W').trans_eq ?_
    rw [he, mul_one, ← norm_toLp_eq W', toLp_copy _ (by ring), norm_toLp_eq]
  have := mul_le_mul_of_nonneg_left hW' K.coe_nonneg
  have := mul_le_mul hfsn hgn (norm_nonneg _) (norm_nonneg _)
  linarith

omit [CompleteSpace H] in
/-- If `N = V (u)` almost everywhere, and `fᵢ = ⟪bᵢ, u⟫` and `gᵢ = V (bᵢ)` for an orthonormal basis
`(bᵢ)`, then `N = ∑ᵢ fᵢ gᵢ`. -/
private theorem eq_sum_smul {u : E → E} {V : E → E →L[ℝ] H} (b : OrthonormalBasis ι ℝ E)
    {N : Lp H ∞ (volume : Measure E)} (hN : N =ᵐ[volume] (fun x ↦ V x (u x)))
    {f : ι → Lp ℂ ∞ (volume : Measure E)}
    (hf : ∀ i, f i =ᵐ[volume] fun x ↦ ((⟪b i, u x⟫_ℝ : ℝ) : ℂ))
    {g : ι → Lp H ∞ (volume : Measure E)} (hg : ∀ i, g i =ᵐ[volume] fun x ↦ V x (b i)) :
    N = ∑ i, (f i • g i : Lp H ∞ (volume : Measure E)) := by
  refine Lp.ext ?_
  filter_upwards [hN, Lp.coeFn_finsetSum Finset.univ fun i ↦ (f i • g i : Lp H ∞ volume),
    ae_all_iff.2 fun i ↦ Lp.coeFn_lpSMul (r := ∞) (f i) (g i), ae_all_iff.2 hf,
    ae_all_iff.2 hg] with x hNx hsum hsmul hfx hgx
  rw [hNx, hsum, Finset.sum_apply]
  simp only [hsmul, Pi.smul_apply', hfx, hgx, Complex.coe_smul]
  conv_lhs => rw [← b.sum_repr' (u x)]
  simp only [map_sum, map_smul]

/-- **The `Hˢ` energy estimate for transport by a solenoidal field.** Let `s > 0`. There is a
constant `C ≥ 0`, depending only on `E`, `H` and `s`, with the following property. Let `u : E → E`
be a bounded, `K`-Lipschitz, solenoidal field whose complexification is `U ∈ Hˢ`, and let
`v ∈ L²(E; H)` have a weak derivative `V` with `‖V‖ ≤ L` almost everywhere, such that `v` is
`W ∈ Hˢ` and lies in `H^{s+1}`. Then the transport term `N = (u · ∇) v = V (u)` lies in `Hˢ`, and

`|Re ⟪N, W⟫_{Hˢ}| ≤ C (K ‖W‖_{Hˢ} + ‖U‖_{Hˢ} L) ‖W‖_{Hˢ}`.

The Lipschitz constant `K` plays the role of `‖∇u‖_∞`. -/
theorem exists_toDistr_eq_and_abs_re_inner_le {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → E} {v : E → H} {V : E → E →L[ℝ] H} {K L : ℝ≥0}
      (hu : MemLp u ∞ volume) (hv : MemLp v 2 volume)
      {U : H^{s}(E, WithLp 2 (Complexification E))} {W : H^{s}(E, H)}
      {N : Lp H ∞ (volume : Measure E)},
      LipschitzWith K u → IsSolenoidalOn volume ⊤ u → HasWeakFDerivOn volume ⊤ v V →
      (∀ᵐ x, ‖V x‖ ≤ L) → N =ᵐ[volume] (fun x ↦ V x (u x)) →
      U.toDistr = ((WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp
        (hu.toLp u) : Lp (WithLp 2 (Complexification E)) ∞ volume) →
      W.toDistr = (hv.toLp v : Lp H 2 (volume : Measure E)) → MemSobolev (s + 1) 2 W.toDistr →
      ∃ w : H^{s}(E, H), w.toDistr = N ∧
        |(⟪w, W⟫_ℂ).re| ≤ C * (K * ‖W‖ + ‖U‖ * L) * ‖W‖ := by
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨C₀, hC₀, hC⟩ := exists_besselPotential_smul_eq_and_norm_sub_le (E := E) (H := H) hs
  refine ⟨Module.finrank ℝ E * C₀ * (2 * π + 1), by positivity,
    fun {u v V K L} hu hv {U W N} hK hdiv hV hL hN hU hW hmem ↦ ?_⟩
  -- Bound each summand `uᵢ ∂ᵢ v` of the transport term by the Kato–Ponce commutator estimate.
  choose f hf g hg w hw hwn using fun i ↦ hC hu hv hmem hK hV hL hU hW (b.norm_eq_one i)
  refine ⟨⟨(N : 𝓢'(E, H)), ∑ i, w i, ?_⟩, rfl, ?_⟩
  · rw [eq_sum_smul b hN hf hg, Lp.toTemperedDistribution_sum, map_sum,
      Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hw i
  -- The derivatives of `J^s v` are `J^s ∂ᵢ v`, as `v ∈ H^{s+1}`.
  have hZ (i) : HasWeakLineDerivOn volume ⊤ W.toLp
      (lineDerivCLM ENNReal.one_lt_two ENNReal.ofNat_ne_top (b i)
        hmem.toBesselPotentialSpace).toLp (b i) := by
    have hW₁ : inclusion (r := s) (by linarith) hmem.toBesselPotentialSpace = W :=
      ext (by simp)
    simpa [hW₁] using hasWeakLineDerivOn_toLp_inclusion ENNReal.one_lt_two
      ENNReal.ofNat_ne_top (b i) hmem.toBesselPotentialSpace
  rw [← inner_toLp_toLp]
  refine (abs_re_inner_sum_le hu hdiv b hZ hf hwn).trans ?_
  rw [Fintype.card_fin, norm_toLp_eq]
  have hK₀ : 0 ≤ (K : ℝ) * ‖W‖ := by positivity
  have hL₀ : 0 ≤ ‖U‖ * (L : ℝ) := by positivity
  have : 2 * π * K * ‖W‖ + ‖U‖ * L ≤ (2 * π + 1) * (K * ‖W‖ + ‖U‖ * L) := by
    nlinarith [Real.pi_pos]
  calc Module.finrank ℝ E * (C₀ * (2 * π * K * ‖W‖ + ‖U‖ * L)) * ‖W‖
      ≤ Module.finrank ℝ E * (C₀ * ((2 * π + 1) * (K * ‖W‖ + ‖U‖ * L))) * ‖W‖ := by gcongr
    _ = Module.finrank ℝ E * C₀ * (2 * π + 1) * (K * ‖W‖ + ‖U‖ * L) * ‖W‖ := by ring

/-- **The `Hˢ` energy estimate for the convective term.** Let `s > 0`. There is a constant
`C ≥ 0`, depending only on `E` and `s`, such that every bounded, divergence-free `C¹` field
`u ∈ L²(E; E)` with `‖∇u‖ ≤ K` everywhere, whose complexification is `W ∈ Hˢ` and lies in
`H^{s+1}`, has convective term `N = (u · ∇) u ∈ Hˢ` with

`|Re ⟪N, W⟫_{Hˢ}| ≤ C K ‖W‖²_{Hˢ}`.

This is `TauCeti.exists_toDistr_eq_and_abs_re_inner_le` for `v = u`. -/
theorem exists_toDistr_eq_and_abs_re_inner_self_le {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → E} {K : ℝ≥0} (hu₂ : MemLp u 2 volume)
      {W : H^{s}(E, WithLp 2 (Complexification E))}
      {N : Lp (WithLp 2 (Complexification E)) ∞ (volume : Measure E)},
      ContDiff ℝ 1 u → (∀ x, ‖fderiv ℝ u x‖ ≤ K) →
      (∀ x, LinearMap.trace ℝ E (fderiv ℝ u x) = 0) → MemLp u ∞ volume →
      N =ᵐ[volume] (fun x ↦ WithLp.complexificationOfRealₗᵢ E (fderiv ℝ u x (u x))) →
      W.toDistr = ((WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap.compLp
        (hu₂.toLp u) : Lp (WithLp 2 (Complexification E)) 2 volume) →
      MemSobolev (s + 1) 2 W.toDistr →
      ∃ w : H^{s}(E, WithLp 2 (Complexification E)), w.toDistr = N ∧
        |(⟪w, W⟫_ℂ).re| ≤ C * K * ‖W‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ :=
    exists_toDistr_eq_and_abs_re_inner_le (E := E) (H := WithLp 2 (Complexification E)) hs
  refine ⟨2 * C, by positivity, fun {u K} hu₂ {W N} hu hK hdiv hui hN hW hmem ↦ ?_⟩
  let κ : E →L[ℝ] WithLp 2 (Complexification E) :=
    (WithLp.complexificationOfRealₗᵢ E).toContinuousLinearMap
  have hv : MemLp (fun x ↦ κ (u x)) 2 volume := κ.comp_memLp' hu₂
  -- The derivative of the complexification `κ ∘ u` is `κ ∘ ∇u`, of norm at most `K`.
  have hV : HasWeakFDerivOn volume ⊤ (fun x ↦ κ (u x)) (fun x ↦ κ ∘L fderiv ℝ u x) := by
    have hd : (fun x ↦ κ ∘L fderiv ℝ u x) = fderiv ℝ (κ ∘ u) := funext fun x ↦
      ((κ.hasFDerivAt.comp x (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv).symm
    rw [hd]
    exact (κ.contDiff.comp hu).contDiffOn.hasWeakFDerivOn_fderiv
  have hL : ∀ᵐ x, ‖κ ∘L fderiv ℝ u x‖ ≤ K := .of_forall fun x ↦
    (κ.opNorm_comp_le _).trans (by
      simpa using mul_le_mul (WithLp.complexificationOfRealₗᵢ E).norm_toContinuousLinearMap_le
        (hK x) (norm_nonneg _) zero_le_one)
  have hK' : LipschitzWith K u :=
    lipschitzWith_of_nnNorm_fderiv_le (hu.differentiable one_ne_zero) fun x ↦ hK x
  have hsol : IsSolenoidalOn volume ⊤ u :=
    hu.contDiffOn.isSolenoidalOn_iff.2 fun x _ ↦ hdiv x
  -- `W` is the complexification of `u`, read in `L^∞` and in `L²`.
  have hU : W.toDistr = (κ.compLp (hui.toLp u) : Lp (WithLp 2 (Complexification E)) ∞ volume) := by
    rw [hW, Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
    filter_upwards [κ.coeFn_compLp (hu₂.toLp u), κ.coeFn_compLp (hui.toLp u), hu₂.coeFn_toLp,
      hui.coeFn_toLp] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
  have hW' : W.toDistr = (hv.toLp _ : Lp (WithLp 2 (Complexification E)) 2 volume) := by
    rw [hW, Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
    filter_upwards [κ.coeFn_compLp (hu₂.toLp u), hu₂.coeFn_toLp, hv.coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  obtain ⟨w, hw, hb⟩ := h hui hv hK' hsol hV hL hN hU hW' hmem
  exact ⟨w, hw, hb.trans_eq (by ring)⟩

end TauCeti
