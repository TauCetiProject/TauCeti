/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.CurvatureComparison
public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.TransverseFlux
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Discrete

/-!
# The boundary winding of fields whose currents converge to a multiple of a curve

Let `(a_i, α_i)`, `a_i = i b_i`, be abelian Higgs pairs on a flat tube `E × ℂ` around the curve
`E × {0}`, with `E` two-dimensional, and suppose that outside a fixed tube `{‖w‖ ≤ R}` every
`α_i` lies in the vacuum region `|α_i|² > c` in which the cutoff `χ` equals one. By
`TauCeti.SeibergWitten.exists_int_forall_sliceMoment_cutoffCurrent_eq`, each cutoff current
`Θ_i = i F_(a_i) + d(χ(|α_i|²) τ_i)` then has a constant integer transverse flux `2π n_i`, where
`n_i` is the winding number of `α_i` around every normal circle `{z} × {‖w‖ = ρ}` with `ρ > R`, a
boundary enclosing all the zeros of `α_i` over `z`.

In Taubes's passage from Seiberg–Witten solutions to pseudoholomorphic curves, the currents
`Θ_i / 2π` converge to an integral cycle `m [C]`. This file shows that the multiplicity `m` of
the limit is the boundary winding: if the pairings of `Θ_i` with the smooth test forms supported
in a product `U × {‖w‖ ≤ ρ}`, for a neighbourhood `U` of a base point and some `ρ > R`, converge
to `2π m` times their integrals over `E × {0}`, then eventually `n_i = m`: `α_i` winds
exactly `m` times around every normal circle outside the tube
(`TauCeti.SeibergWitten.eventually_windingNumber_eq_of_tendsto_integral_cutoffCurrent_wedge`), and
the flux of `Θ_i` through every normal fibre is `2π m`
(`TauCeti.SeibergWitten.sliceMoment_cutoffCurrent_eq_of_windingNumber_eq`).
Only one test form is used: a smooth bump `g` on the base times a cutoff equal to one on the
tube, times a constant two-form of the base. Its pairing with `Θ_i` is `2π n_i ∫ g`
(`TauCeti.SeibergWitten.`
`exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst`),
and its integral over the curve is `∫ g > 0`, so the integers `n_i` converge to `m`.

The same holds for the curvature currents `i F_(a_i) / 2π = -d b_i / 2π`, which is how the limit
cycle is first obtained, when the fields satisfy Taubes's coarse bounds at parameters `r_i → ∞`
on a compact set containing the product: the curvature and cutoff currents then have the same
limits (`TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_wedge_iff`), so
`TauCeti.SeibergWitten.eventually_windingNumber_eq_of_tendsto_integral_neg_extDeriv_wedge`
gives the same conclusion.

Everything here is in the flat model: a product chart `E × ℂ` with the vacuum condition over the
whole base. It identifies the multiplicity of the limit with the winding number, which is what
allows `m` to serve as the transverse charge of the fields near the curve.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Filter Set MeasureTheory
open scoped Topology Real ContDiff

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {χ : ℝ → ℝ} {c R : ℝ}

open ContinuousLinearMap in
/-- **The pairing with a cutoff of a base form.** Let the base `E` be two-dimensional with basis
`e`. Let `α` be a `C³` section and `b` a `C²` connection form, let the cutoff `χ` be `C²`,
vanish near `0` and equal `1` on `(c, ∞)`, and let `|α(z, w)|² > c` whenever `‖w‖ > R`. Let `n`
be the winding number of `α` around the normal circles outside the tube. For a compactly
supported continuous base two-form `β` and a function `φ` equal to one on the closed disc of
radius `R`,

`∫ Θ ∧ φ(w) π^*β = 2π n ∫ β`.

Top-degree coefficients are taken on the product frame `(e₀, 0), (e₁, 0), (0, 1), (0, i)` and
integrated against its Haar measure. -/
theorem exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst
    (e : Module.Basis (Fin 2) ℝ E) {α : E × ℂ → ℂ} {b : E × ℂ → (E × ℂ) [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : ContDiff ℝ 3 α) (hb : ContDiff ℝ 2 b) (hχ : ContDiff ℝ 2 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hχc : EqOn χ 1 (Ioi c)) (hR : ∀ z w, R < ‖w‖ → c < normSq (α (z, w)))
    {β : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hβ : Continuous β) (hβc : HasCompactSupport β) {φ : ℂ → ℝ}
    (hφ : EqOn φ 1 (Metric.closedBall 0 R)) :
    ∃ n : ℤ, (∀ z ρ, 0 ≤ ρ → R < ρ →
        Contour.windingNumber (fun θ ↦ α (z, circleMap 0 ρ θ)) (-π) π 0 = n) ∧
      ∫ x, (cutoffCurrent χ b α x).wedge
          (φ x.2 • (β x.1).compContinuousLinearMap (fst ℝ E ℂ))
          ((e.prod Complex.basisOneI).reindex finSumFinEquiv)
          ∂((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar =
        2 * π * n * ∫ z, β z e ∂e.addHaar := by
  have hc := nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχc
  obtain ⟨n, hwind, hint⟩ :=
    exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst_add_extDeriv e hα hb
      hχ hχ₀ hχc hR hβ hβc (η := fun _ ↦ 0) contDiff_const HasCompactSupport.zero 1
  refine ⟨n, hwind, ?_⟩
  rw [mul_one] at hint
  rw [← hint]
  congr 1 with ⟨z, w⟩
  -- On the tube the cutoff `φ` is one, and off it the cutoff current vanishes.
  by_cases hw : w ∈ Metric.closedBall 0 R
  · simp [hφ hw, extDeriv_const]
  · simp [cutoffCurrent_eq_zero_of_notMem_closedBall hc (hα.of_le (by norm_num)) hχc hR z hw]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The flux is `2π` times the boundary winding.** Let `α` be a `C²` section and `b` a `C¹`
connection form, let the cutoff `χ` be `C¹`, vanish near `0` and equal `1` on `(c, ∞)`, and let
`|α(z, w)|² > c` whenever `‖w‖ > R`. If `α` has winding number `m` around one normal circle
`{z₀} × {‖w‖ = ρ}` with `ρ > R`, then the flux of the cutoff current through every normal fibre
is `2π m`. -/
theorem sliceMoment_cutoffCurrent_eq_of_windingNumber_eq {α : E × ℂ → ℂ}
    {b : E × ℂ → (E × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχc : EqOn χ 1 (Ioi c))
    (hR : ∀ z w, R < ‖w‖ → c < normSq (α (z, w))) {m : ℤ} {z₀ : E} {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ : R < ρ) (hm : Contour.windingNumber (fun θ ↦ α (z₀, circleMap 0 ρ θ)) (-π) π 0 = m)
    (z : E) : sliceMoment (cutoffCurrent χ b α) (fun _ ↦ (1 : ℝ)) z = 2 * π * m := by
  obtain ⟨n, hflux, hn⟩ := exists_int_forall_sliceMoment_cutoffCurrent_eq hα hb hχ hχ₀ hχc hR
  rw [hflux, Int.cast_inj.1 ((hn z₀ ρ hρ₀ hρ).symm.trans hm)]

/-- An integer whose multiples of `2π I`, `I > 0`, converge to `2π m I` along `l` is eventually
`m`: if eventually some `n` with `P i n` has `f i = 2π n I`, then eventually `P i m`. -/
private theorem eventually_of_tendsto_two_pi_mul {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    {P : ι → ℤ → Prop} {m : ℤ} {I : ℝ} (hI : 0 < I)
    (hf : Tendsto f l (𝓝 (2 * π * m * I)))
    (hP : ∀ᶠ i in l, ∃ n : ℤ, P i n ∧ f i = 2 * π * n * I) : ∀ᶠ i in l, P i m := by
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hc : 2 * π * I ≠ 0 := by positivity
  -- The values eventually equal one multiple `2π n₀ I`, and their limit forces `n₀ = m`.
  obtain ⟨n₀, hn₀⟩ := hf.exists_eventually_eq_mul_intCast (c := 2 * π * I)
    (hP.mono fun _ ⟨n, _, hn⟩ ↦ ⟨n, hn.trans (by ring)⟩)
  have hm : 2 * π * I * m = 2 * π * I * n₀ := by
    rw [← tendsto_nhds_unique hf (tendsto_const_nhds.congr' (hn₀.mono fun _ h ↦ h.symm))]
    ring
  filter_upwards [hP, hn₀] with i ⟨n, hPn, hfn⟩ hfi
  have hnm : 2 * π * I * n = 2 * π * I * m := by rw [hm, ← hfi, hfn]; ring
  rwa [← Int.cast_inj.1 (mul_left_cancel₀ hc hnm)]

open ContinuousLinearMap in
/-- The test form of the boundary winding theorems: for a neighbourhood `U` of a base point and
`ρ > R`, `ρ > 0`, there are a smooth compactly supported base two-form `β` supported in `U` with
`∫ β > 0` and a function `φ` equal to one on the closed disc of radius `R` and at `0`, such that
`φ(w) π^*β` is smooth and supported in `U × {‖w‖ ≤ ρ}`. -/
private theorem exists_cutoff_test_form (e : Module.Basis (Fin 2) ℝ E) {U : Set E} {z₀ : E}
    (hU : U ∈ 𝓝 z₀) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : R < ρ) :
    ∃ (β : E → E [⋀^Fin 2]→L[ℝ] ℝ) (φ : ℂ → ℝ), Continuous β ∧ HasCompactSupport β ∧
      0 < ∫ z, β z e ∂e.addHaar ∧ EqOn φ 1 (Metric.closedBall 0 R) ∧ φ 0 = 1 ∧
      ContDiff ℝ ∞ (fun x : E × ℂ ↦ φ x.2 • (β x.1).compContinuousLinearMap (fst ℝ E ℂ)) ∧
      tsupport (fun x : E × ℂ ↦ φ x.2 • (β x.1).compContinuousLinearMap (fst ℝ E ℂ)) ⊆
        U ×ˢ Metric.closedBall 0 ρ := by
  have := e.finiteDimensional_of_finite
  obtain ⟨g, hgU, hgc, hg, hg01, hgz₀⟩ := exists_contDiff_tsupport_subset (n := ⊤) hU
  -- The constant base form `ω₀` with `ω₀ e = 1`, and a bump `φ` equal to one on the tube.
  set ω₀ : E [⋀^Fin 2]→L[ℝ] ℝ := AlternatingMap.toContinuousAlternatingMap e.det
  have hω₀ : ω₀ e = 1 := by simp [ω₀, e.det_self]
  set r₀ := max R 0
  have hr₀ : r₀ < ρ := max_lt hρ hρ₀
  let φ : ContDiffBump (0 : ℂ) :=
    { rIn := (r₀ + ρ) / 2
      rOut := ρ
      rIn_pos := by linarith [le_max_right R 0]
      rIn_lt_rOut := by linarith }
  have hφR : EqOn φ 1 (Metric.closedBall 0 R) := fun w hw ↦
    φ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
      (by simp only [φ]; linarith [le_max_left R 0]) hw)
  have hφ0 : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  have hζ : (fun x : E × ℂ ↦ φ x.2 • ((g x.1 • ω₀)).compContinuousLinearMap (fst ℝ E ℂ)) =
      fun x ↦ (g x.1 * φ x.2) • ω₀.compContinuousLinearMap (fst ℝ E ℂ) := by
    ext x v
    simp only [smul_apply, compContinuousLinearMap_apply, smul_eq_mul]
    ring
  refine ⟨fun z ↦ g z • ω₀, φ, hg.continuous.smul continuous_const, hgc.smul_right, ?_, hφR,
    hφ0, ?_, ?_⟩
  · simp only [smul_apply, hω₀, smul_eq_mul, mul_one]
    exact hg.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hgc
      (fun z ↦ (hg01 (mem_range_self z)).1) (x := z₀) (by simp [hgz₀])
  · rw [hζ]
    exact ((hg.comp contDiff_fst).mul (φ.contDiff.comp contDiff_snd)).smul contDiff_const
  · rw [hζ]
    refine (tsupport_smul_subset_left _ _).trans ?_
    -- The support of `g(z) φ(w)` lies in `supp g × supp φ`, which is closed.
    have hsub : Function.support (fun x : E × ℂ ↦ g x.1 * φ x.2) ⊆ tsupport g ×ˢ tsupport φ := by
      intro x hx
      rw [Function.mem_support] at hx
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul hx),
        subset_tsupport _ (right_ne_zero_of_mul hx)⟩
    refine (closure_minimal hsub ((isClosed_tsupport _).prod (isClosed_tsupport _))).trans ?_
    rw [φ.tsupport_eq]
    exact prod_mono hgU subset_rfl

open ContinuousLinearMap in
/-- **The multiplicity of the limit is the boundary winding.** Let the base `E` be
two-dimensional with basis `e`, and let `(b_i, α_i)` be pairs on `E × ℂ`, indexed along a filter
`l`, with `α_i` eventually `C³` and `b_i` eventually `C²`. Let the cutoff `χ` be `C²`, vanish near
`0` and equal `1` on `(c, ∞)`, and let eventually `|α_i(z, w)|² > c` whenever `‖w‖ > R`. Suppose
that, for a neighbourhood `U` of a base point and some `ρ > R`, `ρ > 0`, the cutoff currents
converge to `2π m` times the current of integration over `E × {0}` against the smooth test forms
supported in `U × {‖w‖ ≤ ρ}`:

`∫ Θ_i ∧ ζ → 2π m ∫_(E × {0}) ζ`.

Then eventually `α_i` has winding number `m` around every normal circle `{z} × {‖w‖ = ρ'}` with
`ρ' > R`, so that the flux of `Θ_i` through every normal fibre is `2π m`
(`TauCeti.SeibergWitten.sliceMoment_cutoffCurrent_eq_of_windingNumber_eq`). Top-degree
coefficients are taken on the product frame `(e₀, 0), (e₁, 0), (0, 1), (0, i)`, and `E × {0}` is
oriented by `e`. -/
theorem eventually_windingNumber_eq_of_tendsto_integral_cutoffCurrent_wedge
    (e : Module.Basis (Fin 2) ℝ E) {ι : Type*} {l : Filter ι}
    {b : ι → E × ℂ → (E × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → E × ℂ → ℂ} {m : ℤ}
    (hα : ∀ᶠ i in l, ContDiff ℝ 3 (α i)) (hb : ∀ᶠ i in l, ContDiff ℝ 2 (b i))
    (hχ : ContDiff ℝ 2 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχc : EqOn χ 1 (Ioi c))
    (hR : ∀ᶠ i in l, ∀ z w, R < ‖w‖ → c < normSq (α i (z, w))) {U : Set E} {z₀ : E}
    (hU : U ∈ 𝓝 z₀) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : R < ρ)
    (hlim : ∀ ζ : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ, ContDiff ℝ ∞ ζ →
      tsupport ζ ⊆ U ×ˢ Metric.closedBall 0 ρ →
      Tendsto (fun i ↦ ∫ x, (cutoffCurrent χ (b i) (α i) x).wedge (ζ x)
          ((e.prod Complex.basisOneI).reindex finSumFinEquiv)
          ∂((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar) l
        (𝓝 (2 * π * m * ∫ z, (ζ (z, 0)).compContinuousLinearMap (inl ℝ E ℂ) e ∂e.addHaar))) :
    ∀ᶠ i in l, ∀ z ρ', 0 ≤ ρ' → R < ρ' →
        Contour.windingNumber (fun θ ↦ α i (z, circleMap 0 ρ' θ)) (-π) π 0 = m := by
  obtain ⟨β, φ, hβ, hβc, hβpos, hφ, hφ0, hζ, hζU⟩ := exists_cutoff_test_form e hU hρ₀ hρ
  have hlim' := hlim _ hζ hζU
  -- The integral of the test form over the curve `E × {0}` is `∫ β`.
  have hcurve : ∫ z, ((φ (z, (0 : ℂ)).2 • (β (z, (0 : ℂ)).1).compContinuousLinearMap
      (fst ℝ E ℂ))).compContinuousLinearMap (inl ℝ E ℂ) e ∂e.addHaar = ∫ z, β z e ∂e.addHaar := by
    congr 1 with z
    simp [hφ0]
  rw [hcurve] at hlim'
  -- Its pairing with `Θ_i` is `2π n_i ∫ β`, with `n_i` the boundary winding.
  refine eventually_of_tendsto_two_pi_mul (P := fun i n ↦ ∀ z ρ, 0 ≤ ρ → R < ρ →
    Contour.windingNumber (fun θ ↦ α i (z, circleMap 0 ρ θ)) (-π) π 0 = n) hβpos hlim' ?_
  filter_upwards [hα, hb, hR] with i hαi hbi hRi
  exact exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst e hαi hbi hχ hχ₀
    hχc hRi hβ hβc hφ

open ContinuousLinearMap in
/-- **The multiplicity of the limit of the curvature currents is the boundary winding.** Let the
base `E` be two-dimensional with basis `e`, let `J` be an almost complex structure on `E × ℂ`, and
let `(b_i, α_i, β_i)`, with `a_i = i b_i`, be fields on `E × ℂ` indexed along a filter `l`, with
`α_i` eventually `C³` and `b_i` eventually `C²`. Let the cutoff `χ` be `C²`, with `|χ| ≤ 1`,
vanishing below `c₀ > 0` and equal to `1` on `(c, ∞)`, and let eventually `|α_i(z, w)|² > c`
whenever `‖w‖ > R`. Let `U` be a neighbourhood of a base point and `ρ > R`, `ρ > 0`, and suppose
that the fields eventually satisfy on a compact set `K ⊇ U × {‖w‖ ≤ ρ}` Taubes's coarse bounds
at parameters `r_i → ∞` with a fixed constant `C`, as in
`TauCeti.SeibergWitten.tendsto_integral_cutoffCurrent_wedge_iff`. If the curvature currents
converge to `2π m` times the current of integration over `E × {0}` against the smooth test forms
supported in `U × {‖w‖ ≤ ρ}`,

`∫ i F_(a_i) ∧ ζ = ∫ (-d b_i) ∧ ζ → 2π m ∫_(E × {0}) ζ`,

then eventually `α_i` has winding number `m` around every normal circle `{z} × {‖w‖ = ρ'}` with
`ρ' > R`, so that the flux of the cutoff current `Θ_i` through every normal fibre is `2π m`. -/
theorem eventually_windingNumber_eq_of_tendsto_integral_neg_extDeriv_wedge
    [FiniteDimensional ℝ E] (J : AlmostComplexStructure (E × ℂ)) (e : Module.Basis (Fin 2) ℝ E)
    {ι : Type*} {l : Filter ι} {B : Type*} [NormedAddCommGroup B]
    {b : ι → E × ℂ → (E × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {α : ι → E × ℂ → ℂ} {β : ι → E × ℂ → B}
    {r : ι → ℝ} {K : Set (E × ℂ)} {c₀ C : ℝ} {m : ℤ} (hc₀ : 0 < c₀)
    (hχc₀ : ∀ t < c₀, χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hχc : EqOn χ 1 (Ioi c)) (hα : ∀ᶠ i in l, ContDiff ℝ 3 (α i))
    (hb : ∀ᶠ i in l, ContDiff ℝ 2 (b i))
    (hR : ∀ᶠ i in l, ∀ z w, R < ‖w‖ → c < normSq (α i (z, w))) {U : Set E} {z₀ : E}
    (hU : U ∈ 𝓝 z₀) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : R < ρ) (hK : IsCompact K)
    (hUK : U ×ˢ Metric.closedBall 0 ρ ⊆ K) (hr : Tendsto r l atTop)
    (hδ : ∀ᶠ i in l, IntegrableOn (fun x ↦ 1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2) K
      ((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar)
    (hL1 : ∀ᶠ i in l, r i * ∫ x in K, |1 - ‖α i x‖ ^ 2 - ‖β i x‖ ^ 2|
      ∂((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar ≤ C)
    (hβ : ∀ᶠ i in l, ∀ x ∈ K,
      ‖β i x‖ ^ 2 ≤ C / r i * max (1 - ‖α i x‖ ^ 2) 0 + C / r i ^ 2)
    (hgrad : ∀ᶠ i in l, ∀ x ∈ K,
      ‖covariantDeriv (b i) (α i) x‖ ^ 2 ≤ C * r i * max (1 - ‖α i x‖ ^ 2) 0 + C)
    (hDbar : ∀ᶠ i in l, √(∫ x in K, ‖covariantDBar J (b i) (α i) x‖ ^ 2
        ∂((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar) ≤
      C / √(r i) * (√(∫ x in K, ‖covariantDeriv (b i) (α i) x‖ ^ 2
        ∂((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar) + 1))
    (hlim : ∀ ζ : E × ℂ → (E × ℂ) [⋀^Fin 2]→L[ℝ] ℝ, ContDiff ℝ ∞ ζ →
      tsupport ζ ⊆ U ×ˢ Metric.closedBall 0 ρ →
      Tendsto (fun i ↦ ∫ x, wedge (-extDeriv (b i) x) (ζ x)
          ((e.prod Complex.basisOneI).reindex finSumFinEquiv)
          ∂((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar) l
        (𝓝 (2 * π * m * ∫ z, (ζ (z, 0)).compContinuousLinearMap (inl ℝ E ℂ) e ∂e.addHaar))) :
    ∀ᶠ i in l, ∀ z ρ', 0 ≤ ρ' → R < ρ' →
        Contour.windingNumber (fun θ ↦ α i (z, circleMap 0 ρ' θ)) (-π) π 0 = m := by
  have hχ₀ : χ =ᶠ[𝓝 0] 0 := (eventually_lt_nhds hc₀).mono hχc₀
  -- The cutoff currents have the limits of the curvature currents.
  refine eventually_windingNumber_eq_of_tendsto_integral_cutoffCurrent_wedge e hα hb hχ hχ₀ hχc hR
    hU hρ₀ hρ fun ζ hζ hζU ↦ ?_
  exact (tendsto_integral_cutoffCurrent_wedge_iff J _ hc₀ hχc₀ hχ₁ (hχ.of_le (by norm_num))
    (hα.mono fun _ h ↦ h.of_le (by norm_num)) (hb.mono fun _ h ↦ h.of_le (by norm_num))
    (hζ.of_le (by norm_num)) hK (hζU.trans hUK) hr hδ hL1 hβ hgrad hDbar).2 (hlim ζ hζ hζU)

end TauCeti.SeibergWitten
