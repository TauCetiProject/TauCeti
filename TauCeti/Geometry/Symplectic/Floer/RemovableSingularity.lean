/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Energy
public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.HigherIntegrability
public import TauCeti.Geometry.Symplectic.JHolomorphic.WeakDerivative
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Calculus.FDeriv.Puncture
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Geometry.Symplectic.Floer.Compactness.Basic
import TauCeti.Geometry.Symplectic.Floer.Graph.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck
import TauCeti.Geometry.Symplectic.JHolomorphic.Line
import TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# Removal of finite-energy punctures of Floer solutions

A finite-energy solution of the inhomogeneous Floer equation `(du - X_K)^{0,1} = 0` on a punctured
disc, with image in a compact set and tame almost complex structures, extends continuously across
the puncture, and the extension is weakly differentiable with differential in `Lᵖ` for some
`p > 2` near the puncture. In Gromov–Floer compactness, a sequence of Floer solutions of bounded
energy converges off finitely many bubbling points
(`TauCeti.Geometry.Symplectic.Floer.Compactness.Basic`); this is the first step in extending the
limit across those points. It is the inhomogeneous counterpart of
`TauCeti.SymplecticForm.exists_continuousOn_update_of_finite_energy`,
`TauCeti.SymplecticForm.exists_hasWeakFDerivOn_update_of_finite_energy` and
`TauCeti.SymplecticForm.exists_continuousOn_update_memLp_fderiv_of_finite_energy` for
pseudoholomorphic curves.

The proof reduces to that case by Gromov's graph construction
(`TauCeti.Geometry.Symplectic.Floer.Graph.Basic`). Rescale the domain coordinate of the graph by a
scale `μ > 0`: the map `U(w) = (μ w, u w)` into `ℂ × V` solves the Cauchy–Riemann equation of
Gromov's structure `graphStructure J' X'` for the rescaled data `J'(ζ, x) = J(μ⁻¹ ζ, x)` and
`X'(ζ, x) = μ⁻¹ X(μ⁻¹ ζ, x)` (`TauCeti.Floer.fderiv_toLp_smul_prodMk_I_eq_graphStructure_iff`).
The split form `σ ⊕ ω` of the standard area form `σ` on `ℂ` and `ω`
tames Gromov's structure as soon as the Hamiltonian term is small compared with the taming
constant of `J` (`TauCeti.Floer.mul_norm_sq_le_prodL2_graphStructure`), which a large `μ`
achieves; one scale serves a whole compact set of data
(`TauCeti.Floer.exists_graphStructure_of_isCompact`). The graph has finite energy
`∫ (μ² + ‖∂ₛu‖²)` on the disc, so the removal theorems for pseudoholomorphic curves apply to it,
and the second coordinate of its extension extends `u`. The bounds on `J` and `X` come from a
compact set, so the graph is used on the smaller disc `B(z₀, R / 2)` when the data are only given
on the open disc `B(z₀, R)`; off `z₀` the solution is smooth, which extends the conclusions back to
`B(z₀, R)`.

## Main results

* `TauCeti.Floer.eventually_norm_sub_le_annulus`: for a solution on a punctured disc whose
  `‖∂ₛv‖²` is dominated by an integrable function and whose scaled derivative `‖w - w₀‖ ‖∂ₛv‖`
  tends to `0` at the puncture, small annuli about the puncture have small image.
* `TauCeti.Floer.exists_continuousOn_update_of_finite_energy`: the coordinate form, for a
  solution of `∂ₜu - X(z, u) i = J(z, u)(∂ₛu - X(z, u) 1)` on a punctured disc in `ℂ`.
* `TauCeti.Floer.exists_hasWeakFDerivOn_update_of_finite_energy`: the classical differential of
  such a solution is the weak differential of its extension on the whole disc.
* `TauCeti.Floer.exists_continuousOn_update_memLp_fderiv_of_finite_energy`: the differential of
  the extension is in `Lᵖ` near the puncture for some `p > 2`.
* `TauCeti.SymplecticForm.exists_continuousOn_update_of_floer`: the Floer form, for a solution of
  `(du - X_K)^{0,1} = 0` on `Ω \ {z₀}` for an open `Ω ⊆ ℝ × ℝ`, with integrable Floer energy
  density and `J` tamed by `ω`.

None of these results asserts differentiability at the puncture. For the coordinate form with
`C^ℓ` data, `2 ≤ ℓ`, elliptic regularity makes the extension `C^ℓ` on the whole disc, solving the
equation at the puncture too, in `TauCeti.Geometry.Symplectic.Floer.RemovableSingularity.Smooth`
(`TauCeti.Floer.exists_contDiffOn_update_of_finite_energy`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  Section 4.5 (removal of singularities) and Section 8.1 (the graph construction for the
  inhomogeneous equation).
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985),
  307–347.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}

section Euclidean

variable [FiniteDimensional ℝ V] {J : ℂ × V → V →L[ℝ] V} {X : ℂ × V → ℂ →L[ℝ] V}
  {W : Set (ℂ × V)} {K : Set V} {u : ℂ → V} {z₀ : ℂ} {R c : ℝ}

/-- **Small annuli have small image, for the inhomogeneous equation.** Let `J(w, y)` and the
one-form `X(w, y)` be `C²` on an open set `S` of `ℂ × V` containing a compact set `K`, with
`J² = -1` and tameness constant `c > 0` for `ω` on `K`, where the inner product of `V` is the
metric `ω(·, J₀ ·)`. Let `v` solve `∂ₜv - X(w, v) i = J(w, v) (∂ₛv - X(w, v) 1)`, be `C³` and have
`(w, v w) ∈ K` at the points `w` of a set `P` in the punctured disc `B_R(w₀) \ {w₀}`, with
`‖∂ₛv‖² ≤ g` there for `g` integrable on the disc and nonnegative on the punctured disc. If
`‖w - w₀‖ ‖∂ₛv(w)‖` tends to `0` at `w₀` along `P`, then for every `ε > 0` every small enough
annulus about `w₀` contained in `P` has image under `v` of diameter at most `ε`. -/
theorem eventually_norm_sub_le_annulus (hω : ∀ x y, ω x (J₀ y) = inner ℝ x y)
    {S K : Set (ℂ × V)} (hS : IsOpen S) (hJ : ContDiffOn ℝ 2 J S) (hX : ContDiffOn ℝ 2 X S)
    (hK : IsCompact K) (hKS : K ⊆ S) (hJsq : ∀ p ∈ K, ∀ x, J p (J p x) = -x) (hc : 0 < c)
    (htame : ∀ p ∈ K, ∀ x, c * ‖x‖ ^ 2 ≤ ω x (J p x)) {v : ℂ → V} {g : ℂ → ℝ} {w₀ : ℂ}
    {P : Set ℂ} (hR : 0 < R) (hg : IntegrableOn g (ball w₀ R))
    (hg0 : ∀ w ∈ ball w₀ R \ {w₀}, 0 ≤ g w)
    (hv : ∀ w ∈ (ball w₀ R \ {w₀}) ∩ P, ContDiffAt ℝ 3 v w ∧
      fderiv ℝ v w Complex.I - X (w, v w) Complex.I =
        J (w, v w) (fderiv ℝ v w 1 - X (w, v w) 1))
    (hvK : ∀ w ∈ (ball w₀ R \ {w₀}) ∩ P, (w, v w) ∈ K)
    (hbound : ∀ w ∈ (ball w₀ R \ {w₀}) ∩ P, ‖fderiv ℝ v w 1‖ ^ 2 ≤ g w)
    (hscaled : ∀ η > 0, ∀ᶠ w in 𝓝[≠] w₀, w ∈ (ball w₀ R \ {w₀}) ∩ P →
      ‖w - w₀‖ * ‖fderiv ℝ v w 1‖ ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[>] 0, ∀ a ρ, 0 < a → ρ < b → {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ} ⊆ P →
      ∀ z ∈ {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ}, ∀ z' ∈ {z : ℂ | a ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ρ},
        ‖v z - v z'‖ ≤ ε := by
  /- The rescaled graph `w ↦ (μ w, v w)` is pseudoholomorphic for Gromov's structure, tamed by the
  split form `σ ⊕ ω` for a large scale `μ`, so the estimate for pseudoholomorphic maps
  (`TauCeti.SymplecticForm.eventually_norm_sub_le_annulus`) applies to it.

  Bounds for `J` and `X` on `K`, and Gromov's structure `J'` of the data rescaled by `μ` on the
  image `K'` of `K` under `(w, y) ↦ (μ w, y)`. -/
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKS)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hX.continuousOn.mono hKS)
  set B := max B₀ 0
  set Mx := max M₀ 0
  have hB : ∀ p ∈ K, ‖J p‖ ≤ B := fun p hp ↦ (hB₀ p hp).trans (le_max_left _ _)
  have hMx : ∀ p ∈ K, ‖X p‖ ≤ Mx := fun p hp ↦ (hM₀ p hp).trans (le_max_left _ _)
  obtain ⟨μ, J', S', K', hμ, hS', hJ', hK', hK'S', hJ'sq, rfl, htameμ, hG⟩ :=
    exists_graphStructure_of_isCompact hω hc hS hJ hX hK hKS hJsq
  have htame' : ∀ p ∈ (fun p : ℂ × V ↦ WithLp.toLp 2 (μ • p.1, p.2)) '' K, ∀ ζ,
      min 1 c / 4 * ‖ζ‖ ^ 2 ≤ stdComplexSymplecticForm.prodL2 ω ζ (J' p ζ) := by
    rintro _ ⟨q, hq, rfl⟩
    exact htameμ q hq (htame q hq)
  -- **The graph** `G(w) = (μ w, v w)` is `C³` and pseudoholomorphic where `v` is.
  set G : ℂ → WithLp 2 (ℂ × V) := fun w ↦ WithLp.toLp 2 (μ • w, v w)
  have hsmul (w : ℂ) : HasFDerivAt (fun w : ℂ ↦ μ • w) (μ • ContinuousLinearMap.id ℝ ℂ) w :=
    (hasFDerivAt_id w).const_smul μ
  have hdv {w : ℂ} (hw : w ∈ (ball w₀ R \ {w₀}) ∩ P) : DifferentiableAt ℝ v w :=
    (hv w hw).1.differentiableAt (by norm_num)
  -- The scaled derivative of the graph decays: `‖dG‖ ≤ μ + ‖dv‖ ≤ μ + (1 + B) (‖∂ₛv‖ + Mx)`.
  have hscaledG := TauCeti.eventually_norm_sub_mul_le_of_le_add_mul (F := fun w ↦ fderiv ℝ G w)
    (a := μ + (1 + B) * Mx) (b := 1 + B) (by positivity) hscaled fun w hw ↦ by
      have hdG := norm_fderiv_toLp_prodMk_le (p := 2) (hsmul w).differentiableAt (hdv hw)
      rw [(hsmul w).fderiv, norm_smul, Real.norm_of_nonneg hμ.le, ContinuousLinearMap.norm_id,
        mul_one] at hdG
      have hdv' := (fderiv ℝ v w).norm_le_of_apply_I_sub_eq
        (by simpa using (hv w hw).2) (hB _ (hvK w hw)) (hMx _ (hvK w hw))
      calc ‖fderiv ℝ G w‖ ≤ μ + ‖fderiv ℝ v w‖ := hdG
        _ ≤ μ + (1 + B) * (‖fderiv ℝ v w 1‖ + Mx) := by gcongr
        _ = μ + (1 + B) * Mx + (1 + B) * ‖fderiv ℝ v w 1‖ := by ring
  have hgG : IntegrableOn (fun w ↦ μ ^ 2 + g w) (ball w₀ R) :=
    (integrableOn_const measure_ball_lt_top.ne).add hg
  filter_upwards [SymplecticForm.eventually_norm_sub_le_annulus
    (SymplecticForm.prodL2_apply_prodL2_eq_inner
      stdComplexSymplecticForm_apply_ofComplexModule_eq_inner hω) hS' hJ' hK' hK'S' hJ'sq
    (by positivity) htame' (v := G) hR hgG
    (fun w hw ↦ add_nonneg (sq_nonneg μ) (hg0 w hw))
    (fun w hw ↦ ⟨WithLp.contDiff_toLp.contDiffAt.comp w
      ((contDiffAt_id.const_smul μ).prodMk (hv w hw).1), (hG (hdv hw)).2 (hv w hw).2⟩)
    (fun w hw ↦ ⟨(w, v w), hvK w hw, rfl⟩)
    (fun w hw ↦ (hG (hdv hw)).1.trans_le (add_le_add le_rfl (hbound w hw))) hscaledG hε]
    with b hb a ρ ha hρ hP z hz z' hz'
  -- `v` is the second component of `G`.
  have h := (WithLp.norm_snd_le (x := G z - G z')).trans (hb a ρ ha hρ hP z hz z' hz')
  simpa [G] using h

omit [FiniteDimensional ℝ V] in
/-- **The rescaled graph of a Floer solution is a pseudoholomorphic curve.** Under the
hypotheses of the removal theorems below, for a suitable scale `μ > 0` the graph
`G(w) = (μ w, u w)` into `WithLp 2 (ℂ × V)` satisfies, on the smaller disc `B(z₀, R / 2)`, all
hypotheses of the removal theorems for pseudoholomorphic curves in
`TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity`, for Gromov's structure `J'` of
the rescaled data and the split form `σ ⊕ ω`. -/
private theorem exists_graph (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hc : 0 < c) (hR : 0 < R)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hX : ContDiffOn ℝ 2 X W) (hK : IsCompact K)
    (hKW : ball z₀ R ×ˢ K ⊆ W) (hJsq : ∀ p ∈ ball z₀ R ×ˢ K, ∀ v, J p (J p v) = -v)
    (hu : ContDiffOn ℝ 3 u (ball z₀ R \ {z₀}))
    (hF : ∀ z ∈ ball z₀ R \ {z₀},
      fderiv ℝ u z I - X (z, u z) I = J (z, u z) (fderiv ℝ u z 1 - X (z, u z) 1))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K)
    (htame : ∀ z ∈ ball z₀ R \ {z₀}, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (z, u z) v))
    (henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ R)) :
    ∃ (c' : ℝ) (J' : WithLp 2 (ℂ × V) → WithLp 2 (ℂ × V) →L[ℝ] WithLp 2 (ℂ × V))
      (W' K' : Set (WithLp 2 (ℂ × V))) (G : ℂ → WithLp 2 (ℂ × V)),
      0 < c' ∧ IsOpen W' ∧ ContDiffOn ℝ 2 J' W' ∧ IsCompact K' ∧ K' ⊆ W' ∧
      (∀ p ∈ K', ∀ ζ, J' p (J' p ζ) = -ζ) ∧ ContDiffOn ℝ 3 G (ball z₀ (R / 2) \ {z₀}) ∧
      (∀ z ∈ ball z₀ (R / 2) \ {z₀}, fderiv ℝ G z I = J' (G z) (fderiv ℝ G z 1)) ∧
      MapsTo G (ball z₀ (R / 2) \ {z₀}) K' ∧
      (∀ z ∈ ball z₀ (R / 2) \ {z₀}, ∀ ζ,
        c' * ‖ζ‖ ^ 2 ≤ stdComplexSymplecticForm.prodL2 ω ζ (J' (G z) ζ)) ∧
      IntegrableOn (fun z ↦ ‖fderiv ℝ G z 1‖ ^ 2) (ball z₀ (R / 2)) ∧
      (∀ z, (G z).snd = u z) ∧ ∀ p ∈ K', p.snd ∈ K := by
  -- Restrict to `B(z₀, R / 2)`, whose closure lies in `B(z₀, R)`, and build the graph over the
  -- compact set `closedBall z₀ (R / 2) ×ˢ K`.
  have hr : closedBall z₀ (R / 2) ⊆ ball z₀ R := closedBall_subset_ball (half_lt_self hR)
  have hs : ball z₀ (R / 2) \ {z₀} ⊆ ball z₀ R \ {z₀} :=
    sdiff_subset_sdiff_left (ball_subset_ball (half_le_self hR.le))
  have hrK : closedBall z₀ (R / 2) ×ˢ K ⊆ ball z₀ R ×ˢ K := prod_mono hr subset_rfl
  have hBK : IsCompact (closedBall z₀ (R / 2) ×ˢ K) := (isCompact_closedBall z₀ _).prod hK
  obtain ⟨μ, J', W', K', -, hW', hJ', hK', hK'W, hJsq', rfl, htame', hG⟩ :=
    exists_graphStructure_of_isCompact hg hc hW hJ hX hBK (hrK.trans hKW)
      (fun p hp ↦ hJsq p (hrK hp))
  have hdiff : ∀ z ∈ ball z₀ (R / 2) \ {z₀}, DifferentiableAt ℝ u z := fun z hz ↦
    (hu.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds (hs hz))
  have hmem : ∀ z ∈ ball z₀ (R / 2) \ {z₀}, (z, u z) ∈ closedBall z₀ (R / 2) ×ˢ K :=
    fun z hz ↦ ⟨ball_subset_closedBall hz.1, huK (hs hz)⟩
  -- The graph has energy density `μ² + ‖∂ₛu‖²`, so it has finite energy on the disc.
  have hint : IntegrableOn (fun z ↦ μ ^ 2 + ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ (R / 2) \ {z₀}) :=
    ((integrableOn_const measure_ball_lt_top.ne).add
      (henergy.mono_set (ball_subset_ball (half_le_self hR.le)))).mono_set sdiff_subset
  refine ⟨min 1 c / 4, J', W', _, fun w ↦ WithLp.toLp 2 (μ • w, u w), by positivity, hW', hJ',
    hK', hK'W, hJsq', WithLp.contDiff_toLp.comp_contDiffOn
      ((contDiff_id.const_smul μ).contDiffOn.prodMk (hu.mono hs)),
    fun z hz ↦ (hG (hdiff z hz)).2 (hF z (hs hz)), fun z hz ↦ ⟨(z, u z), hmem z hz, rfl⟩,
    fun z hz ↦ htame' _ (hmem z hz) (htame z (hs hz)),
    (hint.congr_fun (fun z hz ↦ (hG (hdiff z hz)).1.symm) (measurableSet_ball.diff
      (measurableSet_singleton _))).congr_set_ae (sdiff_null_ae_eq_self (measure_singleton _)).symm,
    fun _ ↦ rfl, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hq.2

omit [FiniteDimensional ℝ V] in
/-- Off the puncture, the differential of `u` is the second component of the differential of a
graph `G` of `u`. -/
private theorem fderiv_eq_sndL_comp {G : ℂ → WithLp 2 (ℂ × V)}
    (hG : ContDiffOn ℝ 3 G (ball z₀ R \ {z₀})) (hGu : ∀ z, (G z).snd = u z) {z : ℂ}
    (hz : z ∈ ball z₀ R \ {z₀}) :
    fderiv ℝ u z = (WithLp.sndL 2 ℝ ℂ V).comp (fderiv ℝ G z) := by
  have hGd := (hG.differentiableOn (by norm_num) z hz).differentiableAt
    ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
  simpa only [hGu] using hGd.fderiv_withLp_snd

open Classical in
/-- **Continuous removal of a finite-energy puncture of a Floer solution.** Let `J(z, x)` and
the Hamiltonian one-form `X(z, x)` be `C²` on an open set containing `ball z₀ R ×ˢ K` for a
compact `K ⊆ V`, with `J² = -1` on `ball z₀ R ×ˢ K`, and let `u` be a `C³` solution of the
inhomogeneous Cauchy–Riemann equation `∂ₜu - X(z, u) i = J(z, u)(∂ₛu - X(z, u) 1)` on the
punctured disc `ball z₀ R \ {z₀}`, with image in `K`, finite energy `∫ ‖∂ₛu‖²` and `J(z, u z)`
uniformly tamed by `ω`. Then `u` has a limit `q ∈ K` at the puncture, and updating `u` at `z₀` to
`q` gives a continuous map on the whole disc with image in `K`.

The fixed structure `J₀` identifies the given inner product with a symplectic metric. No
regularity at the puncture is assumed or concluded beyond continuity. -/
theorem exists_continuousOn_update_of_finite_energy
    (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hc : 0 < c) (hR : 0 < R)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hX : ContDiffOn ℝ 2 X W) (hK : IsCompact K)
    (hKW : ball z₀ R ×ˢ K ⊆ W) (hJsq : ∀ p ∈ ball z₀ R ×ˢ K, ∀ v, J p (J p v) = -v)
    (hu : ContDiffOn ℝ 3 u (ball z₀ R \ {z₀}))
    (hF : ∀ z ∈ ball z₀ R \ {z₀},
      fderiv ℝ u z I - X (z, u z) I = J (z, u z) (fderiv ℝ u z 1 - X (z, u z) 1))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K)
    (htame : ∀ z ∈ ball z₀ R \ {z₀}, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (z, u z) v))
    (henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ R)) :
    ∃ q ∈ K, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧
      ContinuousOn (Function.update u z₀ q) (ball z₀ R) ∧
      MapsTo (Function.update u z₀ q) (ball z₀ R) K := by
  obtain ⟨c', J', W', K', G, hc', hW', hJ', hK', hK'W, hJsq', hG, hCR, hGK, htame', henergy', hGu,
    hK'K⟩ := exists_graph hg hc hR hW hJ hX hK hKW hJsq hu hF huK htame henergy
  obtain ⟨q', hq', hlim, -, -⟩ :=
    (stdComplexSymplecticForm.prodL2 ω).exists_continuousOn_update_of_finite_energy
      (SymplecticForm.prodL2_apply_prodL2_eq_inner
        stdComplexSymplecticForm_apply_ofComplexModule_eq_inner hg) hc'
      (half_pos hR) hW' hJ' hK' hK'W hJsq' hG hCR hGK htame' henergy'
  -- `u` is the second component of its graph. The graph only lives on `B(z₀, R / 2)`, so
  -- continuity on `B(z₀, R)` comes from the limit at `z₀` and the smoothness of `u` off `z₀`.
  have hlimu : Tendsto u (𝓝[≠] z₀) (𝓝 q'.snd) := by
    simpa [Function.comp_def, hGu] using ((WithLp.sndL 2 ℝ ℂ V).continuous.tendsto q').comp hlim
  refine ⟨q'.snd, hK'K _ hq', hlimu, continuousOn_update_iff.mpr ⟨hu.continuousOn, fun _ ↦
    hlimu.mono_left (nhdsWithin_mono _ (sdiff_subset_compl _ _))⟩, fun z hz ↦ ?_⟩
  rcases eq_or_ne z z₀ with rfl | hzz
  · simpa using hK'K _ hq'
  · simpa [Function.update_of_ne hzz] using huK ⟨hz, hzz⟩

open Classical in
/-- **The filled Floer solution is weakly differentiable across the puncture.** Under the
hypotheses of `TauCeti.Floer.exists_continuousOn_update_of_finite_energy`, the continuous
extension of `u` across `z₀` has the classical differential of `u` as its weak differential on
the whole disc: no distribution concentrates at `z₀`. No differentiability at `z₀` is asserted.
-/
theorem exists_hasWeakFDerivOn_update_of_finite_energy (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w)
    (hc : 0 < c) (hR : 0 < R) (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hX : ContDiffOn ℝ 2 X W) (hK : IsCompact K) (hKW : ball z₀ R ×ˢ K ⊆ W)
    (hJsq : ∀ p ∈ ball z₀ R ×ˢ K, ∀ v, J p (J p v) = -v)
    (hu : ContDiffOn ℝ 3 u (ball z₀ R \ {z₀}))
    (hF : ∀ z ∈ ball z₀ R \ {z₀},
      fderiv ℝ u z I - X (z, u z) I = J (z, u z) (fderiv ℝ u z 1 - X (z, u z) 1))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K)
    (htame : ∀ z ∈ ball z₀ R \ {z₀}, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (z, u z) v))
    (henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ R)) :
    ∃ q ∈ K, ContinuousOn (Function.update u z₀ q) (ball z₀ R) ∧
      MapsTo (Function.update u z₀ q) (ball z₀ R) K ∧
      HasWeakFDerivOn volume ⟨ball z₀ R, isOpen_ball⟩ (Function.update u z₀ q)
        (fderiv ℝ u) := by
  obtain ⟨q, hq, -, hcont, hmaps⟩ := exists_continuousOn_update_of_finite_energy hg hc hR hW hJ
    hX hK hKW hJsq hu hF huK htame henergy
  obtain ⟨c', J', W', K', G, hc', hW', hJ', hK', hK'W, hJsq', hG, hCR, hGK, htame', henergy', hGu,
    -⟩ := exists_graph hg hc hR hW hJ hX hK hKW hJsq hu hF huK htame henergy
  obtain ⟨q', -, -, -, hweak⟩ :=
    (stdComplexSymplecticForm.prodL2 ω).exists_hasWeakFDerivOn_update_of_finite_energy
      (SymplecticForm.prodL2_apply_prodL2_eq_inner
        stdComplexSymplecticForm_apply_ofComplexModule_eq_inner hg) hc'
      (half_pos hR) hW' hJ' hK' hK'W hJsq' hG hCR hGK htame' henergy'
  refine ⟨q, hq, hcont, hmaps, ?_⟩
  -- On `B(z₀, R / 2)`, `u` is the second component of its graph, so the two fillings and the two
  -- differentials agree off `z₀`.
  have hne : ∀ᵐ z ∂volume.restrict (ball z₀ (R / 2)), z ∈ ball z₀ (R / 2) \ {z₀} := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (volume.ae_ne z₀)] with z hz hzne
    exact ⟨hz, hzne⟩
  have h₁ : HasWeakFDerivOn volume ⟨ball z₀ (R / 2), isOpen_ball⟩ (Function.update u z₀ q)
      (fderiv ℝ u) := by
    refine ((hweak.clm_comp (WithLp.sndL 2 ℝ ℂ V)).congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hne] with z hz
      simp [Function.update_of_ne hz.2, hGu]
    · filter_upwards [hne] with z hz
      exact (fderiv_eq_sndL_comp hG hGu hz).symm
  -- Off `z₀`, `u` is `C¹`, so its classical differential is a weak one; the two pieces glue.
  have hB : IsOpen (ball z₀ R \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
  have h₂ : HasWeakFDerivOn volume ⟨ball z₀ R \ {z₀}, hB⟩ (Function.update u z₀ q)
      (fderiv ℝ u) := by
    refine (hasWeakFDerivOn_of_differentiableOn ?_ fun z hz ↦ ?_).congr_ae ?_
    · exact (hu.continuousOn_fderiv_of_isOpen hB (by norm_num)).locallyIntegrableOn
        hB.measurableSet
    · exact (hu.differentiableOn (by norm_num) z hz).differentiableAt (hB.mem_nhds hz)
    · filter_upwards [ae_restrict_mem hB.measurableSet] with z hz
      exact (Function.update_of_ne hz.2 _ _).symm
  refine (h₁.sup h₂).mono fun z hz ↦ ?_
  by_cases hzz : z = z₀
  · exact Or.inl (hzz ▸ mem_ball_self (half_pos hR))
  · exact Or.inr ⟨hz, hzz⟩

open Classical in
/-- **Higher integrability across the puncture of a Floer solution.** Under the hypotheses of
`TauCeti.Floer.exists_continuousOn_update_of_finite_energy`, the differential of the continuous
extension of `u` across `z₀` belongs to `Lᵖ` on a smaller disc about `z₀` for some `p > 2`.
No differentiability at `z₀` is asserted. -/
theorem exists_continuousOn_update_memLp_fderiv_of_finite_energy
    (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hc : 0 < c) (hR : 0 < R) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 J W) (hX : ContDiffOn ℝ 2 X W) (hK : IsCompact K)
    (hKW : ball z₀ R ×ˢ K ⊆ W) (hJsq : ∀ p ∈ ball z₀ R ×ˢ K, ∀ v, J p (J p v) = -v)
    (hu : ContDiffOn ℝ 3 u (ball z₀ R \ {z₀}))
    (hF : ∀ z ∈ ball z₀ R \ {z₀},
      fderiv ℝ u z I - X (z, u z) I = J (z, u z) (fderiv ℝ u z 1 - X (z, u z) 1))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K)
    (htame : ∀ z ∈ ball z₀ R \ {z₀}, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (z, u z) v))
    (henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ R)) :
    ∃ q ∈ K, ContinuousOn (Function.update u z₀ q) (ball z₀ R) ∧
      MapsTo (Function.update u z₀ q) (ball z₀ R) K ∧
      ∃ ε > 0, ε < R ∧ ∃ p : ℝ, 2 < p ∧
        MemLp (fderiv ℝ (Function.update u z₀ q)) (ENNReal.ofReal p)
          (volume.restrict (ball z₀ ε)) := by
  obtain ⟨q, hq, -, hcont, hmaps⟩ := exists_continuousOn_update_of_finite_energy hg hc hR hW hJ
    hX hK hKW hJsq hu hF huK htame henergy
  obtain ⟨c', J', W', K', G, hc', hW', hJ', hK', hK'W, hJsq', hG, hCR, hGK, htame', henergy', hGu,
    -⟩ := exists_graph hg hc hR hW hJ hX hK hKW hJsq hu hF huK htame henergy
  obtain ⟨q', -, -, -, ε, hε, hεR, p, hp, hmem⟩ :=
    (stdComplexSymplecticForm.prodL2 ω).exists_continuousOn_update_memLp_fderiv_of_finite_energy
      (SymplecticForm.prodL2_apply_prodL2_eq_inner
        stdComplexSymplecticForm_apply_ofComplexModule_eq_inner hg) hc'
      (half_pos hR) hW' hJ' hK' hK'W hJsq' hG hCR hGK htame' henergy'
  refine ⟨q, hq, hcont, hmaps, ε, hε, hεR.trans (half_lt_self hR), p, hp, ?_⟩
  -- Off `z₀`, the differential of `u` is the second component of the differential of its graph.
  refine (((ContinuousLinearMap.compL ℝ ℂ (WithLp 2 (ℂ × V)) V)
    (WithLp.sndL 2 ℝ ℂ V)).comp_memLp' hmem).ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (volume.ae_ne z₀)] with z hzε hzne
  have hz : z ∈ ball z₀ (R / 2) \ {z₀} := ⟨ball_subset_ball hεR.le hzε, hzne⟩
  rw [Function.comp_apply, fderiv_update_of_ne hzne, fderiv_update_of_ne hzne,
    fderiv_eq_sndL_comp hG hGu hz,
    ContinuousLinearMap.compL_apply]

end Euclidean

end TauCeti.Floer

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {W : Set ((ℝ × ℝ) × V)} {K : Set V}
  {Ω : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ} {u : ℝ × ℝ → V}

/-- The Hamiltonian one-form of a `C³` perturbation, read in the complex coordinate
`equivRealProdCLM`, is `C²`. -/
private theorem contDiffOn_hamiltonianOneForm_equivRealProdCLM (hW : IsOpen W)
    (hKs : ContDiffOn ℝ 3 (Function.uncurry Ks) W) (hKt : ContDiffOn ℝ 3 (Function.uncurry Kt) W) :
    ContDiffOn ℝ 2 (fun q : ℂ × V ↦
        ω.hamiltonianOneForm Ks Kt (equivRealProdCLM q.1) q.2 ∘L (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ))
      ((fun q : ℂ × V ↦ (equivRealProdCLM q.1, q.2)) ⁻¹' W) := by
  have h := ω.contDiffOn_hamiltonianOneForm (n := 2) (P := ℝ) (Ks := fun _ ↦ Ks)
    (Kt := fun _ ↦ Kt) (isOpen_univ.prod hW)
    (hKs.comp contDiff_snd.contDiffOn fun q hq ↦ hq.2)
    (hKt.comp contDiff_snd.contDiffOn fun q hq ↦ hq.2)
  have he : ContDiff ℝ 2 fun q : ℂ × V ↦ ((0 : ℝ), (equivRealProdCLM q.1, q.2)) :=
    contDiff_const.prodMk ((equivRealProdCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  exact (h.comp he.contDiffOn fun q hq ↦ ⟨trivial, hq⟩).clm_comp contDiffOn_const

/-- The removal of a puncture, read in the complex coordinate `y = equivRealProdCLM⁻¹ z`: a
finite-energy Floer solution on a punctured disc about `y₀` has a limit at `y₀`. -/
private theorem exists_mem_tendsto_comp_equivRealProdCLM (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w)
    (hW : IsOpen W) (hKs : ContDiffOn ℝ 3 (Function.uncurry Ks) W)
    (hKt : ContDiffOn ℝ 3 (Function.uncurry Kt) W)
    (hJ : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hK : IsCompact K) {y₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hDW : closedBall y₀ r ×ˢ K ⊆ (fun q : ℂ × V ↦ (equivRealProdCLM q.1, q.2)) ⁻¹' W)
    (hJt : ∀ y ∈ closedBall y₀ r, ∀ x ∈ K, ω.Tames (J (equivRealProdCLM y) x))
    (hu : ContDiffOn ℝ 3 (u ∘ equivRealProdCLM) (ball y₀ r \ {y₀}))
    (hfl : ∀ y ∈ ball y₀ r \ {y₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (equivRealProdCLM y) (u (equivRealProdCLM y)))
      (ω.perturbedFDeriv Ks Kt u (equivRealProdCLM y) : ℝ × ℝ →ₗ[ℝ] V))
    (huK : MapsTo (u ∘ equivRealProdCLM) (ball y₀ r \ {y₀}) K)
    (hint : IntegrableOn (fun y ↦ ω.floerEnergyDensity Ks Kt u (equivRealProdCLM y))
      (ball y₀ r)) :
    ∃ q ∈ K, Tendsto (u ∘ equivRealProdCLM) (𝓝[≠] y₀) (𝓝 q) := by
  set J' : ℂ × V → V →L[ℝ] V := fun q ↦
    (J (equivRealProdCLM q.1) q.2).toLinearMap.toContinuousLinearMap
  set X' : ℂ × V → ℂ →L[ℝ] V := fun q ↦
    ω.hamiltonianOneForm Ks Kt (equivRealProdCLM q.1) q.2 ∘L (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)
  have hD : IsCompact (closedBall y₀ r ×ˢ K) := (isCompact_closedBall y₀ r).prod hK
  have hJ' : ContDiffOn ℝ 2 J' ((fun q : ℂ × V ↦ (equivRealProdCLM q.1, q.2)) ⁻¹' W) :=
    hJ.comp ((equivRealProdCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (mapsTo_preimage _ _)
  have hX' := contDiffOn_hamiltonianOneForm_equivRealProdCLM (ω := ω) hW hKs hKt
  -- A uniform taming constant `c` and a bound `M` for `X` on the compact disc.
  obtain ⟨c, hc, hJc⟩ := hD.exists_pos_forall_mul_norm_sq_le
    (b := fun q ↦ ((ContinuousLinearMap.compL ℝ V V ℝ).flip (J' q)).comp
      ω.toBilinForm.toContinuousBilinearMap)
    (((ContinuousLinearMap.compL ℝ V V ℝ).flip.continuous.comp_continuousOn
      (hJ'.continuousOn.mono hDW)).clm_comp continuousOn_const)
    (fun q hq v hv ↦ by simpa [J'] using hJt _ hq.1 _ hq.2 v hv)
  obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn (hX'.continuousOn.mono hDW)
  have hmem : ∀ y ∈ ball y₀ r \ {y₀}, (y, (u ∘ equivRealProdCLM) y) ∈ closedBall y₀ r ×ˢ K :=
    fun y hy ↦ ⟨ball_subset_closedBall hy.1, huK hy⟩
  have htame : ∀ y ∈ ball y₀ r \ {y₀}, ∀ v,
      c * ‖v‖ ^ 2 ≤ ω v (J' (y, (u ∘ equivRealProdCLM) y) v) := fun y hy v ↦ by
    simpa [J'] using hJc _ (hmem y hy) v
  -- The energy density bounds `‖∂ₛu‖²`, so `∫ ‖∂ₛu‖²` is finite on the disc.
  have hS : MeasurableSet (ball y₀ r \ {y₀}) := measurableSet_ball.diff (measurableSet_singleton _)
  have henergy : IntegrableOn (fun y ↦ ‖fderiv ℝ (u ∘ equivRealProdCLM) y 1‖ ^ 2) (ball y₀ r) := by
    refine (integrableOn_of_le_mul_add (g := fun y ↦ ‖fderiv ℝ (u ∘ equivRealProdCLM) y 1‖ ^ 2)
      (A := 2 / c) (B := 2 * M ^ 2) hS
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
      ((((hu.continuousOn_fderiv_of_isOpen (isOpen_ball.sdiff isClosed_singleton)
        (by norm_num)).clm_apply continuousOn_const).norm.pow 2).aestronglyMeasurable hS)
      (hint.mono_set sdiff_subset) (fun _ _ ↦ by positivity) fun y hy ↦ ?_).congr_set_ae
      (sdiff_null_ae_eq_self (measure_singleton _)).symm
    rw [fderiv_comp_equivRealProdCLM_one]
    refine (ω.norm_fderiv_stdComplexLineReal_sq_le hc (htame y hy) (hfl y hy)).trans ?_
    have h := ((X' _).le_opNorm 1).trans (mul_le_mul_of_nonneg_right (hM _ (hmem y hy))
      (norm_nonneg _))
    have hXs : ‖ω.hamiltonianVectorField (Ks (equivRealProdCLM y)) (u (equivRealProdCLM y))‖ ≤
        M := by simpa [X', equivRealProdCLM_one, hamiltonianOneForm_apply] using h
    gcongr
  exact (Floer.exists_continuousOn_update_of_finite_energy hg hc hr
    (hW.preimage ((equivRealProdCLM.continuous.comp continuous_fst).prodMk continuous_snd))
    hJ' hX' hK ((prod_mono ball_subset_closedBall subset_rfl).trans hDW)
    (fun _ _ v ↦ by simp [J']) hu
    (fun y hy ↦ ω.isComplexLinearMap_perturbedFDeriv_iff_fderiv_comp_equivRealProdCLM_I_sub.1
      (hfl y hy)) huK htame
    henergy).imp fun _ h ↦ ⟨h.1, h.2.1⟩

open Classical in
/-- **A finite-energy Floer solution extends continuously across a puncture.** Let the
Hamiltonian perturbation `(Ks, Kt)` be `C³` and `J(z, x)` be `C²` on an open set
`W ⊆ (ℝ × ℝ) × V` containing `Ω × K`, for an open `Ω ∋ z₀` and a compact `K ⊆ V`, with `J(z, x)`
tamed by `ω` on `Ω × K`. Let `u` be a `C³` solution of the Floer equation `(du - X)^{0,1} = 0`
for the Hamiltonian one-form `X = ds ⊗ X_{Ks} + dt ⊗ X_{Kt}` on `Ω \ {z₀}`, with image in `K` and
integrable Floer energy density `ω(∂ₛu - X_{Ks}, ∂ₜu - X_{Kt})`. Then `u` has a limit `q ∈ K` at
`z₀`, and updating `u` at `z₀` to `q` gives a continuous map on `Ω` with image in `K`.

The fixed structure `J₀` identifies the given inner product with a symplectic metric. No
regularity at `z₀` is assumed or concluded beyond continuity. -/
theorem exists_continuousOn_update_of_floer (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w)
    (hW : IsOpen W) (hKs : ContDiffOn ℝ 3 (Function.uncurry Ks) W)
    (hKt : ContDiffOn ℝ 3 (Function.uncurry Kt) W)
    (hJ : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hΩKW : Ω ×ˢ K ⊆ W) (hz₀ : z₀ ∈ Ω)
    (hJt : ∀ z ∈ Ω, ∀ x ∈ K, ω.Tames (J z x)) (hu : ContDiffOn ℝ 3 u (Ω \ {z₀}))
    (hfl : ∀ z ∈ Ω \ {z₀}, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv Ks Kt u z : ℝ × ℝ →ₗ[ℝ] V))
    (huK : MapsTo u (Ω \ {z₀}) K) (henergy : IntegrableOn (ω.floerEnergyDensity Ks Kt u) Ω) :
    ∃ q ∈ K, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧ ContinuousOn (Function.update u z₀ q) Ω ∧
      MapsTo (Function.update u z₀ q) Ω K := by
  set L := equivRealProdCLM
  set y₀ := L.symm z₀
  -- A disc about `y₀ = L⁻¹ z₀` inside `L⁻¹ Ω`, in the complex coordinate.
  obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hΩ.preimage L.continuous).mem_nhds (show L y₀ ∈ Ω by simpa [y₀] using hz₀))
  have hmaps : MapsTo L (ball y₀ r \ {y₀}) (Ω \ {z₀}) := fun y hy ↦
    ⟨hrΩ (ball_subset_closedBall hy.1), fun h ↦ hy.2 (by
      simpa [y₀] using congrArg L.symm (mem_singleton_iff.1 h))⟩
  have hint : IntegrableOn (fun y ↦ ω.floerEnergyDensity Ks Kt u (L y)) (ball y₀ r) :=
    ((volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      measurableEquivRealProd.measurableEmbedding).2 henergy).mono_set
        fun y hy ↦ hrΩ (ball_subset_closedBall hy)
  obtain ⟨q, hqK, hlim⟩ := exists_mem_tendsto_comp_equivRealProdCLM hg hW hKs hKt hJ hK hr
    (fun q hq ↦ hΩKW ⟨hrΩ hq.1, hq.2⟩) (fun y hy ↦ hJt _ (hrΩ hy))
    (hu.comp L.contDiff.contDiffOn hmaps)
    (fun y hy ↦ hfl _ (hmaps hy)) (huK.comp hmaps) hint
  -- Back to the real coordinates `ℝ × ℝ`.
  have hlimu : Tendsto u (𝓝[≠] z₀) (𝓝 q) := by
    have hmap : map L (𝓝[≠] y₀) = 𝓝[≠] z₀ := by
      simpa [y₀] using L.toHomeomorph.map_punctured_nhds_eq y₀
    rw [← hmap, tendsto_map'_iff]
    exact hlim
  refine ⟨q, hqK, hlimu, continuousOn_update_iff.mpr ⟨hu.continuousOn, fun _ ↦
    hlimu.mono_left (nhdsWithin_mono _ (sdiff_subset_compl _ _))⟩, fun y hy ↦ ?_⟩
  rcases eq_or_ne y z₀ with rfl | hyz
  · simpa using hqK
  · simpa [Function.update_of_ne hyz] using huK ⟨hy, hyz⟩

end TauCeti.SymplecticForm
