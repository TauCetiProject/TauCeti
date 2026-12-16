/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.PolarPart.SimplePole
public import TauCeti.Analysis.Contour.Residue.SimplePole
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.DiscreteSubset

/-!
# Partial fractions for functions with finitely many simple poles

A function on `ℂ` that is holomorphic away from a finite set `S`, has at most simple poles at the
points of `S`, and tends to `0` at infinity is the sum of its principal parts:

`f z = ∑ s ∈ S, residue f s / (z - s)` for `z ∉ S`.

The residues can be prescribed through the elementary limits `(z - s) * f z → c s`. A
punctured limit of this kind already makes `f` meromorphic with at most a simple pole at `s`
(`TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul`), so the identification needs no meromorphy
hypothesis.
Conversely, every such sum is holomorphic off `S`, has these limits and tends to `0` at infinity.
This gives the characterization `eqOn_sum_div_sub_iff`.
The same limits show that the coefficients of such a sum are determined by its values on any set
accumulating at every pole.

This is how one identifies a function from its singularities and its behaviour at infinity. For
example, the pre-Schwarzian derivative `F'' / F'` of a conformal map `F` from the upper half-plane
onto a polygon continues by reflection to `ℂ` minus the prevertices. There it has simple poles
whose residues are determined by the interior angles, and it tends to `0` at infinity. So the
characterization identifies it with the Schwarz--Christoffel expression
`∑ i, e i / (z - a i)`, which is the derivation of the Schwarz--Christoffel formula.

## Main results

* `Finset.differentiableOn_sum_div_sub`, `Finset.tendsto_sum_div_sub_cobounded`
  and `TauCeti.Contour.tendsto_sub_mul_sum_div_sub` -- the sum `z ↦ ∑ s ∈ S, c s / (z - s)` is
  holomorphic off `S`, tends to `0` at infinity and has the limit `c s` of `(z - s) * _` at `s`.
* `TauCeti.Contour.eqOn_sum_residue_div_sub` -- a function with finitely many at most simple poles
  that tends to `0` at infinity is the sum of its principal parts.
* `TauCeti.Contour.eqOn_sum_div_sub_of_tendsto` -- the same with prescribed residues, stated
  through the limits of `(z - s) * f z`.
* `TauCeti.Contour.eqOn_sum_div_sub_iff` -- the resulting characterization of the functions
  `z ↦ ∑ s ∈ S, c s / (z - s)` off `S`.
* `TauCeti.Contour.eq_of_eqOn_sum_div_sub` -- two such sums with the same distinct poles that agree
  on a set accumulating at every pole have the same coefficients.
* `TauCeti.Contour.exists_eqOn_sum_sum_div_sub_pow` -- a function with finitely many poles of
  order at most `N` that tends to `0` at infinity is the sum of its principal parts
  `∑ k < N, c s k / (z - s) ^ (k + 1)`.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 4, Section 3.1 (Liouville's theorem), and Ch. 6, Section 2
  (the derivation of the Schwarz--Christoffel formula).
-/

public section

noncomputable section

open Bornology Filter Set Topology

/-! ### The partial-fraction sum -/

namespace Finset

/-- The partial-fraction sum `z ↦ ∑ s ∈ S, c s / (z - s)` is holomorphic off `S`. -/
theorem differentiableOn_sum_div_sub (S : Finset ℂ) (c : ℂ → ℂ) :
    DifferentiableOn ℂ (fun z => ∑ s ∈ S, c s / (z - s)) (↑S)ᶜ := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.fun_sum fun s hs => ?_)
  refine (differentiableAt_const _).div (differentiableAt_id.sub_const s) (sub_ne_zero.2 ?_)
  rintro rfl
  exact hz hs

/-- The partial-fraction sum `z ↦ ∑ s ∈ S, c s / (z - s)` tends to `0` at infinity. -/
theorem tendsto_sum_div_sub_cobounded (S : Finset ℂ) (c : ℂ → ℂ) :
    Tendsto (fun z => ∑ s ∈ S, c s / (z - s)) (cobounded ℂ) (𝓝 0) := by
  have h := tendsto_finsetSum S fun s _ =>
    (tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded s)).const_mul (c s)
  simpa [div_eq_mul_inv] using h

end Finset

namespace TauCeti

/-- Multiplying a finite partial-fraction sum by `z` at infinity recovers the sum of its
coefficients. The poles may be indexed with repetitions. -/
theorem tendsto_mul_sum_div_sub_cobounded {ι : Type*} {S : Finset ι} (a c : ι → ℂ) :
    Tendsto (fun z : ℂ => z * ∑ i ∈ S, c i / (z - a i)) (cobounded ℂ)
      (𝓝 (∑ i ∈ S, c i)) := by
  simp_rw [Finset.mul_sum]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hlim : Tendsto (fun z : ℂ => c i * (1 - a i * z⁻¹)⁻¹) (cobounded ℂ)
      (𝓝 (c i * (1 - a i * 0)⁻¹)) :=
    ((((tendsto_inv₀_cobounded (α := ℂ)).const_mul _).const_sub 1).inv₀ (by simp)).const_mul _
  simp only [mul_zero, sub_zero, inv_one, mul_one] at hlim
  apply hlim.congr'
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖a i‖] with z hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hz)
  have hza : z - a i ≠ 0 := sub_ne_zero.mpr fun h => by simp [h] at hz
  field_simp

end TauCeti

namespace TauCeti.Contour

/-- At a point `s ∈ S`, the partial-fraction sum `z ↦ ∑ t ∈ S, c t / (z - t)` has residue
`c s` in the sense of the elementary limit: `(z - s) * ∑ t ∈ S, c t / (z - t) → c s`. -/
theorem tendsto_sub_mul_sum_div_sub {S : Finset ℂ} (c : ℂ → ℂ) {s : ℂ} (hs : s ∈ S) :
    Tendsto (fun z => (z - s) * ∑ t ∈ S, c t / (z - t)) (𝓝[≠] s) (𝓝 (c s)) := by
  -- The terms with `t ≠ s` are continuous at `s`, so `(z - s)` kills them in the limit.
  have hrest : Tendsto (fun z => ∑ t ∈ S.erase s, c t / (z - t)) (𝓝 s)
      (𝓝 (∑ t ∈ S.erase s, c t / (s - t))) :=
    tendsto_finsetSum _ fun t ht =>
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.2 (Finset.ne_of_mem_erase ht).symm)).tendsto
  have hlin : Tendsto (fun z : ℂ => z - s) (𝓝[≠] s) (𝓝 0) := by
    simpa using ((continuous_sub_right s).tendsto s).mono_left nhdsWithin_le_nhds
  have hlim := (tendsto_const_nhds (x := c s)).add
    (hlin.mul (hrest.mono_left nhdsWithin_le_nhds))
  rw [zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← Finset.add_sum_erase S _ hs, mul_add, mul_div_cancel₀ _ (sub_ne_zero.2 hz)]

/-- For a sum indexed by an injective family of poles `a i`, the product
`(z - a j) * ∑ i, c i / (z - a i)` tends to `c j` as `z → a j`. -/
theorem tendsto_sub_mul_sum_div_sub_of_injective {ι : Type*} [Fintype ι] {a : ι → ℂ}
    (ha : Function.Injective a) (c : ι → ℂ) (j : ι) :
    Tendsto (fun z => (z - a j) * ∑ i, c i / (z - a i)) (𝓝[≠] a j) (𝓝 (c j)) := by
  classical
  have hsum (z : ℂ) : ∑ i, c i / (z - a i) =
      ∑ s ∈ Finset.univ.image a, Function.extend a c 0 s / (z - s) := by
    rw [Finset.sum_image fun i _ k _ h => ha h]
    simp [ha.extend_apply]
  simp_rw [hsum]
  simpa [ha.extend_apply] using
    tendsto_sub_mul_sum_div_sub (Function.extend a c 0) (Finset.mem_image_of_mem a
      (Finset.mem_univ j))

/-- **Uniqueness of partial-fraction coefficients.** Two partial-fraction sums with the same
distinct poles `a i` that agree on a set accumulating at every pole have the same
coefficients. -/
theorem eq_of_eqOn_sum_div_sub {ι : Type*} [Fintype ι] {a : ι → ℂ}
    (ha : Function.Injective a) {c d : ι → ℂ} {s : Set ℂ} (hs : ∀ i, AccPt (a i) (𝓟 s))
    (h : EqOn (fun z => ∑ i, c i / (z - a i)) (fun z => ∑ i, d i / (z - a i)) s) :
    c = d := by
  funext j
  have := accPt_principal_iff_nhdsWithin.mp (hs j)
  have hle : 𝓝[s \ {a j}] a j ≤ 𝓝[≠] a j := nhdsWithin_mono _ fun _ hz => hz.2
  refine tendsto_nhds_unique ((tendsto_sub_mul_sum_div_sub_of_injective ha c j).mono_left hle)
    (((tendsto_sub_mul_sum_div_sub_of_injective ha d j).mono_left hle).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact congrArg ((z - a j) * ·) (h hz.1).symm

/-! ### Identification by Liouville's theorem -/

/-- **Partial fractions for simple poles.** If `f` is holomorphic off a finite set `S`, has at
most a simple pole at each point of `S` and tends to `0` at infinity, then off `S` it is the sum of
its principal parts, `f z = ∑ s ∈ S, residue f s / (z - s)`.

Points of `S` at which `f` is analytic are allowed; their residues vanish. -/
theorem eqOn_sum_residue_div_sub {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : DifferentiableOn ℂ f (↑S)ᶜ) (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (horder : ∀ s ∈ S, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s)
    (hlim : Tendsto f (cobounded ℂ) (𝓝 0)) :
    EqOn f (fun z => ∑ s ∈ S, residue f s / (z - s)) (↑S)ᶜ := by
  rw [compl_eq_univ_sdiff] at hf ⊢
  obtain ⟨g, hg, hfg⟩ := exists_simplePoleDecomposition hf hmero horder
  -- The entire remainder `g` agrees with `f` minus the principal parts near infinity.
  have hgf : (fun z => f z - ∑ s ∈ S, residue f s / (z - s)) =ᶠ[cobounded ℂ] g := by
    filter_upwards [isBounded_def.mp S.finite_toSet.isBounded] with z hz
    rw [hfg z (by rwa [← compl_eq_univ_sdiff]), add_sub_cancel_right]
  have hg0 : Tendsto g (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    simpa using (hlim.sub (S.tendsto_sum_div_sub_cobounded (residue f))).congr' hgf
  intro z hz
  rw [hfg z hz, (differentiableOn_univ.mp hg).apply_eq_of_tendsto_cocompact z hg0, zero_add]

/-- **Partial fractions with prescribed residues.** If `f` is holomorphic off a finite set `S`,
`(z - s) * f z → c s` as `z → s` for each `s ∈ S`, and `f` tends to `0` at infinity, then
`f z = ∑ s ∈ S, c s / (z - s)` for every `z ∉ S`. -/
theorem eqOn_sum_div_sub_of_tendsto {f : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (↑S)ᶜ)
    (hpole : ∀ s ∈ S, Tendsto (fun z => (z - s) * f z) (𝓝[≠] s) (𝓝 (c s)))
    (hlim : Tendsto f (cobounded ℂ) (𝓝 0)) :
    EqOn f (fun z => ∑ s ∈ S, c s / (z - s)) (↑S)ᶜ := by
  have hopen : IsOpen (↑S : Set ℂ)ᶜ := S.finite_toSet.isClosed.isOpen_compl
  have hmero (s : ℂ) (hs : s ∈ S) : MeromorphicAt f s := by
    refine meromorphicAt_of_tendsto_sub_mul ?_ (hpole s hs)
    filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp
      (compl_finite_mem_codiscreteWithin S.finite_toSet) s] with z hz
    exact hf.differentiableAt (hopen.mem_nhds hz)
  intro z hz
  rw [eqOn_sum_residue_div_sub hf hmero
    (fun s hs => neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul (hpole s hs))
    hlim hz]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [residue_eq_of_tendsto_sub_mul (hmero s hs) (hpole s hs)]

/-- **Characterization of partial-fraction sums.** Off a finite set `S`, a function `f` agrees
with `z ↦ ∑ s ∈ S, c s / (z - s)` if and only if it is holomorphic off `S`, satisfies
`(z - s) * f z → c s` as `z → s` for each `s ∈ S`, and tends to `0` at infinity. -/
theorem eqOn_sum_div_sub_iff {f : ℂ → ℂ} {S : Finset ℂ} {c : ℂ → ℂ} :
    EqOn f (fun z => ∑ s ∈ S, c s / (z - s)) (↑S)ᶜ ↔
      DifferentiableOn ℂ f (↑S)ᶜ ∧
        (∀ s ∈ S, Tendsto (fun z => (z - s) * f z) (𝓝[≠] s) (𝓝 (c s))) ∧
        Tendsto f (cobounded ℂ) (𝓝 0) := by
  refine ⟨fun h => ⟨(S.differentiableOn_sum_div_sub c).congr h, fun s hs => ?_, ?_⟩,
    fun ⟨hf, hpole, hlim⟩ => eqOn_sum_div_sub_of_tendsto hf hpole hlim⟩
  · refine (tendsto_sub_mul_sum_div_sub c hs).congr' ?_
    filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp
      (compl_finite_mem_codiscreteWithin S.finite_toSet) s] with z hz
    rw [h hz]
  · refine (S.tendsto_sum_div_sub_cobounded c).congr' ?_
    filter_upwards [isBounded_def.mp S.finite_toSet.isBounded] with z hz
    exact (h hz).symm

/-- **Partial fractions for poles of bounded order.** If `f` is holomorphic off a finite set `S`,
has a pole of order at most `N` at each point of `S` (meromorphic order at least `-N`) and tends to
`0` at infinity, then off `S` it is the sum of its principal parts:
`f z = ∑ s ∈ S, ∑ k < N, c s k / (z - s) ^ (k + 1)` for some coefficients `c`.

Points of `S` at which `f` is analytic are allowed; their coefficients may be taken to be `0`. -/
theorem exists_eqOn_sum_sum_div_sub_pow {f : ℂ → ℂ} {S : Finset ℂ} {N : ℕ}
    (hf : DifferentiableOn ℂ f (↑S)ᶜ) (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (horder : ∀ s ∈ S, ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s)
    (hlim : Tendsto f (cobounded ℂ) (𝓝 0)) :
    ∃ c : ℂ → ℕ → ℂ,
      EqOn f (fun z => ∑ s ∈ S, ∑ k ∈ Finset.range N, c s k / (z - s) ^ (k + 1)) (↑S)ᶜ := by
  choose! c g hg hfg using fun s hs =>
    exists_laurent_data_of_neg_le_meromorphicOrderAt (hmero s hs) (horder s hs)
  set P : ℂ → ℂ := fun z => ∑ s ∈ S, ∑ k ∈ Finset.range N, c s k / (z - s) ^ (k + 1)
  refine ⟨c, ?_⟩
  -- The sum of the principal parts is holomorphic off `S` and tends to `0` at infinity.
  have hterm (t : ℂ) (k : ℕ) {z : ℂ} (hz : z ≠ t) :
      AnalyticAt ℂ (fun z => c t k / (z - t) ^ (k + 1)) z :=
    analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow _)
      (pow_ne_zero _ (sub_ne_zero.2 hz))
  have hPd : DifferentiableOn ℂ P (↑S)ᶜ := fun z hz =>
    (Finset.analyticAt_fun_sum _ fun s hs => Finset.analyticAt_fun_sum _ fun k _ =>
      hterm s k (z := z) fun h => hz (h ▸ Finset.mem_coe.2 hs))
      |>.differentiableAt.differentiableWithinAt
  have hP0 : Tendsto P (cobounded ℂ) (𝓝 0) := by
    have h := tendsto_finsetSum S fun s _ => tendsto_finsetSum (Finset.range N) fun k _ =>
      ((tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded s)).pow (k + 1)).const_mul
        (c s k)
    simpa [P, div_eq_mul_inv, inv_pow] using h
  -- Near `s ∈ S`, `f - P` is the analytic part of `f` at `s` minus the other principal parts.
  have hrem : ∀ s ∈ univ ∩ (↑S : Set ℂ), ∃ G : ℂ → ℂ, AnalyticAt ℂ G s ∧ f - P =ᶠ[𝓝[≠] s] G := by
    rintro s ⟨-, hs⟩
    refine ⟨fun z => g s z - ∑ t ∈ S.erase s, ∑ k ∈ Finset.range N, c t k / (z - t) ^ (k + 1),
      (hg s hs).sub (Finset.analyticAt_fun_sum _ fun t ht => Finset.analyticAt_fun_sum _
        fun k _ => hterm t k (Finset.ne_of_mem_erase ht).symm), ?_⟩
    filter_upwards [hfg s hs] with z hz
    simp only [Pi.sub_apply, P]
    rw [← Finset.add_sum_erase S _ hs, hz]
    ring
  -- So `f - P` extends to an entire function, which vanishes by Liouville's theorem.
  obtain ⟨H, hH, hfH⟩ := exists_differentiableOn_eqOn_of_analyticAt_nhdsNE
    (compl_finite_mem_codiscreteWithin S.finite_toSet)
    (by rw [← compl_eq_univ_sdiff]; exact hf.sub hPd) hrem
  have hH0 : Tendsto H (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    have h := hlim.sub hP0
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [isBounded_def.mp S.finite_toSet.isBounded] with z hz
    exact hfH ⟨mem_univ z, hz⟩
  intro z hz
  have h := hfH ⟨mem_univ z, hz⟩
  rwa [(differentiableOn_univ.mp hH).apply_eq_of_tendsto_cocompact z hH0, Pi.sub_apply,
    sub_eq_zero] at h

end TauCeti.Contour

end
