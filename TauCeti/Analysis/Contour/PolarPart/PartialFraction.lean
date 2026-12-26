/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.PolarPart.SimplePole
public import TauCeti.Analysis.Contour.Residue.SimplePole
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Normed.Field.AtInfinity
import Mathlib.Topology.DiscreteSubset

/-!
# Partial fractions for functions with finitely many poles

A function on `ℂ` that is holomorphic away from a finite set `S`, meromorphic at the points of
`S`, and tends to `0` at infinity is the sum of its principal parts: off `S`, `f` is the sum over
`s ∈ S` of its canonical polar parts `meromorphicPolarPartAt`, the Laurent tails
`∑ k, c s k / (z - s) ^ (k + 1)` (`TauCeti.Contour.eqOn_meromorphicPolarPartTotal`). With poles of
order at most `N`, the tails can be written with `N` coefficients each. For at most simple poles
this reads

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
* `TauCeti.sum_eq_zero_of_tendsto_pow_three_mul` -- if `z³` times a partial-fraction sum with at
  most double poles tends to `0` at infinity, the coefficients of `1/z²` and `1/z³` vanish.
* `TauCeti.Contour.eqOn_meromorphicPolarPartTotal` -- a function with finitely many poles that
  tends to `0` at infinity is the sum of its canonical polar parts.
* `TauCeti.Contour.eqOn_sum_residue_div_sub` -- a function with finitely many at most simple poles
  that tends to `0` at infinity is the sum of its principal parts.
* `TauCeti.Contour.eqOn_sum_div_sub_of_tendsto` -- the same with prescribed residues, stated
  through the limits of `(z - s) * f z`; `TauCeti.Contour.eqOn_sum_div_sub_of_tendsto_of_injective`
  indexes the poles by an injective family `a i`, and
  `TauCeti.Contour.tendsto_mul_cobounded_of_eqOn_sum_div_sub` recovers the sum of the
  coefficients as the limit of `z * f z` at infinity.
* `TauCeti.Contour.eqOn_sum_div_sub_iff` -- the resulting characterization of the functions
  `z ↦ ∑ s ∈ S, c s / (z - s)` off `S`.
* `TauCeti.Contour.eq_of_eqOn_sum_div_sub` -- two such sums with the same distinct poles that agree
  on a set accumulating at every pole have the same coefficients.
* `TauCeti.Contour.exists_eqOn_sum_sum_div_sub_pow` -- with poles of order at most `N`, the same
  sum written with `N` coefficients at each pole, `∑ k < N, c s k / (z - s) ^ (k + 1)`.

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

/-- **Decay of a partial-fraction sum with double poles.** If
`z³ ∑ (B(c)/(z - c)² + C(c)/(z - c)) → 0` as `z → ∞`, then the coefficients of `1/z²` and `1/z³`
in its expansion vanish: `∑ (B(c) + c C(c)) = 0` and `∑ (2 c B(c) + c² C(c)) = 0`. (So does the
coefficient `∑ C(c)` of `1/z`.) -/
theorem sum_eq_zero_of_tendsto_pow_three_mul {A : Finset ℂ} {B C : ℂ → ℂ} {g : ℂ → ℂ}
    (h : ∀ z ∉ A, g z = ∑ c ∈ A, (B c / (z - c) ^ 2 + C c / (z - c)))
    (hg : Tendsto (fun z => z ^ 3 * g z) (cobounded ℂ) (𝓝 0)) :
    ∑ c ∈ A, (B c + c * C c) = 0 ∧ ∑ c ∈ A, (2 * c * B c + c ^ 2 * C c) = 0 := by
  have hi (c : ℂ) : Tendsto (fun z : ℂ => (z - c)⁻¹) (cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded c)
  let E (c z : ℂ) : ℂ :=
    (1 + c * (z - c)⁻¹) * ((2 * c + c ^ 2 * (z - c)⁻¹) * B c + c ^ 2 * C c)
  have hE : Tendsto (fun z => ∑ c ∈ A, E c z) (cobounded ℂ)
      (𝓝 (∑ c ∈ A, (2 * c * B c + c ^ 2 * C c))) := by
    refine tendsto_finsetSum A fun c _ => ?_
    have := (((hi c).const_mul c).const_add 1).mul
      (((((hi c).const_mul (c ^ 2)).const_add (2 * c)).mul_const (B c)).add_const (c ^ 2 * C c))
    simpa only [mul_zero, add_zero, one_mul] using this
  set S₀ := ∑ c ∈ A, C c
  set S₁ := ∑ c ∈ A, (B c + c * C c)
  -- The expansion `z³ g(z) = z (z S₀ + S₁) + ∑ E(c, z)`.
  have hexp : ∀ᶠ z in cobounded ℂ, z ^ 3 * g z = z * (z * S₀ + S₁) + ∑ c ∈ A, E c z := by
    filter_upwards [isBounded_def.mp A.finite_toSet.isBounded] with z hz
    rw [mul_add, ← mul_assoc, ← sq, h z hz, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c hc => ?_
    have : z - c ≠ 0 := sub_ne_zero.2 fun e => hz (e ▸ hc)
    simp only [E]
    field_simp
    ring
  -- `z (z S₀ + S₁)` has a finite limit at infinity, so `z S₀ + S₁ → 0`, hence `S₀ = S₁ = 0`.
  have h₂ : Tendsto (fun z => z * (z * S₀ + S₁)) (cobounded ℂ)
      (𝓝 (0 - ∑ c ∈ A, (2 * c * B c + c ^ 2 * C c))) :=
    (hg.sub hE).congr' (hexp.mono fun z he => by rw [he]; ring)
  have h₃ : Tendsto (fun z => z * S₀) (cobounded ℂ) (𝓝 (0 - S₁)) :=
    ((tendsto_zero_of_tendsto_mul_cobounded le_rfl h₂).sub_const S₁).congr fun z => by ring
  have h₀ : S₀ = 0 := tendsto_nhds_unique tendsto_const_nhds
    (tendsto_zero_of_tendsto_mul_cobounded le_rfl h₃)
  have h₁ : S₁ = 0 := by
    have h₄ := tendsto_nhds_unique tendsto_const_nhds (h₃.congr fun z => by rw [h₀, mul_zero])
    linear_combination h₄
  refine ⟨h₁, tendsto_nhds_unique hE (hg.congr' ?_)⟩
  filter_upwards [hexp] with z he
  rw [he, h₀, h₁, mul_zero, zero_add, mul_zero, zero_add]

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

/-- **Partial fractions.** If `f` is holomorphic off a finite set `S`, meromorphic at each point
of `S` and tends to `0` at infinity, then off `S` it is the sum of its canonical principal parts,
`f z = ∑ s ∈ S, meromorphicPolarPartAt (hmero s _) z`.

Points of `S` at which `f` is analytic are allowed; their polar parts vanish. -/
theorem eqOn_meromorphicPolarPartTotal {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : DifferentiableOn ℂ f (↑S)ᶜ) (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (hlim : Tendsto f (cobounded ℂ) (𝓝 0)) :
    EqOn f (meromorphicPolarPartTotal hmero) (↑S)ᶜ := by
  rw [compl_eq_univ_sdiff] at hf
  let D := PolarPartDecomposition.ofMeromorphic hf hmero
  -- The total polar part tends to `0` at infinity.
  have hP0 : Tendsto (meromorphicPolarPartTotal hmero) (cobounded ℂ) (𝓝 0) := by
    have h := tendsto_finsetSum S.attach fun s _ => tendsto_finsetSum Finset.univ fun k _ =>
      ((tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded (s : ℂ))).pow
        ((k : Fin (meromorphicPolarOrderAt f s)).val + 1)).const_mul
        (meromorphicPolarCoeffAt (hmero s s.property) k)
    simpa [funext (meromorphicPolarPartTotal_eq_sum hmero), meromorphicPolarPartAt_eq_sum,
      div_eq_mul_inv, inv_pow] using h
  -- So the entire analytic remainder tends to `0` at infinity, and vanishes by Liouville.
  have hD0 : Tendsto D.analyticRemainder (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    have h := hlim.sub hP0
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [isBounded_def.mp S.finite_toSet.isBounded] with z hz
    exact (PolarPartDecomposition.ofMeromorphic_analyticRemainder hz).symm
  intro z hz
  have h := PolarPartDecomposition.ofMeromorphic_analyticRemainder (hf := hf) (hMero := hmero) hz
  rw [(differentiableOn_univ.mp D.analyticRemainder_differentiableOn).apply_eq_of_tendsto_cocompact
    z hD0] at h
  exact sub_eq_zero.1 h.symm

/-- **Partial fractions for simple poles.** If `f` is holomorphic off a finite set `S`, has at
most a simple pole at each point of `S` and tends to `0` at infinity, then off `S` it is the sum of
its principal parts, `f z = ∑ s ∈ S, residue f s / (z - s)`.

Points of `S` at which `f` is analytic are allowed; their residues vanish. -/
theorem eqOn_sum_residue_div_sub {f : ℂ → ℂ} {S : Finset ℂ}
    (hf : DifferentiableOn ℂ f (↑S)ᶜ) (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (horder : ∀ s ∈ S, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s)
    (hlim : Tendsto f (cobounded ℂ) (𝓝 0)) :
    EqOn f (fun z => ∑ s ∈ S, residue f s / (z - s)) (↑S)ᶜ := by
  intro z hz
  rw [eqOn_meromorphicPolarPartTotal hf hmero hlim hz, meromorphicPolarPartTotal_eq_sum]
  dsimp only
  rw [← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [meromorphicPolarPartAt_eq_sum, sum_fin_div_pow_eq_sum_range
    (meromorphicPolarOrderAt_le_iff (k := 1).2 (horder s s.property)), Finset.sum_range_one,
    zero_add, pow_one]
  congr 1
  rcases Nat.eq_zero_or_pos (meromorphicPolarOrderAt f s) with h0 | hpos
  · rw [dite_eq_right (by omega), eq_comm]
    refine residue_eq_zero_of_meromorphicOrderAt_nonneg (hmero s s.property) ?_
    simpa [h0] using neg_meromorphicPolarOrderAt_le f s
  · rw [dite_eq_left hpos, meromorphicPolarCoeffAt_zero_eq_residue]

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

/-- **Partial fractions with prescribed residues, for an injective family of poles.** If `f` is
holomorphic off the distinct points `a i`, `(z - a i) * f z → c i` as `z → a i` for each `i`, and
`f` tends to `0` at infinity, then `f z = ∑ i, c i / (z - a i)` for every `z` off the poles. -/
theorem eqOn_sum_div_sub_of_tendsto_of_injective {ι : Type*} [Fintype ι] {a : ι → ℂ}
    (ha : Function.Injective a) {c : ι → ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (range a)ᶜ)
    (hpole : ∀ i, Tendsto (fun z => (z - a i) * f z) (𝓝[≠] a i) (𝓝 (c i)))
    (hlim : Tendsto f (cobounded ℂ) (𝓝 0)) :
    EqOn f (fun z => ∑ i, c i / (z - a i)) (range a)ᶜ := by
  classical
  have hS : (↑(Finset.univ.image a) : Set ℂ) = range a := by simp
  have h := eqOn_sum_div_sub_of_tendsto (S := Finset.univ.image a) (c := Function.extend a c 0)
    (hS ▸ hf) (fun s hs => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
      simpa [ha.extend_apply] using hpole i) hlim
  intro z hz
  rw [h (hS ▸ hz)]
  dsimp only
  rw [Finset.sum_image fun i _ j _ hij => ha hij]
  simp [ha.extend_apply]

/-- If `f` agrees off the poles with the partial-fraction sum `z ↦ ∑ i, c i / (z - a i)`, then
`z * f z` tends to the sum `∑ i, c i` of the coefficients at infinity. -/
theorem tendsto_mul_cobounded_of_eqOn_sum_div_sub {ι : Type*} [Fintype ι] {a c : ι → ℂ}
    {f : ℂ → ℂ} (hf : EqOn f (fun z => ∑ i, c i / (z - a i)) (range a)ᶜ) :
    Tendsto (fun z => z * f z) (cobounded ℂ) (𝓝 (∑ i, c i)) := by
  refine (tendsto_mul_sum_div_sub_cobounded (S := Finset.univ) a c).congr' ?_
  filter_upwards [isBounded_def.mp (finite_range a).isBounded] with z hz
  rw [hf hz]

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
`0` at infinity, then off `S` it is the sum of its principal parts written with `N` coefficients
each: `f z = ∑ s ∈ S, ∑ k < N, c s k / (z - s) ^ (k + 1)`. The coefficients are those of
`TauCeti.Contour.eqOn_meromorphicPolarPartTotal`, padded with zeros. -/
theorem exists_eqOn_sum_sum_div_sub_pow {f : ℂ → ℂ} {S : Finset ℂ} {N : ℕ}
    (hf : DifferentiableOn ℂ f (↑S)ᶜ) (hmero : ∀ s ∈ S, MeromorphicAt f s)
    (horder : ∀ s ∈ S, ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s)
    (hlim : Tendsto f (cobounded ℂ) (𝓝 0)) :
    ∃ c : ℂ → ℕ → ℂ,
      EqOn f (fun z => ∑ s ∈ S, ∑ k ∈ Finset.range N, c s k / (z - s) ^ (k + 1)) (↑S)ᶜ := by
  classical
  refine ⟨fun s k => if hs : s ∈ S then if hk : k < meromorphicPolarOrderAt f s then
    meromorphicPolarCoeffAt (hmero s hs) ⟨k, hk⟩ else 0 else 0, fun z hz => ?_⟩
  rw [eqOn_meromorphicPolarPartTotal hf hmero hlim hz, meromorphicPolarPartTotal_eq_sum]
  dsimp only
  rw [← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [meromorphicPolarPartAt_eq_sum,
    sum_fin_div_pow_eq_sum_range (meromorphicPolarOrderAt_le_iff.2 (horder s s.property))]
  simp only [s.property, ↓reduceDIte]

end TauCeti.Contour

end
