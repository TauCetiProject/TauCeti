/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Monodromy
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.SingleValued
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity
import TauCeti.GroupTheory.GroupAction.Closure

/-!
# Branch independence of Zagier's single-valued polylogarithms

Zagier's single-valued polylogarithm `Lₙ` (`TauCeti.Polylog.singleValued`) is defined from the
principal polylogarithms, with their lower boundary values on the cut `(1, ∞)`, as the parity
projection `πₙ` (real part for odd `n`, imaginary part for even `n`) of the Bernoulli sum
`∑_{k < n} cₖ Li_{n - k}(z) log^k |z|`. This file proves that the same combination, formed from
*any* determination of the polylogarithms obtained by analytic continuation of the tower
`(Log, Li₁, …, Liₙ)` from `1 / 2` along a path in `ℂ ∖ {0, 1}`, is `Lₙ` at the endpoint. Thus `Lₙ`
is a genuinely single-valued function on `ℂ ∖ {0, 1}`, and the principal choice in its definition,
including the lower boundary values on the cut, is the value of every branch.

The proof runs on the universal cover, where `TauCeti.Polylog.polylogBranch` collects all
determinations of the tower at once.

* The projected combination is invariant under the fundamental group. Its generators `periph0` and
  `periph1` act on the tower by `TauCeti.Polylog.polylogBranch_smul`: the loop about `0` only
  changes the logarithm, which the combination does not use, while the loop about `1` changes
  `Li_{n - k}` by `2πi L^{n - k - 1} / (n - k - 1)!`, `L` being the continued logarithm. Since
  `Re L = log |z|` on every branch (`TauCeti.Polylog.polylogBranch_zero_re`), the resulting defect
  has vanishing parity projection by the Bernoulli cancellation
  `TauCeti.Polylog.ite_odd_re_im_sum_bernoulliCoeff_mul_pow_div_factorial_eq_zero`.
* Off the cut, `1 / 2` is joined to the endpoint inside the principal domain minus `0`
  (`Complex.isPathConnected_setOf_ne_zero_and_one_sub_mem_slitPlane`), so some
  point of each fibre carries the principal values
  (`TauCeti.Polylog.polylogBranch_eq_polylog_of_one_sub_mem_slitPlane`), and the group acts
  transitively on fibres.
* On the cut, the projected combination is continuous on the cover, and `Lₙ` is continuous from
  the closed lower half-plane. As the projection of the cover is open, points over the open lower
  half-plane accumulate at every point over the cut, and the two limits agree.

As a consequence `Lₙ` is continuous at every point of `ℂ ∖ {0, 1}`, across the cut included,
although every principal `Liⱼ` with `j ≥ 1` jumps there.

The statements hold in every weight `n`, with no lower bound: in weight zero both sides vanish,
and in weight one the combination is `Re Li₁ = -log |1 - z|`.

## Main results

* `TauCeti.Polylog.polylogBranch_zero_re`: on every branch, `Re Log z = log |z|`.
* `TauCeti.Polylog.singleValued_proj_eq_polylogBranch`: branch independence on the universal cover,
  `Lₙ(proj p) = πₙ(∑_{k < n} cₖ Li_{n - k}^[p] log^k |proj p|)` for every point `p`.
* `TauCeti.Polylog.singleValued_eq_of_isAnalyticContinuationAlong`: branch independence along
  paths, for every continuation of `polylogTower n` along a path in `ℂ ∖ {0, 1}` from `1 / 2`.
* `TauCeti.Polylog.continuousAt_singleValued`: `Lₙ` is continuous at every `z ≠ 0, 1`.

## References

* Don Zagier, *Polylogarithms, Dedekind zeta functions and the algebraic K-theory of fields*,
  in *Arithmetic Algebraic Geometry* (Texel, 1989), Progress in Mathematics 89,
  Birkhäuser (1991), pp. 391–430, §7, (33)–(35), pp. 413–414.
* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762, Astérisque 216 (1993),
  §2.2, p. 53, and §3.1, p. 57.
-/

public section

namespace TauCeti.Polylog

open Filter Finset Set ThricePuncturedSphere Topology unitInterval

/-- On every branch of the polylogarithm tower, the real part of the continued logarithm is
`log |z|`: the branches of `Log` differ only by multiples of `2πi`. -/
@[simp]
theorem polylogBranch_zero_re (N : ℕ) (p : UniversalCover basePt) :
    (polylogBranch N p 0).re = Real.log ‖(p.proj : ℂ)‖ := by
  rw [← exp_polylogBranch_zero N p, Complex.norm_exp, Real.log_exp]

/-- Zagier's parity projection `πₙ`: the real part in odd weight, the imaginary part in even
weight. -/
private def parityProj (n : ℕ) (w : ℂ) : ℝ :=
  if Odd n then w.re else w.im

private theorem parityProj_add (n : ℕ) (v w : ℂ) :
    parityProj n (v + w) = parityProj n v + parityProj n w := by
  unfold parityProj
  split_ifs <;> simp

private theorem continuous_parityProj (n : ℕ) : Continuous (parityProj n) := by
  unfold parityProj
  split_ifs <;> fun_prop

private theorem singleValued_eq_parityProj (n : ℕ) (z : ℂ) :
    singleValued n z = parityProj n (∑ k ∈ range n, (bernoulliCoeff k : ℂ) *
      polylog ((n : ℤ) - k) z * (Real.log ‖z‖ : ℂ) ^ k) := by
  rw [singleValued_def, parityProj]

/-- Zagier's Bernoulli combination `∑_{k < n} cₖ Li_{n - k}^[p] log^k |proj p|`, formed from the
branch values of the tower at a point `p` of the universal cover. -/
private noncomputable def branchSum (n : ℕ) (p : UniversalCover basePt) : ℂ :=
  ∑ k ∈ range n, (bernoulliCoeff k : ℂ) * polylogBranch n p ⟨n - k, Nat.sub_lt_succ n k⟩ *
    (Real.log ‖(p.proj : ℂ)‖ : ℂ) ^ k

/-- The loop about `0` only changes the logarithm, which the combination does not use. -/
private theorem branchSum_periph0_smul (n : ℕ) (p : UniversalCover basePt) :
    branchSum n (periph0 • p) = branchSum n p := by
  unfold branchSum
  rw [UniversalCover.proj_smul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : n - k ≠ 0 := by have := mem_range.mp hk; omega
  rw [polylogBranch_smul, polylogMonodromy_periph0]
  simp [hk]

/-- The loop about `1` changes the combination by a defect whose parity projection vanishes. -/
private theorem parityProj_branchSum_periph1_smul (n : ℕ) (p : UniversalCover basePt) :
    parityProj n (branchSum n (periph1 • p)) = parityProj n (branchSum n p) := by
  set L := polylogBranch n p 0
  have hL : (Real.log ‖(p.proj : ℂ)‖ : ℂ) = (L.re : ℂ) := by rw [polylogBranch_zero_re]
  have key : branchSum n (periph1 • p) = branchSum n p +
      ∑ k ∈ range n, (bernoulliCoeff k : ℂ) *
        (2 * Real.pi * Complex.I * L ^ (n - 1 - k) / ((n - 1 - k).factorial : ℂ)) *
          (L.re : ℂ) ^ k := by
    unfold branchSum
    rw [UniversalCover.proj_smul, hL, ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk : n - k ≠ 0 := by have := mem_range.mp hk; omega
    rw [polylogBranch_smul, polylogMonodromy_periph1]
    simp only [hk, ↓reduceIte, show n - k - 1 = n - 1 - k by omega]
    ring
  have hdefect := ite_odd_re_im_sum_bernoulliCoeff_mul_pow_div_factorial_eq_zero n L
  dsimp only at hdefect
  rw [key, parityProj_add, add_eq_left]
  exact hdefect

/-- The projected combination is invariant under the whole fundamental group, which `periph0` and
`periph1` generate. -/
private theorem parityProj_branchSum_smul (n : ℕ)
    (g : FundamentalGroup ThricePuncturedSphere basePt) (p : UniversalCover basePt) :
    parityProj n (branchSum n (g • p)) = parityProj n (branchSum n p) := by
  refine apply_eq_of_mem_closure (S := {periph0, periph1})
    (f := fun p ↦ parityProj n (branchSum n p)) ?_ ?_ p
  · rintro g (rfl | rfl) a
    · simp only [branchSum_periph0_smul]
    · exact parityProj_branchSum_periph1_smul n a
  · rw [closure_periph0_periph1]
    exact Subgroup.mem_top g

private theorem continuous_parityProj_branchSum (n : ℕ) :
    Continuous fun p ↦ parityProj n (branchSum n p) := by
  -- Read `log |proj p|` off the continued logarithm, which is continuous on the cover.
  have h : branchSum n = fun p ↦ ∑ k ∈ range n, (bernoulliCoeff k : ℂ) *
      polylogBranch n p ⟨n - k, Nat.sub_lt_succ n k⟩ * ((polylogBranch n p 0).re : ℂ) ^ k := by
    funext p
    simp only [branchSum, polylogBranch_zero_re]
  rw [h]
  exact (continuous_parityProj n).comp (by fun_prop)

/-- Off the cut, the projected combination is the principal `Lₙ`: some point of the fibre carries
the principal values, and the fundamental group acts transitively on the fibre. -/
private theorem parityProj_branchSum_of_one_sub_mem_slitPlane (n : ℕ)
    {p : UniversalCover basePt} (hp : 1 - (p.proj : ℂ) ∈ Complex.slitPlane) :
    parityProj n (branchSum n p) = singleValued n p.proj := by
  have hJ := Complex.isPathConnected_setOf_ne_zero_and_one_sub_mem_slitPlane.joinedIn (1 / 2)
    ⟨by norm_num, by norm_num [Complex.mem_slitPlane_iff]⟩ _ ⟨p.proj.property.1, hp⟩
  let γ : Path basePt p.proj :=
    { toFun := fun t ↦ ⟨hJ.somePath t, (hJ.somePath_mem t).1, fun h ↦
        Complex.slitPlane_ne_zero (hJ.somePath_mem t).2 (by rw [h, sub_self])⟩
      continuous_toFun := hJ.somePath.continuous.subtype_mk _
      source' := Subtype.ext (by simp [coe_basePt])
      target' := Subtype.ext (by simp) }
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
    ((UniversalCover.proj_eq_iff_mem_orbit (p₁ := p)
      (p₂ := ⟨p.proj, Path.Homotopic.Quotient.mk γ⟩)).mp rfl)
  conv_lhs => rw [← hg, parityProj_branchSum_smul]
  rw [singleValued_eq_parityProj]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  have hk := mem_range.mp hk
  rw [polylogBranch_eq_polylog_of_one_sub_mem_slitPlane n γ (fun t ↦ (hJ.somePath_mem t).2)
    (by simp only; omega), Nat.cast_sub hk.le]

/-- `Lₙ` is continuous at every point `z ≠ 0, 1` from the closed lower half-plane, since every
principal `Liⱼ` is. -/
private theorem continuousWithinAt_singleValued_im_nonpos (n : ℕ) {z : ℂ} (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) : ContinuousWithinAt (singleValued n) {w : ℂ | w.im ≤ 0} z := by
  have hlog : ContinuousAt (fun w : ℂ ↦ (Real.log ‖w‖ : ℂ)) z :=
    Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log (norm_ne_zero_iff.mpr hz0)).comp continuous_norm.continuousAt)
  have hsum : ContinuousWithinAt (fun w ↦ ∑ k ∈ range n, (bernoulliCoeff k : ℂ) *
      polylog ((n : ℤ) - k) w * (Real.log ‖w‖ : ℂ) ^ k) {w : ℂ | w.im ≤ 0} z :=
    tendsto_finsetSum _ fun k _ ↦
      (continuousWithinAt_const.mul (continuousWithinAt_polylog_im_nonpos _ (Or.inl hz1))).mul
        (hlog.continuousWithinAt.pow k)
  rw [funext (singleValued_eq_parityProj n)]
  exact (continuous_parityProj n).continuousAt.comp_continuousWithinAt hsum

/-- The endpoint map `p ↦ (proj p : ℂ)` of the universal cover of `ℂ ∖ {0, 1}` is open. -/
private theorem isOpenMap_coe_proj :
    IsOpenMap fun p : UniversalCover basePt ↦ (p.proj : ℂ) :=
  (show IsOpen {z : ℂ | z ≠ 0 ∧ z ≠ 1} from isOpen_compl_singleton.inter
    isOpen_compl_singleton).isOpenMap_subtypeVal.comp (UniversalCover.isOpenMap_proj basePt)

/-- Branch independence at every point of the universal cover, in terms of the private
combination. On the cut, both sides are limits over points above the open lower half-plane. -/
private theorem parityProj_branchSum (n : ℕ) (p : UniversalCover basePt) :
    parityProj n (branchSum n p) = singleValued n p.proj := by
  by_cases hp : 1 - (p.proj : ℂ) ∈ Complex.slitPlane
  · exact parityProj_branchSum_of_one_sub_mem_slitPlane n hp
  set π : UniversalCover basePt → ℂ := fun q ↦ (q.proj : ℂ) with hπ
  have hπc : Continuous π := by fun_prop
  set T : Set ℂ := {w : ℂ | w.im < 0}
  -- The point `π p` lies on the real axis, hence in the closure of the lower half-plane.
  have him : (π p).im = 0 := by
    by_contra h
    exact hp (Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using h)))
  have hx : π p ∈ closure T := by
    rw [show π p = ((π p).re : ℂ) from Complex.ext rfl (by simp [him])]
    exact mem_closure_iff_nhdsWithin_neBot.mpr
      (Real.tendsto_ofReal_sub_mul_I_nhdsWithin_im_neg _).neBot
  -- As `π` is open, points over the lower half-plane accumulate at `p`.
  have hne : (𝓝[π ⁻¹' T] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (isOpenMap_coe_proj.preimage_closure_subset_closure_preimage hx)
  have h₁ : Tendsto (fun q ↦ parityProj n (branchSum n q)) (𝓝[π ⁻¹' T] p)
      (𝓝 (parityProj n (branchSum n p))) :=
    (continuous_parityProj_branchSum n).continuousAt.continuousWithinAt
  have h₂ : Tendsto (fun q ↦ singleValued n (π q)) (𝓝[π ⁻¹' T] p) (𝓝 (singleValued n (π p))) :=
    (continuousWithinAt_singleValued_im_nonpos n p.proj.property.1 p.proj.property.2).tendsto.comp
      (hπc.continuousWithinAt.tendsto_nhdsWithin fun q (hq : (π q).im < 0) ↦ hq.le)
  have heq : (fun q ↦ parityProj n (branchSum n q)) =ᶠ[𝓝[π ⁻¹' T] p]
      fun q ↦ singleValued n (π q) :=
    eventually_nhdsWithin_of_forall fun q (hq : (π q).im < 0) ↦
      parityProj_branchSum_of_one_sub_mem_slitPlane n
        (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hπ] at hq ⊢; linarith)))
  exact tendsto_nhds_unique (h₁.congr' heq) h₂

/-- **Branch independence of `Lₙ` on the universal cover.** For every point `p` of the universal
cover of `ℂ ∖ {0, 1}` based at `1 / 2`, Zagier's combination of the values
`Li_{n - k}^[p] = polylogBranch n p (n - k)` of the continued tower is `Lₙ` at the endpoint
`proj p`, whatever the homotopy class of the path. -/
theorem singleValued_proj_eq_polylogBranch (n : ℕ) (p : UniversalCover basePt) :
    singleValued n p.proj =
      let w : ℂ := ∑ k ∈ range n, (bernoulliCoeff k : ℂ) *
        polylogBranch n p ⟨n - k, Nat.sub_lt_succ n k⟩ * (Real.log ‖(p.proj : ℂ)‖ : ℂ) ^ k
      if Odd n then w.re else w.im :=
  (parityProj_branchSum n p).symm

/-- **Branch independence of `Lₙ` along paths.** For every path `c` in `ℂ ∖ {0, 1}` from `1 / 2`
and every analytic continuation `f` of the tower `polylogTower n = (Log, Li₁, …, Liₙ)` along `c`,
Zagier's combination of the continued values at the endpoint is `Lₙ(c 1)`. -/
theorem singleValued_eq_of_isAnalyticContinuationAlong (n : ℕ)
    {c : I → ℂ} (hcX : ∀ t, c t ≠ 0 ∧ c t ≠ 1) (hc0 : c 0 = 1 / 2)
    {f : I → ℂ → Fin (n + 1) → ℂ} (hf : IsAnalyticContinuationAlong f c univ)
    (h0 : f 0 =ᶠ[𝓝 (1 / 2 : ℂ)] polylogTower n) :
    singleValued n (c 1) =
      let w : ℂ := ∑ k ∈ range n, (bernoulliCoeff k : ℂ) *
        f 1 (c 1) ⟨n - k, Nat.sub_lt_succ n k⟩ * (Real.log ‖c 1‖ : ℂ) ^ k
      if Odd n then w.re else w.im := by
  let γ : Path basePt ⟨c 1, hcX 1⟩ :=
    { toFun := fun t ↦ ⟨c t, hcX t⟩
      continuous_toFun := (continuousOn_univ.mp hf.continuousOn).subtype_mk _
      source' := Subtype.ext (hc0.trans coe_basePt.symm)
      target' := rfl }
  have hval := polylogBranch_eq_of_isAnalyticContinuationAlong n (γ := γ) hf h0
  rw [← hval]
  exact singleValued_proj_eq_polylogBranch n ⟨⟨c 1, hcX 1⟩, Path.Homotopic.Quotient.mk γ⟩

/-- **Continuity of `Lₙ` on `ℂ ∖ {0, 1}`.** In every weight `n`, `Lₙ` is continuous at every
`z ≠ 0, 1`, including the points of the cut `(1, ∞)` where the principal polylogarithms jump. -/
theorem continuousAt_singleValued (n : ℕ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    ContinuousAt (singleValued n) z := by
  obtain ⟨p, hp⟩ := UniversalCover.proj_surjective (x₀ := basePt)
    (⟨z, hz0, hz1⟩ : ThricePuncturedSphere)
  have h : Continuous fun q : UniversalCover basePt ↦ singleValued n q.proj := by
    simpa only [parityProj_branchSum] using continuous_parityProj_branchSum n
  have hz : z = (p.proj : ℂ) := by rw [hp]
  rw [hz]
  exact (tendsto_map'_iff.mpr (h.tendsto p)).mono_left (isOpenMap_coe_proj.nhds_le p)

end TauCeti.Polylog
