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
* On the cut, the projected combination is continuous on the cover, and `Lₙ` is continuous on
  `ℂ ∖ {0, 1}`, being real analytic there (`TauCeti.Polylog.analyticAt_singleValued`). As the
  projection of the cover is open, the points over the non-real numbers are dense in the cover, so
  the two sides agree everywhere.

The statements hold in every weight `n`, with no lower bound: in weight zero both sides vanish,
and in weight one the combination is `Re Li₁ = -log |1 - z|`.

## Main results

* `TauCeti.Polylog.singleValued_proj_eq_polylogBranch`: branch independence on the universal cover,
  `Lₙ(proj p) = πₙ(∑_{k < n} cₖ Li_{n - k}^[p] log^k |proj p|)` for every point `p`.
* `TauCeti.Polylog.singleValued_eq_of_isAnalyticContinuationAlong`: branch independence along
  paths, for every continuation of `polylogTower n` along a path from `1 / 2`, which in positive
  weight then lies in `ℂ ∖ {0, 1}`.

* `TauCeti.Polylog.hasFDerivAt_singleValued_proj` and `TauCeti.Polylog.fderiv_singleValued_proj`:
  the real differential on `ℂ ∖ {0, 1}` can be computed from any lift, provided all the
  continued values come from that lift.

## References

* Don Zagier, *Polylogarithms, Dedekind zeta functions and the algebraic K-theory of fields*,
  in *Arithmetic Algebraic Geometry* (Texel, 1989), Progress in Mathematics 89,
  Birkhäuser (1991), pp. 391–430, §7, (33)–(35), pp. 413–414.
* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762, Astérisque 216 (1993),
  §2.2, p. 53, §3.1, p. 57, and §3.3, (27)–(28), p. 58.
* Alexander B. Goncharov, *Explicit regulator maps on polylogarithmic motivic complexes*,
  arXiv:math/0003086, §4, Proposition 4.1 and Lemma 4.2.
-/

public section

namespace TauCeti.Polylog

open Filter Finset Set ThricePuncturedSphere Topology unitInterval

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
  rw [key, map_add, add_eq_left, parityProj_apply]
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
  exact (parityProj n).continuous.comp (by fun_prop)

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
  rw [branchSum, bernoulliSum_def]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk := mem_range.mp hk
  rw [polylogBranch_eq_polylog_of_one_sub_mem_slitPlane n γ
    (fun t ↦ by simpa [γ] using (hJ.somePath_mem t).2) (by simp only; omega), Nat.cast_sub hk.le]

/-- The endpoint map `p ↦ (proj p : ℂ)` of the universal cover of `ℂ ∖ {0, 1}` is open. -/
private theorem isOpenMap_coe_proj :
    IsOpenMap fun p : UniversalCover basePt ↦ (p.proj : ℂ) :=
  isOpenEmbedding_coe.isOpenMap.comp (UniversalCover.isOpenMap_proj basePt)

/-- Branch independence at every point of the universal cover, in terms of the private
combination. Both sides are continuous on the cover and agree over the non-real numbers, which are
off the cut and whose preimage is dense. -/
private theorem parityProj_branchSum (n : ℕ) (p : UniversalCover basePt) :
    parityProj n (branchSum n p) = singleValued n p.proj := by
  have hcont : Continuous fun q : UniversalCover basePt ↦ singleValued n q.proj :=
    continuous_iff_continuousAt.mpr fun q ↦
      (analyticAt_singleValued n q.proj.property.1 q.proj.property.2).continuousAt.comp
        (f := fun q : UniversalCover basePt ↦ (q.proj : ℂ)) (by fun_prop)
  refine congrFun ((continuous_parityProj_branchSum n).ext_on
    (Complex.dense_setOf_im_ne_zero.preimage isOpenMap_coe_proj) hcont fun q hq ↦ ?_) p
  exact parityProj_branchSum_of_one_sub_mem_slitPlane n
    (Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hq)))

/-- **Branch independence of `Lₙ` on the universal cover.** For every point `p` of the universal
cover of `ℂ ∖ {0, 1}` based at `1 / 2`, Zagier's combination of the values
`Li_{n - k}^[p] = polylogBranch n p (n - k)` of the continued tower is `Lₙ` at the endpoint
`proj p`, whatever the homotopy class of the path. -/
theorem singleValued_proj_eq_polylogBranch (n : ℕ) (p : UniversalCover basePt) :
    singleValued n p.proj =
      let w : ℂ := ∑ k ∈ range n, (bernoulliCoeff k : ℂ) *
        polylogBranch n p ⟨n - k, Nat.sub_lt_succ n k⟩ * (Real.log ‖(p.proj : ℂ)‖ : ℂ) ^ k
      if Odd n then w.re else w.im := by
  rw [← parityProj_branchSum, parityProj_apply, branchSum]

/-- The real Fréchet derivative at `z = proj p ∈ ℂ ∖ {0, 1}` using a single lift `p` for all
continued values. For `k < n`, `L k` has weight `n - k`. The tower stores the continued logarithm
in `L n`, so the Euler derivative of weight one uses `Li₀(z) = z / (1 - z)`. -/
theorem hasFDerivAt_singleValued_proj (n : ℕ) (p : UniversalCover basePt) :
    let z : ℂ := p.proj
    let L (k : ℕ) := polylogBranch n p ⟨n - k, Nat.sub_lt_succ n k⟩
    HasFDerivAt (singleValued n) (singleValuedDifferential n z L
      (fun k ↦ if n - k = 1 then z / (1 - z) else L (k + 1))) z := by
  intro z L
  have hπ : IsLocalHomeomorph fun q : UniversalCover basePt ↦ (q.proj : ℂ) :=
    isOpenEmbedding_coe.isLocalHomeomorph.comp
      (UniversalCover.isCoveringMap basePt).isLocalHomeomorph
  let sec := hπ.localInverseAt p
  have hz : z ∈ sec.source := hπ.apply_self_mem_localInverseAt_source
  have hat : sec z = p := hπ.localInverseAt_apply_self
  have hsec : (fun w ↦ ((sec w).proj : ℂ)) =ᶠ[𝓝 z] id := by
    simpa only [EventuallyEq, id_eq, sec, hπ.localInverseAt_symm p] using
      sec.eventually_left_inverse hz
  have hg := isPolylogTowerGerm_polylogBranch_comp_of_continuousAt n (sec.continuousAt hz) hsec
  let f (k : ℕ) (w : ℂ) := polylogBranch n (sec w) ⟨n - k, Nat.sub_lt_succ n k⟩
  have he : ∀ᶠ w in 𝓝 z, singleValued n w = parityProj n
      (∑ k ∈ range n, (bernoulliCoeff k : ℂ) * f k w * (Real.log ‖w‖ : ℂ) ^ k) := by
    filter_upwards [hsec] with w hw
    have hw' : ((sec w).proj : ℂ) = w := hw
    simpa only [hw', f, parityProj_apply] using singleValued_proj_eq_polylogBranch n (sec w)
  have hd (k : ℕ) (hk : k < n) :
      HasDerivAt (f k) ((if n - k = 1 then z / (1 - z) else L (k + 1)) / z) z := by
    let i : Fin n := ⟨n - (k + 1), by omega⟩
    have hi : (⟨n - k, Nat.sub_lt_succ n k⟩ : Fin (n + 1)) = i.succ := by
      ext
      simp only [Fin.val_succ, i]
      omega
    unfold f
    rw [hi]
    split_ifs with h
    · have : NeZero n := ⟨by omega⟩
      have hi₀ : i = 0 := Fin.ext (by simp only [i, Fin.val_zero]; omega)
      rw [hi₀, Fin.succ_zero_eq_one']
      exact hg.hasDerivAt_one.congr_deriv (div_div_cancel_left₀ hg.ne_zero).symm
    · have hi' : (i : ℕ) ≠ 0 := by simp only [i]; omega
      simpa only [Function.comp_apply, hat, i, Fin.castSucc_mk, L] using hg.hasDerivAt_succ hi'
  simpa only [f, hat, L] using hasFDerivAt_singleValued_of_eventuallyEq n hg.ne_zero f _ he hd

/-- **Real differential on any coherent branch.** At `z = proj p ∈ ℂ ∖ {0, 1}`, take all values
from the same lift `p`. For `k < n`, `L k` is the continued polylogarithm of weight `n - k`.
Since `L n` is the continued logarithm, the formula uses `z / (1 - z)` for `Li₀(z)`.
Every lift gives the same differential. -/
theorem fderiv_singleValued_proj (n : ℕ) (p : UniversalCover basePt) (v : ℂ) :
    let z : ℂ := p.proj
    let L (k : ℕ) := polylogBranch n p ⟨n - k, Nat.sub_lt_succ n k⟩
    fderiv ℝ (singleValued n) z v = parityProj n
      ((∑ k ∈ range n, (bernoulliCoeff k : ℂ) *
          (if n - k = 1 then z / (1 - z) else L (k + 1)) * (Real.log ‖z‖ : ℂ) ^ k * (v / z)) +
        ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℂ) * (bernoulliCoeff k : ℂ) * L k *
          (Real.log ‖z‖ : ℂ) ^ (k - 1) * ((v / z).re : ℂ)) := by
  intro z L
  rw [(hasFDerivAt_singleValued_proj n p).fderiv, singleValuedDifferential_apply]

/-- **Branch independence of `Lₙ` along paths.** For every path `c` from `1 / 2` and every analytic
continuation `f` of the tower `polylogTower n = (Log, Li₁, …, Liₙ)` along `c`, Zagier's
combination of the continued values at the endpoint is `Lₙ(c 1)`. In positive weight such a path
automatically avoids `0` and `1`, since every continued germ is a tower germ. -/
theorem singleValued_eq_of_isAnalyticContinuationAlong (n : ℕ)
    {c : I → ℂ} (hc0 : c 0 = 1 / 2)
    {f : I → ℂ → Fin (n + 1) → ℂ} (hf : IsAnalyticContinuationAlong f c univ)
    (h0 : f 0 =ᶠ[𝓝 (1 / 2 : ℂ)] polylogTower n) :
    singleValued n (c 1) =
      let w : ℂ := ∑ k ∈ range n, (bernoulliCoeff k : ℂ) *
        f 1 (c 1) ⟨n - k, Nat.sub_lt_succ n k⟩ * (Real.log ‖c 1‖ : ℂ) ^ k
      if Odd n then w.re else w.im := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [singleValued_def]
  -- Every continued germ is a tower germ, so the path avoids `0` and `1`.
  have hgerm (t : I) : IsPolylogTowerGerm n (f t) (c t) :=
    IsPolylogTowerGerm.of_isAnalyticContinuationAlong (F := polylogTower n) isPreconnected_univ
      (mem_univ 0) (mem_univ t) hf (by rw [hc0]; exact h0)
      (by rw [hc0, ← coe_basePt]; exact isPolylogTowerGerm_polylogTower_basePt n)
  have hcX (t : I) : c t ≠ 0 ∧ c t ≠ 1 := ⟨(hgerm t).ne_zero, (hgerm t).ne_one hn.ne'⟩
  let γ : Path basePt ⟨c 1, hcX 1⟩ :=
    { toFun := fun t ↦ ⟨c t, hcX t⟩
      continuous_toFun := (continuousOn_univ.mp hf.continuousOn).subtype_mk _
      source' := Subtype.ext (hc0.trans coe_basePt.symm)
      target' := rfl }
  have hγ : (fun t ↦ (γ t : ℂ)) = c := by ext t; simp [γ]
  have hval := polylogBranch_eq_of_isAnalyticContinuationAlong n (γ := γ) (by rwa [hγ]) h0
  rw [← hval]
  exact singleValued_proj_eq_polylogBranch n ⟨⟨c 1, hcX 1⟩, Path.Homotopic.Quotient.mk γ⟩

end TauCeti.Polylog
