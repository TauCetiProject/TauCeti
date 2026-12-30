/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Recession.Function
public import TauCeti.Analysis.Convex.SupportFunction.Epigraph
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Data.EReal.Operations
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.Semicontinuity.Basic

/-!
# The closed perspective of an extended-real function

The *closed perspective* of `f : E → EReal` is the function on `E × ℝ` with

* `perspective f (x, t) = t * f (t⁻¹ • x)` for `t > 0`,
* `perspective f (x, 0) = recessionFunction f x`,
* `perspective f (x, t) = ⊤` for `t < 0`.

If `f` has convex real epigraph, then so has its closed perspective, which is then also positively
homogeneous. If `f` is moreover lower semicontinuous, then so is its closed perspective. If in
addition `f` is not identically `⊤`, the closed perspective is the greatest lower semicontinuous
function on `E × ℝ` that lies below `t * f (t⁻¹ • x)` for `t > 0`. This singles out the recession
function as the value at `t = 0`: the convention `0 * f (x / 0) = 0` can destroy both convexity and
lower semicontinuity.

These statements hold in every real topological vector space. For a pairing of real vector spaces,
the closed perspective of the Legendre–Fenchel conjugate of `f` is the support function of the real
epigraph of `f`, provided that neither `f` nor its conjugate is identically `⊤`. By the
Fenchel–Moreau theorem, the closed perspective of a closed proper convex function on a locally
convex space is therefore the support function of the real epigraph of its conjugate.

## Main declarations

* `TauCeti.perspective`: the closed perspective.
* `Convex.perspective_smul`: positive homogeneity.
* `Convex.convex_epigraph_perspective`: the closed perspective of a convex function is convex.
* `Convex.lowerSemicontinuous_perspective`: the closed perspective of a convex lower semicontinuous
  function is lower semicontinuous.
* `TauCeti.le_perspective`: the closed perspective of a function that is not identically `⊤`, convex
  or not, lies above every lower semicontinuous function that is below `t * f (t⁻¹ • x)` for
  `t > 0`.
* `Convex.isGreatest_perspective`: the closed perspective as the greatest lower semicontinuous
  function below `t * f (t⁻¹ • x)` for `t > 0`.
* `TauCeti.ClosedProperConvex.perspective`: the closed perspective of a closed proper convex
  function is closed proper convex.
* `Convex.perspective_add_le`, `TauCeti.ClosedProperConvex.perspective_add_le`: subadditivity.
* `LinearMap.perspective_fenchelConjugate`,
  `TauCeti.ClosedProperConvex.perspective_eq_supportFunction_epigraph`: the closed perspective as a
  support function.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Proposition 9.42, p. 172.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, §3.2.6,
  p. 89.
* R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series 28, 1970, §8.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

variable {E : Type*} {f : E → EReal} {t : ℝ}

section Defs

variable [Add E] [SMul ℝ E]

/-- The closed perspective of `f : E → EReal`: at `(x, t)` it is `t * f (t⁻¹ • x)` for `t > 0`, the
recession function of `f` at `x` for `t = 0`, and `⊤` for `t < 0`. -/
def perspective (f : E → EReal) (p : E × ℝ) : EReal :=
  if 0 < p.2 then (p.2 : EReal) * f (p.2⁻¹ • p.1)
  else if p.2 = 0 then recessionFunction f p.1 else ⊤

/-- The defining formula of the closed perspective. -/
theorem perspective_def (f : E → EReal) (p : E × ℝ) :
    perspective f p = if 0 < p.2 then (p.2 : EReal) * f (p.2⁻¹ • p.1)
      else if p.2 = 0 then recessionFunction f p.1 else ⊤ := (rfl)

/-- For `t > 0` the closed perspective is `t * f (t⁻¹ • x)`. -/
theorem perspective_of_pos (f : E → EReal) (x : E) (ht : 0 < t) :
    perspective f (x, t) = t * f (t⁻¹ • x) :=
  ite_eq_left ht

/-- At `t = 0` the closed perspective is the recession function. -/
@[simp]
theorem perspective_zero_right (f : E → EReal) (x : E) :
    perspective f (x, 0) = recessionFunction f x := by
  simp [perspective]

/-- For `t < 0` the closed perspective is `⊤`. -/
theorem perspective_of_neg (f : E → EReal) (x : E) (ht : t < 0) : perspective f (x, t) = ⊤ := by
  simp [perspective, ht.not_gt, ht.ne]

/-- The closed perspective of a function that is never `⊥` and not identically `⊤` is never `⊥`. -/
theorem perspective_ne_bot (hbot : ∀ x, f x ≠ ⊥) (hdom : ∃ x, f x ≠ ⊤) (p : E × ℝ) :
    perspective f p ≠ ⊥ := by
  obtain ⟨x, t⟩ := p
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [perspective_of_neg f x ht]
  · simpa using recessionFunction_ne_bot hbot hdom x
  · rw [perspective_of_pos f x ht, Ne, ← le_bot_iff, EReal.coe_mul_le_iff_le_coe_inv_mul ht,
      EReal.coe_mul_bot_of_pos (inv_pos.2 ht), le_bot_iff]
    exact hbot _

end Defs

/-- At `t = 1` the closed perspective of `f` is `f`. -/
@[simp]
theorem perspective_one_right [Add E] [MulAction ℝ E] (f : E → EReal) (x : E) :
    perspective f (x, 1) = f x := by
  simp [perspective_of_pos f x one_pos]

/-- **Maximality of the closed perspective.** Let `f` be a function that is not identically `⊤`. A
function on `E × ℝ` that is lower semicontinuous at the points `(x, 0)` and lies below
`t * f (t⁻¹ • x)` for `t > 0` lies below the closed perspective of `f` everywhere. No convexity is
needed. -/
theorem le_perspective [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [SeparatelyContinuousAdd E] [ContinuousSMul ℝ E] (hdom : ∃ x, f x ≠ ⊤) {G : E × ℝ → EReal}
    (hG : ∀ x, LowerSemicontinuousAt G (x, 0))
    (hle : ∀ x, ∀ t : ℝ, 0 < t → G (x, t) ≤ t * f (t⁻¹ • x)) : G ≤ perspective f := by
  rintro ⟨x, t⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact le_top.trans_eq (perspective_of_neg f x ht).symm
  · obtain ⟨z, hz⟩ := hdom
    rw [perspective_zero_right]
    refine EReal.le_of_forall_lt_iff_le.1 fun r hr ↦ le_of_not_gt fun hlt ↦ ?_
    obtain ⟨c, hrc, hc⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    set s := (f z).toReal
    -- At `(x, 0) + n⁻¹ • (z, 1)` the function `G` is at most `n⁻¹ * s + r`, which tends to `r`.
    have hbound {n : ℕ} (hn : 0 < n) :
        G ((x, 0) + (n : ℝ)⁻¹ • (z, 1)) ≤ (((n : ℝ)⁻¹ * s + r : ℝ) : EReal) := by
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hpt : (x, (0 : ℝ)) + (n : ℝ)⁻¹ • (z, (1 : ℝ)) = (x + (n : ℝ)⁻¹ • z, (n : ℝ)⁻¹) := by
        simp
      have hz' : (n : ℝ) • (x + (n : ℝ)⁻¹ • z) = z + n • x := by
        rw [smul_add, smul_inv_smul₀ hn'.ne', add_comm, Nat.cast_smul_eq_nsmul]
      have h := (apply_add_nsmul_le_of_recessionFunction_le hr.le z n).trans
        (add_le_add_left (EReal.le_coe_toReal hz) _)
      rw [hpt]
      refine (hle _ _ (inv_pos.2 hn')).trans ?_
      rw [EReal.coe_mul_le_iff_le_coe_inv_mul (inv_pos.2 hn'), ← EReal.coe_mul, inv_inv, hz',
        mul_add, mul_inv_cancel_left₀ hn'.ne', EReal.coe_add]
      exact h
    have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * s + r) atTop (𝓝 r) := by
      simpa using (hinv.mul_const s).add_const r
    have hray := (tendsto_add_smul_nhdsWithin_zero univ (x, (0 : ℝ)) (z, (1 : ℝ))).comp
      (by simpa using hinv)
    obtain ⟨n, hGn, hnc, hn⟩ := ((hray.eventually (hG x c hc)).and ((hlim.eventually_lt_const
      (EReal.coe_lt_coe_iff.1 hrc)).and (eventually_gt_atTop 0))).exists
    exact (hGn.trans_le (hbound hn)).not_gt (EReal.coe_lt_coe_iff.2 hnc)
  · exact (hle x t ht).trans_eq (perspective_of_pos f x ht).symm

section Convex

variable [AddCommGroup E] [Module ℝ E]

/-- The closed perspective of a convex function is positively homogeneous. -/
theorem _root_.Convex.perspective_smul (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {c : ℝ}
    (hc : 0 < c) (p : E × ℝ) : perspective f (c • p) = c * perspective f p := by
  obtain ⟨x, t⟩ := p
  rw [Prod.smul_mk, smul_eq_mul]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [perspective_of_neg f x ht, perspective_of_neg f _ (mul_neg_of_pos_of_neg hc ht),
      EReal.coe_mul_top_of_pos hc]
  · rw [mul_zero, perspective_zero_right, perspective_zero_right, hf.recessionFunction_smul hc]
  · rw [perspective_of_pos f x ht, perspective_of_pos f _ (mul_pos hc ht), EReal.coe_mul,
      mul_assoc, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ hc.ne']

/-- The real epigraph of the closed perspective of a convex function is closed under multiplication
by positive scalars. -/
private theorem perspective_smul_le_coe (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {p : E × ℝ}
    {r c : ℝ} (hc : 0 < c) (hp : perspective f p ≤ r) :
    perspective f (c • p) ≤ ((c * r : ℝ) : EReal) := by
  rw [hf.perspective_smul hc, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left hp (EReal.coe_nonneg.2 hc.le)

/-- The real epigraph of the closed perspective of a convex function is closed under addition when
the second point has positive last coordinate `t`. -/
private theorem perspective_add_le_coe_of_pos (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {p : E × ℝ} {y : E} {r s : ℝ} (hp : perspective f p ≤ r) (ht : 0 < t)
    (hy : perspective f (y, t) ≤ s) : perspective f (p + (y, t)) ≤ ((r + s : ℝ) : EReal) := by
  obtain ⟨x, u⟩ := p
  rw [perspective_of_pos f y ht, EReal.coe_mul_le_iff_le_coe_inv_mul ht, ← EReal.coe_mul] at hy
  rw [Prod.mk_add_mk]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp [perspective_of_neg f x hu] at hp
  · -- The recession function bounds the increment of `f` from `t⁻¹ • y` in the direction `x`.
    rw [perspective_zero_right] at hp
    rw [zero_add, perspective_of_pos f _ ht, EReal.coe_mul_le_iff_le_coe_inv_mul ht,
      ← EReal.coe_mul]
    have h := (hf.apply_add_smul_le_of_recessionFunction_le hp (t⁻¹ • y) (inv_pos.2 ht).le).trans
      (add_le_add_left hy _)
    rw [← EReal.coe_add] at h
    convert h using 2
    · rw [smul_add, add_comm]
    · ring
  · -- `(u + t)⁻¹ • (x + y)` is a convex combination of `u⁻¹ • x` and `t⁻¹ • y`.
    have hut : 0 < u + t := add_pos hu ht
    rw [perspective_of_pos f x hu, EReal.coe_mul_le_iff_le_coe_inv_mul hu, ← EReal.coe_mul] at hp
    rw [perspective_of_pos f _ hut, EReal.coe_mul_le_iff_le_coe_inv_mul hut, ← EReal.coe_mul]
    have h := convex_epigraph_iff.1 hf hp hy (div_nonneg hu.le hut.le) (div_nonneg ht.le hut.le)
      (by rw [← add_div, div_self hut.ne'])
    convert h using 2
    · match_scalars <;> field_simp
    · field_simp

/-- The real epigraph of the closed perspective of a convex function is closed under addition. -/
private theorem perspective_add_le_coe (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {p q : E × ℝ}
    {r s : ℝ} (hp : perspective f p ≤ r) (hq : perspective f q ≤ s) :
    perspective f (p + q) ≤ ((r + s : ℝ) : EReal) := by
  obtain ⟨x, u⟩ := p
  obtain ⟨y, t⟩ := q
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [perspective_of_neg f y ht] at hq
  · rcases lt_trichotomy u 0 with hu | rfl | hu
    · simp [perspective_of_neg f x hu] at hp
    · simp only [perspective_zero_right, Prod.mk_add_mk, add_zero] at hp hq ⊢
      exact recessionFunction_add_le_coe hp hq
    · rw [add_comm, add_comm r]
      exact perspective_add_le_coe_of_pos hf hq hu hp
  · exact perspective_add_le_coe_of_pos hf hp ht hq

/-- The closed perspective of a convex function has convex real epigraph. -/
theorem _root_.Convex.convex_epigraph_perspective (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    Convex ℝ {q : (E × ℝ) × ℝ | perspective f q.1 ≤ q.2} := by
  refine convex_iff_forall_pos.2 fun p hp q hq a b ha hb _ ↦ ?_
  exact perspective_add_le_coe hf (perspective_smul_le_coe hf ha hp)
    (perspective_smul_le_coe hf hb hq)

/-- The closed perspective of a convex function is subadditive, unless the two values on the right
are `⊥` and `⊤`. In that case their sum is `⊥` in `EReal`. -/
theorem _root_.Convex.perspective_add_le (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) {p q : E × ℝ}
    (h₁ : perspective f p ≠ ⊥ ∨ perspective f q ≠ ⊤)
    (h₂ : perspective f p ≠ ⊤ ∨ perspective f q ≠ ⊥) :
    perspective f (p + q) ≤ perspective f p + perspective f q :=
  hf.convex_epigraph_perspective.apply_add_le_of_convex_epigraph_of_forall_smul_eq
    (fun _ hc ↦ hf.perspective_smul hc) h₁ h₂

/-- The closed perspective of a closed proper convex function is subadditive. -/
theorem ClosedProperConvex.perspective_add_le [TopologicalSpace E] (hf : ClosedProperConvex f)
    (p q : E × ℝ) :
    TauCeti.perspective f (p + q) ≤ TauCeti.perspective f p + TauCeti.perspective f q :=
  hf.convex_epigraph.perspective_add_le (.inl (perspective_ne_bot hf.ne_bot hf.exists_ne_top p))
    (.inr (perspective_ne_bot hf.ne_bot hf.exists_ne_top q))

section Topology

variable [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- **Lower semicontinuity of the closed perspective.** The closed perspective of a convex lower
semicontinuous function is lower semicontinuous. -/
theorem _root_.Convex.lowerSemicontinuous_perspective [ContinuousAdd E]
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) :
    LowerSemicontinuous (perspective f) := by
  rintro ⟨x, t⟩ a ha
  obtain ⟨r, har, hr⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  suffices h : ∀ᶠ q in 𝓝 (x, t), (r : EReal) < perspective f q from h.mono fun q hq ↦ har.trans hq
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · filter_upwards [continuousAt_snd.eventually_lt_const ht] with q hq
    rw [perspective_of_neg f q.1 hq]
    exact EReal.coe_lt_top r
  · -- Some increment `f (z + x) - f z` exceeds `r`. For `(y, u)` near `(x, 0)`, the point
    -- `(1 - u) • z + y` is near `z + x`, and it is the sum of `(1 - u) • z` and `y`.
    rw [perspective_zero_right, ← not_le, recessionFunction_le_coe_iff] at hr
    push Not at hr
    obtain ⟨z, hz⟩ := hr
    obtain ⟨c, hzc, hc⟩ := EReal.lt_iff_exists_real_btwn.1 hz
    have hzs : f z ≤ ((c - r : ℝ) : EReal) := by
      rw [EReal.coe_sub]
      exact EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r)) |>.2
        hzc.le
    have hopen : IsOpen {q : E × ℝ |
        (((1 - q.2) * (c - r) + r : ℝ) : EReal) < f ((1 - q.2) • z + q.1)} :=
      (continuous_coe_real_ereal.comp (by fun_prop)).upperSemicontinuous.isOpen_lt
        (hlsc.comp (by fun_prop))
    have hmem : (((1 - (0 : ℝ)) * (c - r) + r : ℝ) : EReal) < f ((1 - (0 : ℝ)) • z + x) := by
      rwa [sub_zero, one_mul, sub_add_cancel, one_smul]
    filter_upwards [hopen.mem_nhds (x := (x, 0)) hmem,
      continuousAt_snd.eventually_lt_const one_pos] with q hq hq1
    by_contra! hle
    have hz1 : perspective f ((1 - q.2) • (z, (1 : ℝ))) ≤ (((1 - q.2) * (c - r) : ℝ) : EReal) :=
      perspective_smul_le_coe hf (sub_pos.2 hq1) (by rwa [perspective_one_right])
    have hsum : (1 - q.2) • (z, (1 : ℝ)) + q = ((1 - q.2) • z + q.1, 1) := by ext <;> simp
    have h := perspective_add_le_coe hf hz1 hle
    rw [hsum, perspective_one_right] at h
    exact h.not_gt hq
  · have hiff {q : E × ℝ} (hq : 0 < q.2) :
        (r : EReal) < perspective f q ↔ ((q.2⁻¹ * r : ℝ) : EReal) < f (q.2⁻¹ • q.1) := by
      rw [perspective_of_pos f q.1 hq, ← not_le, ← not_le,
        EReal.coe_mul_le_iff_le_coe_inv_mul hq, EReal.coe_mul]
    have hinv : ContinuousAt (fun q : E × ℝ ↦ q.2⁻¹) (x, t) := continuousAt_snd.inv₀ ht.ne'
    have hopen : IsOpen {p : ℝ × E | ((p.1 * r : ℝ) : EReal) < f p.2} :=
      (continuous_coe_real_ereal.comp (by fun_prop)).upperSemicontinuous.isOpen_lt
        (hlsc.comp continuous_snd)
    filter_upwards [(hinv.prodMk (hinv.smul continuousAt_fst)).eventually
        (hopen.mem_nhds ((hiff ht).1 hr)),
      continuousAt_snd.eventually_const_lt ht] with q hq hq0
    exact (hiff hq0).2 hq

/-- **The closed perspective.** For a convex lower semicontinuous function `f` that is not
identically `⊤`, the closed perspective of `f` is the greatest lower semicontinuous function on
`E × ℝ` lying below `t * f (t⁻¹ • x)` for `t > 0`. -/
theorem _root_.Convex.isGreatest_perspective [ContinuousAdd E]
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hdom : ∃ x, f x ≠ ⊤) :
    IsGreatest {G : E × ℝ → EReal | LowerSemicontinuous G ∧
      ∀ x, ∀ t : ℝ, 0 < t → G (x, t) ≤ t * f (t⁻¹ • x)} (perspective f) :=
  ⟨⟨hf.lowerSemicontinuous_perspective hlsc, fun x _ ht ↦ (perspective_of_pos f x ht).le⟩,
    fun _ hG ↦ le_perspective hdom (fun x ↦ hG.1 (x, 0)) hG.2⟩

/-- The closed perspective of a closed proper convex function is closed proper convex. -/
theorem ClosedProperConvex.perspective [ContinuousAdd E] (hf : ClosedProperConvex f) :
    ClosedProperConvex (TauCeti.perspective f) where
  convex_epigraph := hf.convex_epigraph.convex_epigraph_perspective
  lowerSemicontinuous := hf.convex_epigraph.lowerSemicontinuous_perspective hf.lowerSemicontinuous
  ne_bot := perspective_ne_bot hf.ne_bot hf.exists_ne_top
  exists_ne_top :=
    let ⟨x, hx⟩ := hf.exists_ne_top
    ⟨(x, 1), by simpa using hx⟩

end Topology

end Convex

section SupportFunction

variable {F : Type*}

/-- **The closed perspective of a conjugate.** If neither `f` nor its conjugate is identically `⊤`,
then the closed perspective of the conjugate of `f` is the support function of the real epigraph
of `f`. Neither convexity nor lower semicontinuity is needed. -/
theorem _root_.LinearMap.perspective_fenchelConjugate [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (hf : ∃ x, f x ≠ ⊤)
    (hf' : ∃ y, fenchelConjugate B f y ≠ ⊤) :
    perspective (fenchelConjugate B f) =
      supportFunction (epigraphPairing B) {p : E × ℝ | f p.1 ≤ p.2} := by
  funext ⟨y, t⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [perspective_of_neg _ y ht, supportFunction_epigraph_of_neg B hf y ht]
  · rw [perspective_zero_right, supportFunction_epigraph_zero,
      B.recessionFunction_fenchelConjugate hf']
  · rw [perspective_of_pos _ y ht, supportFunction_epigraph_of_pos B f y ht]

/-- **The closed perspective as a support function.** Let the pairing `B` represent every continuous
linear functional on the locally convex space `E`. The closed perspective of a closed proper convex
function `f` on `E` is the support function of the real epigraph of the conjugate of `f`. -/
theorem ClosedProperConvex.perspective_eq_supportFunction_epigraph [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ}
    (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y, ∀ x, B x y = ℓ x) (hf : ClosedProperConvex f) :
    TauCeti.perspective f = supportFunction (epigraphPairing B.flip)
      {q : F × ℝ | TauCeti.fenchelConjugate B f q.1 ≤ q.2} := by
  have hFM := fenchelConjugate_flip_fenchelConjugate_eq hB hf.convex_epigraph
    hf.lowerSemicontinuous hf.ne_bot
  simpa only [hFM] using B.flip.perspective_fenchelConjugate (f := TauCeti.fenchelConjugate B f)
    (exists_fenchelConjugate_ne_top hB hf.convex_epigraph hf.lowerSemicontinuous hf.ne_bot)
    (by simpa only [hFM] using hf.exists_ne_top)

end SupportFunction

end TauCeti
