/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Sym.Pi
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Polynomial
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Strip.Basic
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Count
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence

/-!
# Holomorphic strips in `Sym ℂ (n + k)` with domain away from their constant coordinates

In a Heegaard diagram, a Whitney disc whose domain is an empty embedded bigon or rectangle moves
only the one or two points of the generator at its corners; its other points stay at fixed
intersection points `s` of the remaining attaching curves. This file shows that a holomorphic
representative in the symmetric power is forced to do the same, as soon as its domain avoids `s`.

Let `K` be a closed subset of `ℂ`, such as the closure of a bigon or a rectangle, and `s` an
unordered `n`-tuple of points outside `K`. Let `v` be a strip in `Sym ℂ (n + k)`, continuous on the
closed strip `0 ≤ Im z ≤ 1` and holomorphic on the open strip, with its lower and upper boundary
lines on `Sym.pi Tα` and `Sym.pi Tβ` for families of sets whose union has empty interior, such as
the `α`- and `β`-curves, and with limits `s.append a` and `s.append b` at its ends, where the
points of `a` lie in `K`. Suppose that `v` meets the basepoint divisor `V_p` with multiplicity
`n_p(v) = 0` for every point `p` outside `K` and `s`. Then `v t = s.append (w t)` on the closed
strip, for a strip `w` in `Sym ℂ k` which is continuous on the closed strip, holomorphic on the
open strip, and has its points in `K` on the open strip
(`TauCeti.exists_eqOn_append_of_basepointIntersectionNumber_eq_zero`).

Read the points of `v t` as the roots of the monic polynomial `P_t = ∏_{w ∈ v t} (X - w)`, whose
coefficients are holomorphic in `t`. For a point `q` outside `K`, `s`, `b` and the sets `Tα i`,
`Tβ i`, the function `t ↦ P_t(q)` does not vanish near the ends or on the boundary lines, so it has
finitely many zeros on the open strip, each counted in `n_q(v) = 0`: it has none. Every point
outside `K` and `s` is a limit of such points `q`, so by Hurwitz's theorem `P_t` does not vanish
there either. Hence the points of `v t` lie in `K` or in `s`. The number of them at a point of `s`,
counted with multiplicity, is then constant in `t` by the continuity of roots, and is read off
from `s.append a` at the negative end. So `P_t` is divisible by `P_s = ∏_{a ∈ s} (X - a)`, and the
moving part `w t` is the tuple of roots of `P_t / P_s`, whose coefficients are linear in those of
`P_t`, hence holomorphic in `t`.

With one moving point (`k = 1`) this gives the holomorphic discs in the class of an empty bigon
(`TauCeti.exists_eqOn_cons_of_basepointIntersectionNumber_eq_zero`); with two (`k = 2`) it
reduces the holomorphic discs in the class of an empty rectangle with constant coordinates to
holomorphic discs in `Sym² ℂ`.

## Main results

* `TauCeti.exists_eqOn_append_of_basepointIntersectionNumber_eq_zero`: a holomorphic strip in
  `Sym ℂ (n + k)` running between `s.append a` and `s.append b`, with domain in a closed set `K`
  containing the points of `a` but no point of `s`, keeps `n` of its points at `s`.
* `TauCeti.exists_eqOn_append_of_basepointIntersectionNumber_eq_indicator`: a holomorphic strip in
  `Sym ℂ (n + k)` with domain `Ω`, whose closure contains the points of `a` but no point of `s`, is
  `t ↦ s.append (w t)` for a holomorphic strip `w` in `Sym ℂ k` with domain `Ω`, with the
  corresponding ends and boundary conditions.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027–1158, §2.
* S. Sarkar and J. Wang, *An algorithmic way to compute Heegaard Floer homologies*,
  Ann. of Math. **171** (2010), 1213–1236, §3.
* L. Ahlfors, *Complex Analysis*, Ch. 5 (Hurwitz's theorem).
-/

public section

open Complex Filter Function Set Topology
open scoped Manifold ContDiff Polynomial

namespace TauCeti

variable {n k : ℕ} {v : ℂ → Sym ℂ (n + k)}

/-- The monic polynomial `∏_{a ∈ s.append r} (X - a)` does not vanish at a point `q` outside `s`
and `r`. -/
private theorem eval_toMonic_append_ne_zero {s : Sym ℂ n} {r : Sym ℂ k} {q : ℂ} (hqs : q ∉ s)
    (hqr : q ∉ r) : (Sym.toMonic (s.append r) : ℂ[X]).eval q ≠ 0 := fun h0 =>
  (Sym.mem_append_iff.1 (Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 h0))).elim hqs hqr

/-- A holomorphic strip `v` in `Sym ℂ (n + k)`, with boundary lines on `Sym.pi Tα` and on
`Sym.pi Tβ` and limits `s.append a` and `s.append b` at its ends, does not pass, on the open strip,
through a point `q` outside `a`, `b`, `s` and all the sets `Tα i` and `Tβ i` at which its basepoint
intersection number vanishes: its intersections with `V_q` are finitely many, as the values of
`t ↦ ∏_{w ∈ v t} (q - w)` near the ends and on the boundary lines are not zero, so each of them
counts. -/
private theorem notMem_of_basepointIntersectionNumber_eq_zero {s : Sym ℂ n} {a b : Sym ℂ k}
    {Tα Tβ : Fin (n + k) → Set ℂ} (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + k)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + k) → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (s.append a)))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (s.append b))) {q : ℂ}
    (hqa : q ∉ a) (hqb : q ∉ b) (hqs : q ∉ s) (hqα : ∀ i, q ∉ Tα i) (hqβ : ∀ i, q ∉ Tβ i)
    (hq : basepointIntersectionNumber q v {z | z.im ∈ Ioo 0 1} = 0) {z : ℂ}
    (hz : z ∈ {z : ℂ | z.im ∈ Ioo 0 1}) : q ∉ v z := by
  have hSo : IsOpen {z : ℂ | z.im ∈ Ioo 0 1} := isOpen_Ioo.preimage continuous_im
  set h : ℂ → ℂ := fun t => (Sym.toMonic (v t) : ℂ[X]).eval q
  have hΦ := Sym.continuous_eval_toMonic_const (n := n + k) q
  have hline {c : ℝ} {T : Fin (n + k) → Set ℂ} (hqT : ∀ i, q ∉ T i)
      (hvT : MapsTo v {z | z.im = c} (Sym.pi T)) (t : ℂ) (ht : t.im = c) : h t ≠ 0 := fun h0 =>
    Set.disjoint_left.1 (Sym.disjoint_basepointDivisor_pi hqT)
      (Sym.mem_basepointDivisor.2 (Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 h0))) (hvT ht)
  obtain ⟨t₀, ht₀, hht₀⟩ := exists_mem_strip_of_eventually
    (((hΦ.tendsto _).comp hva).eventually_ne (eval_toMonic_append_ne_zero hqs hqa))
  have hfin := finite_strip_inter_preimage_singleton (hΦ.comp_continuousOn hvc)
    (Sym.differentiableOn_eval_toMonic hvd q) ((hΦ.tendsto _).comp hva) ((hΦ.tendsto _).comp hvb)
    (eval_toMonic_append_ne_zero hqs hqa).symm (eval_toMonic_append_ne_zero hqs hqb).symm
    (hline hqα hvα) (hline hqβ hvβ) ht₀ hht₀
  have hset : {z : ℂ | z.im ∈ Ioo 0 1} ∩ v ⁻¹' Sym.basepointDivisor q =
      {z : ℂ | z.im ∈ Ioo 0 1} ∩ h ⁻¹' {0} := by
    ext t
    simp only [mem_inter_iff, mem_preimage, Sym.mem_basepointDivisor, mem_singleton_iff,
      ← Sym.mem_coe, Sym.mem_iff_isRoot, Polynomial.IsRoot.def, h]
  exact fun hqz => (basepointIntersectionNumber_eq_zero_iff (hset ▸ hfin) fun w hw _ =>
    analyticAt_symChartAt_of_mdifferentiableOn hSo hvd hw).1 hq z hz
      (Sym.mem_basepointDivisor.2 hqz)

/-- Under the hypotheses of `TauCeti.exists_eqOn_append_of_basepointIntersectionNumber_eq_zero`,
each tuple `v z` on the open strip consists of points of `K` and of `s`. This is Hurwitz's
theorem: a point `p₀` of `v z₀` outside `K` and `s` is a limit of points `q` outside the sets
`Tα i` and `Tβ i` and the points of `b`, which `v` misses, so the functions
`z ↦ ∏_{w ∈ v z} (q - w)`, which have no zeros, converge to one that vanishes at `z₀` without
vanishing identically. -/
private theorem mem_or_mem_of_basepointIntersectionNumber_eq_zero {K : Set ℂ} (hK : IsClosed K)
    {s : Sym ℂ n} {Tα Tβ : Fin (n + k) → Set ℂ} (hT : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅)
    (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + k)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + k) → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    {a b : Sym ℂ k} (ha : ∀ p ∈ a, p ∈ K)
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (s.append a)))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (s.append b)))
    (hdom : ∀ p ∉ K, p ∉ s → basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ {z : ℂ | z.im ∈ Ioo 0 1}) {p₀ : ℂ} (hp₀ : p₀ ∈ v z₀) :
    p₀ ∈ K ∨ p₀ ∈ s := by
  by_contra hcon
  obtain ⟨hp₀K, hp₀s⟩ := not_or.1 hcon
  set S := {z : ℂ | z.im ∈ Ioo 0 1}
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_im
  set H : ℂ → ℂ → ℂ := fun q z => (Sym.toMonic (v z) : ℂ[X]).eval q
  -- The points outside `K`, `s`, the curves and `b`, at none of which `v` passes.
  set D : Set ℂ := (K ∪ {p | p ∈ s})ᶜ ∩ (((⋃ i, Tα i) ∪ ⋃ i, Tβ i)ᶜ \ {p | p ∈ b})
  have hD : ∀ q ∈ D, ∀ z ∈ S, H q z ≠ 0 := by
    intro q hq z hz
    simp only [D, mem_inter_iff, Set.mem_sdiff, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists, mem_ofPred_eq] at hq
    obtain ⟨⟨hqK, hqs⟩, ⟨hqα, hqβ⟩, hqb⟩ := hq
    rw [Ne, ← Polynomial.IsRoot.def, ← Sym.mem_iff_isRoot, Sym.mem_coe]
    exact notMem_of_basepointIntersectionNumber_eq_zero hvc hvd hvα hvβ hva hvb
      (fun h => hqK (ha q h)) hqb hqs hqα hqβ (hdom q hqK hqs) hz
  -- As the curves have empty interior, `p₀` is a limit of points of `D`.
  have hcl : p₀ ∈ closure D :=
    ((interior_eq_empty_iff_dense_compl.1 hT).sdiff_finite
      (Multiset.finite_toSet (b : Multiset ℂ))).open_subset_closure_inter
      (hK.union (Multiset.finite_toSet (s : Multiset ℂ)).isClosed).isOpen_compl
      (show p₀ ∈ (K ∪ {p | p ∈ s})ᶜ from fun h => h.elim hp₀K hp₀s)
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  -- `H p₀` does not vanish identically, as it does not vanish near the negative end.
  have hnc : ¬∀ z ∈ S, H p₀ z = 0 := fun h0 => by
    obtain ⟨z, hz, hne⟩ := exists_mem_strip_of_eventually
      (((Sym.continuous_eval_toMonic_const p₀).tendsto (s.append a)).comp hva |>.eventually_ne
        (eval_toMonic_append_ne_zero hp₀s fun h => hp₀K (ha p₀ h)))
    exact hne (h0 z hz)
  exact hurwitz_forall_ne hSo ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm).isPreconnected
    (.of_forall fun q => Sym.differentiableOn_eval_toMonic hvd q)
    (Sym.tendstoLocallyUniformlyOn_eval_toMonic hSo (hvc.mono fun _ ht => Ioo_subset_Icc_self ht)
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hD).frequently hnc z₀ hz₀
    (Sym.mem_iff_isRoot.1 (Sym.mem_coe.2 hp₀)).eq_zero

/-- If each tuple `v z` on the open strip consists of points of a closed set `K` and of `s`, with
`s` outside `K`, and `v` tends to `s.append a` at the negative end for some tuple `a` of points of
`K`, then `v z` contains each point `q` of `s` exactly as often as `s` does. The number of points of
`v z` at `q`, counted with multiplicity, is locally constant in `z`, as the other points of `v z`
stay in a closed set away from `q`, and near the negative end it is that of `s.append a`. -/
private theorem count_eq_of_forall_mem_or_mem {K : Set ℂ} (hK : IsClosed K) {s : Sym ℂ n}
    (hsK : ∀ p ∈ s, p ∉ K) (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1}) {a : Sym ℂ k}
    (ha : ∀ p ∈ a, p ∈ K)
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (s.append a)))
    (hroots : ∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, ∀ w ∈ v z, w ∈ K ∨ w ∈ s) {q : ℂ} (hq : q ∈ s)
    {z : ℂ} (hz : z ∈ {z : ℂ | z.im ∈ Ioo 0 1}) :
    (v z : Multiset ℂ).count q = (s : Multiset ℂ).count q := by
  classical
  set S := {z : ℂ | z.im ∈ Ioo 0 1}
  -- The tuples of the open strip, with the tuple at its negative end, form a connected set.
  set P := insert (s.append a) (v '' S)
  have hP : IsPreconnected P := by
    have hS : IsPreconnected (v '' S) :=
      ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm).isPreconnected.image v
        (hvc.mono fun t ht => Ioo_subset_Icc_self ht)
    refine hS.subset_closure (subset_insert _ _) (insert_subset_iff.2 ⟨?_, subset_closure⟩)
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨t, ht, htN⟩ := exists_mem_strip_of_eventually (hva hN)
    exact ⟨v t, htN, mem_image_of_mem v ht⟩
  -- Their points lie in `{q}` or in the closed set `K ∪ (s \ {q})`, which does not contain `q`.
  set V : Set ℂ := K ∪ ({p | p ∈ s} \ {q})
  have hV : IsClosed V := hK.union (Multiset.finite_toSet (s : Multiset ℂ)).sdiff.isClosed
  have hUV : SeparatedNhds {q} V := normal_separation isClosed_singleton hV
    (disjoint_singleton_left.2 fun h => h.elim (hsK q hq) fun h => h.2 rfl)
  have hroots' : ∀ m ∈ P, ∀ w ∈ (Sym.toMonic m : ℂ[X]).roots, w ∈ {q} ∪ V := by
    rintro m hm w hw
    rw [Sym.roots_toMonic, Sym.mem_coe] at hw
    have hKs : w ∈ K ∨ w ∈ s := by
      rcases hm with rfl | ⟨t, ht, rfl⟩
      · exact (Sym.mem_append_iff.1 hw).symm.imp (ha w) id
      · exact hroots t ht w hw
    by_cases hwq : w = q
    · exact .inl hwq
    · exact .inr (hKs.imp id fun hws => ⟨hws, hwq⟩)
  have h := Polynomial.countP_roots_eq_of_isPreconnected
    (F := fun m : Sym ℂ (n + k) => (Sym.toMonic m : ℂ[X])) hP (n := n + k)
    (fun _ _ i hi => ((continuous_const.mul (Sym.continuous_esymm (n + k - i))).congr
      fun m' => (Sym.coeff_toMonic m' hi).symm).continuousAt)
    (fun _ _ => .of_forall fun m' => by
      rw [Polynomial.degree_eq_natDegree (Sym.monic_toMonic m').ne_zero, Sym.natDegree_toMonic])
    hUV hroots' (mem_insert_of_mem _ (mem_image_of_mem v hz)) (mem_insert _ _)
  have hcount (m : Multiset ℂ) : m.countP (· ∈ ({q} : Set ℂ)) = m.count q := by
    rw [Multiset.count_eq_card_filter_eq, Multiset.countP_eq_card_filter]
    exact congrArg _ (Multiset.filter_congr fun w _ => by simp [eq_comm])
  simp only [Sym.roots_toMonic, Sym.coe_append] at h
  rw [← hcount, ← hcount, h, Multiset.countP_add, add_eq_left, Multiset.countP_eq_zero]
  exact fun w hw hwq => hsK q hq (mem_singleton_iff.1 hwq ▸ ha w (Sym.mem_coe.1 hw))

/-- An unordered `(n + k)`-tuple `m` of points of `ℂ` which contains each point of the `n`-tuple
`s` exactly as often as `s` does, and otherwise only points of a set `K`, is `s.append r` for a
`k`-tuple `r` of points of `K`. -/
private theorem exists_eq_append_of_count_eq {K : Set ℂ} {s : Sym ℂ n} {m : Sym ℂ (n + k)}
    (hm : ∀ w ∈ m, w ∈ K ∨ w ∈ s)
    (hcount : ∀ q ∈ s, (m : Multiset ℂ).count q = (s : Multiset ℂ).count q) :
    ∃ r : Sym ℂ k, m = s.append r ∧ ∀ w ∈ r, w ∈ K := by
  classical
  have hle : (s : Multiset ℂ) ≤ m := Multiset.le_iff_count.2 fun a => by
    by_cases ha : a ∈ s
    · exact (hcount a ha).ge
    · simp [Multiset.count_eq_zero_of_notMem (Sym.mem_coe.not.2 ha)]
  have hcard : Multiset.card ((m : Multiset ℂ) - (s : Multiset ℂ)) = k := by
    rw [Multiset.card_sub hle, Sym.card_coe, Sym.card_coe, Nat.add_sub_cancel_left]
  refine ⟨Sym.mk ((m : Multiset ℂ) - (s : Multiset ℂ)) hcard, Sym.coe_injective ?_, fun w hw => ?_⟩
  · rw [Sym.coe_append, Sym.coe_mk]
    exact (add_tsub_cancel_of_le hle).symm
  · have hw' : w ∈ (m : Multiset ℂ) - (s : Multiset ℂ) := by rwa [← Sym.mem_coe, Sym.coe_mk] at hw
    refine (hm w (Sym.mem_coe.1 (Multiset.mem_of_le (Multiset.sub_le_self _ _) hw'))).resolve_right
      fun hws => ?_
    rw [← Multiset.count_pos, Multiset.count_sub, hcount w hws, Nat.sub_self] at hw'
    exact lt_irrefl 0 hw'

/-- **A holomorphic strip with domain off its constant coordinates keeps them fixed.** Let `K` be
a closed subset of `ℂ`, such as the closure of a bigon or of a rectangle, `s` an unordered
`n`-tuple of points outside `K`, and `Tα` and `Tβ` families of `n + k` sets, such as the `α`- and
`β`-curves of a Heegaard diagram, whose union has empty interior. Let `v` be a strip in
`Sym ℂ (n + k)`, continuous on the closed strip `0 ≤ Im z ≤ 1` and holomorphic on the open strip,
with lower line on `Sym.pi Tα`, upper line on `Sym.pi Tβ`, and limits `s.append a` and
`s.append b` at its ends, where the points of `a` lie in `K`. If `v` meets the basepoint divisor
`V_p` with multiplicity `0` for each point `p` outside `K` and `s`, then `v` keeps `n` of its points
at `s` and moves the other `k` inside `K`: `v t = s.append (w t)` on the closed strip, with `w` a
strip in `Sym ℂ k`, continuous on the closed strip and holomorphic on the open strip, whose points
lie in `K` on the open strip, and which tends to `a` and `b` at the ends. -/
theorem exists_eqOn_append_of_basepointIntersectionNumber_eq_zero {K : Set ℂ} (hK : IsClosed K)
    {s : Sym ℂ n} (hsK : ∀ p ∈ s, p ∉ K) {Tα Tβ : Fin (n + k) → Set ℂ}
    (hT : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅) (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + k)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + k) → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    {a b : Sym ℂ k} (ha : ∀ p ∈ a, p ∈ K)
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (s.append a)))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (s.append b)))
    (hdom : ∀ p ∉ K, p ∉ s → basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = 0) :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := k)
    ∃ w : ℂ → Sym ℂ k, ContinuousOn w {z | z.im ∈ Icc 0 1} ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin k → ℂ) w {z | z.im ∈ Ioo 0 1} ∧
      (∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, ∀ p ∈ w z, p ∈ K) ∧
      Tendsto w (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a) ∧
      Tendsto w (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b) ∧
      EqOn v (fun t => s.append (w t)) {z | z.im ∈ Icc 0 1} := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := k)
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := n + k)
  have hroots (z) (hz : z ∈ {z : ℂ | z.im ∈ Ioo 0 1}) (w) (hw : w ∈ v z) :=
    mem_or_mem_of_basepointIntersectionNumber_eq_zero hK hT hvc hvd hvα hvβ ha hva hvb hdom hz hw
  have happ (z) (hz : z ∈ {z : ℂ | z.im ∈ Ioo 0 1}) :=
    exists_eq_append_of_count_eq (hroots z hz) fun _ hq =>
      count_eq_of_forall_mem_or_mem hK hsK hvc ha hva hroots hq hz
  -- The moving part is the image of `v` under a holomorphic left inverse `G` of `s.append`.
  obtain ⟨G, hG, hGs⟩ := Sym.exists_contMDiff_leftInverse_append_right (n := k) s
  set w : ℂ → Sym ℂ k := fun t => G (v t)
  have hwc : ContinuousOn w {z | z.im ∈ Icc 0 1} := hG.continuous.comp_continuousOn hvc
  have hwd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin k → ℂ) w {z | z.im ∈ Ioo 0 1} :=
    (hG.mdifferentiable (by simp)).comp_mdifferentiableOn hvd
  have hwr {t : ℂ} {r : Sym ℂ k} (h : v t = s.append r) : w t = r := by
    simp only [w, h]
    exact hGs r
  have heq : ∀ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, v z = s.append (w z) ∧ ∀ p ∈ w z, p ∈ K :=
    fun z hz => by
      obtain ⟨r, hr, hrK⟩ := happ z hz
      rw [hwr hr]
      exact ⟨hr, hrK⟩
  refine ⟨w, hwc, hwd, fun z hz => (heq z hz).2, hGs a ▸ (hG.continuous.tendsto _).comp hva,
    hGs b ▸ (hG.continuous.tendsto _).comp hvb, ?_⟩
  -- The identity `v = s.append w` extends from the open strip to the closed strip by continuity.
  have hclosure : {z : ℂ | z.im ∈ Icc 0 1} ⊆ closure {z : ℂ | z.im ∈ Ioo 0 1} := by
    simp only [← mem_preimage, ofPred_mem_eq]
    rw [closure_preimage_im, closure_Ioo zero_ne_one]
  exact EqOn.of_subset_closure (fun z hz => (heq z hz).1) hvc
    ((Sym.continuous_append.comp (Continuous.prodMk_right s)).comp_continuousOn hwc)
    (fun z hz => Ioo_subset_Icc_self hz) hclosure

/-- **A holomorphic strip with the domain of an empty polygon moves only its corners.** Let `Ω` be
a subset of `ℂ`, such as an empty embedded bigon or rectangle of a Heegaard diagram, `s` an
unordered `n`-tuple of points outside the closure of `Ω`, and `Tα` and `Tβ` families of `n + k`
sets whose union has empty interior. Let `v` be a strip in `Sym ℂ (n + k)`, continuous on the
closed strip `0 ≤ Im z ≤ 1` and holomorphic on the open strip, with lower line on `Sym.pi Tα`,
upper line on `Sym.pi Tβ`, and limits `s.append a` and `s.append b` at its ends, where the points
of `a` lie in the closure of `Ω`. If `v` meets the basepoint divisor `V_p` of each point `p ∉ s`
with multiplicity `1` if `p ∈ Ω` and `0` otherwise, then `v t = s.append (w t)` on the closed
strip for a strip `w` in `Sym ℂ k` which is continuous on the closed strip, holomorphic on the open
strip, has the points of its lower and upper lines in `⋃ i, Tα i` and `⋃ i, Tβ i`, tends to `a`
and `b` at the ends, and has domain `Ω`: it meets `V_p` with multiplicity `1` if `p ∈ Ω` and `0`
otherwise, for every point `p`. -/
theorem exists_eqOn_append_of_basepointIntersectionNumber_eq_indicator {Ω : Set ℂ}
    {s : Sym ℂ n} (hsΩ : ∀ p ∈ s, p ∉ closure Ω) {Tα Tβ : Fin (n + k) → Set ℂ}
    (hT : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅) (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := n + k)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin (n + k) → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    {a b : Sym ℂ k} (ha : ∀ p ∈ a, p ∈ closure Ω)
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (s.append a)))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 (s.append b)))
    (hdom : ∀ p ∉ s, basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p) :
    letI := symChartedSpace (K := ℂ) (α := ℂ) (n := k)
    ∃ w : ℂ → Sym ℂ k, ContinuousOn w {z | z.im ∈ Icc 0 1} ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin k → ℂ) w {z | z.im ∈ Ioo 0 1} ∧
      (∀ z : ℂ, z.im = 0 → ∀ p ∈ w z, p ∈ ⋃ i, Tα i) ∧
      (∀ z : ℂ, z.im = 1 → ∀ p ∈ w z, p ∈ ⋃ i, Tβ i) ∧
      Tendsto w (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a) ∧
      Tendsto w (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b) ∧
      (∀ p, basepointIntersectionNumber p w {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p) ∧
      EqOn v (fun t => s.append (w t)) {z | z.im ∈ Icc 0 1} := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := k)
  obtain ⟨w, hwc, hwd, hwK, hwa, hwb, hvw⟩ :=
    exists_eqOn_append_of_basepointIntersectionNumber_eq_zero isClosed_closure hsΩ hT hvc hvd hvα
      hvβ ha hva hvb fun p hp hps => by
        rw [hdom p hps, indicator_of_notMem fun h => hp (subset_closure h)]
  have hS : IsOpen {z : ℂ | z.im ∈ Ioo 0 1} := isOpen_Ioo.preimage continuous_im
  -- On a boundary line, the points of `w z` are points of `v z ∈ Sym.pi T`.
  have hline {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {T : Fin (n + k) → Set ℂ}
      (hvT : MapsTo v {z | z.im = c} (Sym.pi T)) (z : ℂ) (hz : z.im = c) (p : ℂ)
      (hp : p ∈ w z) : p ∈ ⋃ i, T i := by
    have hzC : z ∈ {z : ℂ | z.im ∈ Icc 0 1} := by
      simp only [mem_ofPred_eq]
      rw [hz]
      exact hc
    obtain ⟨x, hx, hxv⟩ := Sym.mem_pi_iff.1 (hvT hz)
    have hpv : p ∈ v z := by
      rw [hvw hzC]
      exact Sym.mem_append_iff.2 (.inr hp)
    rw [← hxv] at hpv
    obtain ⟨i, rfl⟩ := Sym.mem_ofFn.1 hpv
    exact mem_iUnion.2 ⟨i, hx i⟩
  refine ⟨w, hwc, hwd, hline ⟨le_rfl, zero_le_one⟩ hvα, hline ⟨zero_le_one, le_rfl⟩ hvβ, hwa, hwb,
    fun p => ?_, hvw⟩
  by_cases hps : p ∈ s
  · -- on the open strip the points of `w` lie in the closure of `Ω`, which does not contain `p`
    rw [indicator_of_notMem fun h => hsΩ p hps (subset_closure h)]
    exact basepointIntersectionNumber_eq_zero_of_forall_notMem fun t ht hmem =>
      hsΩ p hps (hwK t ht p (Sym.mem_basepointDivisor.1 hmem))
  · -- off `s`, adjoining `s` does not change the basepoint multiplicity
    rw [← hdom p hps, basepointIntersectionNumber_congr hS subset_rfl fun t ht =>
      hvw (Ioo_subset_Icc_self ht), basepointIntersectionNumber_append_right hS hwd hps]

end TauCeti
