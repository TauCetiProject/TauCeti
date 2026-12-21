/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Sym.Pi
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Number
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Strip.Basic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Plane
import TauCeti.Geometry.Manifold.SymmetricPower.ElementarySymmetric
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Holomorphic strips in the symmetric power of the plane and their domains

A holomorphic disc in the symmetric power `Sym^m ℂ`, in the strip model of Heegaard Floer
homology, is a map `v` from the closed strip `0 ≤ Im z ≤ 1` to `Sym ℂ m`, holomorphic on the open
strip `S = {0 < Im z < 1}`, with its lower boundary line on a product torus `Sym.pi Tα`, its upper
line on `Sym.pi Tβ`, and limits `a` and `b` at the two ends. Its domain is recorded by the
multiplicities `n_p(v)` with which it meets the basepoint divisors `V_p`
(`TauCeti.basepointIntersectionNumber`). This file shows how far the domain controls the points
of the tuples `v t`.

**Confinement.** If `n_p(v) = 0` for every point `p` of an open set `O`, and the curves `Tα i`,
`Tβ i` have empty interior together, then no tuple `v t` with `t ∈ S` contains a point of the
closure of `O`, other than a point lying in both end tuples
(`TauCeti.notMem_of_mem_closure_of_forall_basepointIntersectionNumber_eq_zero`). For a point `q`
of `O` off the curves and the ends, the zeros of `t ↦ ∏_{w ∈ v t} (q - w)` on `S` are finitely
many, as this function does not vanish near the ends or on the boundary lines, so each of them is
counted by `n_q(v) = 0`: there are none
(`TauCeti.notMem_of_basepointIntersectionNumber_eq_zero`). The points of `O` off the curves and the
ends are dense in the closure of `O`, so Hurwitz's theorem carries this to the whole closure. In
particular, when `n_p(v) = 0` for every point `p` outside the closure of an open set `Ω` with
`interior (closure Ω) = Ω`, for instance when the domain of `v` is `Ω`, and the two end tuples have
no common point, every point of every tuple `v t` with `t ∈ S` lies in `Ω`
(`TauCeti.mem_of_forall_basepointIntersectionNumber_eq_zero`).

**The parameter map.** If `n_q(v) = 1` for every point `q` of an open set `Ω`, then each `q ∈ Ω`
lies in `v t` for exactly one `t ∈ S`, and the map `T : Ω → S` sending `q` to this parameter is
holomorphic (`TauCeti.exists_differentiableOn_of_basepointIntersectionNumber_eq_one`). The
intersection of `v` with `V_q` at `T q` has order one, so `t ↦ ∏_{w ∈ v t} (q - w)` has a simple
zero there (`TauCeti.basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic`), and the implicit
function theorem, applied to `(q, t) ↦ ∏_{w ∈ v t} (q - w)`, gives `T` near `q`. This is the map of
Lipshitz's cylindrical reformulation: the tautological correspondence identifies the source of a
holomorphic disc in the symmetric power, here `Ω`, with a branched cover of the strip.

**The boundary.** Let `T` send each `q ∈ Ω` to a parameter `T q ∈ S` with `q ∈ v (T q)`, let `p₀` be
a point outside both end tuples that no tuple `v t`, `t ∈ S`, contains, such as a frontier point of
`Ω` in the situation above. If `p₀` lies on no curve `Tβ i`, then `Im (T q) → 0` as `q → p₀` in `Ω`
(`TauCeti.tendsto_im_nhdsWithin_zero_of_forall_notMem`); if it lies on no curve `Tα i`, then
`Im (T q) → 1` (`TauCeti.tendsto_im_nhdsWithin_one_of_forall_notMem`). The parameters `T q` cannot
escape to the ends, where the tuples are close to `a` and `b`, nor accumulate at a parameter of
`S` or of the wrong boundary line, where the tuples stay away from `p₀`.
When `v` has domain `Ω`, meeting `V_p` with multiplicity `1` if `p ∈ Ω` and `0` otherwise, with
`interior (closure Ω) = Ω`, the frontier points of `Ω` lie in no tuple `v t`, `t ∈ S`, so the
parameter map of `v` has these boundary values
(`TauCeti.exists_differentiableOn_tendsto_im_of_basepointIntersectionNumber_eq_indicator`).

## Main results

* `TauCeti.notMem_of_basepointIntersectionNumber_eq_zero`: a point off the curves and the ends
  with `n_q(v) = 0` lies in no tuple `v t`, `t ∈ S`.
* `TauCeti.notMem_of_mem_closure_of_forall_basepointIntersectionNumber_eq_zero`: the same for the
  closure of an open set of such points.
* `TauCeti.mem_of_forall_basepointIntersectionNumber_eq_zero`: with multiplicity zero outside the
  closure of `Ω`, the tuples `v t`, `t ∈ S`, consist of points of `Ω`.
* `TauCeti.exists_differentiableOn_of_basepointIntersectionNumber_eq_one`: on an open set where
  `n_q(v) = 1`, the parameter map is holomorphic.
* `TauCeti.tendsto_im_nhdsWithin_zero_of_forall_notMem`,
  `TauCeti.tendsto_im_nhdsWithin_one_of_forall_notMem`: the boundary values of its imaginary part.
* `TauCeti.exists_differentiableOn_tendsto_im_of_basepointIntersectionNumber_eq_indicator`: the
  parameter map of a strip with domain `Ω` and its boundary values on the frontier of `Ω`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027–1158, §2.
* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. **10**
  (2006), 955–1097, §13 (the tautological correspondence).
* L. Ahlfors, *Complex Analysis*, Ch. 5 (Hurwitz's theorem).
-/

public section

open Complex Filter Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {m : ℕ} {v : ℂ → Sym ℂ m} {Tα Tβ : Fin m → Set ℂ} {a b : Sym ℂ m}

/-- **A point with multiplicity zero is in no tuple of a holomorphic strip.** Let `v` be a strip in
`Sym^m ℂ`, continuous on the closed strip `0 ≤ Im z ≤ 1` and holomorphic on the open strip, with
its lower line on `Sym.pi Tα`, its upper line on `Sym.pi Tβ`, and limits `a` and `b` at its ends.
A point `q` outside `a`, `b` and all the sets `Tα i` and `Tβ i`, at which the basepoint
intersection number `n_q(v)` on the open strip vanishes, lies in no tuple `v z` with `z` in the
open strip: the zeros of `t ↦ ∏_{w ∈ v t} (q - w)` on the open strip are finitely many, as it does
not vanish near the ends or on the boundary lines, so each of them counts. -/
theorem notMem_of_basepointIntersectionNumber_eq_zero (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b)) {q : ℂ} (hqa : q ∉ a)
    (hqb : q ∉ b) (hqα : ∀ i, q ∉ Tα i) (hqβ : ∀ i, q ∉ Tβ i)
    (hq : basepointIntersectionNumber q v {z | z.im ∈ Ioo 0 1} = 0) {z : ℂ}
    (hz : z ∈ {z : ℂ | z.im ∈ Ioo 0 1}) : q ∉ v z := by
  have hSo : IsOpen {z : ℂ | z.im ∈ Ioo 0 1} := isOpen_Ioo.preimage continuous_im
  set h : ℂ → ℂ := fun t => (Sym.toMonic (v t) : Polynomial ℂ).eval q
  have hΦ := Sym.continuous_eval_toMonic_const (n := m) q
  have hline {c : ℝ} {T : Fin m → Set ℂ} (hqT : ∀ i, q ∉ T i)
      (hvT : MapsTo v {z | z.im = c} (Sym.pi T)) (t : ℂ) (ht : t.im = c) : h t ≠ 0 := fun h0 =>
    Set.disjoint_left.1 (Sym.disjoint_basepointDivisor_pi hqT)
      (Sym.mem_basepointDivisor.2 (Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 h0))) (hvT ht)
  obtain ⟨t₀, ht₀, hht₀⟩ := exists_mem_strip_of_eventually
    (((hΦ.tendsto _).comp hva).eventually_ne (Sym.eval_toMonic_ne_zero hqa))
  have hfin := finite_strip_inter_preimage_singleton (hΦ.comp_continuousOn hvc)
    (Sym.differentiableOn_eval_toMonic hvd q) ((hΦ.tendsto _).comp hva) ((hΦ.tendsto _).comp hvb)
    (Sym.eval_toMonic_ne_zero hqa).symm (Sym.eval_toMonic_ne_zero hqb).symm (hline hqα hvα)
    (hline hqβ hvβ) ht₀ hht₀
  have hset : {z : ℂ | z.im ∈ Ioo 0 1} ∩ v ⁻¹' Sym.basepointDivisor q =
      {z : ℂ | z.im ∈ Ioo 0 1} ∩ h ⁻¹' {0} := by
    ext t
    simp only [mem_inter_iff, mem_preimage, Sym.mem_basepointDivisor, mem_singleton_iff,
      ← Sym.mem_coe, Sym.mem_iff_isRoot, Polynomial.IsRoot.def, h]
  exact fun hqz => (basepointIntersectionNumber_eq_zero_iff (hset ▸ hfin) fun w hw _ =>
    analyticAt_symChartAt_of_mdifferentiableOn hSo hvd hw).1 hq z hz
      (Sym.mem_basepointDivisor.2 hqz)

/-- **Confinement by the domain.** Let `v` be a holomorphic strip in `Sym^m ℂ` as in
`TauCeti.notMem_of_basepointIntersectionNumber_eq_zero`, and suppose that the sets `Tα i` and
`Tβ i` have empty interior together. If `n_p(v) = 0` for every point `p` of an open set `O`, then
no tuple `v z` with `z` in the open strip contains a point `p₀` of the closure of `O` which lies
outside one of the end tuples `a`, `b`. This is Hurwitz's theorem: `p₀` is a limit of points `q`
of `O` outside the curves and the ends, at which the functions `z ↦ ∏_{w ∈ v z} (q - w)` have no
zeros on the open strip, and their limit `z ↦ ∏_{w ∈ v z} (p₀ - w)` does not vanish near the end
whose tuple avoids `p₀`. -/
theorem notMem_of_mem_closure_of_forall_basepointIntersectionNumber_eq_zero
    (hT : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅) (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b)) {O : Set ℂ}
    (hO : IsOpen O) (hdom : ∀ p ∈ O, basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = 0)
    {p₀ : ℂ} (hp₀ : p₀ ∈ closure O) (hp₀ab : p₀ ∉ a ∨ p₀ ∉ b) {z₀ : ℂ}
    (hz₀ : z₀ ∈ {z : ℂ | z.im ∈ Ioo 0 1}) : p₀ ∉ v z₀ := by
  intro hp₀v
  set S := {z : ℂ | z.im ∈ Ioo 0 1}
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_im
  set H : ℂ → ℂ → ℂ := fun q z => (Sym.toMonic (v z) : Polynomial ℂ).eval q
  -- The points of `O` off the curves and off the ends, at none of which `v` passes.
  set E : Set ℂ := {p | p ∈ a} ∪ {p | p ∈ b}
  have hE : E.Finite := (Multiset.finite_toSet (a : Multiset ℂ)).union
    (Multiset.finite_toSet (b : Multiset ℂ))
  set D : Set ℂ := O ∩ (((⋃ i, Tα i) ∪ ⋃ i, Tβ i)ᶜ \ E)
  have hD : ∀ q ∈ D, ∀ z ∈ S, H q z ≠ 0 := by
    intro q hq z hz
    simp only [D, E, mem_inter_iff, Set.mem_sdiff, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists, mem_ofPred_eq] at hq
    obtain ⟨hqO, ⟨hqα, hqβ⟩, hqa, hqb⟩ := hq
    rw [Ne, ← Polynomial.IsRoot.def, ← Sym.mem_iff_isRoot, Sym.mem_coe]
    exact notMem_of_basepointIntersectionNumber_eq_zero hvc hvd hvα hvβ hva hvb hqa hqb hqα hqβ
      (hdom q hqO) hz
  -- As the curves have empty interior and `E` is finite, `p₀` is a limit of points of `D`.
  have hcl : p₀ ∈ closure D :=
    closure_minimal (((interior_eq_empty_iff_dense_compl.1 hT).sdiff_finite
      hE).open_subset_closure_inter hO) isClosed_closure hp₀
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  -- `H p₀` does not vanish identically, as it does not vanish near one of the ends.
  have hnc : ¬∀ z ∈ S, H p₀ z = 0 := fun h0 => by
    rcases hp₀ab with hp₀a | hp₀b
    · obtain ⟨z, hz, hne⟩ := exists_mem_strip_of_eventually
        (((Sym.continuous_eval_toMonic_const p₀).tendsto a).comp hva |>.eventually_ne
          (Sym.eval_toMonic_ne_zero hp₀a))
      exact hne (h0 z hz)
    · obtain ⟨z, hz, hne⟩ := exists_mem_strip_of_eventually
        (((Sym.continuous_eval_toMonic_const p₀).tendsto b).comp hvb |>.eventually_ne
          (Sym.eval_toMonic_ne_zero hp₀b))
      exact hne (h0 z hz)
  exact hurwitz_forall_ne hSo ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm).isPreconnected
    (.of_forall fun q => Sym.differentiableOn_eval_toMonic hvd q)
    (Sym.tendstoLocallyUniformlyOn_eval_toMonic hSo (hvc.mono fun _ ht => Ioo_subset_Icc_self ht)
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hD).frequently hnc z₀ hz₀
    (Sym.mem_iff_isRoot.1 (Sym.mem_coe.2 hp₀v)).eq_zero

/-- **A holomorphic strip with domain `Ω` has its points in `Ω`.** Let `Ω` be an open set with
`interior (closure Ω) = Ω`, such as a Jordan domain, and let `v` be a holomorphic strip in
`Sym^m ℂ` as in `TauCeti.notMem_of_basepointIntersectionNumber_eq_zero`, whose end tuples `a` and
`b` have no common point and whose boundary curves `Tα i`, `Tβ i` have empty interior together. If
`v` meets the basepoint divisor `V_p` with multiplicity `0` for every `p` outside the closure of
`Ω`, then every point of every tuple `v z` with `z` in the open strip lies in `Ω`. -/
theorem mem_of_forall_basepointIntersectionNumber_eq_zero {Ω : Set ℂ}
    (hΩ : interior (closure Ω) = Ω) (hab : ∀ p ∈ a, p ∉ b)
    (hT : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅) (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b))
    (hdom : ∀ p ∉ closure Ω, basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = 0) {z : ℂ}
    (hz : z ∈ {z : ℂ | z.im ∈ Ioo 0 1}) {p : ℂ} (hp : p ∈ v z) : p ∈ Ω := by
  by_contra hpΩ
  have hcl : p ∈ closure (closure Ω)ᶜ := by
    rw [closure_compl, hΩ]
    exact hpΩ
  exact notMem_of_mem_closure_of_forall_basepointIntersectionNumber_eq_zero hT hvc hvd hvα hvβ hva
    hvb isClosed_closure.isOpen_compl hdom hcl
    ((em (p ∈ a)).elim (fun hpa => .inr (hab p hpa)) .inl) hz hp

/-! ### The parameter map -/

/-- **The parameter of a simple intersection depends holomorphically on the point.** Let `v` be
holomorphic on the open strip, and let `v` meet `V_{q₀}` with order one at a parameter `t₀` of the
open strip. Then near `q₀` there is a holomorphic choice `ψ q` of a parameter of the open strip with
`q ∈ v (ψ q)`. This is the implicit function theorem for `(q, t) ↦ ∏_{w ∈ v t} (q - w)`, whose
partial derivative in `t` at `(q₀, t₀)` does not vanish, since `t ↦ ∏_{w ∈ v t} (q₀ - w)` has a
simple zero at `t₀` (`TauCeti.basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic`). -/
private theorem exists_differentiableAt_eventually_mem_of_basepointIntersectionOrder_eq_one
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v {z | z.im ∈ Ioo 0 1}) {q₀ t₀ : ℂ}
    (ht₀ : t₀ ∈ {z : ℂ | z.im ∈ Ioo 0 1}) (hq₀ : q₀ ∈ v t₀)
    (hord : basepointIntersectionOrder q₀ v t₀ = 1) :
    ∃ ψ : ℂ → ℂ, DifferentiableAt ℂ ψ q₀ ∧
      ∀ᶠ q in 𝓝 q₀, ψ q ∈ {z : ℂ | z.im ∈ Ioo 0 1} ∧ q ∈ v (ψ q) := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
  set S := {z : ℂ | z.im ∈ Ioo 0 1}
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_im
  -- The function `F (q, t) = ∏_{w ∈ v t} (q - w)` is analytic near `(q₀, t₀)`.
  set F : ℂ × ℂ → ℂ := fun p => (Sym.toMonic (v p.2) : Polynomial ℂ).eval p.1
  have hc : AnalyticAt ℂ (fun t => Sym.coeffEquiv ℂ m (v t)) t₀ :=
    (Sym.mdifferentiableOn_iff_differentiableOn_coeffEquiv.1 hvd).analyticAt (hSo.mem_nhds ht₀)
  have hF : F = fun p => p.1 ^ m + ∑ i : Fin m, Sym.coeffEquiv ℂ m (v p.2) i * p.1 ^ (i : ℕ) := by
    funext p
    simp only [F, Sym.toMonic_eq_monicOfCoeff_coeffEquiv, TauCeti.Polynomial.eval_monicOfCoeff]
  have hFa : AnalyticAt ℂ F (q₀, t₀) := by
    rw [hF]
    refine (analyticAt_fst.pow m).add (Finset.analyticAt_fun_sum _ fun i _ => ?_)
    exact ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt
      _).comp hc).comp_of_eq analyticAt_snd rfl).mul (analyticAt_fst.pow _)
  -- Its derivative `L` in `t` at `(q₀, t₀)` does not vanish, since `t ↦ F (q₀, t)` has a simple
  -- zero at `t₀`: otherwise its order there would be at least two.
  have hF0 : F (q₀, t₀) = 0 := Sym.mem_iff_isRoot.1 (Sym.mem_coe.2 hq₀)
  set L := fderiv ℂ F (q₀, t₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ
  have hL : HasFDerivAt (fun t => F (q₀, t)) L t₀ :=
    hFa.differentiableAt.hasFDerivAt.comp t₀ (hasFDerivAt_prodMk_right q₀ t₀)
  have hL0 : L ≠ 0 := by
    intro h0
    have hg : AnalyticAt ℂ (fun t => F (q₀, t)) t₀ := hFa.comp (analyticAt_const.prod analyticAt_id)
    have h2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun t => F (q₀, t)) t₀ := by
      refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg).2 fun i hi => ?_
      interval_cases i
      · simpa using hF0
      · rw [iteratedDeriv_one, hL.hasDerivAt.deriv, h0]
        simp
    rw [← basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic
      (hvd.continuousOn.continuousAt (hSo.mem_nhds ht₀))
      (analyticAt_symChartAt_of_mdifferentiableOn hSo hvd ht₀), hord] at h2
    norm_num at h2
  -- The implicit function theorem follows the zero `t₀` of `F (q₀, ·)` holomorphically in `q`.
  obtain ⟨ψ, hψ₀, hψd, hψF, -⟩ := hFa.contDiffAt.exists_contDiffAt_zero_continuation (n := ω)
    (by simp) hF0 hL (ContinuousLinearMap.isInvertible_iff_ne_zero.2 hL0)
  refine ⟨ψ, hψd.differentiableAt (by simp), ?_⟩
  filter_upwards [hψF, hψd.continuousAt.tendsto.eventually (hψ₀ ▸ hSo.mem_nhds ht₀)]
    with q hqF hqS
  exact ⟨hqS, Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 hqF)⟩

/-- **The parameter map of a holomorphic strip of multiplicity one is holomorphic.** Let `v` be a
strip in `Sym^m ℂ`, holomorphic on the open strip `S = {0 < Im z < 1}`, and `Ω` an open set of
points `q` at which `v` meets the basepoint divisor `V_q` with multiplicity `n_q(v) = 1` on `S`.
Then there is a holomorphic map `T` from `Ω` to `S` such that, for `q ∈ Ω` and `t ∈ S`, the tuple
`v t` contains `q` exactly when `t = T q`. -/
theorem exists_differentiableOn_of_basepointIntersectionNumber_eq_one {Ω : Set ℂ}
    (hΩo : IsOpen Ω)
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hdom : ∀ q ∈ Ω, basepointIntersectionNumber q v {z | z.im ∈ Ioo 0 1} = 1) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T Ω ∧ MapsTo T Ω {z | z.im ∈ Ioo 0 1} ∧
      ∀ q ∈ Ω, ∀ t ∈ {z : ℂ | z.im ∈ Ioo 0 1}, q ∈ v t ↔ T q = t := by
  classical
  set S := {z : ℂ | z.im ∈ Ioo 0 1}
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_im
  set T : ℂ → ℂ := fun q => if h : ∃ t ∈ S, q ∈ v t then h.choose else 0
  -- Each `q ∈ Ω` lies in `v t` for exactly one `t ∈ S`, namely `T q`, with order one.
  have hT (q : ℂ) (hq : q ∈ Ω) : T q ∈ S ∧ (∀ t ∈ S, q ∈ v t ↔ T q = t) ∧
      basepointIntersectionOrder q v (T q) = 1 := by
    obtain ⟨t, ht, hord⟩ := exists_inter_preimage_eq_singleton_of_basepointIntersectionNumber_eq_one
      (fun w hw _ => analyticAt_symChartAt_of_mdifferentiableOn hSo hvd hw) (hdom q hq)
    have hmem (t' : ℂ) : t' ∈ S ∧ q ∈ v t' ↔ t' = t := by
      rw [← mem_singleton_iff, ← ht, mem_inter_iff, mem_preimage, Sym.mem_basepointDivisor]
    have hex : ∃ t ∈ S, q ∈ v t := ⟨t, ((hmem t).2 rfl)⟩
    have hTq : T q = t := by
      simp only [T, hex, ↓reduceDIte]
      exact (hmem _).1 hex.choose_spec
    refine ⟨hTq ▸ ((hmem t).2 rfl).1, fun t' ht' => ?_, hTq ▸ hord⟩
    rw [hTq, eq_comm]
    exact ⟨fun h => (hmem t').1 ⟨ht', h⟩, fun h => ((hmem t').2 h).2⟩
  refine ⟨T, fun q₀ hq₀ => ?_, fun q hq => (hT q hq).1, fun q hq => (hT q hq).2.1⟩
  -- Near `q₀`, `T` is the holomorphic parameter of the intersection near `T q₀`.
  obtain ⟨ht₀, hchar₀, hord₀⟩ := hT q₀ hq₀
  obtain ⟨ψ, hψd, hψ⟩ := exists_differentiableAt_eventually_mem_of_basepointIntersectionOrder_eq_one
    hvd ht₀ ((hchar₀ _ ht₀).2 rfl) hord₀
  refine (hψd.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hψ, hΩo.mem_nhds hq₀] with q hq hqΩ
  exact ((hT q hqΩ).2.1 (ψ q) hq.1).1 hq.2

/-! ### The boundary values of the parameter map -/

/-- Let `T` send each point `q` of `Ω` to a parameter `T q` of the open strip with `q ∈ v (T q)`,
and let `p₀` be a point outside both end tuples. Near `p₀`, the parameters `T q` avoid every closed
subset `K` of the closed strip on which no tuple `v t` contains `p₀`: they cannot escape to the
ends, where `v t` is close to `a` or `b`, and on the compact part of `K` the tuples stay away from
`p₀` uniformly. -/
private theorem eventually_notMem_of_forall_notMem {Ω K : Set ℂ} {T : ℂ → ℂ}
    (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b))
    (hT : ∀ q ∈ Ω, T q ∈ {z : ℂ | z.im ∈ Ioo 0 1} ∧ q ∈ v (T q)) {p₀ : ℂ} (hp₀a : p₀ ∉ a)
    (hp₀b : p₀ ∉ b) (hK : IsClosed K) (hKC : K ⊆ {z | z.im ∈ Icc 0 1})
    (hp₀K : ∀ t ∈ K, p₀ ∉ v t) : ∀ᶠ q in 𝓝[Ω] p₀, T q ∉ K := by
  set C := {z : ℂ | z.im ∈ Icc 0 1}
  set G : ℂ × Sym ℂ m → ℂ := fun p => (Sym.toMonic p.2 : Polynomial ℂ).eval p.1
  have hG : Continuous G := Sym.continuous_eval_toMonic
  -- Near each end, `v t` is close to a tuple avoiding `p₀`, so the points near `p₀` avoid it.
  have hend (s : Sym ℂ m) (hs : p₀ ∉ s) (l : Filter ℝ) (hv : Tendsto v (comap re l ⊓ 𝓟 C) (𝓝 s)) :
      ∃ U ∈ 𝓝 p₀, ∀ᶠ r in l, ∀ t : ℂ, t.re = r → t ∈ C → ∀ q ∈ U, G (q, v t) ≠ 0 := by
    have h : ∀ᶠ p in 𝓝 p₀ ×ˢ 𝓝 s, G p ≠ 0 := by
      rw [← nhds_prod_eq]
      exact hG.continuousAt.eventually_ne (Sym.eval_toMonic_ne_zero hs)
    obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 h
    exact ⟨{q | pa q}, hpa, eventually_comap.1 (eventually_inf_principal.1 (hv.eventually hpb))
      |>.mono fun r hr t ht htC q hq => hpab hq (hr t ht htC)⟩
  obtain ⟨Ua, hUa, hRa⟩ := hend a hp₀a atBot hva
  obtain ⟨Ub, hUb, hRb⟩ := hend b hp₀b atTop hvb
  obtain ⟨Ra, hRa⟩ := eventually_atBot.1 hRa
  obtain ⟨Rb, hRb⟩ := eventually_atTop.1 hRb
  -- On the compact part `K'` of `K` between the ends, the tuples avoid the points near `p₀`.
  set K' := K ∩ re ⁻¹' Icc Ra Rb
  have hK' : IsCompact K' :=
    (isCompact_Icc.reProdIm (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
      (hK.inter (isClosed_Icc.preimage continuous_re)) fun t ht => ⟨ht.2, hKC ht.1⟩
  have htube : ∀ᶠ q in 𝓝 p₀, ∀ t ∈ K', t ∈ C → G (q, v t) ≠ 0 := by
    refine hK'.eventually_forall_of_forall_eventually fun t ht => ?_
    have hcw : ContinuousWithinAt (fun p : ℂ × ℂ => G (p.1, v p.2)) (univ ×ˢ C) (p₀, t) :=
      hG.continuousAt.comp_continuousWithinAt (continuousWithinAt_fst.prodMk
        ((hvc t (hKC ht.1)).comp continuousWithinAt_snd fun p hp => hp.2))
    have h := hcw.eventually_ne (Sym.eval_toMonic_ne_zero (hp₀K t ht.1))
    rw [eventually_nhdsWithin_iff] at h
    exact h.mono fun p hp hpC => hp ⟨mem_univ _, hpC⟩
  filter_upwards [nhdsWithin_le_nhds (inter_mem (inter_mem hUa hUb) htube),
    self_mem_nhdsWithin] with q ⟨⟨hqa, hqb⟩, hqK⟩ hqΩ htK
  obtain ⟨hTS, hqv⟩ := hT q hqΩ
  have hTC : T q ∈ C := Ioo_subset_Icc_self hTS
  have h0 : G (q, v (T q)) = 0 := Sym.mem_iff_isRoot.1 (Sym.mem_coe.2 hqv)
  rcases le_or_gt (T q).re Ra with hre | hre
  · exact hRa _ hre (T q) rfl hTC q hqa h0
  rcases le_or_gt Rb (T q).re with hre' | hre'
  · exact hRb _ hre' (T q) rfl hTC q hqb h0
  exact hqK (T q) ⟨htK, hre.le, hre'.le⟩ hTC h0

/-- **The parameter map tends to the lower line at a point of no `β`-curve.** Let `T` send each
point `q` of `Ω` to a parameter `T q` of the open strip with `q ∈ v (T q)`, and let `p₀` be a point
outside both end tuples and all the sets `Tβ i` which no tuple `v t`, `t` in the open strip,
contains. Then `Im (T q) → 0` as `q → p₀` in `Ω`. -/
theorem tendsto_im_nhdsWithin_zero_of_forall_notMem {Ω : Set ℂ} {T : ℂ → ℂ}
    (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1}) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b))
    (hT : ∀ q ∈ Ω, T q ∈ {z : ℂ | z.im ∈ Ioo 0 1} ∧ q ∈ v (T q)) {p₀ : ℂ}
    (hp₀ : ∀ t ∈ {z : ℂ | z.im ∈ Ioo 0 1}, p₀ ∉ v t) (hp₀a : p₀ ∉ a) (hp₀b : p₀ ∉ b)
    (hp₀β : ∀ i, p₀ ∉ Tβ i) : Tendsto (fun q => (T q).im) (𝓝[Ω] p₀) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact hε.trans (hT q hq).1.1
  have hK : IsClosed {t : ℂ | t.im ∈ Icc ε 1} := isClosed_Icc.preimage continuous_im
  have hp₀K (t : ℂ) (ht : t ∈ {t : ℂ | t.im ∈ Icc ε 1}) : p₀ ∉ v t := by
    rcases ht.2.lt_or_eq with h1 | h1
    · exact hp₀ t ⟨hε.trans_le ht.1, h1⟩
    · exact fun hp₀t => Set.disjoint_left.1 (Sym.disjoint_basepointDivisor_pi hp₀β)
        (Sym.mem_basepointDivisor.2 hp₀t) (hvβ h1)
  filter_upwards [eventually_notMem_of_forall_notMem hvc hva hvb hT hp₀a hp₀b hK
    (fun t ht => ⟨hε.le.trans ht.1, ht.2⟩) hp₀K, self_mem_nhdsWithin] with q hq hqΩ
  exact lt_of_not_ge fun h => hq ⟨h, (hT q hqΩ).1.2.le⟩

/-- **The parameter map tends to the upper line at a point of no `α`-curve.** Let `T` send each
point `q` of `Ω` to a parameter `T q` of the open strip with `q ∈ v (T q)`, and let `p₀` be a point
outside both end tuples and all the sets `Tα i` which no tuple `v t`, `t` in the open strip,
contains. Then `Im (T q) → 1` as `q → p₀` in `Ω`. -/
theorem tendsto_im_nhdsWithin_one_of_forall_notMem {Ω : Set ℂ} {T : ℂ → ℂ}
    (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1}) (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα))
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b))
    (hT : ∀ q ∈ Ω, T q ∈ {z : ℂ | z.im ∈ Ioo 0 1} ∧ q ∈ v (T q)) {p₀ : ℂ}
    (hp₀ : ∀ t ∈ {z : ℂ | z.im ∈ Ioo 0 1}, p₀ ∉ v t) (hp₀a : p₀ ∉ a) (hp₀b : p₀ ∉ b)
    (hp₀α : ∀ i, p₀ ∉ Tα i) : Tendsto (fun q => (T q).im) (𝓝[Ω] p₀) (𝓝 1) := by
  refine tendsto_order.2 ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  swap
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hT q hq).1.2.trans hε
  have hK : IsClosed {t : ℂ | t.im ∈ Icc 0 ε} := isClosed_Icc.preimage continuous_im
  have hp₀K (t : ℂ) (ht : t ∈ {t : ℂ | t.im ∈ Icc 0 ε}) : p₀ ∉ v t := by
    rcases ht.1.lt_or_eq with h0 | h0
    · exact hp₀ t ⟨h0, ht.2.trans_lt hε⟩
    · exact fun hp₀t => Set.disjoint_left.1 (Sym.disjoint_basepointDivisor_pi hp₀α)
        (Sym.mem_basepointDivisor.2 hp₀t) (hvα h0.symm)
  filter_upwards [eventually_notMem_of_forall_notMem hvc hva hvb hT hp₀a hp₀b hK
    (fun t ht => ⟨ht.1, ht.2.trans hε.le⟩) hp₀K, self_mem_nhdsWithin] with q hq hqΩ
  exact lt_of_not_ge fun h => hq ⟨(hT q hqΩ).1.1.le, h⟩

/-- **The parameter map of a holomorphic strip with domain `Ω`.** Let `Ω` be an open set with
`interior (closure Ω) = Ω`, such as a Jordan domain, and let `v` be a holomorphic strip in
`Sym^m ℂ` as in `TauCeti.mem_of_forall_basepointIntersectionNumber_eq_zero`, whose end tuples `a`
and `b` have no common point and whose boundary curves `Tα i`, `Tβ i` have empty interior together.
If `v` meets the basepoint divisor `V_p` with multiplicity `1` if `p ∈ Ω` and `0` otherwise, then
there is a holomorphic map `T` from `Ω` to the open strip such that `q ∈ v t` exactly when
`t = T q`, whose imaginary part tends to `0` at the frontier points of `Ω` off the ends and the
curves `Tβ i`, and to `1` at those off the ends and the curves `Tα i`. -/
theorem exists_differentiableOn_tendsto_im_of_basepointIntersectionNumber_eq_indicator
    {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩ : interior (closure Ω) = Ω)
    (hT : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅) (hab : ∀ p ∈ a, p ∉ b)
    (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b))
    (hdom : ∀ p, basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T Ω ∧ MapsTo T Ω {z | z.im ∈ Ioo 0 1} ∧
      (∀ q ∈ Ω, ∀ t ∈ {z : ℂ | z.im ∈ Ioo 0 1}, q ∈ v t ↔ T q = t) ∧
      (∀ p ∈ frontier Ω, p ∉ a → p ∉ b → (∀ i, p ∉ Tβ i) →
        Tendsto (fun q => (T q).im) (𝓝[Ω] p) (𝓝 0)) ∧
      (∀ p ∈ frontier Ω, p ∉ a → p ∉ b → (∀ i, p ∉ Tα i) →
        Tendsto (fun q => (T q).im) (𝓝[Ω] p) (𝓝 1)) := by
  obtain ⟨T, hTd, hTS, hTv⟩ := exists_differentiableOn_of_basepointIntersectionNumber_eq_one hΩo hvd
    fun q hq => by rw [hdom q, indicator_of_mem hq, Pi.one_apply]
  have hT' (q : ℂ) (hq : q ∈ Ω) : T q ∈ {z : ℂ | z.im ∈ Ioo 0 1} ∧ q ∈ v (T q) :=
    ⟨hTS hq, (hTv q hq (T q) (hTS hq)).2 rfl⟩
  -- The tuples `v t` on the open strip consist of points of `Ω`, so none contains a frontier point.
  have hfr (p : ℂ) (hp : p ∈ frontier Ω) (t : ℂ) (ht : t ∈ {z : ℂ | z.im ∈ Ioo 0 1}) :
      p ∉ v t := fun hpt => (hΩo.frontier_eq ▸ hp).2
    (mem_of_forall_basepointIntersectionNumber_eq_zero hΩ hab hT hvc hvd hvα hvβ hva hvb
      (fun p hp => by rw [hdom p, indicator_of_notMem fun h => hp (subset_closure h)]) ht hpt)
  exact ⟨T, hTd, hTS, hTv, fun p hp hpa hpb hpβ =>
    tendsto_im_nhdsWithin_zero_of_forall_notMem hvc hvβ hva hvb hT' (hfr p hp) hpa hpb hpβ,
    fun p hp hpa hpb hpα =>
    tendsto_im_nhdsWithin_one_of_forall_notMem hvc hvα hva hvb hT' (hfr p hp) hpa hpb hpα⟩

end TauCeti
