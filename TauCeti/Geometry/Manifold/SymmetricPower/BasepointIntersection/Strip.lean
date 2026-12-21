/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Sym.Pi
public import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Number
public import TauCeti.Geometry.Manifold.SymmetricPower.ElementarySymmetric
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Strip.Basic
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.Geometry.Manifold.SymmetricPower.BasepointIntersection.Order
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence

/-!
# Holomorphic strips in a symmetric power of `ℂ` and their domains

A Whitney disc of a Heegaard diagram, in the local model `Sym^m(ℂ)`, is a strip
`v : {z | 0 ≤ Im z ≤ 1} → Sym^m ℂ`, holomorphic on the open strip and continuous on the closed
strip, with its lower and upper boundary lines on the tori `Sym.pi Tα` and `Sym.pi Tβ` of two
families of sets, such as the `α`- and `β`-curves, and with limits `a` and `b` at its two ends.
Its multiplicity `n_q(v)` at a point `q` is its basepoint intersection number with the divisor
`V_q` of tuples containing `q` (`TauCeti.basepointIntersectionNumber`).

**Points of multiplicity zero.** This file first shows that `n_q(v) = 0` means that no tuple `v z`
of the open strip contains `q`, in two forms.

* If `q` lies on none of the curves and outside the end tuples `a` and `b`
  (`TauCeti.notMem_of_basepointIntersectionNumber_eq_zero`): the function
  `t ↦ ∏_{w ∈ v t} (q - w)` does not vanish near the ends or on the boundary lines, so it has
  finitely many zeros on the open strip, each of which counts in `n_q(v)`.
* If `n_q(v) = 0` for every `q` in an open set `D`, and the union of the curves has empty interior,
  for every point `p₀` of the closure of `D` outside one of the end tuples
  (`TauCeti.notMem_of_mem_closure_of_basepointIntersectionNumber_eq_zero`). This is Hurwitz's
  theorem: `p₀` is a limit of points `q` as in the first case, and the functions
  `t ↦ ∏_{w ∈ v t} (q - w)`, which have no zeros, converge locally uniformly to
  `t ↦ ∏_{w ∈ v t} (p₀ - w)`, which does not vanish identically since it does not vanish near the
  end whose tuple avoids `p₀`.

**The fibre map.** Suppose that `v` has domain `Ω`: `n_p(v) = 1` for `p ∈ Ω` and `0` otherwise,
where `Ω` is open and equal to the interior of its closure, and the end tuples have no common
point. Then `v` is the curve of unordered fibres of a holomorphic map `u` from `Ω` to the open
strip: on the open strip, `v z` consists of the points `p ∈ Ω` with `u p = z`
(`TauCeti.exists_differentiableOn_mem_iff_of_basepointIntersectionNumber_eq_indicator`). Indeed the
points outside `Ω`, all of multiplicity zero, are limits of points outside the closure of `Ω`, so by
the second form above every tuple of the open strip consists of points of `Ω`. Each `p ∈ Ω` has
multiplicity one, so it lies in `v z` for exactly one `z = u p`, where `v` meets `V_p`
transversally: `t ↦ ∏_{w ∈ v t} (p - w)` has a simple zero at `u p`
(`TauCeti.basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic`). By the inverse function
theorem applied to `(z, p) ↦ (∏_{w ∈ v z} (p - w), p)`, `u` is holomorphic. Near a frontier point
`q` of `Ω` outside the end tuples, the parameters `u p` cannot approach the open strip, whose tuples
lie in `Ω`, nor the ends, whose tuples avoid `q`, nor a boundary line whose curves avoid `q`: so
`Im u` tends to `0` at the points of the `α`-sides off the `β`-curves and to `1` at the points of
the `β`-sides off the `α`-curves.

This is Lipshitz's correspondence between holomorphic discs in the symmetric product and holomorphic
curves in `Σ × [0, 1] × ℝ`, for the curve that is the graph of `u` over `Ω`. It reduces the
uniqueness of a holomorphic disc with a given domain to that of the holomorphic map `u`, which is
determined up to translation by its boundary values; for a rectangle in `Sym² ℂ` this is
`TauCeti.exists_eqOn_add_of_basepointIntersectionNumber_eq_indicator_sym_two`.

## Main results

* `TauCeti.notMem_of_basepointIntersectionNumber_eq_zero`
* `TauCeti.notMem_of_mem_closure_of_basepointIntersectionNumber_eq_zero`
* `TauCeti.exists_differentiableOn_mem_iff_of_basepointIntersectionNumber_eq_indicator`: the
  fibre map of a strip with domain `Ω`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004), 1027--1158, §2 (the multiplicities `n_z`).
* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. **10**
  (2006), 955--1097, §13 (the tautological correspondence).
* L. Ahlfors, *Complex Analysis*, Ch. 5 (Hurwitz's theorem).
-/

public section

open Complex Filter Function Set Topology
open scoped Manifold

namespace TauCeti

variable {m : ℕ} {v : ℂ → Sym ℂ m} {Tα Tβ : Fin m → Set ℂ} {a b : Sym ℂ m}

/-- The monic polynomial `∏_{w ∈ s} (X - w)` of an unordered tuple `s` does not vanish at a point
`q` outside `s`. -/
private theorem eval_toMonic_ne_zero {s : Sym ℂ m} {q : ℂ} (hq : q ∉ s) :
    (Sym.toMonic s : Polynomial ℂ).eval q ≠ 0 := fun h0 =>
  hq (Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 h0))

/-- A property holding near the positive end `comap re atTop ⊓ 𝓟 {z | 0 ≤ z.im ≤ 1}` of the closed
strip holds at some point of the open strip `0 < z.im < 1`. -/
private theorem exists_mem_strip_of_eventually_atTop {p : ℂ → Prop}
    (hp : ∀ᶠ z in comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}, p z) :
    ∃ z ∈ {z : ℂ | z.im ∈ Ioo 0 1}, p z := by
  obtain ⟨r, hr⟩ := eventually_atTop.1 (eventually_comap.1 (eventually_inf_principal.1 hp))
  exact ⟨⟨r, 1 / 2⟩, ⟨by norm_num, by norm_num⟩, hr r le_rfl _ rfl ⟨by norm_num, by norm_num⟩⟩

/-- **A strip in `Sym^m ℂ` misses the points of multiplicity zero off its curves and ends.** Let
`v` be continuous on the closed strip `0 ≤ Im z ≤ 1` and holomorphic on the open strip, with lower
line on `Sym.pi Tα`, upper line on `Sym.pi Tβ`, and limits `a` and `b` at its ends. If a point `q`
outside `a`, `b` and all the sets `Tα i` and `Tβ i` has basepoint intersection number `0` with `v`
on the open strip, then no tuple `v z` of the open strip contains `q`. -/
theorem notMem_of_basepointIntersectionNumber_eq_zero (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b)) {q : ℂ} (hqa : q ∉ a)
    (hqb : q ∉ b) (hqα : ∀ i, q ∉ Tα i) (hqβ : ∀ i, q ∉ Tβ i)
    (hq : basepointIntersectionNumber q v {z | z.im ∈ Ioo 0 1} = 0) {z : ℂ}
    (hz : z.im ∈ Ioo 0 1) : q ∉ v z := by
  have hSo : IsOpen {z : ℂ | z.im ∈ Ioo 0 1} := isOpen_Ioo.preimage continuous_im
  set h : ℂ → ℂ := fun t => (Sym.toMonic (v t) : Polynomial ℂ).eval q
  have hΦ := Sym.continuous_eval_toMonic_const (n := m) q
  have hline {c : ℝ} {T : Fin m → Set ℂ} (hqT : ∀ i, q ∉ T i)
      (hvT : MapsTo v {z | z.im = c} (Sym.pi T)) (t : ℂ) (ht : t.im = c) : h t ≠ 0 := fun h0 =>
    Set.disjoint_left.1 (Sym.disjoint_basepointDivisor_pi hqT)
      (Sym.mem_basepointDivisor.2 (Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 h0))) (hvT ht)
  obtain ⟨t₀, ht₀, hht₀⟩ := exists_mem_strip_of_eventually
    (((hΦ.tendsto _).comp hva).eventually_ne (eval_toMonic_ne_zero hqa))
  have hfin := finite_strip_inter_preimage_singleton (hΦ.comp_continuousOn hvc)
    (Sym.differentiableOn_eval_toMonic hvd q) ((hΦ.tendsto _).comp hva) ((hΦ.tendsto _).comp hvb)
    (eval_toMonic_ne_zero hqa).symm (eval_toMonic_ne_zero hqb).symm (hline hqα hvα)
    (hline hqβ hvβ) ht₀ hht₀
  have hset : {z : ℂ | z.im ∈ Ioo 0 1} ∩ v ⁻¹' Sym.basepointDivisor q =
      {z : ℂ | z.im ∈ Ioo 0 1} ∩ h ⁻¹' {0} := by
    ext t
    simp only [mem_inter_iff, mem_preimage, Sym.mem_basepointDivisor, mem_singleton_iff,
      ← Sym.mem_coe, Sym.mem_iff_isRoot, Polynomial.IsRoot.def, h]
  exact fun hqz => (basepointIntersectionNumber_eq_zero_iff (hset ▸ hfin) fun w hw _ =>
    analyticAt_symChartAt_of_mdifferentiableOn hSo hvd hw).1 hq z hz
      (Sym.mem_basepointDivisor.2 hqz)

/-- **A strip in `Sym^m ℂ` misses the closure of a region of multiplicity zero.** Let `v` be
continuous on the closed strip `0 ≤ Im z ≤ 1` and holomorphic on the open strip, with lower line on
`Sym.pi Tα`, upper line on `Sym.pi Tβ`, and limits `a` and `b` at its ends, where the union of the
sets `Tα i` and `Tβ i` has empty interior. Suppose that every point of an open set `D` has basepoint
intersection number `0` with `v` on the open strip. Then no tuple `v z` of the open strip contains a
point of the closure of `D` which lies outside `a` or outside `b`. -/
theorem notMem_of_mem_closure_of_basepointIntersectionNumber_eq_zero
    (hT : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅) (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b)) {D : Set ℂ}
    (hD : IsOpen D) (hdom : ∀ q ∈ D, basepointIntersectionNumber q v {z | z.im ∈ Ioo 0 1} = 0)
    {p₀ : ℂ} (hp₀ : p₀ ∈ closure D) (hp₀ab : p₀ ∉ a ∨ p₀ ∉ b) {z₀ : ℂ} (hz₀ : z₀.im ∈ Ioo 0 1) :
    p₀ ∉ v z₀ := by
  set S := {z : ℂ | z.im ∈ Ioo 0 1}
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_im
  set H : ℂ → ℂ → ℂ := fun q z => (Sym.toMonic (v z) : Polynomial ℂ).eval q
  -- The points of `D` outside the curves and the end tuples, at none of which `v` passes.
  set E : Set ℂ := D ∩ (((⋃ i, Tα i) ∪ ⋃ i, Tβ i)ᶜ \ ({q | q ∈ a} ∪ {q | q ∈ b}))
  have hE : ∀ q ∈ E, ∀ z ∈ S, H q z ≠ 0 := by
    intro q hq z hz
    simp only [E, mem_inter_iff, Set.mem_sdiff, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists, mem_ofPred_eq] at hq
    obtain ⟨hqD, ⟨hqα, hqβ⟩, hqa, hqb⟩ := hq
    rw [Ne, ← Polynomial.IsRoot.def, ← Sym.mem_iff_isRoot, Sym.mem_coe]
    exact notMem_of_basepointIntersectionNumber_eq_zero hvc hvd hvα hvβ hva hvb hqa hqb hqα hqβ
      (hdom q hqD) hz
  -- As the curves have empty interior, `p₀` is a limit of points of `E`.
  have hcl : p₀ ∈ closure E :=
    closure_minimal (((interior_eq_empty_iff_dense_compl.1 hT).sdiff_finite
      ((Multiset.finite_toSet (a : Multiset ℂ)).union
        (Multiset.finite_toSet (b : Multiset ℂ)))).open_subset_closure_inter hD)
      isClosed_closure hp₀
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  -- `H p₀` does not vanish identically, as it does not vanish near one of the ends.
  have hnc : ¬∀ z ∈ S, H p₀ z = 0 := fun h0 => by
    have hΦ := Sym.continuous_eval_toMonic_const (n := m) p₀
    rcases hp₀ab with hp₀a | hp₀b
    · obtain ⟨z, hz, hne⟩ := exists_mem_strip_of_eventually
        (((hΦ.tendsto a).comp hva).eventually_ne (eval_toMonic_ne_zero hp₀a))
      exact hne (h0 z hz)
    · obtain ⟨z, hz, hne⟩ := exists_mem_strip_of_eventually_atTop
        (((hΦ.tendsto b).comp hvb).eventually_ne (eval_toMonic_ne_zero hp₀b))
      exact hne (h0 z hz)
  exact fun hp₀z => hurwitz_forall_ne hSo
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm).isPreconnected
    (.of_forall fun q => Sym.differentiableOn_eval_toMonic hvd q)
    (Sym.tendstoLocallyUniformlyOn_eval_toMonic hSo (hvc.mono fun _ ht => Ioo_subset_Icc_self ht)
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hE).frequently hnc z₀ hz₀
    (Sym.mem_iff_isRoot.1 (Sym.mem_coe.2 hp₀z)).eq_zero

/-! ### The fibre map of a strip with domain `Ω` -/

/-- At a point `p` of multiplicity one, a holomorphic strip passes through `V_p` at exactly one
parameter of the open strip, with intersection order one. -/
private theorem existsUnique_of_basepointIntersectionNumber_eq_one
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v {z | z.im ∈ Ioo 0 1}) {p : ℂ}
    (hp : basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = 1) :
    ∃ z, z.im ∈ Ioo 0 1 ∧ p ∈ v z ∧ basepointIntersectionOrder p v z = 1 ∧
      ∀ z', z'.im ∈ Ioo 0 1 → p ∈ v z' → z' = z := by
  set S := {z : ℂ | z.im ∈ Ioo 0 1}
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_im
  have ha : ∀ w ∈ S, v w ∈ Sym.basepointDivisor p →
      AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (v w) (v t)) w :=
    fun w hw _ => analyticAt_symChartAt_of_mdifferentiableOn hSo hvd hw
  -- the intersections form the support of the order, which is finite as the number is not zero
  have hsupp : S ∩ v ⁻¹' Sym.basepointDivisor p =
      S ∩ support (basepointIntersectionOrder p v) := by
    ext w
    refine ⟨fun hw => ⟨hw.1, fun h0 => ?_⟩,
      fun hw => ⟨hw.1, support_basepointIntersectionOrder_subset hw.2⟩⟩
    exact (basepointIntersectionOrder_eq_zero_iff (ha w hw.1 hw.2)).1 h0 hw.2
  have hfin : (S ∩ v ⁻¹' Sym.basepointDivisor p).Finite := by
    by_contra hinf
    rw [hsupp] at hinf
    have h0 := finsum_mem_eq_zero_of_infinite hinf
    rw [basepointIntersectionNumber_def] at hp
    rw [hp] at h0
    exact one_ne_zero h0
  -- there is exactly one intersection, and its order is the number
  have hle := encard_le_basepointIntersectionNumber hfin ha
  rw [hp] at hle
  rcases Set.encard_le_one_iff_eq.1 hle with h | ⟨z, hz⟩
  · rw [basepointIntersectionNumber_eq_zero_of_forall_notMem fun w hw hwD =>
      (h ▸ (⟨hw, hwD⟩ : w ∈ S ∩ v ⁻¹' Sym.basepointDivisor p) : w ∈ (∅ : Set ℂ))] at hp
    exact absurd hp zero_ne_one
  have hzS : z ∈ S ∩ v ⁻¹' Sym.basepointDivisor p := hz ▸ rfl
  refine ⟨z, hzS.1, Sym.mem_basepointDivisor.1 hzS.2, ?_, fun z' hz' hpz' => ?_⟩
  · rw [← basepointIntersectionNumber_singleton, ← hp, basepointIntersectionNumber_eq_of_subset
      (singleton_subset_iff.2 hzS.1) fun w hw hwD => (hz ▸ ⟨hw, hwD⟩ : w ∈ ({z} : Set ℂ))]
  · exact (hz ▸ (⟨hz', Sym.mem_basepointDivisor.2 hpz'⟩ : z' ∈ S ∩ v ⁻¹' _) : z' ∈ ({z} : Set ℂ))

/-- Along a holomorphic strip `v`, the function `(z, p) ↦ ∏_{w ∈ v z} (p - w)` is analytic at the
points `(z₀, p₀)` with `z₀` in the open strip: it is a polynomial in `p` whose coefficients are the
elementary symmetric coordinates of `v z`. -/
private theorem analyticAt_eval_toMonic_prod
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v {z | z.im ∈ Ioo 0 1}) {z₀ : ℂ}
    (hz₀ : z₀.im ∈ Ioo 0 1) (p₀ : ℂ) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => (Sym.toMonic (v x.1) : Polynomial ℂ).eval x.2) (z₀, p₀) := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
  set c : ℂ → Fin m → ℂ := fun z => Sym.coeffEquiv ℂ m (v z)
  have hc : AnalyticAt ℂ c z₀ :=
    (Sym.mdifferentiableOn_iff_differentiableOn_coeffEquiv.1 hvd).analyticAt
      ((isOpen_Ioo.preimage continuous_im).mem_nhds hz₀)
  have hci (i : Fin m) : AnalyticAt ℂ (fun x : ℂ × ℂ => c x.1 i) (z₀, p₀) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt _).comp
      (hc.comp (f := Prod.fst) (x := (z₀, p₀)) analyticAt_fst)
  have h : (fun x : ℂ × ℂ => (Sym.toMonic (v x.1) : Polynomial ℂ).eval x.2) =
      fun x => x.2 ^ m + ∑ i : Fin m, c x.1 i * x.2 ^ (i : ℕ) := by
    funext x
    simp only [c, Sym.toMonic_eq_monicOfCoeff_coeffEquiv, Polynomial.eval_monicOfCoeff]
  rw [h]
  exact (analyticAt_snd.pow m).add (Finset.analyticAt_fun_sum _ fun i _ =>
    (hci i).mul (analyticAt_snd.pow _))

/-- Where a holomorphic strip `v` meets `V_{p₀}` with intersection order one, at a parameter `z₀` of
the open strip, the function `t ↦ ∏_{w ∈ v t} (p₀ - w)` has a simple zero at `z₀`. -/
private theorem deriv_eval_toMonic_ne_zero_of_basepointIntersectionOrder_eq_one
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v {z | z.im ∈ Ioo 0 1}) {z₀ p₀ : ℂ}
    (hz₀ : z₀.im ∈ Ioo 0 1) (hp₀ : p₀ ∈ v z₀) (hord : basepointIntersectionOrder p₀ v z₀ = 1) :
    deriv (fun t => (Sym.toMonic (v t) : Polynomial ℂ).eval p₀) z₀ ≠ 0 := by
  let := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
  have hSo : IsOpen {z : ℂ | z.im ∈ Ioo 0 1} := isOpen_Ioo.preimage continuous_im
  set f : ℂ → ℂ := fun t => (Sym.toMonic (v t) : Polynomial ℂ).eval p₀
  have hfa : AnalyticAt ℂ f z₀ := (analyticAt_eval_toMonic_prod hvd hz₀ p₀).comp
    (f := fun t : ℂ => (t, p₀)) (x := z₀) (analyticAt_id.prod analyticAt_const)
  rw [basepointIntersectionOrder_eq_analyticOrderAt_eval_toMonic
    (hvd.continuousOn.continuousAt (hSo.mem_nhds hz₀))
    (analyticAt_symChartAt_of_mdifferentiableOn hSo hvd hz₀) p₀] at hord
  -- `ord (deriv f) + 1 = ord (f - f z₀) = ord f = 1`
  have h1 := hfa.analyticOrderAt_deriv_add_one
  have hf0 : f z₀ = 0 := Sym.mem_iff_isRoot.1 (Sym.mem_coe.2 hp₀)
  simp only [hf0, sub_zero] at h1
  rw [show (fun t => f t) = fun t => (Sym.toMonic (v t) : Polynomial ℂ).eval p₀ from rfl,
    hord] at h1
  have h2 : analyticOrderAt (deriv f) z₀ = 0 := by
    have h1' : analyticOrderAt (deriv f) z₀ + 1 = 0 + 1 := by
      rw [zero_add]
      exact h1
    exact (WithTop.add_right_inj WithTop.one_ne_top).1 h1'
  rcases analyticOrderAt_eq_zero.1 h2 with h | h
  · exact absurd hfa.deriv h
  · exact h

/-- A continuous linear functional `D` on `ℂ × ℂ` with `D (1, 0) ≠ 0` makes `(z, p) ↦ (D (z, p), p)`
a linear automorphism of `ℂ × ℂ`. -/
private theorem exists_continuousLinearEquiv_coe_eq_prod_snd {D : ℂ × ℂ →L[ℂ] ℂ}
    (hA : D (1, 0) ≠ 0) : ∃ L : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ),
      (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = D.prod (ContinuousLinearMap.snd ℂ ℂ ℂ) := by
  set P := D.prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hinj : Injective P := by
    refine (injective_iff_map_eq_zero P).2 fun x hx => ?_
    have h2 : x.2 = 0 := congrArg Prod.snd hx
    have h1 : D x = 0 := congrArg Prod.fst hx
    have hx' : x = x.1 • ((1 : ℂ), (0 : ℂ)) := by ext <;> simp [h2]
    rw [hx', map_smul, smul_eq_mul, mul_eq_zero] at h1
    rw [hx', h1.resolve_right hA, zero_smul]
  exact ⟨(LinearEquiv.ofInjectiveEndo (P : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) hinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun x => rfl⟩

/-- **The parameter of a transverse intersection depends holomorphically on the point.** Let `v`
be holomorphic on the open strip and `u` a map sending each point `p` of an open set `Ω` to the only
parameter `u p` of the open strip with `p ∈ v (u p)`, at which `v` meets `V_p` with intersection
order one. Then `u` is holomorphic on `Ω`. -/
private theorem differentiableOn_of_basepointIntersectionOrder_eq_one {Ω : Set ℂ}
    (hΩo : IsOpen Ω)
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v {z | z.im ∈ Ioo 0 1}) {u : ℂ → ℂ}
    (huS : ∀ p ∈ Ω, (u p).im ∈ Ioo 0 1) (hu : ∀ p ∈ Ω, p ∈ v (u p))
    (huniq : ∀ p ∈ Ω, ∀ z : ℂ, z.im ∈ Ioo 0 1 → p ∈ v z → z = u p)
    (horder : ∀ p ∈ Ω, basepointIntersectionOrder p v (u p) = 1) :
    DifferentiableOn ℂ u Ω := by
  intro p₀ hp₀
  set S := {z : ℂ | z.im ∈ Ioo 0 1}
  have hSo : IsOpen S := isOpen_Ioo.preimage continuous_im
  set z₀ := u p₀
  have hz₀ : z₀ ∈ S := huS p₀ hp₀
  -- `Φ (z, p) = (H (z, p), p)`, with `H (z, p) = ∏_{w ∈ v z} (p - w)`, has an invertible
  -- derivative at `(z₀, p₀)`, as `H` has a simple zero in `z` there
  set H : ℂ × ℂ → ℂ := fun x => (Sym.toMonic (v x.1) : Polynomial ℂ).eval x.2
  have hHa : AnalyticAt ℂ H (z₀, p₀) := analyticAt_eval_toMonic_prod hvd hz₀ p₀
  have hH0 : H (z₀, p₀) = 0 := Sym.mem_iff_isRoot.1 (Sym.mem_coe.2 (hu p₀ hp₀))
  have hpz : HasDerivAt (fun t => H (t, p₀)) (fderiv ℂ H (z₀, p₀) (1, 0)) z₀ := by
    have h := hHa.differentiableAt.hasFDerivAt.comp z₀ (hasFDerivAt_prodMk_left z₀ p₀)
    exact h.hasDerivAt
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_coe_eq_prod_snd (hpz.deriv ▸
    deriv_eval_toMonic_ne_zero_of_basepointIntersectionOrder_eq_one hvd hz₀ (hu p₀ hp₀)
      (horder p₀ hp₀))
  set Φ : ℂ × ℂ → ℂ × ℂ := fun x => (H x, x.2)
  have hΦ : HasStrictFDerivAt Φ (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (z₀, p₀) :=
    hL ▸ hHa.hasStrictFDerivAt.prodMk hasStrictFDerivAt_snd
  -- its local inverse gives a holomorphic `φ` with `H (φ p, p) = 0` and `φ p₀ = z₀`
  set Ψ := hΦ.localInverse Φ L (z₀, p₀)
  have hΦ₀ : Φ (z₀, p₀) = (0, p₀) := by simp only [Φ, hH0]
  have hΨd : DifferentiableAt ℂ Ψ (0, p₀) := hΦ₀ ▸ hΦ.to_localInverse.differentiableAt
  have hΨ₀ : Ψ (0, p₀) = (z₀, p₀) := hΦ₀ ▸ hΦ.localInverse_apply_image
  have hright : ∀ᶠ y in 𝓝 ((0 : ℂ), p₀), Φ (Ψ y) = y := hΦ₀ ▸ hΦ.eventually_right_inverse
  have hin : DifferentiableAt ℂ (fun p : ℂ => ((0 : ℂ), p)) p₀ :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hφd : DifferentiableAt ℂ (fun p => (Ψ (0, p)).1) p₀ :=
    (hΨd.comp p₀ hin).fst
  have hev : ∀ᶠ p in 𝓝 p₀, u p = (Ψ (0, p)).1 := by
    have h1 : ∀ᶠ p in 𝓝 p₀, Φ (Ψ (0, p)) = (0, p) := hin.continuousAt.eventually hright
    have h2 : ∀ᶠ p in 𝓝 p₀, Ψ (0, p) ∈ S ×ˢ univ :=
      (hΨd.continuousAt.comp hin.continuousAt).eventually
        (by rw [comp_apply, hΨ₀]; exact prod_mem_nhds (hSo.mem_nhds hz₀) univ_mem)
    filter_upwards [h1, h2, hΩo.mem_nhds hp₀] with p hp1 hp2 hpΩ
    have hsnd : (Ψ (0, p)).2 = p := congrArg Prod.snd hp1
    have hH : H (Ψ (0, p)) = 0 := congrArg Prod.fst hp1
    refine (huniq p hpΩ _ hp2.1 ?_).symm
    rw [← Prod.mk.eta (p := Ψ (0, p)), hsnd] at hH
    exact Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 hH)
  exact (hφd.congr_of_eventuallyEq hev).differentiableWithinAt

/-- Let `v` be continuous on the closed strip with limits `a` and `b` at its ends, and `q` a point
outside `a` and `b`. Then the parameters of the closed strip at which the tuple of `v` contains a
point near `q` have bounded real parts. -/
private theorem exists_mem_nhds_forall_mem_re_mem_Icc {a b : Sym ℂ m}
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b)) {q : ℂ} (hqa : q ∉ a)
    (hqb : q ∉ b) : ∃ W ∈ 𝓝 q, ∃ R₁ R₂ : ℝ,
      ∀ z : ℂ, z.im ∈ Icc 0 1 → ∀ p ∈ W, p ∈ v z → z.re ∈ Icc R₁ R₂ := by
  -- the tuples near an end tuple avoid the points near `q`
  have hend (s : Sym ℂ m) (hqs : q ∉ s) :
      ∃ W ∈ 𝓝 q, ∃ N ∈ 𝓝 s, ∀ p ∈ W, ∀ t ∈ N, p ∉ t := by
    have h : ∀ᶠ x in 𝓝 q ×ˢ 𝓝 s, (Sym.toMonic x.2 : Polynomial ℂ).eval x.1 ≠ 0 := by
      rw [← nhds_prod_eq]
      exact Sym.continuous_eval_toMonic.continuousAt.eventually_ne
        (eval_toMonic_ne_zero hqs)
    obtain ⟨W, hW, N, hN, hWN⟩ := mem_prod_iff.1 h
    exact ⟨W, hW, N, hN, fun p hp t ht hpt =>
      hWN (show (p, t) ∈ W ×ˢ N from ⟨hp, ht⟩) (Sym.mem_iff_isRoot.1 (Sym.mem_coe.2 hpt))⟩
  obtain ⟨Wa, hWa, Na, hNa, ha'⟩ := hend a hqa
  obtain ⟨Wb, hWb, Nb, hNb, hb'⟩ := hend b hqb
  obtain ⟨R₁, hR₁⟩ := eventually_atBot.1 (eventually_comap.1 (eventually_inf_principal.1 (hva hNa)))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 (eventually_comap.1 (eventually_inf_principal.1 (hvb hNb)))
  refine ⟨Wa ∩ Wb, inter_mem hWa hWb, R₁, R₂, fun z hz p hp hpz => ⟨?_, ?_⟩⟩
  · by_contra h
    exact ha' p hp.1 _ (hR₁ _ (not_le.1 h).le z rfl hz) hpz
  · by_contra h
    exact hb' p hp.2 _ (hR₂ _ (not_le.1 h).le z rfl hz) hpz

/-- Let `v` be continuous on the closed strip with limits `a` and `b` at its ends, with the tuples
of the open strip made of points of an open set `Ω`, and the line `Im z = 1 - c` mapped into
`Sym.pi T`, where `c` is `0` or `1`. Let `u` send each point `p` of `Ω` to a parameter of the open
strip with `p ∈ v (u p)`. Then near a frontier point `q` of `Ω` outside `a`, `b` and all the `T i`,
the parameter `u p` approaches the other boundary line `Im z = c`. -/
private theorem tendsto_im_nhdsWithin_of_mapsTo_symPi {Ω : Set ℂ} (hΩo : IsOpen Ω) {a b : Sym ℂ m}
    (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b))
    (hvΩ : ∀ z : ℂ, z.im ∈ Ioo 0 1 → ∀ p ∈ v z, p ∈ Ω) {c : ℝ} (hc : c = 0 ∨ c = 1)
    {T : Fin m → Set ℂ} (hvT : MapsTo v {z | z.im = 1 - c} (Sym.pi T)) {u : ℂ → ℂ}
    (huS : ∀ p ∈ Ω, (u p).im ∈ Ioo 0 1) (hu : ∀ p ∈ Ω, p ∈ v (u p)) {q : ℂ}
    (hq : q ∈ frontier Ω) (hqa : q ∉ a) (hqb : q ∉ b) (hqT : ∀ i, q ∉ T i) :
    Tendsto (fun p => (u p).im) (𝓝[Ω] q) (𝓝 c) := by
  obtain ⟨W, hW, R₁, R₂, hR⟩ := exists_mem_nhds_forall_mem_re_mem_Icc hva hvb hqa hqb
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hfreq
  -- a sequence of points of `Ω` tending to `q` with `|Im u p - c| ≥ ε`
  have hL : (𝓝[Ω ∩ {p | ε ≤ |(u p).im - c|}] q).NeBot := by
    rw [nhdsWithin_inter', ← frequently_iff_neBot]
    simpa [not_eventually, Real.dist_eq] using hfreq
  obtain ⟨p, hp⟩ := exists_seq_tendsto (𝓝[Ω ∩ {p | ε ≤ |(u p).im - c|}] q)
  have hpq : Tendsto p atTop (𝓝 q) := hp.mono_right nhdsWithin_le_nhds
  -- their parameters eventually lie in a compact set away from the line `Im z = c`
  set K := Icc R₁ R₂ ×ℂ (Icc (0 : ℝ) 1 ∩ {t | ε ≤ |t - c|})
  have hK : IsCompact K := isCompact_Icc.reProdIm (isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hp.eventually self_mem_nhdsWithin).and
    (hpq.eventually hW))
  have hxK (k : ℕ) : u (p (k + N)) ∈ K := by
    obtain ⟨⟨hkΩ, hkc⟩, hkW⟩ := hN (k + N) (Nat.le_add_left N k)
    exact ⟨hR _ (Ioo_subset_Icc_self (huS _ hkΩ)) _ hkW (hu _ hkΩ),
      Ioo_subset_Icc_self (huS _ hkΩ), hkc⟩
  obtain ⟨z, hzK, φ, hφ, hlim⟩ := hK.tendsto_subseq hxK
  -- in the limit, `q` is a point of `v z`
  have hzC : z.im ∈ Icc (0 : ℝ) 1 := hzK.2.1
  have hqz : q ∈ v z := by
    have hv : Tendsto (fun k => v (u (p (φ k + N)))) atTop (𝓝 (v z)) :=
      (hvc z hzC).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun k => (hxK _).2.1⟩)
    have hp' : Tendsto (fun k => p (φ k + N)) atTop (𝓝 q) :=
      hpq.comp (tendsto_atTop_atTop.2 fun M => ⟨M, fun k hk =>
        (hk.trans (hφ.id_le k)).trans (Nat.le_add_right _ N)⟩)
    refine Sym.mem_coe.1 (Sym.mem_iff_isRoot.2 ((isClosed_eq Sym.continuous_eval_toMonic
      continuous_const).mem_of_tendsto (hp'.prodMk_nhds hv) (.of_forall fun k =>
        Sym.mem_iff_isRoot.1 (Sym.mem_coe.2 (hu _ (hN _ (Nat.le_add_left N _)).1.1)))))
  -- but `z` lies neither in the open strip, whose tuples lie in `Ω`, nor on the line `Im z = 1 - c`
  have hzc : z.im ≠ c := fun h => by
    have h' : ε ≤ |z.im - c| := hzK.2.2
    rw [h, sub_self, abs_zero] at h'
    linarith
  rcases hzC.1.eq_or_lt with h0 | h0
  · exact disjoint_left.1 (Sym.disjoint_basepointDivisor_pi hqT) (Sym.mem_basepointDivisor.2 hqz)
      (hvT (show z.im = 1 - c by rcases hc with rfl | rfl <;> simp_all))
  rcases hzC.2.eq_or_lt with h1 | h1
  · exact disjoint_left.1 (Sym.disjoint_basepointDivisor_pi hqT) (Sym.mem_basepointDivisor.2 hqz)
      (hvT (show z.im = 1 - c by rcases hc with rfl | rfl <;> simp_all))
  · exact hq.2 (by rw [hΩo.interior_eq]; exact hvΩ z ⟨h0, h1⟩ q hqz)

/-- **A holomorphic strip with domain `Ω` is the fibre map of a holomorphic map `Ω → strip`.** Let
`Ω` be an open set equal to the interior of its closure, `Tα` and `Tβ` families of sets whose union
has empty interior, and `a`, `b` unordered `m`-tuples with no common point. Let `v` be a strip in
`Sym^m ℂ`, continuous on the closed strip `0 ≤ Im z ≤ 1` and holomorphic on the open strip, with
lower line on `Sym.pi Tα`, upper line on `Sym.pi Tβ`, and limits `a` and `b` at its ends, which
meets the basepoint divisor `V_p` with multiplicity `1` if `p ∈ Ω` and `0` otherwise. Then there is
a holomorphic map `u` from `Ω` to the open strip such that, on the open strip, `v z` consists of the
points `p ∈ Ω` with `u p = z`. At a frontier point `q` of `Ω` outside `a` and `b`, the imaginary
part of `u` tends to `0` if `q` lies off every `Tβ i`, and to `1` if `q` lies off every `Tα i`.

This is Lipshitz's tautological correspondence between holomorphic discs in the symmetric product
and holomorphic curves in `Ω × strip`: here the curve is the graph of `u` over `Ω`. -/
theorem exists_differentiableOn_mem_iff_of_basepointIntersectionNumber_eq_indicator {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩi : interior (closure Ω) = Ω) {Tα Tβ : Fin m → Set ℂ}
    (hT : interior ((⋃ i, Tα i) ∪ ⋃ i, Tβ i) = ∅) {a b : Sym ℂ m} (hab : ∀ p, p ∉ a ∨ p ∉ b)
    (hvc : ContinuousOn v {z | z.im ∈ Icc 0 1})
    (hvd : letI := symChartedSpace (K := ℂ) (α := ℂ) (n := m)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin m → ℂ) v {z | z.im ∈ Ioo 0 1})
    (hvα : MapsTo v {z | z.im = 0} (Sym.pi Tα)) (hvβ : MapsTo v {z | z.im = 1} (Sym.pi Tβ))
    (hva : Tendsto v (comap re atBot ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 a))
    (hvb : Tendsto v (comap re atTop ⊓ 𝓟 {z | z.im ∈ Icc 0 1}) (𝓝 b))
    (hdom : ∀ p, basepointIntersectionNumber p v {z | z.im ∈ Ioo 0 1} = Ω.indicator 1 p) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u Ω ∧ MapsTo u Ω {z | z.im ∈ Ioo 0 1} ∧
      (∀ z : ℂ, z.im ∈ Ioo 0 1 → ∀ p, p ∈ v z ↔ p ∈ Ω ∧ u p = z) ∧
      (∀ q ∈ frontier Ω, q ∉ a → q ∉ b → (∀ i, q ∉ Tβ i) →
        Tendsto (fun p => (u p).im) (𝓝[Ω] q) (𝓝 0)) ∧
      (∀ q ∈ frontier Ω, q ∉ a → q ∉ b → (∀ i, q ∉ Tα i) →
        Tendsto (fun p => (u p).im) (𝓝[Ω] q) (𝓝 1)) := by
  -- the tuples of the open strip consist of points of `Ω`
  have hvΩ (z : ℂ) (hz : z.im ∈ Ioo 0 1) (p : ℂ) (hp : p ∈ v z) : p ∈ Ω := by
    by_contra hpΩ
    refine notMem_of_mem_closure_of_basepointIntersectionNumber_eq_zero hT hvc hvd hvα hvβ hva hvb
      (isClosed_closure (s := Ω)).isOpen_compl (fun q hq => ?_) ?_ (hab p) hz hp
    · rw [hdom q, indicator_of_notMem fun h => hq (subset_closure h)]
    · rwa [closure_compl, hΩi]
  -- each point of `Ω` lies in the tuple of exactly one parameter, with intersection order one
  have hex (p : ℂ) : ∃ z : ℂ, p ∈ Ω → z.im ∈ Ioo 0 1 ∧ p ∈ v z ∧
      basepointIntersectionOrder p v z = 1 ∧ ∀ z' : ℂ, z'.im ∈ Ioo 0 1 → p ∈ v z' → z' = z := by
    by_cases hp : p ∈ Ω
    · obtain ⟨z, hz⟩ := existsUnique_of_basepointIntersectionNumber_eq_one hvd
        (by rw [hdom p, indicator_of_mem hp, Pi.one_apply])
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose u hu using hex
  have huS (p : ℂ) (hp : p ∈ Ω) : (u p).im ∈ Ioo 0 1 := (hu p hp).1
  have hpu (p : ℂ) (hp : p ∈ Ω) : p ∈ v (u p) := (hu p hp).2.1
  refine ⟨u, differentiableOn_of_basepointIntersectionOrder_eq_one hΩo hvd huS hpu
      (fun p hp => (hu p hp).2.2.2) (fun p hp => (hu p hp).2.2.1), huS,
    fun z hz p => ⟨fun hp => ⟨hvΩ z hz p hp, ((hu p (hvΩ z hz p hp)).2.2.2 z hz hp).symm⟩,
      fun ⟨hpΩ, hpz⟩ => hpz ▸ hpu p hpΩ⟩, fun q hq hqa hqb hqβ => ?_, fun q hq hqa hqb hqα => ?_⟩
  · exact tendsto_im_nhdsWithin_of_mapsTo_symPi hΩo hvc hva hvb hvΩ (.inl rfl)
      (fun z hz => hvβ (by simpa using hz)) huS hpu hq hqa hqb hqβ
  · exact tendsto_im_nhdsWithin_of_mapsTo_symPi hΩo hvc hva hvb hvΩ (.inr rfl)
      (fun z hz => hvα (by simpa using hz)) huS hpu hq hqa hqb hqα

end TauCeti
