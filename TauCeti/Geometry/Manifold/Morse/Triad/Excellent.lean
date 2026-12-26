/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Topology
public import TauCeti.Geometry.Manifold.Morse.Triad.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Vanishing
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.PartitionOfUnity.LocallyConstant
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.Interior
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Topology.Algebra.Ring.InjectiveAffine

/-!
# Excellent functions: separating critical values, existence and openness

A function is excellent (`TauCeti.IsExcellent`) when it is Morse on the interior and takes pairwise
distinct values at its critical points. This file shows that, on a compact manifold, any function
with finitely many critical points can be made injective on its critical set by an arbitrarily
small perturbation, without moving the critical points or changing the function near them other
than by adding a constant. Consequently excellent functions exist and are dense on compact
boundaryless manifolds, and excellent triad functions exist near any triad function which is Morse
on the interior. Conversely, excellence is an open condition, on manifolds with boundary or
corners as long as no critical point lies on the boundary.

**The perturbation.** Let `F` be the finite critical set of `f`, number its points by an injection
`a`, and choose a smooth function `ψ` equal to the constant `a q` near each critical point `q` and
to `0` near a prescribed closed set `C` disjoint from `F`
(`TauCeti.exists_contMDiffMap_eventually_eq_of_finite`). Consider `g_t = f + t • ψ`. Near `q` the
function `g_t` is `f` plus the constant `t * a q`, so `q` is still a critical point, nondegenerate
if it was, with value `f q + t * a q`. Away from a neighbourhood of `F` the function `f` has no
critical point, and on a compact manifold this is an open condition in the weak Whitney topology
(`TauCeti.isOpen_setOf_forall_mfderiv_eq_zero_imp_mem`), so for small `t` the function `g_t` has no
new critical point. For all small nonzero `t` the values `f q + t * a q` are pairwise distinct
(`TauCeti.eventually_nhdsNE_injective_add_mul`), and `t ↦ g_t` is continuous
(`ContMDiff.continuous_manifoldWeakWhitney`), so such a `t` can be chosen with `g_t` in any
neighbourhood of `f` (`ContMDiffMap.exists_injOn_criticalPoints_of_finite`). The perturbation
vanishes near `C`.

**Consequences.**

* On a compact boundaryless manifold, Morse functions are dense
  (`TauCeti.dense_setOf_isMorse`), so excellent functions are dense in the weak Whitney topology
  (`TauCeti.dense_setOf_isExcellent`), and in particular exist (`TauCeti.exists_isExcellent`).
* On a compact triad `(W; V₀, V₁)` with `∂W = V₀ ∪ V₁`, a triad function which is Morse on the
  interior has excellent triad functions arbitrarily close to it, equal to it near the boundary
  (`TauCeti.IsTriadFunction.exists_isTriadFunction_isExcellent`): the critical points of a triad
  function lie in the interior, so the perturbation can be chosen to vanish near the boundary, and
  having all critical values in `(0, 1)` is an open condition. So an excellent triad function
  exists as soon as a triad function which is Morse on the interior does.
* A closed manifold `X` is the triad `(X; ∅, ∅)`, and an increasing affine change of values maps
  an excellent function on `X` to one with values in `(0, 1)`, so `X` carries an excellent triad
  function (`TauCeti.exists_isTriadFunction_empty_isExcellent`).

**Openness.** Let `f` be excellent on a compact manifold, with no critical point on the
boundary. Its critical points are finitely many nondegenerate points of the interior, with
distinct values, which can be separated by pairwise disjoint open sets `W`. Each critical point
`q` persists: functions near `f` have exactly one critical point in a compact neighbourhood of
`q` in the interior, nondegenerate, with value in the `W` around `f q`
(`IsManifoldNondegenerateCriticalPoint.exists_mem_nhds_eventually_criticalPoint_of_mem_interior`),
and they have no critical point outside the union of these neighbourhoods. So functions near `f`
are excellent (`TauCeti.IsExcellent.eventually_isExcellent`).

## Main results

* `ContMDiffMap.exists_injOn_criticalPoints_of_finite`: on a compact manifold, a smooth function
  with finitely many critical points has arbitrarily close smooth functions with the same critical
  points, those nondegenerate for the function staying nondegenerate, injective on the critical
  set, and equal to the function near a given closed set free of critical points.
* `TauCeti.dense_setOf_isExcellent`: on a compact boundaryless manifold, excellent functions are
  dense in the weak Whitney topology.
* `TauCeti.exists_isExcellent`: a compact boundaryless manifold carries an excellent function.
* `TauCeti.IsTriadFunction.exists_isTriadFunction_isExcellent`: a triad function which is Morse on
  the interior can be approximated by excellent triad functions equal to it near the boundary.
* `TauCeti.exists_isTriadFunction_empty_isExcellent`: a closed manifold `X` carries an excellent
  triad function for the triad `(X; ∅, ∅)`.
* `TauCeti.IsExcellent.eventually_isExcellent`: on a compact manifold, the functions near an
  excellent function with no critical point on the boundary are again such functions; in
  particular, so are the functions near an excellent triad function.
* `TauCeti.isOpen_setOf_isExcellent`: on a compact boundaryless manifold, excellent functions form
  an open set.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §2,
  Lemma 2.8 (a Morse function can be modified near its critical points to take distinct values
  there).
* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS 39 (1970), Chapter I (excellent functions form
  a dense open set).
-/

public section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

namespace ContMDiffMap

omit [T2Space M] in
/-- Small multiples of `ψ` added to `f` stay in a given neighbourhood of `f` and create no
critical point outside a given open set containing those of `f`. -/
private theorem eventually_add_smul_mem_and_criticalPoints_subset (f ψ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    {O : Set M} (hO : IsOpen O) (hfO : criticalPoints I f ⊆ O) {𝒰 : Set C^∞⟮I, M; 𝓘(ℝ), ℝ⟯}
    (h𝒰 : 𝒰 ∈ 𝓝 f) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f + t • ψ ∈ 𝒰 ∧ criticalPoints I ⇑(f + t • ψ) ⊆ O := by
  have hG : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun z : ℝ × M ↦ (f + z.1 • ψ) z.2 :=
    (f.contMDiff.comp contMDiff_snd).add (contMDiff_fst.smul (ψ.contMDiff.comp contMDiff_snd))
  have hc : Continuous fun t : ℝ ↦ f + t • ψ :=
    ContMDiff.continuous_manifoldWeakWhitney (I' := 𝓘(ℝ)) hG
  -- Having all critical points in `O` is an open condition.
  have hopen := isOpen_setOf_forall_mfderiv_eq_zero_imp_mem (I := I) (J := 𝓘(ℝ)) (N := ℝ) (n := ∞)
    (by simp) hO
  have hfO' : f ∈ {h : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ | ∀ x, mfderiv I 𝓘(ℝ) h x = 0 → x ∈ O} :=
    fun x hx0 ↦ hfO (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx0)
  have h := hc.tendsto 0
  rw [zero_smul, add_zero] at h
  filter_upwards [h.eventually (inter_mem h𝒰 (hopen.mem_nhds hfO'))] with t ht
  exact ⟨ht.1, fun x hx ↦ ht.2 x (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx)⟩

/-- **Separating critical values.** On a compact manifold, let `f` be a smooth function with
finitely many critical points and `C` a closed set containing none of them. In every weak Whitney
neighbourhood of `f` there is a smooth function `g` with the same critical points as `f`, those
nondegenerate for `f` being nondegenerate for `g`, taking pairwise distinct values at them, and
equal to `f` near `C`. -/
theorem exists_injOn_criticalPoints_of_finite (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (hf : (criticalPoints I f).Finite) {C : Set M} (hC : IsClosed C)
    (hCf : Disjoint C (criticalPoints I f)) {𝒰 : Set C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (h𝒰 : 𝒰 ∈ 𝓝 f) :
    ∃ g ∈ 𝒰, criticalPoints I g = criticalPoints I f ∧
      (∀ x ∈ criticalPoints I f, IsManifoldNondegenerateCriticalPoint I f x →
        IsManifoldNondegenerateCriticalPoint I g x) ∧
      InjOn g (criticalPoints I g) ∧ tsupport (fun y ↦ g y - f y) ⊆ Cᶜ := by
  classical
  set F := criticalPoints I f
  have : Finite F := hf.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin F
  -- Number the critical points: `a` is injective on `F`.
  let a : M → ℝ := fun x ↦ if h : x ∈ F then ((e ⟨x, h⟩ : ℕ) : ℝ) else 0
  have ha (q : F) : a q = ((e q : ℕ) : ℝ) := by simp [a]
  have hainj : Injective fun q : F ↦ a q := fun p q h ↦
    e.injective (Fin.ext (Nat.cast_injective ((ha p).symm.trans (h.trans (ha q)))))
  -- A smooth `ψ`, equal to `0` near `C` and to `a q` on an open neighbourhood `O q` of each `q`.
  obtain ⟨ψ, hψC, hψF⟩ := exists_contMDiffMap_eventually_eq_of_finite I (n := ⊤) hf hC hCf a
  choose O hOψ hOo hqO using fun q : F ↦ (eventually_nhds_iff.1 (hψF q q.property))
  -- For suitable small `t`, `g = f + t • ψ` will do.
  obtain ⟨t, ⟨ht𝒰, htO⟩, htinj⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (eventually_add_smul_mem_and_criticalPoints_subset f ψ (isOpen_iUnion hOo)
      (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hqO _⟩) h𝒰)).and
    (eventually_nhdsNE_injective_add_mul (fun q : F ↦ f q) hainj)).exists
  -- On `O q`, `g` is `f` plus the constant `t * a q`.
  have hgO (q : F) {x : M} (hx : x ∈ O q) :
      ⇑(f + t • ψ) =ᶠ[𝓝 x] fun y ↦ f y + t * a q := by
    filter_upwards [(hOo q).mem_nhds hx] with y hy
    simp [hOψ q y hy]
  have hcrit : criticalPoints I ⇑(f + t • ψ) = F := by
    refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
    · obtain ⟨q, hq⟩ := mem_iUnion.1 (htO hx)
      rw [(hgO q hq).mem_criticalPoints_iff, mem_criticalPoints, TauCeti.mvfderiv_add_const]
        at hx
      exact mem_criticalPoints.2 hx
    · rw [(hgO ⟨x, hx⟩ (hqO _)).mem_criticalPoints_iff, mem_criticalPoints,
        TauCeti.mvfderiv_add_const]
      exact mem_criticalPoints.1 hx
  refine ⟨f + t • ψ, ht𝒰, hcrit, fun x hx hnd ↦ ?_, ?_, ?_⟩
  · -- Near `x`, `g` is `f` plus a constant, so `x` stays nondegenerate.
    refine IsManifoldNondegenerateCriticalPoint.congr_of_eventuallyEq ?_
      (hgO ⟨x, hx⟩ (hqO _)).symm
    rw [isManifoldNondegenerateCriticalPoint_iff] at hnd ⊢
    exact (isNondegenerateCriticalPoint_add_const_iff (f := f ∘ (extChartAt I x).symm) _).2 hnd
  · rw [hcrit]
    intro x hx y hy hxy
    have hval (q : F) : (f + t • ψ) q = f q + t * a q := (hgO q (hqO q)).self_of_nhds
    exact congrArg Subtype.val (htinj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      ((hval ⟨x, hx⟩).symm.trans (hxy.trans (hval ⟨y, hy⟩))))
  · intro x hx hxC
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
    filter_upwards [hψC.filter_mono (nhds_le_nhdsSet hxC)] with y hy
    simp [hy]

end ContMDiffMap

namespace TauCeti

/-- **Excellent triad functions near a Morse triad function.** Let `(M; V₀, V₁)` be a compact
triad with `∂M = V₀ ∪ V₁`, and `f` a triad function which is Morse on the interior. Every weak
Whitney neighbourhood of `f` contains an excellent triad function `g` equal to `f` near the
boundary. -/
theorem IsTriadFunction.exists_isTriadFunction_isExcellent {V₀ V₁ : Set M}
    (hV : I.boundary M = V₀ ∪ V₁) {f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (hf : IsTriadFunction I V₀ V₁ f)
    (hm : IsMorseOn I f (I.interior M)) {𝒰 : Set C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (h𝒰 : 𝒰 ∈ 𝓝 f) :
    ∃ g ∈ 𝒰, IsTriadFunction I V₀ V₁ g ∧ IsExcellent I g ∧
      tsupport (fun y ↦ g y - f y) ⊆ (I.boundary M)ᶜ := by
  have hfin : (criticalPoints I f).Finite :=
    hm.finite_criticalPoints_of_subset (f.contMDiff.of_le (by simp))
      hf.criticalPoints_subset_interior
  -- Having all critical values in `(0, 1)` is an open condition.
  have hopen := isOpen_setOf_forall_mfderiv_eq_zero_imp (I := I) (J := 𝓘(ℝ)) (n := ∞)
    (by simp) (isCompact_univ (X := M)) ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage
      continuous_snd)
  have hf𝒲 : f ∈ {h : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ | ∀ x ∈ univ, mfderiv I 𝓘(ℝ) h x = 0 →
      (x, h x) ∈ Prod.snd ⁻¹' Ioo 0 1} := fun x _ hx ↦
    hf.mapsTo_criticalPoints_Ioo hV.ge (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx)
  obtain ⟨g, ⟨hg𝒰, hg𝒲⟩, hcrit, hnd, hinj, hsupp⟩ :=
    ContMDiffMap.exists_injOn_criticalPoints_of_finite f hfin
      (I.isClosed_boundary (n := ∞) (by simp))
      (I.disjoint_interior_boundary.symm.mono_right hf.criticalPoints_subset_interior)
      (inter_mem h𝒰 (hopen.mem_nhds hf𝒲))
  have hgf {x : M} (hx : x ∈ I.boundary M) : g x = f x :=
    sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun y ↦ g y - f y) fun h ↦ hsupp h hx)
  refine ⟨g, hg𝒰, ?_, ⟨(isMorseOn_iff_criticalPoints_of_subset_interior subset_rfl).2
    ⟨g.contMDiff.contMDiffOn, fun x hx hc ↦ ?_⟩, hinj⟩, hsupp⟩
  · refine (isTriadFunction_iff_mapsTo_criticalPoints_Ioo hV g.contMDiff
      (fun x hx ↦ (hgf (hV ▸ Or.inl hx)).trans (hf.apply_eq_zero_iff.2 hx))
      (fun x hx ↦ (hgf (hV ▸ Or.inr hx)).trans (hf.apply_eq_one_iff.2 hx))).2 fun x hx ↦ ?_
    exact hg𝒲 x (mem_univ x) (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx)
  · rw [hcrit] at hc
    exact hnd x hc (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx hc)

omit [T2Space M] in
/-- **Excellence is an open condition.** On a compact manifold, let `f` be a smooth excellent
function with no critical point on the boundary. Every smooth function near `f` in the weak
Whitney topology is again excellent with no critical point on the boundary.

In particular an excellent triad function has a weak Whitney neighbourhood of excellent
functions. The boundary hypothesis cannot be dropped: on `[0, 1]` the function `x ↦ x ^ 3` is
excellent, its only critical point being the boundary point `0`, but it is the limit as `ε → 0`
of the functions `x ↦ (x - ε) ^ 3 + ε ^ 3`, whose only critical point `ε` is degenerate. -/
theorem IsExcellent.eventually_isExcellent {f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯} (hf : IsExcellent I f)
    (hb : Disjoint (criticalPoints I f) (I.boundary M)) :
    ∀ᶠ g : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ in 𝓝 f,
      IsExcellent I g ∧ Disjoint (criticalPoints I g) (I.boundary M) := by
  set C := criticalPoints I f
  have hint : C ⊆ I.interior M := I.compl_boundary (M := M) ▸ hb.subset_compl_right
  have hfin : C.Finite := hf.finite_criticalPoints (f.contMDiff.of_le (by simp)) hb
  -- Pairwise disjoint open neighbourhoods `W` of the critical values of `f`.
  obtain ⟨W, hW, hWd⟩ := (hfin.image f).t2_separation
  -- Each critical point `q` of `f` persists: functions near `f` have exactly one critical point
  -- in a compact neighbourhood `K q ⊆ I.interior M` of `q`, nondegenerate, with value in
  -- `W (f q)`.
  choose! K hK hKint _ hKg using fun q (hq : q ∈ C) ↦
    (hf.isMorseOn_interior.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints (hint hq)
      hq).exists_mem_nhds_eventually_criticalPoint_of_mem_interior (n := ∞) (by simp) (hint hq)
      ((I.isOpen_interior_of_finiteDimensional M).mem_nhds (hint hq))
  -- Functions near `f` have all their critical points in the union of the interiors of the `K q`.
  set O := ⋃ q ∈ C, interior (K q)
  have hO := isOpen_setOf_forall_mfderiv_eq_zero_imp_mem (I := I) (J := 𝓘(ℝ)) (N := ℝ) (n := ∞)
    (by simp) (O := O) (isOpen_biUnion fun _ _ ↦ isOpen_interior)
  have hfO : f ∈ {h : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ | ∀ x, mfderiv I 𝓘(ℝ) h x = 0 → x ∈ O} :=
    fun x hx ↦ mem_biUnion (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx)
      (mem_interior_iff_mem_nhds.2 (hK x (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx)))
  filter_upwards [hO.mem_nhds hfO, (eventually_all_finite hfin).2 fun q hq ↦
    hKg q hq univ univ_mem (W (f q)) ((hW _).2.mem_nhds (hW _).1)] with g hgO hgK
  -- Every critical point of `g` is the unique critical point of `g` in some `K q`.
  have hcrit (x : M) (hx : x ∈ criticalPoints I g) : ∃ q ∈ C, x ∈ K q ∧ g x ∈ W (f q) ∧
      IsManifoldNondegenerateCriticalPoint I g x := by
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hgO x (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx))
    obtain ⟨y, ⟨hyK, -⟩, hyW, hy, -, huniq⟩ := hgK q hq
    obtain rfl := huniq x (interior_subset hxq) hx
    exact ⟨q, hq, hyK, hyW, hy⟩
  refine ⟨⟨(isMorseOn_iff_criticalPoints_of_subset_interior subset_rfl).2
    ⟨g.contMDiff.contMDiffOn, fun x _ hx ↦ ?_⟩, fun x hx x' hx' hxx' ↦ ?_⟩,
    disjoint_left.2 fun x hx ↦ ?_⟩
  · obtain ⟨-, -, -, -, hnd⟩ := hcrit x hx
    exact hnd
  · obtain ⟨q, hq, hxq, hxW, -⟩ := hcrit x hx
    obtain ⟨q', hq', hxq', hxW', -⟩ := hcrit x' hx'
    -- The values `g x = g x'` lie in `W (f q)` and `W (f q')`, so `f q = f q'` and `q = q'`.
    obtain rfl : q = q' := hf.injOn_criticalPoints hq hq' (by_contra fun hne ↦
      disjoint_left.1 (hWd (mem_image_of_mem f hq) (mem_image_of_mem f hq') hne) hxW
        (hxx' ▸ hxW'))
    obtain ⟨y, -, -, -, -, huniq⟩ := hgK q hq
    exact (huniq x hxq hx).trans (huniq x' hxq' hx').symm
  · obtain ⟨q, hq, hxq, -⟩ := hcrit x hx
    exact I.disjoint_interior_boundary.notMem_of_mem_left (hKint q hq hxq)

variable [I.Boundaryless]

omit [FiniteDimensional ℝ E] in
/-- **Excellent functions are dense.** On a compact boundaryless finite-dimensional Hausdorff
manifold, the smooth functions which are Morse and take pairwise distinct values at their critical
points are dense in the weak Whitney topology. -/
theorem dense_setOf_isExcellent : Dense {f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ | IsExcellent I f} := by
  rcases isEmpty_or_nonempty M with hM | hM
  · -- On the empty manifold every function is excellent.
    convert dense_univ using 1
    exact eq_univ_of_forall fun f ↦
      isExcellent_of_criticalPoints_eq_empty f.contMDiff (eq_empty_of_isEmpty _)
  have := FiniteDimensional.of_locallyCompact_manifold M I
  refine fun f ↦ mem_closure_iff_nhds.2 fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨𝒱, h𝒱𝒰, h𝒱o, hf𝒱⟩ := mem_nhds_iff.1 h𝒰
  obtain ⟨f', hf'𝒱, hf'⟩ := (dense_setOf_isMorse (I := I) (M := M) (n := ⊤)).inter_open_nonempty
    𝒱 h𝒱o ⟨f, hf𝒱⟩
  obtain ⟨g, hg𝒱, hcrit, hnd, hinj, -⟩ :=
    ContMDiffMap.exists_injOn_criticalPoints_of_finite f'
      (IsMorse.finite_criticalPoints hf') isClosed_empty (empty_disjoint _) (h𝒱o.mem_nhds hf'𝒱)
  refine ⟨g, h𝒱𝒰 hg𝒱, isMorseOn_iff_criticalPoints.2 ⟨g.contMDiff.contMDiffOn, ?_⟩, hinj⟩
  intro x _ hx
  rw [hcrit] at hx
  exact hnd x hx (hf'.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx)

omit [T2Space M] in
/-- **Excellent functions form an open set.** On a compact boundaryless finite-dimensional
manifold, the smooth functions which are Morse and take pairwise distinct values at their critical
points form an open set in the weak Whitney topology; with `TauCeti.dense_setOf_isExcellent` they
form an open dense set. -/
theorem isOpen_setOf_isExcellent : IsOpen {f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ | IsExcellent I f} :=
  isOpen_iff_mem_nhds.2 fun f (hf : IsExcellent I f) ↦ (hf.eventually_isExcellent (by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty])).mono fun _ h ↦ h.1

omit [FiniteDimensional ℝ E] in
/-- **Excellent functions exist** on a compact boundaryless finite-dimensional Hausdorff manifold:
there is a smooth Morse function taking pairwise distinct values at its critical points. -/
theorem exists_isExcellent : ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsExcellent I f :=
  dense_setOf_isExcellent.nonempty_iff.2 ⟨ContMDiffMap.const 0⟩

omit [FiniteDimensional ℝ E] in
/-- **Closed manifolds carry excellent triad functions.** A compact boundaryless
finite-dimensional Hausdorff manifold `X` is the triad `(X; ∅, ∅)`, and it carries an excellent
triad function for it: a smooth Morse function with values in `(0, 1)` taking pairwise distinct
values at its critical points. -/
theorem exists_isTriadFunction_empty_isExcellent :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, IsTriadFunction I ∅ ∅ f ∧ IsExcellent I f := by
  obtain ⟨g, hg⟩ := exists_isExcellent (I := I) (M := M)
  obtain ⟨A, hA⟩ := (isCompact_range g.contMDiff.continuous).isBounded.exists_norm_le
  -- The affine change of values `t ↦ (t + B) / (2 B)`, with `B = |A| + 1`, maps the values of
  -- `g` into `(0, 1)`.
  set B : ℝ := |A| + 1
  have hB : 0 < B := by positivity
  have hgB (x : M) : |g x| < B := by
    have hx := hA (g x) (mem_range_self x)
    rw [Real.norm_eq_abs] at hx
    exact hx.trans_lt ((le_abs_self A).trans_lt (lt_add_one _))
  let φ : ℝ → ℝ := fun t ↦ (2 * B)⁻¹ * t + 2⁻¹
  have hφ' (t : ℝ) : deriv φ t ≠ 0 := by simp [φ, hB.ne']
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  let f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨φ ∘ g, hφ.contMDiff.comp g.contMDiff⟩
  have hcrit : criticalPoints I f = criticalPoints I g := ext fun x ↦
    mem_criticalPoints_scalar_comp_iff (g.contMDiff.mdifferentiableAt (by simp)) (hφ' _)
  have hf01 (x : M) : f x ∈ Ioo 0 1 := by
    have hx := abs_lt.1 (hgB x)
    have hfx : f x = (2 * B)⁻¹ * g x + 2⁻¹ := by simp [f, φ]
    rw [hfx]
    constructor
    · have : (2 * B)⁻¹ * (-B) < (2 * B)⁻¹ * g x := mul_lt_mul_of_pos_left hx.1 (by positivity)
      have h2 : (2 * B)⁻¹ * (-B) = -2⁻¹ := by field_simp
      linarith
    · have : (2 * B)⁻¹ * g x < (2 * B)⁻¹ * B := mul_lt_mul_of_pos_left hx.2 (by positivity)
      have h2 : (2 * B)⁻¹ * B = 2⁻¹ := by field_simp
      linarith
  refine ⟨f, (isTriadFunction_iff_mapsTo_criticalPoints_Ioo
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) f.contMDiff (by simp)
    (by simp)).2 fun x _ ↦ hf01 x, ?_, ?_⟩
  · exact (hg.isMorseOn_interior.scalar_comp (fun _ _ ↦ hφ.contDiffAt) fun _ _ ↦ hφ' _)
  · rw [hcrit]
    exact ((add_left_injective 2⁻¹).comp
      (mul_right_injective₀ (inv_ne_zero (mul_ne_zero two_ne_zero hB.ne')))).comp_injOn
        hg.injOn_criticalPoints

end TauCeti
