/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cerf.BirthDeathPoint
public import TauCeti.Geometry.Manifold.Morse.Cerf.LocalBirth
-- Private: used only inside proofs.
import TauCeti.Geometry.Manifold.ContMDiff.LineMap
import TauCeti.Geometry.Manifold.Morse.Cerf.Fold
import TauCeti.Geometry.Manifold.Morse.Cerf.Isolated
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Family
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# A birth–death point of a family is a local birth, up to a path of Morse functions

Let `f t : M → ℝ` be a smooth one-parameter family of functions on a compact manifold, and let `x`
be a birth–death point of `f t` crossed transversally by the family. The members `f s₀` and `f s₁`
at parameters on the two sides of `t` may differ on all of `M`, not only near `x`. This file
separates the change near `x` from the change elsewhere, by passing through a third function.

Let `β : M → [0, 1]` be a smooth function which is `1` near `x` and is supported near `x`. The
**splice** `TauCeti.cutoffSplice β (f s₀) (f s₁)` is the function `(1 - β) f s₀ + β f s₁`: it is
`f s₁` near `x` and `f s₀` away from `x`. For `s₀` and `s₁` close to `t`:

* `f s₀` and the splice form a local birth (`TauCeti.IsLocalBirth`), with `K` the support of `β`,
  if the pair of critical points exists on the side of `s₁`. The pair has indices `k + 1` and `k`,
  where `k` is the index of `f t` at `x`
  (`TauCeti.IsCriticalPointCutoff.exists_eventually_isLocalBirth`);
* the splices of `f σ` and `f s₁`, for `σ` between `s₀` and `s₁`, are Morse functions
  (`TauCeti.IsCriticalPointCutoff.eventually_isMorse_cutoffSplice`), so they form a path of Morse
  functions from the splice of `f s₀` and `f s₁` to `f s₁`.

So the passage from `f s₀` to `f s₁` is a local birth followed by a path of Morse functions, and
read backwards it is a path of Morse functions followed by a local death. The comparison of the
Morse complexes on the two sides of a local birth is in
`TauCeti.Geometry.Manifold.Morse.Boundary.BirthDeath`. The pseudo-gradients it needs are not
constructed here.

**The cutoff.** We ask of `β` (`TauCeti.IsCriticalPointCutoff`) that `f t` maps its support into a
band `(a, b)`, and that `x` is the only critical point of `f t` with value in `[a, b]`. Such a `β`
exists, with support in any given neighbourhood of `x`, when `x` is an isolated critical point and
the only one at its level (`TauCeti.exists_isCriticalPointCutoff`). By compactness, for `s₀` and
`s₁` close to `t`, every critical point of the splice with value in `[a, b]` lies where `β` is
locally `1`, and the splice maps the support of `β` into `(a, b)`. In particular there is no
critical point in the region where `β` passes from `0` to `1`, and each critical point of the
splice is one of `f s₁` near `x` or one of `f s₀` off the support of `β`.

## Main definitions

* `TauCeti.cutoffSplice`: the interpolation of two functions along a cutoff function.
* `TauCeti.IsCriticalPointCutoff`: a cutoff function around a critical point which is alone in a
  band of values.

## Main results

* `TauCeti.exists_isCriticalPointCutoff`: existence of cutoffs.
* `TauCeti.IsCriticalPointCutoff.exists_eventually_isLocalBirth`: at a transversally crossed
  birth–death point, a member of the family and its splice with a member on the other side form a
  local birth.
* `TauCeti.IsCriticalPointCutoff.eventually_isMorse_cutoffSplice`: the splices near such a point
  are Morse functions.
* `TauCeti.IsManifoldBirthDeathPoint.exists_isLocalBirth_and_isMorse`: the decomposition of the
  passage through a birth–death point into a local birth or death and a path of Morse functions.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS **39** (1970), 5–173, Chapter III.
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4 (generic one-parameter families and bifurcations).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### Splicing two functions along a cutoff -/

section Splice

variable {X : Type*} {β g₀ g₁ : X → ℝ} {y : X}

/-- The **splice** of `g₀` and `g₁` along `β`: the function `(1 - β) g₀ + β g₁`, which is `g₁` where
`β = 1` and `g₀` where `β = 0`. -/
def cutoffSplice (β g₀ g₁ : X → ℝ) (y : X) : ℝ :=
  AffineMap.lineMap (g₀ y) (g₁ y) (β y)

theorem cutoffSplice_apply (β g₀ g₁ : X → ℝ) (y : X) :
    cutoffSplice β g₀ g₁ y = AffineMap.lineMap (g₀ y) (g₁ y) (β y) := (rfl)

/-- Splicing a function with itself does not change it. -/
@[simp]
theorem cutoffSplice_self (β g : X → ℝ) : cutoffSplice β g g = g :=
  funext fun y ↦ by simp [cutoffSplice_apply]

/-- The splice is the second function where the cutoff is `1`. -/
theorem cutoffSplice_of_eq_one (h : β y = 1) : cutoffSplice β g₀ g₁ y = g₁ y := by
  simp [cutoffSplice_apply, h]

/-- The splice is the first function where the cutoff is `0`. -/
theorem cutoffSplice_of_eq_zero (h : β y = 0) : cutoffSplice β g₀ g₁ y = g₀ y := by
  simp [cutoffSplice_apply, h]

variable [TopologicalSpace X]

/-- The splice has the germ of the second function where the cutoff is locally `1`. -/
theorem cutoffSplice_eventuallyEq_right (h : ∀ᶠ z in 𝓝 y, β z = 1) :
    cutoffSplice β g₀ g₁ =ᶠ[𝓝 y] g₁ :=
  h.mono fun _ ↦ cutoffSplice_of_eq_one

/-- The splice has the germ of the first function off the support of the cutoff. -/
theorem cutoffSplice_eventuallyEq_left (h : y ∉ tsupport β) : cutoffSplice β g₀ g₁ =ᶠ[𝓝 y] g₀ :=
  (notMem_tsupport_iff_eventuallyEq.1 h).mono fun _ ↦ cutoffSplice_of_eq_zero

end Splice

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {β g : M → ℝ} {f : ℝ → M → ℝ} {t a b : ℝ} {x : M} {n : ℕ∞ω}

/-- The splices `cutoffSplice β (f s₀) (f s₁)` of the members of a jointly `C^n` family along a
`C^n` function depend jointly `C^n`-smoothly on `s₀`, `s₁` and the point. -/
theorem contMDiff_uncurry_cutoffSplice (hβ : ContMDiff I 𝓘(ℝ) n β)
    (hf : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) n (uncurry f)) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n
      (fun z : (ℝ × ℝ) × M ↦ cutoffSplice β (f z.1.1) (f z.1.2) z.2) :=
  (hf.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).lineMap
    (hf.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    (hβ.comp contMDiff_snd)

/-! ### Cutoffs around a critical point alone in a band -/

variable (I) in
/-- **A cutoff around a critical point alone in a band.** The function `β` is smooth with values in
`[0, 1]` and is `1` near `x`, the function `g` maps the support of `β` into the band `(a, b)`, and
no critical point of `g` other than `x` has its value in `[a, b]`. -/
structure IsCriticalPointCutoff (g : M → ℝ) (x : M) (β : M → ℝ) (a b : ℝ) : Prop where
  /-- The cutoff is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ β
  /-- The cutoff has values in the unit interval. -/
  mem_Icc : ∀ y, β y ∈ Icc 0 1
  /-- The cutoff is `1` near `x`. -/
  eventually_eq_one : ∀ᶠ y in 𝓝 x, β y = 1
  /-- The values of `g` on the support of the cutoff lie in the band. -/
  mapsTo : MapsTo g (tsupport β) (Ioo a b)
  /-- The only critical point of `g` with value in the closed band is `x`. -/
  eq_of_mem_Icc : ∀ y ∈ criticalPoints I g, g y ∈ Icc a b → y = x

/-- **Existence of cutoffs.** Let `x` be an isolated critical point of a `C¹` function `g` on a
compact manifold, and the only critical point at its level. Then there is a cutoff around `x`,
supported in any given neighbourhood `V` of `x`, for a band inside any given neighbourhood `W` of
`g x`. -/
theorem exists_isCriticalPointCutoff [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    [IsManifold I ∞ M] (hg : ContMDiff I 𝓘(ℝ) 1 g)
    (hx : ∀ᶠ y in 𝓝 x, y ∈ criticalPoints I g → y = x)
    (hlevel : ∀ y ∈ criticalPoints I g, g y = g x → y = x) {V : Set M} (hV : V ∈ 𝓝 x)
    {W : Set ℝ} (hW : W ∈ 𝓝 (g x)) :
    ∃ β a b, IsCriticalPointCutoff I g x β a b ∧ tsupport β ⊆ V ∧ Icc a b ⊆ W := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, hUx, hUo, hxU⟩ := eventually_nhds_iff.1 hx
  -- The critical values of `g` at the critical points off `U` form a compact set missing `g x`.
  have hS : IsClosed (g '' (criticalPoints I g \ U)) :=
    (((isClosed_criticalPoints hg).sdiff hUo).isCompact.image hg.continuous).isClosed
  have hxS : g x ∉ g '' (criticalPoints I g \ U) := by
    rintro ⟨y, ⟨hy, hyU⟩, hyx⟩
    exact hyU (hlevel y hy hyx ▸ hxU)
  obtain ⟨ε, hε, hεW⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hW (hS.isOpen_compl.mem_nhds hxS))
  rw [Real.closedBall_eq_Icc] at hεW
  have hO : interior V ∩ g ⁻¹' Ioo (g x - ε) (g x + ε) ∈ 𝓝 x :=
    inter_mem (interior_mem_nhds.2 hV)
      (hg.continuous.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
  obtain ⟨β, hβ, hβ1, -, hβV, hβI⟩ :=
    (isCompact_singleton (x := x)).exists_contMDiff_one_nhds_tsupport_subset I
      (isOpen_interior.inter (isOpen_Ioo.preimage hg.continuous))
      (singleton_subset_iff.2 (mem_of_mem_nhds hO))
  refine ⟨β, g x - ε, g x + ε, ⟨hβ, hβI, by rwa [nhdsSet_singleton] at hβ1,
    fun y hy ↦ (hβV hy).2, fun y hy hyI ↦ ?_⟩, fun y hy ↦ interior_subset (hβV hy).1,
    fun c hc ↦ (hεW hc).1⟩
  by_contra hyx
  exact (hεW hyI).2 ⟨y, ⟨hy, fun hyU ↦ hyx (hUx y hyU hy)⟩, rfl⟩

namespace IsCriticalPointCutoff

/-- The point `x` lies in the support of a cutoff around it. -/
theorem mem_tsupport (hβ : IsCriticalPointCutoff I g x β a b) : x ∈ tsupport β :=
  subset_tsupport β (by simp [hβ.eventually_eq_one.self_of_nhds])

/-! ### Critical points of the splices -/

section Eventually

variable [CompactSpace M] (hβ : IsCriticalPointCutoff I (f t) x β a b)
include hβ

/-- For parameters close to `t`, the splices map the support of the cutoff into the band. -/
theorem eventually_mapsTo_cutoffSplice (hf : Continuous (uncurry f)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (t, t),
      MapsTo (cutoffSplice β (f p.1) (f p.2)) (tsupport β) (Ioo a b) := by
  have hF : Continuous fun z : (ℝ × ℝ) × M ↦ cutoffSplice β (f z.1.1) (f z.1.2) z.2 := by
    have hβc := hβ.contMDiff.continuous
    simp only [cutoffSplice_apply, AffineMap.lineMap_apply_module]
    fun_prop
  refine (isClosed_tsupport β).isCompact.eventually_forall_of_forall_eventually fun y hy ↦
    hF.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ?_)
  simpa using hβ.mapsTo hy

variable [LocallyCompactSpace E] [IsManifold I 1 M]
  (hf : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry f))
include hf

/-- For parameters close to `t`, the critical points of the splices with value in the band are close
to `x`. -/
theorem eventually_forall_mem_criticalPoints_cutoffSplice_mem {U : Set M} (hU : U ∈ 𝓝 x) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (t, t), ∀ y ∈ criticalPoints I (cutoffSplice β (f p.1) (f p.2)),
      cutoffSplice β (f p.1) (f p.2) y ∈ Icc a b → y ∈ U := by
  refine ((contMDiff_uncurry_cutoffSplice (hβ.contMDiff.of_le (by simp)) hf
    ).eventually_forall_mem_criticalPoints_curry_imp_mem isClosed_Icc isOpen_interior
      (p₀ := (t, t)) fun y hy hyI ↦ ?_).mono fun p hp y hy hyI ↦ interior_subset (hp y hy hyI)
  simp only [cutoffSplice_self] at hy hyI
  exact hβ.eq_of_mem_Icc y hy hyI ▸ mem_interior_iff_mem_nhds.2 hU

/-- **Critical points of a splice.** Let `U` be a neighbourhood of `x`. For parameters `s₀` and `s₁`
close to `t`, every critical point of the splice of `f s₀` and `f s₁` either lies in `U` and is a
critical point of `f s₁`, at which the two have the same germ, or lies off the support of the cutoff
and is a critical point of `f s₀`, at which the two have the same germ. -/
theorem eventually_forall_mem_criticalPoints_cutoffSplice {U : Set M} (hU : U ∈ 𝓝 x) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (t, t), ∀ y ∈ criticalPoints I (cutoffSplice β (f p.1) (f p.2)),
      (y ∈ U ∧ y ∈ criticalPoints I (f p.2) ∧ cutoffSplice β (f p.1) (f p.2) =ᶠ[𝓝 y] f p.2) ∨
      (y ∉ tsupport β ∧ y ∈ criticalPoints I (f p.1) ∧
        cutoffSplice β (f p.1) (f p.2) =ᶠ[𝓝 y] f p.1) := by
  filter_upwards [hβ.eventually_mapsTo_cutoffSplice hf.continuous,
    hβ.eventually_forall_mem_criticalPoints_cutoffSplice_mem hf
      (inter_mem hU (eventually_eventually_nhds.2 hβ.eventually_eq_one))] with p hp hpU y hy
  by_cases hyβ : y ∈ tsupport β
  · obtain ⟨hyU, hy1⟩ := hpU y hy (Ioo_subset_Icc_self (hp hyβ))
    have h := cutoffSplice_eventuallyEq_right (g₀ := f p.1) (g₁ := f p.2) hy1
    exact .inl ⟨hyU, h.mem_criticalPoints_iff.1 hy, h⟩
  · have h := cutoffSplice_eventuallyEq_left (g₀ := f p.1) (g₁ := f p.2) hyβ
    exact .inr ⟨hyβ, h.mem_criticalPoints_iff.1 hy, h⟩

end Eventually

/-! ### The splices are Morse functions -/

section Morse

variable [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [IsManifold I ∞ M]

/-- **The splices near a birth–death point are Morse functions.** Let `x` be a birth–death point of
`f t` crossed transversally by a smooth family `f` on a compact manifold, and let all other critical
points of `f t` be nondegenerate. Then for `s₀` and `s₁` close to `t` with `s₁ ≠ t`, the splice of
`f s₀` and `f s₁` is a Morse function. For `s₀ = s₁` this says that `f s₁` is a Morse function. -/
theorem eventually_isMorse_cutoffSplice (hβ : IsCriticalPointCutoff I (f t) x β a b)
    (hf : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry f)) (hx : IsManifoldBirthDeathPoint I (f t) x)
    (htr : IsManifoldTransverseBirthDeath I f t x)
    (hnd : ∀ y ∈ criticalPoints I (f t), y ≠ x → IsManifoldNondegenerateCriticalPoint I (f t) y) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (t, t), p.2 ≠ t → IsMorse I (cutoffSplice β (f p.1) (f p.2)) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 3 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hf3 : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry f) := hf.of_le (WithTop.coe_le_coe.2 le_top)
  -- Near `(t, x)` only `x` itself is degenerate.
  have hnear := ((hx.hasManifoldBirthDeathCriticalPointsOn_singleton_iff (hf3 _)).2 htr
    ).eventually_isManifoldNondegenerateCriticalPoint (hf3 _)
  rw [eventually_nhdsWithin_iff, nhds_prod_eq] at hnear
  obtain ⟨T, hT, U, hU, hTU⟩ := eventually_prod_iff.1 hnear
  -- Off the support of the cutoff the nearby members have only nondegenerate critical points.
  obtain ⟨O, hO1, hOo, hxO⟩ := eventually_nhds_iff.1 hβ.eventually_eq_one
  have hfar : ∀ᶠ s in 𝓝 t, ∀ y ∈ Oᶜ, y ∈ criticalPoints I (f s) →
      IsManifoldNondegenerateCriticalPoint I (f s) y := by
    refine hOo.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun y hy ↦ ?_
    have hyx : y ≠ x := fun h ↦ hy (h ▸ hxO)
    by_cases hyc : y ∈ criticalPoints I (f t)
    · have h := ((hasManifoldBirthDeathCriticalPointsOn_singleton_iff_of_mem_criticalPoints
        (hf3 (t, y)) hyc).2 (.inl (hnd y hyc hyx))
        ).eventually_isManifoldNondegenerateCriticalPoint (hf3 _)
      filter_upwards [eventually_nhdsWithin_iff.1 h] with z hz hzc
      by_cases hzy : z = (t, y)
      · subst hzy
        exact hnd y hyc hyx
      · exact hz hzy hzc
    · have hcl := (hf.of_le (by simp)).isClosed_setOf_mem_criticalPoints_curry
      filter_upwards [hcl.isOpen_compl.mem_nhds (x := (t, y)) hyc] with z hz hzc
      exact (hz hzc).elim
  filter_upwards [hβ.eventually_forall_mem_criticalPoints_cutoffSplice (hf.of_le (by simp)) hU,
    continuous_fst.continuousAt.eventually hfar, continuous_snd.continuousAt.eventually hT]
    with p hp hfar hT hpt
  refine isMorseOn_univ.1 (isMorseOn_iff_criticalPoints.2 ⟨?_, fun y _ hy ↦ ?_⟩)
  · exact ((contMDiff_uncurry_cutoffSplice hβ.contMDiff hf).comp
      (contMDiff_const.prodMk contMDiff_id)).contMDiffOn
  · rcases hp y hy with ⟨hyU, hyc, h⟩ | ⟨hyβ, hyc, h⟩
    · exact h.isManifoldNondegenerateCriticalPoint_iff.2
        (hTU hT hyU (fun h ↦ hpt (congrArg Prod.fst h)) hyc)
    · refine h.isManifoldNondegenerateCriticalPoint_iff.2 (hfar y (fun hyO ↦ hyβ ?_) hyc)
      exact subset_tsupport β (by simp [hO1 y hyO])

end Morse

end IsCriticalPointCutoff

/-! ### A birth–death point is a local birth -/

section LocalBirth

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {β : M → ℝ} {f : ℝ → M → ℝ} {x : M}
  [FiniteDimensional ℝ E] [CompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Let the critical points of `f s` in a neighbourhood `U` of `x`, on which the cutoff `β` is
locally `1`, be absent eventually along `l₀` and a pair of indices `k + 1` and `k` eventually along
`l₁`. Then the members along `l₀` and their splices with the members along `l₁` are local births. -/
private theorem IsCriticalPointCutoff.eventually_isLocalBirth_of_inter_eq
    (hβ : IsCriticalPointCutoff 𝓘(ℝ, E) (f t) x β a b)
    (hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 1 (uncurry f)) {l₀ l₁ : Filter ℝ} (hl₀ : l₀ ≤ 𝓝 t)
    (hl₁ : l₁ ≤ 𝓝 t) {U : Set M} (hU : U ∈ 𝓝 x) (hUβ : ∀ y ∈ U, ∀ᶠ z in 𝓝 y, β z = 1) {k : ℕ}
    (h₀ : ∀ᶠ s in l₀, criticalPoints 𝓘(ℝ, E) (f s) ∩ U = ∅)
    (h₁ : ∀ᶠ s in l₁, ∃ y₁ y₂, criticalPoints 𝓘(ℝ, E) (f s) ∩ U = {y₁, y₂} ∧
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (f s) y₁ ∧
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (f s) y₂ ∧
      manifoldMorseIndex 𝓘(ℝ, E) (f s) y₁ = k + 1 ∧ manifoldMorseIndex 𝓘(ℝ, E) (f s) y₂ = k) :
    ∀ᶠ p : ℝ × ℝ in l₀ ×ˢ l₁,
      ∃ r s : criticalPoints 𝓘(ℝ, E) (cutoffSplice β (f p.1) (f p.2)),
        IsLocalBirth (f p.1) (cutoffSplice β (f p.1) (f p.2)) (tsupport β) a b r s ∧
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (cutoffSplice β (f p.1) (f p.2)) r ∧
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (cutoffSplice β (f p.1) (f p.2)) s ∧
        manifoldMorseIndex 𝓘(ℝ, E) (cutoffSplice β (f p.1) (f p.2)) r = k + 1 ∧
        manifoldMorseIndex 𝓘(ℝ, E) (cutoffSplice β (f p.1) (f p.2)) s = k := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hl : l₀ ×ˢ l₁ ≤ 𝓝 (t, t) := nhds_prod_eq (x := t) (y := t) ▸ prod_mono hl₀ hl₁
  have hmaps := hβ.eventually_mapsTo_cutoffSplice hf.continuous
  have hcrit := hβ.eventually_forall_mem_criticalPoints_cutoffSplice_mem hf hU
  -- The splice of `f s₀` with itself is `f s₀`, so the same facts hold for `f s₀`.
  have hdiag : Tendsto (fun s ↦ (s, s)) (𝓝 t) (𝓝 (t, t)) :=
    (continuous_id.prodMk continuous_id).continuousAt
  filter_upwards [hl hmaps, hl hcrit, tendsto_fst.eventually (hl₀ (hdiag.eventually hmaps)),
    tendsto_fst.eventually (hl₀ (hdiag.eventually hcrit)), tendsto_fst.eventually h₀,
    tendsto_snd.eventually h₁]
    with p hmaps hcrit hmaps₀ hcrit₀ h₀ ⟨y₁, y₂, h₁, hn₁, hn₂, hk₁, hk₂⟩
  simp only [cutoffSplice_self] at hmaps₀ hcrit₀
  have hgerm (y : M) (hy : y ∈ U) : cutoffSplice β (f p.1) (f p.2) =ᶠ[𝓝 y] f p.2 :=
    cutoffSplice_eventuallyEq_right (hUβ y hy)
  have hy₁ : y₁ ∈ criticalPoints 𝓘(ℝ, E) (f p.2) ∩ U := h₁ ▸ mem_insert _ _
  have hy₂ : y₂ ∈ criticalPoints 𝓘(ℝ, E) (f p.2) ∩ U := h₁ ▸ mem_insert_of_mem _ rfl
  have hUs (y : M) (hy : y ∈ U) : y ∈ tsupport β :=
    subset_tsupport β (by simp [(hUβ y hy).self_of_nhds])
  refine ⟨⟨y₁, (hgerm y₁ hy₁.2).mem_criticalPoints_iff.2 hy₁.1⟩,
    ⟨y₂, (hgerm y₂ hy₂.2).mem_criticalPoints_iff.2 hy₂.1⟩, ?_,
    (hgerm y₁ hy₁.2).isManifoldNondegenerateCriticalPoint_iff.2 hn₁,
    (hgerm y₂ hy₂.2).isManifoldNondegenerateCriticalPoint_iff.2 hn₂,
    (manifoldMorseIndex_congr_of_eventuallyEq (hgerm y₁ hy₁.2)).trans hk₁,
    (manifoldMorseIndex_congr_of_eventuallyEq (hgerm y₂ hy₂.2)).trans hk₂⟩
  exact
    { isClosed := isClosed_tsupport β
      eqOn_compl := fun y hy ↦
        (cutoffSplice_of_eq_zero (image_eq_zero_of_notMem_tsupport hy)).symm
      mapsTo_left := hmaps₀
      mapsTo_right := hmaps
      apply_notMem_Ioo := fun y hy hyI ↦
        notMem_empty y (h₀ ▸ ⟨hy, hcrit₀ y hy (Ioo_subset_Icc_self hyI)⟩)
      apply_mem_Ioo_iff := by
        rintro ⟨y, hy⟩
        simp only [Subtype.mk.injEq]
        constructor
        · intro hyI
          have hyU := hcrit y hy (Ioo_subset_Icc_self hyI)
          have : y ∈ criticalPoints 𝓘(ℝ, E) (f p.2) ∩ U :=
            ⟨(hgerm y hyU).mem_criticalPoints_iff.1 hy, hyU⟩
          simpa [h₁] using this
        · rintro (rfl | rfl)
          exacts [hmaps (hUs _ hy₁.2), hmaps (hUs _ hy₂.2)]
      ne := fun h ↦ by
        have : y₁ = y₂ := congrArg Subtype.val h
        subst this
        omega }

/-- **A transversally crossed birth–death point is a local birth or a local death.** Let `x` be a
birth–death point of `f t` crossed transversally by a jointly `C³` family `f` on a compact manifold,
and let `β` be a cutoff around `x` for `f t` and the band `(a, b)`. Then for all parameters
`s₀` and `s₁` close to `t`, on the two sides of `t`, the functions `f s₀` and the splice of `f s₀`
and `f s₁` form a local birth in the support of `β`. Here `s₀ < t < s₁` if the pair of critical
points is born at `t`, and `s₁ < t < s₀` if it dies there; the filters `l₀` and `l₁` record the
sides of `s₀` and `s₁`. The two critical points are
nondegenerate, of indices `k + 1` and `k`, where `k` is the index of `f t` at `x`. -/
theorem IsCriticalPointCutoff.exists_eventually_isLocalBirth
    (hβ : IsCriticalPointCutoff 𝓘(ℝ, E) (f t) x β a b)
    (hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 3 (uncurry f))
    (hx : IsManifoldBirthDeathPoint 𝓘(ℝ, E) (f t) x)
    (htr : IsManifoldTransverseBirthDeath 𝓘(ℝ, E) f t x) :
    ∃ l₀ l₁, (l₀ = 𝓝[<] t ∧ l₁ = 𝓝[>] t ∨ l₀ = 𝓝[>] t ∧ l₁ = 𝓝[<] t) ∧
      ∀ᶠ p : ℝ × ℝ in l₀ ×ˢ l₁,
        ∃ r s : criticalPoints 𝓘(ℝ, E) (cutoffSplice β (f p.1) (f p.2)),
          IsLocalBirth (f p.1) (cutoffSplice β (f p.1) (f p.2)) (tsupport β) a b r s ∧
          IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (cutoffSplice β (f p.1) (f p.2)) r ∧
          IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (cutoffSplice β (f p.1) (f p.2)) s ∧
          manifoldMorseIndex 𝓘(ℝ, E) (cutoffSplice β (f p.1) (f p.2)) r =
            manifoldMorseIndex 𝓘(ℝ, E) (f t) x + 1 ∧
          manifoldMorseIndex 𝓘(ℝ, E) (cutoffSplice β (f p.1) (f p.2)) s =
            manifoldMorseIndex 𝓘(ℝ, E) (f t) x := by
  have : IsManifold 𝓘(ℝ, E) 3 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  obtain ⟨U, hU, hUβ, -, ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩⟩ :=
    ((hx.hasManifoldBirthDeathCriticalPointsOn_singleton_iff (hf _)).2 htr
      ).exists_mem_nhds_criticalPoints_inter_eq_pair (hf _) hx.mem_criticalPoints
      hx.not_isManifoldNondegenerateCriticalPoint
      (eventually_eventually_nhds.2 hβ.eventually_eq_one)
  · exact ⟨_, _, .inl ⟨rfl, rfl⟩, hβ.eventually_isLocalBirth_of_inter_eq (hf.of_le (by norm_num))
      nhdsWithin_le_nhds nhdsWithin_le_nhds hU hUβ h₀ h₁⟩
  · exact ⟨_, _, .inr ⟨rfl, rfl⟩, hβ.eventually_isLocalBirth_of_inter_eq (hf.of_le (by norm_num))
      nhdsWithin_le_nhds nhdsWithin_le_nhds hU hUβ h₀ h₁⟩

/-- **Passing a birth–death point is a local birth or death and a path of Morse functions.** Let `x`
be a birth–death point of `f t` crossed transversally by a smooth family `f` on a compact manifold,
let all other critical points of `f t` be nondegenerate, and let none of them lie at the level of
`x`. Let `V` and `W` be neighbourhoods of `x` and of its value. Then there are a band `[a, b] ⊆ W`
and a cutoff `β` around `x` with support in `V` such that, for all parameters `s₀` and `s₁` close
to `t` on the two sides of `t`, where the pair of critical points exists on the side of `s₁`:

* `f s₀` is a Morse function, and `f s₀` and the splice of `f s₀` and `f s₁` form a local birth in
  the support of `β` of two critical points of indices `k + 1` and `k`, where `k` is the index of
  `f t` at `x`;
* for every `σ` between `s₀` and `s₁` the splice of `f σ` and `f s₁` is a Morse function. For
  `σ = s₀` this is the second function of the local birth, and for `σ = s₁` it is `f s₁`
  (`TauCeti.cutoffSplice_self`). The path is smooth (`TauCeti.contMDiff_uncurry_cutoffSplice`). -/
theorem IsManifoldBirthDeathPoint.exists_isLocalBirth_and_isMorse [T2Space M]
    (hx : IsManifoldBirthDeathPoint 𝓘(ℝ, E) (f t) x)
    (hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (uncurry f))
    (htr : IsManifoldTransverseBirthDeath 𝓘(ℝ, E) f t x)
    (hnd : ∀ y ∈ criticalPoints 𝓘(ℝ, E) (f t), y ≠ x →
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (f t) y)
    (hlevel : ∀ y ∈ criticalPoints 𝓘(ℝ, E) (f t), f t y = f t x → y = x)
    {V : Set M} (hV : V ∈ 𝓝 x) {W : Set ℝ} (hW : W ∈ 𝓝 (f t x)) :
    ∃ β a b, IsCriticalPointCutoff 𝓘(ℝ, E) (f t) x β a b ∧ tsupport β ⊆ V ∧ Icc a b ⊆ W ∧
      ∃ l₀ l₁, (l₀ = 𝓝[<] t ∧ l₁ = 𝓝[>] t ∨ l₀ = 𝓝[>] t ∧ l₁ = 𝓝[<] t) ∧
        ∀ᶠ p : ℝ × ℝ in l₀ ×ˢ l₁, IsMorse 𝓘(ℝ, E) (f p.1) ∧
          (∃ r s : criticalPoints 𝓘(ℝ, E) (cutoffSplice β (f p.1) (f p.2)),
            IsLocalBirth (f p.1) (cutoffSplice β (f p.1) (f p.2)) (tsupport β) a b r s ∧
            manifoldMorseIndex 𝓘(ℝ, E) (cutoffSplice β (f p.1) (f p.2)) r =
              manifoldMorseIndex 𝓘(ℝ, E) (f t) x + 1 ∧
            manifoldMorseIndex 𝓘(ℝ, E) (cutoffSplice β (f p.1) (f p.2)) s =
              manifoldMorseIndex 𝓘(ℝ, E) (f t) x) ∧
          ∀ σ ∈ uIcc p.1 p.2, IsMorse 𝓘(ℝ, E) (cutoffSplice β (f σ) (f p.2)) := by
  have : IsManifold 𝓘(ℝ, E) 3 M := IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have hf3 : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 3 (uncurry f) :=
    hf.of_le (WithTop.coe_le_coe.2 le_top)
  -- The birth–death point is an isolated critical point, so there is a cutoff around it.
  obtain ⟨U, hU, -, hUx, -⟩ := ((hx.hasManifoldBirthDeathCriticalPointsOn_singleton_iff (hf3 _)).2
    htr).exists_mem_nhds_criticalPoints_inter_eq_pair (hf3 _) hx.mem_criticalPoints
      hx.not_isManifoldNondegenerateCriticalPoint univ_mem
  have hft : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 (f t) :=
    (hf.of_le (by simp)).comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨β, a, b, hβ, hβV, hW⟩ := exists_isCriticalPointCutoff hft
    (mem_of_superset hU fun y hyU hy ↦ hUx.subset ⟨hy, hyU⟩) hlevel hV hW
  obtain ⟨l₀, l₁, hl, hB⟩ := hβ.exists_eventually_isLocalBirth hf3 hx htr
  refine ⟨β, a, b, hβ, hβV, hW, l₀, l₁, hl, ?_⟩
  -- All splices with parameters in an interval around `t` are Morse functions.
  obtain ⟨ε, hε, hM⟩ := Metric.eventually_nhds_iff_ball.1
    (hβ.eventually_isMorse_cutoffSplice hf hx htr hnd)
  have hball {s : ℝ} : s ∈ Metric.ball t ε → ∀ {s'}, s' ∈ Metric.ball t ε → s' ≠ t →
      IsMorse 𝓘(ℝ, E) (cutoffSplice β (f s) (f s')) := fun hs s' hs' ht ↦
    hM (s, s') (by rw [← ball_prod_same]; exact ⟨hs, hs'⟩) ht
  have hside : ∀ l, l = 𝓝[<] t ∨ l = 𝓝[>] t → ∀ᶠ s in l, s ∈ Metric.ball t ε ∧ s ≠ t := by
    rintro l (rfl | rfl)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε),
        self_mem_nhdsWithin] with s hs hst using ⟨hs, ne_of_lt hst⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε),
        self_mem_nhdsWithin] with s hs hst using ⟨hs, ne_of_gt hst⟩
  filter_upwards [hB, tendsto_fst.eventually (hside l₀ (by tauto)),
    tendsto_snd.eventually (hside l₁ (by tauto))]
    with p ⟨r, s, hrs, _, _, hr, hs⟩ ⟨hp₀, hp₀t⟩ ⟨hp₁, hp₁t⟩
  refine ⟨by simpa using hball hp₀ hp₀ hp₀t, ⟨r, s, hrs, hr, hs⟩, fun σ hσ ↦ hball ?_ hp₁ hp₁t⟩
  rw [Real.ball_eq_Ioo] at hp₀ hp₁ ⊢
  exact ordConnected_Ioo.uIcc_subset hp₀ hp₁ hσ

end LocalBirth

end TauCeti
