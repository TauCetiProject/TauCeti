/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Time maps of time-dependent flows as partial and local diffeomorphisms

For a jointly `C^n` time-dependent vector field `X`, `1 ≤ n`, on a boundaryless manifold modelled
on a complete normed space, the time map `φ_{s, t} = TauCeti.timeDependentFlowOf X s t` is a `C^n`
partial diffeomorphism (`TauCeti.timeDependentFlowPartialDiffeomorph`) from the open set of points
where the flow from `s` to `t` is defined onto the open set where the flow from `t` back to `s` is
defined, with inverse `φ_{t, s}`. No completeness of `X` is needed.

Consequently, every time map of a time-dependent flow
(`TauCeti.isLocalDiffeomorphAt_timeDependentFlowOf`) and every time map of an autonomous flow
(`TauCeti.isLocalDiffeomorphAt_flowOf`) is a `C^n` local diffeomorphism wherever it is defined,
and the differential `dφ_{s, t}` is injective wherever the flow is defined
(`TauCeti.injective_mfderiv_timeDependentFlowOf`).

## Main definitions

* `TauCeti.timeDependentFlowPartialDiffeomorph`: the time map from `s` to `t` as a partial
  diffeomorphism between the open sets on which it and its inverse are defined.

## Main results

* `TauCeti.isLocalDiffeomorphAt_timeDependentFlowOf`: the time map of a `C^n` time-dependent flow
  is a local diffeomorphism wherever it is defined.
* `TauCeti.isLocalDiffeomorphAt_flowOf`: the time-`t` map of the maximal flow of a `C^n` autonomous
  field, complete or not, is a local diffeomorphism wherever it is defined.
* `TauCeti.injective_mfderiv_timeDependentFlowOf`: the derivative of the time map is injective
  wherever the flow is defined, with no completeness assumption on the field.
* `TauCeti.exists_eventuallyEq_timeDependentFlowOf_of_forall_eq`: the time maps from time `0` of
  a family of flows whose trajectories agree once they meet glue to a `C^n` map on
  `[0, 1] × ⋃ W x₀` whose time maps are injective local diffeomorphisms.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 9.48
  (the fundamental theorem on time-dependent flows).
-/

public section

noncomputable section

open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {X : ℝ → (x : M) → TangentSpace I x}

/-! ### Time maps as partial diffeomorphisms -/

section PartialDiffeomorph

variable [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
  {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))

/-- The time map from `s` to `t` of the time-dependent flow of a jointly `C^n` field, `1 ≤ n`, on a
boundaryless manifold modelled on a complete normed space, as a `C^n` partial diffeomorphism of
`M`. Its source is
the open set of points from which the flow is defined from time `s` up to time `t`, its target is
the open set of points from which it is defined from time `t` back to time `s`, and its inverse is
the time map from `t` to `s`. No completeness of the field is needed. -/
def timeDependentFlowPartialDiffeomorph (s t : ℝ) : PartialDiffeomorph I I M M n :=
  have hX₁ := hX.of_le (m := 1) (by exact_mod_cast hn)
  { toFun := timeDependentFlowOf X s t
    invFun := timeDependentFlowOf X t s
    source := {x | ((s, t), x) ∈ timeDependentFlowDomain X}
    target := {x | ((t, s), x) ∈ timeDependentFlowDomain X}
    map_source' _ hx := (timeDependentFlowOf_symm_of_mem hX₁ hx).1
    map_target' _ hx := (timeDependentFlowOf_symm_of_mem hX₁ hx).1
    left_inv' _ hx := (timeDependentFlowOf_symm_of_mem hX₁ hx).2
    right_inv' _ hx := (timeDependentFlowOf_symm_of_mem hX₁ hx).2
    open_source := (isOpen_timeDependentFlowDomain hX₁).preimage (by fun_prop)
    open_target := (isOpen_timeDependentFlowDomain hX₁).preimage (by fun_prop)
    contMDiffOn_toFun := (contMDiffOn_timeDependentFlowOf hn hX).comp
      ((contMDiff_const (c := (s, t))).prodMk contMDiff_id).contMDiffOn fun _ hx ↦ hx
    contMDiffOn_invFun := (contMDiffOn_timeDependentFlowOf hn hX).comp
      ((contMDiff_const (c := (t, s))).prodMk contMDiff_id).contMDiffOn fun _ hx ↦ hx }

/-- The partial diffeomorphism `timeDependentFlowPartialDiffeomorph` is the time-dependent flow. -/
@[simp]
theorem timeDependentFlowPartialDiffeomorph_apply (s t : ℝ) (x : M) :
    timeDependentFlowPartialDiffeomorph hn hX s t x = timeDependentFlowOf X s t x :=
  (rfl)

/-- The inverse of `timeDependentFlowPartialDiffeomorph` from `s` to `t` is the time-dependent
flow from `t` to `s`. -/
@[simp]
theorem timeDependentFlowPartialDiffeomorph_symm_apply (s t : ℝ) (x : M) :
    (timeDependentFlowPartialDiffeomorph hn hX s t).toPartialEquiv.symm x =
      timeDependentFlowOf X t s x :=
  (rfl)

/-- A point lies in the source of the time map from `s` to `t` exactly when the flow from `(s, x)`
is defined up to time `t`. -/
@[simp]
theorem mem_timeDependentFlowPartialDiffeomorph_source_iff {s t : ℝ} {x : M} :
    x ∈ (timeDependentFlowPartialDiffeomorph hn hX s t).source ↔
      ((s, t), x) ∈ timeDependentFlowDomain X :=
  (Iff.rfl)

/-- A point lies in the target of the time map from `s` to `t` exactly when the flow from `(t, x)`
is defined back to time `s`. -/
@[simp]
theorem mem_timeDependentFlowPartialDiffeomorph_target_iff {s t : ℝ} {x : M} :
    x ∈ (timeDependentFlowPartialDiffeomorph hn hX s t).target ↔
      ((t, s), x) ∈ timeDependentFlowDomain X :=
  (Iff.rfl)

include hn hX in
/-- **The time maps are local diffeomorphisms.** The time map `φ_{s,t}` of the flow of a jointly
`C^n` field, `1 ≤ n`, on a boundaryless manifold modelled on a complete normed space, is a `C^n`
local diffeomorphism at every point from which the flow is defined up to time `t`; its local
inverse is the time map from `t` back to `s`. No completeness of the field is needed. -/
theorem isLocalDiffeomorphAt_timeDependentFlowOf {s t : ℝ} {x : M}
    (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    IsLocalDiffeomorphAt I I n (timeDependentFlowOf X s t) x := by
  have hΦ := (timeDependentFlowPartialDiffeomorph hn hX s t).isLocalDiffeomorphAt I I _
    ((mem_timeDependentFlowPartialDiffeomorph_source_iff hn hX).2 h)
  rwa [show ⇑(timeDependentFlowPartialDiffeomorph hn hX s t).toPartialEquiv =
      timeDependentFlowOf X s t from
        funext (timeDependentFlowPartialDiffeomorph_apply hn hX s t)] at hΦ

include hn in
/-- **The time maps of a flow are local diffeomorphisms.** For a `C^n` vector field `v`, `1 ≤ n`,
the time-`t` map of its maximal flow is a `C^n` local diffeomorphism at every point whose
trajectory is defined at time `t`. No completeness of `v` is needed. -/
theorem isLocalDiffeomorphAt_flowOf {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain v) : IsLocalDiffeomorphAt I I n (flowOf v t) x := by
  have hv1 := hv.of_le (m := 1) (by exact_mod_cast hn)
  exact (isLocalDiffeomorphAt_timeDependentFlowOf hn (X := fun _ ↦ v) (hv.comp contMDiff_snd)
    (timeDependentFlowOf_const_eq_flowOf_of_mem hv1 (s := 0) (by simpa using hx)).1
    ).congr_of_eventuallyEq
    (eventually_flowOf_eventuallyEq_timeDependentFlowOf_of_mem hv1 hx).self_of_nhds

end PartialDiffeomorph

/-! ### Gluing time maps of several flows -/

/-- **Gluing time maps of flows with common trajectories.** Let `X x₀`, for `x₀` in a set `K`, be
jointly `C^n` time-dependent vector fields, `1 ≤ n`, on a boundaryless manifold modelled on a
complete normed space, and let `W x₀` be open sets from which the flow of `X x₀` from time `0` is
defined at all times of `[0, 1]`. Suppose that a trajectory of `X x₀` from `W x₀` and a
trajectory of `X y₀` from `W y₀` which meet at one time of `[0, 1]` agree at all times of `[0, 1]`.
Then the time maps of these flows glue to a `C^n` map `φ` on `[0, 1] × ⋃_{x₀ ∈ K} W x₀` with
`φ_0 = id`, whose time maps are injective local diffeomorphisms there, and which near each point of
`W x₀` is the time map of the flow of `X x₀`. -/
theorem exists_eventuallyEq_timeDependentFlowOf_of_forall_eq [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M] {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    {K : Set M} {X : M → ℝ → (x : M) → TangentSpace I x}
    (hX : ∀ x₀, ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X x₀ p.1 p.2⟩ : TangentBundle I M)))
    {W : M → Set M} (hWo : ∀ x₀, IsOpen (W x₀))
    (hW : ∀ x₀, ∀ z ∈ W x₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((0, t), z) ∈ timeDependentFlowDomain (X x₀))
    (hagr : ∀ x₀ ∈ K, ∀ y₀ ∈ K, ∀ z ∈ W x₀, ∀ w ∈ W y₀, ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
      timeDependentFlowOf (X x₀) 0 t₀ z = timeDependentFlowOf (X y₀) 0 t₀ w →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        timeDependentFlowOf (X x₀) 0 t z = timeDependentFlowOf (X y₀) 0 t w) :
    ∃ φ : ℝ → M → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I n (Function.uncurry φ)
        (Set.Icc 0 1 ×ˢ ⋃ x₀ ∈ K, W x₀) ∧
      (∀ x ∈ ⋃ x₀ ∈ K, W x₀, φ 0 x = x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsLocalDiffeomorphOn I I n (φ t) (⋃ x₀ ∈ K, W x₀) ∧
        Set.InjOn (φ t) (⋃ x₀ ∈ K, W x₀)) ∧
      ∀ x₀ ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ W x₀,
        φ t =ᶠ[𝓝 z] timeDependentFlowOf (X x₀) 0 t := by
  classical
  -- At a point `z` of `⋃_{x₀ ∈ K} W x₀`, flow along the field of a chosen `x₀` with `z ∈ W x₀`.
  set c : M → M := fun z ↦ if h : ∃ x₀ ∈ K, z ∈ W x₀ then h.choose else z
  have hc (z : M) (hz : z ∈ ⋃ x₀ ∈ K, W x₀) : c z ∈ K ∧ z ∈ W (c z) := by
    have h : ∃ x₀ ∈ K, z ∈ W x₀ := by simpa using hz
    have hcz : c z = h.choose := by simp only [c, h, ↓reduceDIte]
    rw [hcz]
    exact h.choose_spec
  set φ : ℝ → M → M := fun t z ↦ timeDependentFlowOf (X (c z)) 0 t z
  have hφ (x₀ : M) (hx₀ : x₀ ∈ K) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : M) (hz : z ∈ W x₀) :
      φ t z = timeDependentFlowOf (X x₀) 0 t z :=
    hagr _ (hc z (Set.mem_biUnion hx₀ hz)).1 x₀ hx₀ z (hc z (Set.mem_biUnion hx₀ hz)).2 z hz 0
      ⟨le_rfl, zero_le_one⟩ (by rw [timeDependentFlowOf_self, timeDependentFlowOf_self]) t ht
  have hφe (x₀ : M) (hx₀ : x₀ ∈ K) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : M)
      (hz : z ∈ W x₀) : φ t =ᶠ[𝓝 z] timeDependentFlowOf (X x₀) 0 t :=
    Filter.eventually_of_mem ((hWo x₀).mem_nhds hz) (hφ x₀ hx₀ t ht)
  refine ⟨φ, contMDiffOn_of_locally_contMDiffOn fun p hp ↦ ?_,
    fun z _ ↦ timeDependentFlowOf_self _ 0 z, fun t ht ↦ ⟨fun z ↦ ?_, ?_⟩, hφe⟩
  · -- Smoothness, from the joint smoothness of the flow of each `X x₀` on its domain.
    obtain ⟨x₀, hx₀, hpW⟩ := Set.mem_iUnion₂.1 hp.2
    refine ⟨Set.univ ×ˢ W x₀, isOpen_univ.prod (hWo x₀), ⟨trivial, hpW⟩, ?_⟩
    have hs := (contMDiffOn_timeDependentFlowOf hn (hX x₀)).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (s := (Set.Icc 0 1 ×ˢ ⋃ x₀ ∈ K, W x₀) ∩ Set.univ ×ˢ W x₀)
      fun q hq ↦ hW x₀ q.2 hq.2.2 q.1 hq.1.1
    exact hs.congr fun q hq ↦ hφ x₀ hx₀ q.1 hq.1.1 q.2 hq.2.2
  · -- Local diffeomorphism: near `z`, `φ_t` is a time map of the flow of one field.
    obtain ⟨x₀, hx₀, hzW⟩ := Set.mem_iUnion₂.1 z.property
    exact (isLocalDiffeomorphAt_timeDependentFlowOf hn (hX x₀) (hW x₀ z hzW t ht))
      |>.congr_of_eventuallyEq (hφe x₀ hx₀ t ht z hzW)
  · -- Injectivity: two trajectories meeting at time `t` agree at time `0`.
    intro z hz w hw hzw
    obtain ⟨x₀, hx₀, hzW⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨y₀, hy₀, hwW⟩ := Set.mem_iUnion₂.1 hw
    rw [hφ x₀ hx₀ t ht z hzW, hφ y₀ hy₀ t ht w hwW] at hzw
    simpa only [timeDependentFlowOf_self] using
      hagr x₀ hx₀ y₀ hy₀ z hzW w hwW t ht hzw 0 ⟨le_rfl, zero_le_one⟩

/-- **The derivative of the flow is injective.** Wherever the time-dependent flow from `s` to `t`
is defined at `x`, flowing back from `t` to `s` is a left inverse near `x`, so `dφ_{s, t}` is
injective at `x`. No completeness of the field is needed. -/
theorem injective_mfderiv_timeDependentFlowOf [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M] [CompleteSpace E]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {s t : ℝ} {x : M} (h : ((s, t), x) ∈ timeDependentFlowDomain X) :
    Function.Injective (mfderiv I I (timeDependentFlowOf X s t) x) :=
  ((timeDependentFlowPartialDiffeomorph le_rfl hX s t).isInvertible_mfderiv one_ne_zero h).injective

end TauCeti
