/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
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

A partial diffeomorphism `Γ` followed by a time map `φ_{s, t}` keeps every point of the source of
`Γ` that `Γ` fixes and at which the field vanishes at all times in its source, and every point of
the target of `Γ` at which the field vanishes at all times in its target. It fixes every point that
`Γ` fixes and at which the field vanishes at all times, and has differential `dφ_{s, t} ∘ dΓ` at
such a point of the source of `Γ`. This is the composite step of the corrected Gray isotopies.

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
* `TauCeti.mfderiv_trans_timeDependentFlowPartialDiffeomorph_apply_of_forall_eq_zero`: at a
  rest point of the field fixed by `Γ`, the differential of `Γ` followed by `φ_{s, t}` is
  `dφ_{s, t} ∘ dΓ`; the companion lemmas place the point in the source and the target of the
  composite and show that it is fixed.
* `TauCeti.exists_eventuallyEq_timeDependentFlowOf_of_forall_eq`: the time maps from a time `s`
  of a family of flows whose trajectories agree once they meet glue to a `C^n` map on
  `J × ⋃ i, W i` whose time maps are injective local diffeomorphisms.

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

/-! ### Following a partial diffeomorphism by a time map at a rest point -/

variable {Γ : PartialDiffeomorph I I M M n} {x : M}

include hn hX in
/-- A point of the source of a partial diffeomorphism `Γ`, fixed by `Γ`, at which `X` vanishes at
all times lies in the source of `Γ` followed by the time map `φ_{s,t}`. -/
theorem mem_trans_timeDependentFlowPartialDiffeomorph_source_of_forall_eq_zero
    (hs : x ∈ Γ.source) (hfix : Γ x = x) (hx : ∀ u, X u x = 0) (s t : ℝ) :
    x ∈ (Γ.trans (timeDependentFlowPartialDiffeomorph hn hX s t)).source := by
  rw [PartialDiffeomorph.trans_source]
  exact ⟨hs, by
    rw [Set.mem_preimage, hfix]; exact mem_timeDependentFlowDomain_of_forall_eq_zero hx s t⟩

include hn hX in
/-- A point of the target of a partial diffeomorphism `Γ` at which `X` vanishes at all times lies
in the target of `Γ` followed by the time map `φ_{s,t}`. -/
theorem mem_trans_timeDependentFlowPartialDiffeomorph_target_of_forall_eq_zero
    (ht : x ∈ Γ.target) (hx : ∀ u, X u x = 0) (s t : ℝ) :
    x ∈ (Γ.trans (timeDependentFlowPartialDiffeomorph hn hX s t)).target := by
  have hsymm : (timeDependentFlowPartialDiffeomorph hn hX s t).symm x = x :=
    (timeDependentFlowPartialDiffeomorph_symm_apply hn hX s t x).trans
      (timeDependentFlowOf_eq_self_of_forall_eq_zero
        (fun _ ↦ (hX.of_le (by exact_mod_cast hn)).contMDiffAt) hx t s)
  rw [PartialDiffeomorph.trans_target]
  exact ⟨mem_timeDependentFlowDomain_of_forall_eq_zero hx t s, by
    rw [Set.mem_preimage, hsymm]; exact ht⟩

include hn hX in
/-- A partial diffeomorphism `Γ` followed by the time map `φ_{s,t}` fixes every point which `Γ`
fixes and at which `X` vanishes at all times. -/
theorem trans_timeDependentFlowPartialDiffeomorph_apply_eq_self_of_forall_eq_zero
    (hfix : Γ x = x) (hx : ∀ u, X u x = 0) (s t : ℝ) :
    Γ.trans (timeDependentFlowPartialDiffeomorph hn hX s t) x = x := by
  rw [PartialDiffeomorph.coe_trans, Function.comp_apply, hfix,
    timeDependentFlowPartialDiffeomorph_apply]
  exact timeDependentFlowOf_eq_self_of_forall_eq_zero
    (fun _ ↦ (hX.of_le (by exact_mod_cast hn)).contMDiffAt) hx s t

include hn hX in
/-- **The chain rule at a fixed rest point.** At a point `x` of the source of a partial
diffeomorphism `Γ`, fixed by `Γ`, at which `X` vanishes at all times, the differential of `Γ`
followed by the time map `φ_{s,t}` is `dφ_{s,t}(x) ∘ dΓ(x)`, an operator on the single tangent
space `T_x M`. -/
theorem mfderiv_trans_timeDependentFlowPartialDiffeomorph_apply_of_forall_eq_zero
    (hs : x ∈ Γ.source) (hfix : Γ x = x) (hx : ∀ u, X u x = 0) (s t : ℝ)
    (v : TangentSpace I x) :
    mfderiv I I (Γ.trans (timeDependentFlowPartialDiffeomorph hn hX s t)) x v =
      mfderiv I I (timeDependentFlowOf X s t) x (mfderiv I I Γ x v) := by
  have hn' : (n : WithTop ℕ∞) ≠ 0 := (zero_lt_one.trans_le (by exact_mod_cast hn)).ne'
  rw [PartialDiffeomorph.mfderiv_trans _ _ hn'
    (mem_trans_timeDependentFlowPartialDiffeomorph_source_of_forall_eq_zero hn hX hs hfix hx s t)]
  -- `dφ_{s,t}` is taken at `Γ x`, which is `x`.
  have h (y : M) (hy : y = x) (w : TangentSpace I y) :
      mfderiv I I (timeDependentFlowPartialDiffeomorph hn hX s t) y w =
        mfderiv I I (timeDependentFlowOf X s t) x w := by
    subst hy
    rw [show ⇑(timeDependentFlowPartialDiffeomorph hn hX s t) = timeDependentFlowOf X s t from
      funext (timeDependentFlowPartialDiffeomorph_apply hn hX s t)]
  exact h _ hfix _

end PartialDiffeomorph

/-! ### Gluing time maps of several flows -/

/-- **Gluing time maps of flows with common trajectories.** Let `X i`, for `i` in an index type
`ι`, be jointly `C^n` time-dependent vector fields, `1 ≤ n`, on a boundaryless manifold modelled on
a complete normed space, let `J` be a set of times containing `s`, and let `W i` be open sets from
which the flow of `X i` from time `s` is defined at all times of `J`. Suppose that a trajectory of
`X i` from `W i` and a trajectory of `X j` from `W j` which meet at one time of `J` agree at all
times of `J`. Then the time maps of these flows glue to a `C^n` map `φ` on `J × ⋃ i, W i` with
`φ_s = id`, whose time maps at the times of `J` are injective local diffeomorphisms there, and
which near each point of `W i` is the time map of the flow of `X i`. -/
theorem exists_eventuallyEq_timeDependentFlowOf_of_forall_eq [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M] {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    {ι : Type*} {X : ι → ℝ → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X i p.1 p.2⟩ : TangentBundle I M)))
    {s : ℝ} {J : Set ℝ} (hs : s ∈ J) {W : ι → Set M} (hWo : ∀ i, IsOpen (W i))
    (hW : ∀ i, ∀ z ∈ W i, ∀ t ∈ J, ((s, t), z) ∈ timeDependentFlowDomain (X i))
    (hagr : ∀ i j, ∀ z ∈ W i, ∀ w ∈ W j, ∀ t₀ ∈ J,
      timeDependentFlowOf (X i) s t₀ z = timeDependentFlowOf (X j) s t₀ w →
      ∀ t ∈ J, timeDependentFlowOf (X i) s t z = timeDependentFlowOf (X j) s t w) :
    ∃ φ : ℝ → M → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I n (Function.uncurry φ) (J ×ˢ ⋃ i, W i) ∧
      (∀ x ∈ ⋃ i, W i, φ s x = x) ∧
      (∀ t ∈ J, IsLocalDiffeomorphOn I I n (φ t) (⋃ i, W i) ∧ Set.InjOn (φ t) (⋃ i, W i)) ∧
      ∀ i, ∀ t ∈ J, ∀ z ∈ W i, φ t =ᶠ[𝓝 z] timeDependentFlowOf (X i) s t := by
  classical
  -- At a point `z` of `⋃ i, W i`, flow along the field of a chosen `i` with `z ∈ W i`.
  set φ : ℝ → M → M := fun t z ↦
    if h : ∃ i, z ∈ W i then timeDependentFlowOf (X h.choose) s t z else z
  have hφ (i : ι) (t : ℝ) (ht : t ∈ J) (z : M) (hz : z ∈ W i) :
      φ t z = timeDependentFlowOf (X i) s t z := by
    have h : ∃ i, z ∈ W i := ⟨i, hz⟩
    simp only [φ, h, ↓reduceDIte]
    exact hagr _ i z h.choose_spec z hz s hs
      (by rw [timeDependentFlowOf_self, timeDependentFlowOf_self]) t ht
  have hφe (i : ι) (t : ℝ) (ht : t ∈ J) (z : M) (hz : z ∈ W i) :
      φ t =ᶠ[𝓝 z] timeDependentFlowOf (X i) s t :=
    Filter.eventually_of_mem ((hWo i).mem_nhds hz) (hφ i t ht)
  refine ⟨φ, contMDiffOn_of_locally_contMDiffOn fun p hp ↦ ?_,
    fun z hz ↦ ?_, fun t ht ↦ ⟨fun z ↦ ?_, ?_⟩, hφe⟩
  · -- Smoothness, from the joint smoothness of the flow of each `X i` on its domain.
    obtain ⟨i, hpW⟩ := Set.mem_iUnion.1 hp.2
    refine ⟨Set.univ ×ˢ W i, isOpen_univ.prod (hWo i), ⟨trivial, hpW⟩, ?_⟩
    have hsm := (contMDiffOn_timeDependentFlowOf hn (hX i)).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (s := (J ×ˢ ⋃ i, W i) ∩ Set.univ ×ˢ W i)
      fun q hq ↦ hW i q.2 hq.2.2 q.1 hq.1.1
    exact hsm.congr fun q hq ↦ hφ i q.1 hq.1.1 q.2 hq.2.2
  · obtain ⟨i, hzW⟩ := Set.mem_iUnion.1 hz
    rw [hφ i s hs z hzW, timeDependentFlowOf_self]
  · -- Local diffeomorphism: near `z`, `φ_t` is a time map of the flow of one field.
    obtain ⟨i, hzW⟩ := Set.mem_iUnion.1 z.property
    exact (isLocalDiffeomorphAt_timeDependentFlowOf hn (hX i) (hW i z hzW t ht))
      |>.congr_of_eventuallyEq (hφe i t ht z hzW)
  · -- Injectivity: two trajectories meeting at time `t` agree at time `s`.
    intro z hz w hw hzw
    obtain ⟨i, hzW⟩ := Set.mem_iUnion.1 hz
    obtain ⟨j, hwW⟩ := Set.mem_iUnion.1 hw
    rw [hφ i t ht z hzW, hφ j t ht w hwW] at hzw
    simpa only [timeDependentFlowOf_self] using hagr i j z hzW w hwW t ht hzw s hs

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
