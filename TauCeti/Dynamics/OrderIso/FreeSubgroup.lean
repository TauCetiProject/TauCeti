/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.Interval.Set.OrdConnectedComponent
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.T5
import TauCeti.Algebra.Order.Group.End

/-!
# Free subgroups of groups of order automorphisms with commuting germs

Let `G` be a group of order automorphisms of a conditionally complete linear order `α`, for
instance of the real line. Suppose that any two elements of `G` commute near infinity and near
every common fixed point of `G`. This holds for groups of piecewise linear homeomorphisms of a
compact interval, because near a common fixed point every element is linear on each side.
Brin and Squier proved that such a group contains no nonabelian free group.

The argument produces two commuting elements. Every element `w` of the commutator subgroup is the
identity near infinity and near the common fixed points, so its support has compact closure in the
open set `U` of points moved by `G`, and meets only finitely many of the order-connected components
of `U`. On one such component `J`, some `h ∈ G` moves the support of `w` off itself, so `w` and
`h * w * h⁻¹` commute on `J`. If they do not commute everywhere, their commutator is supported on
fewer components than `w`, and we replace `w` by it.

## Main results

* `TauCeti.exists_commute_conj_of_not_isMulCommutative`: if `G` is not commutative, there are
  `w ∈ ⁅G, G⁆` and `h ∈ G` such that `w` commutes with `h * w * h⁻¹`, and a point moved by `w` and
  fixed by `h * w * h⁻¹`.
* `TauCeti.isMulCommutative_of_isFreeGroup_of_injective`: a free group acting faithfully on `α` by
  order automorphisms that commute near infinity and near every common fixed point is commutative.

## References

* M. G. Brin and C. C. Squier, *Groups of piecewise linear homeomorphisms of the real line*,
  Invent. Math. 79 (1985), 485–498, Theorem 3.1.
* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256, Corollary 4.9.
-/

public section

open Filter Set Topology
open scoped Interval commutatorElement

namespace TauCeti

variable {α : Type*}

/-- If the elements of `G` preserve the filter `l` and commute along it, then every element of the
commutator subgroup is the identity along `l`. -/
private theorem eventually_apply_eq_of_mem_commutator [Preorder α] {G : Subgroup (α ≃o α)}
    {l : Filter α} (hl : ∀ f ∈ G, Tendsto f l l)
    (hcomm : ∀ f ∈ G, ∀ g ∈ G, ∀ᶠ t in l, f (g t) = g (f t)) {w : α ≃o α} (hw : w ∈ ⁅G, G⁆) :
    ∀ᶠ t in l, w t = t := by
  let N : Subgroup (α ≃o α) :=
    { carrier := {w | ∀ᶠ t in l, w t = t}
      mul_mem' := fun {f g} hf hg ↦ by
        filter_upwards [hf, hg] with t h₁ h₂
        rw [RelIso.mul_apply, h₂, h₁]
      one_mem' := Eventually.of_forall fun _ ↦ rfl
      inv_mem' := fun {f} hf ↦ by
        filter_upwards [hf] with t ht
        exact f.injective (by rw [RelIso.apply_inv_self, ht]) }
  refine (Subgroup.commutator_le.2 fun f hf g hg ↦ ?_ : ⁅G, G⁆ ≤ N) hw
  have ht : Tendsto (fun t ↦ f⁻¹ (g⁻¹ t)) l l :=
    (hl _ (G.inv_mem hf)).comp (hl _ (G.inv_mem hg))
  filter_upwards [ht.eventually (hcomm f hf g hg)] with t h
  simpa [commutatorElement_def] using h

/-- If `w` and `v` preserve `J`, and each point of `J` is fixed by one of them, then their
commutator is the identity on `J`. -/
private theorem commutator_apply_eq [Preorder α] {G : Subgroup (α ≃o α)} {J : Set α}
    (hJ : ∀ h ∈ G, ∀ y ∈ J, h y ∈ J) {w v : α ≃o α} (hw : w ∈ G) (hv : v ∈ G)
    (hwv : ∀ y ∈ J, w y = y ∨ v y = y) {z : α} (hz : z ∈ J) : ⁅w, v⁆ z = z := by
  have key : ∀ y ∈ J, w (v y) = v (w y) := by
    intro y hy
    rcases hwv y hy with h | h
    · rcases hwv (v y) (hJ v hv y hy) with h' | h'
      · rw [h', h]
      · rw [v.injective h', h, v.injective h']
    · rcases hwv (w y) (hJ w hw y hy) with h' | h'
      · rw [h, w.injective h', h]
      · rw [h, h']
  simpa [commutatorElement_def] using
    key _ (hJ _ (G.inv_mem hw) _ (hJ _ (G.inv_mem hv) z hz))

section LinearOrder

variable [LinearOrder α]

/-- The points moved by some element of `G`. -/
private def movedSet (G : Subgroup (α ≃o α)) : Set α := (MulAction.fixedPoints G α)ᶜ

private theorem mem_movedSet {G : Subgroup (α ≃o α)} {x : α} :
    x ∈ movedSet G ↔ ∃ h ∈ G, h x ≠ x := by
  simp [movedSet, Subgroup.smul_def]

variable {G : Subgroup (α ≃o α)}

/-- `G` preserves each order-connected component of the set of points it moves. -/
private theorem apply_mem_ordConnectedComponent {h : α ≃o α} (hh : h ∈ G) {x : α}
    (hx : x ∈ movedSet G) : h x ∈ ordConnectedComponent (movedSet G) x := by
  rw [mem_ordConnectedComponent]
  intro p hp
  by_contra hfix
  have hfix' : h p = p := by
    by_contra hne
    exact hfix (mem_movedSet.2 ⟨h, hh, hne⟩)
  -- A fixed point between `x` and `h x` is equal to `x`.
  have hxp : x = p := by
    rcases le_total x p with hle | hle
    · have h₁ : h x ≤ p := (h.monotone hle).trans_eq hfix'
      rcases mem_uIcc.1 hp with hp | hp
      · exact h.injective ((h₁.antisymm hp.2).trans hfix'.symm)
      · exact hle.antisymm hp.2
    · have h₁ : p ≤ h x := hfix'.symm.trans_le (h.monotone hle)
      rcases mem_uIcc.1 hp with hp | hp
      · exact hp.1.antisymm hle
      · exact h.injective ((hp.1.antisymm h₁).trans hfix'.symm)
  exact hfix (hxp ▸ hx)

private theorem apply_mem_ordConnectedComponent_of_mem {h : α ≃o α} (hh : h ∈ G) {x y : α}
    (hy : y ∈ ordConnectedComponent (movedSet G) x) :
    h y ∈ ordConnectedComponent (movedSet G) x :=
  mem_ordConnectedComponent_trans hy
    (apply_mem_ordConnectedComponent hh (ordConnectedComponent_subset hy))

end LinearOrder

variable [ConditionallyCompleteLinearOrder α] {G : Subgroup (α ≃o α)}

/-- The orbit of a point `c` moved by `G` is not bounded above by a point of its component. -/
private theorem exists_lt_apply {c d : α}
    (hd : d ∈ ordConnectedComponent (movedSet G) c) : ∃ h ∈ G, d < h c := by
  by_contra! hle
  set S : Set α := (fun h : α ≃o α ↦ h c) '' G with hS
  have hne : S.Nonempty := ⟨c, 1, G.one_mem, rfl⟩
  have hbdd : BddAbove S := ⟨d, forall_mem_image.2 hle⟩
  -- The supremum of the orbit is fixed by `G`, and lies between `c` and `d`.
  have hfix : ∀ g ∈ G, g (sSup S) = sSup S := by
    intro g hg
    rw [g.map_csSup' hne hbdd]
    congr 1
    ext y
    simp only [hS, mem_image, SetLike.mem_coe, exists_exists_and_eq_and]
    exact ⟨fun ⟨h, hh, e⟩ ↦ ⟨g * h, G.mul_mem hg hh, e⟩,
      fun ⟨h, hh, e⟩ ↦ ⟨g⁻¹ * h, G.mul_mem (G.inv_mem hg) hh, by simpa using e⟩⟩
  obtain ⟨g, hg, hne'⟩ := mem_movedSet.1 (hd (mem_uIcc.2 (Or.inl
    ⟨le_csSup hbdd ⟨1, G.one_mem, rfl⟩, csSup_le hne (forall_mem_image.2 hle)⟩)))
  exact hne' (hfix g hg)

variable [TopologicalSpace α] [OrderTopology α]

private theorem isOpen_movedSet : IsOpen (movedSet G) := by
  have : movedSet G = ⋃ h ∈ G, {x | h x ≠ x} := by
    ext x
    simp [mem_movedSet]
  rw [this]
  exact isOpen_biUnion fun h _ ↦ isOpen_ne_fun h.continuous continuous_id

private theorem isOpen_ordConnectedComponent_movedSet (x : α) :
    IsOpen (ordConnectedComponent (movedSet G) x) := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  rw [ordConnectedComponent_eq hy]
  exact ordConnectedComponent_mem_nhds.2
    (isOpen_movedSet.mem_nhds (ordConnectedComponent_subset hy))

/-- A compact set of points moved by `G` meets finitely many components. -/
private theorem finite_image_ordConnectedComponent {K : Set α} (hK : IsCompact K)
    (hKU : K ⊆ movedSet G) : (ordConnectedComponent (movedSet G) '' K).Finite := by
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (ordConnectedComponent (movedSet G)) fun x hx ↦
    ordConnectedComponent_mem_nhds.2 (isOpen_movedSet.mem_nhds (hKU hx))
  refine (t.finite_toSet.image (ordConnectedComponent (movedSet G))).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
  exact ⟨x, hx, ordConnectedComponent_eq hxy⟩

/-- A compact set of points moved by `G` meets each component in a compact set. -/
private theorem isCompact_inter_ordConnectedComponent {K : Set α} (hK : IsCompact K)
    (hKU : K ⊆ movedSet G) (x : α) :
    IsCompact (K ∩ ordConnectedComponent (movedSet G) x) := by
  have h : K ∩ ordConnectedComponent (movedSet G) x =
      K \ ⋃ y ∈ K \ ordConnectedComponent (movedSet G) x,
        ordConnectedComponent (movedSet G) y := by
    ext z
    refine ⟨fun ⟨hz, hzx⟩ ↦ ⟨hz, fun hz' ↦ ?_⟩, fun ⟨hz, hz'⟩ ↦ ⟨hz, ?_⟩⟩
    · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz'
      exact hy.2 (mem_ordConnectedComponent_trans hzx (mem_ordConnectedComponent_comm.1 hzy))
    · by_contra hzx
      exact hz' (mem_iUnion₂.2 ⟨z, ⟨hz, hzx⟩, self_mem_ordConnectedComponent.2 (hKU hz)⟩)
  rw [h]
  exact hK.diff (isOpen_biUnion fun y _ ↦ isOpen_ordConnectedComponent_movedSet y)

/-- If a compact set `K` of points moved by `G` contains the support of `w`, then on each component
that meets `K` some conjugate of `w` has support disjoint from that of `w`. -/
private theorem exists_conj_disjoint {K : Set α} (hK : IsCompact K) (hKU : K ⊆ movedSet G)
    {w : α ≃o α} (hwK : ∀ t, w t ≠ t → t ∈ K) {x : α} (hx : x ∈ K) :
    ∃ h ∈ G, ∀ y ∈ ordConnectedComponent (movedSet G) x,
      w y = y ∨ (h * w * h⁻¹) y = y := by
  have hA := isCompact_inter_ordConnectedComponent hK hKU x
  have hne : (K ∩ ordConnectedComponent (movedSet G) x).Nonempty :=
    ⟨x, hx, self_mem_ordConnectedComponent.2 (hKU hx)⟩
  obtain ⟨c, hc, hcle⟩ := hA.exists_isLeast hne
  obtain ⟨d, hd, hled⟩ := hA.exists_isGreatest hne
  obtain ⟨h, hh, hlt⟩ := exists_lt_apply
    (mem_ordConnectedComponent_trans (mem_ordConnectedComponent_comm.1 hc.2) hd.2)
  refine ⟨h, hh, fun y hy ↦ ?_⟩
  by_contra! hy'
  have h₁ : y ≤ d := hled ⟨hwK y hy'.1, hy⟩
  have h₂ : c ≤ h⁻¹ y := by
    refine hcle ⟨hwK _ fun e ↦ hy'.2 ?_,
      apply_mem_ordConnectedComponent_of_mem (G.inv_mem hh) hy⟩
    rw [RelIso.mul_apply, RelIso.mul_apply, e, RelIso.apply_inv_self]
  have h₃ : h c ≤ y := by simpa using h.monotone h₂
  exact (hlt.trans_le (h₃.trans h₁)).false

/-- The closure of the support of an element of the commutator subgroup is compact, and contains no
common fixed point. -/
private theorem isCompact_closure_support_of_mem_commutator
    (hinf : ∀ f ∈ G, ∀ g ∈ G, ∀ᶠ t in cocompact α, f (g t) = g (f t))
    (hfix : ∀ p, (∀ h ∈ G, h p = p) → ∀ f ∈ G, ∀ g ∈ G, ∀ᶠ t in 𝓝 p, f (g t) = g (f t))
    {w : α ≃o α} (hw : w ∈ ⁅G, G⁆) :
    IsCompact (closure {t | w t ≠ t}) ∧ closure {t | w t ≠ t} ⊆ movedSet G := by
  constructor
  · obtain ⟨K, hK, hKw⟩ := mem_cocompact.1 (eventually_apply_eq_of_mem_commutator
      (fun f _ ↦ f.toHomeomorph.isClosedEmbedding.tendsto_cocompact) hinf hw)
    refine hK.closure_of_subset fun t ht ↦ ?_
    by_contra htK
    exact ht (hKw htK)
  · intro p hp
    by_contra hpU
    have hp' : ∀ h ∈ G, h p = p := fun h hh ↦ by
      by_contra hne
      exact hpU (mem_movedSet.2 ⟨h, hh, hne⟩)
    refine mem_closure_iff_frequently.1 hp ((eventually_apply_eq_of_mem_commutator
      (fun f hf ↦ ?_) (hfix p hp') hw).mono fun t ht ↦ not_not.2 ht)
    simpa only [hp' f hf] using f.continuous.tendsto p

/-- **Brin–Squier.** Let `G` be a group of order automorphisms of a conditionally complete linear
order, any two elements of which commute near infinity and near every common fixed point of `G`. If
`G` is not commutative, then there are `w` in the commutator subgroup and `h ∈ G` such that `w`
commutes with its conjugate `h * w * h⁻¹`, and some point is moved by `w` and fixed by the
conjugate. -/
theorem exists_commute_conj_of_not_isMulCommutative
    (hinf : ∀ f ∈ G, ∀ g ∈ G, ∀ᶠ t in cocompact α, f (g t) = g (f t))
    (hfix : ∀ p, (∀ h ∈ G, h p = p) → ∀ f ∈ G, ∀ g ∈ G, ∀ᶠ t in 𝓝 p, f (g t) = g (f t))
    (hG : ¬ IsMulCommutative G) :
    ∃ w ∈ ⁅G, G⁆, ∃ h ∈ G, Commute w (h * w * h⁻¹) ∧
      ∃ x, w x ≠ x ∧ (h * w * h⁻¹) x = x := by
  have hle : ⁅G, G⁆ ≤ G := G.commutator_le_self
  obtain ⟨w, hw, hw1⟩ : ∃ w ∈ ⁅G, G⁆, w ≠ 1 := by
    by_contra! h
    exact hG (Subgroup.le_centralizer_iff_isMulCommutative.1
      (Subgroup.commutator_eq_bot_iff_le_centralizer.1 ((Subgroup.eq_bot_iff_forall _).2 h)))
  clear hG
  -- Induct on the number of components that meet the support of `w`.
  induction hn : (ordConnectedComponent (movedSet G) '' {t | w t ≠ t}).ncard
    using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    obtain ⟨hK, hKU⟩ := isCompact_closure_support_of_mem_commutator hinf hfix hw
    obtain ⟨x, hx⟩ : ∃ x, w x ≠ x := by
      by_contra! h
      exact hw1 (OrderIso.ext (funext h))
    obtain ⟨h, hh, hdisj⟩ := exists_conj_disjoint hK hKU
      (fun _ ht ↦ subset_closure ht) (subset_closure hx)
    have hxU := self_mem_ordConnectedComponent.2 (hKU (subset_closure hx))
    have hv : h * w * h⁻¹ ∈ G := G.mul_mem (G.mul_mem hh (hle hw)) (G.inv_mem hh)
    by_cases hu : ⁅w, h * w * h⁻¹⁆ = 1
    · exact ⟨w, hw, h, hh, commutatorElement_eq_one_iff_commute.1 hu, x, hx,
        (hdisj x hxU).resolve_left hx⟩
    have huG : ⁅w, h * w * h⁻¹⁆ ∈ ⁅G, G⁆ := Subgroup.commutator_mem_commutator (hle hw) hv
    refine ih _ ?_ _ huG hu rfl
    rw [← hn]
    refine ncard_lt_ncard ⟨?_, fun hsub ↦ ?_⟩
      ((finite_image_ordConnectedComponent hK hKU).subset (image_mono subset_closure))
    · -- The commutator is the identity on the components that do not meet the support of `w`.
      rintro _ ⟨y, hy, rfl⟩
      have hyU := (isCompact_closure_support_of_mem_commutator hinf hfix huG).2 (subset_closure hy)
      obtain ⟨z, hz, hwz⟩ : ∃ z ∈ ordConnectedComponent (movedSet G) y, w z ≠ z := by
        by_contra! hall
        exact hy (commutator_apply_eq
          (fun _ hg _ ↦ apply_mem_ordConnectedComponent_of_mem hg) (hle hw) hv
          (fun z hz ↦ Or.inl (hall z hz)) (self_mem_ordConnectedComponent.2 hyU))
      exact ⟨z, hwz, (ordConnectedComponent_eq hz).symm⟩
    · -- It is also the identity on the component of `x`.
      obtain ⟨y, hy, hyx⟩ := hsub (mem_image_of_mem _ hx)
      have hyU := (isCompact_closure_support_of_mem_commutator hinf hfix huG).2 (subset_closure hy)
      exact hy (commutator_apply_eq
        (fun _ hg _ ↦ apply_mem_ordConnectedComponent_of_mem hg) (hle hw) hv hdisj
        (hyx ▸ self_mem_ordConnectedComponent.2 hyU))

/-- **Brin–Squier.** Let a free group act faithfully on a conditionally complete linear order by
order automorphisms, any two of which commute near infinity and near every common fixed point. Then
the free group is commutative, that is, trivial or infinite cyclic. -/
theorem isMulCommutative_of_isFreeGroup_of_injective {H : Type*} [Group H] [IsFreeGroup H]
    {φ : H →* (α ≃o α)} (hφ : Function.Injective φ)
    (hinf : ∀ a b, ∀ᶠ t in cocompact α, φ a (φ b t) = φ b (φ a t))
    (hfix : ∀ p, (∀ a, φ a p = p) → ∀ a b, ∀ᶠ t in 𝓝 p, φ a (φ b t) = φ b (φ a t)) :
    IsMulCommutative H := by
  rw [(MonoidHom.ofInjective hφ).isMulCommutative]
  by_contra hG
  obtain ⟨w, hw, h, ⟨b, rfl⟩, hcomm, x, hwx, hvx⟩ :=
    exists_commute_conj_of_not_isMulCommutative (G := φ.range)
      (by simpa [MonoidHom.mem_range] using hinf)
      (by simpa [MonoidHom.mem_range] using hfix) hG
  obtain ⟨a, rfl⟩ : w ∈ φ.range := φ.range.commutator_le_self hw
  -- Commuting elements of a free group are powers of one element `c`.
  have hcomm' : Commute a (b * a * b⁻¹) := hφ (by simpa using hcomm.eq)
  obtain ⟨c, n, m, hn, hm⟩ := IsFreeGroup.commute_iff_exists_zpow.1 hcomm'
  have hm0 : m ≠ 0 := by
    rintro rfl
    have ha : a = 1 := by simpa using hm
    simp [ha] at hwx
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [hn] at hwx
  -- A point fixed by one of two nonzero powers of `φ c` is fixed by the other.
  have hvx' : (φ c ^ m) x = x := by simpa [← map_zpow, ← hm] using hvx
  refine hwx ?_
  rw [hn, map_zpow, OrderIso.zpow_apply_eq_self_iff _ hn0]
  exact (OrderIso.zpow_apply_eq_self_iff _ hm0).1 hvx'

end TauCeti
