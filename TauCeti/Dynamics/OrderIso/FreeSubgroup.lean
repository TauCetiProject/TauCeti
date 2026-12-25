/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Algebra.Order.Group.End
import TauCeti.GroupTheory.GroupAction.Commutator
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Order.OrdConnectedComponent

/-!
# Free subgroups of groups of order automorphisms with commuting germs

Let `G` be a group of order automorphisms of a conditionally complete linear order `α`, for
instance of the real line. Suppose that any two elements of `G` commute near infinity and near
every common fixed point of `G`. This holds for groups of increasing piecewise linear homeomorphisms
of a compact interval, because near a common fixed point every element is linear on each side.
Brin and Squier proved that such a group contains no nonabelian free group.

The argument produces two commuting elements. Every element `w` of the commutator subgroup is the
identity near infinity and near the common fixed points, so its support has compact closure in the
open set `U` of points moved by `G`, and meets only finitely many of the order-connected components
of `U`. On one such component `J`, some `h ∈ G` moves the support of `w` off itself, so `w` and
`h * w * h⁻¹` commute on `J`. If they do not commute everywhere, their commutator is supported on
fewer components than `w`, and we replace `w` by it.

## Main results

* `TauCeti.exists_commute_conj_of_eventually_comm_of_not_isMulCommutative`: if `G` is not
  commutative, there are `w ∈ ⁅G, G⁆` and `h ∈ G` such that `w` commutes with `h * w * h⁻¹`, and a
  point moved by `w` and fixed by `h * w * h⁻¹`.
* `TauCeti.isMulCommutative_of_isFreeGroup_of_injective_of_eventually_comm`: a free group acting
  faithfully on `α` by order automorphisms, any two of which commute near infinity and near every
  common fixed point of the group, is commutative.

## References

* M. G. Brin and C. C. Squier, *Groups of piecewise linear homeomorphisms of the real line*,
  Invent. Math. 79 (1985), 485–498, Theorem 3.1.
* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256, Corollary 4.9.
-/

public section

open Filter Set Topology
open scoped Interval Pointwise commutatorElement

namespace TauCeti

variable {α : Type*}

section LinearOrder

variable [LinearOrder α]

/-- The points moved by some element of `G`. -/
private def movedSet (G : Subgroup (α ≃o α)) : Set α := (MulAction.fixedPoints G α)ᶜ

private theorem mem_movedSet {G : Subgroup (α ≃o α)} {x : α} :
    x ∈ movedSet G ↔ ∃ h ∈ G, h x ≠ x := by
  simp [movedSet, Subgroup.smul_def]

private theorem notMem_movedSet {G : Subgroup (α ≃o α)} {x : α} :
    x ∉ movedSet G ↔ ∀ h ∈ G, h x = x := by
  simp [mem_movedSet]

variable {G : Subgroup (α ≃o α)}

/-- `G` preserves each order-connected component of the set of points it moves. -/
private theorem apply_mem_ordConnectedComponent {h : α ≃o α} (hh : h ∈ G) {x : α}
    (hx : x ∈ movedSet G) : h x ∈ ordConnectedComponent (movedSet G) x := by
  rw [mem_ordConnectedComponent]
  intro p hp
  by_contra hpU
  have hfix : h p = p := notMem_movedSet.1 hpU h hh
  -- `h` fixes `p`, so `x` and `h x` lie on the same side of `p`.
  rcases lt_trichotomy x p with hxp | rfl | hpx
  · exact notMem_uIcc_of_gt hxp ((h.strictMono hxp).trans_eq hfix) hp
  · exact hpU hx
  · exact notMem_uIcc_of_lt hpx (hfix.symm.trans_lt (h.strictMono hpx)) hp

private theorem apply_mem_ordConnectedComponent_of_mem {h : α ≃o α} (hh : h ∈ G) {x y : α}
    (hy : y ∈ ordConnectedComponent (movedSet G) x) :
    h y ∈ ordConnectedComponent (movedSet G) x :=
  mem_ordConnectedComponent_trans hy
    (apply_mem_ordConnectedComponent hh (ordConnectedComponent_subset hy))

private theorem le_stabilizer_ordConnectedComponent (x : α) :
    G ≤ MulAction.stabilizer (α ≃o α) (ordConnectedComponent (movedSet G) x) :=
  (MulAction.le_stabilizer_iff_smul_le _ G).2 fun _ hh ↦ smul_set_subset_iff.2 fun _ hy ↦ by
    simpa only [RelIso.smul_def] using apply_mem_ordConnectedComponent_of_mem hh hy

end LinearOrder

variable [ConditionallyCompleteLinearOrder α] {G : Subgroup (α ≃o α)}

/-- The orbit of a point `c` moved by `G` is not bounded above by a point of its component. -/
private theorem exists_lt_apply {c d : α}
    (hd : d ∈ ordConnectedComponent (movedSet G) c) : ∃ h ∈ G, d < h c := by
  by_contra! hle
  have hle' : ∀ y ∈ MulAction.orbit G c, y ≤ d := fun y hy ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hy
    simpa only [Subgroup.smul_def, RelIso.smul_def] using hle g g.property
  have hne : (MulAction.orbit G c).Nonempty := MulAction.nonempty_orbit c
  have hbdd : BddAbove (MulAction.orbit G c) := ⟨d, hle'⟩
  -- The supremum of the orbit lies between `c` and `d`, and is fixed by `G`.
  obtain ⟨g, hg, hgs⟩ := mem_movedSet.1 (hd (mem_uIcc.2 (Or.inl
    ⟨le_csSup hbdd (MulAction.mem_orbit_self c), csSup_le hne hle'⟩)))
  have hgo : g '' MulAction.orbit G c = MulAction.orbit G c := by
    simpa only [← Set.image_smul, Subgroup.mk_smul, RelIso.smul_def] using
      MulAction.smul_orbit (⟨g, hg⟩ : G) c
  exact hgs (by rw [g.map_csSup' hne hbdd, hgo])

variable [TopologicalSpace α] [OrderTopology α]

private theorem isOpen_movedSet : IsOpen (movedSet G) := by
  have : ContinuousConstSMul G α := ⟨fun g ↦ (g : α ≃o α).continuous⟩
  exact isClosed_fixedPoints_of_continuousConstSMul.isOpen_compl

/-- If a compact set `K` of points moved by `G` contains the support of `w`, then on each component
that meets `K` some conjugate of `w` has support disjoint from that of `w`. -/
private theorem exists_conj_disjoint {K : Set α} (hK : IsCompact K) (hKU : K ⊆ movedSet G)
    {w : α ≃o α} (hwK : ∀ t, w t ≠ t → t ∈ K) {x : α} (hx : x ∈ K) :
    ∃ h ∈ G, ∀ y ∈ ordConnectedComponent (movedSet G) x,
      w y = y ∨ (h * w * h⁻¹) y = y := by
  have hA := hK.inter_ordConnectedComponent isOpen_movedSet hKU x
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

/-- If any two elements of `G` commute near infinity and near every common fixed point of `G`, then
the closure of the support of an element of the commutator subgroup is compact and contains no
common fixed point of `G`. -/
private theorem isCompact_closure_support_of_mem_commutator
    (hinf : ∀ f ∈ G, ∀ g ∈ G, ∀ᶠ t in cocompact α, f (g t) = g (f t))
    (hfix : ∀ p, (∀ h ∈ G, h p = p) → ∀ f ∈ G, ∀ g ∈ G, ∀ᶠ t in 𝓝 p, f (g t) = g (f t))
    {w : α ≃o α} (hw : w ∈ ⁅G, G⁆) :
    IsCompact (closure {t | w t ≠ t}) ∧ closure {t | w t ≠ t} ⊆ movedSet G := by
  constructor
  · have ht : ∀ f ∈ G, Tendsto (f • ·) (cocompact α) (cocompact α) :=
      fun f _ ↦ f.toHomeomorph.isClosedEmbedding.tendsto_cocompact
    -- Here and below, `f • t` is `f t` by definition, see `RelIso.smul_def`.
    obtain ⟨K, hK, hKw⟩ := mem_cocompact'.1 (eventually_smul_eq_of_mem_commutator ht ht hinf hw)
    exact hK.closure_of_subset fun t ht ↦ hKw ht
  · intro p hp
    by_contra hpU
    have hfixp := notMem_movedSet.1 hpU
    have ht : ∀ f ∈ G, Tendsto (f • ·) (𝓝 p) (𝓝 p) := fun f hf ↦ by
      simpa only [RelIso.smul_def, hfixp f hf] using f.continuous.tendsto p
    exact mem_closure_iff_frequently.1 hp ((eventually_smul_eq_of_mem_commutator ht ht
      (hfix p hfixp) hw).mono fun t ht ↦ not_not.2 ht)

/-- **Brin–Squier.** Let `G` be a group of order automorphisms of a conditionally complete linear
order, any two elements of which commute near infinity and near every common fixed point of `G`. If
`G` is not commutative, then there are `w` in the commutator subgroup and `h ∈ G` such that `w`
commutes with its conjugate `h * w * h⁻¹`, and some point is moved by `w` and fixed by the
conjugate. -/
theorem exists_commute_conj_of_eventually_comm_of_not_isMulCommutative
    (hinf : ∀ f ∈ G, ∀ g ∈ G, ∀ᶠ t in cocompact α, f (g t) = g (f t))
    (hfix : ∀ p, (∀ h ∈ G, h p = p) → ∀ f ∈ G, ∀ g ∈ G, ∀ᶠ t in 𝓝 p, f (g t) = g (f t))
    (hG : ¬ IsMulCommutative G) :
    ∃ w ∈ ⁅G, G⁆, ∃ h ∈ G, Commute w (h * w * h⁻¹) ∧
      ∃ x, w x ≠ x ∧ (h * w * h⁻¹) x = x := by
  have hle : ⁅G, G⁆ ≤ G := G.commutator_le_self
  obtain ⟨w, hw, hw1⟩ : ∃ w ∈ ⁅G, G⁆, w ≠ 1 :=
    (Subgroup.bot_or_exists_ne_one _).resolve_left (mt Subgroup.commutator_self_eq_bot_iff.1 hG)
  clear hG
  -- Induct on the number of components that meet the support of `w`.
  induction hn : (ordConnectedComponent (movedSet G) '' {t | w t ≠ t}).ncard
    using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    obtain ⟨hK, hKU⟩ := isCompact_closure_support_of_mem_commutator hinf hfix hw
    obtain ⟨x, hx⟩ : ∃ x, w x ≠ x := by
      simpa only [RelIso.one_apply] using DFunLike.exists_ne hw1
    obtain ⟨h, hh, hdisj⟩ := exists_conj_disjoint hK hKU
      (fun _ ht ↦ subset_closure ht) (subset_closure hx)
    have hv : h * w * h⁻¹ ∈ G := G.mul_mem (G.mul_mem hh (hle hw)) (G.inv_mem hh)
    by_cases hu : ⁅w, h * w * h⁻¹⁆ = 1
    · exact ⟨w, hw, h, hh, commutatorElement_eq_one_iff_commute.1 hu, x, hx,
        (hdisj x (self_mem_ordConnectedComponent.2 (hKU (subset_closure hx)))).resolve_left hx⟩
    have huG : ⁅w, h * w * h⁻¹⁆ ∈ ⁅G, G⁆ := Subgroup.commutator_mem_commutator (hle hw) hv
    have huU {y : α} (hy : ⁅w, h * w * h⁻¹⁆ y ≠ y) : y ∈ ordConnectedComponent (movedSet G) y :=
      self_mem_ordConnectedComponent.2 (mem_movedSet.2 ⟨_, hle huG, hy⟩)
    -- The commutator is the identity on each component where `w` and its conjugate have disjoint
    -- supports.
    have hone {z : α} (hz : ∀ y ∈ ordConnectedComponent (movedSet G) z,
        w y = y ∨ (h * w * h⁻¹) y = y) {y : α} (hy : y ∈ ordConnectedComponent (movedSet G) z) :
        ⁅w, h * w * h⁻¹⁆ y = y := by
      simpa only [RelIso.smul_def] using commutatorElement_smul_eq_self_of_smul_eq_or_smul_eq
        (le_stabilizer_ordConnectedComponent z (hle hw))
        (le_stabilizer_ordConnectedComponent z hv) (by simpa only [RelIso.smul_def] using hz) hy
    refine ih _ ?_ _ huG hu rfl
    rw [← hn]
    refine ncard_lt_ncard ⟨?_, fun hsub ↦ ?_⟩
      ((hK.finite_image_ordConnectedComponent isOpen_movedSet hKU).subset
        (image_mono subset_closure))
    · -- A component that meets the support of the commutator meets the support of `w`.
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hwz⟩ : ∃ z ∈ ordConnectedComponent (movedSet G) y, w z ≠ z := by
        by_contra! hall
        exact hy (hone (fun z hz ↦ Or.inl (hall z hz)) (huU hy))
      exact ⟨z, hwz, (ordConnectedComponent_eq hz).symm⟩
    · -- The component of `x` meets the support of `w`, but not that of the commutator.
      obtain ⟨y, hy, hyx⟩ := hsub (mem_image_of_mem _ hx)
      exact hy (hone hdisj (hyx ▸ huU hy))

/-- **Brin–Squier.** Let a free group act faithfully on a conditionally complete linear order by
order automorphisms, any two of which commute near infinity and near every common fixed point of
the group. Then the free group is commutative, that is, trivial or infinite cyclic. -/
theorem isMulCommutative_of_isFreeGroup_of_injective_of_eventually_comm {H : Type*} [Group H]
    [IsFreeGroup H] {φ : H →* (α ≃o α)} (hφ : Function.Injective φ)
    (hinf : ∀ a b, ∀ᶠ t in cocompact α, φ a (φ b t) = φ b (φ a t))
    (hfix : ∀ p, (∀ a, φ a p = p) → ∀ a b, ∀ᶠ t in 𝓝 p, φ a (φ b t) = φ b (φ a t)) :
    IsMulCommutative H := by
  rw [(MonoidHom.ofInjective hφ).isMulCommutative]
  by_contra hG
  obtain ⟨w, hw, h, ⟨b, rfl⟩, hcomm, x, hwx, hvx⟩ :=
    exists_commute_conj_of_eventually_comm_of_not_isMulCommutative (G := φ.range)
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
