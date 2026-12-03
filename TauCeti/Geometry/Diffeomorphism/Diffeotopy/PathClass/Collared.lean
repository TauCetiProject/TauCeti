/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass

/-!
# Path classes of collared diffeotopies

Native diffeotopies carry no collar data. A diffeotopy is *collared*
(`TauCeti.Diffeotopy.IsCollared`) when it is stationary near both time ends, and the collared
diffeotopies form a subgroup for the pointwise product (`TauCeti.Diffeotopy.collaredSubgroup`).
This file builds the group of path classes of collared diffeotopies through a subgroup `S` of
self-diffeomorphisms, modulo homotopies through `S` that are themselves stationary near both time
ends, and shows that it is the group of path classes `TauCeti.Diffeotopy.PathClass S` built from
all diffeotopies.

A homotopy `G : (M × [0, 1]) × [0, 1] → M` of diffeotopies is **collared**
(`TauCeti.Diffeotopy.IsCollaredHomotopy`) when it is stationary in time near both time ends,
uniformly in the homotopy parameter: `G ((x, t), s) = G ((x, 0), s)` for all `t` near `0` and
`G ((x, t), s) = G ((x, 1), s)` for all `t` near `1`. Two diffeotopies are **collared homotopic
through `S`** (`TauCeti.Diffeotopy.CollaredHomotopicWith S`) when a collared homotopy fixing both
time ends, all of whose intermediate maps lie in `S`, joins them. Both ends of such a homotopy are
collared diffeotopies through `S`.

**Collar-fixed relative smoothing.** Two collared diffeotopies through `S` which are homotopic
through `S` are collared homotopic through `S`
(`TauCeti.Diffeotopy.HomotopicWith.collaredHomotopicWith`). Reparametrize a homotopy `G` from
`Φ` to `Ψ` in time by a smooth map `ρ` of the interval which is `0` near `0` and `1` near `1`: the
homotopy `((x, t), s) ↦ G ((x, ρ t), s)` from `Φ.reparam ρ` to `Ψ.reparam ρ` is collared. The
straight-line homotopy `((x, t), s) ↦ φ_{(1 - s) t + s ρ t} x` from `Φ` to `Φ.reparam ρ` is collared
as well, because `Φ` is collared and the times `(1 - s) t + s ρ t` tend to `0` as `t → 0`,
uniformly in `s`, by compactness of the homotopy interval; likewise near `1` and for `Ψ`.

So collared homotopy through `S` is a congruence on the subgroup of collared diffeotopies through
`S` (`TauCeti.Diffeotopy.collaredHomotopicWithCon`), whose quotient is the **group of collared
path classes** (`TauCeti.Diffeotopy.CollaredPathClass S`). Sending a collared class to the path
class of the same diffeotopy is an isomorphism of groups
(`TauCeti.Diffeotopy.CollaredPathClass.toPathClassEquiv`): it is injective by the relative
smoothing, and surjective because every path class has a collared representative
(`TauCeti.Diffeotopy.PathClass.exists_isCollared_mk_eq`). Hence the constructions on path classes,
such as the flux homomorphism on the path classes of a symplectic form, may be computed on
collared representatives and collared homotopies.

## Main definitions

* `TauCeti.Diffeotopy.collaredSubgroup`: the subgroup of collared diffeotopies.
* `TauCeti.Diffeotopy.IsCollaredHomotopy`: a homotopy stationary near both time ends.
* `TauCeti.Diffeotopy.CollaredHomotopicWith S`: collared homotopy through `S`.
* `TauCeti.Diffeotopy.CollaredPathClass S`: the group of collared path classes through `S`.
* `TauCeti.Diffeotopy.CollaredPathClass.toPathClassEquiv`: its isomorphism with the group of path
  classes through `S`.

## Main results

* `TauCeti.Diffeotopy.IsCollared.isCollaredHomotopy_reparam`,
  `TauCeti.Diffeotopy.reparam_collaredHomotopicWith`: a collared diffeotopy is collared homotopic to
  its reparametrizations fixing both ends.
* `TauCeti.Diffeotopy.HomotopicWith.collaredHomotopicWith`,
  `TauCeti.Diffeotopy.collaredHomotopicWith_iff`: collar-fixed relative smoothing.
* `TauCeti.Diffeotopy.CollaredPathClass.toPathClass_injective`,
  `TauCeti.Diffeotopy.CollaredPathClass.toPathClass_surjective`: collared path classes are path
  classes.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8, §8.1, for the
  stationary-time reparametrization of isotopies.
* Augustin Banyaga, *The Structure of Classical Diffeomorphism Groups*, Kluwer, 1997,
  Chapter 3, for paths of symplectomorphisms and their homotopy classes.
-/

public section

noncomputable section

namespace TauCeti

namespace Diffeotopy

open unitInterval Filter Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Subgroup (M ≃ₘ^n⟮J, J⟯ M)} {Φ Φ' Ψ Ψ' Θ : Diffeotopy J n M}

/-! ### The subgroup of collared diffeotopies -/

variable (J n M) in
/-- The **subgroup of collared diffeotopies**, those stationary near both time ends, for the
pointwise product. -/
def collaredSubgroup : Subgroup (Diffeotopy J n M) where
  carrier := {Φ | Φ.IsCollared}
  mul_mem' {Φ Ψ} hΦ hΨ := by
    rw [Set.mem_ofPred_eq, mul_def]
    exact IsCollared.trans hΨ hΦ
  one_mem' := isCollared_refl
  inv_mem' {Φ} hΦ := by
    rw [Set.mem_ofPred_eq, inv_def]
    exact IsCollared.symm hΦ

/-- A diffeotopy lies in the collared subgroup exactly when it is collared. -/
@[simp]
theorem mem_collaredSubgroup : Φ ∈ collaredSubgroup J n M ↔ Φ.IsCollared :=
  Iff.rfl

/-! ### Collared homotopies -/

/-- A homotopy `G : (M × [0, 1]) × [0, 1] → M` of diffeotopies is **collared** when it is
stationary in time near both time ends, uniformly in the homotopy parameter `s`. -/
structure IsCollaredHomotopy (G : (M × I) × I → M) : Prop where
  /-- Near time `0`, the homotopy agrees with its value at time `0`, for every `x` and `s`. -/
  eventually_zero : ∀ᶠ t in 𝓝 (0 : I), ∀ x s, G ((x, t), s) = G ((x, 0), s)
  /-- Near time `1`, the homotopy agrees with its value at time `1`, for every `x` and `s`. -/
  eventually_one : ∀ᶠ t in 𝓝 (1 : I), ∀ x s, G ((x, t), s) = G ((x, 1), s)

/-- The constant homotopy of a collared diffeotopy is collared. -/
theorem IsCollared.isCollaredHomotopy (hΦ : Φ.IsCollared) :
    IsCollaredHomotopy fun q : (M × I) × I ↦ Φ.cylinderMap q.1 where
  eventually_zero := hΦ.eventually_zero.mono fun t ht x _ ↦ by
    rw [cylinderMap_apply, cylinderMap_apply, ← timeSlice_apply, ht, apply_zero,
      _root_.Diffeomorph.coe_refl, id_eq]
  eventually_one := hΦ.eventually_one.mono fun t ht x _ ↦ by
    rw [cylinderMap_apply, cylinderMap_apply, ← timeSlice_apply, ht, final_apply]

omit [TopologicalSpace M] in
/-- A collared homotopy run backwards in the homotopy parameter is collared. -/
theorem IsCollaredHomotopy.symm {G : (M × I) × I → M} (hG : IsCollaredHomotopy G) :
    IsCollaredHomotopy fun q ↦ G (q.1, σ q.2) where
  eventually_zero := hG.eventually_zero.mono fun _ ht x s ↦ ht x (σ s)
  eventually_one := hG.eventually_one.mono fun _ ht x s ↦ ht x (σ s)

omit [TopologicalSpace M] in
/-- Two collared homotopies glued in the homotopy parameter, as in `IsHomotopy.trans`, form a
collared homotopy. -/
theorem IsCollaredHomotopy.trans {G G' : (M × I) × I → M} (hG : IsCollaredHomotopy G)
    (hG' : IsCollaredHomotopy G') (hn : n ≤ ∞) :
    IsCollaredHomotopy fun q ↦ if (q.2 : ℝ) ≤ 1 / 2 then G (q.1, collaredFirstHalf hn q.2)
      else G' (q.1, collaredSecondHalf hn q.2) where
  eventually_zero := (hG.eventually_zero.and hG'.eventually_zero).mono fun _ ht x s ↦ by
    dsimp only
    split_ifs
    exacts [ht.1 x _, ht.2 x _]
  eventually_one := (hG.eventually_one.and hG'.eventually_one).mono fun _ ht x s ↦ by
    dsimp only
    split_ifs
    exacts [ht.1 x _, ht.2 x _]

omit [TopologicalSpace M] in
/-- The composite `((x, t), s) ↦ G' ((G ((x, t), s), t), s)` of two collared homotopies, as in
`IsHomotopy.trans_congr`, is collared. -/
theorem IsCollaredHomotopy.comp {G G' : (M × I) × I → M} (hG : IsCollaredHomotopy G)
    (hG' : IsCollaredHomotopy G') : IsCollaredHomotopy fun q ↦ G' ((G q, q.1.2), q.2) where
  eventually_zero := (hG.eventually_zero.and hG'.eventually_zero).mono fun t ht x s ↦ by
    dsimp only
    rw [ht.2, ht.1]
  eventually_one := (hG.eventually_one.and hG'.eventually_one).mono fun t ht x s ↦ by
    dsimp only
    rw [ht.2, ht.1]

omit [TopologicalSpace M] in
/-- A homotopy reparametrized in time by a map `ρ` of the interval which is constant near both
ends, as in `IsHomotopy.reparam`, is collared. -/
theorem isCollaredHomotopy_reparam (G : (M × I) × I → M) {ρ : I → I}
    (h₀ : ∀ᶠ t in 𝓝 (0 : I), ρ t = ρ 0) (h₁ : ∀ᶠ t in 𝓝 (1 : I), ρ t = ρ 1) :
    IsCollaredHomotopy fun q ↦ G ((q.1.1, ρ q.1.2), q.2) where
  eventually_zero := h₀.mono fun t ht x s ↦ by rw [ht]
  eventually_one := h₁.mono fun t ht x s ↦ by rw [ht]

/-- **The straight-line homotopy from a reparametrization of a collared diffeotopy is
collared.** If `Φ` is collared and `ρ` fixes both ends of the interval, the homotopy
`((x, t), s) ↦ φ_{(1 - s) ρ t + s t} x` from `Φ.reparam ρ` to `Φ` of
`TauCeti.Diffeotopy.isHomotopy_reparam` is stationary near both time ends, uniformly in `s`. -/
theorem IsCollared.isCollaredHomotopy_reparam (hΦ : Φ.IsCollared) {ρ : C^n⟮𝓡∂ 1, I; 𝓡∂ 1, I⟯}
    (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1) :
    IsCollaredHomotopy fun q : (M × I) × I ↦ Φ (Set.Icc.convexComb (ρ q.1.2) q.1.2 q.2, q.1.1) := by
  -- The times of the homotopy depend continuously on `(t, s)`, and equal `0` and `1` at the ends.
  have hc : Continuous fun p : I × I ↦ Set.Icc.convexComb (ρ p.1) p.1 p.2 :=
    Set.Icc.continuous_convexComb_prod.comp
      ((ρ.contMDiff.continuous.comp continuous_fst).prodMk (continuous_fst.prodMk continuous_snd))
  -- A property of times near `t₀`, where the times are `t₀` for every `s`, holds uniformly in `s`.
  have key {P : I → Prop} (t₀ : I) (hρ : ρ t₀ = t₀) (hP : ∀ᶠ u in 𝓝 t₀, P u) :
      ∀ᶠ t in 𝓝 t₀, ∀ s, P (Set.Icc.convexComb (ρ t) t s) := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t₀)
      (P := fun t s ↦ P (Set.Icc.convexComb (ρ t) t s)) fun s _ ↦
        hc.continuousAt.eventually (by dsimp only; rwa [hρ, Set.Icc.convexComb_eq])
    exact h.mono fun t ht s ↦ ht s (Set.mem_univ s)
  refine ⟨(key 0 h₀ hΦ.eventually_zero).mono fun t ht x s ↦ ?_,
    (key 1 h₁ hΦ.eventually_one).mono fun t ht x s ↦ ?_⟩
  · rw [← timeSlice_apply, ht s, h₀, Set.Icc.convexComb_eq, apply_zero,
      _root_.Diffeomorph.coe_refl, id_eq]
  · rw [← timeSlice_apply, ht s, h₁, Set.Icc.convexComb_eq, final_apply]

/-! ### Collared homotopy through a subgroup -/

variable (S) in
/-- Two diffeotopies are **collared homotopic through** a subgroup `S` of self-diffeomorphisms
when they are joined by a collared homotopy fixing both time ends all of whose intermediate maps
lie in `S`. Forgetting the collar condition gives `TauCeti.Diffeotopy.HomotopicWith S`. -/
def CollaredHomotopicWith (Φ Ψ : Diffeotopy J n M) : Prop :=
  ∃ G G' : (M × I) × I → M, IsHomotopy Φ Ψ G G' ∧ IsCollaredHomotopy G ∧
    ∀ t s, ∃ f ∈ S, ⇑f = fun x ↦ G ((x, t), s)

/-- Unfold collared homotopy through `S`. -/
theorem collaredHomotopicWith_iff_exists : CollaredHomotopicWith S Φ Ψ ↔
    ∃ G G' : (M × I) × I → M, IsHomotopy Φ Ψ G G' ∧ IsCollaredHomotopy G ∧
      ∀ t s, ∃ f ∈ S, ⇑f = fun x ↦ G ((x, t), s) :=
  Iff.rfl

/-- Diffeotopies collared homotopic through `S` are homotopic through `S`. -/
theorem CollaredHomotopicWith.homotopicWith (h : CollaredHomotopicWith S Φ Ψ) :
    HomotopicWith S Φ Ψ := by
  obtain ⟨G, G', h, -, hS⟩ := h
  exact homotopicWith_iff.2 ⟨G, G', h, hS⟩

/-- The left end of a collared homotopy is collared: its time slices are the intermediate maps of
the homotopy at homotopy time `0`. -/
theorem CollaredHomotopicWith.isCollared_left (h : CollaredHomotopicWith S Φ Ψ) :
    Φ.IsCollared := by
  obtain ⟨G, G', hG, hc, -⟩ := h
  obtain ⟨-, hG₀, -⟩ := isHomotopy_iff.1 hG
  have hΦ (t : I) (x : M) : Φ.timeSlice t x = G ((x, t), 0) := by
    rw [timeSlice_apply, hG₀, cylinderMap_apply]
  refine ⟨hc.eventually_zero.mono fun t ht ↦ _root_.Diffeomorph.ext fun x ↦ ?_,
    hc.eventually_one.mono fun t ht ↦ _root_.Diffeomorph.ext fun x ↦ ?_⟩
  · rw [hΦ, ht, ← hΦ, timeSlice_zero, _root_.Diffeomorph.coe_refl, id_eq]
  · rw [hΦ, ht, ← hΦ, final_def]

/-- Collared homotopy through `S` is symmetric: run the homotopy backwards. -/
theorem CollaredHomotopicWith.symm (h : CollaredHomotopicWith S Φ Ψ) :
    CollaredHomotopicWith S Ψ Φ := by
  obtain ⟨G, K, h, hc, hS⟩ := h
  exact ⟨_, _, h.symm, hc.symm, fun t s ↦ hS t (σ s)⟩

/-- The right end of a collared homotopy is collared. -/
theorem CollaredHomotopicWith.isCollared_right (h : CollaredHomotopicWith S Φ Ψ) :
    Ψ.IsCollared :=
  h.symm.isCollared_left

/-- A collared diffeotopy through `S` is collared homotopic through `S` to itself, through the
constant homotopy. -/
theorem CollaredHomotopicWith.refl (hΦ : Φ ∈ sliceSubgroup S) (hc : Φ.IsCollared) :
    CollaredHomotopicWith S Φ Φ :=
  ⟨_, _, IsHomotopy.refl Φ, hc.isCollaredHomotopy, fun t _ ↦
    ⟨Φ.timeSlice t, mem_sliceSubgroup.1 hΦ t, funext fun x ↦ by
      dsimp only
      rw [cylinderMap_apply, timeSlice_apply]⟩⟩

/-- **Collared homotopy through `S` is transitive**: glue the two collared homotopies. -/
theorem CollaredHomotopicWith.trans (h : CollaredHomotopicWith S Φ Ψ)
    (h' : CollaredHomotopicWith S Ψ Θ) (hn : n ≤ ∞) : CollaredHomotopicWith S Φ Θ := by
  obtain ⟨G, K, h, hc, hS⟩ := h
  obtain ⟨G', K', h', hc', hS'⟩ := h'
  refine ⟨_, _, h.trans h' hn, hc.trans hc' hn, fun t s ↦ ?_⟩
  -- At a fixed homotopy time the glued map is a slice of one of the two homotopies.
  dsimp only
  split_ifs
  exacts [hS t _, hS' t _]

/-- **Collared homotopy through `S` is compatible with the pointwise product.** -/
theorem CollaredHomotopicWith.mul_congr (h : CollaredHomotopicWith S Φ Φ')
    (h' : CollaredHomotopicWith S Ψ Ψ') : CollaredHomotopicWith S (Φ * Ψ) (Φ' * Ψ') := by
  obtain ⟨G, K, h', hc', hS⟩ := h'
  obtain ⟨G', K', h, hc, hS'⟩ := h
  refine ⟨_, _, mul_def Φ Ψ ▸ mul_def Φ' Ψ' ▸ h'.trans_congr h, hc'.comp hc, fun t s ↦ ?_⟩
  -- The intermediate maps are the composites of those of the two homotopies.
  obtain ⟨f, hf, hfG⟩ := hS t s
  obtain ⟨f', hf', hf'G⟩ := hS' t s
  refine ⟨f' * f, S.mul_mem hf' hf, ?_⟩
  rw [_root_.Diffeomorph.coe_mul, hfG, hf'G]
  rfl

/-- The homotopy `((x, t), s) ↦ G ((x, ρ t), s)` of `IsHomotopy.reparam`, for a map `ρ` of the
interval fixing both ends and constant near both of them, is a collared homotopy through `S` from
`Φ.reparam ρ` to `Ψ.reparam ρ` when `G` is a homotopy through `S`. -/
private theorem HomotopicWith.collaredHomotopicWith_reparam (h : HomotopicWith S Φ Ψ)
    {ρ : C^n⟮𝓡∂ 1, I; 𝓡∂ 1, I⟯} (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1)
    (hρ₀ : ∀ᶠ t in 𝓝 (0 : I), ρ t = ρ 0) (hρ₁ : ∀ᶠ t in 𝓝 (1 : I), ρ t = ρ 1) :
    CollaredHomotopicWith S (Φ.reparam ρ) (Ψ.reparam ρ) := by
  obtain ⟨G, K, h, hS⟩ := homotopicWith_iff.1 h
  exact ⟨_, _, h.reparam h₀ h₁, isCollaredHomotopy_reparam G hρ₀ hρ₁, fun t s ↦ hS (ρ t) s⟩

/-- **A reparametrization of a collared diffeotopy through `S`** fixing both ends of the interval
is collared homotopic through `S` to the original diffeotopy, through the straight-line homotopy
of time maps. -/
theorem reparam_collaredHomotopicWith (hΦ : Φ ∈ sliceSubgroup S) (hc : Φ.IsCollared)
    {ρ : C^n⟮𝓡∂ 1, I; 𝓡∂ 1, I⟯} (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1) :
    CollaredHomotopicWith S (Φ.reparam ρ) Φ :=
  ⟨_, _, Φ.isHomotopy_reparam h₀ h₁, hc.isCollaredHomotopy_reparam h₀ h₁, fun t s ↦
    ⟨Φ.timeSlice (Set.Icc.convexComb (ρ t) t s), mem_sliceSubgroup.1 hΦ _,
      funext fun _ ↦ timeSlice_apply _ _ _⟩⟩

/-- **Collar-fixed relative smoothing.** Two collared diffeotopies which are homotopic through
`S` are collared homotopic through `S`: the homotopy can be chosen stationary near both time ends,
uniformly in the homotopy parameter. -/
theorem HomotopicWith.collaredHomotopicWith (h : HomotopicWith S Φ Ψ) (hΦ : Φ.IsCollared)
    (hΨ : Ψ.IsCollared) (hn : n ≤ ∞) : CollaredHomotopicWith S Φ Ψ := by
  -- Pass from `Φ` to `Φ.reparam ρ`, along the reparametrized homotopy to `Ψ.reparam ρ`, and back
  -- to `Ψ`, for the collared time map `ρ`.
  have hcoe : Continuous fun t : I ↦ (t : ℝ) := continuous_subtypeVal
  have hlt₀ : ∀ᶠ t : I in 𝓝 0, (t : ℝ) < 1 / 8 :=
    (isOpen_lt hcoe continuous_const).mem_nhds (by norm_num [Set.Icc.coe_zero])
  have hlt₁ : ∀ᶠ t : I in 𝓝 1, 3 / 8 < (t : ℝ) :=
    (isOpen_lt continuous_const hcoe).mem_nhds (by norm_num [Set.Icc.coe_one])
  have hρ₀ : ∀ᶠ t in 𝓝 (0 : I), collaredFirstHalf hn t = collaredFirstHalf hn 0 :=
    hlt₀.mono fun t ht ↦ by rw [collaredFirstHalf_eq_zero_of_le hn ht.le, collaredFirstHalf_zero]
  have hρ₁ : ∀ᶠ t in 𝓝 (1 : I), collaredFirstHalf hn t = collaredFirstHalf hn 1 :=
    hlt₁.mono fun t ht ↦ by rw [collaredFirstHalf_eq_one_of_ge hn ht.le, collaredFirstHalf_one]
  have h₀ := collaredFirstHalf_zero hn
  have h₁ := collaredFirstHalf_one hn
  exact ((reparam_collaredHomotopicWith h.mem_sliceSubgroup_left hΦ h₀ h₁).symm.trans
    (h.collaredHomotopicWith_reparam h₀ h₁ hρ₀ hρ₁) hn).trans
    (reparam_collaredHomotopicWith h.mem_sliceSubgroup_right hΨ h₀ h₁) hn

/-- Two diffeotopies are collared homotopic through `S` exactly when they are collared and
homotopic through `S`. -/
theorem collaredHomotopicWith_iff (hn : n ≤ ∞) :
    CollaredHomotopicWith S Φ Ψ ↔ HomotopicWith S Φ Ψ ∧ Φ.IsCollared ∧ Ψ.IsCollared :=
  ⟨fun h ↦ ⟨h.homotopicWith, h.isCollared_left, h.isCollared_right⟩,
    fun ⟨h, hΦ, hΨ⟩ ↦ h.collaredHomotopicWith hΦ hΨ hn⟩

/-! ### The group of collared path classes -/

variable (S) in
/-- **Collared homotopy through `S` as a congruence** on the group of collared diffeotopies
through `S`, for `n ≤ ∞`. -/
def collaredHomotopicWithCon (hn : n ≤ ∞) : Con ↥(sliceSubgroup S ⊓ collaredSubgroup J n M) where
  r Φ Ψ := CollaredHomotopicWith S Φ Ψ
  iseqv := ⟨fun Φ ↦ CollaredHomotopicWith.refl (Subgroup.mem_inf.1 Φ.property).1
      (mem_collaredSubgroup.1 (Subgroup.mem_inf.1 Φ.property).2),
    CollaredHomotopicWith.symm, fun h h' ↦ h.trans h' hn⟩
  mul' h h' := CollaredHomotopicWith.mul_congr h h'

/-- Two collared diffeotopies through `S` are related by the congruence exactly when they are
collared homotopic through `S`. -/
@[simp]
theorem collaredHomotopicWithCon_apply (hn : n ≤ ∞)
    (Φ Ψ : ↥(sliceSubgroup S ⊓ collaredSubgroup J n M)) :
    collaredHomotopicWithCon S hn Φ Ψ ↔ CollaredHomotopicWith S Φ Ψ :=
  Iff.rfl

variable (S) in
/-- The **group of collared path classes through `S`**: the collared diffeotopies all of whose
time slices lie in `S`, modulo collared homotopy through `S` fixing both time ends, with the
pointwise product. -/
abbrev CollaredPathClass (hn : n ≤ ∞) : Type _ :=
  (collaredHomotopicWithCon S hn).Quotient

namespace CollaredPathClass

variable (hn : n ≤ ∞)

variable (S) in
/-- The collared path class of a collared diffeotopy through `S`, as a group homomorphism. -/
def mk : ↥(sliceSubgroup S ⊓ collaredSubgroup J n M) →* CollaredPathClass S hn :=
  (collaredHomotopicWithCon S hn).mk'

variable {hn}

/-- The collared path class of a diffeotopy is its class for the congruence
`collaredHomotopicWithCon S hn`. -/
theorem mk_def (Φ : ↥(sliceSubgroup S ⊓ collaredSubgroup J n M)) :
    mk S hn Φ = (collaredHomotopicWithCon S hn).mk' Φ :=
  (rfl)

/-- Every collared path class is the class of a collared diffeotopy through `S`. -/
theorem mk_surjective : Function.Surjective (mk S hn) :=
  (collaredHomotopicWithCon S hn).mk'_surjective

/-- Two collared diffeotopies through `S` have the same collared path class exactly when they are
collared homotopic through `S`. -/
@[simp]
theorem mk_eq_mk_iff {Φ Ψ : ↥(sliceSubgroup S ⊓ collaredSubgroup J n M)} :
    mk S hn Φ = mk S hn Ψ ↔ CollaredHomotopicWith S Φ Ψ :=
  (collaredHomotopicWithCon S hn).eq

variable (S hn) in
/-- The path class of a collared diffeotopy depends only on its collared path class. -/
def toPathClass : CollaredPathClass S hn →* PathClass S hn :=
  (collaredHomotopicWithCon S hn).lift
    ((PathClass.mk S hn).comp (Subgroup.inclusion inf_le_left))
    fun _ _ h ↦ (Con.ker_rel _).2 (PathClass.mk_eq_mk_iff.2 h.homotopicWith)

/-- The path class of the collared path class of a collared diffeotopy is its path class. -/
@[simp]
theorem toPathClass_mk (Φ : ↥(sliceSubgroup S ⊓ collaredSubgroup J n M)) :
    toPathClass S hn (mk S hn Φ) = PathClass.mk S hn (Subgroup.inclusion inf_le_left Φ) := by
  rw [mk_def, toPathClass, Con.lift_mk', MonoidHom.comp_apply]

/-- Passing from collared path classes to path classes is injective, by collar-fixed relative
smoothing. -/
theorem toPathClass_injective : Function.Injective (toPathClass S hn) := by
  intro γ γ' h
  obtain ⟨Φ, rfl⟩ := mk_surjective γ
  obtain ⟨Ψ, rfl⟩ := mk_surjective γ'
  rw [toPathClass_mk, toPathClass_mk, PathClass.mk_eq_mk_iff] at h
  exact mk_eq_mk_iff.2 (h.collaredHomotopicWith
    (mem_collaredSubgroup.1 (Subgroup.mem_inf.1 Φ.property).2)
    (mem_collaredSubgroup.1 (Subgroup.mem_inf.1 Ψ.property).2) hn)

/-- Passing from collared path classes to path classes is surjective: every path class has a
collared representative. -/
theorem toPathClass_surjective : Function.Surjective (toPathClass S hn) := by
  intro γ
  obtain ⟨Φ, hc, rfl⟩ := PathClass.exists_isCollared_mk_eq γ
  refine ⟨mk S hn ⟨Φ, Subgroup.mem_inf.2 ⟨Φ.property, mem_collaredSubgroup.2 hc⟩⟩, ?_⟩
  rw [toPathClass_mk]
  exact congrArg _ (Subtype.ext (Subgroup.coe_inclusion _ _))

variable (S hn) in
/-- **Collared path classes are path classes.** The group of collared diffeotopies through `S`
modulo collared homotopy through `S` is isomorphic to the group of path classes through `S`, by
sending the class of a collared diffeotopy to its path class. -/
def toPathClassEquiv : CollaredPathClass S hn ≃* PathClass S hn :=
  MulEquiv.ofBijective (toPathClass S hn) ⟨toPathClass_injective, toPathClass_surjective⟩

/-- The isomorphism with path classes sends the collared path class of a collared diffeotopy to
its path class. -/
@[simp]
theorem toPathClassEquiv_mk (Φ : ↥(sliceSubgroup S ⊓ collaredSubgroup J n M)) :
    toPathClassEquiv S hn (mk S hn Φ) = PathClass.mk S hn (Subgroup.inclusion inf_le_left Φ) :=
  toPathClass_mk Φ

end CollaredPathClass

end Diffeotopy

end TauCeti
