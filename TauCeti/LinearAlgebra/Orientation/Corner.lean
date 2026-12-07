/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Transverse

/-!
# The two boundary orientations of a codimension-two corner are opposite

Let `V` be an oriented vector space of dimension `k + 2` over a linearly ordered field, and let
`U` be a subspace of dimension `k`, the tangent space of a codimension-two corner of a manifold
with corners. The corner is the common boundary of two faces, with tangent hyperplanes `F₁` and
`F₂` containing `U`, and a vector `v ∈ F₂ \ F₁` points out of the manifold across `F₁`, while a
vector `w ∈ F₁ \ F₂` points out across `F₂`. Inside the face `F₁`, the vector `w` points out of
that face across the corner.

The corner receives two iterated boundary orientations: orient `F₁` outward first from `V` with
`v`, then `U` outward first from `F₁` with `w`; or orient `F₂` with `w`, then `U` with `v`. In
terms of bases, a basis `b` of `U` is positive for the first exactly when `v, w, b` is positive in
`V` (`Orientation.transverse_transverse_eq_orientation_iff`), and for the second exactly when
`w, v, b` is. These two bases differ by a transposition, so the two orientations of `U` are
opposite (`Orientation.map_transverse_transverse_eq_neg`).

This is the linear algebra of `∂ ∘ ∂ = 0` for oriented manifolds with corners: a codimension-two
stratum appears twice in the boundary of the boundary, once as a boundary face of each of the two
faces meeting there, with opposite orientations, so the two contributions cancel. For instance, the
compactified unstable flowout of a chain on a critical submanifold of a Morse–Bott function has
faces made of trajectories broken once, meeting along corners made of trajectories broken twice,
and its outward-first face orientations are compared at those corners by this rule.

The orientations of `U` obtained inside `F₁` and inside `F₂` live on the subspaces
`U.comap F₁.subtype` and `U.comap F₂.subtype`, and are compared on `U` itself through
`Submodule.comapSubtypeEquivOfLe`.

## Main results

* `Orientation.transverse_transverse_eq_orientation_iff`: the iterated outward-first orientation
  of the corner is positive on a basis `b` exactly when `v, w, b` is positive.
* `Orientation.map_transverse_transverse_eq_neg`: the two iterated outward-first orientations of
  a codimension-two corner are opposite.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 15
  (the outward-first orientation of the boundary of an oriented manifold).
-/

public section

noncomputable section

open Module

namespace Orientation

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V] {k : ℕ} {U F : Submodule R V}

/-- The basis `v, w, b 0, …, b (k - 1)` of `V`, for a basis `b` of `U`, built as `v` followed by the
basis `w, b` of `F`. -/
private theorem exists_basis_cons_cons (hV : finrank R V = k + 1 + 1) (hF : finrank R F = k + 1)
    (hUF : U ≤ F) {v w : V} (hv : v ∉ F) (hwF : w ∈ F) (hwU : w ∉ U) (b : Basis (Fin k) R U) :
    ∃ (c₁ : Basis (Fin (k + 1)) R F) (c : Basis (Fin (k + 1 + 1)) R V),
      ⇑c₁ = Fin.cons (⟨w, hwF⟩ : F)
        ((U.comap F.subtype).subtype ∘ b.map (Submodule.comapSubtypeEquivOfLe hUF).symm) ∧
      ⇑c = Fin.cons v (F.subtype ∘ c₁) ∧ ⇑c = Fin.cons v (Fin.cons w (U.subtype ∘ b)) := by
  have hw : (⟨w, hwF⟩ : F) ∉ U.comap F.subtype :=
    (Submodule.mem_comap (x := (⟨w, hwF⟩ : F))).not.2 hwU
  set b₁ := b.map (Submodule.comapSubtypeEquivOfLe hUF).symm
  set c₁ := Basis.mkFinConsOfNotMem (⟨w, hwF⟩ : F) b₁ hw hF
  have hc₁ : ⇑c₁ = Fin.cons (⟨w, hwF⟩ : F) ((U.comap F.subtype).subtype ∘ b₁) :=
    Basis.coe_mkFinConsOfNotMem _ b₁ hw hF
  refine ⟨c₁, Basis.mkFinConsOfNotMem v c₁ hv hV, hc₁, Basis.coe_mkFinConsOfNotMem _ _ _ _, ?_⟩
  rw [Basis.coe_mkFinConsOfNotMem, hc₁]
  ext i
  refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun l ↦ ?_) j) i
  simp [b₁]

variable [LinearOrder R] [IsStrictOrderedRing R] (o : Orientation R V (Fin (k + 1 + 1)))
  (hV : finrank R V = k + 1 + 1) (hU : finrank R U = k) (hF : finrank R F = k + 1) (hUF : U ≤ F)
  {v w : V} (hv : v ∉ F) (hwF : w ∈ F) (hwU : w ∉ U)

/-- **The iterated outward-first orientation of a corner.** Let `U ≤ F` be subspaces of dimensions
`k` and `k + 1` of an oriented space `V` of dimension `k + 2`, let `v ∉ F`, and let `w ∈ F` lie
outside `U`. Orient `F` by `o` and `v`, then `U`, inside `F`, by that orientation and `w`
(`Orientation.transverse`), and carry the result to `U`. A basis `b` of `U` is positive for this
orientation exactly when the basis `v, w, b 0, …, b (k - 1)` of `V` is positive for `o`. -/
theorem transverse_transverse_eq_orientation_iff (b : Basis (Fin k) R U)
    (c : Basis (Fin (k + 1 + 1)) R V) (hc : ⇑c = Fin.cons v (Fin.cons w (U.subtype ∘ b))) :
    ((o.transverse hV hF hv).transverse hF
        ((Submodule.comapSubtypeEquivOfLe hUF).finrank_eq.trans hU)
        ((Submodule.mem_comap (x := (⟨w, hwF⟩ : F))).not.2 hwU)).map (Fin k)
        (Submodule.comapSubtypeEquivOfLe hUF) = b.orientation ↔ c.orientation = o := by
  obtain ⟨c₁, c', hc₁, hc'₁, hc'⟩ := exists_basis_cons_cons hV hF hUF hv hwF hwU b
  obtain rfl : c' = c := Basis.eq_of_apply_eq fun i ↦ by rw [hc', hc]
  have hmap : (b.map (Submodule.comapSubtypeEquivOfLe hUF).symm).map
      (Submodule.comapSubtypeEquivOfLe hUF) = b :=
    Basis.eq_of_apply_eq fun i ↦ by simp only [Basis.map_apply, LinearEquiv.apply_symm_apply]
  rw [← hmap, Basis.orientation_map, (Orientation.map (Fin k) _).injective.eq_iff,
    transverse_eq_orientation_iff _ hF _ _ _ c₁ hc₁, eq_comm,
    transverse_eq_orientation_iff o hV hF hv c₁ c' hc'₁]

variable {F₁ F₂ : Submodule R V} (hF₁ : finrank R F₁ = k + 1) (hF₂ : finrank R F₂ = k + 1)
  (hUF₁ : U ≤ F₁) (hUF₂ : U ≤ F₂) (hv₁ : v ∉ F₁) (hw₂ : w ∉ F₂) (hw₁ : w ∈ F₁) (hv₂ : v ∈ F₂)

/-- **The two boundary orientations of a codimension-two corner are opposite.** Let `U` be a
subspace of dimension `k` of an oriented space `V` of dimension `k + 2`, contained in the two
hyperplanes `F₁` and `F₂`, and let `v ∈ F₂ \ F₁` and `w ∈ F₁ \ F₂`. Orienting `F₁` outward first
by `v` and then `U` outward first inside `F₁` by `w` gives the opposite orientation of `U` to
orienting `F₂` by `w` and then `U` inside `F₂` by `v`. This is the cancellation of the two
appearances of a corner in the boundary of the boundary of an oriented manifold with corners. -/
theorem map_transverse_transverse_eq_neg :
    ((o.transverse hV hF₁ hv₁).transverse hF₁
        ((Submodule.comapSubtypeEquivOfLe hUF₁).finrank_eq.trans hU)
        ((Submodule.mem_comap (x := (⟨w, hw₁⟩ : F₁))).not.2 fun h ↦ hw₂ (hUF₂ h))).map (Fin k)
        (Submodule.comapSubtypeEquivOfLe hUF₁) =
      -((o.transverse hV hF₂ hw₂).transverse hF₂
        ((Submodule.comapSubtypeEquivOfLe hUF₂).finrank_eq.trans hU)
        ((Submodule.mem_comap (x := (⟨v, hv₂⟩ : F₂))).not.2 fun h ↦ hv₁ (hUF₁ h))).map (Fin k)
        (Submodule.comapSubtypeEquivOfLe hUF₂) := by
  have : FiniteDimensional R V := .of_finrank_eq_succ hV
  set b := finBasisOfFinrankEq R U hU
  -- The bases `v, w, b` and `w, v, b` of `V` differ by the transposition of `0` and `1`, so they
  -- have opposite orientations.
  obtain ⟨-, c, -, -, hc⟩ := exists_basis_cons_cons hV hF₁ hUF₁ hv₁ hw₁ (fun h ↦ hw₂ (hUF₂ h)) b
  obtain ⟨-, c', -, -, hc'⟩ := exists_basis_cons_cons hV hF₂ hUF₂ hw₂ hv₂ (fun h ↦ hv₁ (hUF₁ h)) b
  have hswap : ⇑c' = ⇑c ∘ Equiv.swap 0 1 := by
    rw [hc, hc']
    ext i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j) i
    · simp
    · simp
    · have h₁ : l.succ.succ ≠ 1 := by
        rw [← Fin.succ_zero_eq_one]
        exact fun h ↦ Fin.succ_ne_zero l (Fin.succ_injective _ h)
      simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h₁]
  have hcc' : c'.orientation = -c.orientation := by
    rw [← c.orientation_ne_iff_eq_neg, ne_comm, ne_eq, c.orientation_eq_iff_det_pos, hswap,
      AlternatingMap.map_perm, Basis.det_self, Equiv.Perm.sign_swap Fin.zero_ne_one.symm.symm]
    simp
  have h₁ := transverse_transverse_eq_orientation_iff o hV hU hF₁ hUF₁ hv₁ hw₁
    (fun h ↦ hw₂ (hUF₂ h)) b c hc
  have h₂ := transverse_transverse_eq_orientation_iff o hV hU hF₂ hUF₂ hw₂ hv₂
    (fun h ↦ hv₁ (hUF₁ h)) b c' hc'
  set A := ((o.transverse hV hF₁ hv₁).transverse hF₁
    ((Submodule.comapSubtypeEquivOfLe hUF₁).finrank_eq.trans hU)
    ((Submodule.mem_comap (x := (⟨w, hw₁⟩ : F₁))).not.2 fun h ↦ hw₂ (hUF₂ h))).map (Fin k)
    (Submodule.comapSubtypeEquivOfLe hUF₁)
  set B := ((o.transverse hV hF₂ hw₂).transverse hF₂
    ((Submodule.comapSubtypeEquivOfLe hUF₂).finrank_eq.trans hU)
    ((Submodule.mem_comap (x := (⟨v, hv₂⟩ : F₂))).not.2 fun h ↦ hv₁ (hUF₁ h))).map (Fin k)
    (Submodule.comapSubtypeEquivOfLe hUF₂)
  rcases b.orientation_eq_or_eq_neg A with h | h
  · -- `v, w, b` is positive, so `w, v, b` is negative.
    have hne : c'.orientation ≠ o := by
      rw [hcc', h₁.1 h]
      exact (Module.Ray.ne_neg_self o).symm
    rcases b.orientation_eq_or_eq_neg B with h' | h'
    · exact absurd (h₂.1 h') hne
    · rw [h, h']
      exact (_root_.neg_neg b.orientation).symm
  · -- `v, w, b` is negative, so `w, v, b` is positive.
    have hco : c.orientation ≠ o := fun hco ↦ Module.Ray.ne_neg_self b.orientation
      ((h₁.2 hco).symm.trans h)
    have hc'o : c'.orientation = o := by
      rcases c.orientation_eq_or_eq_neg o with h'' | h''
      · exact absurd h''.symm hco
      · rw [hcc', h'']
    rw [h, h₂.2 hc'o]

end Orientation
