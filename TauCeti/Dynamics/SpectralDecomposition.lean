/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.Dynamics.TopologicalMixing
import TauCeti.Dynamics.TopologicalMixing.Iterate

/-!
# Spectral decompositions of homeomorphisms

A *spectral decomposition* of a homeomorphism `f` of a space `X` is a partition of `X` into
finitely many nonempty closed sets `P i`, permuted by `f`, such that every power `f ^ r`, `r > 0`,
that maps a piece `P i` to itself is topologically mixing on `P i`.

Such a decomposition exists for homeomorphisms with hyperbolic local product structure and dense
periodic points, see `TauCeti.Dynamics.LocalProduct.SpectralDecomposition`. This file has the
definition and its formal consequences, for any homeomorphism of a topological space.

## Main definitions

* `Homeomorph.IsSpectralDecomposition f P σ`: the sets `P i` form a spectral decomposition for `f`,
  and `f` maps `P i` onto `P (σ i)`.

## Main results

* `Homeomorph.IsSpectralDecomposition.isTopologicallyMixing_restrict`: the return maps to the
  pieces are topologically mixing.
* `Homeomorph.IsSpectralDecomposition.isTopologicallyTransitive_iff`: `f` is topologically
  transitive in forward time exactly when it permutes the pieces in a single cycle.
* `Homeomorph.IsSpectralDecomposition.isTopologicallyMixing_iff`: `f` is topologically mixing
  exactly when there is at most one piece.
* `Homeomorph.isSpectralDecomposition_univ`: a topologically mixing homeomorphism of a nonempty
  space has a decomposition with one piece.
* `Homeomorph.IsSpectralDecomposition.reindex`: change of the index type.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397, Section 2.
-/

public section

open Filter Function MulAction Set TauCeti

namespace Homeomorph

variable {X ι κ : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {P : ι → Set X} {σ : Equiv.Perm ι}

/-- The sets `P i` form a *spectral decomposition* of the space for the homeomorphism `f`, which
permutes them by `σ`: they are finitely many, nonempty, closed and pairwise disjoint, they cover
the space, `f '' P i = P (σ i)`, and for every `r > 0` such that `f ^ r` maps `P i` to itself,
`f ^ r` is topologically mixing on `P i`. The last condition is stated with open sets of the
ambient space; `Homeomorph.IsSpectralDecomposition.isTopologicallyMixing_restrict` restates it for
the restriction of `f ^ r` to `P i`. -/
structure IsSpectralDecomposition (f : X ≃ₜ X) (P : ι → Set X) (σ : Equiv.Perm ι) : Prop where
  /-- There are finitely many pieces. -/
  finite_index : Finite ι
  /-- The pieces are closed. -/
  isClosed (i : ι) : IsClosed (P i)
  /-- The pieces are nonempty. -/
  nonempty (i : ι) : (P i).Nonempty
  /-- The pieces are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on P)
  /-- The pieces cover the space. -/
  iUnion_eq : ⋃ i, P i = univ
  /-- The homeomorphism permutes the pieces. -/
  image_eq (i : ι) : f '' P i = P (σ i)
  /-- The return maps to the pieces are topologically mixing. -/
  eventually_nonempty (i : ι) {r : ℕ} : 0 < r → (σ ^ r) i = i →
    ∀ ⦃U V : Set X⦄, IsOpen U → (U ∩ P i).Nonempty → IsOpen V → (V ∩ P i).Nonempty →
      ∀ᶠ n in atTop, (f^[r * n] '' (U ∩ P i) ∩ V).Nonempty

namespace IsSpectralDecomposition

/-- The `n`-th iterate of `f` maps the piece `P i` onto the piece `P ((σ ^ n) i)`. -/
theorem image_iterate_eq (h : f.IsSpectralDecomposition P σ) (n : ℕ) (i : ι) :
    f^[n] '' P i = P ((σ ^ n) i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ', image_comp, ih, h.image_eq, pow_succ', Equiv.Perm.mul_apply]

/-- Two pieces with a common point are equal. -/
theorem eq_of_mem (h : f.IsSpectralDecomposition P σ) {i j : ι} {x : X} (hi : x ∈ P i)
    (hj : x ∈ P j) : i = j := by
  by_contra hij
  exact disjoint_left.1 (h.pairwise_disjoint hij) hi hj

/-- Every point lies in a piece. -/
theorem exists_mem (h : f.IsSpectralDecomposition P σ) (x : X) : ∃ i, x ∈ P i :=
  mem_iUnion.1 (h.iUnion_eq ▸ mem_univ x)

/-- The iterate `f^[n]` maps `P i` to itself exactly when `σ ^ n` fixes `i`. -/
theorem mapsTo_iterate_iff (h : f.IsSpectralDecomposition P σ) {n : ℕ} {i : ι} :
    MapsTo f^[n] (P i) (P i) ↔ (σ ^ n) i = i := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ mapsTo_iff_image_subset.2 (by rw [h.image_iterate_eq, hn])⟩
  obtain ⟨x, hx⟩ := h.nonempty i
  exact h.eq_of_mem (h.image_iterate_eq n i ▸ mem_image_of_mem _ hx) (hn hx)

/-- **The return maps to the pieces are mixing.** For `r > 0`, if `f^[r]` maps the piece `P i` to
itself, its restriction to `P i` is topologically mixing. -/
theorem isTopologicallyMixing_restrict (h : f.IsSpectralDecomposition P σ) {i : ι} {r : ℕ}
    (hr : 0 < r) (hi : MapsTo f^[r] (P i) (P i)) :
    IsTopologicallyMixing (hi.restrict f^[r] (P i) (P i)) := by
  rw [isTopologicallyMixing_iff]
  rintro _ _ ⟨U, hU, rfl⟩ ⟨u, hu⟩ ⟨V, hV, rfl⟩ ⟨v, hv⟩
  filter_upwards [h.eventually_nonempty i hr (h.mapsTo_iterate_iff.1 hi) hU ⟨u, hu, u.property⟩ hV
    ⟨v, hv, v.property⟩] with n hn
  obtain ⟨_, ⟨x, ⟨hxU, hx⟩, rfl⟩, hxV⟩ := hn
  refine ⟨_, ⟨⟨x, hx⟩, hxU, rfl⟩, ?_⟩
  rw [mem_preimage, hi.iterate_restrict, MapsTo.val_restrict_apply, ← iterate_mul]
  exact hxV

/-- The pieces of a spectral decomposition are open. -/
theorem isOpen (h : f.IsSpectralDecomposition P σ) (i : ι) : IsOpen (P i) := by
  have hcompl : (P i)ᶜ = ⋃ j ∈ {j | j ≠ i}, P j := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨j, hj, hxj⟩ hxi ↦ hj (h.eq_of_mem hxj hxi)⟩
    obtain ⟨j, hj⟩ := h.exists_mem x
    exact ⟨j, fun hji ↦ hx (hji ▸ hj), hj⟩
  have := h.finite_index
  rw [← isClosed_compl_iff, hcompl]
  exact (Set.toFinite _).isClosed_biUnion fun j _ ↦ h.isClosed j

/-- **Transitivity.** A homeomorphism with a spectral decomposition is
topologically transitive in forward time exactly when it permutes the pieces in a single cycle. -/
theorem isTopologicallyTransitive_iff (h : f.IsSpectralDecomposition P σ) :
    IsTopologicallyTransitive (IterateMulAct ⇑f) X ↔ σ.IsCycleOn univ := by
  have := h.finite_index
  constructor
  · refine fun ht ↦ ⟨bijOn_univ.2 σ.bijective, fun i _ j _ ↦ ?_⟩
    obtain ⟨⟨n⟩, hn⟩ :=
      ht.exists_smul_inter (h.isOpen i) (h.nonempty i) (h.isOpen j) (h.nonempty j)
    rw [← image_smul] at hn
    simp only [IterateMulAct.mk_smul] at hn
    obtain ⟨_, ⟨x, hx, rfl⟩, hxj⟩ := hn
    refine ⟨n, h.eq_of_mem ?_ hxj⟩
    rw [zpow_natCast, ← h.image_iterate_eq]
    exact mem_image_of_mem _ hx
  · refine fun hσ ↦ ⟨fun {U V} hU ⟨u, hu⟩ hV ⟨v, hv⟩ ↦ ?_⟩
    obtain ⟨i, hi⟩ := h.exists_mem u
    obtain ⟨j, hj⟩ := h.exists_mem v
    obtain ⟨n, hn⟩ := (hσ.2 (mem_univ i) (mem_univ j)).exists_nat_pow_eq
    -- pull `V` back to the piece `P i`, on which a power of `f` is mixing
    rw [← hn, ← h.image_iterate_eq] at hj
    obtain ⟨w, hw, rfl⟩ := hj
    obtain ⟨k, _, ⟨x, ⟨hxU, -⟩, rfl⟩, hxV⟩ := (h.eventually_nonempty i (orderOf_pos σ)
      (by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]) hU ⟨u, hu, hi⟩
      (hV.preimage (f.continuous.iterate n)) ⟨w, hv, hw⟩).exists
    refine ⟨⟨n + orderOf σ * k⟩, ?_⟩
    rw [← image_smul]
    simp only [IterateMulAct.mk_smul]
    refine ⟨_, mem_image_of_mem _ hxU, ?_⟩
    rw [iterate_add_apply]
    exact hxV

/-- **Mixing.** A homeomorphism with a spectral decomposition is
topologically mixing exactly when there is at most one piece. -/
theorem isTopologicallyMixing_iff (h : f.IsSpectralDecomposition P σ) :
    IsTopologicallyMixing f ↔ Subsingleton ι := by
  have := h.finite_index
  constructor
  · refine fun hm ↦ ⟨fun i j ↦ ?_⟩
    -- at a large multiple of the order of `σ`, the piece `P i` is back at itself and meets `P j`
    obtain ⟨N, hN⟩ := eventually_atTop.1 (TauCeti.isTopologicallyMixing_iff.1 hm (h.isOpen i)
      (h.nonempty i) (h.isOpen j) (h.nonempty j))
    obtain ⟨x, hxi, hxj⟩ := hN (orderOf σ * N) (Nat.le_mul_of_pos_left N (orderOf_pos σ))
    rw [h.image_iterate_eq, pow_mul, pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply] at hxi
    exact h.eq_of_mem hxi hxj
  · refine fun _ ↦ TauCeti.isTopologicallyMixing_iff.2 fun U V hU ⟨u, hu⟩ hV ⟨v, hv⟩ ↦ ?_
    obtain ⟨i, hi⟩ := h.exists_mem u
    obtain ⟨j, hj⟩ := h.exists_mem v
    obtain rfl := Subsingleton.elim i j
    filter_upwards [h.eventually_nonempty i one_pos (Subsingleton.elim _ _) hU ⟨u, hu, hi⟩ hV
      ⟨v, hv, hj⟩] with n hn
    rw [one_mul] at hn
    exact hn.mono (inter_subset_inter_left _ (image_mono inter_subset_left))

/-- A spectral decomposition can be reindexed along an equivalence of the index types. -/
theorem reindex (h : f.IsSpectralDecomposition P σ) (e : ι ≃ κ) :
    f.IsSpectralDecomposition (P ∘ e.symm) (e.permCongr σ) where
  finite_index := have := h.finite_index; .of_equiv ι e
  isClosed i := h.isClosed _
  nonempty i := h.nonempty _
  pairwise_disjoint := h.pairwise_disjoint.comp_of_injective e.symm.injective
  iUnion_eq := (e.symm.surjective.iUnion_comp P).trans h.iUnion_eq
  image_eq i := by simp [h.image_eq]
  eventually_nonempty i r hr hi := by
    refine h.eventually_nonempty (e.symm i) hr ?_
    rw [← Equiv.permCongrHom_coe, ← map_pow, Equiv.permCongrHom_coe, Equiv.permCongr_apply] at hi
    rw [← e.symm_apply_apply ((σ ^ r) (e.symm i)), hi]

end IsSpectralDecomposition

/-- A topologically mixing homeomorphism of a nonempty space has a spectral decomposition with one
piece, the whole space. -/
theorem isSpectralDecomposition_univ [Nonempty X] (hf : IsTopologicallyMixing f) :
    f.IsSpectralDecomposition (fun _ : Unit ↦ univ) 1 where
  finite_index := inferInstance
  isClosed _ := isClosed_univ
  nonempty _ := univ_nonempty
  pairwise_disjoint := Subsingleton.pairwise
  iUnion_eq := iUnion_const _
  image_eq _ := image_univ_of_surjective f.surjective
  eventually_nonempty _ r hr _ U V hU hU₀ hV hV₀ := by
    rw [inter_univ] at hU₀ hV₀ ⊢
    simpa only [← iterate_mul] using
      TauCeti.isTopologicallyMixing_iff.1 (hf.iterate hr) hU hU₀ hV hV₀

end Homeomorph
