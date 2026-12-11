/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Basic

/-!
# Restricting maximum matchings to induced graphs

If no edge of a maximum matching crosses a vertex set and only finitely many matched vertices
lie outside it, the restriction is maximum on the graph induced by that set. An improvement
inside the set could otherwise be joined to the original matching outside it.
-/

public section

open Set

namespace SimpleGraph.Subgraph

variable {V : Type*} {G : SimpleGraph V} {M : G.Subgraph} {s : Set V}

/-- Restricting a matching to the matched vertices in a set closed under its matching edges
gives a matching. -/
theorem IsMatching.induce_inter_verts (hM : M.IsMatching)
    (hclosed : ∀ ⦃u v⦄, u ∈ s → M.Adj u v → v ∈ s) :
    (M.induce (M.verts ∩ s)).IsMatching := by
  intro u hu
  rw [induce_verts] at hu
  obtain ⟨v, huv, huniq⟩ := hM hu.1
  have hv : v ∈ M.verts ∩ s := ⟨huv.snd_mem, hclosed hu.2 huv⟩
  refine ⟨v, ?_, fun w hw ↦ ?_⟩
  · simpa only [induce_adj] using And.intro hu (And.intro hv huv)
  · simp only [induce_adj] at hw
    exact huniq w hw.2.2

/-- A maximum matching restricts to a maximum matching on an induced graph if no matching edge
crosses the inducing set and only finitely many matched vertices lie outside it. -/
theorem IsMaximumMatching.comap_induce (hM : M.IsMaximumMatching)
    (hclosed : ∀ ⦃u v⦄, u ∈ s → M.Adj u v → v ∈ s) (hfin : (M.verts \ s).Finite) :
    (M.comap (Embedding.induce (G := G) s).toHom).IsMaximumMatching := by
  let L : G.Subgraph := M.induce (M.verts ∩ s)
  let R : G.Subgraph := M.deleteVerts s
  have hL : L.IsMatching := hM.isMatching.induce_inter_verts hclosed
  have hR : R.IsMatching := hM.isMatching.induce_inter_verts (s := sᶜ)
    fun _ _ hu huv hv ↦ hu (hclosed hv huv.symm)
  have hLv : L.verts = M.verts ∩ s := induce_verts _ _
  have hRv : R.verts = M.verts \ s := deleteVerts_verts
  have hLs : L.verts ⊆ s := hLv ▸ inter_subset_right
  let e := G.subgraphInduceEquiv s
  have hcomap : e.symm ⟨L, hLs⟩ = M.comap (Embedding.induce (G := G) s).toHom := by
    rw [subgraphInduceEquiv_symm_apply]
    ext u v
    · simp [L]
    · simp +contextual [L]
  have hImageCard (P : (G.induce s).Subgraph) :
      (e P).val.edgeSet.encard = P.edgeSet.encard := by
    rw [subgraphInduceEquiv_apply_coe]
    exact encard_edgeSet_map _ _ (Embedding.induce (G := G) s).injective.injOn
  rw [← hcomap, isMaximumMatching_def]
  refine ⟨isMatching_subgraphInduceEquiv_iff.mp (by
    simpa only [e, Equiv.apply_symm_apply] using hL),
    fun P hP ↦ ?_⟩
  have hP' : (e P).val.IsMatching := isMatching_subgraphInduceEquiv_iff.mpr hP
  have hdisj : Disjoint R.verts (e P).val.verts := by
    rw [hRv]
    exact disjoint_of_subset_right (e P).property disjoint_sdiff_left
  -- Replace the part inside the set by `P`, keeping the same matching outside.
  have hjoin := hR.sup hP' (by rwa [hR.support_eq_verts, hP'.support_eq_verts])
  have hle : (R ⊔ (e P).val).verts.encard ≤ M.verts.encard := by
    rw [hjoin.encard_verts, hM.isMatching.encard_verts]
    exact mul_le_mul_right (hM.le_encard_edgeSet hjoin) 2
  rw [verts_sup, encard_union_eq hdisj, hRv,
    ← M.verts.encard_sdiff_add_encard_inter s] at hle
  have hverts := (ENat.add_le_add_iff_left hfin.encard_lt_top.ne).mp hle
  rw [← hImageCard P, ← hImageCard (e.symm ⟨L, hLs⟩), Equiv.apply_symm_apply]
  apply (ENat.mul_le_mul_left_iff (a := 2) (by decide) (by decide)).mp
  rw [← hP'.encard_verts, ← hL.encard_verts, hLv]
  exact hverts

end SimpleGraph.Subgraph
