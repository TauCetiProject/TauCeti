/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.OMinimal.Dimension.Basic
import TauCeti.ModelTheory.OMinimal.Cell.Chart
import TauCeti.ModelTheory.OMinimal.Cell.Fiber
import TauCeti.ModelTheory.OMinimal.Topology

/-!
# Dimension of the closure of a definable set

Let `S` be an o-minimal structure on a nonempty dense linear order `R` without endpoints. The points
that the closure of a nonempty definable set `A` adds to `A` form a set of smaller dimension than
`A`. In particular `A` and its closure have the same dimension. It follows that a definable map is
continuous outside a definable set of smaller dimension than its domain.

For the proof, suppose that `closure A \ A` contains a cell `E` of dimension `e ≥ dim A`. After
repeating `e` of the coordinates, `E` projects onto an open subset of `Rᵉ`. Consider a cell
decomposition that partitions `A`, and an open cell `D` of the induced decomposition of `Rᵉ` that
contains the projection of a point of `E`. The cells of `A` over `D` have dimension `e`, so they are
closed over `D` (`TauCeti.OMinimalStructure.IsCell.mem_of_mem_closure`), and `closure A \ A` has no
points over `D`.

## Main results

* `TauCeti.OMinimalStructure.dim_closure_diff_lt`: `dim (closure A \ A) < dim A` for nonempty
  definable `A`.
* `TauCeti.OMinimalStructure.dim_closure`: a definable set and its closure have the same dimension.
* `TauCeti.OMinimalStructure.DefinableMapOn.exists_dim_lt_continuousWithinAt`: a map definable on
  `A` is continuous on `A` outside a definable subset of smaller dimension.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 4, §1.
-/

public section

open Set
open scoped Topology

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [DenselyOrdered R]
  [NoMinOrder R] [NoMaxOrder R] [Nonempty R] {S : OMinimalStructure R} {m n : ℕ}
  {A : Set (Fin n → R)}

/-- **The frontier inequality**: the points of the closure of a nonempty definable set outside the
set form a set of smaller dimension (van den Dries, Chapter 4, (1.8)). -/
theorem dim_closure_diff_lt (hA : S.Definable n A) (hne : A.Nonempty) :
    S.dim (closure A \ A) < S.dim A := by
  by_contra! hle
  obtain ⟨d, hd, -⟩ := exists_dim_eq_natCast (S := S) hne
  -- Otherwise `closure A \ A` contains a cell `E` of dimension `e ≥ d`, which projects onto an open
  -- subset of `Rᵉ` through the coordinates `ι`.
  obtain ⟨e, hde, E, hE, hEe⟩ := natCast_le_dim_iff.1 (hd ▸ hle)
  obtain ⟨ι, -, hUcell, hUo, -⟩ := hEe.exists_isOpen_image_comp
  -- Repeat the coordinates `ι` after the coordinates of `Rⁿ`. This embeds `Rⁿ` in `Rᵉ⁺ⁿ`.
  let κ : Fin (e + n) → Fin n := Fin.append id ι ∘ Fin.cast (e.add_comm n)
  have hκι (x : Fin n → R) : (x ∘ κ) ∘ (Fin.addNat · n) = x ∘ ι := by
    ext i
    have : Fin.cast (e.add_comm n) (i.addNat n) = Fin.natAdd n i := by ext; simp
    simp [κ, this]
  have hκ : Function.Surjective κ := fun j =>
    ⟨Fin.cast (n.add_comm e) (Fin.castAdd e j), by simp [κ]⟩
  have hA' := hA.image_comp κ
  obtain ⟨𝒟, h𝒟, hsub⟩ := S.exists_isCellDecomposition fun _ : Unit => hA'
  obtain ⟨_, ⟨D, hD, rfl⟩, hDe, _, ⟨x, hx, rfl⟩, hxD⟩ :=
    h𝒟.image_comp_addNat.exists_isCell_inter_nonempty hUo (hEe.nonempty.image _)
  -- The image of a point `x ∈ E` over an open cell is in the closure of a cell `C` in the image of
  -- `A`, and `C` lies over the same open cell.
  have hxcl : x ∘ κ ∈ closure ((fun x => x ∘ κ) '' A) :=
    image_closure_subset_closure_image (Pi.continuous_precomp κ) (mem_image_of_mem _ (hE hx).1)
  rw [← h𝒟.sUnion_sep_subset fun C hC => hsub C hC (), sUnion_eq_biUnion,
    (h𝒟.finite.subset (sep_subset _ _)).closure_biUnion, mem_iUnion₂] at hxcl
  obtain ⟨C, ⟨hC, hCA⟩, hxC⟩ := hxcl
  have hCD : (fun z => z ∘ (Fin.addNat · n)) '' C = (fun z => z ∘ (Fin.addNat · n)) '' D := by
    obtain ⟨z, hzD, hzC⟩ := mem_closure_iff.1 hxC _
      (hDe.isOpen.preimage (Pi.continuous_precomp (Fin.addNat · n))) (by simpa [hκι] using hxD)
    exact (h𝒟.image_comp_addNat.isPartition.2 _).unique
      ⟨mem_image_of_mem _ hC, mem_image_of_mem _ hzC⟩ ⟨mem_image_of_mem _ hD, hzD⟩
  -- The cell `C` has dimension at most `d ≤ e`, so it is closed over its projection.
  obtain ⟨c, hc⟩ := h𝒟.exists_isCell hC
  have hce : c ≤ e := by
    have := dim_mono (S := S) hCA
    rw [dim_image_comp_of_surjective hκ, hd, hc.dim_eq] at this
    exact (mod_cast this : c ≤ d).trans hde
  have hec : e ≤ c := by
    have := hc.definable.dim_image_comp_le (Fin.addNat · n)
    rw [hCD, hDe.dim_eq, hc.dim_eq] at this
    exact_mod_cast this
  obtain rfl := hce.antisymm hec
  obtain ⟨y, hy, hyx⟩ := hCA (hc.mem_of_mem_closure (hCD ▸ hDe) hxC (hCD ▸ hκι x ▸ hxD))
  exact (hE hx).2 (hκ.injective_comp_right hyx ▸ hy)

/-- The closure of a definable set has the same dimension as the set. -/
theorem dim_closure (hA : S.Definable n A) : S.dim (closure A) = S.dim A := by
  obtain rfl | hne := A.eq_empty_or_nonempty
  · simp
  rw [← union_sdiff_cancel (subset_closure (s := A)), dim_union hA,
    max_eq_left (dim_closure_diff_lt hA hne).le]

/-- **Generic continuity**: a map definable on a nonempty set `A` is continuous on `A` at each point
of `A` outside a definable subset of dimension less than that of `A`. -/
theorem DefinableMapOn.exists_dim_lt_continuousWithinAt {k : ℕ} {f : (Fin n → R) → Fin k → R}
    (hf : S.DefinableMapOn f A) (hne : A.Nonempty) :
    ∃ B ⊆ A, S.Definable n B ∧ S.dim B < S.dim A ∧ ∀ x ∈ A \ B, ContinuousWithinAt f A x := by
  obtain ⟨𝒟, h𝒟, hsub, hcont⟩ :=
    S.exists_isCellDecomposition_continuousOn (fun _ : Unit => hf.definable) hf
  have hfin := h𝒟.finite.subset (sep_subset 𝒟 (· ⊆ A))
  have hA : ⋃ C ∈ {C ∈ 𝒟 | C ⊆ A}, C = A := by
    rw [← sUnion_eq_biUnion, h𝒟.sUnion_sep_subset fun C hC => (hsub C hC).1]
  have hdef : ∀ C ∈ {C ∈ 𝒟 | C ⊆ A}, S.Definable n (closure C \ C) := fun C hC =>
    (h𝒟.definable hC.1).closure.diff (h𝒟.definable hC.1)
  -- The exceptional points are those in the closure of a cell of `A` not containing them.
  refine ⟨A ∩ ⋃ C ∈ {C ∈ 𝒟 | C ⊆ A}, closure C \ C, inter_subset_left,
    hf.definable.inter (Definable.biUnion hfin hdef), ?_, fun x hx => ?_⟩
  · obtain ⟨C, hC, hdim⟩ := exists_dim_biUnion_eq hfin hdef <| by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨C, hC, -⟩ := mem_iUnion₂.1 (hA ▸ hx)
      exact ⟨C, hC⟩
    calc _ ≤ S.dim (closure C \ C) := (dim_mono inter_subset_right).trans hdim.le
      _ < S.dim C := dim_closure_diff_lt (h𝒟.definable hC.1) (h𝒟.nonempty hC.1)
      _ ≤ S.dim A := dim_mono hC.2
  · rw [ContinuousWithinAt, ← hA, nhdsWithin_biUnion hfin]
    simp only [Filter.tendsto_iSup]
    intro C hC
    by_cases hxC : x ∈ C
    · exact hcont C hC.1 hC.2 x hxC
    · exact continuousWithinAt_of_notMem_closure fun hcl =>
        hx.2 ⟨hx.1, mem_biUnion hC ⟨hcl, hxC⟩⟩

end TauCeti.OMinimalStructure
