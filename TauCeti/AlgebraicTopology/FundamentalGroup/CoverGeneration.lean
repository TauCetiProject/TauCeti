/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.CoverGeneration

/-!
# Covers with path-connected overlaps generate the fundamental group

Let `U : ι → Set X` be a family of sets containing `x` whose interiors cover `X`. If `U i ∩ U j` is
path connected whenever `i ≠ j`, the images of the groups `π₁(U i, x)` generate `π₁(X, x)`. This is
the surjectivity half of the Seifert--van Kampen theorem. The individual sets `U i` can be
disconnected.

The overlap hypothesis is essential. The circle is the union of two simply connected open arcs
whose intersection has two components.

## Main results

* `TauCeti.FundamentalGroup.iSup_range_map_subtypeVal_eq_top` gives the result for a family.
* `TauCeti.FundamentalGroup.range_map_subtypeVal_sup_eq_top` specializes it to two sets.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 1.20, the proof that
  the map `Φ` is surjective.
* R. Brown, *Topology and Groupoids*, Section 6.7.
-/

public section

open CategoryTheory Set Topology
open FundamentalGroupoid (mk fromPath inv_fromPath_mk id_eq_path_refl)

namespace TauCeti.FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {x : X}

section Family

variable {ι : Type*} {U : ι → Set X}
variable (hU : ∀ y, ∃ i, U i ∈ 𝓝 y) (hx : ∀ i, x ∈ U i)
variable (hpc : Pairwise fun i j ↦ IsPathConnected (U i ∩ U j))

/-- A loop in one member of the family represents an element of the generated subgroup. -/
private theorem fromPath_mem_iSup_range {i : ι} (γ : Path x x) (hγ : range γ ⊆ U i) :
    FundamentalGroup.fromPath ⟦γ⟧ ∈
      (⨆ i, (FundamentalGroup.map (ContinuousMap.subtypeVal (U i)) ⟨x, hx i⟩).range :
        Subgroup (FundamentalGroup X x)) := by
  refine Subgroup.mem_iSup_of_mem i ⟨FundamentalGroup.fromPath
    ⟦γ.codRestrict (x := ⟨x, hx i⟩) (y := ⟨x, hx i⟩) (range_subset_iff.mp hγ)⟧, ?_⟩
  simp only [Path.Homotopic.Quotient.mk''_eq_mk]
  rw [map_fromPath]
  exact congrArg (fun q ↦ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
    (Path.map_codRestrict (x := ⟨x, hx i⟩) (y := ⟨x, hx i⟩) γ _)

/-- A path class from `x` factors as a loop in the generated subgroup followed by a path in
one member of the family. -/
private def HasFactorization {c : FundamentalGroupoid X} (f : mk x ⟶ c) : Prop :=
  ∃ (i : ι) (α : Path x c.as), range α ⊆ U i ∧
    ∃ g ∈ (⨆ i, (FundamentalGroup.map (ContinuousMap.subtypeVal (U i)) ⟨x, hx i⟩).range :
      Subgroup (FundamentalGroup X x)), f = g.asHom ≫ fromPath ⟦α⟧

variable {hx}

include hpc in
/-- Appending a path inside a single member preserves the factorization. -/
private theorem HasFactorization.comp_path {a b : X} {f : mk x ⟶ mk a}
    (hf : HasFactorization hx f) {j : ι} (δ : Path a b) (hδ : range δ ⊆ U j) :
    HasFactorization hx (f ≫ fromPath ⟦δ⟧) := by
  obtain ⟨i, α, hα, g, hg, rfl⟩ := hf
  -- At a change of sets, use a path σ in the overlap. Within one set α itself works.
  have hjoin : JoinedIn (U i ∩ U j) x a := by
    by_cases hij : i = j
    · subst j
      rw [inter_self]
      exact ⟨α, range_subset_iff.mp hα⟩
    exact (hpc hij).joinedIn x ⟨hx i, hx j⟩ a ⟨hα α.target_mem_range, hδ δ.source_mem_range⟩
  obtain ⟨σ, hσ⟩ := hjoin
  have hσ' : range σ ⊆ U i ∩ U j := range_subset_iff.mpr hσ
  -- Split α ≫ δ as (α ≫ σ⁻¹) ≫ (σ ≫ δ), with the first loop in U i and the tail in U j.
  have hloop := fromPath_mem_iSup_range hx (i := i) (α.trans σ.symm) (by
    rw [Path.trans_range, Path.symm_range]
    exact union_subset hα (hσ'.trans inter_subset_left))
  refine ⟨j, σ.trans δ, ?_, _, Subgroup.mul_mem _ hloop hg, ?_⟩
  · rw [Path.trans_range]
    exact union_subset (hσ'.trans inter_subset_right) hδ
  have htrans {u v w : X} (p : Path u v) (q : Path v w) :
      fromPath ⟦p.trans q⟧ = fromPath ⟦p⟧ ≫ fromPath ⟦q⟧ := by
    rw [FundamentalGroupoid.comp_eq]
    exact Path.Homotopic.Quotient.mk_trans p q
  -- The group constructor wraps the groupoid arrow in End.of.
  have hasHom (p : Path x x) : (FundamentalGroup.fromPath ⟦p⟧).asHom = fromPath ⟦p⟧ :=
    End.homEquiv.apply_symm_apply (fromPath ⟦p⟧)
  rw [End.mul_asHom, hasHom, htrans α σ.symm, htrans σ δ]
  simp only [Path.Homotopic.Quotient.mk''_eq_mk, ← inv_fromPath_mk, Category.assoc,
    IsIso.inv_hom_id_assoc]

variable (hx)

include hU hpc in
/-- **Generation half of the Seifert--van Kampen theorem.** If the interiors of the sets `U i`
cover `X`, every `U i` contains `x`, and the intersections of distinct members are path connected,
then the inclusion images of the groups `π₁(U i, x)` generate `π₁(X, x)`. -/
@[simp]
theorem iSup_range_map_subtypeVal_eq_top :
    (⨆ i, (FundamentalGroup.map (ContinuousMap.subtypeVal (U i)) ⟨x, hx i⟩).range :
      Subgroup (FundamentalGroup X x)) = ⊤ := by
  refine eq_top_iff.2 fun γ _ ↦ ?_
  -- Induct on the arrow appended to a path from x. The equivalence handles inversion.
  have hγ := FundamentalGroupoid.hom_induction hU
    (motive := fun c _ f ↦ ∀ p : mk x ⟶ c, HasFactorization hx p ↔ HasFactorization hx (p ≫ f))
    (fun c d f hf p ↦ by simpa [Groupoid.inv_eq_inv] using (hf (p ≫ inv f)).symm)
    (fun c d e f g hf hg p ↦ by simpa using (hf p).trans (hg (p ≫ f)))
    (fun i a b δ hδ p ↦ by
      have hδ' : range δ ⊆ U i := range_subset_iff.mpr hδ
      refine ⟨fun hp ↦ hp.comp_path hpc δ hδ', fun hp ↦ ?_⟩
      have h := hp.comp_path hpc δ.symm (by rwa [Path.symm_range])
      simpa only [Path.Homotopic.Quotient.mk''_eq_mk, ← inv_fromPath_mk, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id] using h)
    γ.asHom (𝟙 _)
  obtain ⟨i, -⟩ := hU x
  have hid : HasFactorization hx (𝟙 (mk x)) := by
    refine ⟨i, Path.refl x, ?_, 1, Subgroup.one_mem _, ?_⟩
    · rw [Path.refl_range]
      exact singleton_subset_iff.mpr (hx i)
    rw [End.one_asHom, Category.id_comp]
    exact id_eq_path_refl _
  rw [Category.id_comp] at hγ
  obtain ⟨j, α, hα, g, hg, heq⟩ := hγ.mp hid
  -- The remaining path now ends at x, so its class supplies the final loop factor.
  have hprod : γ = FundamentalGroup.fromPath ⟦α⟧ * g := by
    apply End.ext
    rw [End.mul_asHom]
    -- The projection of FundamentalGroup.fromPath is the same groupoid arrow as in heq.
    exact heq
  rw [hprod]
  exact Subgroup.mul_mem _ (fromPath_mem_iSup_range hx α hα) hg

end Family

/-- **Generation half of the Seifert--van Kampen theorem for two sets.** If the interiors of
`A` and `B` cover `X` and their intersection is path connected and contains `x`, the inclusion
images of `π₁(A, x)` and `π₁(B, x)` generate `π₁(X, x)`. -/
@[simp]
theorem range_map_subtypeVal_sup_eq_top {A B : Set X} (hAB : interior A ∪ interior B = univ)
    (hAB' : IsPathConnected (A ∩ B)) (hxA : x ∈ A) (hxB : x ∈ B) :
    ((FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩).range ⊔
        (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩).range :
      Subgroup (FundamentalGroup X x)) = ⊤ := by
  have hx : ∀ b : Bool, x ∈ bif b then A else B := fun b ↦ by cases b <;> assumption
  have h := iSup_range_map_subtypeVal_eq_top (U := fun b : Bool ↦ bif b then A else B) (x := x)
    (fun y ↦ by
      rcases (hAB ▸ mem_univ y : y ∈ interior A ∪ interior B) with hy | hy
      exacts [⟨true, mem_interior_iff_mem_nhds.1 hy⟩, ⟨false, mem_interior_iff_mem_nhds.1 hy⟩])
    hx (by simp [Pairwise, Bool.forall_bool, inter_comm B A, hAB'])
  refine eq_top_iff.2 (h.ge.trans (iSup_le fun b ↦ ?_))
  cases b
  exacts [le_sup_right, le_sup_left]

end TauCeti.FundamentalGroup
