/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.MayerVietoris
public import TauCeti.Geometry.Manifold.SmoothGoodCover.HomotopyOperator

import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.Map
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Order.SupClosed

/-!
# De Rham cohomology of finite unions of members of a smooth good cover

Let `C` be a smooth good cover of a manifold `M` (`TauCeti.SmoothGoodCover`). Every nonempty finite
intersection `W` of its members is smoothly contractible, so its de Rham cohomology vanishes in
positive degrees (`TauCeti.SmoothGoodCover.subsingleton_deRhamCohomology_inf`), by the homotopy
operator of the cover, and is one-dimensional in degree zero, since `W` is connected. Hence it is
finite-dimensional in every degree
(`TauCeti.SmoothGoodCover.finiteDimensional_deRhamCohomology_inf`).

The Mayer–Vietoris sequence carries finite-dimensionality from two open sets `U`, `V` and their
intersection to `U ∪ V`: `H^0(U ∪ V)` embeds into `H^0(U) × H^0(V)`, and `H^(k+1)(U ∪ V)` sits
between `H^k(U ∩ V)` and `H^(k+1)(U) × H^(k+1)(V)`. The intersection of a finite union of members
with a further member is again a finite union of finite intersections, so on a Hausdorff
`σ`-compact manifold every finite union of members of `C` has finite-dimensional de Rham
cohomology in every degree
(`TauCeti.SmoothGoodCover.finiteDimensional_deRhamCohomology_finsetSup`). This is the classical
statement that a manifold with a finite good cover has finite-dimensional de Rham cohomology.

Every compact subset `K` of a Hausdorff boundaryless manifold, second countable or not, lies in
such a finite union for a good cover of a second countable open neighbourhood of `K`. So `K` has a
second countable open neighbourhood whose de Rham cohomology is finite-dimensional in every degree
(`TauCeti.exists_opens_finiteDimensional_deRhamCohomology`), although the cohomology of `M` itself
need not be.

## Main results

* `TauCeti.SmoothGoodCover.finiteDimensional_deRhamCohomology_inf`: the de Rham cohomology of a
  nonempty finite intersection of members of a smooth good cover is finite-dimensional.
* `TauCeti.SmoothGoodCover.finiteDimensional_deRhamCohomology_finsetSup`: so is the de Rham
  cohomology of a finite union of members.
* `TauCeti.exists_opens_finiteDimensional_deRhamCohomology`: every compact set has a second
  countable open neighbourhood with finite-dimensional de Rham cohomology.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, Springer, 1982,
  §5 (Proposition 5.3.1: a manifold with a finite good cover has finite-dimensional cohomology).
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothGoodCover

variable (C : SmoothGoodCover I (M := M))

omit [FiniteDimensional ℝ E] in
/-- **The Poincaré lemma on a smooth good cover.** On a nonempty finite intersection of members of
a smooth good cover, every closed form of positive degree is exact: the de Rham cohomology vanishes
in positive degrees. -/
theorem subsingleton_deRhamCohomology_inf (s : Finset C.Index) (hs : s.Nonempty)
    (hW : ((s.inf C.openSet : Opens M) : Set M).Nonempty) (k : ℕ) :
    Subsingleton (deRhamCohomology I ↥(s.inf C.openSet) (k + 1)) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I (k + 1) c
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_succ, LinearMap.mem_range]
  -- The homotopy operator of the cover gives a smooth primitive.
  have hK : IsSmoothForm I (⊤ : ℕ∞) (C.homotopyOperator s hs hW φ.val.val) :=
    C.isSmoothForm_homotopyOperator s hs hW φ.val.isSmoothForm
  refine ⟨⟨_, hK.mem_smoothBundleForms⟩, Subtype.ext ?_⟩
  rw [mextDerivₗ_apply]
  exact C.mextDeriv_homotopyOperator s hs hW (φ.val.isSmoothForm.of_le (by simp))
    ((mem_closedForms I _).mp φ.property)

omit [FiniteDimensional ℝ E] in
/-- The de Rham cohomology of a nonempty finite intersection of members of a smooth good cover is
finite-dimensional in every degree: one-dimensional in degree zero if the intersection is nonempty,
since it is connected, and zero otherwise. -/
theorem finiteDimensional_deRhamCohomology_inf (s : Finset C.Index) (hs : s.Nonempty) (k : ℕ) :
    FiniteDimensional ℝ (deRhamCohomology I ↥(s.inf C.openSet) k) := by
  rcases ((s.inf C.openSet : Opens M) : Set M).eq_empty_or_nonempty with hW | hW
  · have : IsEmpty ↥(s.inf C.openSet) := isEmpty_coe_sort.mpr hW
    have := (deRhamCohomology.mk_surjective I (M := ↥(s.inf C.openSet)) k).subsingleton
    infer_instance
  cases k with
  | zero =>
    have : ConnectedSpace ↥(s.inf C.openSet) :=
      isConnected_iff_connectedSpace.mp (C.isConnected_inf s hs hW)
    exact Module.finite_of_finrank_pos (by rw [finrank_deRhamCohomology_zero]; exact one_pos)
  | succ k =>
    have := C.subsingleton_deRhamCohomology_inf s hs hW k
    infer_instance

/-- **A finite good cover has finite-dimensional de Rham cohomology.** On a Hausdorff `σ`-compact
manifold, the de Rham cohomology of a finite union of members of a smooth good cover is
finite-dimensional in every degree. -/
theorem finiteDimensional_deRhamCohomology_finsetSup [T2Space M] [SigmaCompactSpace M]
    (t : Finset C.Index) (k : ℕ) :
    FiniteDimensional ℝ (deRhamCohomology I ↥(t.sup C.openSet) k) := by
  classical
  let P : Opens M → Prop := fun U ↦ ∀ k, FiniteDimensional ℝ (deRhamCohomology I U k)
  -- The nonempty finite intersections of members, closed under intersection.
  let B : Set (Opens M) := {U | ∃ s : Finset C.Index, s.Nonempty ∧ s.inf C.openSet = U}
  have hB : InfClosed B := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', -, rfl⟩
    exact ⟨s ∪ s', hs.mono Finset.subset_union_left, Finset.inf_union⟩
  have hbot : P ⊥ := fun k ↦
    have : IsEmpty ↥(⊥ : Opens M) := ⟨fun ⟨_, hx⟩ ↦ by simp at hx⟩
    have := (deRhamCohomology.mk_surjective I (M := ↥(⊥ : Opens M)) k).subsingleton
    inferInstance
  have hbase : ∀ U ∈ B, P U := by
    rintro _ ⟨s, hs, rfl⟩ k
    exact C.finiteDimensional_deRhamCohomology_inf s hs k
  -- The Mayer–Vietoris sequence passes finite-dimensionality to unions.
  have hsup (U V : Opens M) (hU : P U) (hV : P V) (hUV : P (U ⊓ V)) : P (U ⊔ V) := by
    intro k
    cases k with
    | zero =>
      have := hU 0
      have := hV 0
      exact FiniteDimensional.of_injective _
        (deRhamCohomology.mayerVietorisToProd_zero_injective U V)
    | succ k =>
      -- `H^(k+1)(U ⊔ V)` sits between `H^k(U ⊓ V)` and the image of `H^(k+1)(U) × H^(k+1)(V)`.
      have := hUV k
      have := hU (k + 1)
      have := hV (k + 1)
      let g := deRhamCohomology.mayerVietorisToProd I U V (k + 1)
      exact Module.Finite.of_exact (g := g.rangeRestrict)
        (LinearMap.exact_iff.mpr ((LinearMap.ker_rangeRestrict g).trans
          (LinearMap.exact_iff.mp (deRhamCohomology.exact_mayerVietorisδ_toProd U V k))))
        g.surjective_rangeRestrict
  have h := finset_sup_of_inf_closed P hB hbot hbase hsup (t.image C.openSet) fun U hU ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨{i}, Finset.singleton_nonempty i, Finset.inf_singleton⟩
  rw [Finset.sup_image, Function.id_comp] at h
  exact h k

end SmoothGoodCover

/-- Every compact subset of a Hausdorff boundaryless manifold with a second countable topology
lies in a finite union of members of a smooth good cover. -/
private theorem exists_opens_finiteDimensional_deRhamCohomology_of_secondCountable [T2Space M]
    [SecondCountableTopology M] [I.Boundaryless] {K : Set M} (hK : IsCompact K) :
    ∃ W : Opens M, K ⊆ W ∧ ∀ k, FiniteDimensional ℝ (deRhamCohomology I W k) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨C, -⟩ := exists_smoothGoodCover_refining I (M := M) (fun _ : Unit ↦ (⊤ : Opens M))
    fun _ ↦ ⟨(), trivial⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i ↦ (C.openSet i : Set M))
    (fun i ↦ (C.openSet i).isOpen) fun x _ ↦ mem_iUnion.mpr (C.covers x)
  refine ⟨t.sup C.openSet, fun x hx ↦ ?_, C.finiteDimensional_deRhamCohomology_finsetSup t⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
  exact Finset.le_sup (f := C.openSet) hi hxi

/-- **Finite-dimensional neighbourhoods of compact sets.** Every compact subset `K` of a Hausdorff
boundaryless manifold has a second countable open neighbourhood whose de Rham cohomology is
finite-dimensional in every degree. The manifold need not be second countable: `K` lies in a
second countable open set, a finite union of chart domains, and there in a finite union of members
of a smooth good cover. -/
theorem exists_opens_finiteDimensional_deRhamCohomology [T2Space M] [I.Boundaryless] {K : Set M}
    (hK : IsCompact K) :
    ∃ W : Opens M, K ⊆ W ∧ SecondCountableTopology W ∧
      ∀ k, FiniteDimensional ℝ (deRhamCohomology I W k) := by
  have : SecondCountableTopology H := I.secondCountableTopology
  -- A finite union `U` of chart domains covering `K` is second countable.
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : M ↦ (chartAt H x).source)
    (fun x ↦ (chartAt H x).open_source) fun x _ ↦ mem_iUnion.mpr ⟨x, mem_chart_source H x⟩
  let U : Opens M := ⨆ x ∈ t, ⟨(chartAt H x).source, (chartAt H x).open_source⟩
  have hKU : K ⊆ U := by simpa [U] using ht
  have : SecondCountableTopology U := by
    refine ChartedSpace.secondCountable_of_countable_cover H (s := Subtype.val ⁻¹' (t : Set M))
      ?_ ((t.countable_toSet.preimage Subtype.val_injective))
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨x, hx, hyx⟩ : ∃ x ∈ t, (y : M) ∈ (chartAt H x).source := by
      simpa [U] using y.property
    refine mem_iUnion₂.mpr ⟨⟨x, ?_⟩, hx, ?_⟩
    · exact (le_iSup₂ (f := fun x (_ : x ∈ t) ↦
        (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : Opens M)) x hx)
        (mem_chart_source H x)
    · simpa [Opens.chartAt_eq] using hyx
  -- A neighbourhood of `K` in `U` with finite-dimensional cohomology, read as an open set of `M`.
  obtain ⟨W₀, hKW₀, hW₀⟩ := exists_opens_finiteDimensional_deRhamCohomology_of_secondCountable
    (M := U) (I := I) (K := Subtype.val ⁻¹' K)
    (Subtype.isCompact_iff.mpr (by
      rwa [image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hKU hx⟩, rfl⟩]))
  let f : W₀ → M := fun y ↦ ((y : U) : M)
  have hf : IsLocalDiffeomorph I I ∞ f := fun y ↦
    IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_subtype_val (U := W₀) y)
      (hg := isLocalDiffeomorph_subtype_val (U := U) (y : U))
  have hinj : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  let Φ : W₀ ≃ₘ⟮I, I⟯ hf.image := hf.diffeomorphOfInjective hinj
  refine ⟨hf.image, fun x hx ↦ ?_, Φ.symm.toHomeomorph.secondCountableTopology, fun k ↦
    have := hW₀ k
    Module.Finite.equiv (deRhamCohomology.equivOfDiffeomorph Φ.symm k)⟩
  have hx' : x ∈ range f := ⟨⟨⟨x, hKU hx⟩, hKW₀ hx⟩, rfl⟩
  rw [← hf.image_coe] at hx'
  exact hx'

end TauCeti
