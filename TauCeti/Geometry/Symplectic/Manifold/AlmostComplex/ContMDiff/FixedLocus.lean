/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.FixedLocus
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff.Topology
import Mathlib.Topology.MetricSpace.Polish

/-!
# Almost complex structures with prescribed values on a set

Transversality arguments for pseudoholomorphic curves perturb the almost complex structure only
away from a prescribed region: near the ends of a symplectic manifold with cylindrical ends, on
closed collars of a boundary, or on a neighbourhood of a seam or of a submanifold where a
structure has already been chosen. The parameter space of such an argument is the set
`TauCeti.ContMDiffAlmostComplexStructure.fixedOn J₀ S` of the `Cⁿ` almost complex structures equal
to a given structure `J₀` at every point of a set `S`. To prescribe the structure near a closed
set `A`, take for `S` an open neighbourhood of `A`; for `S = univ` the set is the single structure
`J₀` (`TauCeti.ContMDiffAlmostComplexStructure.fixedOn_univ`).

It is the preimage, under the endomorphism section, of the closed affine subspace of the sections
equal to that of `J₀` on `S` (`ContMDiffSection.fixedOn`,
`TauCeti.ContMDiffAlmostComplexStructure.fixedOn_eq_preimage`). It is closed for the `Cⁿ` topology
of any covering frame system (`TauCeti.ContMDiffAlmostComplexStructure.isClosed_fixedOn`), so on a
Lindelöf manifold with finite-dimensional model it is completely metrizable and a Baire space
(`TauCeti.ContMDiffAlmostComplexStructure.isCompletelyMetrizableSpace_fixedOn`,
`TauCeti.ContMDiffAlmostComplexStructure.baireSpace_fixedOn`). For a nondegenerate smooth two-form
`σ`, the structures tamed by `σ` and those compatible with `σ` form `G_δ` sets, so their
intersections with `fixedOn J₀ S` are completely metrizable Baire spaces as well
(`TauCeti.SmoothTwoForm.IsNondegenerate.baireSpace_tames_fixedOn`,
`TauCeti.SmoothTwoForm.IsNondegenerate.baireSpace_compatible_fixedOn`). These are the parameter
spaces of tame and of compatible `Cⁿ` structures with prescribed values. Their charts, the Cayley
charts restricted to the sections vanishing on `S`, are in
`TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.FixedLocus`.

The construction adapts the formalization of the Riemannian metrics with prescribed values on a
set, `Bundle.ContMDiffRiemannianMetric.fixedOn` in
`TauCeti.Geometry.Manifold.VectorBundle.Riemannian.FixedLocus`, to almost complex structures.

## Main definitions

* `TauCeti.ContMDiffAlmostComplexStructure.fixedOn J₀ S`: the `Cⁿ` almost complex structures equal
  to `J₀` on `S`.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.fixedOn_eq_preimage`: these are the structures whose
  endomorphism section is equal to that of `J₀` on `S`.
* `TauCeti.ContMDiffAlmostComplexStructure.fixedOn_univ`: prescribing the values everywhere leaves
  only `J₀`.
* `TauCeti.ContMDiffAlmostComplexStructure.isClosed_fixedOn`: `fixedOn J₀ S` is closed in the `Cⁿ`
  topology.
* `TauCeti.ContMDiffAlmostComplexStructure.isCompletelyMetrizableSpace_fixedOn`,
  `TauCeti.ContMDiffAlmostComplexStructure.baireSpace_fixedOn`: on a Lindelöf manifold with
  finite-dimensional model, it is completely metrizable, hence a Baire space.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isCompletelyMetrizableSpace_tames_fixedOn`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.baireSpace_tames_fixedOn`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.isCompletelyMetrizableSpace_compatible_fixedOn`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.baireSpace_compatible_fixedOn`: so are its tame and its
  compatible structures.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.2
  (spaces of almost complex structures of finite regularity).
-/

public section

open Bundle Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {n : ℕ∞}

namespace ContMDiffAlmostComplexStructure

/-! ### Structures with prescribed values on a set -/

/-- The `Cⁿ` almost complex structures equal to the structure `J₀` at every point of the set
`S`. -/
def fixedOn (J₀ : ContMDiffAlmostComplexStructure I n M) (S : Set M) :
    Set (ContMDiffAlmostComplexStructure I n M) :=
  {J | ∀ x ∈ S, J.toEndomorphism x = J₀.toEndomorphism x}

@[simp]
theorem mem_fixedOn {J₀ J : ContMDiffAlmostComplexStructure I n M} {S : Set M} :
    J ∈ fixedOn J₀ S ↔ ∀ x ∈ S, J.toEndomorphism x = J₀.toEndomorphism x :=
  Iff.rfl

theorem self_mem_fixedOn (J₀ : ContMDiffAlmostComplexStructure I n M) (S : Set M) :
    J₀ ∈ fixedOn J₀ S :=
  fun _ _ ↦ rfl

/-- Equality on `S` is symmetric. -/
theorem mem_fixedOn_comm {J₀ J : ContMDiffAlmostComplexStructure I n M} {S : Set M} :
    J ∈ fixedOn J₀ S ↔ J₀ ∈ fixedOn J S :=
  forall₂_congr fun _ _ ↦ eq_comm

/-- The structures equal to `J₀` on `S` are the structures whose endomorphism section is equal to
that of `J₀` on `S`. -/
theorem fixedOn_eq_preimage (J₀ : ContMDiffAlmostComplexStructure I n M) (S : Set M) :
    fixedOn J₀ S =
      toEndomorphism ⁻¹' (ContMDiffSection.fixedOn J₀.toEndomorphism S : Set _) := by
  ext J
  simp

/-- Prescribing the values everywhere leaves only `J₀`. -/
@[simp]
theorem fixedOn_univ (J₀ : ContMDiffAlmostComplexStructure I n M) : fixedOn J₀ univ = {J₀} := by
  ext J
  simp only [mem_fixedOn, mem_univ, true_imp_iff, mem_singleton_iff]
  exact ⟨fun h ↦ toEndomorphism_injective (ContMDiffSection.ext h), fun h _ ↦ h ▸ rfl⟩

@[simp]
theorem fixedOn_empty (J₀ : ContMDiffAlmostComplexStructure I n M) :
    fixedOn J₀ (∅ : Set M) = univ := by
  rw [fixedOn_eq_preimage, ContMDiffSection.fixedOn_empty, AffineSubspace.top_coe, preimage_univ]

theorem fixedOn_antitone (J₀ : ContMDiffAlmostComplexStructure I n M) :
    Antitone (fixedOn J₀ : Set M → Set _) :=
  fun _ _ hST ↦ by
    simp only [fixedOn_eq_preimage]
    exact preimage_mono (SetLike.coe_subset_coe.2 (ContMDiffSection.fixedOn_antitone _ hST))

theorem fixedOn_union (J₀ : ContMDiffAlmostComplexStructure I n M) (S T : Set M) :
    fixedOn J₀ (S ∪ T) = fixedOn J₀ S ∩ fixedOn J₀ T := by
  rw [fixedOn_eq_preimage, ContMDiffSection.fixedOn_union, AffineSubspace.coe_inf, preimage_inter,
    ← fixedOn_eq_preimage, ← fixedOn_eq_preimage]

/-- Any structure equal to `J₀` on `S` prescribes the same values on `S`. -/
theorem fixedOn_eq_of_mem {J₀ J₁ : ContMDiffAlmostComplexStructure I n M} {S : Set M}
    (h : J₁ ∈ fixedOn J₀ S) : fixedOn J₁ S = fixedOn J₀ S := by
  rw [fixedOn_eq_preimage, fixedOn_eq_preimage,
    ContMDiffSection.fixedOn_eq_of_mem (by simpa using h)]

/-! ### Topology -/

variable {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- For a covering frame system, the `Cⁿ` almost complex structures equal to `J₀` on a set form a
closed set in the `Cⁿ` topology. -/
theorem isClosed_fixedOn (hcover : ∀ x, ∃ i, x ∈ U i) (J₀ : ContMDiffAlmostComplexStructure I n M)
    (S : Set M) :
    let _ := frameTopology (n := n) e U hU
    IsClosed (fixedOn J₀ S) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (n := n) e U hU
  rw [fixedOn_eq_preimage]
  exact (ContMDiffSection.isClosed_fixedOn e U hU hcover _ S).preimage
    (isEmbedding_toEndomorphism_frameTopology e U hU).continuous

variable [FiniteDimensional ℝ E] [LindelofSpace M]

/-- On a Lindelöf manifold with finite-dimensional model, the `Cⁿ` almost complex structures equal
to `J₀` on a set form a completely metrizable space for the `Cⁿ` topology of any covering frame
system. -/
theorem isCompletelyMetrizableSpace_fixedOn (hcover : ∀ x, ∃ i, x ∈ U i)
    (J₀ : ContMDiffAlmostComplexStructure I n M) (S : Set M) :
    let _ := frameTopology (n := n) e U hU
    IsCompletelyMetrizableSpace (fixedOn J₀ S) := by
  let _ := frameTopology (n := n) e U hU
  have := isCompletelyMetrizableSpace_frameTopology (n := n) e U hU hcover
  exact (isClosed_fixedOn e U hU hcover J₀ S).isCompletelyMetrizableSpace

/-- **Structures with prescribed values form a Baire space.** On a Lindelöf manifold with
finite-dimensional model, the `Cⁿ` almost complex structures equal to `J₀` on a set form a Baire
space for the `Cⁿ` topology of any covering frame system. -/
theorem baireSpace_fixedOn (hcover : ∀ x, ∃ i, x ∈ U i)
    (J₀ : ContMDiffAlmostComplexStructure I n M) (S : Set M) :
    let _ := frameTopology (n := n) e U hU
    BaireSpace (fixedOn J₀ S) := by
  let _ := frameTopology (n := n) e U hU
  have := isCompletelyMetrizableSpace_fixedOn e U hU hcover J₀ S
  infer_instance

end ContMDiffAlmostComplexStructure

/-! ### Tame and compatible structures with prescribed values -/

namespace SmoothTwoForm.IsNondegenerate

open ContMDiffAlmostComplexStructure

variable {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
  {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  [FiniteDimensional ℝ E] [LindelofSpace M]

/-- On a Lindelöf manifold with finite-dimensional model, the `Cⁿ` almost complex structures tamed
by a nondegenerate smooth two-form and equal to `J₀` on a set form a completely metrizable space
for the `Cⁿ` topology of any covering frame system. -/
theorem isCompletelyMetrizableSpace_tames_fixedOn (hcover : ∀ x, ∃ i, x ∈ U i)
    (J₀ : ContMDiffAlmostComplexStructure I n M) (S : Set M) :
    let _ := frameTopology (n := n) e U hU
    IsCompletelyMetrizableSpace {J : ContMDiffAlmostComplexStructure I n M //
      (∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)) ∧ J ∈ fixedOn J₀ S} := by
  let _ := frameTopology (n := n) e U hU
  -- Metrizability makes the space perfectly normal, which `IsClosed.isGδ` needs below.
  have := isCompletelyMetrizableSpace_frameTopology (n := n) e U hU hcover
  exact IsGδ.isCompletelyMetrizableSpace
    ((isGδ_setOf_tames_frameTopology e U hU hσ hcover).inter
      (isClosed_fixedOn e U hU hcover J₀ S).isGδ)

/-- On a Lindelöf manifold with finite-dimensional model, the `Cⁿ` almost complex structures
compatible with a nondegenerate smooth two-form and equal to `J₀` on a set form a completely
metrizable space for the `Cⁿ` topology of any covering frame system. -/
theorem isCompletelyMetrizableSpace_compatible_fixedOn (hcover : ∀ x, ∃ i, x ∈ U i)
    (J₀ : ContMDiffAlmostComplexStructure I n M) (S : Set M) :
    let _ := frameTopology (n := n) e U hU
    IsCompletelyMetrizableSpace {J : ContMDiffAlmostComplexStructure I n M //
      (∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)) ∧
        J ∈ fixedOn J₀ S} := by
  let _ := frameTopology (n := n) e U hU
  -- Metrizability makes the space perfectly normal, which `IsClosed.isGδ` needs below.
  have := isCompletelyMetrizableSpace_frameTopology (n := n) e U hU hcover
  exact IsGδ.isCompletelyMetrizableSpace
    ((isGδ_setOf_compatible_frameTopology e U hU hσ hcover).inter
      (isClosed_fixedOn e U hU hcover J₀ S).isGδ)

/-- **Tame structures with prescribed values form a Baire space.** On a Lindelöf manifold with
finite-dimensional model, the `Cⁿ` almost complex structures tamed by a nondegenerate smooth
two-form and equal to `J₀` on a set form a Baire space for the `Cⁿ` topology of any covering frame
system. -/
theorem baireSpace_tames_fixedOn (hcover : ∀ x, ∃ i, x ∈ U i)
    (J₀ : ContMDiffAlmostComplexStructure I n M) (S : Set M) :
    let _ := frameTopology (n := n) e U hU
    BaireSpace {J : ContMDiffAlmostComplexStructure I n M //
      (∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)) ∧ J ∈ fixedOn J₀ S} := by
  let _ := frameTopology (n := n) e U hU
  have := isCompletelyMetrizableSpace_tames_fixedOn hσ e U hU hcover J₀ S
  infer_instance

/-- **Compatible structures with prescribed values form a Baire space.** On a Lindelöf manifold
with finite-dimensional model, the `Cⁿ` almost complex structures compatible with a nondegenerate
smooth two-form and equal to `J₀` on a set form a Baire space for the `Cⁿ` topology of any covering
frame system. -/
theorem baireSpace_compatible_fixedOn (hcover : ∀ x, ∃ i, x ∈ U i)
    (J₀ : ContMDiffAlmostComplexStructure I n M) (S : Set M) :
    let _ := frameTopology (n := n) e U hU
    BaireSpace {J : ContMDiffAlmostComplexStructure I n M //
      (∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)) ∧
        J ∈ fixedOn J₀ S} := by
  let _ := frameTopology (n := n) e U hU
  have := isCompletelyMetrizableSpace_compatible_fixedOn hσ e U hU hcover J₀ S
  infer_instance

end SmoothTwoForm.IsNondegenerate

end TauCeti
