/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Topology
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Chart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff.Topology

/-!
# The Cayley charts of almost complex structures are homeomorphisms

Let `J₀` be a `Cⁿ` almost complex structure on a manifold `M` with finite-dimensional model. The
Cayley chart `TauCeti.ContMDiffAlmostComplexStructure.cayleyEquiv` identifies the `J₀`-antilinear
`Cⁿ` sections `η` of `End(TM)` with `1 + η` invertible everywhere with the `Cⁿ` almost complex
structures `J` with `J₀ + J` invertible everywhere, through `η ↦ (1 + η)⁻¹ J₀ (1 + η)` and its
inverse `J ↦ (J₀ - J)(J₀ + J)⁻¹`. This file proves that the chart is a homeomorphism for the `Cⁿ`
topologies: the compact derivative topology `ContMDiffSection.frameTopology` on sections and the
induced topology `TauCeti.ContMDiffAlmostComplexStructure.frameTopology` on structures, in any
covering frame system of `End(TM)`
(`TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_cayleyEquiv_frameTopology`). So do its
restrictions to the structures tamed by, and to those compatible with, a nondegenerate two-form
`σ` with which `J₀` is compatible
(`TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_tameCayleyEquiv_frameTopology`,
`TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_compatibleCayleyEquiv_frameTopology`). These
are the charts of the spaces of tame and of compatible `Cⁿ` almost complex structures used as
parameter spaces in transversality arguments.

Both maps of the chart are fibrewise operations on tangent endomorphisms that commute with
conjugation and are analytic on the open sets where they are defined
(`TauCeti.analyticAt_uncurry_cayleyParam`, `TauCeti.analyticAt_uncurry_cayleyCoord`), so they are
continuous Nemytskii operators on sections
(`ContMDiffSection.continuous_frameTopology_of_apply_eq_hom`). They are continuous jointly in the
base structure `J₀` and in the section or the structure they are applied to
(`TauCeti.ContMDiffAlmostComplexStructure.continuous_cayleyParam_frameTopology`,
`TauCeti.ContMDiffAlmostComplexStructure.continuous_cayleyCoord_frameTopology`).

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.continuous_cayleyParam_frameTopology`,
  `TauCeti.ContMDiffAlmostComplexStructure.continuous_cayleyCoord_frameTopology`: the Cayley
  parametrization and the Cayley coordinate are jointly continuous.
* `TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_cayleyEquiv_frameTopology`: the Cayley
  chart is a homeomorphism.
* `TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_tameCayleyEquiv_frameTopology`,
  `TauCeti.ContMDiffAlmostComplexStructure.isHomeomorph_compatibleCayleyEquiv_frameTopology`: so
  are its restrictions to tame and to compatible structures.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 3.2 and Appendix B (the Banach manifolds of almost
  complex structures of finite regularity and their charts).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace ContMDiffAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞}
  {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-! ### Continuity of the Cayley parametrization and of the Cayley coordinate -/

/-- **The Cayley parametrization is continuous**, jointly in the base structure and the section,
for the `Cⁿ` topologies of a covering frame system: for continuous families `J₀ p` of `Cⁿ` almost
complex structures and `η p` of `Cⁿ` sections of `End(TM)` with `1 + η p` invertible everywhere,
the structures `(1 + η p)⁻¹ J₀ p (1 + η p)` depend continuously on `p`. -/
theorem continuous_cayleyParam_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    {X : Type*} [TopologicalSpace X] {J₀ : X → ContMDiffAlmostComplexStructure I n M}
    {η : X → ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x}
    (hη : ∀ p x, IsUnit (1 + η p x)) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    Continuous J₀ → Continuous η → Continuous fun p ↦ (J₀ p).cayleyParam (η p) (hη p) := by
  intro _ _ hJ₀ hηc
  refine (continuous_frameTopology_iff e U hU).mpr ?_
  refine ContMDiffSection.continuous_frameTopology_of_apply_eq_hom e U hU hcover
    (g := Function.uncurry TauCeti.cayleyParam) (O := {q | IsUnit (1 + q.2)})
    (Units.isOpen.preimage (continuous_const.add continuous_snd))
    (fun q hq ↦ (analyticAt_uncurry_cayleyParam (𝕜 := ℝ) hq).contDiffAt.contDiffWithinAt)
    (fun L a b h ↦ by
      simpa only [Set.mem_ofPred_eq, map_add, map_one] using h.map L.conjContinuousAlgEquiv)
    (fun L a b ↦ map_cayleyParam L.conjContinuousAlgEquiv a b)
    ((isEmbedding_toEndomorphism_frameTopology e U hU).continuous.comp hJ₀) hηc hη
    fun p x ↦ cayleyParam_toEndomorphism_apply (hη p) x

/-- **The Cayley coordinate is continuous**, jointly in the two structures, for the `Cⁿ` topologies
of a covering frame system: for continuous families `J₀ p` and `J p` of `Cⁿ` almost complex
structures with `J₀ p + J p` invertible everywhere, the sections `(J₀ p - J p)(J₀ p + J p)⁻¹` of
`End(TM)` depend continuously on `p`. -/
theorem continuous_cayleyCoord_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    {X : Type*} [TopologicalSpace X] {J₀ J : X → ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ p x, IsUnit ((J₀ p).toEndomorphism x + (J p).toEndomorphism x)) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    Continuous J₀ → Continuous J → Continuous fun p ↦ (J₀ p).cayleyCoord (J p) (hJ p) := by
  intro _ _ hJ₀ hJc
  have hemb := (isEmbedding_toEndomorphism_frameTopology (n := n) e U hU).continuous
  exact ContMDiffSection.continuous_frameTopology_of_apply_eq_hom e U hU hcover
    (g := Function.uncurry TauCeti.cayleyCoord) (O := {q | IsUnit (q.1 + q.2)})
    (Units.isOpen.preimage (continuous_fst.add continuous_snd))
    (fun q hq ↦ (analyticAt_uncurry_cayleyCoord (𝕜 := ℝ) hq).contDiffAt.contDiffWithinAt)
    (fun L a b h ↦ by
      simpa only [Set.mem_ofPred_eq, map_add] using h.map L.conjContinuousAlgEquiv)
    (fun L a b ↦ map_cayleyCoord L.conjContinuousAlgEquiv a b)
    (hemb.comp hJ₀) (hemb.comp hJc) hJ fun p x ↦ cayleyCoord_apply (hJ p) x

/-! ### The Cayley charts are homeomorphisms -/

/-- **The Cayley chart is a homeomorphism** for the `Cⁿ` topologies of a covering frame system of
`End(TM)`, on a manifold with finite-dimensional model. -/
theorem isHomeomorph_cayleyEquiv_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    (J₀ : ContMDiffAlmostComplexStructure I n M) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    IsHomeomorph J₀.cayleyEquiv := by
  intro _ _
  have h₁ : Continuous fun η ↦ (J₀.cayleyEquiv η : ContMDiffAlmostComplexStructure I n M) :=
    (continuous_cayleyParam_frameTopology e U hU hcover (J₀ := fun _ ↦ J₀) (η := Subtype.val)
      (fun η ↦ η.property.2) continuous_const continuous_subtypeVal).congr
        fun η ↦ (coe_cayleyEquiv_apply η).symm
  have h₂ : Continuous fun J ↦ (J₀.cayleyEquiv.symm J : ContMDiffSection I (E →L[ℝ] E) n
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) :=
    (continuous_cayleyCoord_frameTopology e U hU hcover (J₀ := fun _ ↦ J₀) (J := Subtype.val)
      (fun J ↦ J.property) continuous_const continuous_subtypeVal).congr
        fun J ↦ (coe_cayleyEquiv_symm_apply J).symm
  exact (Homeomorph.mk J₀.cayleyEquiv (h₁.subtype_mk fun η ↦ (J₀.cayleyEquiv η).property)
    (h₂.subtype_mk fun J ↦ (J₀.cayleyEquiv.symm J).property)).isHomeomorph

variable {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

/-- **The Cayley chart of tame structures is a homeomorphism** for the `Cⁿ` topologies of a
covering frame system of `End(TM)`, on a manifold with finite-dimensional model. -/
theorem isHomeomorph_tameCayleyEquiv_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    (J₀ : ContMDiffAlmostComplexStructure I n M)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x)) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    IsHomeomorph (J₀.tameCayleyEquiv hσ h₀) := by
  intro _ _
  have h₁ : Continuous fun η ↦
      (J₀.tameCayleyEquiv hσ h₀ η : ContMDiffAlmostComplexStructure I n M) := by
    refine Continuous.congr ?_ fun η ↦ (coe_tameCayleyEquiv_apply hσ h₀ η).symm
    exact continuous_cayleyParam_frameTopology e U hU hcover _ continuous_const
      continuous_subtypeVal
  have h₂ : Continuous fun J ↦ ((J₀.tameCayleyEquiv hσ h₀).symm J : ContMDiffSection I
      (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) := by
    refine Continuous.congr ?_ fun J ↦ (coe_tameCayleyEquiv_symm_apply hσ h₀ J).symm
    exact continuous_cayleyCoord_frameTopology e U hU hcover _ continuous_const
      continuous_subtypeVal
  exact (Homeomorph.mk (J₀.tameCayleyEquiv hσ h₀)
    (h₁.subtype_mk fun η ↦ (J₀.tameCayleyEquiv hσ h₀ η).property)
    (h₂.subtype_mk fun J ↦ ((J₀.tameCayleyEquiv hσ h₀).symm J).property)).isHomeomorph

/-- **The Cayley chart of compatible structures is a homeomorphism** for the `Cⁿ` topologies of a
covering frame system of `End(TM)`, on a manifold with finite-dimensional model. -/
theorem isHomeomorph_compatibleCayleyEquiv_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    (J₀ : ContMDiffAlmostComplexStructure I n M)
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x)) :
    let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (n := n) e U hU
    IsHomeomorph (J₀.compatibleCayleyEquiv hσ h₀) := by
  intro _ _
  have h₁ : Continuous fun η ↦
      (J₀.compatibleCayleyEquiv hσ h₀ η : ContMDiffAlmostComplexStructure I n M) := by
    refine Continuous.congr ?_ fun η ↦ (coe_compatibleCayleyEquiv_apply hσ h₀ η).symm
    exact continuous_cayleyParam_frameTopology e U hU hcover _ continuous_const
      continuous_subtypeVal
  have h₂ : Continuous fun J ↦ ((J₀.compatibleCayleyEquiv hσ h₀).symm J : ContMDiffSection I
      (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) := by
    refine Continuous.congr ?_ fun J ↦ (coe_compatibleCayleyEquiv_symm_apply hσ h₀ J).symm
    exact continuous_cayleyCoord_frameTopology e U hU hcover _ continuous_const
      continuous_subtypeVal
  exact (Homeomorph.mk (J₀.compatibleCayleyEquiv hσ h₀)
    (h₁.subtype_mk fun η ↦ (J₀.compatibleCayleyEquiv hσ h₀ η).property)
    (h₂.subtype_mk fun J ↦ ((J₀.compatibleCayleyEquiv hσ h₀).symm J).property)).isHomeomorph

end ContMDiffAlmostComplexStructure

end TauCeti
