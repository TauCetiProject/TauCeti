/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CircleTimesSphere.FirstHomology
public import TauCeti.LowDimTopology.Heegaard.DehnFilling.SecondHomology
import TauCeti.LowDimTopology.Heegaard.Balanced
import TauCeti.LowDimTopology.Heegaard.Periodic.Lattice

/-!
# The periodic domains of the diagram of `S¹ × S²` and the second homology of `S¹ × S²`

The incidence data `TauCeti.HeegaardRegionSystem.circleTimesSphere r` records the genus-one
diagram of `S¹ × S²` drawn on the torus `T² = ℝ² / ℤ²`: the circle `α` is `y = 0`, the circle `β`
is the graph of `y = ε sin (2π x)`, isotopic to `α`, and the basepoint lies in the region `r`. Its
periodic domains, the domains avoiding the basepoint whose boundary is `a α + b β`, are the
multiples of a single one (`TauCeti.HeegaardRegionSystem.periodicDomains_circleTimesSphere_zero`).
For a singly pointed diagram, Ozsváth and Szabó relate the periodic domains to the second
homology of the manifold it presents. For this diagram, whatever the region of the basepoint, this
file constructs an isomorphism between the periodic domains and `H₂(S¹ × S²; ℤ)` which matches the
boundary classes of the periodic domains with the classes of the Heegaard surface vanishing in both
solid tori.

**The boundary class of a periodic domain.** The `α`-part `a α` of the boundary of a periodic
domain `P` is a cycle of `α ∪ β`, whose class in `H₁(T²) = ℤ²` is `a (1, 0)`
(`TauCeti.HeegaardRegionSystem.circleTimesSpherePeriodicClass`), where `a = P(B₁) - P(A)` is the
difference of the multiplicities of `P` on the two sides of the `α`-arc leaving `p₀`, the bigon
`B₁` and the annulus `A`. This map is injective with range the multiples
of `(1, 0)` (`TauCeti.HeegaardRegionSystem.circleTimesSpherePeriodicClass_injective`,
`TauCeti.HeegaardRegionSystem.range_circleTimesSpherePeriodicClass`).

**The comparison.** Drawn on the Heegaard surface `Σ` of the genus-one splitting of `S¹ × S²` as
the `0`-surgery on the unknot (`TauCeti.DehnFilling.unknotDiagramSurfaceClass`), the boundary
classes of the periodic domains are exactly the classes of `Σ` which vanish in both solid tori
(`TauCeti.HeegaardRegionSystem.unknotDiagramSurfaceClass_circleTimesSpherePeriodicClass_injective`,
`TauCeti.HeegaardRegionSystem.mem_ker_inf_ker_iff_exists_circleTimesSpherePeriodicClass`). By the
Mayer–Vietoris sequence of the splitting there is an injective map `f : H₂(S¹ × S²; ℤ) → H₁(Σ; ℤ)`
onto these classes, so there is an isomorphism `e` from the periodic domains onto
`H₂(S¹ × S²; ℤ)` such that `f (e P)` is the drawn boundary class of `P`
(`TauCeti.HeegaardRegionSystem.exists_addEquiv_homology_two_circleTimesSphere`). The statement
asserts only that some such injective `f` exists; it does not single out the Mayer–Vietoris map.

## Main definitions

* `TauCeti.HeegaardRegionSystem.circleTimesSpherePeriodicClass`: the class in `H₁(T²) = ℤ²` of the
  `α`-part of the boundary of a periodic domain.

## Main results

* `TauCeti.HeegaardRegionSystem.circleTimesSpherePeriodicClass_injective`,
  `TauCeti.HeegaardRegionSystem.range_circleTimesSpherePeriodicClass`: the boundary class
  identifies the periodic domains with the multiples of `(1, 0)`.
* `TauCeti.HeegaardRegionSystem.mem_ker_inf_ker_iff_exists_circleTimesSpherePeriodicClass`: the
  classes of the Heegaard surface of `S¹ × S²` vanishing in both solid tori are the drawn boundary
  classes of the periodic domains.
* `TauCeti.HeegaardRegionSystem.exists_addEquiv_homology_two_circleTimesSphere`: the periodic
  domains are isomorphic to `H₂(S¹ × S²; ℤ)`, by an isomorphism under which the boundary class
  factors through some injective map `H₂(S¹ × S²; ℤ) → H₁(Σ; ℤ)` onto the classes vanishing in both
  solid tori.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.4, Proposition 2.15 (periodic
  domains and `H₂(Y; ℤ)`) and §3.1 (the genus-one diagram of `S¹ × S²`).
-/

public section

noncomputable section

open Module Set ContinuousMap

namespace TauCeti

namespace HeegaardRegionSystem

variable (r : Fin 3)

/-! ### The boundary class of a periodic domain -/

/-- **The boundary class of a periodic domain.** The `α`-part of the boundary of a periodic domain
of the diagram of `S¹ × S²` is a cycle of `α ∪ β`; this is its class in `H₁(T²) = ℤ²`
(`TauCeti.HeegaardRegionSystem.circleTimesSphereArcClass`), the multiple
`(P(B₁) - P(A)) (1, 0)` of the class of `α`, for the bigon `B₁` and the annulus `A` on the two
sides of the `α`-arc leaving `p₀` (`circleTimesSpherePeriodicClass_apply`). -/
def circleTimesSpherePeriodicClass : (circleTimesSphere r).periodicDomains →+ (Fin 2 → ℤ) :=
  (circleTimesSphereArcClass r).comp <| AddMonoidHom.codRestrict
    ((AddMonoidHom.inl _ _).comp
      ((circleTimesSphere r).alphaBoundary.comp (circleTimesSphere r).periodicDomains.subtype))
    _ fun P ↦ mem_arcCycles_iff.mpr (by
      simpa using (mem_periodicDomains_iff.mp P.property).2.1)

/-- The boundary class of a periodic domain `P` is `(P(B₁) - P(A)) (1, 0)`, for the bigon `B₁`
and the annulus `A` on the two sides of the `α`-arc leaving `p₀`. -/
@[simp]
theorem circleTimesSpherePeriodicClass_apply (P : (circleTimesSphere r).periodicDomains) :
    circleTimesSpherePeriodicClass r P = ![(P : Fin 3 → ℤ) 1 - (P : Fin 3 → ℤ) 0, 0] := by
  ext i
  fin_cases i <;> simp [circleTimesSpherePeriodicClass]

/-- **A periodic domain is determined by its boundary class.** -/
theorem circleTimesSpherePeriodicClass_injective :
    Function.Injective (circleTimesSpherePeriodicClass r) := by
  refine (injective_iff_map_eq_zero _).2 fun P hP ↦ ?_
  -- The boundary class records the multiplicity of `α` in the boundary of `P`, which detects `P`.
  have h : (circleTimesSphere r).periodicAlphaMultiplicity (fun _ ↦ 0) 0 P = 0 := by
    simpa [alphaBoundary_apply] using congrFun hP 0
  exact eq_zero_of_periodicAlphaMultiplicity_eq_zero
    (isBalanced_circleTimesSphere r).exists_sameBetaComponent (fun _ ↦ Subsingleton.elim _ _) P
    (Fin.forall_fin_one.2 h)

/-- **Every multiple of `α` is the boundary class of a periodic domain.** The boundary classes of
the periodic domains are the multiples of `(1, 0)`, the class of `α`. -/
theorem range_circleTimesSpherePeriodicClass :
    (circleTimesSpherePeriodicClass r).range = AddSubgroup.zmultiples ![1, 0] := by
  refine le_antisymm ?_ (AddSubgroup.zmultiples_le.2 ?_)
  · rintro _ ⟨P, rfl⟩
    refine ⟨(P : Fin 3 → ℤ) 1 - (P : Fin 3 → ℤ) 0, ?_⟩
    ext i
    fin_cases i <;> simp
  · -- The periodic domain `(c, c + 1, c - 1)` with `c` chosen to vanish at the basepoint.
    let v : Fin 3 → ℤ := ![0, 1, -1]
    have hP : (fun i ↦ v i - v r) ∈ (circleTimesSphere r).periodicDomains := by
      rw [mem_periodicDomains_circleTimesSphere_iff]
      simp [v]
      ring
    refine ⟨⟨_, hP⟩, ?_⟩
    ext i
    fin_cases i <;> simp [v]

/-! ### Comparison with the second homology of `S¹ × S²` -/

/-- **The boundary classes on the Heegaard surface are distinct.** Drawn on the Heegaard surface of
the genus-one splitting of `S¹ × S²` as the `0`-surgery on the unknot, distinct periodic domains
have distinct boundary classes. -/
theorem unknotDiagramSurfaceClass_circleTimesSpherePeriodicClass_injective :
    Function.Injective fun P : (circleTimesSphere r).periodicDomains ↦
      unknotZeroDehnFilling.unknotDiagramSurfaceClass
        (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) (by simp)
        (circleTimesSpherePeriodicClass r P) :=
  (unknotZeroDehnFilling.unknotDiagramSurfaceClass_injective
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) _).comp
    (circleTimesSpherePeriodicClass_injective r)

/-- **The classes vanishing in both solid tori are boundary classes of periodic domains.** A class
of the Heegaard surface of the genus-one splitting of `S¹ × S²` vanishes in both solid tori exactly
when it is the drawn boundary class of a periodic domain of the diagram of `S¹ × S²`. -/
theorem mem_ker_inf_ker_iff_exists_circleTimesSpherePeriodicClass
    (x : ((singularChains ℤ).obj (TopCat.of ↥((unknotZeroDehnFilling.heegaardSplitting
        unknotExteriorHomeomorph
        unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).left ∩
      (unknotZeroDehnFilling.heegaardSplitting unknotExteriorHomeomorph
        unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).right))).homology 1) :
    x ∈ LinearMap.ker (singularHomologyMap ℤ 1 (inclusion (inter_subset_left
          (s := (unknotZeroDehnFilling.heegaardSplitting unknotExteriorHomeomorph
            unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).left)))) ⊓
        LinearMap.ker (singularHomologyMap ℤ 1 (inclusion (inter_subset_right
          (s := (unknotZeroDehnFilling.heegaardSplitting unknotExteriorHomeomorph
            unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).left)))) ↔
      ∃ P : (circleTimesSphere r).periodicDomains,
        unknotZeroDehnFilling.unknotDiagramSurfaceClass
          (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) (by simp)
          (circleTimesSpherePeriodicClass r P) = x := by
  rw [unknotZeroDehnFilling.ker_inf_ker_eq_map_unknotDiagramSurfaceClass
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) (by simp)
      (unknotZeroDehnFilling_gluing_torusCurve 1 0), inf_idem, Submodule.mem_map]
  refine ⟨fun ⟨n, hn, hnx⟩ ↦ ?_, fun ⟨P, hP⟩ ↦ ⟨_, ?_, hP⟩⟩
  · obtain ⟨P, hP⟩ : n ∈ (circleTimesSpherePeriodicClass r).range := by
      rw [range_circleTimesSpherePeriodicClass, AddSubgroup.mem_zmultiples_iff]
      exact Submodule.mem_span_singleton.1 hn
    exact ⟨P, hP ▸ hnx⟩
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((range_circleTimesSpherePeriodicClass r).le ⟨P, rfl⟩)
    exact Submodule.mem_span_singleton.2 ⟨k, hk⟩

/-- **The periodic domains of the diagram of `S¹ × S²` are its second homology.** Let `Σ` be the
Heegaard surface of the genus-one splitting of `S¹ × S²` as the `0`-surgery on the unknot. There
are some injective linear map `f : H₂(S¹ × S²; ℤ) → H₁(Σ; ℤ)` whose range is the group of classes
vanishing in both solid tori, obtained in the proof from the Mayer–Vietoris sequence of the
splitting (`TauCeti.HeegaardSplitting.exists_injective_range_eq_inf_span`), and an isomorphism `e`
from the periodic domains of the diagram of `S¹ × S²`, with the basepoint in any region `r`, onto
`H₂(S¹ × S²; ℤ)`, such that `f (e P)` is the boundary class of `P` drawn on `Σ`. -/
theorem exists_addEquiv_homology_two_circleTimesSphere :
    ∃ (f : ((singularChains ℤ).obj
          (TopCat.of (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 2 →ₗ[ℤ]
        ((singularChains ℤ).obj (TopCat.of ↥((unknotZeroDehnFilling.heegaardSplitting
            unknotExteriorHomeomorph
            unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).left ∩
          (unknotZeroDehnFilling.heegaardSplitting unknotExteriorHomeomorph
            unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).right))).homology 1)
      (e : (circleTimesSphere r).periodicDomains ≃+ ((singularChains ℤ).obj
          (TopCat.of (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 2),
      Function.Injective f ∧
        LinearMap.range f =
          LinearMap.ker (singularHomologyMap ℤ 1 (inclusion (inter_subset_left
              (s := (unknotZeroDehnFilling.heegaardSplitting unknotExteriorHomeomorph
                unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).left)))) ⊓
            LinearMap.ker (singularHomologyMap ℤ 1 (inclusion (inter_subset_right
              (s := (unknotZeroDehnFilling.heegaardSplitting unknotExteriorHomeomorph
                unknotExteriorHomeomorph_exteriorBoundaryInclusion_mem_range).left)))) ∧
        ∀ P, f (e P) = unknotZeroDehnFilling.unknotDiagramSurfaceClass
          (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) (by simp)
          (circleTimesSpherePeriodicClass r P) := by
  obtain ⟨f, hf, hrange⟩ :=
    unknotZeroDehnFilling.exists_injective_range_eq_map_unknotDiagramSurfaceClass
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) (by simp)
      (unknotZeroDehnFilling_gluing_torusCurve 1 0)
  rw [← unknotZeroDehnFilling.ker_inf_ker_eq_map_unknotDiagramSurfaceClass
    (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) (by simp)
    (unknotZeroDehnFilling_gluing_torusCurve 1 0)] at hrange
  -- The boundary class of every periodic domain lies in the range of `f`.
  have hg (P : (circleTimesSphere r).periodicDomains) :
      unknotZeroDehnFilling.unknotDiagramSurfaceClass
          (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) (by simp)
          (circleTimesSpherePeriodicClass r P) ∈ LinearMap.range f := by
    rw [hrange, mem_ker_inf_ker_iff_exists_circleTimesSpherePeriodicClass]
    exact ⟨P, rfl⟩
  let e₀ : (circleTimesSphere r).periodicDomains →+ ((singularChains ℤ).obj
      (TopCat.of (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 2 :=
    (AddMonoidHom.ofInjective (f := f.toAddMonoidHom) hf).symm.toAddMonoidHom.comp
      (((unknotZeroDehnFilling.unknotDiagramSurfaceClass
          (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) (by simp)).toAddMonoidHom.comp
        (circleTimesSpherePeriodicClass r)).codRestrict _ fun P ↦ LinearMap.mem_range.1 (hg P))
  have he₀ (P) : f (e₀ P) = unknotZeroDehnFilling.unknotDiagramSurfaceClass
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) (by simp)
      (circleTimesSpherePeriodicClass r P) :=
    AddMonoidHom.apply_ofInjective_symm (f := f.toAddMonoidHom) hf ⟨_, LinearMap.mem_range.1 (hg P)⟩
  refine ⟨f, AddEquiv.ofBijective e₀ ⟨fun P Q hPQ ↦ ?_, fun y ↦ ?_⟩, hf, hrange, he₀⟩
  · exact unknotDiagramSurfaceClass_circleTimesSpherePeriodicClass_injective r
      (by simpa only [he₀] using congrArg f hPQ)
  · obtain ⟨P, hP⟩ := (mem_ker_inf_ker_iff_exists_circleTimesSpherePeriodicClass r (f y)).1
      (hrange ▸ LinearMap.mem_range_self f y)
    exact ⟨P, hf ((he₀ P).trans hP)⟩

end HeegaardRegionSystem

end TauCeti
