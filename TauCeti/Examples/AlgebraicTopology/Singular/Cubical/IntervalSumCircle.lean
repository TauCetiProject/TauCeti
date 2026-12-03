/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Circle
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical.Sum

/-!
# The fundamental chain of `[0, 1] ⊔ S¹`

The compact `1`-manifold with boundary `X = [0, 1] ⊔ S¹`, with `S¹ = ℝ / ℤ`, has interior
`(0, 1) ⊔ S¹` and boundary the two endpoints of the interval. Its fundamental chain is the sum of
the interval and a loop: the image of the `1`-cube `y ↦ y 0` of `[0, 1]` plus the image of the
circuit `t ↦ [t]` of `S¹` (`TauCeti.Examples.intervalSumCircleChain`).

* It represents a class of `H₁(X, ∂X; ℤ)` generating the local homology at every interior point
  (`TauCeti.Examples.exists_isCubicalRepresentative_intervalSumCircleChain`). The interval is a
  fundamental chain of `[0, 1]` relative to its endpoints
  (`TauCeti.span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_funUnique`), the
  circuit is a fundamental cycle of the circle
  (`AddCircle.isFundamentalClass_singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop`),
  and fundamental chains add over disjoint unions
  (`TauCeti.span_localHomologyRestriction_sumInlMap_add_sumInrMap_eq_top`,
  `TauCeti.isCubicalRepresentative_sumInlMap_add_sumInrMap`).
* Its boundary is the difference of the two endpoints
  (`TauCeti.Examples.boundary_intervalSumCircleChain`): the loop contributes nothing, and the
  cubical boundary of a `1`-cube `c` is `c(0) - c(1)`, so the boundary is `[0] - [1]`, each
  endpoint with a sign, a fundamental chain of `∂X`.

The convention `∂c = c(0) - c(1)` is Massey's, used by Tau Ceti's normalized cubical chains. The
chain with boundary `[1] - [0]` is minus this one, which is also a fundamental chain.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 (fundamental
  chains of manifolds with corners).
* W. S. Massey, *Singular Homology Theory*, Graduate Texts in Mathematics 70, Springer, 1980,
  Chapter II (the cubical boundary).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology TopPair HomologicalComplex unitInterval

namespace TauCeti.Examples

/-- The inclusion of the interior `(0, 1)` of the interval in `[0, 1]`. -/
abbrev intervalInterior : Ioo (0 : I) 1 → I := Subtype.val

/-- The space `[0, 1] ⊔ S¹`, with `S¹ = ℝ / ℤ`. -/
abbrev intervalSumCircle : TopCat := TopCat.of (I ⊕ AddCircle (1 : ℝ))

/-- The `1`-cube `y ↦ y 0` of the interval. -/
abbrev intervalCube : SingularCube I 1 := (Homeomorph.funUnique (Fin 1) I).toContinuousMap

/-- The fundamental chain of `[0, 1] ⊔ S¹`: the image of the interval plus the image of the
circuit of the circle. -/
def intervalSumCircleChain : NormalizedCubicalChain (I ⊕ AddCircle (1 : ℝ)) ℤ 1 :=
  NormalizedCubicalChain.map ℤ ⟨Sum.inl, continuous_inl⟩ 1
      (NormalizedCubicalChain.ofCube I ℤ intervalCube) +
    NormalizedCubicalChain.map ℤ ⟨Sum.inr, continuous_inr⟩ 1
      (NormalizedCubicalChain.ofCube (AddCircle (1 : ℝ)) ℤ
        (AddCircle.circuitGenLoop 1 : SingularCube (AddCircle (1 : ℝ)) 1))

/-- **The boundary of the fundamental chain of `[0, 1] ⊔ S¹` is the difference of the
endpoints** of the interval, `[0] - [1]` in the cubical convention: the loop has no boundary. -/
theorem boundary_intervalSumCircleChain :
    NormalizedCubicalChain.boundary _ ℤ 0 intervalSumCircleChain =
      NormalizedCubicalChain.ofCube _ ℤ (SingularCube.point (Sum.inl 0)) -
        NormalizedCubicalChain.ofCube _ ℤ (SingularCube.point (Sum.inl 1)) := by
  have h0 : (AddCircle.circuitGenLoop 1 : SingularCube (AddCircle (1 : ℝ)) 1) (fun _ ↦ 0) =
      (AddCircle.circuitGenLoop 1 : SingularCube (AddCircle (1 : ℝ)) 1) (fun _ ↦ 1) :=
    (AddCircle.circuitGenLoop_apply 1 _).trans
      ((AddCircle.circuitGenLoop_apply 1 _).trans (by simp)).symm
  simp [intervalSumCircleChain, SingularCube.face_eq_point, h0]

/-- **The fundamental chain of `[0, 1] ⊔ S¹`.** The sum of the interval and the circuit
represents a class of `H₁([0, 1] ⊔ S¹, {0, 1}; ℤ)` which generates the local homology at every
point of the interior `(0, 1) ⊔ S¹`. -/
theorem exists_isCubicalRepresentative_intervalSumCircleChain :
    ∃ μ, (ofSubset (X := intervalSumCircle) (range (Sum.map intervalInterior
        (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ))))ᶜ).IsCubicalRepresentative ℤ
          intervalSumCircleChain μ ∧
      ∀ r, (ℤ ∙ localHomologyRestriction (ModuleCat.of ℤ ℤ)
        (singleton_subset_iff.2 (mem_range_self r)) 1
          ((TopPair.singularCubicalHomologyIso ℤ _ 1).inv.hom μ)) = ⊤ := by
  -- The interval: its cube sends the boundary of the cube to the endpoints.
  have hc : MapsTo intervalCube (Cube.boundary (Fin 1))
      (range (ofSubset (X := TopCat.of I) (range intervalInterior)ᶜ).map) := by
    rintro y ⟨i, hi⟩
    refine ⟨⟨y 0, fun ⟨s, hs⟩ ↦ ?_⟩, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rcases hi with hi | hi
    · exact (s.prop.1.trans_eq (hs.trans hi)).false
    · exact (s.prop.2.trans_eq (hs.trans hi).symm).false
  obtain ⟨μ₁, hμ₁⟩ := exists_isCubicalRepresentative_ofCube ℤ
    (P := ofSubset (X := TopCat.of I) (range intervalInterior)ᶜ) (n := 1) intervalCube hc
  -- The circle: its circuit is a cycle, which represents its image in relative homology.
  obtain ⟨μ₂, hμ₂⟩ := exists_isCubicalRepresentative_of_d_mem (k := ℤ) (n := 1)
    (P := ofSubset (X := TopCat.of (AddCircle (1 : ℝ)))
      (range (id : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)))ᶜ)
    (NormalizedCubicalChain.ofCube (AddCircle (1 : ℝ)) ℤ
      (AddCircle.circuitGenLoop 1 : SingularCube (AddCircle (1 : ℝ)) 1))
    ⟨0, (map_zero _).trans ((normalizedCubicalChainComplex_obj_d_apply _ 0 _).trans
      (GenLoop.boundary_ofCube_eq_zero ℤ _)).symm⟩
  have hzμ₂ := homologyMap_homologyπ_eq_of_isCubicalRepresentative ℤ _
    (GenLoop.cubicalCycle ℤ (AddCircle.circuitGenLoop 1)) hμ₂ ⟨0, by
      rw [map_zero, eq_comm]
      exact sub_eq_zero.2 (GenLoop.iCycles_cubicalCycle ℤ _)⟩
  -- The sum of the two classes, which add over the disjoint union.
  refine ⟨_, ?_, span_localHomologyRestriction_sumInlMap_add_sumInrMap_eq_top
    (X₁ := TopCat.of I) (X₂ := TopCat.of (AddCircle (1 : ℝ))) (j₁ := intervalInterior)
    (j₂ := id) (μ₂ := μ₂) (isOpen_Ioo (a := (0 : I)) (b := 1)).isOpenEmbedding_subtypeVal
    IsOpenEmbedding.id
    (span_localHomologyRestriction_eq_top_of_isCubicalRepresentative_funUnique hμ₁) (fun r ↦ ?_)⟩
  · exact isCubicalRepresentative_sumInlMap_add_sumInrMap (X₁ := TopCat.of I)
      (X₂ := TopCat.of (AddCircle (1 : ℝ))) hμ₁ hμ₂
  · -- The class of the circuit generates the local homology of the circle, being fundamental.
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    have hfund := (isFundamentalClass_iff _).1
      (AddCircle.isFundamentalClass_singularCubicalHomologyIso_inv_cubicalHurewicz_circuitGenLoop
        1) r
    convert hfund using 3
    rw [← hzμ₂]
    erw [GenLoop.homologyπ_eq_cubicalHurewicz ℤ _ (GenLoop.iCycles_cubicalCycle ℤ _)]
    exact (congrArg _ (ConcreteCategory.congr_hom
      (TopPair.homologyMap_π_comp_singularCubicalHomologyIso_inv ℤ
        (ofSubset (X := TopCat.of (AddCircle (1 : ℝ))) (range id)ᶜ) 1) _)).trans
      (singularHomologyToLocalHomology_eq_localHomologyRestriction _ (mem_range_self r) _).symm

end TauCeti.Examples
