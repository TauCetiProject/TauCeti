/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Basic
public import
  TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.RootInToral

/-!
# Closed root subgroups of the type-D full-spin carrier

For every node of type `D_n`, the raising and lowering root-subgroup maps into
`TauCeti.TypeDSpinCarrier.groupScheme n hn` are closed copies of the additive group scheme.

The proof reads a unit coefficient directly from the exterior model of the full spin
representation. Along the chain, creation at one coordinate after annihilation at the next sends
one singleton exterior-basis vector to another. At the fork, the positive operator creates the
last two coordinates from the vacuum, while the negative operator annihilates them back to the
vacuum. The generic Kostant root-subgroup criterion then makes the coordinate map surjective.

## Main declarations

* `TauCeti.TypeDSpinCarrier.rootSubgroupCoordinateMap_surjective`: every numbered root-subgroup
  coordinate map is surjective.
* `TauCeti.TypeDSpinCarrier.isClosedImmersion_rootSubgroup`: every numbered root subgroup is a
  closed immersion.
* `TauCeti.TypeDSpinCarrier.rootSubgroupClosedSubgroup`: the corresponding closed subgroup scheme.
* `TauCeti.TypeDSpinCarrier.rootSubgroupClosedSubgroupIso`: its canonical isomorphism with the
  additive group scheme.

## References

* `TauCeti/Algebra/Lie/E6/Minuscule/ClosedRootSubgroup.lean`, the formal template for
  the declaration order and proof organization.
* C. Chevalley, *The Algebraic Theory of Spinors*, Chapter II.
* J. E. Humphreys, *Linear Algebraic Groups*, Section 26.
* R. W. Carter, *Simple Groups of Lie Type*, Sections 4.4 and 7.1.

This supplies the closed-root-subgroup component of a type-`D` pinning.
-/

public section

open AlgebraicGeometry CategoryTheory CliffordAlgebra
open scoped Matrix

namespace TauCeti.TypeDSpinCarrier

noncomputable section

variable (n : ℕ) (hn : 4 ≤ n)

private noncomputable def basisIndex (s : Finset (Fin n)) : Fin (dimension n) :=
  Fintype.equivFin (Finset (Fin n)) s

@[simp]
private theorem signSet_basisIndex (s : Finset (Fin n)) :
    signSet n (basisIndex n s) = s := by
  simp [basisIndex, signSet]

-- The source and target sign sets and coefficients below are written for the Bourbaki-numbered
-- node at index `i.rev`; `bourbakiNode` converts a node numbered as in `CartanMatrix.D`.
private def bourbakiNode : Fin n ⊕ Fin n → Fin n ⊕ Fin n := Sum.map Fin.rev Fin.rev

private noncomputable def bourbakiRootSourceSet : Fin n ⊕ Fin n → Finset (Fin n)
  | .inl i => if h : (i : ℕ) + 1 < n then {⟨(i : ℕ) + 1, h⟩} else ∅
  | .inr i => if (i : ℕ) + 1 < n then {i}
      else {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}

private noncomputable def bourbakiRootTargetSet : Fin n ⊕ Fin n → Finset (Fin n)
  | .inl i => if (i : ℕ) + 1 < n then {i}
      else {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}
  | .inr i => if h : (i : ℕ) + 1 < n then {⟨(i : ℕ) + 1, h⟩} else ∅

private def bourbakiRootCoefficient : Fin n ⊕ Fin n → ℤ
  | .inl i => if (i : ℕ) + 1 < n then 1 else
      TauCeti.ExteriorAlgebra.basisEraseSign (⟨n - 2, by omega⟩ : Fin n)
        {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}
  | .inr i => if (i : ℕ) + 1 < n then 1 else
      TauCeti.ExteriorAlgebra.basisEraseSign (⟨n - 2, by omega⟩ : Fin n)
          {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} *
        TauCeti.ExteriorAlgebra.basisEraseSign (⟨n - 1, by omega⟩ : Fin n)
          {⟨n - 1, by omega⟩}

private noncomputable def rootSourceSet (k : Fin n ⊕ Fin n) : Finset (Fin n) :=
  bourbakiRootSourceSet n hn (bourbakiNode n k)

private noncomputable def rootTargetSet (k : Fin n ⊕ Fin n) : Finset (Fin n) :=
  bourbakiRootTargetSet n hn (bourbakiNode n k)

private def rootCoefficient (k : Fin n ⊕ Fin n) : ℤ :=
  bourbakiRootCoefficient n hn (bourbakiNode n k)

private theorem isUnit_rootCoefficient (k : Fin n ⊕ Fin n) :
    IsUnit (rootCoefficient n hn k) := by
  rw [rootCoefficient]
  cases bourbakiNode n k with
  | inl i =>
      by_cases hnext : (i : ℕ) + 1 < n
      · simp [bourbakiRootCoefficient, hnext]
      · simp only [bourbakiRootCoefficient, hnext, ↓reduceIte]
        exact (TauCeti.ExteriorAlgebra.basisEraseSign
          (⟨n - 2, by omega⟩ : Fin n)
          {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}).isUnit
  | inr i =>
      by_cases hnext : (i : ℕ) + 1 < n
      · simp [bourbakiRootCoefficient, hnext]
      · simp only [bourbakiRootCoefficient, hnext, ↓reduceIte]
        exact (TauCeti.ExteriorAlgebra.basisEraseSign
          (⟨n - 2, by omega⟩ : Fin n)
          {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} *
          TauCeti.ExteriorAlgebra.basisEraseSign (⟨n - 1, by omega⟩ : Fin n)
          {⟨n - 1, by omega⟩}).isUnit

private theorem rep_rootGenerator_latticeBasis (k : Fin n ⊕ Fin n) :
    rep n hn (_root_.UniversalEnvelopingAlgebra.ι ℚ
        (TauCeti.serreRootGenerator (CartanMatrix.D n) k))
        ((latticeBasis n (basisIndex n (rootSourceSet n hn k)) : lattice n) :
          ExteriorAlgebra ℚ (polarization n).W) =
      rootCoefficient n hn k •
        ((latticeBasis n (basisIndex n (rootTargetSet n hn k)) : lattice n) :
          ExteriorAlgebra ℚ (polarization n).W) := by
  cases k with
  | inl i =>
      obtain ⟨i, rfl⟩ := Fin.rev_surjective i
      by_cases hnext : (i : ℕ) + 1 < n
      · simp only [TauCeti.serreRootGenerator_inl, coe_latticeBasis, signSet_basisIndex,
          rootSourceSet, rootTargetSet, rootCoefficient, bourbakiNode, Sum.map_inl,
          Sum.map_inr, Fin.rev_rev, bourbakiRootSourceSet, bourbakiRootTargetSet,
          bourbakiRootCoefficient, hnext, ↓reduceDIte, ↓reduceIte,
          one_zsmul]
        exact (polarization n).typeDSpinRep_serreE_exteriorBasis_singleton
          (polarizationBasis n) hn hnext
      · simp only [TauCeti.serreRootGenerator_inl, coe_latticeBasis, signSet_basisIndex,
          rootSourceSet, rootTargetSet, rootCoefficient, bourbakiNode, Sum.map_inl,
          Sum.map_inr, Fin.rev_rev, bourbakiRootSourceSet, bourbakiRootTargetSet,
          bourbakiRootCoefficient, hnext, ↓reduceDIte, ↓reduceIte]
        exact (polarization n).typeDSpinRep_serreE_exteriorBasis_empty
          (polarizationBasis n) hn hnext
  | inr i =>
      obtain ⟨i, rfl⟩ := Fin.rev_surjective i
      by_cases hnext : (i : ℕ) + 1 < n
      · simp only [TauCeti.serreRootGenerator_inr, coe_latticeBasis, signSet_basisIndex,
          rootSourceSet, rootTargetSet, rootCoefficient, bourbakiNode, Sum.map_inl,
          Sum.map_inr, Fin.rev_rev, bourbakiRootSourceSet, bourbakiRootTargetSet,
          bourbakiRootCoefficient, hnext, ↓reduceDIte, ↓reduceIte,
          one_zsmul]
        exact (polarization n).typeDSpinRep_serreF_exteriorBasis_singleton
          (polarizationBasis n) hn hnext
      · simp only [TauCeti.serreRootGenerator_inr, coe_latticeBasis, signSet_basisIndex,
          rootSourceSet, rootTargetSet, rootCoefficient, bourbakiNode, Sum.map_inl,
          Sum.map_inr, Fin.rev_rev, bourbakiRootSourceSet, bourbakiRootTargetSet,
          bourbakiRootCoefficient, hnext, ↓reduceDIte, ↓reduceIte]
        exact (polarization n).typeDSpinRep_serreF_exteriorBasis_pair
          (polarizationBasis n) hn hnext

private theorem rep_rootGenerator_sq_apply_latticeBasis (k : Fin n ⊕ Fin n) :
    rep n hn (_root_.UniversalEnvelopingAlgebra.ι ℚ
        (TauCeti.serreRootGenerator (CartanMatrix.D n) k))
      (rep n hn (_root_.UniversalEnvelopingAlgebra.ι ℚ
          (TauCeti.serreRootGenerator (CartanMatrix.D n) k))
        ((latticeBasis n (basisIndex n (rootSourceSet n hn k)) : lattice n) :
          ExteriorAlgebra ℚ (polarization n).W)) = 0 := by
  have h := congrArg
    (fun f : Module.End ℚ (ExteriorAlgebra ℚ (polarization n).W) =>
      f ((latticeBasis n (basisIndex n (rootSourceSet n hn k)) : lattice n) :
        ExteriorAlgebra ℚ (polarization n).W))
    ((polarization n).typeDSpinRep_rootGenerator_sq (polarizationBasis n) hn k)
  simpa only [rep, pow_two, mul_apply_eq_comp, LinearMap.zero_apply] using h

/-- The coordinate morphism of every numbered type-`D` full-spin root subgroup is surjective. -/
theorem rootSubgroupCoordinateMap_surjective (k : Fin n ⊕ Fin n) :
    Function.Surjective
      (TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupToralCoordinateMap
        (TauCeti.serreRootGenerator (CartanMatrix.D n))
        (TauCeti.serreH ℚ (CartanMatrix.D n)) (rep n hn) (lattice n).toAddSubgroup
        (rep_kostantForm_mem_lattice n hn) (isNilpotent_rep_rootGenerator n hn)
        (latticeBasis n) (basisWeight n) k).hom :=
  TauCeti.UniversalEnvelopingAlgebra.kostantRootSubgroupToralCoordinateMap_surjective
    (TauCeti.serreRootGenerator (CartanMatrix.D n))
    (TauCeti.serreH ℚ (CartanMatrix.D n)) (rep n hn) (lattice n).toAddSubgroup
    (rep_kostantForm_mem_lattice n hn) k (isNilpotent_rep_rootGenerator n hn)
    (latticeBasis n) (basisWeight n) (isUnit_rootCoefficient n hn k)
    (rep_rootGenerator_latticeBasis n hn k)
    (rep_rootGenerator_sq_apply_latticeBasis n hn k)

/-- Every numbered root-subgroup map into the type-`D` full-spin carrier is a closed immersion. -/
instance isClosedImmersion_rootSubgroup (k : Fin n ⊕ Fin n) :
    IsClosedImmersion (rootSubgroup n hn k).hom.hom.left := by
  have hroot := TauCeti.UniversalEnvelopingAlgebra.isClosedImmersion_kostantRootSubgroupToToral
    (TauCeti.serreRootGenerator (CartanMatrix.D n))
    (TauCeti.serreH ℚ (CartanMatrix.D n)) (rep n hn) (lattice n).toAddSubgroup
    (rep_kostantForm_mem_lattice n hn) k (isNilpotent_rep_rootGenerator n hn)
    (latticeBasis n) (basisWeight n) (isUnit_rootCoefficient n hn k)
    (rep_rootGenerator_latticeBasis n hn k)
    (rep_rootGenerator_sq_apply_latticeBasis n hn k)
  rw [← closedSubgroupMorphismProperty_iff
    (Spec (CommRingCat.of ℤ)) (rootSubgroup n hn k), rootSubgroup_def,
    (closedSubgroupMorphismProperty (Spec (CommRingCat.of ℤ))).cancel_right_of_respectsIso]
  exact (closedSubgroupMorphismProperty_iff _ _).2 hroot

/-- Every numbered root-subgroup map into the type-`D` full-spin carrier is a monomorphism. -/
theorem mono_rootSubgroup (k : Fin n ⊕ Fin n) : Mono (rootSubgroup n hn k) :=
  Grp.mono_of_mono_left (rootSubgroup n hn k)

/-- A numbered type-`D` full-spin root subgroup, bundled as a closed subgroup scheme. -/
noncomputable def rootSubgroupClosedSubgroup (k : Fin n ⊕ Fin n) :
    ClosedSubgroupScheme (groupScheme n hn) :=
  ClosedSubgroupScheme.mk (rootSubgroup n hn k)

/-- The bundled closed root subgroup is represented by the numbered root-subgroup morphism. -/
@[simp]
theorem coe_rootSubgroupClosedSubgroup (k : Fin n ⊕ Fin n) :
    (rootSubgroupClosedSubgroup n hn k).val =
      letI := mono_rootSubgroup n hn k
      Subobject.mk (rootSubgroup n hn k) := by
  exact ClosedSubgroupScheme.coe_mk _

/-- The bundled numbered root subgroup is canonically isomorphic to the additive group scheme. -/
noncomputable def rootSubgroupClosedSubgroupIso (k : Fin n ⊕ Fin n) :
    ((rootSubgroupClosedSubgroup n hn k).val :
      Grp (Over (Spec (CommRingCat.of ℤ)))) ≅ AdditiveGroup.groupScheme ℤ :=
  ClosedSubgroupScheme.mkIso (rootSubgroup n hn k)

/-- The canonical parametrization followed by inclusion is the numbered root-subgroup map. -/
@[simp]
theorem rootSubgroupClosedSubgroupIso_inv_comp_arrow (k : Fin n ⊕ Fin n) :
    (rootSubgroupClosedSubgroupIso n hn k).inv ≫
        (rootSubgroupClosedSubgroup n hn k).val.arrow =
      rootSubgroup n hn k :=
  ClosedSubgroupScheme.mkIso_inv_comp_arrow (rootSubgroup n hn k)

end

end TauCeti.TypeDSpinCarrier
