/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Completion
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Equivalence.Class
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Uniqueness

/-!
# The scattering operation on directed diagrams

A directed diagram `D` whose walls are full affine hyperplanes has an outgoing completion, and any
two are equivalent. The equivalence class of these completions is `DirectedDiagram.scat D`, often
written `Scat(D)`. It is consistent, and it is the class of every outgoing completion of `D`,
whatever index type is used for the added walls
(`DirectedDiagram.IsOutgoingCompletion.equivalenceClass_eq_scat`). A diagram which is already
consistent is its own completion (`DirectedDiagram.IsConsistent.scat_eq`).

The operation is well defined on equivalence classes of initial data, order by order: the order-`k`
class of `D.scat` depends only on the order-`k` class of `D`
(`DirectedDiagram.level_scat_eq_of_levelEquivalent`). In particular coincident initial hyperplanes
may be regrouped, although `D` itself need not be consistent. For this one replaces the initial
walls inside a completion, which keeps it consistent at order `k` because equivalence passes to
disjoint unions, and then applies uniqueness.

The operation commutes with fixed-degree coefficient maps (`DirectedDiagram.map_scat`), among them
the truncations of the wall spaces, with changes of the coefficient ring
(`DirectedDiagram.mapRestrictScalars_scat`), and with affine coordinate changes
(`DirectedDiagram.image_scat`).

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), Theorem 2.6.
* M. Gross, P. Hacking, S. Keel, M. Kontsevich, *Canonical bases for cluster algebras*,
  [arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2), Theorem 1.21 and Appendix C.1.
-/

public section

open TauCeti.CompletedGroup

namespace TauCeti.DirectedDiagram

variable {Γ Λ R V L ι ι' κ κ' : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  {D : DirectedDiagram (d := d) h H ι} {D' : DirectedDiagram (d := d) h H ι'} {k : ℕ}

/-! ### Completions of equivalent initial data -/

/-- Outgoing completions of initial data equivalent at order `k` are equivalent at order `k`. -/
theorem IsOutgoingCompletion.levelEquivalent {E : DirectedDiagram (d := d) h H (ι ⊕ κ)}
    {E' : DirectedDiagram (d := d) h H (ι' ⊕ κ')} (hE : D.IsOutgoingCompletion E)
    (hE' : D'.IsOutgoingCompletion E') (hDD' : D.LevelEquivalent D' k) :
    E.LevelEquivalent E' k := by
  -- The walls added by `E`, and the diagram obtained from `E` by exchanging the initial walls.
  let F : DirectedDiagram (d := d) h H κ := E.reindex .inr
  have hF : E = D.sum F := DirectedDiagram.ext <| funext fun
    | .inl j => (hE.wall_inl j).trans (sum_wall_inl D F j).symm
    | .inr j => ((sum_wall_inr D F j).trans (E.reindex_wall .inr j)).symm
  have hexchange : E.LevelEquivalent (D'.sum F) k := hF ▸ hDD'.sum (.refl F k)
  refine hexchange.trans (levelTransportEquiv_iff_isLevelConsistent_and_levelEquivalent.mp <|
    levelTransportEquiv_of_outgoingCompletion _ _ k (fun j _ => ?_)
      (hexchange.isLevelConsistent (E.isConsistent_iff.mp hE.consistent k))
      (E'.isConsistent_iff.mp hE'.consistent k) (fun j _ => ?_) fun j _ => hE'.outgoing j).2
  · rw [sum_wall_inl, hE'.wall_inl]
    exact ⟨rfl, ⟨1, one_pos, (one_smul ℝ _).symm⟩, rfl⟩
  · rw [sum_wall_inr, reindex_wall]
    exact hE.outgoing j

/-- Outgoing completions of equivalent initial data are equivalent. -/
theorem IsOutgoingCompletion.equivalent {E : DirectedDiagram (d := d) h H (ι ⊕ κ)}
    {E' : DirectedDiagram (d := d) h H (ι' ⊕ κ')} (hE : D.IsOutgoingCompletion E)
    (hE' : D'.IsOutgoingCompletion E') (hDD' : D.Equivalent D') : E.Equivalent E' :=
  (equivalent_iff _ _).mpr fun k => hE.levelEquivalent hE' (hDD'.levelEquivalent k)

/-! ### The class of the completions -/

section Scat

variable [Module.Free ℤ Γ]

variable (D) in
/-- The equivalence class of the outgoing completions of a directed diagram whose walls are full
affine hyperplanes. -/
noncomputable def scat (hD : ∀ j, (D.wall j).IsFullHyperplane) : EquivalenceClass (d := d) h H :=
  (exists_outgoingCompletion hD).choose_spec.choose_spec.choose.equivalenceClass

/-- Every outgoing completion represents the scattering class of its initial diagram. -/
theorem IsOutgoingCompletion.equivalenceClass_eq_scat {E : DirectedDiagram (d := d) h H (ι ⊕ κ)}
    (hE : D.IsOutgoingCompletion E) (hD : ∀ j, (D.wall j).IsFullHyperplane) :
    E.equivalenceClass = D.scat hD :=
  equivalenceClass_eq_iff.mpr <|
    hE.equivalent (exists_outgoingCompletion hD).choose_spec.choose_spec.choose_spec.1 (.refl D)

/-- The scattering class is consistent. -/
@[simp]
theorem isConsistent_scat (hD : ∀ j, (D.wall j).IsFullHyperplane) : (D.scat hD).IsConsistent := by
  obtain ⟨_, _, E, hE, -⟩ := exists_outgoingCompletion hD
  rw [← hE.equivalenceClass_eq_scat hD, EquivalenceClass.isConsistent_equivalenceClass]
  exact hE.consistent

/-- A consistent diagram of full hyperplanes represents its own scattering class. -/
theorem IsConsistent.scat_eq (hc : D.IsConsistent) (hD : ∀ j, (D.wall j).IsFullHyperplane) :
    D.scat hD = D.equivalenceClass := by
  let F : DirectedDiagram (d := d) h H Empty := ofFinite Empty.elim
  have hE := hc.isOutgoingCompletion_sum F
  rw [← hE.equivalenceClass_eq_scat hD, equivalenceClass_eq_iff]
  exact (Refinement.ofEquiv (Equiv.sumEmpty ι Empty) fun
    | .inl j => sum_wall_inl D F j).equivalent.symm

/-- The order-`k` scattering class depends only on the order-`k` class of the initial diagram. -/
theorem level_scat_eq_of_levelEquivalent (hDD' : D.LevelEquivalent D' k)
    (hD : ∀ j, (D.wall j).IsFullHyperplane) (hD' : ∀ j, (D'.wall j).IsFullHyperplane) :
    (D.scat hD).level k = (D'.scat hD').level k := by
  obtain ⟨_, _, E, hE, -⟩ := exists_outgoingCompletion hD
  obtain ⟨_, _, E', hE', -⟩ := exists_outgoingCompletion hD'
  rw [← hE.equivalenceClass_eq_scat hD, ← hE'.equivalenceClass_eq_scat hD',
    EquivalenceClass.level_equivalenceClass, EquivalenceClass.level_equivalenceClass,
    levelEquivalenceClass_eq_iff]
  exact hE.levelEquivalent hE' hDD'

/-- The scattering class depends only on the equivalence class of the initial diagram. -/
theorem scat_eq_of_equivalent (hDD' : D.Equivalent D') (hD : ∀ j, (D.wall j).IsFullHyperplane)
    (hD' : ∀ j, (D'.wall j).IsFullHyperplane) : D.scat hD = D'.scat hD' :=
  EquivalenceClass.ext fun k => level_scat_eq_of_levelEquivalent (hDD'.levelEquivalent k) hD hD'

/-- Scattering commutes with fixed-degree coefficient maps preserving the wall spaces. -/
theorem map_scat {L' : Type*} [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L']
    [IsScalarTower ℚ R L'] {ℳ : Γ → Submodule R L'} [GradedLieAlgebra ℳ] [IsPositiveGrading d ℳ]
    {H' : DirectedWallSpaces ρ ℳ} (hD : ∀ j, (D.wall j).IsFullHyperplane)
    (f : GradedLieHom (PositiveDegreeMap.id d) ℒ ℳ)
    (hf : ∀ n m, ∀ x ∈ H.wall n m, f x ∈ H'.wall n m) :
    (D.scat hD).map f hf =
      (D.map f hf).scat fun j => D.isFullHyperplane_map_wall f hf (hD j) := by
  obtain ⟨_, _, E, hE, -⟩ := exists_outgoingCompletion hD
  rw [← hE.equivalenceClass_eq_scat hD, EquivalenceClass.map_equivalenceClass]
  exact (hE.map f hf).equivalenceClass_eq_scat _

/-- Scattering commutes with changes of the coefficient ring preserving the wall spaces. -/
theorem mapRestrictScalars_scat {K S L' : Type*} [CommRing K] [Algebra ℚ K] [SMul K R]
    [LieAlgebra K L] [IsScalarTower K R L] [IsScalarTower ℚ K L] [CommRing S] [Algebra ℚ S]
    [SMul K S] [LieRing L'] [LieAlgebra S L'] [LieAlgebra K L'] [LieAlgebra ℚ L']
    [IsScalarTower K S L'] [IsScalarTower ℚ K L'] [IsScalarTower ℚ S L']
    {ℳ : Γ → Submodule S L'} [GradedLieAlgebra ℳ] [IsPositiveGrading d ℳ]
    {H' : DirectedWallSpaces ρ ℳ} (hD : ∀ j, (D.wall j).IsFullHyperplane)
    (f : GradedLieHom (PositiveDegreeMap.id d) (fun n => (ℒ n).restrictScalars K)
      (fun n => (ℳ n).restrictScalars K))
    (hf : ∀ n m, ∀ x ∈ (H.restrictScalars K).wall n m, f x ∈ (H'.restrictScalars K).wall n m) :
    (D.scat hD).mapRestrictScalars f hf = (D.mapRestrictScalars f hf).scat
      fun j => D.isFullHyperplane_mapRestrictScalars_wall f hf (hD j) := by
  obtain ⟨_, _, E, hE, -⟩ := exists_outgoingCompletion hD
  rw [← hE.equivalenceClass_eq_scat hD, EquivalenceClass.mapRestrictScalars_equivalenceClass]
  exact (hE.mapRestrictScalars f hf).equivalenceClass_eq_scat _

/-- Scattering commutes with compatible affine coordinate changes. -/
theorem image_scat {Γ' Λ' V' L' : Type*} [AddCommGroup Γ'] [DecidableEq Γ'] [AddCommGroup Λ']
    [LieRing L'] [LieAlgebra R L'] [LieAlgebra ℚ L'] [IsScalarTower ℚ R L']
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {ρ' : Γ' →+ Λ'} {ℳ : Γ' → Submodule R L'}
    {d' : PositiveDegrees Γ'} [GradedLieAlgebra ℳ] [IsPositiveGrading d' ℳ] {i' : Λ' →+ V'}
    {h' : Toric.IsIntegralLattice i'} {H' : DirectedWallSpaces ρ' ℳ}
    (hD : ∀ j, (D.wall j).IsFullHyperplane) (e : Toric.IntegralAffineEquiv h h')
    (E : DirectedWallSpaces.CoordinateChange d d' H H') (hE : E.tangentEquiv = e.latticeEquiv) :
    haveI : Module.Free ℤ Γ' := .of_equiv E.degreeEquiv.toIntLinearEquiv
    (D.scat hD).image e E hE =
      (D.image e E hE).scat fun j => D.isFullHyperplane_image_wall e E hE (hD j) := by
  have : Module.Free ℤ Γ' := .of_equiv E.degreeEquiv.toIntLinearEquiv
  obtain ⟨_, _, F, hF, -⟩ := exists_outgoingCompletion hD
  rw [← hF.equivalenceClass_eq_scat hD, EquivalenceClass.image_equivalenceClass]
  exact (hF.image e E hE).equivalenceClass_eq_scat _

end Scat

end TauCeti.DirectedDiagram
