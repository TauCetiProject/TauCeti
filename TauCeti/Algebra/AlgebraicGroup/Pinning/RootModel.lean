/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic

/-!
# Realizing a based root datum in a pinned group

The torus in a pinning is split with a specified parametrization. The
identification of its character lattice with X identifies its cocharacter
lattice with Y by the perfect pairing. We require the adjoint weights,
the simple roots selected by the Borel and the normalizer action on
characters to be those of the given datum. In particular the coroots
can be read off from actual reflections, including on the central part.

This is the geometric input to the absolute based root datum and its
integral dual in ReductiveGroupsPartII §RG2.5.1. The model is data. Its
existence for a given root datum is a separate construction.
-/

public section

noncomputable section

namespace TauCeti.Pinning

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ}

/-- A realization in an actual pinned group. The Weyl group on the left
is the image of the torus normalizer on the character lattice. -/
structure RootModel (p : Pinning R H r) {P : RootDatum ι X Y} (b : P.Base) where
  /-- The datum is reduced. -/
  reduced : P.IsReduced
  /-- Identify the weight lattice, including central characters, in torus coordinates. -/
  character : X ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ)
  /-- The roots are the nontrivial adjoint weights. -/
  roots : Set.range (fun i ↦ Multiplicative.ofAdd (character (P.root i))) =
    Derivation.nontrivialAdjointWeights p.torus.coordinateMap.hom
  /-- The Borel selects the given base. -/
  simple : ∀ i, i ∈ b.support ↔ p.torus.IsSimpleRoot p.borel (character (P.root i))
  /-- Identify the Weyl group of the pinned torus with that of the datum. -/
  weyl : BialgHom.weylGroup p.torus.coordinateMap.hom p.torus.surjective ≃* P.weylGroup
  /-- The two actions agree on the full character lattice. -/
  weyl_apply : ∀ w x, character ((weyl w).val.weightMap x) =
    Multiplicative.toAdd (w.val (.ofAdd (character x)))

namespace RootModel

variable {P : RootDatum ι X Y} {b : P.Base} {p : Pinning R H r} (M : p.RootModel b)

include M in
/-- Finiteness comes from the adjoint representation of the pinned group. -/
theorem finite : Finite ι := by
  have hf := Derivation.finite_nontrivialAdjointWeights p.torus.coordinateMap.hom
  rw [← M.roots] at hf
  exact (Set.finite_range_iff (Multiplicative.ofAdd.injective.comp
    (M.character.injective.comp P.root.injective))).mp hf

include M in
/-- The rank is fixed by the torus, including for tori with no roots. -/
theorem finrank_character : Module.finrank ℤ X = r := by
  rw [M.character.finrank_eq]
  simp

/-- The cocharacters are the full integral dual of the geometric characters. -/
@[expose] def cocharacter : Y ≃ₗ[ℤ] Module.Dual ℤ (ULift.{u} (Fin r) →₀ ℤ) :=
  P.toLinearMap.flip.toPerfPair.trans M.character.symm.dualMap

theorem cocharacter_apply (y : Y) (x : X) :
    M.cocharacter y (M.character x) = P.toLinearMap x y := by
  change P.toLinearMap (M.character.symm (M.character x)) y = _
  rw [LinearEquiv.symm_apply_apply]

/-- Every Weyl element is realized by inverse conjugation by a point, with
the specified action on all the torus characters. -/
theorem exists_normalizer_of_weylGroup (w : P.weylGroup) :
    ∃ (g : WithConv (H →ₐ[R] R)) (v : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))),
      p.torus.coordinateMap.hom.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
        (MonoidAlgebra.domCongr R R v).toAlgHom.comp p.torus.coordinateMap.hom.toAlgHom ∧
      ∀ x, M.character (w.val.weightMap x) =
        Multiplicative.toAdd (v (.ofAdd (M.character x))) := by
  let v := M.weyl.symm w
  obtain ⟨g, hg⟩ := (BialgHom.mem_weylGroup_iff _ p.torus.surjective).mp v.property
  refine ⟨g, v.val, hg, fun x ↦ ?_⟩
  have h := M.weyl_apply (M.weyl.symm w) x
  rw [MulEquiv.apply_symm_apply] at h
  exact h

/-- The reflection attached to a root is the action of an actual
normalizer element, with exponent given by the specified coroot. -/
theorem exists_normalizer_reflection (i : ι) :
    ∃ (g : WithConv (H →ₐ[R] R)) (v : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))),
      p.torus.coordinateMap.hom.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
        (MonoidAlgebra.domCongr R R v).toAlgHom.comp p.torus.coordinateMap.hom.toAlgHom ∧
      ∀ x, M.character (x - P.toLinearMap x (P.coroot i) • P.root i) =
        Multiplicative.toAdd (v (.ofAdd (M.character x))) := by
  obtain ⟨g, v, h, h'⟩ := M.exists_normalizer_of_weylGroup (RootPairing.weylGroup.ofIdx P i)
  refine ⟨g, v, h, fun x ↦ ?_⟩
  have hx := h' x
  change M.character (P.reflection i x) = _ at hx
  rw [P.reflection_apply] at hx
  exact hx

end RootModel

end TauCeti.Pinning
