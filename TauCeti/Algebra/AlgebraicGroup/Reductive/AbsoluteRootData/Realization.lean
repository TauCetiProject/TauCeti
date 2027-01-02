/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Coordinates
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Borel
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange

/-!
# Realizing an absolute root datum on the geometric fiber

A basis of the character lattice gives coordinates on the original maximal torus
after extension to the algebraic closure. In characteristic zero a Borel containing
this torus realizes the given base.
-/

public section

noncomputable section

open CategoryTheory RootPairing
open scoped TensorProduct

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)
  {r : ℕ} (e : X ≃ₗ[ℤ] (ULift.{u} (Fin r) →₀ ℤ))

local notation "Ω" => AlgebraicClosure k
local notation "G" => CommHopfAlgCat.baseChange (K := Ω) H.obj

/-- A basis of the character lattice indexed in the universe of the ground field.
It fixes the coordinates of the torus in the geometric realization. -/
def geometricBasis : Module.Basis (ULift.{u} (Fin (Module.finrank ℤ X))) ℤ X :=
  have := D.module_free
  have := D.module_finite
  (Module.finBasis ℤ X).reindex _root_.Equiv.ulift.symm

private theorem ker_geometricCoordinates :
    let f := MonoidAlgebra.domCongrBialgEquiv Ω Ω (D.geometricCoordinates e)
    HopfIdeal.kerOfSurjective (f.toBialgHom.comp D.torusRestriction)
        (f.surjective.comp D.torusRestriction_surjective) =
      CommHopfAlgCat.baseChangeHopfIdeal (K := Ω) D.torus := by
  intro f
  ext x
  refine (HopfIdeal.mem_kerOfSurjective (f.toBialgHom.comp D.torusRestriction)
    (f.surjective.comp D.torusRestriction_surjective)).trans ?_
  rw [← D.torusRestriction_eq_zero_iff]
  exact map_eq_zero_iff f f.injective

/-- The geometric maximal torus in a given basis of the character lattice. -/
def geometricTorus : SplitMaximalTorus Ω G r where
  coordinateMap := _root_.CommHopfAlgCat.ofHom
    ((MonoidAlgebra.domCongrBialgEquiv Ω Ω (D.geometricCoordinates e)).toBialgHom.comp
      D.torusRestriction)
  surjective := (MonoidAlgebra.domCongrBialgEquiv Ω Ω
    (D.geometricCoordinates e)).surjective.comp D.torusRestriction_surjective
  maximal := by
    intro L _ _ _
    apply HopfIdeal.IsMaximalTorus.baseChange
    convert D.isMaximalTorus_baseChange using 1
    exact D.ker_geometricCoordinates e

/-- Restriction to the geometric torus in the chosen coordinates. -/
@[simp]
theorem geometricTorus_coordinateMap :
    (D.geometricTorus e).coordinateMap = _root_.CommHopfAlgCat.ofHom
      ((MonoidAlgebra.domCongrBialgEquiv Ω Ω (D.geometricCoordinates e)).toBialgHom.comp
        D.torusRestriction) :=
  (rfl)

/-- The chosen coordinates leave the underlying maximal torus unchanged. -/
@[simp]
theorem definingIdeal_geometricTorus :
    (D.geometricTorus e).definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := Ω) D.torus := by
  rw [SplitMaximalTorus.definingIdeal_eq_kerOfSurjective]
  exact D.ker_geometricCoordinates e

/-- Conjugation induces the identification of characters of the rational torus with
those of the geometric torus in the chosen coordinates. -/
theorem isConjugationEquiv_geometricTorus :
    D.torusRestriction.IsConjugationEquiv (D.geometricTorus e).coordinateMap.hom
      (D.geometricCoordinates e) :=
  BialgHom.isConjugationEquiv_domCongr _ _

/-- The roots in geometric coordinates are precisely the nonzero adjoint weights. -/
theorem nontrivialAdjointWeights_geometricTorus :
    Derivation.nontrivialAdjointWeights (D.geometricTorus e).coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd
        ((D.rootDatum.mapDual (.refl ι) e).root i) :=
  D.nontrivialAdjointWeights_torusRestrictionIn e

/-- Every reflection in geometric coordinates comes from the normalizer. -/
theorem reflection_mem_weylGroup_geometricTorus (i : ι) :
    MulDistribMulAction.toMulAut (D.rootDatum.mapDual (.refl ι) e).Aut
      (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
      (Equiv.reflection (D.rootDatum.mapDual (.refl ι) e) i) ∈
        BialgHom.weylGroup (D.geometricTorus e).coordinateMap.hom
          (D.geometricTorus e).surjective :=
  D.reflection_mem_weylGroup_torusRestrictionIn e i

/-- For a given absolute root datum in characteristic zero there is a geometric Borel
containing the chosen torus and realizing the given base with the specified coordinates. -/
theorem exists_isBorelOver_geometricTorus [CharZero k] :
    ∃ B : HopfIdeal Ω G, B.IsBorelOver Ω G ∧ B ≤ (D.geometricTorus e).definingIdeal ∧
      ∃ M : (D.geometricTorus e).RootModel B D.base, M.characterEquiv = e := by
  let f := D.rootDatum.equivMapDual (.refl ι) e
  obtain ⟨B, hB, hBT, M, hM⟩ := (D.geometricTorus e).exists_isBorelOver_rootModel
    D.reductive.baseChange (D.base.map f) (D.nontrivialAdjointWeights_geometricTorus e)
    (D.reflection_mem_weylGroup_geometricTorus e)
  refine ⟨B, hB, hBT, M.map f.symm (Base.ext (by classical ext; simp)), ?_⟩
  rw [SplitMaximalTorus.RootModel.map_characterEquiv, hM]
  simp [f]

end TauCeti.AbsoluteRootData
