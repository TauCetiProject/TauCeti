/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Basic
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Borel
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange
import TauCeti.LinearAlgebra.RootSystem.EquivComp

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

/-- The chosen coordinates on the characters of the rational torus. -/
def geometricCoordinates :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus) ≃*
      Multiplicative (ULift.{u} (Fin r) →₀ ℤ) :=
  MulEquiv.toAdditive.symm (D.characterEquiv.symm.trans e).toAddEquiv

/-- The coordinates first identify a character with its lattice element and then
express that element in the given basis. -/
theorem geometricCoordinates_def :
    D.geometricCoordinates e =
      MulEquiv.toAdditive.symm (D.characterEquiv.symm.trans e).toAddEquiv :=
  (rfl)

@[simp]
theorem geometricCoordinates_apply (x : X) :
    D.geometricCoordinates e (D.characterEquiv x).toMul = Multiplicative.ofAdd (e x) := by
  change Multiplicative.ofAdd (e (D.characterEquiv.symm (D.characterEquiv x))) = _
  rw [LinearEquiv.symm_apply_apply]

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

/-- The character identification on the chosen torus is induced by the identity point. -/
theorem isConjugationEquiv_geometricTorus :
    D.torusRestriction.IsConjugationEquiv (D.geometricTorus e).coordinateMap.hom
      (D.geometricCoordinates e) :=
  BialgHom.isConjugationEquiv_domCongr _ _

/-- The roots in geometric coordinates are precisely the nonzero adjoint weights. -/
theorem nontrivialAdjointWeights_geometricTorus :
    Derivation.nontrivialAdjointWeights (D.geometricTorus e).coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd
        ((D.rootDatum.mapDual (.refl ι) e).root i) := by
  ext χ
  obtain ⟨χ, rfl⟩ := (D.geometricCoordinates e).surjective χ
  have hχ := D.torus.mem_absoluteRoots_iff D.isTorus (χ := .ofMul χ)
  rw [toMul_ofMul, ← torusRestriction_def] at hχ
  rw [(D.isConjugationEquiv_geometricTorus e).apply_mem_nontrivialAdjointWeights_iff,
    ← hχ, D.mem_absoluteRoots_iff]
  refine exists_congr fun i ↦ ?_
  simp only [mapDual_root_apply, _root_.Equiv.refl_symm, _root_.Equiv.refl_apply,
    ← D.geometricCoordinates_apply, (D.geometricCoordinates e).injective.eq_iff,
    ← Additive.toMul.injective.eq_iff, toMul_ofMul]

/-- Every reflection in geometric coordinates comes from the normalizer. -/
theorem reflection_mem_weylGroup_geometricTorus (i : ι) :
    MulDistribMulAction.toMulAut (D.rootDatum.mapDual (.refl ι) e).Aut
      (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))
      (Equiv.reflection (D.rootDatum.mapDual (.refl ι) e) i) ∈
        BialgHom.weylGroup (D.geometricTorus e).coordinateMap.hom
          (D.geometricTorus e).surjective := by
  obtain ⟨w, hw, hw'⟩ := D.exists_reflection i
  rw [D.torus.absoluteWeylGroup_def] at hw
  have h : ((D.geometricCoordinates e).symm.trans w).trans (D.geometricCoordinates e) ∈
      BialgHom.weylGroup (D.geometricTorus e).coordinateMap.hom
        (D.geometricTorus e).surjective := by
    rw [(D.isConjugationEquiv_geometricTorus e).symm_trans_trans_mem_weylGroup_iff
      D.torusRestriction_surjective (D.geometricTorus e).surjective]
    simpa only [torusRestriction_def] using hw
  convert h using 1
  ext1 χ
  obtain ⟨x, rfl⟩ : ∃ x, Multiplicative.ofAdd (e x) = χ :=
    ⟨e.symm χ.toAdd, by rw [LinearEquiv.apply_symm_apply, ofAdd_toAdd]⟩
  have key := (D.rootDatum.equivMapDual (.refl ι) e).weightEquiv_reflection i x
  rw [D.rootDatum.equivMapDual_indexEquiv, D.rootDatum.equivMapDual_weightEquiv,
    _root_.Equiv.refl_apply] at key
  simp only [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
    ← Multiplicative.ofAdd_smul, ← Equiv.weightHom_apply_eq_smul, Equiv.weightHom_apply,
    Equiv.reflection_weightEquiv, MulEquiv.trans_apply]
  rw [← D.geometricCoordinates_apply, MulEquiv.symm_apply_apply, ← hw',
    D.geometricCoordinates_apply, key]

/-- For a given absolute root datum in characteristic zero there is a geometric Borel
containing the chosen torus and realizing the given base with the specified coordinates. -/
theorem exists_isBorel_geometricTorus [CharZero k] :
    ∃ B : HopfIdeal Ω G, B.IsBorelOver Ω G ∧ B ≤ (D.geometricTorus e).definingIdeal ∧
      ∃ M : (D.geometricTorus e).RootModel B D.base, M.characterEquiv = e := by
  let f := D.rootDatum.equivMapDual (.refl ι) e
  obtain ⟨B, hB, hBT, M, hM⟩ := (D.geometricTorus e).exists_isBorel_rootModel
    D.reductive.baseChange (D.base.map f) (D.nontrivialAdjointWeights_geometricTorus e)
    (D.reflection_mem_weylGroup_geometricTorus e)
  refine ⟨B, hB, hBT, M.map f.symm (Base.ext (by classical ext; simp)), ?_⟩
  rw [SplitMaximalTorus.RootModel.map_characterEquiv, hM]
  simp [f]

end TauCeti.AbsoluteRootData
