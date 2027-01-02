/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Conjugation
import TauCeti.LinearAlgebra.RootSystem.EquivComp
import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

/-!
# The absolute roots and Weyl group in coordinates

Given an identification of the character lattice with an additive group, express
restriction to the torus in these coordinates. The nontrivial adjoint weights are
the roots of the transported root datum, and its reflections come from the normalizer.
-/

public section

noncomputable section

open CategoryTheory RootPairing

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
  {ι X Y L : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup L]
  (D : AbsoluteRootData H ι X Y) (e : X ≃ₗ[ℤ] L)

local notation "Ω" => AlgebraicClosure k

/-- The chosen coordinates on the characters of the rational torus. -/
def geometricCoordinates :
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj D.torus) ≃*
      Multiplicative L :=
  AddEquiv.toMultiplicativeRight (D.characterEquiv.symm.trans e).toAddEquiv

/-- The coordinates first identify a character with its lattice element and then
apply the given isomorphism of lattices. -/
theorem geometricCoordinates_def :
    D.geometricCoordinates e =
      AddEquiv.toMultiplicativeRight (D.characterEquiv.symm.trans e).toAddEquiv :=
  (rfl)

@[simp]
theorem geometricCoordinates_apply (x : X) :
    D.geometricCoordinates e (D.characterEquiv x).toMul = Multiplicative.ofAdd (e x) := by
  simp [geometricCoordinates]

/-- Inverse coordinates give the character corresponding to the inverse lattice map. -/
@[simp]
theorem geometricCoordinates_symm_apply (y : L) :
    (D.geometricCoordinates e).symm (Multiplicative.ofAdd y) =
      (D.characterEquiv (e.symm y)).toMul := by
  apply (D.geometricCoordinates e).injective
  rw [MulEquiv.apply_symm_apply, geometricCoordinates_apply, LinearEquiv.apply_symm_apply]

/-- Transporting a character and then taking coordinates amounts to composing
the two lattice maps. -/
theorem characterMulEquiv_trans_geometricCoordinates
    {H' : FiniteTypeCommHopfAlgCat.{u, u} k}
    {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    (D' : AbsoluteRootData H' ι' X' Y') (g : X ≃ₗ[ℤ] X') (e' : X' ≃ₗ[ℤ] L) :
    (D.characterMulEquiv D' g).trans (D'.geometricCoordinates e') =
      D.geometricCoordinates (g.trans e') := by
  refine MulEquiv.ext fun χ ↦ ?_
  obtain ⟨x, rfl⟩ : ∃ x, (D.characterEquiv x).toMul = χ :=
    ⟨D.characterEquiv.symm (.ofMul χ), by rw [LinearEquiv.apply_symm_apply, toMul_ofMul]⟩
  rw [MulEquiv.trans_apply, characterMulEquiv_apply, geometricCoordinates_apply,
    geometricCoordinates_apply, LinearEquiv.trans_apply]

/-- Restriction to the torus expressed in the coordinates given by `e`. -/
abbrev torusRestrictionIn :=
  (MonoidAlgebra.domCongrBialgEquiv Ω Ω (D.geometricCoordinates e)).toBialgHom.comp
    D.torusRestriction

/-- A change of coordinates preserves surjectivity of restriction to the torus. -/
theorem torusRestrictionIn_surjective : Function.Surjective (D.torusRestrictionIn e) :=
  (MonoidAlgebra.domCongrBialgEquiv Ω Ω (D.geometricCoordinates e)).surjective.comp
    D.torusRestriction_surjective

/-- The nonzero adjoint weights in the new coordinates are the transported roots. -/
theorem nontrivialAdjointWeights_torusRestrictionIn :
    Derivation.nontrivialAdjointWeights (D.torusRestrictionIn e) =
      Set.range fun i ↦ Multiplicative.ofAdd ((D.rootDatum.mapDual (.refl ι) e).root i) := by
  ext χ
  obtain ⟨χ, rfl⟩ := (D.geometricCoordinates e).surjective χ
  have hχ := D.torus.mem_absoluteRoots_iff D.isTorus (χ := .ofMul χ)
  rw [toMul_ofMul, ← torusRestriction_def] at hχ
  rw [torusRestrictionIn, MulEquiv.mem_nontrivialAdjointWeights_domCongr_iff,
    ← hχ, D.mem_absoluteRoots_iff]
  refine exists_congr fun i ↦ ?_
  simp only [mapDual_root_apply, _root_.Equiv.refl_symm, _root_.Equiv.refl_apply,
    ← D.geometricCoordinates_apply, (D.geometricCoordinates e).injective.eq_iff,
    ← Additive.toMul.injective.eq_iff, toMul_ofMul]

/-- The action of a transported automorphism is the conjugate of the original
action on characters by the chosen coordinates. -/
theorem toMulAut_autCongr_equivMapDual (f : D.rootDatum.Aut) :
    MulDistribMulAction.toMulAut (D.rootDatum.mapDual (.refl ι) e).Aut (Multiplicative L)
        ((D.rootDatum.equivMapDual (.refl ι) e).autCongr f) =
      ((D.geometricCoordinates e).symm.trans (D.characterMulEquiv D f.weightEquiv)).trans
        (D.geometricCoordinates e) := by
  ext1 χ
  obtain ⟨x, rfl⟩ : ∃ x, Multiplicative.ofAdd (e x) = χ :=
    ⟨e.symm χ.toAdd, by rw [LinearEquiv.apply_symm_apply, ofAdd_toAdd]⟩
  let E := D.rootDatum.equivMapDual (.refl ι) e
  have he (x : X) : E.weightEquiv x = e x :=
    LinearEquiv.congr_fun (D.rootDatum.equivMapDual_weightEquiv _ _) x
  have hsmul := (E.autCongr_smul f x).trans (he (f • x))
  rw [he] at hsmul
  simp only [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
    ← Multiplicative.ofAdd_smul, MulEquiv.trans_apply]
  rw [hsmul, ← D.geometricCoordinates_apply e x, MulEquiv.symm_apply_apply,
    characterMulEquiv_apply, geometricCoordinates_apply, ← Equiv.weightHom_apply_eq_smul,
    Equiv.weightHom_apply]

/-- The action of an automorphism belongs to the Weyl group independently of the
coordinates on the torus. -/
theorem toMulAut_autCongr_mem_weylGroup_iff (f : D.rootDatum.Aut) :
    MulDistribMulAction.toMulAut (D.rootDatum.mapDual (.refl ι) e).Aut (Multiplicative L)
        ((D.rootDatum.equivMapDual (.refl ι) e).autCongr f) ∈
        BialgHom.weylGroup (D.torusRestrictionIn e) (D.torusRestrictionIn_surjective e) ↔
      D.characterMulEquiv D f.weightEquiv ∈ D.torus.absoluteWeylGroup D.isTorus := by
  rw [toMulAut_autCongr_equivMapDual, D.torus.absoluteWeylGroup_def,
    (BialgHom.isConjugationEquiv_domCongr D.torusRestriction
      (D.geometricCoordinates e)).symm_trans_trans_mem_weylGroup_iff
        D.torusRestriction_surjective (D.torusRestrictionIn_surjective e)]
  simp only [torusRestriction_def]

/-- In any choice of coordinates each root reflection comes from the normalizer. -/
theorem reflection_mem_weylGroup_torusRestrictionIn (i : ι) :
    MulDistribMulAction.toMulAut (D.rootDatum.mapDual (.refl ι) e).Aut (Multiplicative L)
      (Equiv.reflection (D.rootDatum.mapDual (.refl ι) e) i) ∈
        BialgHom.weylGroup (D.torusRestrictionIn e) (D.torusRestrictionIn_surjective e) := by
  have h := (D.toMulAut_autCongr_mem_weylGroup_iff e (Equiv.reflection D.rootDatum i)).mpr <| by
    rw [Equiv.reflection_weightEquiv]
    exact D.characterMulEquiv_reflection_mem_absoluteWeylGroup i
  rwa [Equiv.autCongr_reflection, D.rootDatum.equivMapDual_indexEquiv] at h

end TauCeti.AbsoluteRootData
