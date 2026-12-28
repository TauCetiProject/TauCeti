/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.TotallyPositive
public import Mathlib.FieldTheory.Galois.Abelian
import TauCeti.FieldTheory.Galois.Compositum
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.TotallyPositiveNorm
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Norm
import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity

/-!
# The translation theorem of class field theory

Let `E' / E` be a finite abelian extension of number fields, `K / E` any finite extension, and
`L = K E'` the compositum. Then the norm group of `L / K` is the preimage of the norm group of
`E' / E` under `N_{K/E}`: an idele class `c` of `K` is a norm from `L` exactly when `N_{K/E}(c)` is
a norm from `E'`.

One direction is transitivity of norms. For the other, embed `L` in a finite Galois extension
`M / E`. By norm functoriality of the global Artin map, an automorphism `σ` of `M / K` that
represents the Artin symbol of `c` also represents that of `N_{K/E}(c)`. If `N_{K/E}(c)` is a norm
from `E'`, then `σ` is trivial on `E'`. It is trivial on `K` too, so it is trivial on `L`. No
normality of `K / E` or `L / E` is needed.

## Main results

* `TauCeti.ClassFieldTheory.mem_range_ideleClassNormMap_iff_of_sup_eq_top`: the translation theorem
  for idele classes.
* `TauCeti.ClassFieldTheory.mem_finiteIdeleNormGroupWithTotallyPositiveUnits_iff_of_sup_eq_top`:
  the translation theorem for finite ideles, up to totally positive elements.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter IV, §6 (functoriality of the reciprocity map).

The argument is that of the private lemma `New.IsStep.exists_eq_principalIdele_mul_adeleNorm` in
`src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
stated there for a cyclic extension of CM fields of prime degree.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped IsMulCommutative

namespace TauCeti.ClassFieldTheory

variable {E E' K L : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] [Field K]
  [NumberField K] [Field L] [NumberField L] [Algebra E E'] [Algebra E K] [Algebra E L]
  [Algebra E' L] [Algebra K L] [IsScalarTower E E' L] [IsScalarTower E K L]

/-- The norm criterion of the translation theorem inside a finite Galois extension `M / E`
containing `L = K E'`. -/
private theorem mem_range_ideleClassNormMap_of_isGalois (M : Type) [Field M] [NumberField M]
    [Algebra E M] [Algebra K M] [Algebra L M] [IsScalarTower E K M] [IsScalarTower E L M]
    [IsScalarTower K L M] [IsGalois E M] [IsAbelianGalois E E'] [IsGalois K L]
    (hL : (IsScalarTower.toAlgHom E K L).fieldRange ⊔ (IsScalarTower.toAlgHom E E' L).fieldRange =
      ⊤) {c : IdeleClassGroup (𝓞 K) K}
    (hc : ideleClassNormMap E K c ∈ (ideleClassNormMap E E' :
      IdeleClassGroup (𝓞 E') E' →* IdeleClassGroup (𝓞 E) E).range) :
    c ∈ (ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
  have : IsGalois K M := .tower_top_of_isGalois E K M
  let ι : M →ₐ[E] SeparableClosure E := IsSepClosed.lift
  let ι' : M →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let f : E' →ₐ[E] M := (IsScalarTower.toAlgHom E L M).comp (IsScalarTower.toAlgHom E E' L)
  let j : L →ₐ[K] M := IsScalarTower.toAlgHom K L M
  -- Represent the Artin symbol of `c` for `M / K` by an automorphism `σ`.
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(M/K), Group.Abelianization.of σ =
      (globalArtinMap K M ι' (.ofMul c)).toMul := QuotientGroup.mk_surjective _
  -- `σ` also represents the symbol of `N_{K/E} c` for `M / E`, which is trivial on `E'`.
  have h₁ : Group.Abelianization.of (f.restrictNormalHom (σ.restrictScalars E)) = 1 := by
    have h := globalArtinMap_ideleClassNormMap ι ι' c
    have h' := DFunLike.congr_fun (globalArtinMap_comp E M f ι) (.ofMul (ideleClassNormMap E K c))
    rw [(globalArtinMap_eq_zero_iff E E' (ι.comp f) _).mpr hc, AddMonoidHom.comp_apply, h] at h'
    simpa [← hσ] using congrArg Additive.toMul h'
  have h₂ : f.restrictNormalHom (σ.restrictScalars E) = 1 :=
    Group.Abelianization.of_injective (h₁.trans (map_one _).symm)
  -- So `σ` fixes `K` and `E'`, hence `L`.
  have h₃ : j.restrictNormalHom σ = 1 := by
    refine IntermediateField.algEquiv_eq_one_of_adjoin_eq_top
      ((AlgHom.adjoin_range_eq_top_iff_fieldRange_sup_fieldRange_eq_top _).mpr hL) ?_
    rintro _ ⟨y, rfl⟩
    refine j.injective ((j.restrictNormalHom_commutes σ _).trans ?_)
    simpa [f, j, IsScalarTower.toAlgHom_apply] using f.restrictNormalHom_eq_iff.mp h₂ y
  rw [← globalArtinMap_eq_zero_iff K L (ι'.comp j), ← globalArtinMap_comp K M j ι',
    AddMonoidHom.comp_apply, ← ofMul_toMul (globalArtinMap K M ι' (.ofMul c)), ← hσ]
  simp [h₃]

/-- **The translation theorem of class field theory.** Let `E' / E` be a finite abelian extension
of number fields, `K / E` any finite extension, and `L = K E'`. An idele class `c` of `K` is a norm
from `L` if and only if `N_{K/E}(c)` is a norm from `E'`. In other words, the norm group of `L / K`
is the preimage under `N_{K/E}` of the norm group of `E' / E`. -/
theorem mem_range_ideleClassNormMap_iff_of_sup_eq_top [IsAbelianGalois E E']
    (hL : (IsScalarTower.toAlgHom E K L).fieldRange ⊔ (IsScalarTower.toAlgHom E E' L).fieldRange =
      ⊤) (c : IdeleClassGroup (𝓞 K) K) :
    c ∈ (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range ↔
      ideleClassNormMap E K c ∈ (ideleClassNormMap E E' :
        IdeleClassGroup (𝓞 E') E' →* IdeleClassGroup (𝓞 E) E).range := by
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨ideleClassNormMap E' L d, ?_⟩
    simpa only [ContinuousMonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_ofClass] using
      DFunLike.congr_fun
        ((ideleClassNormMap_comp E E' L).trans (ideleClassNormMap_comp E K L).symm) d
  · intro hc
    have : IsGalois K L := .tower_top_of_fieldRange_sup_fieldRange_eq_top hL
    let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
    let : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
    have : IsScalarTower K L M := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower E K M := .of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply K L M, ← IsScalarTower.algebraMap_apply E K L,
        ← IsScalarTower.algebraMap_apply E L M]
    have : NumberField M := .of_module_finite E M
    exact mem_range_ideleClassNormMap_of_isGalois M hL hc

/-- **The translation theorem on finite ideles.** Let `E' / E` be a finite abelian extension of
number fields, `K / E` any finite extension, and `L = K E'`. A finite idele `a` of `K` is a totally
positive element of `Kˣ` times a norm from `L` if and only if `N_{K/E}(a)` is a totally positive
element of `Eˣ` times a norm from `E'`. -/
theorem mem_finiteIdeleNormGroupWithTotallyPositiveUnits_iff_of_sup_eq_top [IsAbelianGalois E E']
    (hL : (IsScalarTower.toAlgHom E K L).fieldRange ⊔ (IsScalarTower.toAlgHom E E' L).fieldRange =
      ⊤) (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    a ∈ finiteIdeleNormGroupWithTotallyPositiveUnits K L ↔
      Units.map (finiteAdeleNorm E K) a ∈ finiteIdeleNormGroupWithTotallyPositiveUnits E E' := by
  have : IsGalois K L := .tower_top_of_fieldRange_sup_fieldRange_eq_top hL
  rw [← comap_range_ideleClassNormMap_eq_finiteIdeleNormGroupWithTotallyPositiveUnits,
    ← comap_range_ideleClassNormMap_eq_finiteIdeleNormGroupWithTotallyPositiveUnits,
    Subgroup.mem_comap, Subgroup.mem_comap]
  refine (mem_range_ideleClassNormMap_iff_of_sup_eq_top hL _).trans ?_
  simp

end TauCeti.ClassFieldTheory
