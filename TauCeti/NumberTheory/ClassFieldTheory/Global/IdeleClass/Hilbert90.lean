/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SecondInequality
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange.Range
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent

/-!
# Hilbert 90 for idele classes and Galois-invariant Hecke characters

Let `L/K` be a cyclic extension of number fields and `σ` a generator of its Galois group. Since
`H¹(Gal(L/K), C_L) = 0`, an idele class of `L` has norm `1` in `C_K` exactly when it is `d / σ d`
for an idele class `d` of `L`.

For Hecke characters this describes the image of base change. A Hecke character `θ` of `L` is of the
form `χ ∘ N_{L/K}` exactly when it is trivial on the idele classes of norm `1`
(`TauCeti.GlobalNumberFields.HeckeCharacter.mem_range_baseChange_iff`), and since `L/K` is cyclic
this says that `θ` is invariant under the Galois group.

## Main results

* `TauCeti.GlobalNumberFields.ideleClassNormMap_eq_one_iff_exists_div_smul`: Hilbert 90 for the
  idele classes of a cyclic extension.
* `TauCeti.GlobalNumberFields.HeckeCharacter.mem_range_baseChange_iff_forall_apply_smul_eq`: for a
  cyclic extension, a Hecke character is a base change exactly when it is Galois-invariant.

## References

* J. Tate, *Global class field theory*, in J. W. S. Cassels, A. Fröhlich, *Algebraic Number Theory*,
  Chapter VII, §9.
* R. P. Langlands, *Base change for GL(2)*, Annals of Mathematics Studies 96 (1980), §2, for the
  descent of invariant characters.
-/

public section

open NumberField TauCeti.ClassFieldTheory
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **Hilbert 90 for idele classes**: for a cyclic extension `L/K` of number fields with generator
`σ`, an idele class of `L` has norm `1` if and only if it is the quotient of an idele class by its
translate under `σ`. -/
theorem ideleClassNormMap_eq_one_iff_exists_div_smul [IsGalois K L] {σ : Gal(L/K)}
    (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (c : IdeleClassGroup (𝓞 L) L) :
    ideleClassNormMap K L c = 1 ↔ ∃ d : IdeleClassGroup (𝓞 L) L, d / σ • d = c := by
  have := subsingleton_groupCohomology_one_ideleClassRep K L
  refine Iff.trans ?_ (Rep.FiniteCyclicGroup.prod_smul_eq_one_iff_exists_div_smul
    (M := IdeleClassGroup (𝓞 L) L) hσ)
  rw [← ideleClassExtension_ideleClassNormMap,
    map_eq_one_iff _ (ideleClassExtension_injective K L)]

namespace HeckeCharacter

/-- **Descent of Galois-invariant Hecke characters.** For a cyclic extension `L/K` of number fields
with generator `σ`, a Hecke character `θ` of `L` is of the form `χ ∘ N_{L/K}` exactly when
`θ (σ c) = θ c` for all idele classes `c` of `L`. -/
theorem mem_range_baseChange_iff_forall_apply_smul_eq [IsGalois K L] {σ : Gal(L/K)}
    (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) {θ : HeckeCharacter L} :
    θ ∈ (baseChange L : HeckeCharacter K →* HeckeCharacter L).range ↔
      ∀ c, θ (σ • c) = θ c := by
  simp only [mem_range_baseChange_iff, ideleClassNormMap_eq_one_iff_exists_div_smul hσ,
    forall_exists_index, forall_apply_eq_imp_iff]
  exact forall_congr' fun c ↦ by rw [map_div, div_eq_one, eq_comm]

end HeckeCharacter

end TauCeti.GlobalNumberFields
