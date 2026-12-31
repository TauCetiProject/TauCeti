/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Archimedean.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Quasicharacter

/-!
# Quasicharacters and the local Weil maps at the infinite places

Let `L/K` be a finite Galois extension of number fields and `v` an infinite place of `K`. The
homomorphism `W_{L/K} → C_K` identifies the abelianization of the relative Weil group with the idele
class group of `K`. This file computes its composite with the local Weil map at `v`: it is the
homomorphism from the Weil group of `K_v` to `K_vˣ`, which is the identity of `ℂˣ` if `v` is complex
and the norm `W_ℝ → ℝˣ` if `v` is real, followed by the inclusion of `K_vˣ` in `C_K`. Hence the
restriction to the Weil group of `K_v` of the quasicharacter of a Hecke character `χ` is the
component of `χ` at `v`.

The norm of `W_{L/K}` is the inverse of the idele class norm on `C_L`. So its restriction to the
Weil group of `K_v` is the inverse of the norm `z ↦ |z|²` of `W_ℂ` or `x ↦ |N x|` of `W_ℝ`.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`:

* `relativeGlobalWeilToIdeleClass_relativeComplexWeilMap`,
  `relativeGlobalWeilToIdeleClass_relativeRealWeilMap`: the composite of the local Weil map with
  `W_{L/K} → C_K`.
* `relativeGlobalWeilHomEquiv_relativeComplexWeilMap`,
  `relativeGlobalWeilHomEquiv_relativeRealWeilMap`: the restriction of the quasicharacter of a Hecke
  character is its local component.
* `coe_relativeGlobalWeilAbsNorm_relativeComplexWeilMap`,
  `coe_relativeGlobalWeilAbsNorm_relativeRealWeilMap`: the norm on the image of the local Weil map.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {τ : L →+* ℂ}

/-! ### The homomorphism to the idele classes -/

/-- **Reciprocity at a complex embedding**: the composite `W_ℂ → W_{L/K} → C_K` is the homomorphism
`ℂˣ → C_K` of the restriction of `τ` to `K`. -/
@[simp]
theorem relativeGlobalWeilToIdeleClass_relativeComplexWeilMap (τ : L →+* ℂ)
    (z : WeilGroupComplex) :
    relativeGlobalWeilToIdeleClass K L (relativeComplexWeilMap K τ z) =
      complexIdeleClassMap (τ.comp (algebraMap K L)) z := by
  rw [relativeComplexWeilMap_apply, relativeGlobalWeilToIdeleClass_inl,
    ideleClassNormMap_complexIdeleClassMap]

/-- **Reciprocity at a real place** `v` of `K`: the composite `W_ℝ → W_{L/K} → C_K` is the norm
`W_ℝ → ℝˣ`, which induces the isomorphism of the abelianization of `W_ℝ` with `ℝˣ`, followed by the
inclusion of `ℝˣ` in `C_K` at `v`. -/
@[simp]
theorem relativeGlobalWeilToIdeleClass_relativeRealWeilMap
    (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap K L))) (x : WeilGroupReal) :
    relativeGlobalWeilToIdeleClass K L (relativeRealWeilMap hτ x) =
      realIdeleClassMap (mk (τ.comp (algebraMap K L))) (WeilGroupReal.norm x) :=
  ideleClassExtension_injective K L <| by
    rw [ideleClassExtension_relativeGlobalWeilToIdeleClass, transfer_relativeRealWeilMap]

/-! ### Quasicharacters -/

/-- **Local restriction at a complex embedding.** The restriction to `W_ℂ = ℂˣ` of the
quasicharacter of a Hecke character `χ` of `K` is the component of `χ` at the place `v` of `K` below
that of `τ`, composed with the norm `ℂˣ → K_vˣ` along `τ`. If `v` is complex this norm is the
isomorphism `ℂˣ ≃ K_vˣ` given by `τ`. -/
theorem relativeGlobalWeilHomEquiv_relativeComplexWeilMap (χ : HeckeCharacter K) (τ : L →+* ℂ)
    (z : WeilGroupComplex) :
    relativeGlobalWeilHomEquiv K L ℂˣ χ (relativeComplexWeilMap K τ z) =
      χ.infiniteComponent (mk (τ.comp (algebraMap K L)))
        (Completion.complexNorm (mk (τ.comp (algebraMap K L))) (τ.comp (algebraMap K L)) z) := by
  rw [relativeGlobalWeilHomEquiv_apply, relativeGlobalWeilToIdeleClass_relativeComplexWeilMap,
    complexIdeleClassMap_apply rfl, HeckeCharacter.infiniteComponent_apply]

/-- **Local restriction at a real place** `v` of `K`. The restriction to `W_ℝ` of the quasicharacter
of a Hecke character `χ` of `K` is the component of `χ` at `v`, composed with the norm
`W_ℝ → ℝˣ`. -/
theorem relativeGlobalWeilHomEquiv_relativeRealWeilMap (χ : HeckeCharacter K)
    (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap K L))) (x : WeilGroupReal) :
    relativeGlobalWeilHomEquiv K L ℂˣ χ (relativeRealWeilMap hτ x) =
      χ.infiniteComponent (mk (τ.comp (algebraMap K L)))
        (Units.map (Completion.ofReal _).toMonoidHom (WeilGroupReal.norm x)) := by
  rw [relativeGlobalWeilHomEquiv_apply, relativeGlobalWeilToIdeleClass_relativeRealWeilMap,
    realIdeleClassMap_apply, HeckeCharacter.infiniteComponent_apply]

/-! ### The norm -/

/-- **The norm of the Weil group at a complex embedding**: the image of `z ∈ ℂˣ` in `W_{L/K}` has
norm `|z|⁻²`. This is the inverse of the norm `WeilGroupComplex.absNorm` of `W_ℂ`, because the norm
of `W_{L/K}` is the inverse of the idele class norm on `C_L`. -/
@[simp]
theorem coe_relativeGlobalWeilAbsNorm_relativeComplexWeilMap (τ : L →+* ℂ)
    (z : WeilGroupComplex) :
    ((relativeGlobalWeilAbsNorm K L (relativeComplexWeilMap K τ z) : ℝ≥0) : ℝ) =
      (‖(z : ℂ)‖ ^ 2)⁻¹ := by
  rw [relativeComplexWeilMap_apply, relativeGlobalWeilAbsNorm_inl, Units.val_inv_eq_inv_val,
    NNReal.coe_inv, coe_ideleClassNorm_complexIdeleClassMap]

/-- **The norm of the Weil group at a real place**: the image of `x ∈ W_ℝ` in `W_{L/K}` has norm
`|N x|⁻¹`, for the norm `N : W_ℝ → ℝˣ`. This is the inverse of the norm `WeilGroupReal.absNorm` of
`W_ℝ`, because the norm of `W_{L/K}` is the inverse of the idele class norm on `C_L`. -/
@[simp]
theorem coe_relativeGlobalWeilAbsNorm_relativeRealWeilMap
    (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap K L))) (x : WeilGroupReal) :
    ((relativeGlobalWeilAbsNorm K L (relativeRealWeilMap hτ x) : ℝ≥0) : ℝ) =
      |(WeilGroupReal.norm x : ℝ)|⁻¹ := by
  rw [relativeGlobalWeilAbsNorm_of_transfer_eq (transfer_relativeRealWeilMap hτ x),
    Units.val_inv_eq_inv_val, NNReal.coe_inv, coe_ideleClassNorm_realIdeleClassMap,
    (isReal_mk_iff.2 hτ).mult_eq_one, pow_one]

end TauCeti.ClassFieldTheory
