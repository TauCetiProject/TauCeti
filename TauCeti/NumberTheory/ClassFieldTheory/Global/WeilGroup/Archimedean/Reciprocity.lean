/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Archimedean.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Quasicharacter
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Norm

/-!
# Quasicharacters and the local Weil maps at the infinite places

Let `L/K` be a finite Galois extension of number fields and `v` an infinite place of `K`. The
homomorphism `W_{L/K} → C_K` identifies the abelianization of the relative Weil group with the idele
class group of `K`. This file computes its composite with the local Weil map at `v`: it is the
inverse of the arithmetic local Artin map of `K_v`, followed by the inclusion of `K_vˣ` in `C_K`.
That inverse is `z ↦ z⁻¹` on `W_ℂ = ℂˣ` if `v` is complex, and `x ↦ (N x)⁻¹` for the norm
`N : W_ℝ → ℝˣ` if `v` is real. Hence the restriction to the Weil group of `K_v` of the
quasicharacter of a Hecke character `χ` is the component of `χ` at `v`, composed with the inverse of
the arithmetic local Artin map.

The local Weil maps preserve the norm: the norm of `W_{L/K}` restricts to the norm `z ↦ |z|²` of
`W_ℂ` and to the norm `x ↦ |N x|` of `W_ℝ`.

## Main results

All in the namespace `TauCeti.ClassFieldTheory`:

* `relativeGlobalWeilToIdeleClass_relativeComplexWeilMap`,
  `relativeGlobalWeilToIdeleClass_relativeRealWeilMap`: the composite of the local Weil map with
  `W_{L/K} → C_K`.
* `relativeGlobalWeilHomEquiv_relativeComplexWeilMap`,
  `relativeGlobalWeilHomEquiv_relativeRealWeilMap`: the restriction of the quasicharacter of a Hecke
  character is its local component, composed with the inverse of the arithmetic local Artin map.
* `coe_relativeGlobalWeilAbsNorm_relativeComplexWeilMap`,
  `coe_relativeGlobalWeilAbsNorm_relativeRealWeilMap`: the local Weil maps preserve the norm.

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

/-- **Reciprocity at a complex embedding**: the composite `W_ℂ → W_{L/K} → C_K` is `z ↦ z⁻¹`, the
inverse of the arithmetic local Artin map of `ℂ`, followed by the homomorphism `ℂˣ → C_K` of the
restriction of `τ` to `K`. -/
@[simp]
theorem relativeGlobalWeilToIdeleClass_relativeComplexWeilMap (τ : L →+* ℂ)
    (z : WeilGroupComplex) :
    relativeGlobalWeilToIdeleClass K L (relativeComplexWeilMap K τ z) =
      complexIdeleClassMap (τ.comp (algebraMap K L)) z⁻¹ := by
  rw [relativeComplexWeilMap_apply, relativeGlobalWeilToIdeleClass_inl,
    ideleClassNormMap_complexIdeleClassMap]

/-- **Reciprocity at a real place** `v` of `K`: the composite `W_ℝ → W_{L/K} → C_K` is the inverse
of the norm `W_ℝ → ℝˣ`, which induces the inverse of the arithmetic local Artin map of `ℝ`, followed
by the inclusion of `ℝˣ` in `C_K` at `v`. -/
@[simp]
theorem relativeGlobalWeilToIdeleClass_relativeRealWeilMap
    (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap K L))) (x : WeilGroupReal) :
    relativeGlobalWeilToIdeleClass K L (relativeRealWeilMap hτ x) =
      realIdeleClassMap (mk (τ.comp (algebraMap K L))) (WeilGroupReal.norm x)⁻¹ :=
  ideleClassExtension_injective K L <| by
    rw [ideleClassExtension_relativeGlobalWeilToIdeleClass, transfer_relativeRealWeilMap]

/-! ### Quasicharacters -/

/-- **Local restriction at a complex embedding.** The restriction to `W_ℂ = ℂˣ` of the
quasicharacter of a Hecke character `χ` of `K` is the inverse `z ↦ z⁻¹` of the arithmetic local
Artin map of `ℂ`, followed by the norm `ℂˣ → K_vˣ` along `τ` and the component of `χ` at the place
`v` of `K` below that of `τ`. If `v` is complex this norm is the isomorphism `ℂˣ ≃ K_vˣ` given by
`τ`. -/
theorem relativeGlobalWeilHomEquiv_relativeComplexWeilMap (χ : HeckeCharacter K) (τ : L →+* ℂ)
    (z : WeilGroupComplex) :
    relativeGlobalWeilHomEquiv K L ℂˣ χ (relativeComplexWeilMap K τ z) =
      χ.infiniteComponent (mk (τ.comp (algebraMap K L)))
        (Completion.complexNorm (mk (τ.comp (algebraMap K L))) (τ.comp (algebraMap K L)) z⁻¹) := by
  rw [relativeGlobalWeilHomEquiv_apply, relativeGlobalWeilToIdeleClass_relativeComplexWeilMap,
    complexIdeleClassMap_apply rfl, HeckeCharacter.infiniteComponent_apply]

/-- **Local restriction at a real place** `v` of `K`. The restriction to `W_ℝ` of the quasicharacter
of a Hecke character `χ` of `K` is the inverse of the norm `W_ℝ → ℝˣ`, which induces the inverse of
the arithmetic local Artin map of `ℝ`, followed by the component of `χ` at `v`. -/
theorem relativeGlobalWeilHomEquiv_relativeRealWeilMap (χ : HeckeCharacter K)
    (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap K L))) (x : WeilGroupReal) :
    relativeGlobalWeilHomEquiv K L ℂˣ χ (relativeRealWeilMap hτ x) =
      χ.infiniteComponent (mk (τ.comp (algebraMap K L)))
        (Units.map (Completion.ofReal _).toMonoidHom (WeilGroupReal.norm x)⁻¹) := by
  rw [relativeGlobalWeilHomEquiv_apply, relativeGlobalWeilToIdeleClass_relativeRealWeilMap,
    realIdeleClassMap_apply, HeckeCharacter.infiniteComponent_apply]

/-! ### The norm -/

/-- **The local Weil map of a complex embedding preserves the norm**: the image of `z ∈ W_ℂ` in
`W_{L/K}` has the norm `|z|²` of `z`. -/
@[simp]
theorem coe_relativeGlobalWeilAbsNorm_relativeComplexWeilMap (τ : L →+* ℂ)
    (z : WeilGroupComplex) :
    ((relativeGlobalWeilAbsNorm K L (relativeComplexWeilMap K τ z) : ℝ≥0) : ℝ) =
      ((WeilGroupComplex.absNorm z : ℝˣ) : ℝ) := by
  rw [relativeComplexWeilMap_apply, map_inv, map_inv, map_inv, relativeGlobalWeilAbsNorm_inl,
    inv_inv, coe_ideleClassNorm_complexIdeleClassMap, WeilGroupComplex.coe_absNorm]

/-- **The local Weil map at a real place preserves the norm**: the image of `x ∈ W_ℝ` in `W_{L/K}`
has the norm `|N x|` of `x`, for the norm `N : W_ℝ → ℝˣ`. -/
@[simp]
theorem coe_relativeGlobalWeilAbsNorm_relativeRealWeilMap
    (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap K L))) (x : WeilGroupReal) :
    ((relativeGlobalWeilAbsNorm K L (relativeRealWeilMap hτ x) : ℝ≥0) : ℝ) =
      ((WeilGroupReal.absNorm x : ℝˣ) : ℝ) := by
  rw [relativeGlobalWeilAbsNorm_of_transfer_eq (transfer_relativeRealWeilMap hτ x), map_inv,
    map_inv, inv_inv, coe_ideleClassNorm_realIdeleClassMap, (isReal_mk_iff.2 hτ).mult_eq_one,
    pow_one, WeilGroupReal.coe_absNorm]

end TauCeti.ClassFieldTheory
