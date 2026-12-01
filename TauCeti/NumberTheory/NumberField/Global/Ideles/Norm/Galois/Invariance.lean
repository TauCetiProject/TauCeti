/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compatibility
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Basic

/-!
# Invariance of idele norms under field automorphisms

Let `L/K` be an extension of number fields and `σ ∈ Aut(L/K)`. The relative idele norm satisfies
`N_{L/K}(σ • x) = N_{L/K}(x)` for every idele `x` of `L`. Since the relative norm preserves the
global idele norm (`TauCeti.GlobalNumberFields.ideleNorm_ideleNormMap`), the idele norm (the
module `|x|_𝔸 = ∏_v |x_v|_v`, with squared absolute values at complex places) is invariant as
well: `|σ • x|_𝔸 = |x|_𝔸`. No Galois hypothesis is needed.

For a CM field `E`, with `σ` the complex conjugation `complexConj E ∈ Gal(E/E⁺)`, this says that
an idele and its complex conjugate have the same module. The companion fact that an idele `a` with
`a · conj a = 1` has module `1` needs only `ideleNorm_ideleNormMap`; it is
`TauCeti.GlobalNumberFields.ideleNorm_eq_one_of_mul_complexConj_smul_eq_one`, beside the norm-one
ideles of a CM field.

The proof passes to the fixed field `F` of `Aut(L/K)`, over which `L` is Galois with the same
automorphisms (Artin's theorem, `IsGalois.of_fixed_field`). Extended back to `L`, the norm
`N_{L/F}(x)` is the product `∏_τ τ • x` of the conjugates of `x`
(`TauCeti.GlobalNumberFields.ideleExtension_ideleNormMap`), which replacing `x` by `σ • x` only
permutes; and `N_{L/K} = N_{F/K} ∘ N_{L/F}` (`TauCeti.GlobalNumberFields.ideleNormMap_comp`).

## Main results

* `TauCeti.GlobalNumberFields.ideleNormMap_smul`: `N_{L/K}(σ • x) = N_{L/K}(x)`.
* `TauCeti.GlobalNumberFields.ideleNorm_smul`: `|σ • x|_𝔸 = |x|_𝔸`.

## Attribution

The CM case of `ideleNorm_smul` is `New.ideleAbs_star` in the file
`src/Lib/Adelic/Adeles/IdeleModulus.lean` of grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC); the proof here goes through the relative norm and
holds for every automorphism of an extension of number fields.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §§1–2.
-/

public section

open IsDedekindDomain NumberField
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **The relative idele norm is invariant under automorphisms**: for an extension of number
fields `L/K` and `σ ∈ Aut(L/K)`, `N_{L/K}(σ • x) = N_{L/K}(x)` for every idele `x` of `L`. -/
@[simp]
theorem ideleNormMap_smul (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 L) L) :
    ideleNormMap K L (σ • x) = ideleNormMap K L x := by
  -- `L` is Galois over the fixed field `F` of `Aut(L/K)`, by Artin's theorem.
  let F := FixedPoints.intermediateField (F := K) (L ≃ₐ[K] L) (E := L)
  have : IsGalois F L := inferInstanceAs (IsGalois (FixedPoints.subfield (L ≃ₐ[K] L) L) L)
  -- Over `F`, the norm extended back to `L` is `∏_τ τ • y`; reindex by `τ ↦ τ * ρ`.
  have hF (ρ : L ≃ₐ[F] L) (y : IdeleGroup (𝓞 L) L) :
      ideleNormMap F L (ρ • y) = ideleNormMap F L y := by
    apply ideleExtension_injective F L
    simp only [ideleExtension_ideleNormMap, ← idele_smul_def, smul_smul]
    exact Fintype.prod_equiv (Equiv.mulRight ρ) _ _ fun _ ↦ rfl
  -- `σ` fixes `F`, so it is also an `F`-automorphism, acting on ideles in the same way.
  let σ' : L ≃ₐ[F] L := { σ.toRingEquiv with commutes' := fun r ↦ r.property σ }
  have hσ : σ • x = σ' • x := Units.ext <| by
    -- Both actions are transport of adeles along the same ring automorphism of `L`.
    rw [coe_idele_smul, coe_idele_smul, adeleGaloisAction_apply, adeleGaloisAction_apply]
  rw [← ideleNormMap_comp K F L]
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, hσ, hF]

/-- The quotient of an idele by its Galois translate has relative norm one. -/
theorem div_smul_mem_ker_ideleNormMap (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 L) L) :
    x / σ • x ∈ (↑(ideleNormMap K L) : IdeleGroup (𝓞 L) L →* IdeleGroup (𝓞 K) K).ker := by
  simp [MonoidHom.mem_ker, map_div]

/-- The homomorphism `x ↦ x / σ(x)` from the ideles to the relative norm-one ideles. -/
noncomputable def normOneIdeleDivSmul (σ : L ≃ₐ[K] L) :
    IdeleGroup (𝓞 L) L →* (↑(ideleNormMap K L) : IdeleGroup (𝓞 L) L →* IdeleGroup (𝓞 K) K).ker :=
  (MonoidHom.id (IdeleGroup (𝓞 L) L) /
    MulDistribMulAction.toMonoidHom (IdeleGroup (𝓞 L) L) σ).codRestrict _
    (div_smul_mem_ker_ideleNormMap σ)

/-- The underlying idele of the image of `x` is `x / σ(x)`. -/
@[simp]
theorem coe_normOneIdeleDivSmul_apply (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 L) L) :
    (normOneIdeleDivSmul σ x : IdeleGroup (𝓞 L) L) = x / σ • x := (rfl)

/-- **The idele norm is invariant under automorphisms**: for an extension of number fields `L/K`
and `σ ∈ Aut(L/K)`, the idele norm of `σ • x` is that of `x`. For a CM field and complex
conjugation, this says that an idele and its complex conjugate have the same module. -/
@[simp]
theorem ideleNorm_smul (σ : L ≃ₐ[K] L) (x : IdeleGroup (𝓞 L) L) :
    ideleNorm (σ • x) = ideleNorm x := by
  rw [← ideleNorm_ideleNormMap (K := K), ideleNormMap_smul, ideleNorm_ideleNormMap]

end TauCeti.GlobalNumberFields
