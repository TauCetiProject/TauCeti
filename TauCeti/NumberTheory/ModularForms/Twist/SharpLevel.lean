/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Twist.Basic

import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-!
# Twists at the level of Atkin–Li

Let `f ∈ M_k(Γ₁(N), χ)` and let `ψ` be a Dirichlet character modulo `M`. The twist
`f ⊗ ψ = ∑ ψ(n) aₙ(f) qⁿ` of `ModularForm.twist` is built at a level `L` with `N M ∣ L` and
`M² ∣ L`, which is what a form for `Γ₁(N)` without a nebentypus needs. For a form with nebentypus
`χ` a smaller level suffices: `f ⊗ ψ ∈ M_k(Γ₁(L), χψ²)` as soon as

`N ∣ L`, `M · cond(χψ) ∣ L` and `M² ∣ L`,

where `cond(χψ)` is the conductor of the product of `χ` and `ψ` at the common modulus `lcm(N, M)`
(`DirichletCharacter.mul`). For primitive `ψ` of conductor `r = M` the least such level is
`lcm(N, r · cond(χψ), r²)`, the level of Atkin–Li. For imprimitive `ψ` the modulus `M` enters, not
the conductor of `ψ`: twisting by the trivial character modulo `2` deletes the even coefficients
of `Δ`, so the result is not of level `1`.

Moving the translation by `a / M` past `γ ∈ Γ₀(L)` gives a matrix of `Γ₀(N)` whose lower-right
entry agrees with that of `γ` modulo the conductor of `χ` once `M · cond(χ) ∣ L`
(`ModularForm.coe_twist_mem_functionCharSpace`). At a level divisible by `M²` this is equivalent
to `M · cond(χψ) ∣ L`, because `χ` and `χψ` differ by `ψ`, whose conductor divides `M`
(`DirichletCharacter.mul_conductor_dvd_iff_mul_conductor_mul_dvd`). So the twisted function is
invariant under `Γ₁(L)`, and since congruence subgroups all have the cusps of `SL(2, ℤ)`, the
twist built at the auxiliary level `L M` is a form for `Γ₁(L)` (`ModularForm.ofSlashInvariant`).

## Main definitions

* `ModularForm.twistCharSpace`, `CuspForm.twistCharSpace`: twisting by `ψ` as a `ℂ`-linear map
  `M_k(Γ₁(N), χ) → M_k(Γ₁(L), χψ²)`, respectively `S_k(Γ₁(N), χ) → S_k(Γ₁(L), χψ²)`, at every
  level `L` divisible by `N`, `M · cond(χψ)` and `M²`.

## Main results

* `ModularForm.twistCharSpace_apply`, `ModularForm.coe_twistCharSpace`,
  `ModularForm.qExpansion_twistCharSpace_coeff`, and their `CuspForm` versions: the image of `f`
  is the twist `f ⊗ ψ`, with `aₙ(f ⊗ ψ) = ψ(n) aₙ(f)`.
* `CuspForm.cuspToModFormCharSpace_twistCharSpace`: the two twists commute with the inclusion of
  cusp forms into modular forms.

## References

* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Invent. Math. 48 (1978), Theorem 3.1.
* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Proposition 3.64,
  for the level `N M²`.
-/

public noncomputable section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ZMod TauCeti

open scoped MatrixGroups ModularForm

variable {M N L : ℕ} {k : ℤ}

namespace ModularForm

/-- The twist of a form with nebentypus `χ`, built at the auxiliary level `L M`, transforms by
`χψ²` under `Γ₀(L)` at every level `L` of Atkin–Li. -/
private lemma coe_twist_mem_functionCharSpace_of_dvd [NeZero M] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    ⇑(twist ψ (mul_dvd_mul_right hNL M) (mul_dvd_mul_right (dvd_of_mul_left_dvd hML) M) f) ∈
      functionCharSpace k
        (χ.comp (unitsMap hNL) * (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2) :=
  coe_twist_mem_functionCharSpace ψ _ _ hNL hML
    ((DirichletCharacter.mul_conductor_dvd_iff_mul_conductor_mul_dvd _ ψ hML).mpr hcL) hf

-- The character is written with `MulChar.equivToUnitHom ψ`, the simp-normal form of
-- `ψ.toUnitHom` (`MulChar.toUnitHom_eq`), so that the lemmas below can be `@[simp]`.
/-- **Twisting at the level of Atkin–Li.** For a Dirichlet character `ψ` modulo `M` and a level
`L` divisible by `N`, `M · cond(χψ)` and `M²`, twisting by `ψ` is a `ℂ`-linear map
`M_k(Γ₁(N), χ) → M_k(Γ₁(L), χψ²)`, both characters read at level `L`, where `cond(χψ)` is the
conductor of the product of `χ` and `ψ` at the common modulus. The image of `f` is the twist
`f ⊗ ψ = ∑ ψ(n) aₙ(f) qⁿ` (`coe_twistCharSpace`, `qExpansion_twistCharSpace_coeff`). For primitive
`ψ` of conductor `r = M`, the least such level is `lcm(N, r · cond(χψ), r²)`. -/
def twistCharSpace [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M) {χ : (ZMod N)ˣ →* ℂˣ}
    (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L) :
    modFormCharSpace k χ →ₗ[ℂ] modFormCharSpace k (χ.comp (unitsMap hNL) *
      ((MulChar.equivToUnitHom ψ).comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2) where
  toFun f := ⟨ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
      (twist ψ (mul_dvd_mul_right hNL M) (mul_dvd_mul_right (dvd_of_mul_left_dvd hML) M) f)
      (slash_eq_self_of_mem_functionCharSpace
        (coe_twist_mem_functionCharSpace_of_dvd ψ hNL hML hcL f.property)), by
      rw [← coe_mem_functionCharSpace_iff, coe_ofSlashInvariant]
      exact coe_twist_mem_functionCharSpace_of_dvd ψ hNL hML hcL f.property⟩
  map_add' _ _ := Subtype.ext <| ModularForm.ext fun _ ↦ by
    simp only [Submodule.coe_add, _root_.add_apply, coe_ofSlashInvariant, ← twistₗ_apply,
      map_add]
  map_smul' _ _ := Subtype.ext <| ModularForm.ext fun _ ↦ by
    simp only [Submodule.coe_smul, _root_.smul_apply, coe_ofSlashInvariant, ← twistₗ_apply,
      _root_.map_smul, RingHom.id_apply]

/-- The defining formula of the twist at the level of Atkin–Li:
`(f ⊗ ψ)(τ) = M⁻¹ ∑ₐ 𝓕ψ(a) f(τ + a / M)`, as for `ModularForm.twist`. -/
@[simp]
lemma twistCharSpace_apply [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : modFormCharSpace k χ) (τ : ℍ) :
    (twistCharSpace ψ hNL hML hcL f : ModularForm ((Gamma1 L).map (mapGL ℝ)) k) τ =
      (M : ℂ)⁻¹ * ∑ a : ZMod M,
        𝓕 ψ a * (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (((a.val : ℝ) / M) +ᵥ τ) := by
  simp only [twistCharSpace, LinearMap.coe_mk, AddHom.coe_mk, coe_ofSlashInvariant, twist_apply]

/-- The twist at the level of Atkin–Li is the twist `f ⊗ ψ` of `ModularForm.twist`, built at any
level `L'` with `N M ∣ L'` and `M² ∣ L'`. -/
lemma coe_twistCharSpace [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : modFormCharSpace k χ) {L' : ℕ} (hNL' : N * M ∣ L') (hML' : M * M ∣ L') :
    ⇑(twistCharSpace ψ hNL hML hcL f : ModularForm ((Gamma1 L).map (mapGL ℝ)) k) =
      ⇑(twist ψ hNL' hML' (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) := by
  ext τ
  rw [twistCharSpace_apply, twist_apply]

/-- **The coefficients of the twist at the level of Atkin–Li**: `aₙ(f ⊗ ψ) = ψ(n) aₙ(f)`. -/
@[simp]
lemma qExpansion_twistCharSpace_coeff [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : modFormCharSpace k χ) (n : ℕ) :
    (qExpansion 1 (twistCharSpace ψ hNL hML hcL f : ModularForm ((Gamma1 L).map (mapGL ℝ)) k)).coeff
      n = ψ n * (qExpansion 1 (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff n := by
  rw [coe_twistCharSpace ψ hNL hML hcL f (mul_dvd_mul_right hNL M)
    (mul_dvd_mul_right (dvd_of_mul_left_dvd hML) M), qExpansion_twist_coeff]

end ModularForm

namespace CuspForm

/-- The cusp-form twist of a form with nebentypus `χ`, built at the auxiliary level `L M`,
transforms by `χψ²` under `Γ₀(L)` at every level `L` of Atkin–Li. -/
private lemma coe_twist_mem_functionCharSpace_of_dvd [NeZero M] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) :
    ⇑(twist ψ (mul_dvd_mul_right hNL M) (mul_dvd_mul_right (dvd_of_mul_left_dvd hML) M) f) ∈
      functionCharSpace k
        (χ.comp (unitsMap hNL) * (ψ.toUnitHom.comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2) := by
  rw [coe_twist]
  exact ModularForm.coe_twist_mem_functionCharSpace_of_dvd ψ hNL hML hcL
    ((coe_mem_modFormCharSpace_iff k χ f).mpr hf)

/-- **Twisting cusp forms at the level of Atkin–Li.** For a Dirichlet character `ψ` modulo `M`
and a level `L` divisible by `N`, `M · cond(χψ)` and `M²`, twisting by `ψ` is a `ℂ`-linear map
`S_k(Γ₁(N), χ) → S_k(Γ₁(L), χψ²)`; see `ModularForm.twistCharSpace`. -/
def twistCharSpace [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M) {χ : (ZMod N)ˣ →* ℂˣ}
    (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L) :
    cuspFormCharSpace k χ →ₗ[ℂ] cuspFormCharSpace k (χ.comp (unitsMap hNL) *
      ((MulChar.equivToUnitHom ψ).comp (unitsMap (dvd_of_mul_left_dvd hML))) ^ 2) where
  toFun f := ⟨ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
      (twist ψ (mul_dvd_mul_right hNL M) (mul_dvd_mul_right (dvd_of_mul_left_dvd hML) M) f)
      (slash_eq_self_of_mem_functionCharSpace
        (coe_twist_mem_functionCharSpace_of_dvd ψ hNL hML hcL f.property)), by
      rw [← coe_mem_functionCharSpace_iff_mem_cuspFormCharSpace, coe_ofSlashInvariant]
      exact coe_twist_mem_functionCharSpace_of_dvd ψ hNL hML hcL f.property⟩
  map_add' _ _ := Subtype.ext <| CuspForm.ext fun _ ↦ by
    simp only [Submodule.coe_add, _root_.add_apply, coe_ofSlashInvariant, ← twistₗ_apply,
      map_add]
  map_smul' _ _ := Subtype.ext <| CuspForm.ext fun _ ↦ by
    simp only [Submodule.coe_smul, _root_.smul_apply, coe_ofSlashInvariant, ← twistₗ_apply,
      _root_.map_smul, RingHom.id_apply]

/-- The defining formula of the cusp-form twist at the level of Atkin–Li:
`(f ⊗ ψ)(τ) = M⁻¹ ∑ₐ 𝓕ψ(a) f(τ + a / M)`. -/
@[simp]
lemma twistCharSpace_apply [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : cuspFormCharSpace k χ) (τ : ℍ) :
    (twistCharSpace ψ hNL hML hcL f : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) τ =
      (M : ℂ)⁻¹ * ∑ a : ZMod M,
        𝓕 ψ a * (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (((a.val : ℝ) / M) +ᵥ τ) := by
  simp only [twistCharSpace, LinearMap.coe_mk, AddHom.coe_mk, coe_ofSlashInvariant, twist_apply]

/-- The cusp-form twist at the level of Atkin–Li is the twist `f ⊗ ψ` of `CuspForm.twist`, built
at any level `L'` with `N M ∣ L'` and `M² ∣ L'`. -/
lemma coe_twistCharSpace [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : cuspFormCharSpace k χ) {L' : ℕ} (hNL' : N * M ∣ L') (hML' : M * M ∣ L') :
    ⇑(twistCharSpace ψ hNL hML hcL f : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) =
      ⇑(twist ψ hNL' hML' (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) := by
  ext τ
  rw [twistCharSpace_apply, twist_apply]

/-- **The coefficients of the cusp-form twist at the level of Atkin–Li**:
`aₙ(f ⊗ ψ) = ψ(n) aₙ(f)`. -/
@[simp]
lemma qExpansion_twistCharSpace_coeff [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : cuspFormCharSpace k χ) (n : ℕ) :
    (qExpansion 1 (twistCharSpace ψ hNL hML hcL f : CuspForm ((Gamma1 L).map (mapGL ℝ)) k)).coeff
      n = ψ n * (qExpansion 1 (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff n := by
  rw [coe_twistCharSpace ψ hNL hML hcL f (mul_dvd_mul_right hNL M)
    (mul_dvd_mul_right (dvd_of_mul_left_dvd hML) M), qExpansion_twist_coeff]

/-- Twisting at the level of Atkin–Li commutes with the inclusion `cuspToModFormCharSpace` of
cusp forms into modular forms. -/
@[simp]
lemma cuspToModFormCharSpace_twistCharSpace [NeZero M] [NeZero L] (ψ : DirichletCharacter ℂ M)
    {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : cuspFormCharSpace k χ) :
    cuspToModFormCharSpace k _ (twistCharSpace ψ hNL hML hcL f) =
      ModularForm.twistCharSpace ψ hNL hML hcL (cuspToModFormCharSpace k χ f) :=
  Subtype.ext <| ModularForm.ext fun τ ↦ by simp

end CuspForm
