/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence
public import TauCeti.NumberTheory.ModularForms.Twist.SharpLevel

/-!
# Hecke operators and twists by Dirichlet characters

Let `ψ` be a Dirichlet character modulo `M` and `f ∈ M_k(Γ₁(N), χ)`, and let `L` be a level
with `N * M ∣ L` and `M * M ∣ L`, so that the twist `f ⊗ ψ` lies in `M_k(Γ₁(L), χψ²)`. At a
prime `p ∤ L` the Hecke operators of the two levels are intertwined by the twist:

`T_p (f ⊗ ψ) = ψ(p) · (T_p f) ⊗ ψ`.

On the `m`-th `q`-expansion coefficient this is the identity
`ψ(pm) a_{pm} + χ(p)ψ(p)² p^{k-1} ψ(m/p) a_{m/p} = ψ(p) ψ(m) (a_{pm} + χ(p) p^{k-1} a_{m/p})`,
the terms with `a_{m/p}` present only when `p ∣ m`; it uses only the multiplicativity of `ψ`.
In particular, if `T_p f = c • f`, then `T_p (f ⊗ ψ) = (ψ(p) c) • (f ⊗ ψ)`: the twist satisfies the
eigenrelation with eigenvalue `ψ(p) c`, and is a `T_p`-eigenvector whenever it is nonzero (the
twist can annihilate a nonzero form). The coefficient computation only uses the nebentypus and
the coefficients of the twist, so the same holds for the twist at the level of Atkin–Li, any `L`
divisible by `N`, `M · cond(χψ)` and `M²` (`ModularForm.twistCharSpace`,
`CuspForm.twistCharSpace`).

## Main results

* `ModularForm.heckeTNat_twist`: `T_p (f ⊗ ψ) = ψ(p) • (T_p f) ⊗ ψ` for `p ∤ L`.
* `CuspForm.heckeTCuspNat_twist`: the same identity for cusp forms.
* `CuspForm.heckeTCuspNat_twist_eq_smul`: the twist of a `T_p`-eigenrelation.
* `ModularForm.heckeTNat_twistCharSpace`, `CuspForm.heckeTCuspNat_twistCharSpace`: the same
  identity at the level of Atkin–Li.
* `CuspForm.heckeTCuspNat_twistCharSpace_eq_smul`: the twist of a `T_p`-eigenrelation, at the
  level of Atkin–Li.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Proposition 3.64.
* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Invent. Math. 48 (1978).
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 ZMod TauCeti

open scoped MatrixGroups

variable {M N L p : ℕ} {k : ℤ}

namespace ModularForm

/-- **The Hecke recurrence on twisted coefficients.** Let `f ∈ M_k(Γ₁(N), χ)`, let
`F ∈ M_k(Γ₁(L), χψ²)` have the coefficients `ψ(n) aₙ(f)` of `f ⊗ ψ`, and let `G` have the
coefficients `ψ(n) aₙ(T_p f)` of `(T_p f) ⊗ ψ`. Then `T_p F = ψ(p) • G` at a prime `p ∤ L`. The
twist `f ⊗ ψ` can be realised at several levels; this is the computation they share. -/
private theorem heckeTNat_eq_smul_of_qExpansion_coeff [NeZero N] [NeZero L]
    (ψ : DirichletCharacter ℂ M) (hNL : N ∣ L) (hML : M ∣ L) {χ : (ZMod N)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ)
    (hp : p.Prime) (hpL : p.Coprime L) {F G : ModularForm ((Gamma1 L).map (mapGL ℝ)) k}
    (hF : F ∈ modFormCharSpace k
      (χ.comp (unitsMap hNL) * (ψ.toUnitHom.comp (unitsMap hML)) ^ 2))
    (hFc : ∀ n : ℕ, (qExpansion 1 F).coeff n = ψ n * (qExpansion 1 f).coeff n)
    (hGc : ∀ n : ℕ, (qExpansion 1 G).coeff n =
      ψ n * (qExpansion 1 (heckeTNat k p (_hn := ⟨hp.ne_zero⟩) f)).coeff n) :
    heckeTNat k p (_hn := ⟨hp.ne_zero⟩) F = ψ p • G := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpN := hpL.coprime_dvd_right hNL
  refine (ModularForm.qExpansion_inj one_pos (one_mem_strictPeriods_Gamma1_map L)).1
    (PowerSeries.ext fun m ↦ ?_)
  simp only [heckeTNat_def,
    qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace k hp
      hpL _ hF, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map L),
    PowerSeries.coeff_smul, hFc, hGc, smul_eq_mul,
    qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace k hp
      hpN χ hf, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.pow_apply,
    unitsMap_unitOfCoprime, Units.val_mul, Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom,
    coe_unitOfCoprime]
  split_ifs with hpm
  · obtain ⟨m, rfl⟩ := hpm
    rw [Nat.mul_div_cancel_left m hp.pos]
    push_cast
    simp only [map_mul]
    ring
  · push_cast
    rw [map_mul]
    ring

/-- **Twisting intertwines the Hecke operators at a prime not dividing the level.** For a
Dirichlet character `ψ` modulo `M`, `f ∈ M_k(Γ₁(N), χ)` and a prime `p ∤ L`,
`T_p (f ⊗ ψ) = ψ(p) • (T_p f) ⊗ ψ`, with `T_p` taken at level `L` on the left and at level `N`
on the right. -/
theorem heckeTNat_twist [NeZero M] [NeZero N] [NeZero L]
    (ψ : DirichletCharacter ℂ M) (hNL : N * M ∣ L) (hML : M * M ∣ L) {χ : (ZMod N)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ)
    (hp : p.Prime) (hpL : p.Coprime L) :
    heckeTNat k p (_hn := ⟨hp.ne_zero⟩) (ModularForm.twist ψ hNL hML f) =
      ψ p • ModularForm.twist ψ hNL hML (heckeTNat k p (_hn := ⟨hp.ne_zero⟩) f) :=
  heckeTNat_eq_smul_of_qExpansion_coeff ψ (dvd_of_mul_right_dvd hNL) (dvd_of_mul_left_dvd hML) hf
    hp hpL (ModularForm.twist_mem_modFormCharSpace ψ hNL hML hf)
    (ModularForm.qExpansion_twist_coeff ψ hNL hML f)
    (ModularForm.qExpansion_twist_coeff ψ hNL hML _)

/-- **Twisting at the level of Atkin–Li intertwines the Hecke operators.** Let `L` be divisible
by `N`, `M · cond(χψ)` and `M²`. For `f ∈ M_k(Γ₁(N), χ)` and a prime `p ∤ L`,
`T_p (f ⊗ ψ) = ψ(p) • (T_p f) ⊗ ψ`, with `T_p` taken at level `L` on the left and at level `N`
on the right. -/
theorem heckeTNat_twistCharSpace [NeZero M] [NeZero N] [NeZero L]
    (ψ : DirichletCharacter ℂ M) {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : modFormCharSpace k χ) (hp : p.Prime) (hpL : p.Coprime L) :
    heckeTNat k p (_hn := ⟨hp.ne_zero⟩)
        (twistCharSpace ψ hNL hML hcL f : ModularForm ((Gamma1 L).map (mapGL ℝ)) k) =
      ψ p • (twistCharSpace ψ hNL hML hcL ⟨heckeTNat k p (_hn := ⟨hp.ne_zero⟩) f,
        heckeTNat_mem_modFormCharSpace k χ hp f.property⟩ :
          ModularForm ((Gamma1 L).map (mapGL ℝ)) k) :=
  heckeTNat_eq_smul_of_qExpansion_coeff ψ hNL (dvd_of_mul_left_dvd hML) f.property hp hpL
    (twistCharSpace ψ hNL hML hcL f).property (qExpansion_twistCharSpace_coeff ψ hNL hML hcL f)
    (qExpansion_twistCharSpace_coeff ψ hNL hML hcL _)

end ModularForm

namespace CuspForm

/-- **Twisting intertwines the Hecke operators on cusp forms.** For a Dirichlet character `ψ`
modulo `M`, `f ∈ S_k(Γ₁(N), χ)` and a prime `p ∤ L`, `T_p (f ⊗ ψ) = ψ(p) • (T_p f) ⊗ ψ`. -/
theorem heckeTCuspNat_twist [NeZero M] [NeZero N] [NeZero L]
    (ψ : DirichletCharacter ℂ M) (hNL : N * M ∣ L) (hML : M * M ∣ L) {χ : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ)
    (hp : p.Prime) (hpL : p.Coprime L) :
    heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) (CuspForm.twist ψ hNL hML f) =
      ψ p • CuspForm.twist ψ hNL hML (heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) f) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := ModularForm.heckeTNat_twist ψ hNL hML ((coe_mem_modFormCharSpace_iff k χ f).mpr hf)
    hp hpL
  rw [ModularForm.twist_coe_cuspForm, heckeTNat_coe_cuspForm, heckeTNat_coe_cuspForm,
    ModularForm.twist_coe_cuspForm] at h
  ext τ
  simpa using DFunLike.congr_fun h τ

/-- **Twisting preserves a `T_p`-eigenrelation.** If `f ∈ S_k(Γ₁(N), χ)` satisfies
`T_p f = c • f` at a prime `p ∤ L`, then `T_p (f ⊗ ψ) = (ψ(p) c) • (f ⊗ ψ)`. So `f ⊗ ψ` is a
`T_p`-eigenvector with eigenvalue `ψ(p) c` whenever it is nonzero; the twist of a nonzero form
can vanish. -/
theorem heckeTCuspNat_twist_eq_smul [NeZero M] [NeZero N] [NeZero L]
    (ψ : DirichletCharacter ℂ M) (hNL : N * M ∣ L) (hML : M * M ∣ L) {χ : (ZMod N)ˣ →* ℂˣ}
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ)
    (hp : p.Prime) (hpL : p.Coprime L) {c : ℂ}
    (hc : heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) f = c • f) :
    heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) (CuspForm.twist ψ hNL hML f) =
      (ψ p * c) • CuspForm.twist ψ hNL hML f := by
  rw [CuspForm.heckeTCuspNat_twist ψ hNL hML hf hp hpL, hc, ← CuspForm.twistₗ_apply,
    _root_.map_smul, CuspForm.twistₗ_apply, smul_smul]

/-- **Twisting cusp forms at the level of Atkin–Li intertwines the Hecke operators.** Let `L` be
divisible by `N`, `M · cond(χψ)` and `M²`. For `f ∈ S_k(Γ₁(N), χ)` and a prime `p ∤ L`,
`T_p (f ⊗ ψ) = ψ(p) • (T_p f) ⊗ ψ`. -/
theorem heckeTCuspNat_twistCharSpace [NeZero M] [NeZero N] [NeZero L]
    (ψ : DirichletCharacter ℂ M) {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : cuspFormCharSpace k χ) (hp : p.Prime) (hpL : p.Coprime L) :
    heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩)
        (twistCharSpace ψ hNL hML hcL f : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) =
      ψ p • (twistCharSpace ψ hNL hML hcL ⟨heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) f,
        heckeTCuspNat_mem_cuspFormCharSpace k χ hp f.property⟩ :
          CuspForm ((Gamma1 L).map (mapGL ℝ)) k) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := ModularForm.heckeTNat_twistCharSpace ψ hNL hML hcL (cuspToModFormCharSpace k χ f) hp
    hpL
  have hT : (⟨heckeTNat k p (cuspToModFormCharSpace k χ f : ModularForm _ k),
      heckeTNat_mem_modFormCharSpace k χ hp (cuspToModFormCharSpace k χ f).property⟩ :
        modFormCharSpace k χ) = cuspToModFormCharSpace k χ
          ⟨heckeTCuspNat k p f, heckeTCuspNat_mem_cuspFormCharSpace k χ hp f.property⟩ :=
    Subtype.ext (by simp [heckeTNat_coe_cuspForm])
  rw [hT, ← cuspToModFormCharSpace_twistCharSpace, ← cuspToModFormCharSpace_twistCharSpace,
    coe_cuspToModFormCharSpace, coe_cuspToModFormCharSpace, heckeTNat_coe_cuspForm] at h
  ext τ
  simpa using DFunLike.congr_fun h τ

/-- **Twisting at the level of Atkin–Li preserves a `T_p`-eigenrelation.** Let `L` be divisible
by `N`, `M · cond(χψ)` and `M²`. If `f ∈ S_k(Γ₁(N), χ)` satisfies `T_p f = c • f` at a prime
`p ∤ L`, then its twist `f ⊗ ψ ∈ S_k(Γ₁(L), χψ²)` satisfies `T_p (f ⊗ ψ) = (ψ(p) c) • (f ⊗ ψ)`. -/
theorem heckeTCuspNat_twistCharSpace_eq_smul [NeZero M] [NeZero N] [NeZero L]
    (ψ : DirichletCharacter ℂ M) {χ : (ZMod N)ˣ →* ℂˣ} (hNL : N ∣ L) (hML : M * M ∣ L)
    (hcL : M * (DirichletCharacter.mul (MulChar.ofUnitHom χ) ψ).conductor ∣ L)
    (f : cuspFormCharSpace k χ) (hp : p.Prime) (hpL : p.Coprime L) {c : ℂ}
    (hc : heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) =
      c • (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)) :
    heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩)
        (twistCharSpace ψ hNL hML hcL f : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) =
      (ψ p * c) • (twistCharSpace ψ hNL hML hcL f : CuspForm ((Gamma1 L).map (mapGL ℝ)) k) := by
  have hf : (⟨heckeTCuspNat k p (_hn := ⟨hp.ne_zero⟩) f,
      heckeTCuspNat_mem_cuspFormCharSpace k χ hp f.property⟩ : cuspFormCharSpace k χ) = c • f :=
    Subtype.ext hc
  rw [heckeTCuspNat_twistCharSpace ψ hNL hML hcL f hp hpL, hf, _root_.map_smul,
    Submodule.coe_smul, smul_smul]

end CuspForm
