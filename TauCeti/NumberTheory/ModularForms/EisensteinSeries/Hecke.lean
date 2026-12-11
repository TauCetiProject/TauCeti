/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Normalized
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli

/-!
# Hecke eigenvalues of Eisenstein series with character

Let `ψ` and `φ` be Dirichlet characters modulo `u` and `v`, with `φ` primitive and `u v ∣ N`.
For a prime `p ∤ N`, the normalized Eisenstein series `E_k^{ψ,φ}` of weight `k ≥ 3` is an
eigenvector of `T_p` with eigenvalue `ψ(p) + φ(p) p^{k-1}`. When `ψ(-1) φ(-1) ≠ (-1)^k` the
series is zero. When `ψ(-1) φ(-1) = (-1)^k`, its positive coefficients are the twisted divisor
sums `σ_{k-1}^{ψ,φ}(n)`, which satisfy the coefficient recurrence of `T_p` with this eigenvalue
(`DirichletCharacter.isHeckeEigensequence_twistedDivisorSum`), and its constant coefficient
vanishes unless `u = 1`, in which case `ψ(p) = 1` and `T_p` multiplies it by `1 + φ(p) p^{k-1}`.

## Main results

* `DirichletCharacter.coe_toUnitHom_changeLevel_mul_changeLevel`: the nebentypus `ψ φ` of
  `E_k^{ψ,φ}` takes the value `ψ(p) φ(p)` at `p ∤ N`.
* `TauCeti.EisensteinSeries.heckeTNat_normalizedCharEisensteinSeriesMF`: the eigenvalue of `T_p`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Proposition 5.2.3.
-/

public section

open ModularForm CongruenceSubgroup HeckeRing.GL2
open scoped MatrixGroups

/-- At `p` prime to a common multiple `N` of the levels, the product `ψ φ` of two Dirichlet
characters raised to level `N`, as a hom on units, takes the value `ψ(p) φ(p)`. This is the value
at `p` of the nebentypus of `E_k^{ψ,φ}`. -/
theorem DirichletCharacter.coe_toUnitHom_changeLevel_mul_changeLevel {R : Type*}
    [CommMonoidWithZero R] {u v N p : ℕ} (psi : DirichletCharacter R u)
    (phi : DirichletCharacter R v) (hu : u ∣ N) (hv : v ∣ N) (hp : p.Coprime N) :
    (((psi.changeLevel hu * phi.changeLevel hv).toUnitHom (ZMod.unitOfCoprime p hp) : Rˣ) : R) =
      psi p * phi p := by
  rw [MulChar.coe_toUnitHom, ZMod.coe_unitOfCoprime, MulChar.mul_apply,
    changeLevel_natCast_of_coprime hu psi hp, changeLevel_natCast_of_coprime hv phi hp]

namespace TauCeti.EisensteinSeries

variable {u v N k p : ℕ} [NeZero N] (psi : DirichletCharacter ℂ u)
  (phi : DirichletCharacter ℂ v)

/-- **Eisenstein series with character are Hecke eigenforms.** For a prime `p ∤ N`, the operator
`T_p` multiplies the normalized Eisenstein series `E_k^{ψ,φ}` by `ψ(p) + φ(p) p^{k-1}`. No parity
hypothesis is needed: if `ψ(-1) φ(-1) ≠ (-1)^k` the series is zero. -/
theorem heckeTNat_normalizedCharEisensteinSeriesMF (hk : 3 ≤ (k : ℤ)) (huv : u * v ∣ N)
    (hphi : phi.IsPrimitive) (hp : p.Prime) (hpN : p.Coprime N) :
    heckeTNat (k : ℤ) p (_hn := ⟨hp.ne_zero⟩) (normalizedCharEisensteinSeriesMF psi phi hk huv) =
      (psi p + phi p * (p : ℂ) ^ (k - 1)) • normalizedCharEisensteinSeriesMF psi phi hk huv := by
  have hu : u ∣ N := (dvd_mul_right u v).trans huv
  have hv : v ∣ N := (dvd_mul_left v u).trans huv
  let _ : NeZero v := NeZero.of_dvd hv
  by_cases hpar : psi (-1) * phi (-1) = (-1) ^ (k : ℤ)
  swap
  · rw [normalizedCharEisensteinSeriesMF_def, charEisensteinSeriesMF_eq_zero psi phi hk huv hpar,
      smul_zero, map_zero, smul_zero]
  have hcoeff {n : ℕ} (hn : n ≠ 0) :=
    qExpansion_normalizedCharEisensteinSeriesMF_coeff psi phi hk huv hpar hphi hn
  rw [heckeTNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hpN
    (normalizedCharEisensteinSeriesMF_mem_modFormCharSpace psi phi hk huv)]
  have hpow : (p : ℂ) ^ ((k : ℤ) - 1) = (p : ℂ) ^ (k - 1) := by
    rw [← zpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
  intro m
  rw [DirichletCharacter.coe_toUnitHom_changeLevel_mul_changeLevel psi phi hu hv hpN, hpow]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [mul_zero, ite_eq_left (dvd_zero p), Nat.zero_div,
      qExpansion_normalizedCharEisensteinSeriesMF_coeff_zero psi phi hk huv hpar hphi]
    split_ifs with h1
    · subst h1
      rw [Subsingleton.elim (p : ZMod 1) 1, map_one]
      ring
    · ring
  · have h := (DirichletCharacter.isHeckeEigensequence_twistedDivisorSum (k - 1) psi phi
      ).apply_prime_mul_add p hp m
    rw [DirichletCharacter.twistedDivisorSum_apply_prime _ _ _ hp] at h
    rw [hcoeff (mul_ne_zero hp.ne_zero hm), hcoeff hm, eq_sub_iff_add_eq, ← h, mul_ite, mul_zero]
    congr 1
    split_ifs with hpm
    · rw [hcoeff (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpm) hp.pos).ne']
    · rfl

end TauCeti.EisensteinSeries
