/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.GaloisRepresentation.GoodDihedral.AuxiliaryPrimes
import TauCeti.LinearAlgebra.Matrix.Determinant.Involution
import TauCeti.LinearAlgebra.Matrix.Determinant.Involution.Diagonal
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cyclotomic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Cyclotomic
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# The representation at an auxiliary prime

Let `ρ : G_ℚ →* GL_n(k)` be a representation, `c ∈ G_ℚ` and `v` an auxiliary prime for `ρ`, `p`
and `c` (`MonoidHom.auxiliaryPrimes`), with norm the rational prime `q`. Every arithmetic Frobenius
`σ` above `v` has the image in `PGL_n(k)` of a conjugate of `c`, so `ρ(σ)` is a scalar multiple of
a conjugate of `ρ(c)`. This file reads off what that says about `ρ` at `q`, which is the second
half of Khare and Wintenberger's Lemma 8.2.

* If `ρ(c)` is traceless, so is `ρ(σ)`. For an odd `ρ : G_ℚ → GL₂(k)` and a complex conjugation
  `c`, `ρ(c)` is an involution of determinant `-1`, hence traceless, and so `tr ρ(Frob_q) = 0`.
* Over a field `k` in which `2 ≠ 0`, such an involution is conjugate to `diag(-1, 1)`, so `ρ(σ)`
  is conjugate to `diag(-α, α)` for a unit `α`: its eigenvalues are `α` and `-α`.
* Suppose moreover that `k` has characteristic `p` and `ρ` has open kernel. Since `ρ` is unramified
  at `q`, it maps the decomposition group `D_Q` at a prime `Q` above `q` into the powers of `ρ(σ)`,
  and so does the cyclotomic character `χ_p` mod `p`, which takes the value `q ≡ -1` at `σ`. In a
  basis diagonalizing `ρ(σ)`, the restriction of `ρ` to `D_Q` is therefore `diag(χ_p ψ, ψ)` for an
  unramified character `ψ` of `D_Q`: an unramified twist of `diag(χ_p, 1)`, with
  `χ_p(σ) = -1`.

## Main results

* `MonoidHom.localModularCyclotomicCharacter_eq_neg_one_of_mem_auxiliaryPrimes`: `χ_p(σ) = -1` for
  every arithmetic Frobenius `σ` above an auxiliary prime.
* `MonoidHom.exists_eq_zpow_of_mem_decompositionGroup_of_mem_auxiliaryPrimes`: for `ρ` with open
  kernel, every `τ` in the decomposition group has `ρ(τ) = ρ(σ) ^ m` and `χ_p(τ) = (-1) ^ m` for a
  single integer `m`.
* `MonoidHom.trace_eq_zero_of_mem_auxiliaryPrimes`: if `ρ(c)` is traceless, then so is every
  arithmetic Frobenius above an auxiliary prime.
* `MonoidHom.trace_eq_zero_of_mem_auxiliaryPrimes_of_det_eq_neg_one`: in rank two, if `ρ(c)` is an
  involution of determinant `-1`, every arithmetic Frobenius above an auxiliary prime is traceless.
* `MonoidHom.exists_inv_mul_mul_eq_diagonal_of_mem_auxiliaryPrimes`: under the same hypotheses and
  `2 ≠ 0` in the field `k`, such a Frobenius is conjugate to `diag(-α, α)`.
* `MonoidHom.exists_forall_inv_mul_mul_eq_diagonal_of_mem_auxiliaryPrimes`: if moreover `k` has
  characteristic `p` and `ρ` has open kernel, then on the decomposition group at a prime above an
  auxiliary prime, `ρ` is conjugate to `diag(χ_p ψ, ψ)` for a character `ψ` trivial on inertia.

## References

* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. 178
  (2009), 485–504, Lemma 8.2 and its proof.
* L. V. Dieulefait and A. M. Pacetti, *A simplified proof of Serre's conjecture*,
  arXiv:2108.07577v2, Lemma 1.15.
-/

public section

open NumberField IsDedekindDomain Matrix

open TauCeti.GaloisRep (inertiaGroup decompositionGroup IsArithFrobAtIntegralPrime)

namespace MonoidHom

variable {k : Type*} {p : ℕ} {c σ : Field.absoluteGaloisGroup ℚ} {v : HeightOneSpectrum (𝓞 ℚ)}
  {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))}

section CommRing

variable {n : Type*} [Fintype n] [DecidableEq n] [CommRing k]
  {ρ : Field.absoluteGaloisGroup ℚ →* GL n k}

/-- **The cyclotomic character mod `p` is `-1` at Frobenius above an auxiliary prime**:
`χ_p(σ) = q = -1` in `ZMod p` for every arithmetic Frobenius `σ` at an ideal above an auxiliary
prime. -/
theorem localModularCyclotomicCharacter_eq_neg_one_of_mem_auxiliaryPrimes [NeZero p]
    (hv : v ∈ ρ.auxiliaryPrimes p c) (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hσ : IsArithFrobAtIntegralPrime σ Q) : TauCeti.localModularCyclotomicCharacter ℚ p σ = -1 :=
  Units.ext <| by
    rw [TauCeti.GaloisRep.localModularCyclotomicCharacter_eq_absNorm_of_under_eq p hQv
      (absNorm_not_dvd_of_mem_auxiliaryPrimes hv) hσ,
      natCast_absNorm_eq_neg_one_of_mem_auxiliaryPrimes hv, Units.val_neg, Units.val_one]

/-- **On the decomposition group at an auxiliary prime, `ρ` and `χ_p` are powers of Frobenius.**
Let `ρ` have open kernel, let `Q` be a prime of `O` above an auxiliary prime for `ρ`, `p` and `c`,
and let `σ` be an arithmetic Frobenius at `Q`. Every `τ ∈ D_Q` has `ρ(τ) = ρ(σ) ^ m` and
`χ_p(τ) = (-1) ^ m` for one and the same integer `m`: both `ρ` and the cyclotomic character mod `p`
are unramified at `Q`, and `χ_p(σ) = -1`. -/
theorem exists_eq_zpow_of_mem_decompositionGroup_of_mem_auxiliaryPrimes [NeZero p]
    (hρ : IsOpen (ρ.ker : Set (Field.absoluteGaloisGroup ℚ))) (hv : v ∈ ρ.auxiliaryPrimes p c)
    [Q.IsPrime] (hQv : Q.under (𝓞 ℚ) = v.asIdeal) (hσ : IsArithFrobAtIntegralPrime σ Q)
    {τ : Field.absoluteGaloisGroup ℚ} (hτ : τ ∈ decompositionGroup ℚ Q) :
    ∃ m : ℤ, ρ τ = ρ σ ^ m ∧ TauCeti.localModularCyclotomicCharacter ℚ p τ = (-1) ^ m := by
  set χ := TauCeti.localModularCyclotomicCharacter ℚ p
  -- Apply `apply_mem_zpowers_of_mem_decompositionGroup` to the joint homomorphism `(ρ, χ_p)`.
  have hpv : (p : 𝓞 ℚ) ∉ v.asIdeal := fun h ↦ absNorm_not_dvd_of_mem_auxiliaryPrimes hv
    ((Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).1 h)
  have hφ : IsOpen ((ρ.prod χ).ker : Set (Field.absoluteGaloisGroup ℚ)) := by
    rw [ker_prod]
    exact hρ.inter (TauCeti.isOpen_ker_localModularCyclotomicCharacter ℚ p)
  have hI : inertiaGroup ℚ Q ≤ (ρ.prod χ).ker := by
    rw [ker_prod]
    exact le_inf (inertiaGroup_le_ker_of_mem_auxiliaryPrimes hv hQv)
      (TauCeti.GaloisRep.inertiaGroup_le_ker_localModularCyclotomicCharacter hQv hpv)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1
    (TauCeti.GaloisRep.apply_mem_zpowers_of_mem_decompositionGroup hφ hI hσ hτ)
  have h1 := congrArg (MonoidHom.fst _ _) hm
  have h2 := congrArg (MonoidHom.snd _ _) hm
  rw [map_zpow, ← comp_apply, ← comp_apply, fst_comp_prod] at h1
  rw [map_zpow, ← comp_apply, ← comp_apply, snd_comp_prod,
    localModularCyclotomicCharacter_eq_neg_one_of_mem_auxiliaryPrimes hv hQv hσ] at h2
  exact ⟨m, h1.symm, h2.symm⟩

/-- **Frobenius at an auxiliary prime is traceless when `c` is.** If `ρ(c)` has trace zero, then
every arithmetic Frobenius `σ` at an ideal above an auxiliary prime for `ρ`, `p` and `c` has
`tr ρ(σ) = 0`: `ρ(σ)` is a scalar multiple of a conjugate of `ρ(c)`. -/
theorem trace_eq_zero_of_mem_auxiliaryPrimes (hv : v ∈ ρ.auxiliaryPrimes p c)
    (hc : (ρ c : Matrix n n k).trace = 0) (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hσ : IsArithFrobAtIntegralPrime σ Q) : (ρ σ : Matrix n n k).trace = 0 := by
  obtain ⟨τ, hτ⟩ := exists_conj_of_mem_auxiliaryPrimes hv hQv hσ
  -- `ρ σ * u = ρ τ * ρ c * (ρ τ)⁻¹` for a unit `u`; take traces.
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 hτ
  have h : ((ρ σ * GeneralLinearGroup.scalar n u : GL n k) : Matrix n n k).trace =
      (ρ c : Matrix n n k).trace := by
    rw [hu, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, trace_units_conj]
  rw [hc, Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, ← smul_eq_mul_diagonal,
    trace_smul, smul_eq_mul] at h
  exact (Units.mul_right_eq_zero u).1 h

/-- **Frobenius at an auxiliary prime is traceless** (Khare and Wintenberger, Lemma 8.2). If
`ρ : G_ℚ →* GL₂(k)` sends `c` to an involution of determinant `-1`, as an odd representation does
for a complex conjugation `c`, then every arithmetic Frobenius `σ` at an ideal above an auxiliary
prime for `ρ`, `p` and `c` has `tr ρ(σ) = 0`. -/
theorem trace_eq_zero_of_mem_auxiliaryPrimes_of_det_eq_neg_one
    {ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) k} (hv : v ∈ ρ.auxiliaryPrimes p c)
    (hc : ρ c * ρ c = 1) (hdet : (ρ c : Matrix (Fin 2) (Fin 2) k).det = -1)
    (hQv : Q.under (𝓞 ℚ) = v.asIdeal) (hσ : IsArithFrobAtIntegralPrime σ Q) :
    (ρ σ : Matrix (Fin 2) (Fin 2) k).trace = 0 :=
  trace_eq_zero_of_mem_auxiliaryPrimes hv
    (trace_eq_zero_of_mul_self_eq_one_of_det_eq_neg_one_fin_two
      (by rw [← Units.val_mul, hc, Units.val_one]) hdet) hQv hσ

end CommRing

section LocalShape

variable [Field k] {ρ : Field.absoluteGaloisGroup ℚ →* GL (Fin 2) k}

/-- **Frobenius at an auxiliary prime has eigenvalues `α` and `-α`.** Let `ρ : G_ℚ →* GL₂(k)`
send `c` to an involution of determinant `-1`, over a field `k` in which `2 ≠ 0`. Then every
arithmetic Frobenius `σ` at an ideal above an auxiliary prime for `ρ`, `p` and `c` is conjugate to
`diag(-α, α)` for a unit `α` of `k`. -/
theorem exists_inv_mul_mul_eq_diagonal_of_mem_auxiliaryPrimes (h2 : (2 : k) ≠ 0)
    (hv : v ∈ ρ.auxiliaryPrimes p c) (hc : ρ c * ρ c = 1)
    (hdet : (ρ c : Matrix (Fin 2) (Fin 2) k).det = -1) (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hσ : IsArithFrobAtIntegralPrime σ Q) :
    ∃ (B : GL (Fin 2) k) (α : kˣ), B⁻¹ * ρ σ * B = GeneralLinearGroup.diagonal ![-α, α] := by
  -- `ρ c * P = P * diag(-1, 1)`.
  obtain ⟨P, hP⟩ := exists_mul_eq_mul_diagonal_of_mul_self_eq_one_of_det_eq_neg_one_fin_two h2
    (by rw [← Units.val_mul, hc, Units.val_one]) hdet
  -- `ρ σ * u = ρ τ * ρ c * (ρ τ)⁻¹` for a unit `u`.
  obtain ⟨τ, hτ⟩ := exists_conj_of_mem_auxiliaryPrimes hv hQv hσ
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 hτ
  refine ⟨ρ τ * P, u⁻¹, ?_⟩
  -- In `GL₂(k)`: `P⁻¹ ρ(c) P = diag(-1, 1)`, and the scalar `u⁻¹` is central.
  have hD : P⁻¹ * ρ c * P = GeneralLinearGroup.diagonal ![-1, 1] := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    ext : 1
    rw [Units.val_mul, hP, Units.val_mul, GeneralLinearGroup.coe_diagonal_apply]
    congr 2
    ext i
    fin_cases i <;> simp
  have hs (g : GL (Fin 2) k) : g * GeneralLinearGroup.scalar (Fin 2) u⁻¹ =
      GeneralLinearGroup.scalar (Fin 2) u⁻¹ * g :=
    Subgroup.mem_center_iff.1 (by
      rw [GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨u⁻¹, rfl⟩) g
  have hσ' : ρ σ = ρ τ * ρ c * (ρ τ)⁻¹ * GeneralLinearGroup.scalar (Fin 2) u⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul, ← hu, map_inv, mul_inv_cancel_right]
  calc (ρ τ * P)⁻¹ * ρ σ * (ρ τ * P)
      = (P⁻¹ * ρ c * P) * GeneralLinearGroup.scalar (Fin 2) u⁻¹ := by
        rw [hσ']
        simp only [mul_assoc, ← hs]
        group
    _ = GeneralLinearGroup.diagonal ![-u⁻¹, u⁻¹] := by
        rw [hD]
        ext : 1
        simp only [Units.val_mul, GeneralLinearGroup.coe_scalar,
          GeneralLinearGroup.coe_diagonal_apply, scalar_apply, diagonal_mul_diagonal]
        congr 1
        ext i
        fin_cases i <;> simp

/-- **The representation on the decomposition group at an auxiliary prime** (Khare and
Wintenberger, Lemma 8.2). Let `k` be a field of characteristic `p` in which `2 ≠ 0`, and
`ρ : G_ℚ →* GL₂(k)` a representation with open kernel sending `c` to an involution of determinant
`-1`. Let `Q` be a prime of `O` above an auxiliary prime for `ρ`, `p` and `c`. Then there are
`B ∈ GL₂(k)` and a character `ψ` of the decomposition group `D_Q`, trivial on the inertia group
`I_Q`, such that `B⁻¹ ρ(τ) B = diag(χ_p(τ) ψ(τ), ψ(τ))` for every `τ ∈ D_Q`, where `χ_p` is the
cyclotomic character mod `p` read in `k`: the restriction of `ρ` to `D_Q` is an unramified twist of
`diag(χ_p, 1)`. -/
theorem exists_forall_inv_mul_mul_eq_diagonal_of_mem_auxiliaryPrimes [NeZero p] [CharP k p]
    (h2 : (2 : k) ≠ 0) (hρ : IsOpen (ρ.ker : Set (Field.absoluteGaloisGroup ℚ)))
    (hv : v ∈ ρ.auxiliaryPrimes p c) (hc : ρ c * ρ c = 1)
    (hdet : (ρ c : Matrix (Fin 2) (Fin 2) k).det = -1) [Q.IsPrime]
    (hQv : Q.under (𝓞 ℚ) = v.asIdeal) :
    ∃ (B : GL (Fin 2) k) (ψ : decompositionGroup ℚ Q →* kˣ),
      (inertiaGroup ℚ Q).subgroupOf (decompositionGroup ℚ Q) ≤ ψ.ker ∧
      ∀ τ : decompositionGroup ℚ Q, B⁻¹ * ρ τ * B = GeneralLinearGroup.diagonal
        ![Units.map (ZMod.castHom (dvd_refl p) k : ZMod p →* k)
          (TauCeti.localModularCyclotomicCharacter ℚ p τ) * ψ τ, ψ τ] := by
  set χ := TauCeti.localModularCyclotomicCharacter ℚ p
  -- A Frobenius `σ` at `Q`, conjugate to `diag(-α, α)`.
  have hQ : Q ≠ ⊥ := fun h ↦ v.ne_bot (by rw [← hQv, h, Ideal.under_bot])
  obtain ⟨σ, hσ⟩ := TauCeti.GaloisRep.exists_isArithFrobAtIntegralPrime_of_ne_bot Q hQ
  obtain ⟨B, α, hB⟩ := exists_inv_mul_mul_eq_diagonal_of_mem_auxiliaryPrimes h2 hv hc hdet hQv hσ
  -- In the basis `B`, `ρ` is diagonal on `D_Q`, a power of `diag(-α, α)`.
  let f : decompositionGroup ℚ Q →* GL (Fin 2) k :=
    ((MulAut.conj B⁻¹).toMonoidHom.comp ρ).comp (decompositionGroup ℚ Q).subtype
  have hf (τ : decompositionGroup ℚ Q) : f τ = B⁻¹ * ρ τ * B := by
    simp [f]
  have hfd (τ : decompositionGroup ℚ Q) : ∃ m : ℤ,
      f τ = GeneralLinearGroup.diagonal (![-α, α] ^ m) ∧ χ τ = (-1) ^ m := by
    obtain ⟨m, h1, h2⟩ :=
      exists_eq_zpow_of_mem_decompositionGroup_of_mem_auxiliaryPrimes hρ hv hQv hσ τ.property
    refine ⟨m, ?_, h2⟩
    rw [hf, h1, map_zpow, ← hB]
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using
      map_zpow (MulAut.conj B⁻¹).toMonoidHom (ρ σ) m
  -- So `B⁻¹ ρ B` is a homomorphism `g` from `D_Q` to the diagonal torus `(kˣ)²`.
  have hrange (τ : decompositionGroup ℚ Q) :
      f τ ∈ (GeneralLinearGroup.diagonal (n := Fin 2) (R := k)).range := by
    obtain ⟨m, hm, -⟩ := hfd τ
    exact ⟨_, hm.symm⟩
  let e := MonoidHom.ofInjective (GeneralLinearGroup.diagonal_injective (n := Fin 2) (R := k))
  let g : decompositionGroup ℚ Q →* (Fin 2 → kˣ) :=
    e.symm.toMonoidHom.comp (f.codRestrict _ hrange)
  have hg (τ : decompositionGroup ℚ Q) : GeneralLinearGroup.diagonal (g τ) = f τ :=
    congrArg Subtype.val (e.apply_symm_apply ⟨f τ, hrange τ⟩)
  refine ⟨B, (Pi.evalMonoidHom (fun _ : Fin 2 ↦ kˣ) 1).comp g, fun τ hτ ↦ ?_, fun τ ↦ ?_⟩
  · -- `ρ` is trivial on `I_Q`, hence so is `g`.
    have hρτ : ρ τ = 1 :=
      inertiaGroup_le_ker_of_mem_auxiliaryPrimes hv hQv (Subgroup.mem_subgroupOf.1 hτ)
    have hgτ : g τ = 1 := GeneralLinearGroup.diagonal_injective (by
      rw [hg, hf, hρτ, map_one, mul_one, inv_mul_cancel])
    simp [hgτ]
  · -- With `g τ = diag(-α, α) ^ m` and `χ_p(τ) = (-1) ^ m`, the first entry is `χ_p(τ) α ^ m`.
    obtain ⟨m, hm, hχm⟩ := hfd τ
    have hgm : g τ = ![-α, α] ^ m := GeneralLinearGroup.diagonal_injective (by rw [hg, hm])
    have hneg : Units.map (ZMod.castHom (dvd_refl p) k : ZMod p →* k) (-1) = -1 :=
      Units.ext (by simp)
    have hψ : (Pi.evalMonoidHom (fun _ : Fin 2 ↦ kˣ) 1).comp g τ = g τ 1 := rfl
    rw [hψ, ← hf, ← hg, hgm, hχm,
      map_zpow (Units.map (ZMod.castHom (dvd_refl p) k : ZMod p →* k)), hneg]
    congr 1
    ext i
    fin_cases i
    · simp [← mul_zpow]
    · simp

end LocalShape

end MonoidHom
