/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.RankOne

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

/-!
# The parameter of a rank-one subalgebra

Let `D` be a symmetrizable Cartan datum with symmetrizer `d`, `q` a nonzero complex number and
`U = QuantizedEnvelopingAlgebra D q`. The elements `Eᵢ`, `Fᵢ` and `Kᵢ = K_(dᵢhᵢ)` satisfy the
relations of `U_t(sl₂)` for `t = qᵢ = q^(dᵢ)` (`TauCeti.QuantizedEnvelopingAlgebra.rankOneAlgHom`).
This file shows that `qᵢ` is the only such `t` when `qᵢ² ≠ 1`: an algebra map `U_t(sl₂) → U` with
`E ↦ Eᵢ`, `F ↦ Fᵢ` and `K ↦ Kᵢ` exists exactly for `t = qᵢ`. The relation `KE = t²EK` determines
`t` up to sign, and the commutator of `E` and `F` determines the sign.

So for generic `q` the parameter is `q` itself exactly at the simple roots with `dᵢ = 1`. For
`B₂` with `dᵢ = 1` at the short simple root, the long simple root needs the parameter `q²`; this is
the rank-one check in the examples of Layer 1 of the roadmap QuantumEnvelopingAlgebras.

The hypothesis `qᵢ² ≠ 1` is needed. If `qᵢ = 1`, then `(qᵢ - qᵢ⁻¹)⁻¹ = 0` in Lean, `Eᵢ` commutes
with `Fᵢ` and `Kᵢ`, and both `t = 1` and `t = -1` admit such a map. The hypothesis `q ≠ 0` is needed
too: for `q = 0` one has `Eᵢ = Fᵢ = 0`, and `t = 1` admits such a map although `qᵢ = 0`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.exists_algHom_uqSl2_iff`: the parameter is `q^(dᵢ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_algHom_uqSl2_self_iff`: for generic `q`, the parameter
  is `q` exactly when `dᵢ = 1`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_algHom_uqSl2_iff_of_cartan_eq_B₂`: the long simple root
  of `B₂`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.1.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 4.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]

/-- `Kᵢ ≠ Kᵢ⁻¹` over every field and for every `q`. -/
theorem simpleK_sub_simpleKInv_ne_zero {K : Type*} [Field K] (D : CartanDatum ι X Y) (q : K)
    (i : ι) : simpleK D q i - simpleKInv D q i ≠ 0 := by
  rw [sub_ne_zero, simpleK_def, simpleKInv_def]
  intro h
  have h' := (linearIndependent_k D q).injective h
  have := D.zsmul_simpleTorus_injective i (a₁ := 1) (a₂ := -1) (by simpa using h')
  omega

variable {D : CartanDatum ι X Y} {q : ℂ}

/-- **The parameter of the rank-one subalgebra at `i` is `qᵢ = q^(dᵢ)`.** If `q ≠ 0` and
`qᵢ² ≠ 1`, then an algebra map `U_t(sl₂) → QuantizedEnvelopingAlgebra D q` with `E ↦ Eᵢ`, `F ↦ Fᵢ`
and `K ↦ Kᵢ` exists exactly for `t = qᵢ`. -/
theorem exists_algHom_uqSl2_iff {i : ι} (hq : q ≠ 0) (hi : (q ^ D.symmetrizer i) ^ 2 ≠ 1) {t : ℂ} :
    (∃ φ : UqSl2 t →ₐ[ℂ] QuantizedEnvelopingAlgebra D q,
      φ (UqSl2.e t) = e D q i ∧ φ (UqSl2.f t) = f D q i ∧ φ (UqSl2.k t) = simpleK D q i) ↔
      t = q ^ D.symmetrizer i := by
  constructor
  · rintro ⟨φ, he, hf, hk⟩
    have hs : q ^ D.symmetrizer i ≠ 0 := pow_ne_zero _ hq
    have hw := simpleK_sub_simpleKInv_ne_zero D q i
    have hkInv : φ (UqSl2.kInv t) = simpleKInv D q i :=
      left_inv_eq_right_inv (a := simpleK D q i)
        (by rw [← hk, ← map_mul, UqSl2.kInv_mul_k, map_one]) (simpleK_mul_simpleKInv D q i)
    -- The two commutator relations.
    have hsub : t - t⁻¹ = q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ := by
      have h := congrArg φ (UqSl2.e_mul_f_sub_f_mul_e (q := t))
      rw [map_sub, map_mul, map_mul, map_smul, map_sub, he, hf, hk, hkInv,
        e_mul_f_sub_f_mul_e_self] at h
      exact (inv_injective (smul_left_injective ℂ hw h)).symm
    have hsub0 : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0 := by
      rw [sub_ne_zero, ne_eq, ← mul_eq_one_iff_eq_inv₀ hs, ← sq]
      exact hi
    have he0 : e D q i ≠ 0 := by
      intro h0
      have h := e_mul_f_sub_f_mul_e_self D q i
      rw [h0, zero_mul, mul_zero, sub_zero] at h
      exact (smul_ne_zero (inv_ne_zero hsub0) hw) h.symm
    have hek : e D q i * simpleK D q i ≠ 0 := by
      rw [simpleK_def]
      exact fun h => he0 ((isUnit_k D q _).mul_left_eq_zero.1 h)
    -- The two relations between `K` and `E`.
    have hsq : t ^ 2 = (q ^ D.symmetrizer i) ^ 2 := by
      have h := congrArg φ (UqSl2.k_mul_e (q := t))
      rw [map_mul, map_smul, map_mul, he, hk, simpleK_mul_e, D.cartan_apply_self] at h
      exact (smul_left_injective ℂ hek (by exact_mod_cast h)).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · refine absurd ?_ hsub0
      rw [h, inv_neg] at hsub
      linear_combination (-1 / 2 : ℂ) * hsub
  · rintro rfl
    exact ⟨rankOneAlgHom D q i, rankOneAlgHom_e D q i, rankOneAlgHom_f D q i,
      rankOneAlgHom_k D q i⟩

/-- For generic `q`, the elements `Eᵢ`, `Fᵢ` and `Kᵢ` satisfy the relations of `U_q(sl₂)`, with the
same `q`, exactly when `dᵢ = 1`. -/
theorem exists_algHom_uqSl2_self_iff (hq : IsGenericQuantumParameter q) {i : ι} :
    (∃ φ : UqSl2 q →ₐ[ℂ] QuantizedEnvelopingAlgebra D q,
      φ (UqSl2.e q) = e D q i ∧ φ (UqSl2.f q) = f D q i ∧ φ (UqSl2.k q) = simpleK D q i) ↔
      D.symmetrizer i = 1 := by
  rw [exists_algHom_uqSl2_iff hq.ne_zero ((hq.pow (D.symmetrizer_pos i)).pow_ne_one two_pos)]
  refine ⟨fun h => ?_, fun h => by rw [h, pow_one]⟩
  have := hq.zpow_injective (a₁ := 1) (a₂ := D.symmetrizer i) (by simpa using h)
  exact_mod_cast this.symm

/-- **The long simple root of `B₂`.** For a datum with Cartan matrix `(2, -2; -1, 2)`, whose short
simple root is `α₀` and whose long one is `α₁`, and with `d₀ = 1`, the elements `E₁`, `F₁` and `K₁`
satisfy the relations of `U_t(sl₂)` exactly for `t = q²`. -/
theorem exists_algHom_uqSl2_iff_of_cartan_eq_B₂ {D : CartanDatum (Fin 2) X Y}
    (hD : D.cartan = !![2, -2; -1, 2]) (hd : D.symmetrizer 0 = 1) (hq : q ≠ 0) (hq4 : q ^ 4 ≠ 1)
    {t : ℂ} :
    (∃ φ : UqSl2 t →ₐ[ℂ] QuantizedEnvelopingAlgebra D q,
      φ (UqSl2.e t) = e D q 1 ∧ φ (UqSl2.f t) = f D q 1 ∧ φ (UqSl2.k t) = simpleK D q 1) ↔
      t = q ^ 2 := by
  have hd1 : D.symmetrizer 1 = 2 := by
    have h := D.symmetrizer_mul_pairing 0 1
    rw [CartanDatum.pairing_root_coroot, CartanDatum.pairing_root_coroot, hD, hd] at h
    simp at h
    omega
  rw [exists_algHom_uqSl2_iff hq (by rwa [hd1, ← pow_mul]), hd1]

end TauCeti.QuantizedEnvelopingAlgebra
