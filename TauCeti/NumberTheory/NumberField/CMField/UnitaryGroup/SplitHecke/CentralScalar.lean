/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Uniformizer scalars at split places and the constant Hecke coefficient

At a split place `w`, the Hecke operator `T_{w,j}` with `j ≥ n` is the double coset operator of the
central scalar matrix `π` for a uniformizer `π` of `E_w`. That double coset is a single left coset,
so on vectors spherical at `w` the operator is right translation by `ι_w(π)`. Reading this off
through the constant coefficient of the Hecke polynomial `P_w` of `v`, `P_w(0)` acts on `v` as
`(-1)^n q_w^{n(n-1)/2} ι_w(π)`, where `q_w = Nat.card (𝓞 E ⧸ w.asIdeal)`. In rank one this reads
`ι_w(π) v = -P_w(0) v` for every uniformizer `π`.

Since `T_{w,j} = T_{w,n}` for `j ≥ n`, in characteristic zero a subspace containing
`H_w(x) v = ∑_{0 ≤ i ≤ n} (-x)^i q_w^{i(i-1)/2} T_{w,i} v` for every `x` contains `T_{w,j} v` for
every `j : ℕ`.

## Main results

* `Representation.splitHeckeOperator_of_le`: `T_{w,j} = T_{w,n}` for `n ≤ j`.
* `Representation.splitHeckeOperator_apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem`:
  the Hecke operators `T_{w,j}` from the Hecke polynomials `H_w(x)`.
* `Representation.splitHeckeOperator_apply_of_le`: for `n ≤ j`, `T_{w,j} v = ι_w(π) v` on
  spherical `v`.
* `Representation.HasSplitHeckePolynomialAt.coeff_zero_smul`: `P_w(0) v` in terms of `ι_w(π) v`.
* `Representation.HasSplitHeckePolynomialAt.apply_ofSplitPlace_scalar_fin_one`: for `n = 1`,
  `ι_w(π) v = -P_w(0) v`.

## References

Adapted and generalized from `New.HasHeckePolyAt.rightRegular_ofSplitPlace_scalar` in
`grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean` of https://github.com/lsernau/grh-lean
(commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), from functions on `U(1)` to
arbitrary representations over a commutative ring, with the statement in every rank added.
The Hecke operators from the Hecke polynomial
(`Representation.splitHeckeOperator_apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem`) are
adapted from `New.heckeSplit_mem_of_heckePolyOp` in `src/Lib/Weil/Unramified/SplitHecke.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from grh-lean), there for complex representations.
-/

public section

open IsDedekindDomain NumberField Matrix HeckeRing HeckeRing.GLn
open TauCeti TauCeti.finiteAdelicUnitaryGroup
open scoped Pointwise

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w} {v : W}
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ}

/-- For `n ≤ j`, `T_{w,j} = T_{w,n}`: both are the operators of the scalar matrix `ϖ_w`. -/
theorem splitHeckeOperator_of_le {j : ℕ} (hj : n ≤ j) :
    ρ.splitHeckeOperator w hw j = ρ.splitHeckeOperator w hw n := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (w.adicCompletionIntegers E) (w.adicCompletion E)
  rw [splitHeckeOperator_eq hw ρ hϖ hπ, splitHeckeOperator_eq hw ρ hϖ hπ,
    minusculeDiag_of_le π hj, minusculeDiag_of_le π le_rfl]

/-- On vectors spherical at `w`, the Hecke operator `T_{w,j}` with `n ≤ j` is right translation by
the scalar matrix `ι_w(π)`, for any uniformizer `π` of `E_w`. -/
theorem splitHeckeOperator_apply_of_le (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : n ≤ j)
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ.splitHeckeOperator w hw j v =
      ρ (ofSplitPlace E (Fin n) w hw (GeneralLinearGroup.scalar (Fin n) π)) v := by
  -- inversion at `j = 0` gives `v = ρ(η_n)⁻¹ (T_{w,n} v)`
  have h := doubleCosetOperator_inv_minusculeDiag_apply (ρ.comp (ofSplitPlace E (Fin n) w hw)) π 0
    ((mem_splitSphericalVectors_iff_mem_weightSpace hw).mp hv)
  rw [Nat.sub_zero, ← splitHeckeOperator_eq hw ρ hϖ hπ n, minusculeDiag_zero, inv_one,
    ← minusculeDiag_zero π n, ← splitHeckeOperator_eq hw ρ hϖ hπ 0,
    splitHeckeOperator_zero_apply hw hv] at h
  rw [splitHeckeOperator_of_le hj, ← minusculeDiag_of_le π (le_refl n)]
  conv_rhs => rw [h]
  rw [MonoidHom.comp_apply, map_inv, self_inv_apply]

section Polynomial

variable {B : Type*} [CommRing B] [Module B W]
  {τ : Representation B (finiteAdelicUnitaryGroup E (Fin n)) W} {P : Polynomial B}

/-- If `v` has Hecke polynomial `P` at the split place `w`, its constant coefficient acts on `v`
as `(-1)^n q_w^{n(n-1)/2}` times right translation by the scalar `ι_w(π)`, for any uniformizer
`π` of `E_w`, where `q_w = Nat.card (𝓞 E ⧸ w.asIdeal)`. -/
theorem HasSplitHeckePolynomialAt.coeff_zero_smul (hP : τ.HasSplitHeckePolynomialAt w hw v P)
    (hϖ : Irreducible ϖ) (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) :
    P.coeff 0 • v = ((-1) ^ n * (Nat.card (𝓞 E ⧸ w.asIdeal) : B) ^ n.choose 2) •
      τ (ofSplitPlace E (Fin n) w hw (GeneralLinearGroup.scalar (Fin n) π)) v := by
  rw [← splitHeckeOperator_apply_of_le hϖ hπ le_rfl hP.mem_splitSphericalVectors]
  simpa using hP.coeff_smul (Fin.last n)

/-- In rank one, if `v` has Hecke polynomial `P` at the split place `w`, then right translation
by the scalar `ι_w(π)` multiplies `v` by `-P(0)`, for any uniformizer `π` of `E_w`. -/
theorem HasSplitHeckePolynomialAt.apply_ofSplitPlace_scalar_fin_one
    {τ : Representation B (finiteAdelicUnitaryGroup E (Fin 1)) W}
    (hP : τ.HasSplitHeckePolynomialAt w hw v P) (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) :
    τ (ofSplitPlace E (Fin 1) w hw (GeneralLinearGroup.scalar (Fin 1) π)) v = -P.coeff 0 • v := by
  rw [neg_eq_neg_one_mul, mul_smul, hP.coeff_zero_smul hϖ hπ, smul_smul]
  simp

end Polynomial

section CharZero

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {ρ : Representation K (finiteAdelicUnitaryGroup E (Fin n)) V}

/-- **The Hecke operators from the Hecke polynomial.** In characteristic zero, if the Hecke
polynomial `H_w(x) = ∑_{0 ≤ i ≤ n} (-x)^i q^{i(i-1)/2} T_{w,i}` at a split place `w` sends `v`
into a subspace `M` for every `x`, then so does every Hecke operator `T_{w,j}`. -/
theorem splitHeckeOperator_apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem
    {M : Submodule K V} {v : V}
    (h : ∀ x, glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.asIdeal) : K)
      (fun i : Fin (n + 1) ↦ ρ.splitHeckeOperator w hw i) x v ∈ M) (j : ℕ) :
    ρ.splitHeckeOperator w hw j v ∈ M := by
  have hq : (Nat.card (𝓞 E ⧸ w.asIdeal) : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rcases le_or_gt n j with hj | hj
  · simpa [splitHeckeOperator_of_le hj] using
      apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem hq h (Fin.last n)
  · exact apply_mem_of_forall_glnHeckePolynomialOperator_apply_mem hq h ⟨j, by omega⟩

end CharZero

end Representation
