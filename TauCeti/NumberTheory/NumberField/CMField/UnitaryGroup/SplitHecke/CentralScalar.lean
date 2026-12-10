/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic

/-!
# Uniformizer scalars at split places and the constant Hecke coefficient

At a split place `w`, the Hecke operator `T_{w,j}` with `j ≥ n` is the double coset operator of the
central scalar matrix `π` for a uniformizer `π` of `E_w`. That double coset is a single left coset,
so on vectors spherical at `w` the operator is right translation by `ι_w(π)`. Reading this off
through the constant coefficient of the Hecke polynomial `P_w` of `v`, `P_w(0)` acts on `v` as
`(-1)^n q_w^{n(n-1)/2} ι_w(π)`, where `q_w = Nat.card (𝓞 E ⧸ w.asIdeal)`. In rank one this reads
`ι_w(π) v = -P_w(0) v` for every uniformizer `π`.

## Main results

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

/-- On vectors spherical at `w`, the Hecke operator `T_{w,j}` with `n ≤ j` is right translation by
the scalar matrix `ι_w(π)`, for any uniformizer `π` of `E_w`. -/
theorem splitHeckeOperator_apply_of_le (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : n ≤ j)
    (hv : v ∈ ρ.splitSphericalVectors w hw) :
    ρ.splitHeckeOperator w hw j v =
      ρ (ofSplitPlace E (Fin n) w hw (GeneralLinearGroup.scalar (Fin n) π)) v := by
  let K := integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)
  -- `η_j = η_n` is the scalar `π`, so `T_{w,j} = T_{w,n}`
  have hT : ρ.splitHeckeOperator w hw j = ρ.splitHeckeOperator w hw n := by
    rw [splitHeckeOperator_eq hw ρ hϖ hπ, splitHeckeOperator_eq hw ρ hϖ hπ,
      minusculeDiag_of_le π hj, minusculeDiag_of_le π le_rfl]
  -- the double coset of the central element `η_n` is a single left coset
  have hcard := natCard_quotient_conjAct_minusculeDiag hϖ hπ (le_refl n)
  rw [gaussianBinomial_self] at hcard
  obtain ⟨_, ⟨q⟩⟩ := Nat.card_eq_one_iff_unique.mp hcard
  have : Inhabited (K ⧸ (ConjAct.toConjAct (minusculeDiag π n n) • K).subgroupOf K) := ⟨q⟩
  have := Unique.mk' (K ⧸ (ConjAct.toConjAct (minusculeDiag π n n) • K).subgroupOf K)
  rw [hT, splitHeckeOperator_apply_eq_finsum hw hϖ hπ n hv, finsum_unique,
    Subgroup.mem_center_iff.mp (minusculeDiag_self_mem_center π n), map_mul, map_mul,
    mul_apply_eq_comp, (mem_splitSphericalVectors_iff hw).mp hv _
      ((ofSplitPlace_mem_sphericalSubgroup_iff hw).mpr (Subtype.property _)),
    minusculeDiag_of_le π le_rfl]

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

end Representation
