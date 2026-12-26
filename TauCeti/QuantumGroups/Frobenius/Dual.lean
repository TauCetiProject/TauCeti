/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Contraction.Dual
public import TauCeti.QuantumGroups.Frobenius.Contraction
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Dual
import TauCeti.QuantumGroups.Frobenius.SerreRelation
import TauCeti.QuantumGroups.QuantumInteger.RootOfUnity.Sign

/-!
# The Frobenius contraction of a dual module

Let `k` be a field with a parameter `ζ` such that `ζ²` has order `L ≥ 1`, and suppose that the
specialized integral form `U_k` is a Hopf algebra (`IsIntegralFormTensorSeparated D k`). On a vector
of weight `ν` in the modified lattice `X*`, the antipodes of `Eᵢ^(ℓᵢ n)` and `Fᵢ^(ℓᵢ n)` act by
`(-1)^n (ζᵢ*)^(n ⟨ν, hᵢ*⟩)` times `Eᵢ^(ℓᵢ n)` and `Fᵢ^(ℓᵢ n)`, where `ζᵢ* = ζ^(dᵢ ℓᵢ²) = ±1`. These
are the formulas for the antipodes of `Eᵢ^(n)` and `Fᵢ^(n)` of the modified datum at the parameters
`ζᵢ*`. If `ζ^L = 1`, then `ζᵢ* = 1`, and the coefficient is `(-1)^n` as in the enveloping algebra of
a Lie algebra.

Let `M` be a type-1 module whose graded dual has finitely many nonzero pieces, for instance a
finite-dimensional one. Then the contraction of the dual of `M` is the dual of the contraction of
`M`, with these actions.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.contractionDualEquiv`: the isomorphism from the contraction
  of the dual to the dual of the contraction.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.antipode_dividedE_mul_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.antipode_dividedF_mul_smul`: the
  antipodes on weights in `X*`.
* `TauCeti.QuantizedEnvelopingAlgebra.contractionDualEquiv_mem_dualPiece_iff`: the isomorphism
  preserves the gradings by `X*`.
* `TauCeti.QuantizedEnvelopingAlgebra.contractionDualEquiv_contractionE_apply`,
  `TauCeti.QuantizedEnvelopingAlgebra.contractionDualEquiv_contractionF_apply`: the action on the
  dual of the contraction.
* `TauCeti.QuantizedEnvelopingAlgebra.contractionDualEquiv_contractionE_apply_of_pow_eq_one`,
  `TauCeti.QuantizedEnvelopingAlgebra.contractionDualEquiv_contractionF_apply_of_pow_eq_one`: the
  same for `ζ^L = 1`.

## References

* M. Gros, M. Kaneda, *Un scindage du morphisme de Frobenius quantique*, arXiv:1302.2437v2, §6, for
  the contraction.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 35, for the modified datum.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

open BialgebraModule

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] {L : ℕ}

/-! ### Coefficients -/

/-- If `ζ²` has order `L ≥ 1`, then `ζᵢ* = ζ^(dᵢ ℓᵢ²)` satisfies `(ζᵢ*)² = 1`. -/
theorem laurentParameter_pow_modifiedDatum_symmetrizer_sq (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (i : ι) :
    (laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i) ^ 2 = 1 := by
  have h := D.frobeniusTarget_sq_eq_one (ζ := laurentParameter k) (L := L)
    (by rw [pow_mul, hζ.pow_eq_one]) i
  rwa [D.frobeniusTarget_def, mul_comm, ← D.modifiedDatum_symmetrizer L hL] at h

/-- If `ζ^L = 1`, `L ≥ 1`, then `ζᵢ* = ζ^(dᵢ ℓᵢ²)` is `1`. -/
theorem laurentParameter_pow_modifiedDatum_symmetrizer_eq_one (hL : 0 < L)
    (hone : laurentParameter k ^ L = 1) (i : ι) :
    laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i = 1 := by
  have h := D.toSymmetrizableDatum.frobeniusTarget_eq_one_of_pow_eq_one hone i
  rwa [D.toSymmetrizableDatum_frobeniusTarget, D.frobeniusTarget_def, mul_comm,
    ← D.modifiedDatum_symmetrizer L hL] at h

/-- For `ν ∈ X*`, `ζ^⟨ν, ℓᵢ j dᵢ hᵢ⟩ = (ζᵢ*)^(⟨ν, hᵢ*⟩ j)`. -/
theorem laurentParameter_zpow_pairing_simpleTorus (hL : 0 < L) (ν : D.modifiedWeightLattice L)
    (i : ι) (j : ℤ) :
    laurentParameter k ^ (D.pairing (ν : X) (D.simpleTorus i) * (D.frobeniusOrder L i * j)) =
      (laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i) ^
        ((D.modifiedDatum L hL).pairing ν ((D.modifiedDatum L hL).coroot i) * j) := by
  rw [← zpow_natCast, ← zpow_mul, D.simpleTorus_def, map_nsmul, nsmul_eq_mul,
    D.pairing_coroot_eq_frobeniusOrder_mul hL, D.modifiedDatum_symmetrizer]
  congr 1
  push_cast
  ring

/-- For `r = ℓᵢ n` the coefficient `(-1)^r vᵢ^(r(r - 1))` of the antipode of `Eᵢ^(r)` is
`(-1)^n`. -/
private theorem algebraMap_neg_one_pow_mul_T (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (i : ι) (n : ℕ) :
    algebraMap ℤ[T;T⁻¹] k ((-1) ^ (D.frobeniusOrder L i * n) * T ((D.symmetrizer i *
      (D.frobeniusOrder L i * n * (D.frobeniusOrder L i * n - 1)) : ℕ) : ℤ)) = (-1) ^ n := by
  rw [map_mul, map_pow, map_neg, map_one, algebraMap_T_eq_laurentParameter_zpow, zpow_natCast,
    pow_mul (laurentParameter k)]
  exact (isPrimitiveRoot_laurentParameter_pow_symmetrizer_sq
    hζ i).neg_one_pow_mul_pow_mul_sub_one_eq_neg_one_pow (D.frobeniusOrder_pos hL i) n

/-- For `r = ℓᵢ n` the coefficient `(-1)^r vᵢ^(-r(r - 1))` of the antipode of `Fᵢ^(r)` is
`(-1)^n`. -/
private theorem algebraMap_neg_one_pow_mul_T_neg (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (i : ι) (n : ℕ) :
    algebraMap ℤ[T;T⁻¹] k ((-1) ^ (D.frobeniusOrder L i * n) * T (-((D.symmetrizer i *
      (D.frobeniusOrder L i * n * (D.frobeniusOrder L i * n - 1)) : ℕ) : ℤ))) = (-1) ^ n := by
  have h := congrArg Inv.inv (algebraMap_neg_one_pow_mul_T (D := D) hL hζ i n)
  have hs (m : ℕ) : ((-1 : k) ^ m)⁻¹ = (-1) ^ m := by rw [← inv_pow, inv_neg, inv_one]
  rw [map_mul, map_pow, map_neg, map_one, algebraMap_T_eq_laurentParameter_zpow, mul_inv, hs, hs,
    ← zpow_neg] at h
  rwa [map_mul, map_pow, map_neg, map_one, algebraMap_T_eq_laurentParameter_zpow]

/-! ### The antipode on weights in `X*` -/

section Antipode

variable [DecidableEq ι] [IsIntegralFormTensorSeparated D k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {w : X → Submodule k M}

/-- **The antipode of `Eᵢ^(ℓᵢ n)`** on a vector of weight `ν ∈ X*`, for `ζ²` of order `L ≥ 1`: it
acts by `(-1)^n (ζᵢ*)^(⟨ν, hᵢ*⟩ n)` times `Eᵢ^(ℓᵢ n)`, as the antipode of `Eᵢ^(n)` does for the
modified datum. -/
theorem SatisfiesWeightLaws.antipode_dividedE_mul_smul (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M w)
    {ν : D.modifiedWeightLattice L} {x : M} (hx : x ∈ w ν) (i : ι) (n : ℕ) :
    HopfAlgebra.antipode k (specializedDividedE D k i (D.frobeniusOrder L i * n)) • x =
      ((-1) ^ n * (laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i) ^
        ((D.modifiedDatum L hL).pairing ν ((D.modifiedDatum L hL).coroot i) * n)) •
        specializedDividedE D k i (D.frobeniusOrder L i * n) • x := by
  have hζ₀ := laurentParameter_ne_zero k
  -- The exponent of `ζ` in the action of `K` on the weight `ν + ℓᵢ n αᵢ`.
  have hp : D.pairing (ν + (D.frobeniusOrder L i * n) • D.root i)
      (-((D.frobeniusOrder L i * n) • D.simpleTorus i)) =
        D.pairing (ν : X) (D.simpleTorus i) * (D.frobeniusOrder L i * (n : ℤ)) +
          ((D.modifiedDatum L hL).symmetrizer i : ℤ) * (2 * -((n : ℤ) ^ 2)) +
            D.pairing (ν : X) (D.simpleTorus i) * (D.frobeniusOrder L i * (-(2 * n) : ℤ)) := by
    rw [map_neg, map_nsmul, map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply,
      D.pairing_root_simpleTorus_self, D.modifiedDatum_symmetrizer]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  -- Even powers of `ζᵢ*` are `1`.
  have hsq (a : ℤ) : (laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i) ^ (2 * a) = 1 := by
    rw [zpow_mul, zpow_ofNat, laurentParameter_pow_modifiedDatum_symmetrizer_sq hL hζ, one_zpow]
  have hK : laurentParameter k ^ D.pairing (ν + (D.frobeniusOrder L i * n) • D.root i)
      (-((D.frobeniusOrder L i * n) • D.simpleTorus i)) =
        (laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i) ^
          ((D.modifiedDatum L hL).pairing ν ((D.modifiedDatum L hL).coroot i) * n) := by
    rw [hp, zpow_add₀ hζ₀, zpow_add₀ hζ₀, laurentParameter_zpow_pairing_simpleTorus hL,
      laurentParameter_zpow_pairing_simpleTorus hL, zpow_mul (laurentParameter k), zpow_natCast,
      hsq, mul_one, mul_neg, mul_left_comm, ← mul_neg, hsq, mul_one]
  rw [antipode_specializedDividedE, ← algebraMap_smul k (_ : ℤ[T;T⁻¹]), smul_assoc, mul_smul,
    h.k_smul (h.dividedE_smul_mem hx i _), smul_smul, hK, algebraMap_neg_one_pow_mul_T hL hζ]

/-- **The antipode of `Fᵢ^(ℓᵢ n)`** on a vector of weight `ν ∈ X*`, for `ζ²` of order `L ≥ 1`: it
acts by `(-1)^n (ζᵢ*)^(⟨ν, hᵢ*⟩ n)` times `Fᵢ^(ℓᵢ n)`, as the antipode of `Fᵢ^(n)` does for the
modified datum. -/
theorem SatisfiesWeightLaws.antipode_dividedF_mul_smul (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M w)
    {ν : D.modifiedWeightLattice L} {x : M} (hx : x ∈ w ν) (i : ι) (n : ℕ) :
    HopfAlgebra.antipode k (specializedDividedF D k i (D.frobeniusOrder L i * n)) • x =
      ((-1) ^ n * (laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i) ^
        ((D.modifiedDatum L hL).pairing ν ((D.modifiedDatum L hL).coroot i) * n)) •
        specializedDividedF D k i (D.frobeniusOrder L i * n) • x := by
  have hp : D.pairing (ν : X) ((D.frobeniusOrder L i * n) • D.simpleTorus i) =
      D.pairing (ν : X) (D.simpleTorus i) * (D.frobeniusOrder L i * (n : ℤ)) := by
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_mul, mul_comm]
  rw [antipode_specializedDividedF, ← algebraMap_smul k (_ : ℤ[T;T⁻¹]), smul_assoc, mul_smul,
    h.k_smul hx, smul_algebra_smul_comm, smul_smul, hp,
    laurentParameter_zpow_pairing_simpleTorus hL, algebraMap_neg_one_pow_mul_T_neg hL hζ]

end Antipode

/-! ### The contraction of the dual -/

section Contraction

variable [DecidableEq ι] [DecidableEq X] [IsIntegralFormTensorSeparated D k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {G : InternalGrading k M X}

local notation "𝒰" => IntegralFormBaseChange D k

variable (D L G) in
/-- **The contraction of the dual of `M` is the dual of the contraction of `M`**, by restriction of
functionals, if the graded dual of `M` has finitely many nonzero pieces. -/
noncomputable def contractionDualEquiv (hG : {μ | G.dualPiece μ ≠ ⊥}.Finite) :
    contraction D L ((G.dual hG).map (dualEquiv k 𝒰 M).symm) ≃ₗ[k]
      Module.Dual k (contraction D L G) :=
  ((dualEquiv k 𝒰 M).ofSubmodules _ (contraction D L (G.dual hG)) (by
    rw [contraction, InternalGrading.contractSubmodule_map, ← Submodule.map_comp,
      LinearEquiv.comp_symm, Submodule.map_id])).trans
    (G.contractDualEquiv hG (D.modifiedWeightLattice L).subtype.toAddMonoidHom)

@[simp]
theorem contractionDualEquiv_apply_apply (hG : {μ | G.dualPiece μ ≠ ⊥}.Finite)
    (φ : contraction D L ((G.dual hG).map (dualEquiv k 𝒰 M).symm)) (x : contraction D L G) :
    contractionDualEquiv D L G hG φ x = dualEquiv k 𝒰 M (φ : Dual k 𝒰 M) x := by
  -- The homomorphism `X* → X` in `contractDualEquiv` is by definition the function `Subtype.val`.
  refine (G.contractDualEquiv_apply_apply hG (D.modifiedWeightLattice L).subtype.toAddMonoidHom
    ((dualEquiv k 𝒰 M).ofSubmodules _ _ _ φ) x).trans ?_
  exact LinearMap.congr_fun ((dualEquiv k 𝒰 M).ofSubmodules_apply _ φ) (x : M)

/-- The inverse isomorphism extends a functional by the projection of `M` onto its contraction. -/
@[simp]
theorem dualEquiv_contractionDualEquiv_symm_apply (hG : {μ | G.dualPiece μ ≠ ⊥}.Finite)
    (ψ : Module.Dual k (contraction D L G)) :
    dualEquiv k 𝒰 M ((contractionDualEquiv D L G hG).symm ψ : Dual k 𝒰 M) =
      ψ ∘ₗ G.contractProj Subtype.val := by
  -- The homomorphism `X* → X` in `contractDualEquiv` is by definition the function `Subtype.val`.
  exact ((dualEquiv k 𝒰 M).apply_symm_apply _).trans
    (G.coe_contractDualEquiv_symm_apply hG (D.modifiedWeightLattice L).subtype.toAddMonoidHom ψ)

/-- `contractionDualEquiv` preserves the gradings by `X*`, where a functional on the contraction of
`M` has weight `ν` if it vanishes on all weight spaces except that of weight `-ν`. -/
theorem contractionDualEquiv_mem_dualPiece_iff (hG : {μ | G.dualPiece μ ≠ ⊥}.Finite)
    {φ : contraction D L ((G.dual hG).map (dualEquiv k 𝒰 M).symm)}
    {ν : D.modifiedWeightLattice L} :
    contractionDualEquiv D L G hG φ ∈ (contractionGrading D L G).dualPiece ν ↔
      φ ∈ (contractionGrading D L ((G.dual hG).map (dualEquiv k 𝒰 M).symm)).piece ν := by
  rw [InternalGrading.mem_contract_piece, InternalGrading.mem_map_piece_iff, LinearEquiv.symm_symm]
  exact (G.contractDualEquiv_mem_dualPiece_iff hG
    (D.modifiedWeightLattice L).subtype.toAddMonoidHom Subtype.val_injective).trans
    (InternalGrading.mem_contract_piece _ _)

/-- For `ζ²` of order `L ≥ 1`, `Eᵢ^(ℓᵢ n)` acts on the dual of the contraction of a type-1 module as
`Eᵢ^(n)` does for the modified datum: by precomposition with its antipode, which acts on weight `ν`
by `(-1)^n (ζᵢ*)^(⟨ν, hᵢ*⟩ n)` times `Eᵢ^(ℓᵢ n)`. -/
theorem contractionDualEquiv_contractionE_apply (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    (h : SatisfiesWeightLaws D M G.piece) (hG : {μ | G.dualPiece μ ≠ ⊥}.Finite) (i : ι) (n : ℕ)
    (φ : contraction D L ((G.dual hG).map (dualEquiv k 𝒰 M).symm))
    {ν : D.modifiedWeightLattice L}
    {x : contraction D L G} (hx : x ∈ (contractionGrading D L G).piece ν) :
    contractionDualEquiv D L G hG (contractionE L (h.dual hG) i n φ) x =
      ((-1) ^ n * (laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i) ^
        ((D.modifiedDatum L hL).pairing ν ((D.modifiedDatum L hL).coroot i) * n)) *
        contractionDualEquiv D L G hG φ (contractionE L h i n x) := by
  rw [contractionDualEquiv_apply_apply, contractionDualEquiv_apply_apply, coe_contractionE_apply,
    dualEquiv_smul_apply, h.antipode_dividedE_mul_smul hL hζ
      ((G.mem_contract_piece Subtype.val_injective).1 hx), map_smul, smul_eq_mul,
    coe_contractionE_apply]

/-- For `ζ²` of order `L ≥ 1`, `Fᵢ^(ℓᵢ n)` acts on the dual of the contraction of a type-1 module as
`Fᵢ^(n)` does for the modified datum: by precomposition with its antipode, which acts on weight `ν`
by `(-1)^n (ζᵢ*)^(⟨ν, hᵢ*⟩ n)` times `Fᵢ^(ℓᵢ n)`. -/
theorem contractionDualEquiv_contractionF_apply (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    (h : SatisfiesWeightLaws D M G.piece) (hG : {μ | G.dualPiece μ ≠ ⊥}.Finite) (i : ι) (n : ℕ)
    (φ : contraction D L ((G.dual hG).map (dualEquiv k 𝒰 M).symm))
    {ν : D.modifiedWeightLattice L}
    {x : contraction D L G} (hx : x ∈ (contractionGrading D L G).piece ν) :
    contractionDualEquiv D L G hG (contractionF L (h.dual hG) i n φ) x =
      ((-1) ^ n * (laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i) ^
        ((D.modifiedDatum L hL).pairing ν ((D.modifiedDatum L hL).coroot i) * n)) *
        contractionDualEquiv D L G hG φ (contractionF L h i n x) := by
  rw [contractionDualEquiv_apply_apply, contractionDualEquiv_apply_apply, coe_contractionF_apply,
    dualEquiv_smul_apply, h.antipode_dividedF_mul_smul hL hζ
      ((G.mem_contract_piece Subtype.val_injective).1 hx), map_smul, smul_eq_mul,
    coe_contractionF_apply]

/-- **The dual comparison for `ζ^L = 1`**, where `ζ²` has order `L ≥ 1`: `Eᵢ^(ℓᵢ n)` acts on the
dual of the contraction by precomposition with `(-1)^n Eᵢ^(ℓᵢ n)`, as a divided power `eᵢ^n / n!`
of a Lie algebra does on a dual module. -/
theorem contractionDualEquiv_contractionE_apply_of_pow_eq_one (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (hone : laurentParameter k ^ L = 1)
    (h : SatisfiesWeightLaws D M G.piece) (hG : {μ | G.dualPiece μ ≠ ⊥}.Finite) (i : ι) (n : ℕ)
    (φ : contraction D L ((G.dual hG).map (dualEquiv k 𝒰 M).symm))
    (x : contraction D L G) :
    contractionDualEquiv D L G hG (contractionE L (h.dual hG) i n φ) x =
      (-1) ^ n * contractionDualEquiv D L G hG φ (contractionE L h i n x) := by
  refine LinearMap.congr_fun (f := contractionDualEquiv D L G hG (contractionE L (h.dual hG) i n φ))
    (g := (-1 : k) ^ n • contractionDualEquiv D L G hG φ ∘ₗ contractionE L h i n)
    ((contractionGrading D L G).linearMap_ext fun ν y hy => ?_) x
  rw [contractionDualEquiv_contractionE_apply hL hζ h hG i n φ hy,
    laurentParameter_pow_modifiedDatum_symmetrizer_eq_one hL hone, one_zpow, mul_one,
    LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]

/-- **The dual comparison for `ζ^L = 1`**, where `ζ²` has order `L ≥ 1`: `Fᵢ^(ℓᵢ n)` acts on the
dual of the contraction by precomposition with `(-1)^n Fᵢ^(ℓᵢ n)`, as a divided power `fᵢ^n / n!`
of a Lie algebra does on a dual module. -/
theorem contractionDualEquiv_contractionF_apply_of_pow_eq_one (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (hone : laurentParameter k ^ L = 1)
    (h : SatisfiesWeightLaws D M G.piece) (hG : {μ | G.dualPiece μ ≠ ⊥}.Finite) (i : ι) (n : ℕ)
    (φ : contraction D L ((G.dual hG).map (dualEquiv k 𝒰 M).symm))
    (x : contraction D L G) :
    contractionDualEquiv D L G hG (contractionF L (h.dual hG) i n φ) x =
      (-1) ^ n * contractionDualEquiv D L G hG φ (contractionF L h i n x) := by
  refine LinearMap.congr_fun (f := contractionDualEquiv D L G hG (contractionF L (h.dual hG) i n φ))
    (g := (-1 : k) ^ n • contractionDualEquiv D L G hG φ ∘ₗ contractionF L h i n)
    ((contractionGrading D L G).linearMap_ext fun ν y hy => ?_) x
  rw [contractionDualEquiv_contractionF_apply hL hζ h hG i n φ hy,
    laurentParameter_pow_modifiedDatum_symmetrizer_eq_one hL hone, one_zpow, mul_one,
    LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]

end Contraction

end TauCeti.QuantizedEnvelopingAlgebra
