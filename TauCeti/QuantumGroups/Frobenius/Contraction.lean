/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Contraction.Basic
public import TauCeti.QuantumGroups.Frobenius.ModifiedDatum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Graded
import TauCeti.QuantumGroups.Frobenius.SerreRelation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.DividedPowerCommutation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.DividedPower
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Lucas
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial
import TauCeti.RingTheory.DividedPowers.Sequence

/-!
# The Frobenius contraction of a type-1 module

Let `ζ²` have order `L ≥ 1`, and let `M` be a type-1 module. Its contraction `M*` is the sum of the
weight spaces `M_ν` with `ν` in the modified weight lattice `X*`. The operators `Eᵢ^(ℓᵢ n)` and
`Fᵢ^(ℓᵢ n)` preserve it, and satisfy there the relations between the divided powers `Eᵢ^(n)` and
`Fᵢ^(n)` of the modified datum `D*`, at the parameters `ζᵢ* = ζ^(dᵢ ℓᵢ²) = ±1`.

The sum over `X*` can be larger than the sum over `L X`. Two examples for `L = 3` of weights in `X*`
that are not in `3 X`: the determinant of `GL₂`, and `α₁ + 2α₂` in the adjoint root datum of type
`A₂`. The two sums agree if `L` is prime to the symmetrizers and the root datum is simply connected
and semisimple.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.contraction`,
  `TauCeti.QuantizedEnvelopingAlgebra.contractionGrading`: the contraction and its grading by `X*`.
* `TauCeti.QuantizedEnvelopingAlgebra.contractionE`,
  `TauCeti.QuantizedEnvelopingAlgebra.contractionF`: the operators `Eᵢ^(ℓᵢ n)` and `Fᵢ^(ℓᵢ n)` on
  it.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.factorial_nsmul_contractionE`,
  `TauCeti.QuantizedEnvelopingAlgebra.factorial_nsmul_contractionF`: `n! Eᵢ^(ℓᵢ n) = (Eᵢ^(ℓᵢ))ⁿ` on
  the contraction if `ζᵢ* = 1`, and the same for `Fᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.contractionE_contractionF_apply`: the relation between
  `Eᵢ^(ℓᵢ a)` and `Fᵢ^(ℓᵢ b)`.
* `TauCeti.QuantizedEnvelopingAlgebra.sum_contractionE_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.sum_contractionF_eq_zero`: the Serre relations.
* `TauCeti.QuantizedEnvelopingAlgebra.contraction_eq_iSup_nsmul`: the case `X* = L X`.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.toralBinomial_mul_smul`: the divided
  Cartan operator `[K_y; 0 choose L n]` on a weight `μ` with `L ∣ ⟨μ, y⟩`.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.simpleToralBinomial_mul_smul`: those of
  the simple coroots on all of `X*`, as for the modified datum.

## References

* M. Gros, M. Kaneda, *Un scindage du morphisme de Frobenius quantique*, arXiv:1302.2437v2, §6,
  Proposition 6.4, for the contraction of a module that is the sum of its weight spaces.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 35, for the modified datum and the quantum Frobenius map.
-/

public section

open LaurentPolynomial Finset
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] {L : ℕ}

/-! ### Coefficients -/

omit [DecidableEq ι] in
/-- `[ℓᵢ c choose ℓᵢ s]` at `ζᵢ` is `[c choose s]` at `ζᵢ*`. -/
theorem laurentEval_signedLaurentQuantumBinomial_mul_frobeniusOrder (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (i : ι) (c : ℤ) (s : ℕ) :
    laurentEval (R := ℤ) (laurentParameterUnit k ^ D.symmetrizer i)
        (signedLaurentQuantumBinomial (D.frobeniusOrder L i * c) (D.frobeniusOrder L i * s)) =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ (D.modifiedDatum L hL).symmetrizer i)
        (signedLaurentQuantumBinomial c s) := by
  rw [laurentEval_signedLaurentQuantumBinomial_mul_mul (D.frobeniusOrder_pos hL i)
    (by simpa using isPrimitiveRoot_laurentParameter_pow_symmetrizer_sq (D := D) hζ i), ← pow_mul,
    D.modifiedDatum_symmetrizer, mul_comm (D.symmetrizer i)]

omit [DecidableEq ι] in
/-- For natural `n`, `[ℓᵢ n choose ℓᵢ r]` at `ζᵢ` is `[n choose r]` at `ζᵢ*`. -/
private theorem algebraMap_laurentQuantumBinomialAt_mul_frobeniusOrder (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (i : ι) (n r : ℕ) :
    algebraMap ℤ[T;T⁻¹] k
        (laurentQuantumBinomialAt D i (D.frobeniusOrder L i * n) (D.frobeniusOrder L i * r)) =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ (D.modifiedDatum L hL).symmetrizer i)
        (laurentQuantumBinomial n r) := by
  have h := laurentEval_signedLaurentQuantumBinomial_mul_frobeniusOrder (D := D) hL hζ i n r
  rw [← Nat.cast_mul, signedLaurentQuantumBinomial_natCast, signedLaurentQuantumBinomial_natCast]
    at h
  rw [← h, algebraMap_laurentQuantumBinomialAt, laurentEval_laurentQuantumBinomial,
    Units.val_pow_eq_pow_val, val_laurentParameterUnit]

section Module

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]

omit [DecidableEq ι] in
private theorem coe_add_smul_modifiedRoot (ν : D.modifiedWeightLattice L) (i : ι) (n : ℕ) :
    ((ν + n • D.modifiedRoot L i : D.modifiedWeightLattice L) : X) =
      ν + (D.frobeniusOrder L i * n) • D.root i := by
  rw [Submodule.coe_add, Submodule.coe_smul_of_tower, D.coe_modifiedRoot, smul_smul, mul_comm]

omit [DecidableEq ι] in
private theorem coe_sub_smul_modifiedRoot (ν : D.modifiedWeightLattice L) (i : ι) (n : ℕ) :
    ((ν - n • D.modifiedRoot L i : D.modifiedWeightLattice L) : X) =
      ν - (D.frobeniusOrder L i * n) • D.root i := by
  rw [Submodule.coe_sub, Submodule.coe_smul_of_tower, D.coe_modifiedRoot, smul_smul, mul_comm]

omit [DecidableEq ι] in
/-- `⟨ν, hᵢ⟩ = ℓᵢ ⟨ν, hᵢ*⟩` for `ν ∈ X*`. -/
private theorem pairing_coroot_eq_frobeniusOrder_mul (hL : 0 < L) (ν : D.modifiedWeightLattice L)
    (i : ι) : D.pairing (ν : X) (D.coroot i) = D.frobeniusOrder L i *
      (D.modifiedDatum L hL).pairing ν ((D.modifiedDatum L hL).coroot i) := by
  rw [D.modifiedDatum_pairing, D.modifiedDatum_coroot, Module.Dual.eval_apply,
    D.modifiedCoroot_apply,
    Int.mul_ediv_cancel' ((D.mem_modifiedWeightLattice_iff L (ν : X)).1 ν.property i)]

/-! ### The commutation relation -/

/-- On a weight in `X*` the relation between `Eᵢ^(ℓᵢ a)` and `Fᵢ^(ℓᵢ b)` is that of the modified
datum. The other terms of Lusztig's formula have coefficient `0`. -/
theorem SatisfiesWeightLaws.dividedE_mul_smul_dividedF_mul_smul {w : X → Submodule k M} (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M w)
    {ν : D.modifiedWeightLattice L} {x : M} (hx : x ∈ w ν) (i : ι) (a b : ℕ) :
    specializedDividedE D k i (D.frobeniusOrder L i * a) •
        specializedDividedF D k i (D.frobeniusOrder L i * b) • x =
      ∑ t ∈ range (min a b + 1),
        laurentEval (R := ℤ) (laurentParameterUnit k ^ (D.modifiedDatum L hL).symmetrizer i)
          (signedLaurentQuantumBinomial ((D.modifiedDatum L hL).pairing ν
            ((D.modifiedDatum L hL).coroot i) + a - b) t) •
          specializedDividedF D k i (D.frobeniusOrder L i * (b - t)) •
            specializedDividedE D k i (D.frobeniusOrder L i * (a - t)) • x := by
  have hl := D.frobeniusOrder_pos hL i
  have hc : D.pairing (ν : X) (D.coroot i) + ((D.frobeniusOrder L i * a : ℕ) : ℤ) -
      ((D.frobeniusOrder L i * b : ℕ) : ℤ) = D.frobeniusOrder L i *
        ((D.modifiedDatum L hL).pairing ν ((D.modifiedDatum L hL).coroot i) + a - b) := by
    rw [pairing_coroot_eq_frobeniusOrder_mul hL]
    push_cast
    ring
  rw [h.dividedE_smul_dividedF_smul hx, hc]
  symm
  refine sum_of_injOn (fun t => D.frobeniusOrder L i * t)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hl h) (fun t ht => ?_) (fun t ht ht' => ?_)
    (fun t _ => ?_)
  · rw [mem_coe, mem_range, Nat.lt_succ_iff, le_min_iff] at ht ⊢
    exact ⟨Nat.mul_le_mul_left _ ht.1, Nat.mul_le_mul_left _ ht.2⟩
  · have hdvd : ¬ D.frobeniusOrder L i ∣ t := by
      rintro ⟨s, rfl⟩
      refine ht' ⟨s, ?_, rfl⟩
      rw [mem_range, Nat.lt_succ_iff, le_min_iff] at ht
      rw [mem_coe, mem_range, Nat.lt_succ_iff, le_min_iff]
      exact ⟨Nat.le_of_mul_le_mul_left ht.1 hl, Nat.le_of_mul_le_mul_left ht.2 hl⟩
    rw [laurentEval_signedLaurentQuantumBinomial_eq_zero_of_dvd_of_not_dvd
      (by simpa using isPrimitiveRoot_laurentParameter_pow_symmetrizer_sq (D := D) hζ i)
      (dvd_mul_right _ _) hdvd, zero_smul]
  · rw [laurentEval_signedLaurentQuantumBinomial_mul_frobeniusOrder hL hζ, Nat.mul_sub,
      Nat.mul_sub]

/-! ### The divided Cartan operators -/

/-- **The divided Cartan operators** on a weight `μ` with `⟨μ, y⟩ = L c`, for `ζ²` of order `L ≥ 1`:
`[K_y; 0 choose L n]` acts by `[c choose n]` at `ζ^(L²) = ±1`. For `μ ∈ X*` and a simple coroot `y`
see `SatisfiesWeightLaws.simpleToralBinomial_mul_smul`. -/
theorem SatisfiesWeightLaws.toralBinomial_mul_smul {w : X → Submodule k M} (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M w) {μ : X}
    {x : M} (hx : x ∈ w μ) {y : Y} {c : ℤ} (hc : D.pairing μ y = L * c) (n : ℕ) :
    specializedToralBinomial D k y 0 (L * n) • x =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ L ^ 2)
        (signedLaurentQuantumBinomial c n) • x := by
  rw [h.toralBinomial_smul hx, add_zero, hc, algebraMap_eq_laurentEval_laurentParameter,
    laurentEval_signedLaurentQuantumBinomial_mul_mul hL (by simpa using hζ)]

/-- On a weight space `M_(Lκ)`, for `ζ²` of order `L ≥ 1` and `ζ^(L²) = 1`, the operator
`[K_y; 0 choose L n]` acts by the integer `binom(⟨κ, y⟩, n)`. -/
theorem SatisfiesWeightLaws.toralBinomial_mul_smul_of_pow_eq_one {w : X → Submodule k M}
    (hL : 0 < L) (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    (hone : laurentParameter k ^ L ^ 2 = 1) (h : SatisfiesWeightLaws D M w) {κ : X} {x : M}
    (hx : x ∈ w (L • κ)) (y : Y) (n : ℕ) :
    specializedToralBinomial D k y 0 (L * n) • x =
      ((Ring.choose (D.pairing κ y) n : ℤ) : k) • x := by
  have h1 : laurentParameterUnit k ^ L ^ 2 = 1 := Units.ext (by simpa using hone)
  rw [h.toralBinomial_mul_smul hL hζ hx (c := D.pairing κ y)
    (by rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]), h1,
    laurentEval_one_signedLaurentQuantumBinomial]

/-- **The divided Cartan operators of the simple coroots** on a weight `ν ∈ X*`:
`[Kᵢ; 0 choose ℓᵢ n]`, in the parameter `ζᵢ`, acts by `[⟨ν, hᵢ*⟩ choose n]` at `ζᵢ*`, as
`[Kᵢ; 0 choose n]` does for the modified datum. -/
theorem SatisfiesWeightLaws.simpleToralBinomial_mul_smul {w : X → Submodule k M} (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (h : SatisfiesWeightLaws D M w)
    {ν : D.modifiedWeightLattice L} {x : M} (hx : x ∈ w ν) (i : ι) (n : ℕ) :
    specializedSimpleToralBinomial D k i (D.frobeniusOrder L i * n) • x =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ (D.modifiedDatum L hL).symmetrizer i)
        (signedLaurentQuantumBinomial ((D.modifiedDatum L hL).pairing ν
          ((D.modifiedDatum L hL).coroot i)) n) • x := by
  rw [h.simpleToralBinomial_smul hx, pairing_coroot_eq_frobeniusOrder_mul hL,
    laurentEval_signedLaurentQuantumBinomial_mul_frobeniusOrder hL hζ]

/-! ### The contraction -/

variable [DecidableEq X] {G : InternalGrading k M X}

variable (D L G) in
/-- The Frobenius contraction of a graded module: the sum of the weight spaces `M_ν` with `ν` in the
modified weight lattice. -/
abbrev contraction : Submodule k M :=
  G.contractSubmodule (Subtype.val : D.modifiedWeightLattice L → X)

omit [DecidableEq ι] [Algebra ℤ[T;T⁻¹] k] in
/-- If `X* = L X`, the contraction is the sum of the weight spaces `M_(Lκ)`, `κ ∈ X`. The hypothesis
holds under the conditions of `CartanDatum.Nondivisible.mem_modifiedWeightLattice_iff_exists_nsmul`,
that is, if `L` is prime to the symmetrizers and every family of integers is `(⟨λ, hᵢ⟩)ᵢ` for
exactly one weight `λ`. -/
theorem contraction_eq_iSup_nsmul (hX : ∀ ν ∈ D.modifiedWeightLattice L, ∃ κ : X, L • κ = ν) :
    contraction D L G = ⨆ κ : X, G.piece (L • κ) := by
  rw [contraction, InternalGrading.contractSubmodule_eq_iSup]
  refine le_antisymm (iSup_le fun ν => ?_) (iSup_le fun κ => ?_)
  · obtain ⟨κ, hκ⟩ := hX ν ν.property
    exact hκ ▸ le_iSup (fun κ : X => G.piece (L • κ)) κ
  · exact le_iSup (fun ν : D.modifiedWeightLattice L => G.piece (ν : X))
      ⟨L • κ, D.nsmul_mem_modifiedWeightLattice L κ⟩

variable (D L G) in
/-- The grading of the contraction by the modified weight lattice. -/
noncomputable abbrev contractionGrading :
    InternalGrading k (contraction D L G) (D.modifiedWeightLattice L) :=
  G.contract Subtype.val_injective

variable (L) in
/-- The operator `Eᵢ^(ℓᵢ n)` on the contraction. -/
noncomputable def contractionE (h : SatisfiesWeightLaws D M G.piece) (i : ι) (n : ℕ) :
    Module.End k (contraction D L G) :=
  LinearMap.contractMap
    (Algebra.lsmul k k M (specializedDividedE D k i (D.frobeniusOrder L i * n))) fun ν x hx =>
      G.piece_le_contractSubmodule _ (ν + n • D.modifiedRoot L i) (by
        rw [coe_add_smul_modifiedRoot]
        exact h.dividedE_smul_mem hx i _)

variable (L) in
/-- The operator `Fᵢ^(ℓᵢ n)` on the contraction. -/
noncomputable def contractionF (h : SatisfiesWeightLaws D M G.piece) (i : ι) (n : ℕ) :
    Module.End k (contraction D L G) :=
  LinearMap.contractMap
    (Algebra.lsmul k k M (specializedDividedF D k i (D.frobeniusOrder L i * n))) fun ν x hx =>
      G.piece_le_contractSubmodule _ (ν - n • D.modifiedRoot L i) (by
        rw [coe_sub_smul_modifiedRoot]
        exact h.dividedF_smul_mem hx i _)

variable (h : SatisfiesWeightLaws D M G.piece)

@[simp]
theorem coe_contractionE_apply (i : ι) (n : ℕ) (x : contraction D L G) :
    (contractionE L h i n x : M) = specializedDividedE D k i (D.frobeniusOrder L i * n) • (x : M) :=
  LinearMap.coe_contractMap _ _ _

@[simp]
theorem coe_contractionF_apply (i : ι) (n : ℕ) (x : contraction D L G) :
    (contractionF L h i n x : M) = specializedDividedF D k i (D.frobeniusOrder L i * n) • (x : M) :=
  LinearMap.coe_contractMap _ _ _

/-- `Eᵢ^(ℓᵢ n)` adds `n αᵢ*` to the weight. -/
theorem contractionE_mem_piece (i : ι) (n : ℕ) {ν : D.modifiedWeightLattice L}
    {x : contraction D L G} (hx : x ∈ (contractionGrading D L G).piece ν) :
    contractionE L h i n x ∈ (contractionGrading D L G).piece (ν + n • D.modifiedRoot L i) := by
  rw [InternalGrading.mem_contract_piece] at hx ⊢
  rw [coe_add_smul_modifiedRoot, coe_contractionE_apply]
  exact h.dividedE_smul_mem hx i _

/-- `Fᵢ^(ℓᵢ n)` subtracts `n αᵢ*` from the weight. -/
theorem contractionF_mem_piece (i : ι) (n : ℕ) {ν : D.modifiedWeightLattice L}
    {x : contraction D L G} (hx : x ∈ (contractionGrading D L G).piece ν) :
    contractionF L h i n x ∈ (contractionGrading D L G).piece (ν - n • D.modifiedRoot L i) := by
  rw [InternalGrading.mem_contract_piece] at hx ⊢
  rw [coe_sub_smul_modifiedRoot, coe_contractionF_apply]
  exact h.dividedF_smul_mem hx i _

@[simp]
theorem contractionE_zero (i : ι) : contractionE L h i 0 = 1 :=
  LinearMap.ext fun x => Subtype.ext (by simp)

@[simp]
theorem contractionF_zero (i : ι) : contractionF L h i 0 = 1 :=
  LinearMap.ext fun x => Subtype.ext (by simp)

/-- `Eᵢ^(ℓᵢ a) Eᵢ^(ℓᵢ b) = [a + b choose a] Eᵢ^(ℓᵢ (a + b))`, with the binomial at `ζᵢ*`. -/
theorem contractionE_mul_contractionE (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (i : ι) (a b : ℕ) :
    contractionE L h i a * contractionE L h i b =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ (D.modifiedDatum L hL).symmetrizer i)
        (laurentQuantumBinomial (a + b) a) • contractionE L h i (a + b) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [mul_apply_eq_comp, LinearMap.smul_apply, Submodule.coe_smul, coe_contractionE_apply,
    coe_contractionE_apply, coe_contractionE_apply, ← mul_smul,
    specializedDividedE_mul_specializedDividedE, smul_assoc, ← Nat.mul_add,
    algebraMap_laurentQuantumBinomialAt_mul_frobeniusOrder hL hζ]

/-- `Fᵢ^(ℓᵢ a) Fᵢ^(ℓᵢ b) = [a + b choose a] Fᵢ^(ℓᵢ (a + b))`, with the binomial at `ζᵢ*`. -/
theorem contractionF_mul_contractionF (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) (i : ι) (a b : ℕ) :
    contractionF L h i a * contractionF L h i b =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ (D.modifiedDatum L hL).symmetrizer i)
        (laurentQuantumBinomial (a + b) a) • contractionF L h i (a + b) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [mul_apply_eq_comp, LinearMap.smul_apply, Submodule.coe_smul, coe_contractionF_apply,
    coe_contractionF_apply, coe_contractionF_apply, ← mul_smul,
    specializedDividedF_mul_specializedDividedF, smul_assoc, ← Nat.mul_add,
    algebraMap_laurentQuantumBinomialAt_mul_frobeniusOrder hL hζ]

omit [DecidableEq ι] [DecidableEq X] in
/-- `[n + 1 choose n]` at `ζᵢ* = 1` is `n + 1`. -/
private theorem laurentEval_laurentQuantumBinomial_succ_self {hL : 0 < L} {i : ι}
    (hone : laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i = 1) (n : ℕ) :
    laurentEval (R := ℤ) (laurentParameterUnit k ^ (D.modifiedDatum L hL).symmetrizer i)
      (laurentQuantumBinomial (n + 1) n) = ((n + 1 : ℕ) : k) := by
  have h1 : laurentParameterUnit k ^ (D.modifiedDatum L hL).symmetrizer i = 1 :=
    Units.ext (by simpa using hone)
  rw [h1, laurentEval_one_laurentQuantumBinomial, Nat.choose_succ_self_right]

/-- If `ζ²` has order `L ≥ 1` and `ζᵢ* = 1`, then `n! Eᵢ^(ℓᵢ n) = (Eᵢ^(ℓᵢ))ⁿ` on the contraction. -/
theorem factorial_nsmul_contractionE (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) {i : ι}
    (hone : laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i = 1) (n : ℕ) :
    n.factorial • contractionE L h i n = contractionE L h i 1 ^ n :=
  factorial_nsmul_eq_pow (contractionE_zero h i) (fun n => by
    rw [contractionE_mul_contractionE h hL hζ, laurentEval_laurentQuantumBinomial_succ_self hone,
      Nat.cast_smul_eq_nsmul]) n

/-- If `ζ²` has order `L ≥ 1` and `ζᵢ* = 1`, then `n! Fᵢ^(ℓᵢ n) = (Fᵢ^(ℓᵢ))ⁿ` on the contraction. -/
theorem factorial_nsmul_contractionF (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) {i : ι}
    (hone : laurentParameter k ^ (D.modifiedDatum L hL).symmetrizer i = 1) (n : ℕ) :
    n.factorial • contractionF L h i n = contractionF L h i 1 ^ n :=
  factorial_nsmul_eq_pow (contractionF_zero h i) (fun n => by
    rw [contractionF_mul_contractionF h hL hζ, laurentEval_laurentQuantumBinomial_succ_self hone,
      Nat.cast_smul_eq_nsmul]) n

/-- The operators `Eᵢ^(ℓᵢ a)` and `Fⱼ^(ℓⱼ b)` commute for `i ≠ j`. -/
theorem commute_contractionE_contractionF {i j : ι} (hij : i ≠ j) (a b : ℕ) :
    Commute (contractionE L h i a) (contractionF L h j b) :=
  LinearMap.ext fun x => Subtype.ext (by
    simp only [mul_apply_eq_comp, coe_contractionE_apply, coe_contractionF_apply]
    rw [← mul_smul, (commute_specializedDividedE_specializedDividedF hij _ _).eq, mul_smul])

/-- **The relation between `Eᵢ^(ℓᵢ a)` and `Fᵢ^(ℓᵢ b)`** on the contraction, on weight `ν`: it is
the one for the modified datum at `ζᵢ*`. -/
theorem contractionE_contractionF_apply (hL : 0 < L)
    (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L) {ν : D.modifiedWeightLattice L}
    {x : contraction D L G} (hx : x ∈ (contractionGrading D L G).piece ν) (i : ι) (a b : ℕ) :
    contractionE L h i a (contractionF L h i b x) = ∑ t ∈ range (min a b + 1),
      laurentEval (R := ℤ) (laurentParameterUnit k ^ (D.modifiedDatum L hL).symmetrizer i)
        (signedLaurentQuantumBinomial ((D.modifiedDatum L hL).pairing ν
          ((D.modifiedDatum L hL).coroot i) + a - b) t) •
        contractionF L h i (b - t) (contractionE L h i (a - t) x) :=
  Subtype.ext (by
    simpa using h.dividedE_mul_smul_dividedF_mul_smul hL hζ
      ((G.mem_contract_piece Subtype.val_injective).1 hx) i a b)

/-- **The Serre relations of the modified datum** for the `Eᵢ^(ℓᵢ n)` on the contraction. -/
theorem sum_contractionE_eq_zero (hL : 0 < L) (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    {i j : ι} (hij : i ≠ j) :
    ∑ s ∈ range ((D.modifiedDatum L hL).serreLength i j + 1), (-1 : k) ^ s •
      (contractionE L h i ((D.modifiedDatum L hL).serreLength i j - s) * contractionE L h j 1 *
        contractionE L h i s) = 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  have h1 := (congrArg (· • (x : M))
    (sum_specializedDividedE_frobeniusOrder_eq_zero (D := D) (k := k) hL hζ hij)).trans
    (zero_smul (IntegralFormBaseChange D k) (x : M))
  simpa [sum_smul, mul_smul, smul_assoc] using h1

/-- **The Serre relations of the modified datum** for the `Fᵢ^(ℓᵢ n)` on the contraction. -/
theorem sum_contractionF_eq_zero (hL : 0 < L) (hζ : IsPrimitiveRoot (laurentParameter k ^ 2) L)
    {i j : ι} (hij : i ≠ j) :
    ∑ s ∈ range ((D.modifiedDatum L hL).serreLength i j + 1), (-1 : k) ^ s •
      (contractionF L h i ((D.modifiedDatum L hL).serreLength i j - s) * contractionF L h j 1 *
        contractionF L h i s) = 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  have h1 := (congrArg (· • (x : M))
    (sum_specializedDividedF_frobeniusOrder_eq_zero (D := D) (k := k) hL hζ hij)).trans
    (zero_smul (IntegralFormBaseChange D k) (x : M))
  simpa [sum_smul, mul_smul, smul_assoc] using h1

end Module

end TauCeti.QuantizedEnvelopingAlgebra
