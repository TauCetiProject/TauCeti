/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.Basic
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Basic
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule
import TauCeti.RingTheory.TensorProduct.CentralBaseChange.Cyclic

/-!
# Scalar extensions of the Weyl lattice

Let `A = ℤ[v, v⁻¹]` and let `V_A(λ) = U_A · v_λ` be the Weyl lattice in the highest-weight module
`V(λ)` (`weylLattice`) over a field `K` over `A`. For a commutative `A`-algebra `R`, the scalar
extension `R ⊗_A V_A(λ)` is a module over `R ⊗_A U_A` by `(r ⊗ x) (s ⊗ w) = r s ⊗ x w`
(`CentralBaseChange.module`). For a field `R` and `K` the field of fractions of `A`, this module is,
by definition, the Weyl module of the specialized quantum group.

Let `V_A(λ)_μ` be the weight pieces of `weylLatticeGrading`. When `v` is not a root of unity in `K`,
this file shows that `K_y` and the toral binomials act on the image of `R ⊗_A V_A(λ)_μ` by the
images in `R` of the scalars by which they act on `V_A(λ)_μ`, and that `Eᵢ^(r)` and `Fᵢ^(r)` map it
into the images for the weights `μ + r αᵢ` and `μ - r αᵢ`. For every `v`, it shows that `Eᵢ^(r)`
kills the highest vector `1 ⊗ v_λ` for `r > 0`, and that `Fᵢ^(n)` kills it for
`n > max(⟨λ, hᵢ⟩, 0)`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.baseChangeWeylLatticeBasisOfSubsingleton`: in rank one, with
  `⟨λ, hᵢ⟩ = n ≥ 0`, the basis `1 ⊗ Fᵢ^(j) v_λ`, `0 ≤ j ≤ n`, of `R ⊗_A V_A(λ)`, when `A → K` is
  injective.

## Main results

The following are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

* `one_tmul_k_smul_of_mem_baseChange_weylLatticeGrading_piece`,
  `one_tmul_toralBinomial_smul_of_mem_baseChange_weylLatticeGrading_piece` and
  `one_tmul_simpleToralBinomial_smul_of_mem_baseChange_weylLatticeGrading_piece`: `K_y`,
  `[K_y; c choose n]` and `[Kᵢ; 0 choose n]` act on the image of `R ⊗_A V_A(λ)_μ` by scalars, when
  `v` is not a root of unity.
* `one_tmul_quantumDividedPower_e_smul_mem_baseChange_weylLatticeGrading_piece` and
  `one_tmul_quantumDividedPower_f_smul_mem_baseChange_weylLatticeGrading_piece`: `Eᵢ^(r)` and
  `Fᵢ^(r)` shift the weight by `r αᵢ` and `-r αᵢ`, when `v` is not a root of unity.
* `one_tmul_quantumDividedPower_e_succ_smul_weylLatticeHighestVector_eq_zero` and
  `one_tmul_quantumDividedPower_f_smul_weylLatticeHighestVector_eq_zero`: `Eᵢ^(r)` kills `1 ⊗ v_λ`
  for `r > 0`, and `Fᵢ^(n)` kills it for `n > max(⟨λ, hᵢ⟩, 0)`.
* `eq_top_of_one_tmul_weylLatticeHighestVector_mem`: a submodule of `R ⊗_A V_A(λ)` which contains
  `1 ⊗ v_λ` is everything.
* `one_tmul_weylLatticeHighestVector_ne_zero`: `1 ⊗ v_λ ≠ 0` for `λ` dominant and `R` nontrivial,
  when `A → K` is injective.
* `baseChangeWeylLatticeBasisOfSubsingleton_mem_baseChange_weylLatticeGrading_piece`: the basis
  vector `1 ⊗ Fᵢ^(j) v_λ` has weight `λ - j αᵢ`.
* `finrank_baseChange_weylLattice_of_subsingleton`: in rank one, with `⟨λ, hᵢ⟩ = n ≥ 0`,
  `R ⊗_A V_A(λ)` has rank `n + 1` for `R` nontrivial, when `A → K` is injective.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113.
* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59.
-/

public section

open LaurentPolynomial Module
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}

attribute [local instance low] CentralBaseChange.module

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] {lam mu : X}

local notation "v" => laurentParameter K

/-! ### The generators of `U_A` on `R ⊗_A V_A(λ)`, for a commutative `A`-algebra `R` -/

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

section WeightLaws

variable [DecidableEq X] {m : R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam}

/-- The highest vector `1 ⊗ v_λ` lies in the image of `R ⊗ V_A(λ)_λ`. -/
theorem one_tmul_weylLatticeHighestVector_mem_baseChange_weylLatticeGrading_piece
    (hv : IsGenericQuantumParameter v) :
    (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K lam ∈
      ((weylLatticeGrading D lam hv).piece lam).baseChange R :=
  Submodule.tmul_mem_baseChange_of_mem _
    (weylLatticeHighestVector_mem_weylLatticeGrading_piece hv)

/-- `K_y` acts on `R ⊗ V_A(λ)_μ` by the image of `v^⟨μ, y⟩`. -/
theorem one_tmul_k_smul_of_mem_baseChange_weylLatticeGrading_piece
    {hv : IsGenericQuantumParameter v}
    (hm : m ∈ ((weylLatticeGrading D lam hv).piece mu).baseChange R) (y : Y) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨k D v y, k_mem_integralForm y⟩ : integralForm D K)) • m =
      algebraMap ℤ[T;T⁻¹] R (T (D.pairing mu y)) • m := by
  rw [CentralBaseChange.one_tmul_smul]
  exact Submodule.baseChange_apply_eq_smul _
    (fun _ hw => k_smul_of_mem_weylLatticeGrading_piece hw y) hm

/-- `[K_y; c choose n]` acts on `R ⊗ V_A(λ)_μ` by the image of `[⟨μ, y⟩ + c choose n]_v`. -/
theorem one_tmul_toralBinomial_smul_of_mem_baseChange_weylLatticeGrading_piece
    {hv : IsGenericQuantumParameter v}
    (hm : m ∈ ((weylLatticeGrading D lam hv).piece mu).baseChange R) (y : Y) (c : ℤ) (n : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, toralBinomial_mem_integralForm (D := D) (K := K) y c n⟩ :
      integralForm D K)) • m =
      algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial (D.pairing mu y + c) n) • m := by
  rw [CentralBaseChange.one_tmul_smul]
  exact Submodule.baseChange_apply_eq_smul _
    (fun _ hw => toralBinomial_smul_of_mem_weylLatticeGrading_piece hw y c n) hm

/-- `[Kᵢ; 0 choose n]` acts on `R ⊗ V_A(λ)_μ` by the image of `[⟨μ, hᵢ⟩ choose n]_(vᵢ)`. -/
theorem one_tmul_simpleToralBinomial_smul_of_mem_baseChange_weylLatticeGrading_piece
    {hv : IsGenericQuantumParameter v}
    (hm : m ∈ ((weylLatticeGrading D lam hv).piece mu).baseChange R) (i : ι) (n : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, simpleToralBinomial_mem_integralForm (D := D) (K := K) i n⟩ :
      integralForm D K)) • m =
      algebraMap ℤ[T;T⁻¹] R
        (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (D.symmetrizer i : ℤ))
        (signedLaurentQuantumBinomial (D.pairing mu (D.coroot i)) n)) • m := by
  rw [CentralBaseChange.one_tmul_smul]
  exact Submodule.baseChange_apply_eq_smul _
    (fun _ hw => simpleToralBinomial_smul_of_mem_weylLatticeGrading_piece hw i n) hm

/-- `Eᵢ^(r)` maps `R ⊗ V_A(λ)_μ` into `R ⊗ V_A(λ)_(μ + r αᵢ)`. -/
theorem one_tmul_quantumDividedPower_e_smul_mem_baseChange_weylLatticeGrading_piece
    {hv : IsGenericQuantumParameter v}
    (hm : m ∈ ((weylLatticeGrading D lam hv).piece mu).baseChange R) (i : ι) (r : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i r⟩ :
      integralForm D K)) • m ∈
      ((weylLatticeGrading D lam hv).piece (mu + r • D.root i)).baseChange R := by
  rw [CentralBaseChange.one_tmul_smul]
  exact Submodule.baseChange_apply_mem_baseChange
    (fun _ hw => quantumDividedPower_e_smul_mem_weylLatticeGrading_piece hw i r) hm

/-- `Fᵢ^(r)` maps `R ⊗ V_A(λ)_μ` into `R ⊗ V_A(λ)_(μ - r αᵢ)`. -/
theorem one_tmul_quantumDividedPower_f_smul_mem_baseChange_weylLatticeGrading_piece
    {hv : IsGenericQuantumParameter v}
    (hm : m ∈ ((weylLatticeGrading D lam hv).piece mu).baseChange R) (i : ι) (r : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i r⟩ :
      integralForm D K)) • m ∈
      ((weylLatticeGrading D lam hv).piece (mu - r • D.root i)).baseChange R := by
  rw [CentralBaseChange.one_tmul_smul]
  exact Submodule.baseChange_apply_mem_baseChange
    (fun _ hw => quantumDividedPower_f_smul_mem_weylLatticeGrading_piece hw i r) hm

end WeightLaws

variable {R} in
/-- **`1 ⊗ v_λ` generates `R ⊗_A V_A(λ)`**: a submodule which contains it is everything. -/
theorem eq_top_of_one_tmul_weylLatticeHighestVector_mem
    {S : Submodule (R ⊗[ℤ[T;T⁻¹]] integralForm D K) (R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam)}
    (h : (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K lam ∈ S) : S = ⊤ := by
  refine S.eq_top_iff'.mpr fun w => ?_
  obtain ⟨u, rfl⟩ := CentralBaseChange.exists_smul_one_tmul_eq (S := R)
    ((Submodule.span_singleton_eq_top_iff _ _).mp span_weylLatticeHighestVector) w
  exact S.smul_mem u h

/-- `Eᵢ^(r) (1 ⊗ v_λ) = 0` in `R ⊗_A V_A(λ)` for `r > 0`. -/
theorem one_tmul_quantumDividedPower_e_succ_smul_weylLatticeHighestVector_eq_zero (i : ι) (r : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i (r + 1)⟩ :
      integralForm D K)) • ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K lam) = 0 := by
  rw [CentralBaseChange.tmul_smul_tmul,
    quantumDividedPower_e_succ_smul_weylLatticeHighestVector_eq_zero, TensorProduct.tmul_zero]

/-- `Fᵢ^(n) (1 ⊗ v_λ) = 0` in `R ⊗_A V_A(λ)` for `n > max(⟨λ, hᵢ⟩, 0)`. -/
theorem one_tmul_quantumDividedPower_f_smul_weylLatticeHighestVector_eq_zero {i : ι} {n : ℕ}
    (hn : (D.coweight lam i).toNat < n) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i n⟩ :
      integralForm D K)) • ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K lam) = 0 := by
  rw [CentralBaseChange.tmul_smul_tmul,
    quantumDividedPower_f_smul_weylLatticeHighestVector_eq_zero hn, TensorProduct.tmul_zero]

/-! ### The highest vector and rank one, when `A → K` is injective -/

section Faithful

variable [FaithfulSMul ℤ[T;T⁻¹] K]

/-- **`1 ⊗ v_λ ≠ 0` in `R ⊗_A V_A(λ)`** for `λ` dominant and every nontrivial commutative
`A`-algebra `R`, when `A → K` is injective. -/
theorem one_tmul_weylLatticeHighestVector_ne_zero [Nontrivial R] (hlam : D.IsDominant lam) :
    (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K lam ≠ 0 := by
  classical
  intro h
  -- The coordinate of `v_λ` is an `A`-linear functional on `V_A(λ)` with value `1` at `v_λ`.
  have h1 := congrArg (TensorProduct.rid ℤ[T;T⁻¹] R ∘
    (weylLatticeHighestCoordinate D K hlam).baseChange R) h
  simp only [Function.comp_apply, LinearMap.baseChange_tmul,
    weylLatticeHighestCoordinate_weylLatticeHighestVector, TensorProduct.rid_tmul, one_smul,
    map_zero] at h1
  exact one_ne_zero h1

/-- **Rank one**: with one simple root `i` and `⟨λ, hᵢ⟩ = n ≥ 0`, `R ⊗_A V_A(λ)` is free over every
commutative `A`-algebra `R`, with basis `1 ⊗ Fᵢ^(j) v_λ`, `0 ≤ j ≤ n`, when `A → K` is injective. -/
noncomputable def baseChangeWeylLatticeBasisOfSubsingleton [Subsingleton ι] (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) :
    Basis (Fin (n + 1)) R (R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) :=
  Algebra.TensorProduct.basis R (weylLatticeModuleBasisOfSubsingleton i hn)

/-- The basis of `R ⊗_A V_A(λ)` is the image of the basis `weylLatticeModuleBasisOfSubsingleton` of
`V_A(λ)`. -/
theorem baseChangeWeylLatticeBasisOfSubsingleton_eq_one_tmul [Subsingleton ι] (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) (j : Fin (n + 1)) :
    baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeModuleBasisOfSubsingleton i hn j := by
  rw [baseChangeWeylLatticeBasisOfSubsingleton, Algebra.TensorProduct.basis_apply]

@[simp]
theorem baseChangeWeylLatticeBasisOfSubsingleton_apply [Subsingleton ι] (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) (j : Fin (n + 1)) :
    baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      (1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
        ((⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i j⟩ : integralForm D K) •
          weylLatticeHighestVector D K lam) := by
  rw [baseChangeWeylLatticeBasisOfSubsingleton_eq_one_tmul]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_weylLatticeModuleBasisOfSubsingleton_apply, Submodule.coe_smul,
    coe_weylLatticeHighestVector, Subalgebra.smul_def]

/-- The first vector of the basis of `R ⊗_A V_A(λ)` is `1 ⊗ v_λ`. -/
theorem baseChangeWeylLatticeBasisOfSubsingleton_zero [Subsingleton ι] (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) :
    baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn 0 =
      (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K lam := by
  rw [baseChangeWeylLatticeBasisOfSubsingleton_eq_one_tmul]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_weylLatticeModuleBasisOfSubsingleton_apply, Fin.val_zero, quantumDividedPower_zero,
    one_smul, coe_weylLatticeHighestVector]

/-- The basis vector `1 ⊗ Fᵢ^(j) v_λ` lies in the image of `R ⊗ V_A(λ)_(λ - j αᵢ)`. -/
theorem baseChangeWeylLatticeBasisOfSubsingleton_mem_baseChange_weylLatticeGrading_piece
    [Subsingleton ι] [DecidableEq X] (hv : IsGenericQuantumParameter v) (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) (j : Fin (n + 1)) :
    baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j ∈
      ((weylLatticeGrading D lam hv).piece (lam - (j : ℕ) • D.root i)).baseChange R := by
  rw [baseChangeWeylLatticeBasisOfSubsingleton_apply]
  exact Submodule.tmul_mem_baseChange_of_mem _
    (quantumDividedPower_f_smul_mem_weylLatticeGrading_piece
      (weylLatticeHighestVector_mem_weylLatticeGrading_piece hv) i j)

/-- **Rank one**: with one simple root `i` and `⟨λ, hᵢ⟩ = n ≥ 0`, `R ⊗_A V_A(λ)` has rank `n + 1`
over every nontrivial commutative `A`-algebra `R`, when `A → K` is injective. -/
theorem finrank_baseChange_weylLattice_of_subsingleton [Subsingleton ι] [Nontrivial R] (i : ι)
    {n : ℕ} (hn : D.coweight lam i = n) :
    finrank R (R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) = n + 1 := by
  rw [finrank_eq_card_basis (baseChangeWeylLatticeBasisOfSubsingleton R i hn), Fintype.card_fin]

end Faithful

end TauCeti.QuantizedEnvelopingAlgebra
