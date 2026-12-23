/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.BaseChange
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Expand
public import TauCeti.Algebra.Module.GradedModule.BaseChange
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IntegralForm

/-!
# Scalar extensions of the Weyl lattice

Let `A = ℤ[v, v⁻¹]` and let `V_A(λ) = U_A · v_λ` be the Weyl lattice in the highest-weight module
`V(λ)` (`weylLattice`) over a field `K` over `A`. When `v` is not a root of unity in `K`, this file
computes the action of the generators of `U_A` on the weight pieces `V_A(λ)_μ` of
`weylLatticeGrading`. For a commutative `A`-algebra `R`, the scalar extension `R ⊗_A V_A(λ)` is a
module over `R ⊗_A U_A` by `(r ⊗ x) (s ⊗ w) = r s ⊗ x w` (`CentralBaseChange.module`), and the same
formulas hold on the images of the `R ⊗_A V_A(λ)_μ` and on the highest vector `1 ⊗ v_λ`. For a field
`R` and `K` the field of fractions of `A`, this module is the Weyl module of the specialized quantum
group.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeHighestVector`: the highest vector `v_λ` as an
  element of `V_A(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.baseChangeWeylLatticeBasisOfSubsingleton`: in rank one, with
  `⟨λ, hᵢ⟩ = n ≥ 0`, the basis `1 ⊗ Fᵢ^(j) v_λ`, `0 ≤ j ≤ n`, of `R ⊗_A V_A(λ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.k_smul_of_mem_weylLatticeGrading_piece`,
  `TauCeti.QuantizedEnvelopingAlgebra.toralBinomial_smul_of_mem_weylLatticeGrading_piece` and
  `TauCeti.QuantizedEnvelopingAlgebra.simpleToralBinomial_smul_of_mem_weylLatticeGrading_piece`: the
  toral part of `U_A` acts on `V_A(λ)_μ` by scalars from `A`.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_e_smul_mem_weylLatticeGrading_piece` and
  `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_f_smul_mem_weylLatticeGrading_piece`:
  `Eᵢ^(r)` and `Fᵢ^(r)` shift the weight of a vector of `V_A(λ)` by `r αᵢ` and `-r αᵢ`.
* `QuantizedEnvelopingAlgebra.quantumDividedPower_e_succ_smul_highestVector_weylLattice_eq_zero`
  and `QuantizedEnvelopingAlgebra.quantumDividedPower_f_smul_highestVector_weylLattice_eq_zero`:
  `Eᵢ^(r) v_λ = 0` for `r > 0` and `Fᵢ^(n) v_λ = 0` for `n > max(⟨λ, hᵢ⟩, 0)`, in `V_A(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.one_tmul_k_smul_of_mem_baseChange`,
  `TauCeti.QuantizedEnvelopingAlgebra.one_tmul_toralBinomial_smul_of_mem_baseChange` and
  `TauCeti.QuantizedEnvelopingAlgebra.one_tmul_simpleToralBinomial_smul_of_mem_baseChange`: `K_y`,
  `[K_y; c choose n]` and `[Kᵢ; 0 choose n]` act on `R ⊗_A V_A(λ)_μ` by scalars.
* `TauCeti.QuantizedEnvelopingAlgebra.one_tmul_dividedE_smul_mem_baseChange` and
  `TauCeti.QuantizedEnvelopingAlgebra.one_tmul_dividedF_smul_mem_baseChange`: `Eᵢ^(r)` and `Fᵢ^(r)`
  shift the weight by `r αᵢ` and `-r αᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.one_tmul_dividedE_succ_smul_highestVector_eq_zero` and
  `TauCeti.QuantizedEnvelopingAlgebra.one_tmul_dividedF_smul_highestVector_eq_zero`: `Eᵢ^(r)` kills
  `1 ⊗ v_λ` for `r > 0`, and `Fᵢ^(n)` kills it for `n > max(⟨λ, hᵢ⟩, 0)`.
* `TauCeti.QuantizedEnvelopingAlgebra.one_tmul_highestVector_ne_zero`: `1 ⊗ v_λ ≠ 0` for `λ`
  dominant and `R` nontrivial, when `A → K` is injective.
* `TauCeti.QuantizedEnvelopingAlgebra.finrank_baseChange_weylLattice_of_subsingleton`: in rank one,
  with `⟨λ, hᵢ⟩ = n ≥ 0`, `R ⊗_A V_A(λ)` has rank `n + 1` for `R` nontrivial.
* `TauCeti.QuantizedEnvelopingAlgebra.fg_weylLattice`: `V_A(λ)` is finitely generated over `A` when
  `V(λ)` is finite-dimensional.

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

section Lattice

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] {lam mu : X}

local notation "v" => laurentParameter K

variable (D K lam) in
/-- The highest vector `v_λ`, as an element of `V_A(λ)`. -/
noncomputable abbrev weylLatticeHighestVector : weylLattice D K lam :=
  ⟨highestVector D v lam, highestVector_mem_weylLattice⟩

/-! ### The generators of `U_A` on the weight pieces of `V_A(λ)` -/

section WeightLaws

variable [DecidableEq X] {w : weylLattice D K lam}

/-- `K_y` acts on `V_A(λ)_μ` by `v^⟨μ, y⟩`. -/
theorem k_smul_of_mem_weylLatticeGrading_piece {hv : IsGenericQuantumParameter v}
    (hw : w ∈ (weylLatticeGrading D lam hv).piece mu) (y : Y) :
    (⟨k D v y, k_mem_integralForm y⟩ : integralForm D K) • w =
      (T (D.pairing mu y) : ℤ[T;T⁻¹]) • w :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, Subalgebra.smul_def, Submodule.coe_smul_of_tower,
      mem_weightSpace.mp ((mem_weylLatticeGrading_piece hv).mp hw) y,
      ← algebraMap_T_eq_laurentParameter_zpow, algebraMap_smul]

/-- `[K_y; c choose n]` acts on `V_A(λ)_μ` by `[⟨μ, y⟩ + c choose n]_v`. -/
theorem toralBinomial_smul_of_mem_weylLatticeGrading_piece {hv : IsGenericQuantumParameter v}
    (hw : w ∈ (weylLatticeGrading D lam hv).piece mu) (y : Y) (c : ℤ) (n : ℕ) :
    (⟨_, toralBinomial_mem_integralForm (D := D) (K := K) y c n⟩ : integralForm D K) • w =
      signedLaurentQuantumBinomial (D.pairing mu y + c) n • w :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, Subalgebra.smul_def, Submodule.coe_smul_of_tower]
    exact toralBinomial_smul_of_mem_weylLatticeWeight
      (mem_weylLatticeWeight.mpr ⟨w.property, (mem_weylLatticeGrading_piece hv).mp hw⟩) y c
      (quantumFactorial_ne_zero hv n)

/-- `[Kᵢ; 0 choose n]` acts on `V_A(λ)_μ` by `[⟨μ, hᵢ⟩ choose n]_(vᵢ)`, `vᵢ = v^(dᵢ)`. -/
theorem simpleToralBinomial_smul_of_mem_weylLatticeGrading_piece {hv : IsGenericQuantumParameter v}
    (hw : w ∈ (weylLatticeGrading D lam hv).piece mu) (i : ι) (n : ℕ) :
    (⟨_, simpleToralBinomial_mem_integralForm (D := D) (K := K) i n⟩ : integralForm D K) • w =
      laurentExpand (D.symmetrizer i)
        (signedLaurentQuantumBinomial (D.pairing mu (D.coroot i)) n) • w :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, Subalgebra.smul_def, Submodule.coe_smul_of_tower,
      simpleToralBinomial_smul_of_mem_weightSpace ((mem_weylLatticeGrading_piece hv).mp hw) i
        (quantumFactorial_ne_zero (hv.pow (D.symmetrizer_pos i)) n), algebraMap_smul]

/-- `Eᵢ^(r)` maps `V_A(λ)_μ` into `V_A(λ)_(μ + r αᵢ)`. -/
theorem quantumDividedPower_e_smul_mem_weylLatticeGrading_piece {hv : IsGenericQuantumParameter v}
    (hw : w ∈ (weylLatticeGrading D lam hv).piece mu) (i : ι) (r : ℕ) :
    (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i r⟩ : integralForm D K) • w ∈
      (weylLatticeGrading D lam hv).piece (mu + r • D.root i) := by
  rw [mem_weylLatticeGrading_piece, Submodule.coe_smul, Subalgebra.smul_def]
  exact quantumDividedPower_e_smul_mem_weightSpace ((mem_weylLatticeGrading_piece hv).mp hw) i r _

/-- `Fᵢ^(r)` maps `V_A(λ)_μ` into `V_A(λ)_(μ - r αᵢ)`. -/
theorem quantumDividedPower_f_smul_mem_weylLatticeGrading_piece {hv : IsGenericQuantumParameter v}
    (hw : w ∈ (weylLatticeGrading D lam hv).piece mu) (i : ι) (r : ℕ) :
    (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i r⟩ : integralForm D K) • w ∈
      (weylLatticeGrading D lam hv).piece (mu - r • D.root i) := by
  rw [mem_weylLatticeGrading_piece, Submodule.coe_smul, Subalgebra.smul_def]
  exact quantumDividedPower_f_smul_mem_weightSpace ((mem_weylLatticeGrading_piece hv).mp hw) i r _

end WeightLaws

/-- `Eᵢ^(r) v_λ = 0` in `V_A(λ)` for `r > 0`. -/
theorem quantumDividedPower_e_succ_smul_highestVector_weylLattice_eq_zero (i : ι) (r : ℕ) :
    (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i (r + 1)⟩ :
      integralForm D K) • weylLatticeHighestVector D K lam = 0 :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, Subalgebra.smul_def, ZeroMemClass.coe_zero]
    exact quantumDividedPower_e_succ_smul_eq_zero (e_smul_highestVector i) r _

/-- `Fᵢ^(n) v_λ = 0` in `V_A(λ)` for `n > max(⟨λ, hᵢ⟩, 0)`. -/
theorem quantumDividedPower_f_smul_highestVector_weylLattice_eq_zero {i : ι} {n : ℕ}
    (hn : (D.coweight lam i).toNat < n) :
    (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i n⟩ : integralForm D K) •
      weylLatticeHighestVector D K lam = 0 :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, Subalgebra.smul_def, ZeroMemClass.coe_zero]
    exact quantumDividedPower_f_smul_eq_zero_of_le (f_pow_toNat_succ_smul_highestVector_eq_zero i)
      hn _

/-! ### The generators of `U_A` on `R ⊗_A V_A(λ)`, for a commutative `A`-algebra `R` -/

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

section WeightLaws

variable [DecidableEq X] {m : R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam}

/-- `K_y` acts on `R ⊗ V_A(λ)_μ` by the image of `v^⟨μ, y⟩`. -/
theorem one_tmul_k_smul_of_mem_baseChange {hv : IsGenericQuantumParameter v}
    (hm : m ∈ ((weylLatticeGrading D lam hv).piece mu).baseChange R) (y : Y) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨k D v y, k_mem_integralForm y⟩ : integralForm D K)) • m =
      algebraMap ℤ[T;T⁻¹] R (T (D.pairing mu y)) • m := by
  refine CentralBaseChange.one_tmul_smul_eq_algebraMap_smul
    (P := (weylLatticeGrading D lam hv).piece mu) (fun w hw => ?_) hm
  exact k_smul_of_mem_weylLatticeGrading_piece hw y

/-- `[K_y; c choose n]` acts on `R ⊗ V_A(λ)_μ` by the image of `[⟨μ, y⟩ + c choose n]_v`. -/
theorem one_tmul_toralBinomial_smul_of_mem_baseChange {hv : IsGenericQuantumParameter v}
    (hm : m ∈ ((weylLatticeGrading D lam hv).piece mu).baseChange R) (y : Y) (c : ℤ) (n : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, toralBinomial_mem_integralForm (D := D) (K := K) y c n⟩ :
      integralForm D K)) • m =
      algebraMap ℤ[T;T⁻¹] R (signedLaurentQuantumBinomial (D.pairing mu y + c) n) • m := by
  refine CentralBaseChange.one_tmul_smul_eq_algebraMap_smul
    (P := (weylLatticeGrading D lam hv).piece mu) (fun w hw => ?_) hm
  exact toralBinomial_smul_of_mem_weylLatticeGrading_piece hw y c n

/-- `[Kᵢ; 0 choose n]` acts on `R ⊗ V_A(λ)_μ` by the image of `[⟨μ, hᵢ⟩ choose n]_(vᵢ)`. -/
theorem one_tmul_simpleToralBinomial_smul_of_mem_baseChange {hv : IsGenericQuantumParameter v}
    (hm : m ∈ ((weylLatticeGrading D lam hv).piece mu).baseChange R) (i : ι) (n : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, simpleToralBinomial_mem_integralForm (D := D) (K := K) i n⟩ :
      integralForm D K)) • m =
      algebraMap ℤ[T;T⁻¹] R (laurentExpand (D.symmetrizer i)
        (signedLaurentQuantumBinomial (D.pairing mu (D.coroot i)) n)) • m := by
  refine CentralBaseChange.one_tmul_smul_eq_algebraMap_smul
    (P := (weylLatticeGrading D lam hv).piece mu) (fun w hw => ?_) hm
  exact simpleToralBinomial_smul_of_mem_weylLatticeGrading_piece hw i n

/-- `Eᵢ^(r)` maps `R ⊗ V_A(λ)_μ` into `R ⊗ V_A(λ)_(μ + r αᵢ)`. -/
theorem one_tmul_dividedE_smul_mem_baseChange {hv : IsGenericQuantumParameter v}
    (hm : m ∈ ((weylLatticeGrading D lam hv).piece mu).baseChange R) (i : ι) (r : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i r⟩ :
      integralForm D K)) • m ∈
      ((weylLatticeGrading D lam hv).piece (mu + r • D.root i)).baseChange R := by
  refine CentralBaseChange.one_tmul_smul_mem_baseChange
    (P := (weylLatticeGrading D lam hv).piece mu) (fun w hw => ?_) hm
  exact quantumDividedPower_e_smul_mem_weylLatticeGrading_piece hw i r

/-- `Fᵢ^(r)` maps `R ⊗ V_A(λ)_μ` into `R ⊗ V_A(λ)_(μ - r αᵢ)`. -/
theorem one_tmul_dividedF_smul_mem_baseChange {hv : IsGenericQuantumParameter v}
    (hm : m ∈ ((weylLatticeGrading D lam hv).piece mu).baseChange R) (i : ι) (r : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i r⟩ :
      integralForm D K)) • m ∈
      ((weylLatticeGrading D lam hv).piece (mu - r • D.root i)).baseChange R := by
  refine CentralBaseChange.one_tmul_smul_mem_baseChange
    (P := (weylLatticeGrading D lam hv).piece mu) (fun w hw => ?_) hm
  exact quantumDividedPower_f_smul_mem_weylLatticeGrading_piece hw i r

end WeightLaws

/-- `Eᵢ^(r) (1 ⊗ v_λ) = 0` in `R ⊗_A V_A(λ)` for `r > 0`. -/
theorem one_tmul_dividedE_succ_smul_highestVector_eq_zero (i : ι) (r : ℕ) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i (r + 1)⟩ :
      integralForm D K)) • ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K lam) = 0 := by
  rw [CentralBaseChange.tmul_smul_tmul,
    quantumDividedPower_e_succ_smul_highestVector_weylLattice_eq_zero, TensorProduct.tmul_zero]

/-- `Fᵢ^(n) (1 ⊗ v_λ) = 0` in `R ⊗_A V_A(λ)` for `n > max(⟨λ, hᵢ⟩, 0)`. -/
theorem one_tmul_dividedF_smul_highestVector_eq_zero {i : ι} {n : ℕ}
    (hn : (D.coweight lam i).toNat < n) :
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i n⟩ :
      integralForm D K)) • ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K lam) = 0 := by
  rw [CentralBaseChange.tmul_smul_tmul,
    quantumDividedPower_f_smul_highestVector_weylLattice_eq_zero hn, TensorProduct.tmul_zero]

/-! ### Finite generation -/

/-- **`V_A(λ)` is finitely generated** over `A` when `V(λ)` is finite-dimensional and `v` is
not a root of unity, as its weight pieces are finitely generated and only finitely many weight
spaces of `V(λ)` are nonzero. -/
theorem fg_weylLattice (hv : IsGenericQuantumParameter v)
    [FiniteDimensional K (IrreducibleIntegrable D v lam)] :
    ((weylLattice D K lam).restrictScalars ℤ[T;T⁻¹]).FG := by
  have hS := Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace (D := D)
    (M := IrreducibleIntegrable D (laurentParameter K) lam) hv)
  have h : ⨆ mu, weylLatticeWeight D K lam mu =
      ⨆ mu ∈ hS.toFinset, weylLatticeWeight D K lam mu := by
    refine le_antisymm (iSup_le fun mu => ?_) (iSup₂_le fun mu _ => le_iSup _ mu)
    by_cases h0 : weightSpace D (laurentParameter K)
      (IrreducibleIntegrable D (laurentParameter K) lam) mu = ⊥
    · intro w hw
      have h2 := (mem_weylLatticeWeight.mp hw).2
      rw [h0, Submodule.mem_bot] at h2
      rw [h2]
      exact zero_mem _
    · exact le_iSup₂_of_le (f := fun mu _ => weylLatticeWeight D K lam mu) mu
        (by simpa using h0) le_rfl
  rw [← iSup_weylLatticeWeight, h]
  exact Submodule.fg_biSup _ _ fun mu _ => fg_weylLatticeWeight hv mu

instance [FaithfulSMul ℤ[T;T⁻¹] K]
    [FiniteDimensional K (IrreducibleIntegrable D (laurentParameter K) lam)] :
    Module.Finite ℤ[T;T⁻¹] (weylLattice D K lam) :=
  haveI := Module.Finite.iff_fg.mpr
    (fg_weylLattice (D := D) (lam := lam) (isGenericQuantumParameter_laurentParameter K))
  Module.Finite.equiv ((Submodule.restrictScalarsEquiv (S := ℤ[T;T⁻¹])
    (p := weylLattice D K lam)).restrictScalars ℤ[T;T⁻¹])

/-! ### The highest coordinate and rank one, when `A → K` is injective -/

section Faithful

variable [FaithfulSMul ℤ[T;T⁻¹] K]

section HighestCoordinate

variable [DecidableEq X]

/-- The weight grading of `V_A(λ)`; `v` is not a root of unity, as `A → K` is injective. -/
local notation "𝒢" => weylLatticeGrading D lam (isGenericQuantumParameter_laurentParameter K)

variable (D K) in
/-- `A ≃ V_A(λ)_λ`, `a ↦ a v_λ`, for `λ` dominant. -/
private noncomputable def highestPieceEquiv (hlam : D.IsDominant lam) :
    ℤ[T;T⁻¹] ≃ₗ[ℤ[T;T⁻¹]] (𝒢).piece lam :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
    ⟨_, (highestVector_mem_weylLatticeGrading_piece _)⟩) ⟨fun a b hab => by
      have h := congrArg (fun x : (𝒢).piece lam =>
        ((x : weylLattice D K lam) : IrreducibleIntegrable D (laurentParameter K) lam)) hab
      simp only [LinearMap.toSpanSingleton_apply, Submodule.coe_smul_of_tower,
        ← algebraMap_smul (R := ℤ[T;T⁻¹]) K] at h
      exact FaithfulSMul.algebraMap_injective ℤ[T;T⁻¹] K
        (smul_left_injective K (highestVector_ne_zero (laurentParameter_ne_zero K) hlam) h),
    fun ⟨x, hx⟩ => by
      rw [weylLatticeGrading_piece_self _, Submodule.mem_span_singleton] at hx
      obtain ⟨a, ha⟩ := hx
      exact ⟨a, Subtype.ext ha⟩⟩

variable (D K) in
/-- The `v_λ`-coordinate of the weight-`λ` component, an `A`-linear functional on `V_A(λ)` with
`v_λ ↦ 1`. -/
private noncomputable def highestCoordinate (hlam : D.IsDominant lam) :
    weylLattice D K lam →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  (highestPieceEquiv D K hlam).symm.toLinearMap ∘ₗ
    DirectSum.component ℤ[T;T⁻¹] X (fun mu => (𝒢).piece mu) lam ∘ₗ
    (DirectSum.decomposeLinearEquiv (𝒢).piece).toLinearMap

private theorem highestCoordinate_highestVector (hlam : D.IsDominant lam) :
    highestCoordinate D K hlam (weylLatticeHighestVector D K lam) = 1 := by
  simp only [highestCoordinate, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem _ (highestVector_mem_weylLatticeGrading_piece _),
    ← DirectSum.lof_eq_of ℤ[T;T⁻¹], DirectSum.component.lof_self]
  rw [LinearEquiv.symm_apply_eq]
  exact Subtype.ext (one_smul _ _).symm

end HighestCoordinate

/-- **`1 ⊗ v_λ ≠ 0` in `R ⊗_A V_A(λ)`** for `λ` dominant and every nontrivial commutative
`A`-algebra `R`: the coordinate of `v_λ` is an `A`-linear functional with `v_λ ↦ 1`. -/
theorem one_tmul_highestVector_ne_zero [Nontrivial R] (hlam : D.IsDominant lam) :
    (1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K lam ≠ 0 := by
  classical
  intro h
  have h1 := congrArg (TensorProduct.rid ℤ[T;T⁻¹] R ∘
    (highestCoordinate D K hlam).baseChange R) h
  simp only [Function.comp_apply, LinearMap.baseChange_tmul, highestCoordinate_highestVector,
    TensorProduct.rid_tmul, one_smul, map_zero] at h1
  exact one_ne_zero h1

/-- **Rank one**: with one simple root `i` and `⟨λ, hᵢ⟩ = n ≥ 0`, `R ⊗_A V_A(λ)` is free over every
commutative `A`-algebra `R`, with basis `1 ⊗ Fᵢ^(j) v_λ`, `0 ≤ j ≤ n`. -/
noncomputable def baseChangeWeylLatticeBasisOfSubsingleton [Subsingleton ι] (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) :
    Basis (Fin (n + 1)) R (R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) :=
  Algebra.TensorProduct.basis R ((weylLatticeBasisOfSubsingleton i hn).map
    ((Submodule.restrictScalarsEquiv (S := ℤ[T;T⁻¹])
      (p := weylLattice D K lam)).restrictScalars ℤ[T;T⁻¹]))

@[simp]
theorem baseChangeWeylLatticeBasisOfSubsingleton_apply [Subsingleton ι] (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) (j : Fin (n + 1)) :
    baseChangeWeylLatticeBasisOfSubsingleton (K := K) R i hn j =
      (1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
        ((⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i j⟩ : integralForm D K) •
          weylLatticeHighestVector D K lam) := by
  rw [baseChangeWeylLatticeBasisOfSubsingleton, Algebra.TensorProduct.basis_apply, Basis.map_apply]
  exact congrArg _ (Subtype.ext (coe_weylLatticeBasisOfSubsingleton_apply i hn j))

/-- **Rank one**: with one simple root `i` and `⟨λ, hᵢ⟩ = n ≥ 0`, `R ⊗_A V_A(λ)` has rank `n + 1`
over every nontrivial commutative `A`-algebra `R`. -/
theorem finrank_baseChange_weylLattice_of_subsingleton [Subsingleton ι] [Nontrivial R] (i : ι)
    {n : ℕ} (hn : D.coweight lam i = n) :
    finrank R (R ⊗[ℤ[T;T⁻¹]] weylLattice D K lam) = n + 1 := by
  rw [finrank_eq_card_basis (baseChangeWeylLatticeBasisOfSubsingleton R i hn), Fintype.card_fin]

end Faithful

end Lattice

end TauCeti.QuantizedEnvelopingAlgebra
