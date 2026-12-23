/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IntegralForm
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString
import TauCeti.Algebra.Module.Submodule.RestrictScalars
import TauCeti.Order.CompactlyGenerated

/-!
# The lattices `V_R(λ)` over a ring between `ℤ[v, v⁻¹]` and the field

Let `A = ℤ[v, v⁻¹]`, let `K` be a field over `A`, and let `R` be a commutative ring with ring maps
`A → R → K`. The lattice `V_R(λ)` is the `R`-span of the Weyl lattice `V_A(λ)` in the highest-weight
module `V(λ)`. For `R = ℚ[v, v⁻¹]` it is the rational form used for global bases.

It is stable under Lusztig's integral form `U_A`, which contains the divided powers `eᵢ^(n)` and
`fᵢ^(n)` of Kashiwara's generators `eᵢ = Kᵢ⁻¹ Eᵢ` and `fᵢ = Fᵢ Kᵢ`. Its piece of weight `μ` is the
`R`-span of `V_A(λ)_μ`. When `v` is not a root of unity this piece is finitely generated, and it is
free if `R` is a principal ideal domain which embeds into `K`.

When `v` is not a root of unity, `V_A(λ)` and `V_R(λ)` are the spans over `A` and `R` of the words
in the `fᵢ^(n)` on the highest vector, and `V_A(λ)_μ` is the span of the words of weight `λ - μ`.

## Main definitions and results

* `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeOver`: the lattice `V_R(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.smul_mem_weylLatticeOver`: it is stable under `U_A`.
* `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeOver_inf_weightSpace_eq_span`: its weight pieces.
* `TauCeti.QuantizedEnvelopingAlgebra.fg_weylLatticeOver_inf_weightSpace`,
  `TauCeti.QuantizedEnvelopingAlgebra.free_weylLatticeOver_inf_weightSpace`: they are finitely
  generated, and free over a principal ideal domain.
* `TauCeti.QuantizedEnvelopingAlgebra.restrictScalars_weylLattice_eq_span_normalizedF`,
  `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeOver_eq_span_normalizedF`,
  `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeWeight_eq_span_normalizedF`: the descriptions of
  `V_A(λ)`, `V_R(λ)` and `V_A(λ)_μ` by the `fᵢ^(n)`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485.
-/

public section

open LaurentPolynomial Module

namespace TauCeti.QuantizedEnvelopingAlgebra

/-! ### Words in the divided powers of the `fᵢ` -/

section Words

variable {ι X Y K M : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]
  {mu : X} {m : M}

/-- On a weight vector, a word in the divided powers of the `fᵢ` agrees with the same word in the
divided powers of the `Fᵢ` up to a power of `q`. -/
theorem exists_list_prod_quantumDividedPower_normalizedF_smul (hq : q ≠ 0)
    (hm : m ∈ weightSpace D q M mu) (l : List (ι × ℕ)) :
    ∃ N : ℤ, (l.map fun p =>
        quantumDividedPower (q ^ D.symmetrizer p.1) (normalizedF D q p.1) p.2).prod • m =
      q ^ N • (l.map fun p =>
        quantumDividedPower (q ^ D.symmetrizer p.1) (f D q p.1) p.2).prod • m := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons p l ih =>
    obtain ⟨N, hN⟩ := ih
    have hw := list_prod_quantumDividedPower_f_smul_mem_weightSpace hm
      (fun i => q ^ D.symmetrizer i) l
    simp only [List.map_cons, List.prod_cons, mul_smul]
    rw [hN, smul_comm, quantumDividedPower_normalizedF_smul p.1 hw, smul_smul]
    refine ⟨N + (D.symmetrizer p.1 * -(p.2 * (p.2 - 1) : ℕ) + D.symmetrizer p.1 *
      (D.pairing (mu - (l.map fun p => p.2 • D.root p.1).sum) (D.coroot p.1) * p.2)), ?_⟩
    congr 1
    rw [zpow_add₀ hq, zpow_add₀ hq, zpow_mul q, zpow_mul q, zpow_natCast q, zpow_neg, zpow_mul,
      zpow_natCast, zpow_natCast, inv_pow]

/-- The joint eigenspaces of the `K_y` for distinct families of eigenvalues are independent. -/
private theorem iSupIndep_iInf_eigenspace_k : iSupIndep fun χ : Y → K =>
    ⨅ y, End.eigenspace (DistribSMul.toLinearMap K M (k D q y)) (χ y) := by
  have hcomm (y z : Y) : Commute (DistribSMul.toLinearMap K M (k D q y))
      (DistribSMul.toLinearMap K M (k D q z)) := LinearMap.ext fun m => by
    simp [← mul_smul, add_comm]
  exact (End.independent_iInf_maxGenEigenspace_of_forall_mapsTo _
    fun y z φ => End.mapsTo_maxGenEigenspace_of_comm (hcomm z y) φ).mono
      fun χ => iInf_mono fun y => End.eigenspace_le_maxGenEigenspace

end Words

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] {lam mu : X}

local notation "v" => laurentParameter K

/-- **`V_A(λ)_μ` is spanned by the words of weight `λ - μ` in the `fᵢ^(n)` on `v_λ`**, when `v` is
not a root of unity. -/
theorem weylLatticeWeight_eq_span_normalizedF (hv : IsGenericQuantumParameter v) (mu : X) :
    weylLatticeWeight D K lam mu = Submodule.span ℤ[T;T⁻¹]
      ((fun l : List (ι × ℕ) => (l.map fun p =>
          quantumDividedPower (v ^ D.symmetrizer p.1) (normalizedF D v p.1) p.2).prod •
            highestVector D v lam) ''
        {l | (∀ p ∈ l, 0 < p.2) ∧ (l.map fun p => p.2 • D.root p.1).sum = lam - mu}) := by
  have hT (N : ℤ) (w : IrreducibleIntegrable D v lam) : v ^ N • w = (T N : ℤ[T;T⁻¹]) • w := by
    rw [← algebraMap_smul K (T N : ℤ[T;T⁻¹]) w, algebraMap_T_eq_laurentParameter_zpow]
  have key (l : List (ι × ℕ)) := exists_list_prod_quantumDividedPower_normalizedF_smul
    (laurentParameter_ne_zero K) (highestVector_mem_weightSpace (D := D) (q := v) (lam := lam)) l
  rw [weylLatticeWeight_eq_span hv]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨N, hN⟩ := key l
    have h : (l.map fun p => quantumDividedPower (v ^ D.symmetrizer p.1) (f D v p.1) p.2).prod •
        highestVector D v lam = (T (-N) : ℤ[T;T⁻¹]) • (l.map fun p =>
          quantumDividedPower (v ^ D.symmetrizer p.1) (normalizedF D v p.1) p.2).prod •
            highestVector D v lam := by
      rw [hN, hT, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
    exact Set.mem_of_eq_of_mem h (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩))
  · rintro _ ⟨l, hl, rfl⟩
    obtain ⟨N, hN⟩ := key l
    exact Set.mem_of_eq_of_mem (hN.trans (hT _ _))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩))

/-- Kashiwara's divided powers `eᵢ^(n)` lie in Lusztig's integral form. -/
theorem quantumDividedPower_normalizedE_mem_integralForm (i : ι) (n : ℕ) :
    quantumDividedPower (v ^ D.symmetrizer i) (normalizedE D v i) n ∈ integralForm D K := by
  rw [quantumDividedPower_normalizedE]
  refine smul_mem_integralForm_of_algebraMap_eq (T ((D.symmetrizer i * (n * (n - 1)) : ℕ) : ℤ)) ?_
    (mul_mem (pow_mem (simpleKInv_mem_integralForm _) _)
      (quantumDividedPower_e_mem_integralForm _ _))
  rw [algebraMap_T_eq_laurentParameter_zpow, zpow_natCast, pow_mul]

/-- Kashiwara's divided powers `fᵢ^(n)` lie in Lusztig's integral form. -/
theorem quantumDividedPower_normalizedF_mem_integralForm (i : ι) (n : ℕ) :
    quantumDividedPower (v ^ D.symmetrizer i) (normalizedF D v i) n ∈ integralForm D K := by
  rw [quantumDividedPower_normalizedF]
  refine smul_mem_integralForm_of_algebraMap_eq (T (-(D.symmetrizer i * (n * (n - 1)) : ℕ))) ?_
    (mul_mem (quantumDividedPower_f_mem_integralForm _ _) (pow_mem (simpleK_mem_integralForm _) _))
  rw [algebraMap_T_eq_laurentParameter_zpow, zpow_neg, zpow_natCast, pow_mul, inv_pow]

variable (D K lam) in
/-- **`V_A(λ) = κ(f_A) v_λ`**: when `v` is not a root of unity, `V_A(λ)` is spanned over
`A = ℤ[v, v⁻¹]` by the words in the `fᵢ^(n)` on `v_λ`. -/
theorem restrictScalars_weylLattice_eq_span_normalizedF (hv : IsGenericQuantumParameter v) :
    (weylLattice D K lam).restrictScalars ℤ[T;T⁻¹] = Submodule.span ℤ[T;T⁻¹]
      (Set.range fun l : List (ι × ℕ) => (l.map fun p =>
        quantumDividedPower (v ^ D.symmetrizer p.1) (normalizedF D v p.1) p.2).prod •
          highestVector D v lam) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [← iSup_weylLatticeWeight]
    refine iSup_le fun mu => ?_
    rw [weylLatticeWeight_eq_span_normalizedF hv]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  · rintro _ ⟨l, rfl⟩
    refine smul_mem_weylLattice (list_prod_mem fun x hx => ?_) highestVector_mem_weylLattice
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
    exact quantumDividedPower_normalizedF_mem_integralForm _ _

/-! ### The lattice over `R` -/

variable (R : Type*) [CommRing R] [Algebra R K]

variable (D K lam) in
/-- **The lattice `V_R(λ)`**, the `R`-span of the Weyl lattice `V_A(λ)` in `V(λ)`. -/
noncomputable def weylLatticeOver : Submodule R (IrreducibleIntegrable D v lam) :=
  Submodule.span R (weylLattice D K lam)

variable (D K lam) in
theorem weylLatticeOver_def : weylLatticeOver D K lam R = Submodule.span R (weylLattice D K lam) :=
  (rfl)

variable {R}

theorem mem_weylLatticeOver_of_mem_weylLattice {w : IrreducibleIntegrable D v lam}
    (hw : w ∈ weylLattice D K lam) : w ∈ weylLatticeOver D K lam R :=
  Submodule.subset_span hw

/-- `V_R(λ)` is stable under Lusztig's integral form. -/
theorem smul_mem_weylLatticeOver {x : QuantizedEnvelopingAlgebra D v} (hx : x ∈ integralForm D K)
    {w : IrreducibleIntegrable D v lam} (hw : w ∈ weylLatticeOver D K lam R) :
    x • w ∈ weylLatticeOver D K lam R := by
  rw [weylLatticeOver_def] at hw ⊢
  induction hw using Submodule.span_induction with
  | mem w hw => exact Submodule.subset_span (smul_mem_weylLattice hx hw)
  | zero => rw [smul_zero]; exact zero_mem _
  | add w w' _ _ h h' => rw [smul_add]; exact add_mem h h'
  | smul r w _ h =>
    rw [← algebraMap_smul K r w, smul_comm, algebraMap_smul]
    exact Submodule.smul_mem _ r h

/-- `V_R(λ)` is stable under Kashiwara's divided powers `eᵢ^(n)`. -/
theorem quantumDividedPower_normalizedE_smul_mem_weylLatticeOver (i : ι) (n : ℕ)
    {w : IrreducibleIntegrable D v lam} (hw : w ∈ weylLatticeOver D K lam R) :
    quantumDividedPower (v ^ D.symmetrizer i) (normalizedE D v i) n • w ∈
      weylLatticeOver D K lam R :=
  smul_mem_weylLatticeOver (quantumDividedPower_normalizedE_mem_integralForm i n) hw

/-- `V_R(λ)` is stable under Kashiwara's divided powers `fᵢ^(n)`. -/
theorem quantumDividedPower_normalizedF_smul_mem_weylLatticeOver (i : ι) (n : ℕ)
    {w : IrreducibleIntegrable D v lam} (hw : w ∈ weylLatticeOver D K lam R) :
    quantumDividedPower (v ^ D.symmetrizer i) (normalizedF D v i) n • w ∈
      weylLatticeOver D K lam R :=
  smul_mem_weylLatticeOver (quantumDividedPower_normalizedF_mem_integralForm i n) hw

/-- `V_R(λ)` is the sum of the `R`-spans of the weight pieces of `V_A(λ)`. -/
theorem iSup_span_weylLatticeWeight :
    ⨆ mu, Submodule.span R (weylLatticeWeight D K lam mu : Set (IrreducibleIntegrable D v lam)) =
      weylLatticeOver D K lam R := by
  refine le_antisymm (iSup_le fun mu => Submodule.span_mono fun w hw =>
    (mem_weylLatticeWeight.1 hw).1) ?_
  rw [weylLatticeOver_def, Submodule.span_le]
  intro w hw
  rw [SetLike.mem_coe, ← Submodule.restrictScalars_mem ℤ[T;T⁻¹], ← iSup_weylLatticeWeight] at hw
  rw [SetLike.mem_coe]
  induction hw using Submodule.iSup_induction' with
  | mem mu w hw => exact Submodule.mem_iSup_of_mem mu (Submodule.subset_span hw)
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'

/-- **The piece of weight `μ` of `V_R(λ)` is the `R`-span of `V_A(λ)_μ`**, for every `v`. -/
theorem weylLatticeOver_inf_weightSpace_eq_span (mu : X) :
    weylLatticeOver D K lam R ⊓
        (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars R =
      Submodule.span R (weylLatticeWeight D K lam mu) := by
  -- Weight spaces are joint eigenspaces of the `K_y`. Those of distinct characters of `Y` are
  -- independent, and weights with the same character have the same pieces.
  let c (nu : X) (y : Y) : K := v ^ D.pairing nu y
  let S (nu : X) : Submodule R (IrreducibleIntegrable D v lam) :=
    Submodule.span R (weylLatticeWeight D K lam nu)
  have hind := (Submodule.iSupIndep_restrictScalars_iff R).mpr
    (iSupIndep_iInf_eigenspace_k (D := D) (q := v) (M := IrreducibleIntegrable D v lam))
  have hle (χ : Y → K) : ⨆ (nu) (_ : c nu = χ), S nu ≤ (⨅ y, End.eigenspace
      (DistribSMul.toLinearMap K (IrreducibleIntegrable D v lam) (k D v y))
        (χ y)).restrictScalars R := by
    refine iSup₂_le fun nu h => ?_
    rw [← h, ← weightSpace_eq_iInf_eigenspace]
    exact Submodule.span_le.2 fun w hw => (mem_weylLatticeWeight.1 hw).2
  have hS (nu : X) (h : c nu = c mu) : S nu ≤ S mu := by
    refine Submodule.span_mono fun w hw => ?_
    rw [SetLike.mem_coe, mem_weylLatticeWeight, mem_weightSpace] at hw ⊢
    exact ⟨hw.1, fun y => (hw.2 y).trans (congrArg (· • w) (congrFun h y))⟩
  have h := hind.iSup₂_inf_iSup_eq_iSup₂ hle (· = c mu)
  rw [iSup_iSup_eq_left, iSup_iSup_eq_left, iSup_comm] at h
  simp only [iSup_iSup_eq_right] at h
  rw [iSup_span_weylLatticeWeight, ← weightSpace_eq_iInf_eigenspace, inf_comm] at h
  exact h.trans (le_antisymm (iSup₂_le hS) (le_iSup₂_of_le mu rfl le_rfl))

variable [Algebra ℤ[T;T⁻¹] R] [IsScalarTower ℤ[T;T⁻¹] R K]

variable (D K R lam) in
/-- The actions of `ℤ[v, v⁻¹]` and of `R` on `V(λ)` are compatible. -/
theorem isScalarTower_irreducibleIntegrable :
    IsScalarTower ℤ[T;T⁻¹] R (IrreducibleIntegrable D v lam) :=
  .of_algebraMap_smul fun a w => by
    rw [← algebraMap_smul K (algebraMap ℤ[T;T⁻¹] R a) w, ← IsScalarTower.algebraMap_apply,
      algebraMap_smul]

/-- **`V_R(λ)` is the `R`-span of the words in the `fᵢ^(n)` on `v_λ`**, when `v` is not a root of
unity. -/
theorem weylLatticeOver_eq_span_normalizedF (hv : IsGenericQuantumParameter v) :
    weylLatticeOver D K lam R = Submodule.span R
      (Set.range fun l : List (ι × ℕ) => (l.map fun p =>
        quantumDividedPower (v ^ D.symmetrizer p.1) (normalizedF D v p.1) p.2).prod •
          highestVector D v lam) := by
  have := isScalarTower_irreducibleIntegrable D K lam R
  rw [weylLatticeOver_def, ← Submodule.coe_restrictScalars ℤ[T;T⁻¹] (weylLattice D K lam),
    restrictScalars_weylLattice_eq_span_normalizedF D K lam hv, Submodule.span_span_of_tower]

/-- The weight pieces of `V_R(λ)` are finitely generated, when `v` is not a root of unity. -/
theorem fg_weylLatticeOver_inf_weightSpace (hv : IsGenericQuantumParameter v) (mu : X) :
    (weylLatticeOver D K lam R ⊓
      (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars R).FG := by
  have := isScalarTower_irreducibleIntegrable D K lam R
  obtain ⟨S, hS⟩ := fg_weylLatticeWeight (D := D) (K := K) (lam := lam) hv mu
  rw [weylLatticeOver_inf_weightSpace_eq_span]
  refine ⟨S, le_antisymm (Submodule.span_mono (hS ▸ Submodule.subset_span)) ?_⟩
  rw [Submodule.span_le, ← hS]
  exact Submodule.span_le_restrictScalars ℤ[T;T⁻¹] R _

/-- **The weight pieces of `V_R(λ)` are free** when `v` is not a root of unity and `R` is a
principal ideal ring which embeds into `K`, for instance `ℚ[v, v⁻¹]`. -/
theorem free_weylLatticeOver_inf_weightSpace [IsPrincipalIdealRing R]
    [FaithfulSMul R K] (hv : IsGenericQuantumParameter v) (mu : X) :
    Module.Free R ↥(weylLatticeOver D K lam R ⊓
      (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars R) := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R K).isDomain (algebraMap R K)
  have : Module.IsTorsionFree R (IrreducibleIntegrable D v lam) :=
    Module.IsTorsionFree.trans (R := K)
  have : Module.Finite R ↥(weylLatticeOver D K lam R ⊓
      (weightSpace D v (IrreducibleIntegrable D v lam) mu).restrictScalars R) :=
    Module.Finite.iff_fg.2 (fg_weylLatticeOver_inf_weightSpace hv mu)
  exact Module.free_of_finite_type_torsion_free'

end TauCeti.QuantizedEnvelopingAlgebra
