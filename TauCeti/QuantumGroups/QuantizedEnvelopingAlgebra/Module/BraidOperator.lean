/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.QuantumGroups.QuantumInteger.Vandermonde

/-!
# Lusztig's operators on integrable modules

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q` which is integrable along an index
`i`, with `qᵢ = q^(dᵢ)` generic. Every vector of `M` is a sum of vectors `Fᵢ^(n) u`, where
`u ∈ M_λ`, `Eᵢ u = 0` and `n ≤ ⟨λ, hᵢ⟩`, and **Lusztig's operator** `Tᵢ : M ≃ M` reverses each of
these strings up to a scalar: with `n + m = ⟨λ, hᵢ⟩`,

`Tᵢ (Fᵢ^(n) u) = (-1)^m qᵢ^(m(n+1)) Fᵢ^(m) u`.

Equivalently, on `v ∈ M_λ`,

`Tᵢ v = Σ (-1)^b qᵢ^(b - ac) Eᵢ^(a) Fᵢ^(b) Eᵢ^(c) v`,

over `a, b, c ≥ 0` with `a - b + c = -⟨λ, hᵢ⟩`.

This file constructs `Tᵢ` from the string decomposition, as a `K`-linear automorphism of `M`, and
proves the second formula, that `Tᵢ` maps `M_λ` onto `M_(sᵢλ)`, and that it commutes with
`U`-linear maps. Only local nilpotence of
`Eᵢ` and `Fᵢ` for the given `i` is used, so for a module integrable along a set `S` there is an
operator `Tᵢ` for every `i ∈ S` (apply `IsIntegrableAlong.mono`).

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator`: Lusztig's operator `Tᵢ` on `M`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrableAlong.linearMap_ext`: a linear map on `M` is
  determined by its values on the vectors `Fᵢ^(n) u`.
* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_quantumDividedPower_f_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_symm_quantumDividedPower_f_smul`: the
  string formulas for `Tᵢ` and `Tᵢ⁻¹`.
* `TauCeti.QuantizedEnvelopingAlgebra.moduleBraidOperator_eq_sum`: the formula for `Tᵢ` on `M_λ` as
  a sum of monomials in the divided powers of `Eᵢ` and `Fᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.map_moduleBraidOperator_weightSpace`: `Tᵢ M_λ = M_(sᵢλ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.map_moduleBraidOperator`: `Tᵢ` commutes with `U`-linear maps.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 5.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

open Module DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {i : ι}

/-- Two linear maps on a module integrable along `i` agree as soon as they agree on the vectors
`Fᵢ^(n) u` with `u ∈ M_λ`, `Eᵢ u = 0` and `n + m = ⟨λ, hᵢ⟩` for some `m : ℕ`, for generic `qᵢ`. -/
theorem IsIntegrableAlong.linearMap_ext {P : Type*} [AddCommMonoid P] [Module K P]
    (hM : IsIntegrableAlong D q M {i})
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {g h : M →ₗ[K] P}
    (H : ∀ (lam : X) (u : M) (n m : ℕ), u ∈ weightSpace D q M lam → e D q i • u = 0 →
      D.pairing lam (D.coroot i) = n + m →
      g (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u) =
        h (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u)) : g = h := by
  refine LinearMap.ext_on_range (v := fun x : Σ lam, weightSpace D q M lam => (x.2 : M)) ?_ ?_
  · rw [Submodule.span_range_eq_iSup, iSup_sigma, eq_top_iff,
      ← isTypeOneWeightModule_iff.mp hM.isTypeOneWeightModule]
    refine iSup_mono fun lam u hu => ?_
    exact Submodule.mem_iSup_of_mem ⟨u, hu⟩ (Submodule.mem_span_singleton_self u)
  · rintro ⟨lam, u, hu⟩
    obtain ⟨us, hus, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hu
    dsimp only
    rw [hus.eq_sum, map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun n hn => ?_
    obtain ⟨m, hm⟩ := Int.le.dest (hus.le_pairing (Finsupp.mem_support_iff.mp hn))
    exact H _ _ n m (hus.mem_weightSpace n) (hus.e_smul_eq_zero n) hm.symm

/-! ### Linear maps defined on strings -/

section StringLift

variable (G : X → ℕ → QuantizedEnvelopingAlgebra D q) (hM : IsIntegrableAlong D q M {i})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- The string decomposition of a vector of `M_λ`. -/
private noncomputable def strings {lam : X} (u : weightSpace D q M lam) : ℕ →₀ M :=
  (hM.existsUnique_isStringDecomposition_f rfl hgen u.property).choose

private theorem strings_eq {lam : X} {u : weightSpace D q M lam} {us : ℕ →₀ M}
    (h : IsStringDecomposition D q i (f D q i) lam (u : M) us) : strings hM hgen u = us :=
  (hM.existsUnique_isStringDecomposition_f rfl hgen u.property).choose_spec.1.unique_f hgen h

private theorem isStringDecomposition_strings {lam : X} (u : weightSpace D q M lam) :
    IsStringDecomposition D q i (f D q i) lam (u : M) (strings hM hgen u) :=
  (hM.existsUnique_isStringDecomposition_f rfl hgen u.property).choose_spec.1

/-- The linear map on `M_λ` sending `Σₙ Fᵢ^(n) uₙ` to `Σₙ G(λ + nαᵢ, n) uₙ`. -/
private noncomputable def weightStringLift (lam : X) : weightSpace D q M lam →ₗ[K] M where
  toFun u := (strings hM hgen u).sum fun n w => G (lam + n • D.root i) n • w
  map_add' u v := by
    rw [strings_eq hM hgen ((isStringDecomposition_strings hM hgen u).add
      (isStringDecomposition_strings hM hgen v))]
    exact Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _
  map_smul' c u := by
    rw [RingHom.id_apply, Finsupp.smul_sum,
      strings_eq hM hgen ((isStringDecomposition_strings hM hgen u).smul c),
      Finsupp.sum_smul_index' fun _ => smul_zero _]
    exact Finsupp.sum_congr fun _ _ => smul_comm _ _ _

private theorem weightStringLift_apply {lam : X} {u : weightSpace D q M lam} {us : ℕ →₀ M}
    (h : IsStringDecomposition D q i (f D q i) lam (u : M) us) :
    weightStringLift G hM hgen lam u = us.sum fun n w => G (lam + n • D.root i) n • w := by
  rw [← strings_eq hM hgen h]
  rfl

include hM hgen in
open scoped Classical in
private theorem bijective_coeLinearMap_weightSpace :
    Function.Bijective (coeLinearMap (weightSpace D q M)) :=
  isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_weightSpace hgen.of_pow)
    (isTypeOneWeightModule_iff.mp hM.isTypeOneWeightModule)

open scoped Classical in
/-- The linear map on `M` sending `Fᵢ^(n) u` to `G(λ, n) u` for `u ∈ M_λ` with `Eᵢ u = 0` and
`n ≤ ⟨λ, hᵢ⟩`. -/
private noncomputable def stringLift : M →ₗ[K] M :=
  toModule K X M (weightStringLift G hM hgen) ∘ₗ
    (LinearEquiv.ofBijective (coeLinearMap (weightSpace D q M))
      (bijective_coeLinearMap_weightSpace hM hgen)).symm.toLinearMap

private theorem stringLift_smul {lam : X} {u : M} {n m : ℕ} (hu : u ∈ weightSpace D q M lam)
    (he : e D q i • u = 0) (hnm : D.pairing lam (D.coroot i) = n + m) :
    stringLift G hM hgen (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u) =
      G lam n • u := by
  classical
  have hlam : lam - n • D.root i + n • D.root i = lam := sub_add_cancel _ _
  have hv := quantumDividedPower_f_smul_mem_weightSpace i hu n
  have hdec : IsStringDecomposition D q i (f D q i) (lam - n • D.root i)
      (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u) (Finsupp.single n u) :=
    isStringDecomposition_single (by rwa [hlam]) he fun _ => by rw [hlam]; omega
  have hsymm : (LinearEquiv.ofBijective (coeLinearMap (weightSpace D q M))
      (bijective_coeLinearMap_weightSpace hM hgen)).symm
        (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u) =
      lof K X (fun mu => weightSpace D q M mu) _ ⟨_, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, coeLinearMap_lof]
  rw [stringLift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm, toModule_lof,
    weightStringLift_apply G hM hgen hdec]
  simp [Finsupp.sum_single_index, hlam]

end StringLift

/-! ### The operator `Tᵢ` -/

private theorem scalar_ne_zero {t : K} (ht : t ≠ 0) (m k : ℕ) : (-1) ^ m * t ^ k ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ ht)

variable (D q M) in
/-- **Lusztig's operator** `Tᵢ` on a module integrable along `i`, for generic `qᵢ`: the linear
automorphism with `Tᵢ (Fᵢ^(n) u) = (-1)^m qᵢ^(m(n+1)) Fᵢ^(m) u` for `u ∈ M_λ` with `Eᵢ u = 0` and
`n + m = ⟨λ, hᵢ⟩` (`moduleBraidOperator_quantumDividedPower_f_smul`). -/
noncomputable def moduleBraidOperator (i : ι) (hM : IsIntegrableAlong D q M {i})
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) : M ≃ₗ[K] M :=
  .ofLinearMap
    (stringLift (fun lam n =>
      ((-1) ^ (D.pairing lam (D.coroot i) - n).toNat * (q ^ D.symmetrizer i) ^
        ((D.pairing lam (D.coroot i) - n).toNat * (n + 1))) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
          (D.pairing lam (D.coroot i) - n).toNat) hM hgen)
    (stringLift (fun lam m =>
      ((-1) ^ m * (q ^ D.symmetrizer i) ^
        (m * ((D.pairing lam (D.coroot i) - m).toNat + 1)))⁻¹ •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
          (D.pairing lam (D.coroot i) - m).toNat) hM hgen)
    (hM.linearMap_ext hgen fun lam u n m hu he hnm => by
      rw [LinearMap.comp_apply, stringLift_smul _ hM hgen hu he hnm, smul_assoc, map_smul,
        show (D.pairing lam (D.coroot i) - n).toNat = m by omega,
        stringLift_smul _ hM hgen hu he (n := m) (m := n) (by omega), smul_assoc,
        show (D.pairing lam (D.coroot i) - m).toNat = n by omega,
        inv_smul_smul₀ (scalar_ne_zero hgen.ne_zero _ _), LinearMap.id_apply])
    (hM.linearMap_ext hgen fun lam u n m hu he hnm => by
      rw [LinearMap.comp_apply, stringLift_smul _ hM hgen hu he hnm, smul_assoc, map_smul,
        show (D.pairing lam (D.coroot i) - n).toNat = m by omega,
        stringLift_smul _ hM hgen hu he (n := m) (m := n) (by omega), smul_assoc,
        show (D.pairing lam (D.coroot i) - m).toNat = n by omega,
        smul_inv_smul₀ (scalar_ne_zero hgen.ne_zero _ _), LinearMap.id_apply])

section

variable (hM : IsIntegrableAlong D q M {i})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- **The string formula for `Tᵢ`**: `Tᵢ (Fᵢ^(n) u) = (-1)^m qᵢ^(m(n+1)) Fᵢ^(m) u` for `u ∈ M_λ`
with `Eᵢ u = 0` and `n + m = ⟨λ, hᵢ⟩`. -/
theorem moduleBraidOperator_quantumDividedPower_f_smul {lam : X} {u : M} {n m : ℕ}
    (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0)
    (hnm : D.pairing lam (D.coroot i) = n + m) :
    moduleBraidOperator D q M i hM hgen
        (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u) =
      ((-1) ^ m * (q ^ D.symmetrizer i) ^ (m * (n + 1))) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m • u := by
  rw [moduleBraidOperator, LinearEquiv.coe_ofLinearMap, stringLift_smul _ hM hgen hu he hnm,
    show (D.pairing lam (D.coroot i) - n).toNat = m by omega, smul_assoc]

/-- **The string formula for `Tᵢ⁻¹`**: `Tᵢ⁻¹ (Fᵢ^(m) u) = ((-1)^m qᵢ^(m(n+1)))⁻¹ Fᵢ^(n) u` for
`u ∈ M_λ` with `Eᵢ u = 0` and `n + m = ⟨λ, hᵢ⟩`. -/
theorem moduleBraidOperator_symm_quantumDividedPower_f_smul {lam : X} {u : M} {n m : ℕ}
    (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0)
    (hnm : D.pairing lam (D.coroot i) = n + m) :
    (moduleBraidOperator D q M i hM hgen).symm
        (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m • u) =
      ((-1) ^ m * (q ^ D.symmetrizer i) ^ (m * (n + 1)))⁻¹ •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u := by
  rw [LinearEquiv.symm_apply_eq, map_smul,
    moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he hnm,
    inv_smul_smul₀ (scalar_ne_zero hgen.ne_zero _ _)]

/-- `Tᵢ` maps `M_λ` into `M_(sᵢλ)`. -/
theorem moduleBraidOperator_mem_weightSpace {lam : X} {u : M} (hu : u ∈ weightSpace D q M lam) :
    moduleBraidOperator D q M i hM hgen u ∈ weightSpace D q M (D.reflection i lam) := by
  obtain ⟨us, hus, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hu
  rw [hus.eq_sum, map_finsuppSum]
  refine sum_mem fun n hn => ?_
  obtain ⟨m, hm⟩ := Int.le.dest (hus.le_pairing (Finsupp.mem_support_iff.mp hn))
  dsimp only
  rw [moduleBraidOperator_quantumDividedPower_f_smul hM hgen (hus.mem_weightSpace n)
    (hus.e_smul_eq_zero n) hm.symm]
  convert Submodule.smul_mem _ _
    (quantumDividedPower_f_smul_mem_weightSpace i (hus.mem_weightSpace n) m) using 2
  rw [D.pairing_add_nsmul_root_coroot_self] at hm
  rw [D.reflection_apply, show D.pairing lam (D.coroot i) = (m : ℤ) - n by omega]
  module

/-- `Tᵢ⁻¹` maps `M_λ` into `M_(sᵢλ)`. -/
theorem moduleBraidOperator_symm_mem_weightSpace {lam : X} {u : M}
    (hu : u ∈ weightSpace D q M lam) :
    (moduleBraidOperator D q M i hM hgen).symm u ∈ weightSpace D q M (D.reflection i lam) := by
  obtain ⟨us, hus, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hu
  rw [hus.eq_sum, map_finsuppSum]
  refine sum_mem fun m hm => ?_
  obtain ⟨n, hn⟩ := Int.le.dest (hus.le_pairing (Finsupp.mem_support_iff.mp hm))
  dsimp only
  rw [moduleBraidOperator_symm_quantumDividedPower_f_smul hM hgen (hus.mem_weightSpace m)
    (hus.e_smul_eq_zero m) (n := n) (by omega)]
  convert Submodule.smul_mem _ _
    (quantumDividedPower_f_smul_mem_weightSpace i (hus.mem_weightSpace m) n) using 2
  rw [D.pairing_add_nsmul_root_coroot_self] at hn
  rw [D.reflection_apply, show D.pairing lam (D.coroot i) = (n : ℤ) - m by omega]
  module

/-- **`Tᵢ` induces the simple reflection on weights**: `Tᵢ M_λ = M_(sᵢλ)`. -/
theorem map_moduleBraidOperator_weightSpace (lam : X) :
    (weightSpace D q M lam).map (moduleBraidOperator D q M i hM hgen).toLinearMap =
      weightSpace D q M (D.reflection i lam) := by
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact moduleBraidOperator_mem_weightSpace hM hgen hu
  · refine ⟨_, ?_, (moduleBraidOperator D q M i hM hgen).apply_symm_apply v⟩
    simpa using moduleBraidOperator_symm_mem_weightSpace hM hgen hv

private theorem braidTerm_scalar {t : K} (ht : t ≠ 0) {a b c d m : ℕ} (hb : b + d = a + m) :
    (-1) ^ b * t ^ ((a : ℤ) + c + (m - (d + c : ℕ)) - a * c) =
      (-1) ^ (c + m + (d + c)) * (-1) ^ a * (t ^ ((c : ℤ) + (m - (d + c : ℕ))) *
        t ^ ((a : ℤ) * ((d : ℕ) + 1 - (d + c : ℕ)))) := by
  congr 1
  · rw [← pow_add, show c + m + (d + c) + a = b + 2 * (d + c) by omega, pow_add, pow_mul]
    simp
  · rw [← zpow_add₀ ht]
    exact congrArg (t ^ ·) (by push_cast; ring)

include hM hgen in
/-- The term `(a, c)` of `moduleBraidOperator_eq_sum` on a string vector `Fᵢ^(n) u` is a multiple of
`Fᵢ^(m) u`, `n + m = ⟨λ, hᵢ⟩`. -/
private theorem braidTerm_smul {lam : X} {u : M} {n m : ℕ} (hu : u ∈ weightSpace D q M lam)
    (he : e D q i • u = 0) (hnm : D.pairing lam (D.coroot i) = n + m) (a c : ℕ) :
    (if 0 ≤ (a : ℤ) + c + (m - n) then
        ((-1) ^ ((a : ℤ) + c + (m - n)).toNat *
          (q ^ D.symmetrizer i) ^ ((a : ℤ) + c + (m - n) - a * c)) •
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) a •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) ((a : ℤ) + c + (m - n)).toNat •
          quantumDividedPower (q ^ D.symmetrizer i) (e D q i) c •
          quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u else 0) =
      (if c ≤ n then (-1) ^ (c + m + n) * (q ^ D.symmetrizer i) ^ ((c : ℤ) + (m - n)) *
          quantumBinomial (q ^ D.symmetrizer i) (c + m) c *
          ((-1) ^ a * (q ^ D.symmetrizer i) ^ ((a : ℤ) * ((n - c : ℕ) + 1 - n)) *
            quantumBinomial (q ^ D.symmetrizer i) n a *
            quantumBinomial (q ^ D.symmetrizer i) (a + m) (n - c)) else 0) •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m • u := by
  rcases lt_or_ge n c with hc | hc
  · have h0 : quantumDividedPower (q ^ D.symmetrizer i) (e D q i) c •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u = 0 := by
      rw [quantumDividedPower_def, quantumDividedPower_def, smul_assoc, smul_assoc,
        smul_comm (e D q i ^ c), e_pow_smul_f_pow_smul_eq_zero i he hc, smul_zero, smul_zero]
    simp [h0, show ¬c ≤ n by omega]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [ite_eq_left hc, Nat.add_sub_cancel]
  rcases lt_or_ge (a + m) d with hb | hb
  · rw [ite_eq_right (by omega), quantumBinomial_eq_zero_of_lt _ hb, mul_zero, mul_zero, zero_smul]
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' hb
  rw [ite_eq_left (by omega), show ((a : ℤ) + c + (m - (d + c : ℕ))).toNat = b by omega,
    quantumDividedPower_e_smul_quantumDividedPower_f_add_smul i hgen hu he (c := m)
      (by rw [hnm]; push_cast; ring), smul_comm _ (quantumBinomial _ (c + m) c),
    ← mul_smul (quantumDividedPower _ (f D q i) b),
    quantumDividedPower_mul_quantumDividedPower _ (quantumFactorial_ne_zero hgen _), smul_assoc,
    ← hb]
  have hbinom : quantumBinomial (q ^ D.symmetrizer i) (a + m) b =
      quantumBinomial (q ^ D.symmetrizer i) (a + m) d := by
    rw [← quantumBinomial_symm _ (show d ≤ a + m by omega)]
    congr 1
    omega
  rcases lt_or_ge (d + c) a with ha | ha
  · have h0 : quantumDividedPower (q ^ D.symmetrizer i) (f D q i) (a + m) • u = 0 := by
      have h := f_pow_smul_eq_zero_of_e_smul_eq_zero i hgen hu he
        (hM.exists_pow_f_smul_eq_zero rfl u)
      rw [quantumDividedPower_def, smul_assoc, pow_smul_eq_zero_of_le (by omega) h, smul_zero]
    simp [h0, quantumBinomial_eq_zero_of_lt _ ha]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ha
  rw [smul_comm (quantumDividedPower _ (e D q i) a), smul_comm (quantumDividedPower _ (e D q i) a),
    add_comm a m, quantumDividedPower_e_smul_quantumDividedPower_f_add_smul i hgen hu he (c := r)
      (by rw [hnm]; push_cast [hr]; ring), ← hr, add_comm m a, hbinom, smul_smul, smul_smul,
    smul_smul]
  congr 1
  rw [braidTerm_scalar hgen.ne_zero (by omega : b + d = a + m)]
  ring

/-- The scalars of `braidTerm_smul` add up to the scalar of the string formula. -/
private theorem sum_braidTerm {t : K} (ht : t ≠ 0) {n m N : ℕ} (hN : n < N) :
    ∑ a ∈ Finset.range N, ∑ c ∈ Finset.range N,
      (if c ≤ n then (-1) ^ (c + m + n) * t ^ ((c : ℤ) + (m - n)) * quantumBinomial t (c + m) c *
        ((-1) ^ a * t ^ ((a : ℤ) * ((n - c : ℕ) + 1 - n)) * quantumBinomial t n a *
          quantumBinomial t (a + m) (n - c)) else 0) = (-1) ^ m * t ^ (m * (n + 1)) := by
  have hinner (c : ℕ) : ∑ a ∈ Finset.range N, (-1 : K) ^ a *
      t ^ ((a : ℤ) * ((n - c : ℕ) + 1 - n)) * quantumBinomial t n a *
        quantumBinomial t (a + m) (n - c) =
      if n ≤ n - c then (-1) ^ n * t ^ (n * (m + 1)) * quantumBinomial t m (n - c - n) else 0 := by
    rw [← sum_neg_one_pow_mul_quantumBinomial_mul_quantumBinomial_add ht]
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hN) fun a _ ha => ?_).symm
    rw [quantumBinomial_eq_zero_of_lt t (by simpa using ha), mul_zero, zero_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp only [Nat.zero_le, ite_true, ← Finset.mul_sum, hinner]
    have h : t ^ ((m : ℤ) - n) * t ^ (n * (m + 1)) = t ^ (m * (n + 1)) := by
      rw [← zpow_natCast t (n * (m + 1)), ← zpow_natCast t (m * (n + 1)), ← zpow_add₀ ht]
      exact congrArg (t ^ ·) (by push_cast; ring)
    have hs : (-1 : K) ^ (m + n) * (-1) ^ n = (-1) ^ m := by
      rw [← pow_add, add_assoc, ← two_mul, pow_add, pow_mul]
      simp
    simp only [Nat.sub_zero, le_refl, ite_true, Nat.sub_self, quantumBinomial_zero_right, zero_add,
      Nat.cast_zero, mul_one]
    rw [← h, ← hs]
    ring
  · intro c _ hc
    split_ifs with hcn
    · rw [← Finset.mul_sum, hinner, ite_eq_right (by omega), mul_zero]
    · exact Finset.sum_const_zero
  · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h

/-- **Lusztig's formula for `Tᵢ`** on a vector `v ∈ M_λ`, `p = ⟨λ, hᵢ⟩`:
`Tᵢ v = Σ (-1)^b qᵢ^(b - ac) Eᵢ^(a) Fᵢ^(b) Eᵢ^(c) v`, over `a, b, c ≥ 0` with `a - b + c = -p`. The
sum may be cut off at `a, c < N` for any `N` with `Eᵢᴺ v = 0`. -/
theorem moduleBraidOperator_eq_sum {lam : X} {v : M} (hv : v ∈ weightSpace D q M lam) {N : ℕ}
    (hN : e D q i ^ N • v = 0) :
    moduleBraidOperator D q M i hM hgen v =
      ∑ a ∈ Finset.range N, ∑ c ∈ Finset.range N,
        if 0 ≤ (a : ℤ) + c + D.pairing lam (D.coroot i) then
          ((-1) ^ ((a : ℤ) + c + D.pairing lam (D.coroot i)).toNat *
            (q ^ D.symmetrizer i) ^ ((a : ℤ) + c + D.pairing lam (D.coroot i) - a * c)) •
            quantumDividedPower (q ^ D.symmetrizer i) (e D q i) a •
            quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
              ((a : ℤ) + c + D.pairing lam (D.coroot i)).toNat •
            quantumDividedPower (q ^ D.symmetrizer i) (e D q i) c • v
        else 0 := by
  obtain ⟨us, hus, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hv
  have hlt {n : ℕ} (hn : us n ≠ 0) : n < N := by
    by_contra h
    exact hn (hus.eq_zero_of_e_pow_smul_eq_zero hgen hN (not_lt.mp h))
  have hterm (P : Prop) [Decidable P] (r : K) (x y z : QuantizedEnvelopingAlgebra D q) :
      (if P then r • x • y • z • v else 0) = ∑ n ∈ us.support, if P then r • x • y • z •
        quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • us n else 0 := by
    split_ifs
    · conv_lhs => rw [hus.eq_sum]
      simp only [Finsupp.sum, Finset.smul_sum]
    · exact Finset.sum_const_zero.symm
  simp only [hterm]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  conv_lhs => rw [hus.eq_sum, map_finsuppSum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn := Finsupp.mem_support_iff.mp hn
  obtain ⟨m, hm⟩ := Int.le.dest (hus.le_pairing hn)
  have hp : D.pairing lam (D.coroot i) = (m : ℤ) - n := by
    rw [D.pairing_add_nsmul_root_coroot_self] at hm
    omega
  simp only [hp, braidTerm_smul hM hgen (hus.mem_weightSpace n) (hus.e_smul_eq_zero n) hm.symm,
    ← Finset.sum_smul]
  rw [sum_braidTerm hgen.ne_zero (hlt hn), moduleBraidOperator_quantumDividedPower_f_smul hM hgen
    (hus.mem_weightSpace n) (hus.e_smul_eq_zero n) hm.symm]

/-- **Naturality**: `Tᵢ` commutes with `U`-linear maps. -/
theorem map_moduleBraidOperator {N : Type*} [AddCommGroup N] [Module K N]
    [Module (QuantizedEnvelopingAlgebra D q) N] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
    (hN : IsIntegrableAlong D q N {i}) (g : M →ₗ[QuantizedEnvelopingAlgebra D q] N) (m : M) :
    g (moduleBraidOperator D q M i hM hgen m) = moduleBraidOperator D q N i hN hgen (g m) := by
  suffices h : g.restrictScalars K ∘ₗ (moduleBraidOperator D q M i hM hgen).toLinearMap =
      (moduleBraidOperator D q N i hN hgen).toLinearMap ∘ₗ g.restrictScalars K from
    LinearMap.congr_fun h m
  refine hM.linearMap_ext hgen fun lam u n m hu he hnm => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.restrictScalars_apply]
  rw [moduleBraidOperator_quantumDividedPower_f_smul hM hgen hu he hnm, g.map_smul_of_tower,
    map_smul, map_smul, moduleBraidOperator_quantumDividedPower_f_smul hN hgen
      (map_mem_weightSpace g hu) (by rw [← map_smul, he, map_zero]) hnm]

end

end TauCeti.QuantizedEnvelopingAlgebra
