/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Linear maps defined on strings

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q` which is integrable along an index
`i`, with `qᵢ = q^(dᵢ)` generic. By the string decomposition, `M` is spanned by the vectors
`Fᵢ^(n) u` with `u ∈ M_λ`, `Eᵢ u = 0` and `n ≤ ⟨λ, hᵢ⟩`. A `K`-linear map out of `M` is determined
by its values on these vectors, and for linear maps `G λ n : M → P` there is one sending each
`Fᵢ^(n) u` to `G λ n u`. In particular there are linear maps which reverse the strings, sending
`Fᵢ^(n) u` to a multiple of `Fᵢ^(m) u` with `n + m = ⟨λ, hᵢ⟩`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.stringLift`: the linear map with prescribed values on the
  vectors `Fᵢ^(n) u`.
* `TauCeti.QuantizedEnvelopingAlgebra.stringReversal`: the linear map sending `Fᵢ^(n) u` to
  `r n m • Fᵢ^(m) u`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrableAlong.linearMap_ext`: a linear map on `M` is
  determined by its values on the vectors `Fᵢ^(n) u`.
* `TauCeti.QuantizedEnvelopingAlgebra.stringLift_quantumDividedPower_f_smul`: the values of
  `stringLift`.
* `TauCeti.QuantizedEnvelopingAlgebra.stringReversal_comp_stringReversal`: string reversals with
  inverse coefficients are inverse to each other.
* `TauCeti.QuantizedEnvelopingAlgebra.stringReversal_mem_weightSpace`: string reversals reflect
  weights.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), §1.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 5.
-/

public section

open Module DirectSum

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}
  {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] {i : ι}
  {P : Type*} [AddCommMonoid P] [Module K P]

/-- Two linear maps on a module integrable along `i` agree as soon as they agree on the vectors
`Fᵢ^(n) u` with `u ∈ M_λ`, `Eᵢ u = 0` and `n + m = ⟨λ, hᵢ⟩` for some `m : ℕ`, for generic `qᵢ`. -/
theorem IsIntegrableAlong.linearMap_ext (hM : IsIntegrableAlong D q M {i})
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {g h : M →ₗ[K] P}
    (H : ∀ (lam : X) (u : M) (n m : ℕ), u ∈ weightSpace D q M lam → e D q i • u = 0 →
      D.pairing lam (D.coroot i) = n + m →
      g (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u) =
        h (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u)) : g = h := by
  refine Submodule.hom_ext_of_iSup_eq_top (isTypeOneWeightModule_iff.mp hM.isTypeOneWeightModule)
    fun lam u hu => ?_
  obtain ⟨us, hus, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hu
  rw [hus.eq_sum, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun n hn => ?_
  obtain ⟨m, hm⟩ := Int.le.dest (hus.le_pairing (Finsupp.mem_support_iff.mp hn))
  exact H _ _ n m (hus.mem_weightSpace n) (hus.e_smul_eq_zero n) hm.symm

variable (G : X → ℕ → M →ₗ[K] P) (hM : IsIntegrableAlong D q M {i})
  (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- The string decomposition of the vectors of `M_λ`, as a linear map. -/
private noncomputable def strings (lam : X) : weightSpace D q M lam →ₗ[K] ℕ →₀ M where
  toFun u := (hM.existsUnique_isStringDecomposition_f rfl hgen u.property).choose
  map_add' u v :=
    (hM.existsUnique_isStringDecomposition_f rfl hgen (u + v).property).choose_eq_iff.mpr <|
      (hM.existsUnique_isStringDecomposition_f rfl hgen u.property).choose_spec.1.add
        (hM.existsUnique_isStringDecomposition_f rfl hgen v.property).choose_spec.1
  map_smul' c u :=
    (hM.existsUnique_isStringDecomposition_f rfl hgen (c • u).property).choose_eq_iff.mpr <|
      (hM.existsUnique_isStringDecomposition_f rfl hgen u.property).choose_spec.1.smul c

private theorem strings_eq {lam : X} {u : weightSpace D q M lam} {us : ℕ →₀ M}
    (h : IsStringDecomposition D q i (f D q i) lam (u : M) us) : strings hM hgen lam u = us :=
  (hM.existsUnique_isStringDecomposition_f rfl hgen u.property).choose_eq_iff.mpr h

open scoped Classical in
/-- The linear map on a module integrable along `i`, for generic `qᵢ`, sending `Fᵢ^(n) u` to
`G λ n u` for `u ∈ M_λ` with `Eᵢ u = 0` and `n ≤ ⟨λ, hᵢ⟩`
(`stringLift_quantumDividedPower_f_smul`). -/
noncomputable def stringLift : M →ₗ[K] P :=
  toModule K X P (fun lam => Finsupp.lsum K (fun n => G (lam + n • D.root i) n) ∘ₗ
    strings hM hgen lam) ∘ₗ
    (LinearEquiv.ofBijective (coeLinearMap (weightSpace D q M))
      (hM.isTypeOneWeightModule.isInternal_weightSpace hgen.of_pow)).symm.toLinearMap

/-- `stringLift G` sends `Fᵢ^(n) u` to `G λ n u` when `u ∈ M_λ`, `Eᵢ u = 0` and
`n ≤ ⟨λ, hᵢ⟩`. -/
theorem stringLift_quantumDividedPower_f_smul {lam : X} {u : M} {n : ℕ}
    (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0)
    (hn : (n : ℤ) ≤ D.pairing lam (D.coroot i)) :
    stringLift G hM hgen (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u) =
      G lam n u := by
  classical
  have hlam : lam - n • D.root i + n • D.root i = lam := sub_add_cancel _ _
  have hv := quantumDividedPower_f_smul_mem_weightSpace hu i n (q ^ D.symmetrizer i)
  have hdec : IsStringDecomposition D q i (f D q i) (lam - n • D.root i)
      (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u) (Finsupp.single n u) :=
    isStringDecomposition_single (by rwa [hlam]) he fun _ => by rwa [hlam]
  have hint := hM.isTypeOneWeightModule.isInternal_weightSpace hgen.of_pow
  rw [stringLift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    hint.ofBijective_coeLinearMap_symm_eq_lof hv, toModule_lof,
    LinearMap.comp_apply, strings_eq hM hgen hdec, Finsupp.lsum_single, hlam]

/-! ### Reversing strings -/

section StringReversal

variable (r s : ℕ → ℕ → K)

/-- The linear map on a module integrable along `i`, for generic `qᵢ`, sending `Fᵢ^(n) u` to
`r n m • Fᵢ^(m) u` for `u ∈ M_λ` with `Eᵢ u = 0` and `n + m = ⟨λ, hᵢ⟩`
(`stringReversal_quantumDividedPower_f_smul`). -/
noncomputable def stringReversal : M →ₗ[K] M :=
  stringLift (fun lam n => r n (D.pairing lam (D.coroot i) - n).toNat •
    Algebra.lsmul K K M (quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
      (D.pairing lam (D.coroot i) - n).toNat)) hM hgen

/-- `stringReversal r` sends `Fᵢ^(n) u` to `r n m • Fᵢ^(m) u` when `u ∈ M_λ`, `Eᵢ u = 0` and
`n + m = ⟨λ, hᵢ⟩`. -/
theorem stringReversal_quantumDividedPower_f_smul {lam : X} {u : M} {n m : ℕ}
    (hu : u ∈ weightSpace D q M lam) (he : e D q i • u = 0)
    (hnm : D.pairing lam (D.coroot i) = n + m) :
    stringReversal hM hgen r (quantumDividedPower (q ^ D.symmetrizer i) (f D q i) n • u) =
      r n m • quantumDividedPower (q ^ D.symmetrizer i) (f D q i) m • u := by
  rw [stringReversal, stringLift_quantumDividedPower_f_smul _ hM hgen hu he (by omega),
    show (D.pairing lam (D.coroot i) - n).toNat = m by omega, LinearMap.smul_apply,
    Algebra.lsmul_coe]

/-- Reversing strings with coefficients `r` and then with coefficients `s` is the identity, if
`r n m * s m n = 1` for all `n` and `m`. -/
theorem stringReversal_comp_stringReversal (hrs : ∀ n m, r n m * s m n = 1) :
    stringReversal hM hgen s ∘ₗ stringReversal hM hgen r = LinearMap.id :=
  hM.linearMap_ext hgen fun lam u n m hu he hnm => by
    rw [LinearMap.comp_apply, stringReversal_quantumDividedPower_f_smul hM hgen r hu he hnm,
      map_smul, stringReversal_quantumDividedPower_f_smul hM hgen s hu he (n := m) (m := n)
        (by omega), smul_smul, hrs, one_smul, LinearMap.id_apply]

/-- Reversing strings reflects weights, whatever the coefficients. -/
theorem stringReversal_mem_weightSpace {lam : X} {u : M}
    (hu : u ∈ weightSpace D q M lam) :
    stringReversal hM hgen r u ∈ weightSpace D q M (D.reflection i lam) := by
  obtain ⟨us, hus, _⟩ := hM.existsUnique_isStringDecomposition_f rfl hgen hu
  rw [hus.eq_sum, map_finsuppSum]
  refine sum_mem fun n hn => ?_
  obtain ⟨m, hm⟩ := Int.le.dest (hus.le_pairing (Finsupp.mem_support_iff.mp hn))
  dsimp only
  rw [stringReversal_quantumDividedPower_f_smul hM hgen r (hus.mem_weightSpace n)
    (hus.e_smul_eq_zero n) hm.symm]
  convert Submodule.smul_mem _ _
    (quantumDividedPower_f_smul_mem_weightSpace (hus.mem_weightSpace n) i m _) using 2
  rw [D.pairing_add_nsmul_root_coroot_self] at hm
  rw [D.reflection_apply, show D.pairing lam (D.coroot i) = (m : ℤ) - n by omega]
  module

end StringReversal

end TauCeti.QuantizedEnvelopingAlgebra
