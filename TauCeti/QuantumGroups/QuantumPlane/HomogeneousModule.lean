/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.QuantumGroups.QuantumPlane.CartanDatum
public import TauCeti.QuantumGroups.QuantumPlane.Grading

import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Algebra.Algebra.Tower
import TauCeti.LinearAlgebra.End.Restrict

/-!
# The homogeneous parts of the quantum plane as modules

Let `D` be a Cartan datum with one simple root `α = αᵢ`, `ω` a weight with `⟨ω, hᵢ⟩ = 1`, and
`q ≠ 0` in a field `K`; write `t = q^(dᵢ)`. The action of `U = QuantizedEnvelopingAlgebra D q` on
the quantum plane `K⟨x, y⟩ / (x y - t y x)` preserves the total degree. This file studies the
representation of `U` on the degree-`n` part, with its basis of monomials
`w_j = y^j x^(n - j)`, `0 ≤ j ≤ n` (`TauCeti.QuantumPlane.homogeneousBasis`):

* `E w_j = [j]_t w_(j - 1)`, `F w_j = [n - j]_t w_(j + 1)`, and `w_j` has weight `nω - jα`;
* `E^(r) w_j = [j choose r]_t w_(j - r)` and `F^(r) w_j = [n - j choose r]_t w_(j + r)` for the
  divided powers, when `[r]_t! ≠ 0`;
* it is simple if and only if `[n]_t! ≠ 0`; this holds for every `n` when `q` is generic;
* when `[n]_t! ≠ 0`, it is the module `V(nω)`
  (`TauCeti.QuantizedEnvelopingAlgebra.IrreducibleIntegrable`), with highest-weight vector `x^n`.

The weight `ω` and the proof that `q ≠ 0` are not determined by the degree-`n` part as a type. So
the module structure is a definition, `TauCeti.QuantumPlane.homogeneousModule`, and not an instance;
statements that need it introduce it with `let`.

## Main definitions

* `TauCeti.QuantumPlane.homogeneousAction`: the representation of `U` on the degree-`n` part.
* `TauCeti.QuantumPlane.homogeneousModule`: the corresponding `U`-module structure.
* `TauCeti.QuantumPlane.ofIrreducibleIntegrable`: the map from `V(nω)` to the degree-`n` part, for
  every `q ≠ 0`.
* `TauCeti.QuantumPlane.irreducibleIntegrableEquiv`: it is an isomorphism when `[n]_t! ≠ 0`.

## Main results

* `TauCeti.QuantumPlane.action_mem_homogeneousSubmodule`: the action preserves the total degree.
* `TauCeti.QuantumPlane.homogeneousBasis_mem_weightSpace`: the weights of the monomials.
* `TauCeti.QuantumPlane.isSimpleModule_homogeneousSubmodule_iff`: it is simple if and only if
  `[n]_t! ≠ 0`.

The proof that the module is simple when `[n]_t! ≠ 0` follows that for the ladder modules of
`U_q(sl₂)` in `TauCeti.QuantumGroups.UqSl2.LadderModule.Basic`
(`TauCeti.UqSl2.LadderModule.isSimpleModule`): a power of `E` sends a nonzero vector to a nonzero
multiple of `x^n`, and the powers of `F` recover every monomial from `x^n`.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Chapter VII, Section 3.
-/

public section

noncomputable section

open Module

namespace TauCeti.QuantumPlane

open QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {i : ι} {ω : X}

variable [Subsingleton ι] (hq : q ≠ 0) (hω : D.coweight ω i = 1)

/-! ### The representation on the degree-`n` part -/

/-- The action of the quantized enveloping algebra on the quantum plane preserves the total
degree. -/
theorem action_mem_homogeneousSubmodule {n : ℕ} (u : QuantizedEnvelopingAlgebra D q)
    {a : QuantumPlane (q ^ D.symmetrizer i)} (ha : a ∈ homogeneousSubmodule _ n) :
    (datumModuleAlgebra hq hω).action u a ∈ homogeneousSubmodule _ n := by
  let _ := Module.compHom (QuantumPlane (q ^ D.symmetrizer i))
    (datumModuleAlgebra hq hω).action.toRingHom
  have _ := (datumModuleAlgebra hq hω).action.isScalarTower_compHom
    (M := QuantumPlane (q ^ D.symmetrizer i))
  have hsmul (u : QuantizedEnvelopingAlgebra D q) (a : QuantumPlane (q ^ D.symmetrizer i)) :
      u • a = (datumModuleAlgebra hq hω).action u a := MulAction.compHom_smul_def _ _ _
  have hmem {p : ℕ × ℕ} (hp : p.1 + p.2 = n) (c : K) :
      c • basis (q ^ D.symmetrizer i) p ∈ Submodule.span K
        (basis (q ^ D.symmetrizer i) '' {p : ℕ × ℕ | p.1 + p.2 = n}) :=
    Submodule.smul_mem _ c ((basis _).self_mem_span_image.mpr (Set.mem_ofPred.mpr hp))
  rw [homogeneousSubmodule_eq_span] at ha ⊢
  rw [← hsmul]
  refine smul_mem_span_of_generators ?_ ?_ ?_ u ha
  · rintro l _ ⟨⟨j, k⟩, hjk, rfl⟩
    rw [Set.mem_ofPred_eq] at hjk
    rw [hsmul, datumModuleAlgebra_e_basis]
    rcases j with _ | j
    · simp
    · exact hmem (by simp only at hjk ⊢; omega) _
  · rintro l _ ⟨⟨j, k⟩, hjk, rfl⟩
    rw [Set.mem_ofPred_eq] at hjk
    rw [hsmul, datumModuleAlgebra_f_basis]
    rcases k with _ | k
    · simp
    · exact hmem (by simp only at hjk ⊢; omega) _
  · rintro μ _ ⟨p, hp, rfl⟩
    rw [Set.mem_ofPred_eq] at hp
    rw [hsmul, datumModuleAlgebra_k_basis]
    exact hmem hp _

variable (n : ℕ)

/-- The representation of `QuantizedEnvelopingAlgebra D q` on the degree-`n` part of the quantum
plane with parameter `q^(dᵢ)`, for a datum with one simple root `αᵢ`, a weight `ω` with
`⟨ω, hᵢ⟩ = 1` and `q ≠ 0`: the restriction of `TauCeti.QuantumPlane.datumModuleAlgebra`. -/
def homogeneousAction :
    QuantizedEnvelopingAlgebra D q →ₐ[K] End K (homogeneousSubmodule (q ^ D.symmetrizer i) n) :=
  (datumModuleAlgebra hq hω).action.restrictEnd _ fun u _ ha =>
    action_mem_homogeneousSubmodule hq hω u ha

@[simp]
theorem coe_homogeneousAction_apply (u : QuantizedEnvelopingAlgebra D q)
    (a : homogeneousSubmodule (q ^ D.symmetrizer i) n) :
    (homogeneousAction hq hω n u a : QuantumPlane (q ^ D.symmetrizer i)) =
      (datumModuleAlgebra hq hω).action u a := by
  rw [homogeneousAction, AlgHom.coe_restrictEnd_apply]

variable {n}

/-- `E w_j = [j] w_(j - 1)`; this vanishes when `j = 0`. -/
@[simp]
theorem homogeneousAction_e_basis (l : ι) (j : Fin (n + 1)) :
    homogeneousAction hq hω n (e D q l) (homogeneousBasis _ n j) =
      quantumInteger (q ^ D.symmetrizer i) (j : ℕ) •
        homogeneousBasis _ n ⟨j - 1, (j.val.sub_le 1).trans_lt j.isLt⟩ := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, Submodule.coe_smul, coe_homogeneousBasis_eq_basis,
    coe_homogeneousBasis_eq_basis, datumModuleAlgebra_e_basis]
  rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
  · simp [h]
  · rw [show n - (j : ℕ) + 1 = n - ((j : ℕ) - 1) by have := j.is_le; omega]

/-- `F w_j = [n - j] w_(j + 1)` for `j < n`. -/
@[simp]
theorem homogeneousAction_f_basis (l : ι) {j : ℕ} (hj : j < n) :
    homogeneousAction hq hω n (f D q l) (homogeneousBasis _ n ⟨j, hj.trans n.lt_succ_self⟩) =
      quantumInteger (q ^ D.symmetrizer i) (n - j : ℕ) •
        homogeneousBasis _ n ⟨j + 1, Nat.succ_lt_succ hj⟩ := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, Submodule.coe_smul, coe_homogeneousBasis_eq_basis,
    coe_homogeneousBasis_eq_basis, datumModuleAlgebra_f_basis, Nat.sub_sub]

/-- `F w_n = 0`. -/
@[simp]
theorem homogeneousAction_f_basis_last (l : ι) :
    homogeneousAction hq hω n (f D q l) (homogeneousBasis _ n (Fin.last n)) = 0 := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, coe_homogeneousBasis_eq_basis, datumModuleAlgebra_f_basis]
  simp

/-- `K_μ` scales `w_j` by `q^⟨nω - jαᵢ, μ⟩`. -/
@[simp]
theorem homogeneousAction_k_basis (μ : Y) (j : Fin (n + 1)) :
    homogeneousAction hq hω n (k D q μ) (homogeneousBasis _ n j) =
      q ^ D.pairing (n • ω - (j : ℕ) • D.root i) μ • homogeneousBasis _ n j := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, Submodule.coe_smul, coe_homogeneousBasis_eq_basis,
    datumModuleAlgebra_k_basis, monomialWeight_def, smul_sub, add_sub, ← add_smul,
    Nat.sub_add_cancel j.is_le]

/-- `Kᵢ w_j = t^(n - 2j) w_j`, for `t = q^(dᵢ)`. -/
@[simp]
theorem homogeneousAction_simpleK_basis (l : ι) (j : Fin (n + 1)) :
    homogeneousAction hq hω n (simpleK D q l) (homogeneousBasis _ n j) =
      (q ^ D.symmetrizer i) ^ ((n : ℤ) - 2 * (j : ℕ)) • homogeneousBasis _ n j := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, Submodule.coe_smul, coe_homogeneousBasis_eq_basis,
    datumModuleAlgebra_simpleK_basis]
  congr 2
  have := j.is_le
  omega

/-- `Kᵢ⁻¹ w_j = t^(2j - n) w_j`, for `t = q^(dᵢ)`. -/
@[simp]
theorem homogeneousAction_simpleKInv_basis (l : ι) (j : Fin (n + 1)) :
    homogeneousAction hq hω n (simpleKInv D q l) (homogeneousBasis _ n j) =
      (q ^ D.symmetrizer i) ^ (2 * (j : ℕ) - (n : ℤ)) • homogeneousBasis _ n j := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, Submodule.coe_smul, coe_homogeneousBasis_eq_basis,
    datumModuleAlgebra_simpleKInv_basis]
  congr 2
  have := j.is_le
  omega

/-- `E^r w_j = [r]! [j choose r] w_(j - r)`; this vanishes when `j < r`. -/
theorem homogeneousAction_e_pow_basis (l : ι) (r : ℕ) (j : Fin (n + 1)) :
    homogeneousAction hq hω n (e D q l ^ r) (homogeneousBasis _ n j) =
      (quantumFactorial (q ^ D.symmetrizer i) r * quantumBinomial (q ^ D.symmetrizer i) j r) •
        homogeneousBasis _ n ⟨j - r, (j.val.sub_le r).trans_lt j.isLt⟩ := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, Submodule.coe_smul, coe_homogeneousBasis_eq_basis,
    coe_homogeneousBasis_eq_basis, datumModuleAlgebra_e_pow_basis]
  rcases lt_or_ge (j : ℕ) r with h | h
  · rw [quantumBinomial_eq_zero_of_lt _ h, mul_zero, zero_smul, zero_smul]
  · rw [show n - (j : ℕ) + r = n - ((j : ℕ) - r) by have := j.is_le; omega]

/-- `F^r w_j = [r]! [n - j choose r] w_(j + r)` for `j + r ≤ n`. -/
theorem homogeneousAction_f_pow_basis (l : ι) {r j : ℕ} (h : j + r ≤ n) :
    homogeneousAction hq hω n (f D q l ^ r)
        (homogeneousBasis _ n ⟨j, Nat.lt_succ_of_le ((j.le_add_right r).trans h)⟩) =
      (quantumFactorial (q ^ D.symmetrizer i) r *
        quantumBinomial (q ^ D.symmetrizer i) (n - j) r) •
        homogeneousBasis _ n ⟨j + r, Nat.lt_succ_of_le h⟩ := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, Submodule.coe_smul, coe_homogeneousBasis_eq_basis,
    coe_homogeneousBasis_eq_basis, datumModuleAlgebra_f_pow_basis, Nat.sub_sub]

/-- `F^r w_j = 0` for `n < j + r`. -/
theorem homogeneousAction_f_pow_basis_of_lt (l : ι) {r : ℕ} {j : Fin (n + 1)} (h : n < j + r) :
    homogeneousAction hq hω n (f D q l ^ r) (homogeneousBasis _ n j) = 0 := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, coe_homogeneousBasis_eq_basis, datumModuleAlgebra_f_pow_basis,
    quantumBinomial_eq_zero_of_lt _ (Nat.sub_lt_left_of_lt_add j.is_le h), mul_zero, zero_smul,
    ZeroMemClass.coe_zero]

/-- `E^(r) w_j = [j choose r] w_(j - r)`, when `[r]! ≠ 0`; this vanishes when `j < r`. -/
theorem homogeneousAction_quantumDividedPower_e_basis (l : ι) {r : ℕ}
    (hr : quantumFactorial (q ^ D.symmetrizer i) r ≠ 0) (j : Fin (n + 1)) :
    homogeneousAction hq hω n (quantumDividedPower (q ^ D.symmetrizer i) (e D q l) r)
        (homogeneousBasis _ n j) =
      quantumBinomial (q ^ D.symmetrizer i) j r •
        homogeneousBasis _ n ⟨j - r, (j.val.sub_le r).trans_lt j.isLt⟩ := by
  rw [quantumDividedPower_def, map_smul, LinearMap.smul_apply, homogeneousAction_e_pow_basis,
    smul_smul, inv_mul_cancel_left₀ hr]

/-- `F^(r) w_j = [n - j choose r] w_(j + r)` for `j + r ≤ n`, when `[r]! ≠ 0`. -/
theorem homogeneousAction_quantumDividedPower_f_basis (l : ι) {r j : ℕ}
    (hr : quantumFactorial (q ^ D.symmetrizer i) r ≠ 0) (h : j + r ≤ n) :
    homogeneousAction hq hω n (quantumDividedPower (q ^ D.symmetrizer i) (f D q l) r)
        (homogeneousBasis _ n ⟨j, Nat.lt_succ_of_le ((j.le_add_right r).trans h)⟩) =
      quantumBinomial (q ^ D.symmetrizer i) (n - j) r •
        homogeneousBasis _ n ⟨j + r, Nat.lt_succ_of_le h⟩ := by
  rw [quantumDividedPower_def, map_smul, LinearMap.smul_apply,
    homogeneousAction_f_pow_basis hq hω l h, smul_smul, inv_mul_cancel_left₀ hr]

/-- `F^(r) w_j = 0` for `n < j + r`. -/
theorem homogeneousAction_quantumDividedPower_f_basis_of_lt (l : ι) {r : ℕ} {j : Fin (n + 1)}
    (h : n < j + r) :
    homogeneousAction hq hω n (quantumDividedPower (q ^ D.symmetrizer i) (f D q l) r)
      (homogeneousBasis _ n j) = 0 := by
  rw [quantumDividedPower_def, map_smul, LinearMap.smul_apply,
    homogeneousAction_f_pow_basis_of_lt hq hω l h, smul_zero]

/-! ### The module structure -/

variable (n) in
/-- The degree-`n` part of the quantum plane as a module over `QuantizedEnvelopingAlgebra D q`,
through `TauCeti.QuantumPlane.homogeneousAction`. This is not an instance, since `ω` cannot be found
from the type. -/
@[instance_reducible]
def homogeneousModule :
    Module (QuantizedEnvelopingAlgebra D q) (homogeneousSubmodule (q ^ D.symmetrizer i) n) :=
  Module.compHom _ (homogeneousAction hq hω n).toRingHom

/-- The module structure `TauCeti.QuantumPlane.homogeneousModule` is the action
`TauCeti.QuantumPlane.homogeneousAction`. -/
@[simp]
theorem homogeneousModule_smul (u : QuantizedEnvelopingAlgebra D q)
    (a : homogeneousSubmodule (q ^ D.symmetrizer i) n) :
    let _ := homogeneousModule hq hω n
    u • a = homogeneousAction hq hω n u a :=
  MulAction.compHom_smul_def _ _ _

/-- The module structure `TauCeti.QuantumPlane.homogeneousModule` is compatible with the scalars
in `K`. -/
theorem isScalarTower_homogeneousModule :
    let _ := homogeneousModule hq hω n
    IsScalarTower K (QuantizedEnvelopingAlgebra D q)
      (homogeneousSubmodule (q ^ D.symmetrizer i) n) :=
  (homogeneousAction hq hω n).isScalarTower_compHom

/-- The monomial `w_j = y^j x^(n - j)` has weight `nω - jαᵢ`. -/
theorem homogeneousBasis_mem_weightSpace (j : Fin (n + 1)) :
    let _ := homogeneousModule hq hω n
    have _ := isScalarTower_homogeneousModule hq hω (n := n)
    homogeneousBasis _ n j ∈ weightSpace D q (homogeneousSubmodule (q ^ D.symmetrizer i) n)
      (n • ω - (j : ℕ) • D.root i) := by
  intro _ _
  refine mem_weightSpace.mpr fun μ => ?_
  rw [homogeneousModule_smul, homogeneousAction_k_basis]

/-! ### Simplicity -/

section Simple

variable {S : Submodule K (homogeneousSubmodule (q ^ D.symmetrizer i) n)}

/-- A nonzero stable subspace contains `w_0 = x^n`, when `[n]! ≠ 0`. -/
private theorem basis_zero_mem (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0)
    (hS : ∀ u, ∀ a ∈ S, homogeneousAction hq hω n u a ∈ S) (h0 : S ≠ ⊥) :
    homogeneousBasis _ n 0 ∈ S := by
  obtain ⟨v, hv, hv0⟩ := S.ne_bot_iff.mp h0
  set b := homogeneousBasis (q ^ D.symmetrizer i) n
  have hsupp : (b.repr v).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (b.repr.map_ne_zero_iff.mpr hv0)
  -- Apply `E^j`, where `w_j` is the last monomial occurring in `v`.
  set j := (b.repr v).support.max' hsupp
  have hj : b.repr v j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
  have hev : homogeneousAction hq hω n (e D q i ^ (j : ℕ)) v =
      (b.repr v j * quantumFactorial (q ^ D.symmetrizer i) j) • b 0 := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    rw [Finset.sum_eq_single j]
    · have h0 : (⟨j - j, (j.val.sub_le j).trans_lt j.isLt⟩ : Fin (n + 1)) = 0 :=
        Fin.ext (Nat.sub_self _)
      rw [map_smul, homogeneousAction_e_pow_basis, quantumBinomial_self, mul_one, smul_smul, h0]
    · intro m _ hm
      rcases lt_or_gt_of_ne hm with h | h
      · rw [map_smul, homogeneousAction_e_pow_basis, quantumBinomial_eq_zero_of_lt _ h, mul_zero,
          zero_smul, smul_zero]
      · rw [Finsupp.notMem_support_iff.mp fun hmem => not_le.mpr h (Finset.le_max' _ m hmem),
          zero_smul, map_zero]
    · simp
  have hc : b.repr v j * quantumFactorial (q ^ D.symmetrizer i) j ≠ 0 :=
    mul_ne_zero hj (quantumFactorial_ne_zero_of_le j.is_le hn)
  exact (S.smul_mem_iff hc).mp (hev ▸ hS _ v hv)

/-- When `[n]! ≠ 0`, a stable subspace containing `w_0 = x^n` is the whole degree-`n` part. -/
private theorem eq_top_of_basis_zero_mem (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0)
    (hS : ∀ u, ∀ a ∈ S, homogeneousAction hq hω n u a ∈ S)
    (h0 : homogeneousBasis _ n 0 ∈ S) : S = ⊤ := by
  refine (Submodule.eq_top_iff_forall_basis_mem (homogeneousBasis _ n)).mpr fun j => ?_
  have hc := left_ne_zero_of_mul <|
    (quantumBinomial_mul_quantumFactorial_mul_quantumFactorial _ j.is_le).trans_ne hn
  rw [mul_comm] at hc
  have hj := homogeneousAction_f_pow_basis hq hω i (j := 0) (r := j) (by simpa using j.is_le)
  simp only [Fin.mk_zero', Nat.sub_zero, zero_add] at hj
  exact (S.smul_mem_iff hc).mp (hj ▸ hS (f D q i ^ (j : ℕ)) _ h0)

/-- When `[s] = 0` with `s ≤ n`, the vectors `w_j` with `j ≤ n - s` span a stable subspace. -/
private theorem homogeneousAction_mem_span {s : ℕ} (hsn : s ≤ n)
    (h0 : quantumInteger (q ^ D.symmetrizer i) s = 0) (u : QuantizedEnvelopingAlgebra D q)
    {a : homogeneousSubmodule (q ^ D.symmetrizer i) n}
    (ha : a ∈ Submodule.span K (homogeneousBasis _ n '' {j | (j : ℕ) ≤ n - s})) :
    homogeneousAction hq hω n u a ∈
      Submodule.span K (homogeneousBasis _ n '' {j | (j : ℕ) ≤ n - s}) := by
  let _ := homogeneousModule hq hω n
  have _ := isScalarTower_homogeneousModule hq hω (n := n)
  have hmem {j : Fin (n + 1)} (hj : (j : ℕ) ≤ n - s) (c : K) :
      c • homogeneousBasis (q ^ D.symmetrizer i) n j ∈
        Submodule.span K (homogeneousBasis _ n '' {j | (j : ℕ) ≤ n - s}) :=
    Submodule.smul_mem _ c ((homogeneousBasis _ n).self_mem_span_image.mpr (Set.mem_ofPred.mpr hj))
  rw [← homogeneousModule_smul]
  refine smul_mem_span_of_generators ?_ ?_ ?_ u ha
  · rintro l _ ⟨j, hj, rfl⟩
    rw [Set.mem_ofPred_eq] at hj
    rw [homogeneousModule_smul, homogeneousAction_e_basis]
    exact hmem ((j.val.sub_le 1).trans hj) _
  · rintro l _ ⟨j, hj, rfl⟩
    rw [Set.mem_ofPred_eq] at hj
    rw [homogeneousModule_smul]
    rcases j.is_le.eq_or_lt with hjn | hjn
    · obtain rfl : j = Fin.last n := Fin.ext hjn
      rw [homogeneousAction_f_basis_last]
      exact Submodule.zero_mem _
    rw [homogeneousAction_f_basis hq hω l hjn]
    rcases hj.eq_or_lt with hjs | hjs
    · rw [show n - (j : ℕ) = s by omega, h0, zero_smul]
      exact Submodule.zero_mem _
    · exact hmem (Nat.succ_le_of_lt hjs) _
  · rintro μ _ ⟨j, hj, rfl⟩
    rw [Set.mem_ofPred_eq] at hj
    rw [homogeneousModule_smul, homogeneousAction_k_basis]
    exact hmem hj _

end Simple

/-- **Simplicity of the homogeneous parts.** The degree-`n` part of the quantum plane is a simple
module over `QuantizedEnvelopingAlgebra D q` if and only if `[n]! ≠ 0` at `q^(dᵢ)`. This holds for
every `n` when `q` is generic. -/
theorem isSimpleModule_homogeneousSubmodule_iff :
    let _ := homogeneousModule hq hω n
    IsSimpleModule (QuantizedEnvelopingAlgebra D q)
        (homogeneousSubmodule (q ^ D.symmetrizer i) n) ↔
      quantumFactorial (q ^ D.symmetrizer i) n ≠ 0 := by
  intro _
  have _ := isScalarTower_homogeneousModule hq hω (n := n)
  set b := homogeneousBasis (q ^ D.symmetrizer i) n
  constructor
  · intro hsimple hfac
    obtain ⟨m, hmn, h0⟩ := quantumFactorial_eq_zero_iff.mp hfac
    let T := Submodule.span K (b '' {j | (j : ℕ) ≤ n - (m + 1)})
    let S : Submodule (QuantizedEnvelopingAlgebra D q)
        (homogeneousSubmodule (q ^ D.symmetrizer i) n) :=
      { T with
        smul_mem' := fun u _ ha => by
          rw [homogeneousModule_smul]
          exact homogeneousAction_mem_span hq hω hmn (by exact_mod_cast h0) u ha }
    -- `S` is `T` with its `U`-action, so the two have the same elements by definition.
    have hST (x) : x ∈ S ↔ x ∈ T := Iff.rfl
    rcases ((isSimpleModule_iff _ _).mp hsimple).eq_bot_or_eq_top S with h | h
    · have hb : b 0 ∈ S := (hST _).mpr <|
        b.self_mem_span_image.mpr (Set.mem_ofPred.mpr (Nat.zero_le _))
      rw [h, Submodule.mem_bot] at hb
      exact b.ne_zero 0 hb
    · have hb : b (Fin.last n) ∈ T := (hST _).mp (h ▸ Submodule.mem_top)
      rw [b.self_mem_span_image, Set.mem_ofPred_eq, Fin.val_last] at hb
      omega
  · intro hn
    have : Nontrivial (homogeneousSubmodule (q ^ D.symmetrizer i) n) :=
      nontrivial_of_ne _ _ (b.ne_zero 0)
    refine { eq_bot_or_eq_top := fun S => or_iff_not_imp_left.mpr fun h => ?_ }
    have hS : ∀ u, ∀ a ∈ S.restrictScalars K, homogeneousAction hq hω n u a ∈
        S.restrictScalars K := fun u a ha => by
      rw [Submodule.restrictScalars_mem] at ha ⊢
      rw [← homogeneousModule_smul]
      exact S.smul_mem u ha
    exact (Submodule.restrictScalars_eq_top_iff K _ _).mp <|
      eq_top_of_basis_zero_mem hq hω hn hS <| basis_zero_mem hq hω hn hS <|
        (Submodule.restrictScalars_eq_bot_iff K _ _).not.mpr h

/-! ### Comparison with the irreducible integrable module -/

variable (n) in
/-- The `U`-linear map from `V(nω)` to the degree-`n` part of the quantum plane sending the
highest-weight vector to `w_0 = x^n`, for every `q ≠ 0`. -/
def ofIrreducibleIntegrable :
    let _ := homogeneousModule hq hω n
    IrreducibleIntegrable D q (n • ω) →ₗ[QuantizedEnvelopingAlgebra D q]
      homogeneousSubmodule (q ^ D.symmetrizer i) n :=
  let _ := homogeneousModule hq hω n
  have _ := isScalarTower_homogeneousModule hq hω (n := n)
  IrreducibleIntegrable.lift (D := D) (q := q) (homogeneousBasis (q ^ D.symmetrizer i) n 0)
    (fun μ => by rw [homogeneousModule_smul, homogeneousAction_k_basis]; simp)
    (fun l => by rw [homogeneousModule_smul, homogeneousAction_e_basis]; simp)
    (fun l => by
      rw [Subsingleton.elim l i, D.coweight_nsmul, hω, nsmul_one, Int.toNat_natCast,
        homogeneousModule_smul]
      exact homogeneousAction_f_pow_basis_of_lt hq hω i (by simp))

/-- The map from `V(nω)` sends the highest-weight vector to `w_0 = x^n`. -/
@[simp]
theorem ofIrreducibleIntegrable_highestVector :
    let _ := homogeneousModule hq hω n
    ofIrreducibleIntegrable hq hω n (highestVector D q (n • ω)) = homogeneousBasis _ n 0 := by
  intro _
  have _ := isScalarTower_homogeneousModule hq hω (n := n)
  rw [ofIrreducibleIntegrable, IrreducibleIntegrable.lift_highestVector]

/-- The map from `V(nω)` sends `F^(j) v_(nω)` to `[n choose j] w_j`, when `[j]! ≠ 0`. -/
theorem ofIrreducibleIntegrable_quantumDividedPower_f_smul_highestVector (l : ι)
    {j : Fin (n + 1)} (hj : quantumFactorial (q ^ D.symmetrizer i) j ≠ 0) :
    let _ := homogeneousModule hq hω n
    ofIrreducibleIntegrable hq hω n (quantumDividedPower (q ^ D.symmetrizer i) (f D q l) j •
        highestVector D q (n • ω)) =
      quantumBinomial (q ^ D.symmetrizer i) n j • homogeneousBasis _ n j := by
  intro _
  have h := homogeneousAction_quantumDividedPower_f_basis hq hω l (j := 0) hj
    (by simpa using j.is_le)
  simp only [Fin.mk_zero', Nat.sub_zero, zero_add] at h
  rw [map_smul, ofIrreducibleIntegrable_highestVector, homogeneousModule_smul, h]

/-- When `[n]! ≠ 0`, the map from `V(nω)` to the degree-`n` part is bijective. -/
theorem ofIrreducibleIntegrable_bijective (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0) :
    let _ := homogeneousModule hq hω n
    Function.Bijective (ofIrreducibleIntegrable hq hω n) := by
  intro _
  have _ := isScalarTower_homogeneousModule hq hω (n := n)
  have _ := (isSimpleModule_homogeneousSubmodule_iff hq hω (n := n)).mpr hn
  have hne : ofIrreducibleIntegrable hq hω n ≠ 0 := fun h => by
    have h0 := ofIrreducibleIntegrable_highestVector hq hω (n := n)
    rw [h, LinearMap.zero_apply] at h0
    exact (homogeneousBasis _ n).ne_zero 0 h0.symm
  have hsurj := LinearMap.surjective_of_ne_zero (R := QuantizedEnvelopingAlgebra D q)
    (N := homogeneousSubmodule (q ^ D.symmetrizer i) n) hne
  -- `V(nω)` has dimension at most `n + 1`, since the vectors `F^j u` with `0 ≤ j ≤ n` span it.
  have hspan := span_f_pow_smul_highestVector_eq_top_of_subsingleton (D := D) (q := q)
    (show D.coweight (n • ω) i = n by rw [D.coweight_nsmul, hω, nsmul_one])
  have : Module.Finite K (IrreducibleIntegrable D q (n • ω)) :=
    .of_fg_top (hspan ▸ Submodule.fg_span (Set.finite_range _))
  have hle : finrank K (IrreducibleIntegrable D q (n • ω)) ≤ n + 1 := by
    simpa using finrank_le_of_span_eq_top hspan
  rw [← LinearMap.coe_restrictScalars K] at hsurj ⊢
  exact OrzechProperty.bijective_of_surjective_of_finrank_le _ hsurj
    (hle.trans_eq (finrank_homogeneousSubmodule _ n).symm)

/-- When `[n]! ≠ 0`, in particular for generic `q`, the degree-`n` part of the quantum plane is the
module `V(nω)`, with highest-weight vector `w_0 = x^n`. -/
def irreducibleIntegrableEquiv (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0) :
    let _ := homogeneousModule hq hω n
    IrreducibleIntegrable D q (n • ω) ≃ₗ[QuantizedEnvelopingAlgebra D q]
      homogeneousSubmodule (q ^ D.symmetrizer i) n :=
  let _ := homogeneousModule hq hω n
  LinearEquiv.ofBijective (ofIrreducibleIntegrable hq hω n)
    (ofIrreducibleIntegrable_bijective hq hω hn)

/-- The isomorphism is the map `TauCeti.QuantumPlane.ofIrreducibleIntegrable`. -/
@[simp]
theorem irreducibleIntegrableEquiv_apply (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0)
    (a : IrreducibleIntegrable D q (n • ω)) :
    let _ := homogeneousModule hq hω n
    irreducibleIntegrableEquiv hq hω hn a = ofIrreducibleIntegrable hq hω n a := by
  intro _
  rw [irreducibleIntegrableEquiv, LinearEquiv.ofBijective_apply]

end TauCeti.QuantumPlane
