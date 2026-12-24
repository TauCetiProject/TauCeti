/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable
public import TauCeti.QuantumGroups.QuantumPlane.CartanDatum
public import TauCeti.QuantumGroups.QuantumPlane.Grading

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.LinearAlgebra.End.Restrict

/-!
# The homogeneous parts of the quantum plane as modules

Let `D` be a Cartan datum with one simple root `α = αᵢ`, `ω` a weight with `⟨ω, hᵢ⟩ = 1`, and
`q ≠ 0` in a field `K`; write `t = q^(dᵢ)`. The action of `U = QuantizedEnvelopingAlgebra D q` on
the quantum plane `K⟨x, y⟩ / (x y - t y x)` preserves the total degree. This file studies the
representation of `U` on the degree-`n` part, with its basis of monomials
`w_j = y^j x^(n - j)`, `0 ≤ j ≤ n` (`TauCeti.QuantumPlane.homogeneousBasis`):

* `E w_j = [j]_t w_(j - 1)`, `F w_j = [n - j]_t w_(j + 1)`, and `w_j` has weight `nω - jα`;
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

/-- A subspace spanned by `s` is stable under a representation of `U` if the generators of `U` map
`s` into it. -/
private theorem apply_mem_span {M : Type*} [AddCommMonoid M] [Module K M]
    (φ : QuantizedEnvelopingAlgebra D q →ₐ[K] End K M) {s : Set M}
    (h : ∀ g, ∀ a ∈ s, φ (generator D q g) a ∈ Submodule.span K s)
    (u : QuantizedEnvelopingAlgebra D q) {a : M} (ha : a ∈ Submodule.span K s) :
    φ u a ∈ Submodule.span K s := by
  let _ : Module (QuantizedEnvelopingAlgebra D q) M := Module.compHom M φ.toRingHom
  have _ : IsScalarTower K (QuantizedEnvelopingAlgebra D q) M :=
    ⟨fun c u a => show φ (c • u) a = c • φ u a by rw [map_smul, LinearMap.smul_apply]⟩
  refine (Submodule.span K s).smul_mem_of_mem_adjoin (s := Set.range (generator D q)) ?_
    (adjoin_range_generator (D := D) (q := q) ▸ Algebra.mem_top) ha
  rintro _ ⟨g, rfl⟩ b hb
  exact (Submodule.span_le (p := (Submodule.span K s).comap (φ (generator D q g)))).mpr (h g) hb

variable [Subsingleton ι] (hq : q ≠ 0) (hω : D.coweight ω i = 1)

/-! ### The representation on the degree-`n` part -/

/-- The action of the quantized enveloping algebra on the quantum plane preserves the total
degree. -/
theorem action_mem_homogeneousSubmodule {n : ℕ} (u : QuantizedEnvelopingAlgebra D q)
    {a : QuantumPlane (q ^ D.symmetrizer i)} (ha : a ∈ homogeneousSubmodule _ n) :
    (datumModuleAlgebra hq hω).action u a ∈ homogeneousSubmodule _ n := by
  have hmem {p : ℕ × ℕ} (hp : p.1 + p.2 = n) (c : K) :
      c • basis (q ^ D.symmetrizer i) p ∈ Submodule.span K
        (basis (q ^ D.symmetrizer i) '' {p : ℕ × ℕ | p.1 + p.2 = n}) :=
    Submodule.smul_mem _ c (Submodule.subset_span ⟨p, hp, rfl⟩)
  rw [homogeneousSubmodule_eq_span] at ha ⊢
  refine apply_mem_span _ ?_ u ha
  rintro (l | l | μ) _ ⟨⟨j, k⟩, hjk, rfl⟩
  · rw [generator_e, datumModuleAlgebra_e_basis]
    rcases j with _ | j
    · simp
    · exact hmem (by simp only [Set.mem_ofPred_eq] at hjk; omega) _
  · rw [generator_f, datumModuleAlgebra_f_basis]
    rcases k with _ | k
    · simp
    · exact hmem (by simp only [Set.mem_ofPred_eq] at hjk; omega) _
  · rw [generator_k, datumModuleAlgebra_k_basis]
    exact hmem hjk _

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

omit [DecidableEq ι] [Subsingleton ι] in
private theorem coe_homogeneousBasis_eq_basis (t : K) (j : Fin (n + 1)) :
    (homogeneousBasis t n j : QuantumPlane t) = basis t (j, n - j) := by
  rw [coe_homogeneousBasis, basis_apply]

/-- `E w_j = [j] w_(j - 1)`; this vanishes when `j = 0`. -/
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
theorem homogeneousAction_k_basis (μ : Y) (j : Fin (n + 1)) :
    homogeneousAction hq hω n (k D q μ) (homogeneousBasis _ n j) =
      q ^ D.pairing (n • ω - (j : ℕ) • D.root i) μ • homogeneousBasis _ n j := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, Submodule.coe_smul, coe_homogeneousBasis_eq_basis,
    datumModuleAlgebra_k_basis, monomialWeight_def, smul_sub, add_sub, ← add_smul,
    Nat.sub_add_cancel j.is_le]

/-- `E^r w_j = 0` for `j < r`. -/
theorem homogeneousAction_e_pow_basis_of_lt (l : ι) {r : ℕ} {j : Fin (n + 1)} (hj : j < r) :
    homogeneousAction hq hω n (e D q l ^ r) (homogeneousBasis _ n j) = 0 := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, coe_homogeneousBasis_eq_basis, datumModuleAlgebra_e_pow_basis,
    quantumBinomial_eq_zero_of_lt _ hj, mul_zero, zero_smul, ZeroMemClass.coe_zero]

/-- `E^j w_j = [j]! w_0`. -/
theorem homogeneousAction_e_pow_basis_self (l : ι) (j : Fin (n + 1)) :
    homogeneousAction hq hω n (e D q l ^ (j : ℕ)) (homogeneousBasis _ n j) =
      quantumFactorial (q ^ D.symmetrizer i) j • homogeneousBasis _ n 0 := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, Submodule.coe_smul, coe_homogeneousBasis_eq_basis,
    coe_homogeneousBasis_eq_basis, datumModuleAlgebra_e_pow_basis, quantumBinomial_self, mul_one,
    Nat.sub_self, Nat.sub_add_cancel j.is_le]
  simp

/-- `F^j w_0 = [j]! [n choose j] w_j`. -/
theorem homogeneousAction_f_pow_basis_zero (l : ι) (j : Fin (n + 1)) :
    homogeneousAction hq hω n (f D q l ^ (j : ℕ)) (homogeneousBasis _ n 0) =
      (quantumFactorial (q ^ D.symmetrizer i) j * quantumBinomial (q ^ D.symmetrizer i) n j) •
        homogeneousBasis _ n j := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, Submodule.coe_smul, coe_homogeneousBasis_eq_basis,
    coe_homogeneousBasis_eq_basis, datumModuleAlgebra_f_pow_basis]
  simp

/-- `F^(n + 1) w_0 = 0`. -/
theorem homogeneousAction_f_pow_succ_basis_zero (l : ι) :
    homogeneousAction hq hω n (f D q l ^ (n + 1)) (homogeneousBasis _ n 0) = 0 := by
  apply Subtype.ext
  rw [coe_homogeneousAction_apply, coe_homogeneousBasis_eq_basis, datumModuleAlgebra_f_pow_basis]
  simp

/-! ### The module structure -/

variable (n) in
/-- The degree-`n` part of the quantum plane as a module over `QuantizedEnvelopingAlgebra D q`,
through `TauCeti.QuantumPlane.homogeneousAction`. This is not an instance, since `ω` cannot be found
from the type. -/
@[instance_reducible]
def homogeneousModule :
    Module (QuantizedEnvelopingAlgebra D q) (homogeneousSubmodule (q ^ D.symmetrizer i) n) :=
  Module.compHom _ (homogeneousAction hq hω n).toRingHom

theorem homogeneousModule_smul (u : QuantizedEnvelopingAlgebra D q)
    (a : homogeneousSubmodule (q ^ D.symmetrizer i) n) :
    let _ := homogeneousModule hq hω n
    u • a = homogeneousAction hq hω n u a :=
  (rfl)

theorem isScalarTower_homogeneousModule :
    let _ := homogeneousModule hq hω n
    IsScalarTower K (QuantizedEnvelopingAlgebra D q)
      (homogeneousSubmodule (q ^ D.symmetrizer i) n) := by
  let _ := homogeneousModule hq hω n
  exact ⟨fun c u a => by simp only [homogeneousModule_smul, map_smul, LinearMap.smul_apply]⟩

/-- The monomial `w_j = y^j x^(n - j)` has weight `nω - jαᵢ`. -/
theorem homogeneousBasis_mem_weightSpace (j : Fin (n + 1)) :
    let _ := homogeneousModule hq hω n
    have _ := isScalarTower_homogeneousModule hq hω (n := n)
    homogeneousBasis _ n j ∈ weightSpace D q (homogeneousSubmodule (q ^ D.symmetrizer i) n)
      (n • ω - (j : ℕ) • D.root i) := by
  intro _ _
  exact mem_weightSpace.mpr fun μ => homogeneousAction_k_basis hq hω μ j

/-! ### Simplicity -/

section Simple

variable {S : Submodule K (homogeneousSubmodule (q ^ D.symmetrizer i) n)}

/-- A nonzero stable subspace contains `w_0 = x^n`, when `[n]! ≠ 0`. -/
private theorem basis_zero_mem (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0)
    (hS : ∀ u, ∀ a ∈ S, homogeneousAction hq hω n u a ∈ S) (h0 : S ≠ ⊥) :
    homogeneousBasis _ n 0 ∈ S := by
  obtain ⟨v, hv, hv0⟩ := S.ne_bot_iff.mp h0
  set b := homogeneousBasis (q ^ D.symmetrizer i) n
  have hsupp : (b.repr v).support.Nonempty := by
    simpa [Finsupp.support_nonempty_iff] using hv0
  -- Apply `E^j`, where `w_j` is the last monomial occurring in `v`.
  set j := (b.repr v).support.max' hsupp
  have hj : b.repr v j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
  have hev : homogeneousAction hq hω n (e D q i ^ (j : ℕ)) v =
      (b.repr v j * quantumFactorial (q ^ D.symmetrizer i) j) • b 0 := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    rw [Finset.sum_eq_single j]
    · rw [map_smul, homogeneousAction_e_pow_basis_self, smul_smul]
    · intro m _ hm
      rcases lt_or_gt_of_ne hm with h | h
      · rw [map_smul, homogeneousAction_e_pow_basis_of_lt hq hω i h, smul_zero]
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
  rw [eq_top_iff, ← (homogeneousBasis (q ^ D.symmetrizer i) n).span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have hc : quantumFactorial (q ^ D.symmetrizer i) j *
      quantumBinomial (q ^ D.symmetrizer i) n j ≠ 0 := fun h => hn <| by
    rw [← quantumBinomial_mul_quantumFactorial_mul_quantumFactorial _ j.is_le,
      mul_comm (quantumBinomial _ _ _), h, zero_mul]
  exact (S.smul_mem_iff hc).mp
    (homogeneousAction_f_pow_basis_zero hq hω i j ▸ hS (f D q i ^ (j : ℕ)) _ h0)

/-- When `[s] = 0` with `1 ≤ s ≤ n`, the vectors `w_j` with `j ≤ n - s` span a stable subspace. -/
private theorem homogeneousAction_mem_span {s : ℕ} (hsn : s ≤ n)
    (h0 : quantumInteger (q ^ D.symmetrizer i) s = 0) (u : QuantizedEnvelopingAlgebra D q)
    {a : homogeneousSubmodule (q ^ D.symmetrizer i) n}
    (ha : a ∈ Submodule.span K (homogeneousBasis _ n '' {j | (j : ℕ) ≤ n - s})) :
    homogeneousAction hq hω n u a ∈
      Submodule.span K (homogeneousBasis _ n '' {j | (j : ℕ) ≤ n - s}) := by
  refine apply_mem_span _ ?_ u ha
  rintro (l | l | μ) _ ⟨j, hj, rfl⟩
  · rw [generator_e, homogeneousAction_e_basis]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (j.val.sub_le 1).trans hj, rfl⟩)
  · rw [generator_f]
    rcases j.is_le.eq_or_lt with hjn | hjn
    · obtain rfl : j = Fin.last n := Fin.ext hjn
      rw [homogeneousAction_f_basis_last]
      exact Submodule.zero_mem _
    rw [homogeneousAction_f_basis hq hω l hjn]
    rcases (show (j : ℕ) ≤ n - s from hj).eq_or_lt with hjs | hjs
    · rw [show n - (j : ℕ) = s by omega, h0, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hjs, rfl⟩)
  · rw [generator_k, homogeneousAction_k_basis]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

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
        smul_mem' := fun u _ ha =>
          homogeneousAction_mem_span hq hω hmn (by exact_mod_cast h0) u ha }
    rcases ((isSimpleModule_iff _ _).mp hsimple).eq_bot_or_eq_top S with h | h
    · have hb : b 0 ∈ S := Submodule.subset_span ⟨0, Nat.zero_le _, rfl⟩
      exact b.ne_zero 0 ((Submodule.mem_bot _).mp (h ▸ hb))
    · have hb : b (Fin.last n) ∈ T := (h ▸ Submodule.mem_top : b (Fin.last n) ∈ S)
      rw [b.mem_span_image] at hb
      have hle : n ≤ n - (m + 1) := hb (show Fin.last n ∈ _ by simp)
      omega
  · intro hn
    have : Nontrivial (homogeneousSubmodule (q ^ D.symmetrizer i) n) := ⟨_, 0, b.ne_zero 0⟩
    refine { eq_bot_or_eq_top := fun S => or_iff_not_imp_left.mpr fun h => ?_ }
    have hS : ∀ u, ∀ a ∈ S.restrictScalars K, homogeneousAction hq hω n u a ∈
        S.restrictScalars K := fun u _ ha => S.smul_mem u ha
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
    (fun μ => (homogeneousAction_k_basis hq hω μ 0).trans (by simp))
    (fun l => (homogeneousAction_e_basis hq hω l 0).trans (by simp))
    (fun l => by
      rw [Subsingleton.elim l i, D.coweight_nsmul, hω, nsmul_one, Int.toNat_natCast]
      exact homogeneousAction_f_pow_succ_basis_zero hq hω i)

theorem ofIrreducibleIntegrable_highestVector :
    let _ := homogeneousModule hq hω n
    ofIrreducibleIntegrable hq hω n (highestVector D q (n • ω)) = homogeneousBasis _ n 0 := by
  intro _
  have _ := isScalarTower_homogeneousModule hq hω (n := n)
  exact IrreducibleIntegrable.lift_highestVector (D := D) (q := q) _ _ _ _

/-- When `[n]! ≠ 0`, the map from `V(nω)` to the degree-`n` part is bijective: it is surjective
because `x^n` generates, and `V(nω)` is spanned by the `n + 1` vectors `F^j u`, `0 ≤ j ≤ n`, where
`u` is the highest-weight vector. -/
theorem ofIrreducibleIntegrable_bijective (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0) :
    let _ := homogeneousModule hq hω n
    Function.Bijective (ofIrreducibleIntegrable hq hω n) := by
  intro _
  have _ := isScalarTower_homogeneousModule hq hω (n := n)
  have hsurj : Function.Surjective (ofIrreducibleIntegrable hq hω n) := by
    rw [← LinearMap.range_eq_top, ← Submodule.restrictScalars_eq_top_iff K]
    exact eq_top_of_basis_zero_mem hq hω hn
      (fun u _ ha => (LinearMap.range (ofIrreducibleIntegrable hq hω n)).smul_mem u ha)
      ⟨_, ofIrreducibleIntegrable_highestVector hq hω⟩
  have hspan := span_f_pow_smul_highestVector_eq_top_of_subsingleton (D := D) (q := q)
    (show D.coweight (n • ω) i = n by rw [D.coweight_nsmul, hω, nsmul_one])
  have : Module.Finite K (IrreducibleIntegrable D q (n • ω)) :=
    ⟨hspan ▸ Submodule.fg_span (Set.finite_range _)⟩
  have hle : finrank K (IrreducibleIntegrable D q (n • ω)) ≤ n + 1 := by
    have h := finrank_range_le_card (R := K) fun j : Fin (n + 1) =>
      f D q i ^ (j : ℕ) • highestVector D q (n • ω)
    rwa [Set.finrank, hspan, finrank_top, Fintype.card_fin] at h
  have hge := LinearMap.finrank_le_finrank_of_surjective (R := K)
    (M := IrreducibleIntegrable D q (n • ω)) (M' := homogeneousSubmodule (q ^ D.symmetrizer i) n)
    (f := (ofIrreducibleIntegrable hq hω n).restrictScalars K) hsurj
  rw [finrank_homogeneousSubmodule] at hge
  have hinj := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := K)
    (V := IrreducibleIntegrable D q (n • ω)) (V₂ := homogeneousSubmodule (q ^ D.symmetrizer i) n)
    ((hle.antisymm hge).trans (finrank_homogeneousSubmodule _ n).symm)
    (f := (ofIrreducibleIntegrable hq hω n).restrictScalars K) |>.mpr hsurj
  exact ⟨hinj, hsurj⟩

/-- When `[n]! ≠ 0`, in particular for generic `q`, the degree-`n` part of the quantum plane is the
module `V(nω)`, with highest-weight vector `w_0 = x^n`. -/
def irreducibleIntegrableEquiv (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0) :
    let _ := homogeneousModule hq hω n
    IrreducibleIntegrable D q (n • ω) ≃ₗ[QuantizedEnvelopingAlgebra D q]
      homogeneousSubmodule (q ^ D.symmetrizer i) n :=
  let _ := homogeneousModule hq hω n
  LinearEquiv.ofBijective (ofIrreducibleIntegrable hq hω n)
    (ofIrreducibleIntegrable_bijective hq hω hn)

theorem irreducibleIntegrableEquiv_apply (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0)
    (a : IrreducibleIntegrable D q (n • ω)) :
    let _ := homogeneousModule hq hω n
    irreducibleIntegrableEquiv hq hω hn a = ofIrreducibleIntegrable hq hω n a :=
  (rfl)

theorem irreducibleIntegrableEquiv_highestVector
    (hn : quantumFactorial (q ^ D.symmetrizer i) n ≠ 0) :
    let _ := homogeneousModule hq hω n
    irreducibleIntegrableEquiv hq hω hn (highestVector D q (n • ω)) = homogeneousBasis _ n 0 :=
  ofIrreducibleIntegrable_highestVector hq hω

end TauCeti.QuantumPlane
