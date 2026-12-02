/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Units

/-!
# Descent of polynomial relations from positive powers `S * T ^ k`

Let `K` be a commutative ring, `Z` a (possibly noncommutative) `K`-algebra, `s : Finset ι`, and
`α, a : ι → K` with every `a i` (`i ∈ s`) a unit in `K`. If `T : Z` is annihilated by
`∏ i ∈ s, (X - C (a i))` and `S * T ^ k` is annihilated by `∏ i ∈ s, (X - C (α i * a i ^ k))` for
all sufficiently large `k : ℕ`, then `S` is annihilated by `∏ i ∈ s, (X - C (α i))`
(`Polynomial.aeval_prod_X_sub_C_eq_zero_of_mul_pow`).

More generally, the same descent holds for `Polynomial.eval₂ g` along any ring homomorphism
`g : K →+* A` whose image commutes with `S` and `T`
(`Polynomial.eval₂_prod_X_sub_C_eq_zero_of_mul_pow`).

The proof works in the `#s`-fold tensor power `M = ⨂_{j : Fin #s} AdjoinRoot q` where
`q = ∏ i ∈ s, (X - C (a i))`. Because `q` is monic with unit constant term, `AdjoinRoot q` is a
finite `K`-module in which `AdjoinRoot.root q` is a unit, so the diagonal tensor
`y = root q ⊗ ⋯ ⊗ root q` is a unit in the finite `K`-module `M`. For `m ≥ 1` above the eventual
threshold, `IsUnit.exists_coeff_zero_eq_one_and_aeval_eq_zero` yields a polynomial `p : K[X]`
with `p.coeff 0 = 1` and `aeval (y ^ m) p = 0`; pushing `p(y ^ m) = 0` into `Z` via the
multilinear evaluation map kills all positive-degree terms and leaves
`aeval S (∏ i ∈ s, (X - C (α i))) = 0`.

## Main results

* `Polynomial.aeval_prod_X_sub_C_eq_zero_of_mul_pow`: descent of `∏ i ∈ s, (X - C (α i * a i ^ k))`
  killing `S * T ^ k` eventually in `k` to `∏ i ∈ s, (X - C (α i))` killing `S`.
* `Polynomial.eval₂_prod_X_sub_C_eq_zero_of_mul_pow`: the `Polynomial.eval₂` form for a ring
  homomorphism `g : K →+* A` whose image commutes with `S` and `T`.

## Provenance

Adapted from `New.GaloisRep.aeval_prod_eq_zero_of_mul_pow` and
`New.GaloisRep.eval₂_prod_eq_zero_of_mul_pow` in `src/Lib/General/Algebra/LevelModulus.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from `[Field K]`, `Fin n`, `a i ≠ 0`, and `∀ k > 0` to `[CommRing K]`,
arbitrary `s : Finset ι`, `IsUnit (a i)`, and `∀ᶠ k in Filter.atTop`.
-/

public section

noncomputable section

open Finset PiTensorProduct

namespace Polynomial

/-- **Descent of polynomial relations from positive powers.** Let `K` be a commutative ring, `Z` a
(possibly noncommutative) `K`-algebra, `s : Finset ι`, and `α, a : ι → K` with `IsUnit (a i)` for
every `i ∈ s`. If `aeval T (∏ i ∈ s, (X - C (a i))) = 0` and
`aeval (S * T ^ k) (∏ i ∈ s, (X - C (α i * a i ^ k))) = 0` for all sufficiently large `k : ℕ`, then
`aeval S (∏ i ∈ s, (X - C (α i))) = 0`. -/
theorem aeval_prod_X_sub_C_eq_zero_of_mul_pow {K Z ι : Type*} [CommRing K] [Ring Z] [Algebra K Z]
    {s : Finset ι} {α a : ι → K} {S T : Z}
    (hT : aeval T (∏ i ∈ s, (X - C (a i))) = 0)
    (ha : ∀ i ∈ s, IsUnit (a i))
    (hST : ∀ᶠ k in Filter.atTop,
      aeval (S * T ^ k) (∏ i ∈ s, (X - C (α i * a i ^ k))) = 0) :
    aeval S (∏ i ∈ s, (X - C (α i))) = 0 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hST
  set m : ℕ := max N 1
  set q : K[X] := ∏ i ∈ s, (X - C (a i))
  have hq_monic : q.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (a i)
  let R : Type _ := AdjoinRoot q
  have : Module.Finite K R := (AdjoinRoot.powerBasis' hq_monic).finite
  let ξ : R := AdjoinRoot.root q
  have hξ : IsUnit ξ := by
    have hq0 : IsUnit (q.coeff 0) := coeff_zero_prod s (fun i ↦ X - C (a i)) ▸
      IsUnit.prod_iff.2 fun i hi ↦ by simpa using (ha i hi).neg
    obtain ⟨r, hr⟩ := q.X_dvd_sub_C
    exact isUnit_of_dvd_unit ⟨AdjoinRoot.mk q r, by simpa [ξ] using congrArg (AdjoinRoot.mk q) hr⟩
      (hq0.map (AdjoinRoot.of q)).neg
  let e : Fin s.card ≃ s := s.equivFin.symm
  let y : PiTensorProduct K fun _ : Fin s.card ↦ R :=
    tprodMonoidHom K (Pi.constRingHom (Fin s.card) R ξ)
  have hy : IsUnit (y ^ m) :=
    ((hξ.map (Pi.constRingHom (Fin s.card) R)).map (tprodMonoidHom K)).pow m
  obtain ⟨p, hp0, hp⟩ := hy.exists_coeff_zero_eq_one_and_aeval_eq_zero
    (Algebra.IsIntegral.isIntegral (R := K) _)
  -- `AdjoinRoot.liftAlgHom` needs a commutative target, so lift from `K[X] ⧸ Ideal.span {q}`.
  let ev (j : Fin s.card) : R →ₐ[K] Z × K :=
    Ideal.Quotient.liftₐ (Ideal.span {q}) (aeval (T, a (e j))) fun r hr ↦
      aeval_eq_zero_of_dvd_aeval_eq_zero (Ideal.mem_span_singleton.1 hr) <| by
        simp [aeval_prod_apply, hT, q, Finset.prod_eq_zero (e j).property]
  let L (j : Fin s.card) : R →ₗ[K] Z :=
    LinearMap.coprod LinearMap.id (Algebra.linearMap K Z) ∘ₗ
      LinearMap.mulLeft K (S, -α (e j)) ∘ₗ (ev j).toLinearMap
  have hL (j : Fin s.card) (k : ℕ) :
      L j (ξ ^ k) = S * T ^ k - algebraMap K Z (α (e j) * a (e j) ^ k) := by
    -- `ξ = AdjoinRoot.root q` is by definition the class of `X` in `K[X] ⧸ Ideal.span {q}`.
    have hev : ev j ξ = (T, a (e j)) := (Ideal.Quotient.liftₐ_apply _ _ _ _).trans <|
      (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X _)
    simp [L, hev, sub_eq_add_neg]
  have h_image (k : ℕ) :
      lift (MultilinearMap.mkPiAlgebraFin K s.card Z) (PiTensorProduct.map L (y ^ k)) =
        aeval (S * T ^ k) (∏ i ∈ s, (X - C (α i * a i ^ k))) := by
    have hprod : ∏ i ∈ s, (X - C (α i * a i ^ k)) =
        ∏ j : Fin s.card, (X - C (α (e j) * a (e j) ^ k)) :=
      (Finset.prod_coe_sort s _).symm.trans (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm
    simp_rw [y, ← map_pow, hprod]
    simp [hL, ← List.prod_ofFn, map_list_prod, Function.comp_def]
  have hk (k : ℕ) : N ≤ (k + 1) * m := by nlinarith [show N ≤ m from le_max_left N 1]
  have hzero : lift (MultilinearMap.mkPiAlgebraFin K s.card Z)
      (PiTensorProduct.map L (aeval (y ^ m) p)) = 0 := by simp [hp]
  rw [aeval_eq_sum_range (p := p) (y ^ m), sum_range_succ'] at hzero
  simp only [map_add, map_sum, map_smul, ← pow_mul, mul_comm m, h_image,
    hN _ (hk _),
    smul_zero, sum_const_zero, zero_add, hp0, one_smul] at hzero
  simpa [h_image 0] using hzero

/-- **Descent of polynomial relations from positive powers (`eval₂` form).** Let `g : K →+* A` be a
ring homomorphism from a commutative ring `K` into a ring `A`, let `S, T : A` commute with the
image of `g`, and let `α, a : ι → K` with `IsUnit (a i)` for every `i ∈ s`. If
`(∏ i ∈ s, (X - C (a i))).eval₂ g T = 0` and
`(∏ i ∈ s, (X - C (α i * a i ^ k))).eval₂ g (S * T ^ k) = 0` for all sufficiently large `k : ℕ`,
then `(∏ i ∈ s, (X - C (α i))).eval₂ g S = 0`. -/
theorem eval₂_prod_X_sub_C_eq_zero_of_mul_pow {K A ι : Type*} [CommRing K] [Ring A]
    {g : K →+* A} {s : Finset ι} {α a : ι → K} {S T : A}
    (hS_comm : ∀ c : K, Commute (g c) S) (hT_comm : ∀ c : K, Commute (g c) T)
    (hT : (∏ i ∈ s, (X - C (a i))).eval₂ g T = 0)
    (ha : ∀ i ∈ s, IsUnit (a i))
    (hST : ∀ᶠ k in Filter.atTop,
      (∏ i ∈ s, (X - C (α i * a i ^ k))).eval₂ g (S * T ^ k) = 0) :
    (∏ i ∈ s, (X - C (α i))).eval₂ g S = 0 := by
  let Z : Subring A := Subring.centralizer (Set.range g)
  let S' : Z := ⟨S, Subring.mem_centralizer_iff.2 (Set.forall_mem_range.2 hS_comm)⟩
  let T' : Z := ⟨T, Subring.mem_centralizer_iff.2 (Set.forall_mem_range.2 hT_comm)⟩
  have h_mem (x : K) : g x ∈ Z := by
    simp only [Z, Subring.mem_centralizer_iff, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro c
    exact Commute.map (Commute.all c x) g
  let : Algebra K Z := (g.codRestrict Z h_mem).toAlgebra' fun c x ↦
    Subtype.ext (Subring.mem_centralizer_iff.1 x.property (g c) (Set.mem_range_self c))
  have h_eval (P : K[X]) (x : Z) : eval₂ g x P = 0 ↔ aeval x P = 0 := by
    have h_coe : (aeval x P : A) = eval₂ g x P := hom_eval₂ P _ Z.subtype x
    rw [← h_coe, ZeroMemClass.coe_eq_zero]
  exact (h_eval _ S').2 <| aeval_prod_X_sub_C_eq_zero_of_mul_pow ((h_eval _ T').1 hT) ha
    (hST.mono fun k hk ↦ (h_eval _ (S' * T' ^ k)).1 hk)

end Polynomial

end
