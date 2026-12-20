/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.FieldTheory.RatFunc.Specialization
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Set.Countable
import TauCeti.FieldTheory.RatFunc.NumDenom

/-!
# Evaluation, regularity, and orbit avoidance under rational rescaling

For a field `K` and a unit `q : Kˣ`, the rescaling automorphism `TauCeti.RatFunc.rescale q`
sends a rational function `f(X)` to `f(q X)`. This file records how rescaling interacts with
the regular subrings `TauCeti.RationalSpecialization.regularSubring t` and with Mathlib's total
evaluation `RatFunc.eval (RingHom.id K) t`:

* `rescale q f` is regular at `t` if and only if `f` is regular at `q * t`
  (`RatFunc.rescale_mem_regularSubring_iff`).
* Evaluation satisfies `eval t (rescale q f) = eval (q * t) f` unconditionally, including at
  poles where both sides take the total-evaluation value `0` (`RatFunc.eval_rescale`).
* Every rational function has only finitely many poles
  (`RatFunc.finite_setOf_not_mem_regularSubring`),
  and a rational function that is regular and vanishes on an infinite set is zero
  (`eq_zero_of_infinite_regular_eval_eq_zero`).
* When the quotient `Kˣ ⧸ Subgroup.zpowers q` is infinite, every finite subset of `K` can be
  avoided by a full `q^ℤ`-orbit (`exists_zpow_mul_notMem_of_finite`). Over an uncountable field
  such as `ℂ`, every countable subset can be avoided (`exists_zpow_mul_notMem_of_countable`).
-/

public noncomputable section

open Polynomial TauCeti.RationalSpecialization

namespace TauCeti.RatFunc

variable {K : Type*} [Field K]

/-! ### Rescaling polynomials and rational functions -/

/-- Rescaling a polynomial inside `RatFunc K` substitutes `q * X` for `X`. -/
theorem rescale_algebraMap (q : Kˣ) (p : K[X]) :
    rescale q (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (p.comp (C (q : K) * X)) := by
  let lhs : K[X] →ₐ[K] RatFunc K := (rescale q).toAlgHom.comp (IsScalarTower.toAlgHom K K[X] _)
  let rhs : K[X] →ₐ[K] RatFunc K :=
    (IsScalarTower.toAlgHom K K[X] _).comp (aeval (C (q : K) * X))
  have h : lhs = rhs := Polynomial.algHom_ext <| by
    simp [lhs, rhs, _root_.RatFunc.algebraMap_X]
  simpa only [lhs, rhs, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', AlgEquiv.coe_toAlgHom,
    Polynomial.aeval_def, Polynomial.algebraMap_eq, Polynomial.comp] using
    AlgHom.congr_fun h p

private theorem _root_.RatFunc.rescale_eq_div_comp (q : Kˣ) (f : RatFunc K) :
    rescale q f =
      algebraMap K[X] (RatFunc K) (f.num.comp (C (q : K) * X)) /
        algebraMap K[X] (RatFunc K) (f.denom.comp (C (q : K) * X)) := by
  conv_lhs => rw [← _root_.RatFunc.num_div_denom f]
  rw [map_div₀, rescale_algebraMap, rescale_algebraMap]

private def polyRescaleEquiv (q : Kˣ) : K[X] ≃ₐ[K] K[X] :=
  letI : Invertible (q : K) := invertibleOfNonzero q.ne_zero
  algEquivCMulXAddC (q : K) 0

private theorem polyRescaleEquiv_apply (q : Kˣ) (p : K[X]) :
    polyRescaleEquiv q p = p.comp (C (q : K) * X) := by
  let : Invertible (q : K) := invertibleOfNonzero q.ne_zero
  simp [polyRescaleEquiv, algEquivCMulXAddC_apply, Polynomial.aeval_def, Polynomial.comp]

private theorem _root_.RatFunc.exists_ne_zero_denom_comp_eq (q : Kˣ) (f : RatFunc K) :
    ∃ c : K, c ≠ 0 ∧
      f.denom.comp (C (q : K) * X) = C c * (rescale q f).denom := by
  have hcop : IsCoprime (f.num.comp (C (q : K) * X)) (f.denom.comp (C (q : K) * X)) := by
    have h := (_root_.RatFunc.isCoprime_num_denom f).map (polyRescaleEquiv q).toRingEquiv.toRingHom
    simpa only [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, polyRescaleEquiv_apply] using h
  have hne : f.denom.comp (C (q : K) * X) ≠ 0 := by
    rw [← polyRescaleEquiv_apply]
    exact (map_ne_zero_iff (polyRescaleEquiv q) (polyRescaleEquiv q).injective).mpr
      (_root_.RatFunc.denom_ne_zero f)
  obtain ⟨c, hc, -, hd⟩ :=
    exists_ne_zero_eq_C_mul_num_and_eq_C_mul_denom hcop hne
      (_root_.RatFunc.rescale_eq_div_comp q f)
  exact ⟨c, hc, hd⟩

/-! ### Regularity and evaluation under rescaling -/

/-- `rescale q f` is regular at `t` if and only if `f` is regular at `q * t`. -/
theorem _root_.RatFunc.rescale_mem_regularSubring_iff (q : Kˣ) (t : K) (f : RatFunc K) :
    rescale q f ∈ regularSubring t ↔ f ∈ regularSubring ((q : K) * t) := by
  obtain ⟨c, hc, hd⟩ := _root_.RatFunc.exists_ne_zero_denom_comp_eq q f
  have heval : f.denom.eval ((q : K) * t) = c * (rescale q f).denom.eval t := by
    have := congrArg (Polynomial.eval t) hd
    simpa [Polynomial.eval_comp] using this
  simp [mem_regularSubring_iff, heval, hc]

/-- Total evaluation commutes with rescaling: `eval t (rescale q f) = eval (q * t) f`,
including at poles where both sides are `0`. -/
@[simp]
theorem _root_.RatFunc.eval_rescale (q : Kˣ) (t : K) (f : RatFunc K) :
    _root_.RatFunc.eval (RingHom.id K) t (rescale q f) =
      _root_.RatFunc.eval (RingHom.id K) ((q : K) * t) f := by
  by_cases hf : f ∈ regularSubring ((q : K) * t)
  · have hd : (f.denom.comp (C (q : K) * X)).eval₂ (RingHom.id K) t ≠ 0 := by
      simpa [Polynomial.eval_comp] using mem_regularSubring_iff.mp hf
    rw [_root_.RatFunc.rescale_eq_div_comp,
      RingHom.eval_algebraMap_div_algebraMap (RingHom.id K) hd,
      _root_.RatFunc.eval_id_eq_div]
    simp [Polynomial.eval_comp]
  · have hrf : rescale q f ∉ regularSubring t := by
      rwa [_root_.RatFunc.rescale_mem_regularSubring_iff]
    have h1 : Polynomial.eval₂ (RingHom.id K) t (rescale q f).denom = 0 := by
      rw [Polynomial.eval₂_id]
      exact not_not.mp (mt mem_regularSubring_iff.mpr hrf)
    have h2 : Polynomial.eval₂ (RingHom.id K) ((q : K) * t) f.denom = 0 := by
      rw [Polynomial.eval₂_id]
      exact not_not.mp (mt mem_regularSubring_iff.mpr hf)
    rw [_root_.RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero h1,
      _root_.RatFunc.eval_eq_zero_of_eval₂_denom_eq_zero h2]

/-- Regular evaluation of a rescaled rational function at `t` equals regular evaluation of the
original function at `q * t`. -/
theorem regularEval_rescale (q : Kˣ) (t : K) {f : RatFunc K}
    (hf : f ∈ regularSubring ((q : K) * t)) :
    regularEval t ⟨rescale q f, (_root_.RatFunc.rescale_mem_regularSubring_iff q t f).mpr hf⟩ =
      regularEval ((q : K) * t) ⟨f, hf⟩ := by
  simp only [regularEval_apply, _root_.RatFunc.eval_rescale]

/-! ### Pole finiteness and vanishing on infinite sets -/

/-- Every rational function has only finitely many poles in `K`. -/
theorem _root_.RatFunc.finite_setOf_not_mem_regularSubring (f : RatFunc K) :
    {t : K | f ∉ regularSubring t}.Finite := by
  classical
  refine f.denom.roots.toFinset.finite_toSet.subset fun t ht ↦ ?_
  rw [Set.mem_ofPred_eq, mem_regularSubring_iff, not_not] at ht
  exact Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (_root_.RatFunc.denom_ne_zero f)).mpr ht)

/-- A rational function that is regular and vanishes on an infinite subset of `K` is zero. -/
theorem eq_zero_of_infinite_regular_eval_eq_zero {f : RatFunc K} {S : Set K}
    (hS : S.Infinite) (hreg : ∀ t ∈ S, f ∈ regularSubring t)
    (heval : ∀ t ∈ S, _root_.RatFunc.eval (RingHom.id K) t f = 0) : f = 0 := by
  classical
  by_contra hf
  have hsub : S ⊆ (f.num.roots.toFinset : Set K) := fun t ht ↦ by
    have hd : f.denom.eval t ≠ 0 := mem_regularSubring_iff.mp (hreg t ht)
    have hnum : f.num.eval t = 0 := by
      have hdiv := heval t ht
      rw [_root_.RatFunc.eval_id_eq_div, div_eq_zero_iff] at hdiv
      exact hdiv.resolve_right hd
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (_root_.RatFunc.num_ne_zero hf)).mpr hnum)
  exact hS (f.num.roots.toFinset.finite_toSet.subset hsub)

/-- Two rational functions that are regular and agree at every point of an infinite subset of `K`
are equal. -/
theorem eq_of_infinite_regular_eval_eq {f g : RatFunc K} {S : Set K}
    (hS : S.Infinite) (hf : ∀ t ∈ S, f ∈ regularSubring t)
    (hg : ∀ t ∈ S, g ∈ regularSubring t)
    (heval : ∀ t ∈ S,
      _root_.RatFunc.eval (RingHom.id K) t f = _root_.RatFunc.eval (RingHom.id K) t g) :
    f = g := by
  refine sub_eq_zero.mp (eq_zero_of_infinite_regular_eval_eq_zero hS
    (fun t ht ↦ sub_mem (hf t ht) (hg t ht)) fun t ht ↦ ?_)
  have hsub := map_sub (regularEval t) ⟨f, hf t ht⟩ ⟨g, hg t ht⟩
  simp only [regularEval_apply, AddSubgroupClass.coe_sub] at hsub
  rw [hsub, heval t ht, sub_self]

/-! ### Orbit avoidance -/

/-- When `Kˣ ⧸ Subgroup.zpowers q` is infinite, every finite set `S ⊆ K` is disjoint from some
full `q^ℤ`-orbit in `Kˣ`. -/
theorem exists_zpow_mul_notMem_of_finite (q : Kˣ) [Infinite (Kˣ ⧸ Subgroup.zpowers q)]
    {S : Set K} (hS : S.Finite) :
    ∃ z₀ : Kˣ, ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ S := by
  let T : Set (Kˣ ⧸ Subgroup.zpowers q) :=
    QuotientGroup.mk '' ((Units.val : Kˣ → K) ⁻¹' S)
  have hT : T.Finite := (hS.preimage Units.val_injective.injOn).image _
  obtain ⟨c, hc⟩ := hT.exists_notMem
  obtain ⟨z₀, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨z₀, fun k hk ↦ hc ⟨q ^ k * z₀, hk, ?_⟩⟩
  rw [mul_comm (q ^ k) z₀]
  exact QuotientGroup.mk_mul_of_mem z₀ (Subgroup.zpow_mem_zpowers q k)

/-- Over an uncountable field `K`, every countable set `S ⊆ K` is disjoint from some full
`q^ℤ`-orbit in `Kˣ`. -/
theorem exists_zpow_mul_notMem_of_countable (q : Kˣ) [Uncountable K]
    {S : Set K} (hS : S.Countable) :
    ∃ z₀ : Kˣ, ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ S := by
  let bad : Set K := {0} ∪ ⋃ k : ℤ, (fun x : K ↦ ((q ^ (-k) : Kˣ) : K) * x) '' S
  have hbad : bad.Countable :=
    (Set.countable_singleton 0).union (Set.countable_iUnion fun _ ↦ hS.image _)
  have hne : ∃ z : K, z ∉ bad := by
    by_contra hall
    push Not at hall
    have huniv : bad = Set.univ := Set.eq_univ_of_forall hall
    rw [huniv, Set.countable_univ_iff] at hbad
    exact not_countable_iff.mpr inferInstance hbad
  obtain ⟨z, hz⟩ := hne
  have hz₀ : z ≠ 0 := fun h ↦ hz (Or.inl h)
  refine ⟨Units.mk0 z hz₀, fun k hk ↦ hz (Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩))⟩
  refine ⟨((q ^ k * Units.mk0 z hz₀ : Kˣ) : K), hk, ?_⟩
  simp [zpow_ne_zero _ q.ne_zero]

end TauCeti.RatFunc
