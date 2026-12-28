/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.Cyclotomic.Tower

import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.NumberTheory.Cyclotomic.PadicTower.Basic
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Trace
import TauCeti.NumberTheory.Cyclotomic.PadicTower.DifferentBound
import TauCeti.NumberTheory.Cyclotomic.PadicTower.Ramification
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicNorm
import TauCeti.NumberTheory.LocalField.Herbrand.Basic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.IntermediateField

/-!
# Trace-one elements of small norm over the cyclotomic tower of `ℚ_p`

Let `Ω = PadicAlgCl p` and `K_∞ = ℚ_p(μ_{p^∞})`, the full cyclotomic tower inside `Ω`. Every
finite extension `E` of `K_∞` inside `Ω` contains elements of trace one whose norm is as close
to `1` as we like: for every `c > 1` there is `y ∈ E` with `Tr_{E/K_∞}(y) = 1` and `‖y‖ < c`.
In the additive normalization `v(p) = 1`, this is a trace-one element with `v(y) > -δ` for any
prescribed `δ > 0`. Over an unramified `ℤ_p`-extension instead of `K_∞` the statement fails, so
it reflects the deep ramification of the cyclotomic tower.

These elements are the trace-one weights of uniformly bounded norm that the trace criterion for
the vanishing of continuous `H¹` asks of the finite quotients of `Gal(Ω / K_∞)`.

The proof descends to the finite levels `K_j = ℚ_p(μ_{p^{j+1}})`. Write `E ⊆ K_∞(x)` with
`ℚ_p(x)` finite Galois over `ℚ_p`. Once `K_j` contains the coefficients of the minimal
polynomial of `x` over `K_∞`, the embeddings of `K_∞(x)` over `K_∞` restrict bijectively to those
of `K_j(x)` over `K_j`, so the two traces agree on `K_j(x)`. In `K_j(x) = K_j ℚ_p(x)` the relative
different is bounded by a constant depending only on `ℚ_p(x)`, divided by the absolute
ramification index `p ^ j (p - 1)` of `K_j`, and the fractional trace formula supplies a trace-one
element of correspondingly small norm. A trace from `K_∞(x)` down to `E` finishes the argument.

## Main results

* `TauCeti.exists_trace_eq_one_norm_lt_of_cyclotomicTower`: every finite extension of `K_∞` has
  trace-one elements of norm less than any `c > 1`.

## References

* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §13.1,
  Lemma 13.1.10 and the proof of Theorem 13.1.2, and §14.1, Lemma 14.1.3.
* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.1.
-/

public section

open ValuativeRel Polynomial IntermediateField TauCeti.LocalFieldsRamification
open scoped IntermediateField

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

local notation "Ω" => PadicAlgCl p
local notation "K∞" => cyclotomicTower p ℚ_[p] (PadicAlgCl p)
local notation "K" => padicCyclotomicField p (PadicAlgCl p)

section Level

private theorem padicCyclotomicField_le_cyclotomicTower (j : ℕ) : K j ≤ K∞ :=
  fun _ hz ↦ (padicCyclotomicField.mem_cyclotomicTower_iff_exists_mem p Ω).2 ⟨j, hz⟩

/-- The coefficients of a polynomial over `K_∞` lie in every sufficiently high level. -/
private theorem exists_forall_coeff_mem_padicCyclotomicField (P : (K∞)[X]) :
    ∃ j₀, ∀ j, j₀ ≤ j → ∀ n, (P.coeff n : Ω) ∈ K j := by
  classical
  have h (n : ℕ) : ∃ j, (P.coeff n : Ω) ∈ K j :=
    (padicCyclotomicField.mem_cyclotomicTower_iff_exists_mem p Ω).1 (P.coeff n).property
  choose J hJ using h
  refine ⟨P.support.sup J, fun j hj n ↦ ?_⟩
  by_cases hn : n ∈ P.support
  · exact padicCyclotomicField.monotone p Ω ((Finset.le_sup hn).trans hj) (hJ n)
  · rw [notMem_support_iff.1 hn]
    exact zero_mem _

/-- Over a level containing the coefficients of the minimal polynomial of `x` over `K_∞`, the
degree of `x` is at most its degree over `K_∞`. -/
private theorem natDegree_minpoly_padicCyclotomicField_le {x : Ω} {j : ℕ}
    (hj : ∀ n, ((minpoly K∞ x).coeff n : Ω) ∈ K j) :
    (minpoly (K j) x).natDegree ≤ (minpoly K∞ x).natDegree := by
  have hint : IsIntegral K∞ x := Algebra.IsIntegral.isIntegral x
  have hlift : (minpoly K∞ x).map (algebraMap K∞ Ω) ∈ lifts (algebraMap (K j) Ω) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, hj n⟩, rfl⟩
  obtain ⟨Q, hQ, hdeg, hmon⟩ :=
    lifts_and_natDegree_eq_and_monic hlift ((minpoly.monic hint).map _)
  have hQx : aeval x Q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hQ, eval_map, ← aeval_def, minpoly.aeval]
  calc (minpoly (K j) x).natDegree ≤ Q.natDegree :=
        natDegree_le_of_dvd (minpoly.dvd _ _ hQx) hmon.ne_zero
    _ = _ := by rw [hdeg, natDegree_map]

private theorem mem_adjoin_simple_of_mem_padicCyclotomicField {x z : Ω} {j : ℕ}
    (hz : z ∈ (K j)⟮x⟯) : z ∈ K∞⟮x⟯ := by
  rw [← mem_restrictScalars ℚ_[p], restrictScalars_adjoin] at hz ⊢
  exact adjoin.mono ℚ_[p] _ _
    (Set.union_subset_union_left _ fun w hw ↦ padicCyclotomicField_le_cyclotomicTower j hw) hz

/-- **Trace descent.** Over a level `K_j` containing the coefficients of the minimal polynomial
of `x` over `K_∞`, the trace of `K_∞(x)` over `K_∞` restricts on `K_j(x)` to the trace of
`K_j(x)` over `K_j`. -/
private theorem coe_trace_adjoin_simple_eq {x : Ω} {j : ℕ}
    (hj : ∀ n, ((minpoly K∞ x).coeff n : Ω) ∈ K j) (y : (K j)⟮x⟯) :
    ((Algebra.trace K∞ K∞⟮x⟯ ⟨y, mem_adjoin_simple_of_mem_padicCyclotomicField y.property⟩ : K∞) :
      Ω) = (Algebra.trace (K j) (K j)⟮x⟯ y : Ω) := by
  classical
  have hint : IsIntegral K∞ x := Algebra.IsIntegral.isIntegral x
  have hintL : IsIntegral (K j) x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional K∞ K∞⟮x⟯ := adjoin.finiteDimensional hint
  have : FiniteDimensional (K j) (K j)⟮x⟯ := adjoin.finiteDimensional hintL
  -- Restrict an embedding of `K_∞(x)` over `K_∞` to `K_j(x)`.
  let res (σ : K∞⟮x⟯ →ₐ[K∞] Ω) : (K j)⟮x⟯ →ₐ[K j] Ω :=
    { toFun z := σ ⟨z, mem_adjoin_simple_of_mem_padicCyclotomicField z.property⟩
      map_one' := map_one σ
      map_mul' a b := map_mul σ ⟨a, mem_adjoin_simple_of_mem_padicCyclotomicField a.property⟩
        ⟨b, mem_adjoin_simple_of_mem_padicCyclotomicField b.property⟩
      map_zero' := map_zero σ
      map_add' a b := map_add σ ⟨a, mem_adjoin_simple_of_mem_padicCyclotomicField a.property⟩
        ⟨b, mem_adjoin_simple_of_mem_padicCyclotomicField b.property⟩
      commutes' l := σ.commutes ⟨l, padicCyclotomicField_le_cyclotomicTower j l.property⟩ }
  have hinj : Function.Injective res := fun σ σ' h ↦ by
    refine adjoin_algHom_ext K∞ fun z hz ↦ ?_
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact DFunLike.congr_fun h ⟨z, mem_adjoin_simple_self (K j) z⟩
  have hcard : Fintype.card (K∞⟮x⟯ →ₐ[K∞] Ω) = Fintype.card ((K j)⟮x⟯ →ₐ[K j] Ω) := by
    refine le_antisymm (Fintype.card_le_of_injective res hinj) ?_
    rw [AlgHom.card, AlgHom.card, adjoin.finrank hint, adjoin.finrank hintL]
    exact natDegree_minpoly_padicCyclotomicField_le hj
  have hbij : Function.Bijective res := (Fintype.bijective_iff_injective_and_card res).2
    ⟨hinj, hcard⟩
  have h₁ : algebraMap K∞ Ω (Algebra.trace K∞ K∞⟮x⟯
      ⟨y, mem_adjoin_simple_of_mem_padicCyclotomicField y.property⟩) =
      ∑ σ : K∞⟮x⟯ →ₐ[K∞] Ω, σ ⟨y, mem_adjoin_simple_of_mem_padicCyclotomicField y.property⟩ :=
    trace_eq_sum_embeddings Ω
  have h₂ : algebraMap (K j) Ω (Algebra.trace (K j) (K j)⟮x⟯ y) =
      ∑ τ : (K j)⟮x⟯ →ₐ[K j] Ω, τ y :=
    trace_eq_sum_embeddings Ω
  rw [IntermediateField.algebraMap_apply] at h₁ h₂
  rw [h₁, h₂]
  exact Fintype.sum_bijective res hbij _ _ fun σ ↦ rfl

/-- `K_j(x)` is generated over `ℚ_p` by `K_j` and `ℚ_p(x)`. -/
private theorem fieldRange_sup_fieldRange_eq_top (L : IntermediateField ℚ_[p] Ω) (x : Ω)
    (hNM : ℚ_[p]⟮x⟯ ≤ L⟮x⟯.restrictScalars ℚ_[p]) :
    letI : Algebra ℚ_[p]⟮x⟯ (L⟮x⟯.restrictScalars ℚ_[p]) := (inclusion hNM).toAlgebra
    haveI : IsScalarTower ℚ_[p] ℚ_[p]⟮x⟯ (L⟮x⟯.restrictScalars ℚ_[p]) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    (IsScalarTower.toAlgHom ℚ_[p] L (L⟮x⟯.restrictScalars ℚ_[p])).fieldRange ⊔
      (IsScalarTower.toAlgHom ℚ_[p] ℚ_[p]⟮x⟯ (L⟮x⟯.restrictScalars ℚ_[p])).fieldRange = ⊤ := by
  set M := L⟮x⟯.restrictScalars ℚ_[p]
  set N := ℚ_[p]⟮x⟯
  let : Algebra N M := (inclusion hNM).toAlgebra
  have : IsScalarTower ℚ_[p] N M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine eq_top_iff.2 fun z _ ↦ ?_
  -- Compare the images in `PadicAlgCl p`: there the supremum is `L ⊔ ℚ_p(x) = M`.
  have hz : (z : Ω) ∈ ((IsScalarTower.toAlgHom ℚ_[p] L M).fieldRange ⊔
      (IsScalarTower.toAlgHom ℚ_[p] N M).fieldRange).map M.val := by
    rw [IntermediateField.map_sup, AlgHom.map_fieldRange, AlgHom.map_fieldRange]
    have hL : (M.val.comp (IsScalarTower.toAlgHom ℚ_[p] L M)).fieldRange = L := by
      rw [show M.val.comp (IsScalarTower.toAlgHom ℚ_[p] L M) = L.val from rfl, fieldRange_val]
    have hN : (M.val.comp (IsScalarTower.toAlgHom ℚ_[p] N M)).fieldRange = N := by
      rw [show M.val.comp (IsScalarTower.toAlgHom ℚ_[p] N M) = N.val from rfl, fieldRange_val]
    have hLN : L ⊔ N = M := by
      rw [← adjoin_self ℚ_[p] L, ← adjoin_union, ← restrictScalars_adjoin]
    rw [hL, hN, hLN]
    exact z.property
  obtain ⟨w, hw, hwz⟩ := (mem_map _).1 hz
  rwa [Subtype.ext hwz] at hw

/-- **Trace-one elements at finite levels.** If `ℚ_p(x)` is Galois over `ℚ_p`, there is a
constant `C` such that every level `K_j` has a trace-one element of `K_j(x)` over `K_j` of norm
at most `p ^ (C / (p ^ j (p - 1)))`. -/
private theorem exists_trace_eq_one_norm_le_padicCyclotomicField (x : Ω)
    [IsGalois ℚ_[p] ℚ_[p]⟮x⟯] :
    ∃ C : ℝ, ∀ j : ℕ, ∃ y : (K j)⟮x⟯, Algebra.trace (K j) (K j)⟮x⟯ y = 1 ∧
      ‖(y : Ω)‖ ≤ (p : ℝ) ^ (C / ((p ^ j * (p - 1) : ℕ) : ℝ)) := by
  set N := ℚ_[p]⟮x⟯
  have hxQ : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ_[p] N := adjoin.finiteDimensional hxQ
  let := finiteIntermediateFieldValuativeRel ℚ_[p] Ω N
  let := finiteIntermediateFieldTopology ℚ_[p] Ω N
  have := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] Ω N
  have := finiteIntermediateField_valuativeExtension ℚ_[p] Ω N
  obtain ⟨n, hn⟩ := exists_forall_upperRamificationGroup_natCast_eq_bot ℚ_[p] N
  refine ⟨n * (unitsPrincipal p n).index + 1, fun j ↦ ?_⟩
  set L := K j
  let := finiteIntermediateFieldValuativeRel ℚ_[p] Ω L
  let := finiteIntermediateFieldTopology ℚ_[p] Ω L
  have := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] Ω L
  have := finiteIntermediateField_valuativeExtension ℚ_[p] Ω L
  set M := L⟮x⟯.restrictScalars ℚ_[p]
  have hxL : IsIntegral L x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional L L⟮x⟯ := adjoin.finiteDimensional hxL
  have : FiniteDimensional L M := ‹FiniteDimensional L L⟮x⟯›
  have : FiniteDimensional ℚ_[p] M := Module.Finite.trans L M
  let := finiteIntermediateFieldValuativeRel ℚ_[p] Ω M
  let := finiteIntermediateFieldTopology ℚ_[p] Ω M
  have := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] Ω M
  have := finiteIntermediateField_valuativeExtension ℚ_[p] Ω M
  have := IntermediateField.valuativeExtension_of_isScalarTower_padicAlgCl L M
  have hNM : N ≤ M := adjoin_simple_le_iff.2 (mem_adjoin_simple_self L x)
  let : Algebra N M := (inclusion hNM).toAlgebra
  have : IsScalarTower ℚ_[p] N M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hsup := fieldRange_sup_fieldRange_eq_top L x hNM
  have hLK := padicCyclotomicField_le_cyclotomicTower (p := p) j
  obtain ⟨y, r, htr, hr, hbound⟩ :=
    exists_trace_eq_one_and_neg_le_div_absoluteRamificationIndex_of_le_cyclotomicTower
      p L M N hLK hsup n (hn n le_rfl)
  refine ⟨⟨y, y.property⟩, htr, ?_⟩
  have he : absoluteRamificationIndex L p = p ^ j * (p - 1) :=
    padicCyclotomicField.absoluteRamificationIndex_eq p Ω j
  have hy := (norm_coe_padicAlgCl_le_rpow_iff M y r).2 hr.ge
  refine hy.trans (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le) ?_)
  rw [← he, neg_div]
  linarith

end Level

/-- **Trace-one elements of small norm, Galois case.** If `ℚ_p(x)` is Galois over `ℚ_p`, then
for every `c > 1` the field `K_∞(x)` has an element of trace one over `K_∞ = ℚ_p(μ_{p^∞})` of
norm less than `c`. -/
private theorem exists_trace_eq_one_norm_lt_of_isGalois (x : Ω) [IsGalois ℚ_[p] ℚ_[p]⟮x⟯] {c : ℝ}
    (hc : 1 < c) : ∃ y : K∞⟮x⟯, Algebra.trace K∞ K∞⟮x⟯ y = 1 ∧ ‖(y : Ω)‖ < c := by
  obtain ⟨C, hlevel⟩ := exists_trace_eq_one_norm_le_padicCyclotomicField x
  obtain ⟨j₀, hj₀⟩ := exists_forall_coeff_mem_padicCyclotomicField (minpoly K∞ x)
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hδ : 0 < Real.logb p c := Real.logb_pos hp hc
  obtain ⟨k, hk⟩ := exists_nat_gt (C / Real.logb p c)
  set j := max j₀ k
  obtain ⟨y, htr, hy⟩ := hlevel j
  refine ⟨⟨y, mem_adjoin_simple_of_mem_padicCyclotomicField y.property⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [coe_trace_adjoin_simple_eq (hj₀ j (le_max_left _ _)), htr]
    rfl
  · refine hy.trans_lt ?_
    rw [← Real.rpow_logb (by positivity) hp.ne' (by linarith : 0 < c)]
    refine Real.rpow_lt_rpow_of_exponent_lt hp ?_
    have hpj : (k : ℝ) < ((p ^ j * (p - 1) : ℕ) : ℝ) := by
      have h1 : k < p ^ j := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).trans_le
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (le_max_right _ _))
      have h2 : p ^ j ≤ p ^ j * (p - 1) :=
        Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
      exact_mod_cast h1.trans_le h2
    rw [div_lt_iff₀ (by linarith [(div_lt_iff₀ hδ).1 hk, (by positivity : (0 : ℝ) ≤ k)])]
    rw [div_lt_iff₀ hδ] at hk
    nlinarith

variable (p) in
/-- **Trace-one elements of small norm.** Every finite extension `E` of the cyclotomic tower
`K_∞ = ℚ_p(μ_{p^∞})` inside `PadicAlgCl p` has, for every `c > 1`, an element of trace one over
`K_∞` of norm less than `c`. -/
theorem exists_trace_eq_one_norm_lt_of_cyclotomicTower (E : IntermediateField K∞ Ω)
    [FiniteDimensional K∞ E] {c : ℝ} (hc : 1 < c) :
    ∃ y : E, Algebra.trace K∞ E y = 1 ∧ ‖(y : Ω)‖ < c := by
  -- Write `E = K_∞(z)` and enlarge `ℚ_p(z)` to its Galois closure `ℚ_p(x)`.
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K∞ E
  have hE : K∞⟮(α : Ω)⟯ = E := by rw [← lift_adjoin_simple, hα, lift_top]
  set N := normalClosure ℚ_[p] ℚ_[p]⟮(α : Ω)⟯ Ω
  have : FiniteDimensional ℚ_[p] ℚ_[p]⟮(α : Ω)⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element ℚ_[p] N
  have hN : ℚ_[p]⟮(β : Ω)⟯ = N := by rw [← lift_adjoin_simple, hβ, lift_top]
  have : IsGalois ℚ_[p] ℚ_[p]⟮(β : Ω)⟯ := by rw [hN]; exact IsGalois.mk
  set E' := K∞⟮(β : Ω)⟯
  have hαN : (α : Ω) ∈ ℚ_[p]⟮(β : Ω)⟯ := by
    rw [hN]
    exact le_normalClosure _ (mem_adjoin_simple_self ℚ_[p] (α : Ω))
  have hEE' : E ≤ E' := by
    rw [← hE, adjoin_simple_le_iff, ← mem_restrictScalars ℚ_[p], restrictScalars_adjoin]
    exact adjoin.mono ℚ_[p] _ _ Set.subset_union_right hαN
  obtain ⟨y', htr, hy'⟩ := exists_trace_eq_one_norm_lt_of_isGalois (β : Ω) hc
  -- Take the trace of `y'` from `K_∞(x)` down to `E`.
  let : Algebra E E' := (inclusion hEE').toAlgebra
  have : IsScalarTower K∞ E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K∞ E' := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : FiniteDimensional E E' := Module.Finite.of_restrictScalars_finite K∞ E E'
  refine ⟨Algebra.trace E E' y', by rw [Algebra.trace_trace, htr], ?_⟩
  have : IsScalarTower ℚ_[p] E' Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic ℚ_[p] E' := Algebra.IsAlgebraic.tower_bot ℚ_[p] E' Ω
  let : NormedAlgebra ℚ_[p] E :=
    { (inferInstance : Algebra ℚ_[p] E) with
      norm_smul_le := fun r z ↦ norm_smul_le r (z : Ω) }
  let : NormedAlgebra ℚ_[p] E' :=
    { (inferInstance : Algebra ℚ_[p] E') with
      norm_smul_le := fun r z ↦ norm_smul_le r (z : Ω) }
  have : IsScalarTower ℚ_[p] E E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (norm_trace_le_of_isAlgebraic_tower ℚ_[p] (D := E) (E := E') y').trans_lt hy'

end TauCeti
