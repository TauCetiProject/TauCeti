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
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.Trace
import TauCeti.NumberTheory.Cyclotomic.PadicTower.DifferentBound
import TauCeti.NumberTheory.Cyclotomic.PadicTower.Ramification
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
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

The same holds over every intermediate field `F ⊇ K_∞` of `Ω`, for instance `K(μ_{p^∞})` for a
finite extension `K / ℚ_p`: every finite extension `E / F` has trace-one elements of norm less
than any `c > 1`. These elements are the trace-one weights of uniformly bounded norm that the
trace criterion for the vanishing of continuous `H¹` asks of the finite quotients of
`Gal(Ω / F)`.

The proof descends to the finite levels `K_j = ℚ_p(μ_{p^{j+1}})`. Write `E ⊆ K_∞(x)` with
`ℚ_p(x)` finite Galois over `ℚ_p`. Once `K_j` contains the coefficients of the minimal
polynomial of `x` over `K_∞`, the extension `K_∞(x) / K_∞` is the base change of `K_j(x) / K_j`,
so the two traces agree on `K_j(x)`. In `K_j(x) = K_j ℚ_p(x)` the relative
different is bounded by a constant depending only on `ℚ_p(x)`, divided by the absolute
ramification index `p ^ j (p - 1)` of `K_j`, and the fractional trace formula supplies a trace-one
element of correspondingly small norm. A trace from `K_∞(x)` down to `E` finishes the argument.

For a general `F ⊇ K_∞`, write `E = F(a)`. The field `k = K_∞(coefficients of the minimal
polynomial of a over F)` is finite over `K_∞` and lies in `F`, so the trace of `F(a) / F`
restricts on `k(a)` to the trace of `k(a) / k`. A trace-one element `z` of `k(a)` over `K_∞`
becomes one over `k` after division by its trace `u` down to `k`; since `u` has trace one over
`K_∞`, it has norm at least `1`, so the division does not increase the norm.

## Main results

* `TauCeti.exists_trace_eq_one_norm_lt_of_cyclotomicTower_le`: for every intermediate field
  `F ⊇ K_∞` of `Ω`, every finite extension of `F` has trace-one elements over `F` of norm less
  than any `c > 1`.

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

private theorem mem_adjoin_simple_of_le {k F : IntermediateField ℚ_[p] Ω} (h : k ≤ F) {x z : Ω}
    (hz : z ∈ k⟮x⟯) : z ∈ F⟮x⟯ := by
  rw [← mem_restrictScalars ℚ_[p], restrictScalars_adjoin] at hz ⊢
  exact adjoin.mono ℚ_[p] _ _ (Set.union_subset_union_left _ fun _ hw ↦ h hw) hz

/-- **Trace-one elements at finite levels.** If `ℚ_p(x)` is Galois over `ℚ_p`, there is a
constant `C` such that every level `K_j` has a trace-one element of `K_j(x)` over `K_j` of norm
at most `p ^ (C / (p ^ j (p - 1)))`. -/
private theorem exists_trace_eq_one_norm_le_padicCyclotomicField (x : Ω)
    [IsGalois ℚ_[p] ℚ_[p]⟮x⟯] :
    ∃ C : ℝ, ∀ j : ℕ, ∃ y : (K j)⟮x⟯, Algebra.trace (K j) (K j)⟮x⟯ y = 1 ∧
      ‖(y : Ω)‖ ≤ (p : ℝ) ^ (C / ((p ^ j * (p - 1) : ℕ) : ℝ)) := by
  set N := ℚ_[p]⟮x⟯
  have : FiniteDimensional ℚ_[p] N := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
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
  -- `M` is `L⟮x⟯` with scalars restricted to `ℚ_p`: by definition it has the same carrier and the
  -- same `L`-algebra structure, so finiteness, elements and traces over `L` carry over unchanged.
  have : FiniteDimensional L M := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : FiniteDimensional ℚ_[p] M := Module.Finite.trans L M
  let := finiteIntermediateFieldValuativeRel ℚ_[p] Ω M
  let := finiteIntermediateFieldTopology ℚ_[p] Ω M
  have := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] Ω M
  have := finiteIntermediateField_valuativeExtension ℚ_[p] Ω M
  -- `«K»` is quoted because `K` is the local notation for the levels.
  have : ValuativeExtension L M := .of_isScalarTower («K» := ℚ_[p]) (M := L) (N := M)
  have hNM : N ≤ M := adjoin_simple_le_iff.2 (mem_adjoin_simple_self L x)
  let : Algebra N M := (inclusion hNM).toAlgebra
  have : IsScalarTower ℚ_[p] N M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- `M = L(x)` is generated over `ℚ_p` by `L` and `N = ℚ_p(x)`.
  have hsup : (IsScalarTower.toAlgHom ℚ_[p] L M).fieldRange ⊔
      (IsScalarTower.toAlgHom ℚ_[p] N M).fieldRange = ⊤ := by
    -- The generator `AdjoinSimple.gen L x` of `L(x)`, viewed in `M = L(x)`.
    let t : M := ⟨x, mem_adjoin_simple_self L x⟩
    have hadj : L⟮t⟯ = ⊤ := adjoin_adjoinSimple_gen_eq_top x
    have hN : (IsScalarTower.toAlgHom ℚ_[p] N M).fieldRange = ℚ_[p]⟮t⟯ := by
      rw [AlgHom.fieldRange_eq_map, ← adjoin_adjoinSimple_gen_eq_top (F := ℚ_[p]) x, adjoin_map,
        Set.image_singleton]
      -- `algebraMap N M` is the inclusion, so both generators are `x`.
      rw [show IsScalarTower.toAlgHom ℚ_[p] N M (AdjoinSimple.gen ℚ_[p] x) = t from Subtype.ext rfl]
    rw [hN, sup_comm]
    exact TauCeti.IntermediateField.adjoin_sup_fieldRange_eq_top ℚ_[p] L M hadj
  obtain ⟨y, r, htr, hr, hbound⟩ :=
    exists_trace_eq_one_and_neg_le_div_absoluteRamificationIndex_of_le_cyclotomicTower
      p L M N (padicCyclotomicField.le_cyclotomicTower p Ω j) hsup n (hn n le_rfl)
  -- As noted above, `y : M` is an element of `L⟮x⟯` and `htr` is its trace over `L` there.
  refine ⟨⟨y, y.property⟩, htr, ?_⟩
  have hy := (norm_coe_padicAlgCl_le_rpow_iff M y r).2 hr.ge
  refine hy.trans (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le) ?_)
  rw [← padicCyclotomicField.absoluteRamificationIndex_eq p Ω j, neg_div]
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
  refine ⟨⟨y, mem_adjoin_simple_of_le (padicCyclotomicField.le_cyclotomicTower p Ω j)
    y.property⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [coe_trace_adjoin_simple_eq_of_coeff_minpoly_mem
      (padicCyclotomicField.le_cyclotomicTower p Ω j) (hj₀ j (le_max_left _ _)), htr,
      OneMemClass.coe_one, OneMemClass.coe_one]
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

/-- **Trace-one elements of small norm over `K_∞`.** Every finite extension `E` of the cyclotomic
tower `K_∞ = ℚ_p(μ_{p^∞})` inside `PadicAlgCl p` has, for every `c > 1`, an element of trace one
over `K_∞` of norm less than `c`. -/
private theorem exists_trace_eq_one_norm_lt_of_cyclotomicTower (E : IntermediateField K∞ Ω)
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

/-- **Trace-one elements over finite extensions of `K_∞`.** If `k ⊇ K_∞` is finite over `K_∞`,
then for every `c > 1` the field `k(a)` has an element of trace one over `k` of norm less than
`c`: divide a trace-one element over `K_∞` by its trace down to `k`, which has norm at least `1`. -/
private theorem exists_trace_eq_one_norm_lt_of_finiteDimensional (k' : IntermediateField K∞ Ω)
    [FiniteDimensional K∞ k'] (a : Ω) {c : ℝ} (hc : 1 < c) :
    ∃ y : (k'.restrictScalars ℚ_[p])⟮a⟯,
      Algebra.trace (k'.restrictScalars ℚ_[p]) _ y = 1 ∧ ‖(y : Ω)‖ < c := by
  set k := k'.restrictScalars ℚ_[p]
  -- `k` and `G = k(a)` with scalars restricted to `K_∞` have, by definition, the same carriers and
  -- the same `K_∞`- and `k`-algebra structures as `k'` and `k(a)`, so finiteness, elements and
  -- traces carry over unchanged.
  set G := k⟮a⟯.restrictScalars K∞
  have : FiniteDimensional K∞ k := ‹FiniteDimensional K∞ k'›
  have : FiniteDimensional k G := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  have : FiniteDimensional K∞ G := Module.Finite.trans k G
  obtain ⟨z, hz, hzc⟩ := exists_trace_eq_one_norm_lt_of_cyclotomicTower G hc
  -- The trace `u` of `z` down to `k` has trace one over `K_∞`, hence norm at least `1`.
  have : IsScalarTower K∞ k G := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  set u : k := Algebra.trace k G z
  have hu : Algebra.trace K∞ k u = 1 := by rw [Algebra.trace_trace, hz]
  have : Algebra.IsAlgebraic ℚ_[p] k := Algebra.IsAlgebraic.tower_bot ℚ_[p] k Ω
  have hu1 : 1 ≤ ‖(u : Ω)‖ := by
    have h := norm_trace_le_of_isAlgebraic_tower ℚ_[p] (D := K∞) (E := k) u
    rwa [hu, norm_one] at h
  have hu0 : u ≠ 0 := fun h ↦ by norm_num [h] at hu1
  have htr : Algebra.trace k G (u⁻¹ • z) = 1 := by
    rw [LinearMap.map_smul, smul_eq_mul, inv_mul_cancel₀ hu0]
  refine ⟨u⁻¹ • z, htr, ?_⟩
  -- The scalar action of `k` on `G ⊆ Ω` is multiplication in `Ω`.
  rw [show ((u⁻¹ • z : G) : Ω) = (u : Ω)⁻¹ * z from rfl, norm_mul, norm_inv]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hu1)).trans_lt hzc

variable (p) in
/-- **Trace-one elements of small norm.** Let `F` be an intermediate field of `PadicAlgCl p`
containing the cyclotomic tower `K_∞ = ℚ_p(μ_{p^∞})`. Every finite extension `E` of `F` inside
`PadicAlgCl p` has, for every `c > 1`, an element of trace one over `F` of norm less than `c`. -/
theorem exists_trace_eq_one_norm_lt_of_cyclotomicTower_le (F : IntermediateField ℚ_[p] Ω)
    (hF : K∞ ≤ F) (E : IntermediateField F Ω) [FiniteDimensional F E] {c : ℝ} (hc : 1 < c) :
    ∃ y : E, Algebra.trace F E y = 1 ∧ ‖(y : Ω)‖ < c := by
  classical
  -- Write `E = F(a)`.
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  obtain ⟨a, rfl⟩ : ∃ a : Ω, F⟮a⟯ = E := ⟨α, by rw [← lift_adjoin_simple, hα, lift_top]⟩
  -- The field `k = K_∞(coefficients of the minimal polynomial of a over F)` is finite over `K_∞`
  -- and lies in `F`, so `F(a) / F` is the base change of `k(a) / k`.
  set k' : IntermediateField K∞ Ω :=
    adjoin K∞ (((minpoly F a).coeffs.image ((↑) : F → Ω) : Finset Ω) : Set Ω)
  have : FiniteDimensional K∞ k' :=
    finiteDimensional_adjoin fun _ _ ↦ Algebra.IsIntegral.isIntegral _
  set k := k'.restrictScalars ℚ_[p]
  have hkF : k ≤ F := by
    rw [show k = _ from restrictScalars_adjoin ℚ_[p] (cyclotomicTower p ℚ_[p] Ω) _]
    refine adjoin_le_iff.2 (Set.union_subset hF ?_)
    intro w hw
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
    exact b.property
  have hcoeff : ∀ n, ((minpoly F a).coeff n : Ω) ∈ k := by
    intro n
    by_cases hn : (minpoly F a).coeff n = 0
    · rw [hn, ZeroMemClass.coe_zero]
      exact zero_mem _
    · exact subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (coeff_mem_coeffs hn)))
  obtain ⟨y, htr, hy⟩ := exists_trace_eq_one_norm_lt_of_finiteDimensional k' a hc
  have hyF : (y : Ω) ∈ F⟮a⟯ := mem_adjoin_simple_of_le hkF y.property
  refine ⟨⟨y, hyF⟩, Subtype.ext ?_, hy⟩
  rw [coe_trace_adjoin_simple_eq_of_coeff_minpoly_mem hkF hcoeff y hyF, htr]
  rfl

end TauCeti
