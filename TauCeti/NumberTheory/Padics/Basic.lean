/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Module.Finite.Dual
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Basic instances for the `p`-adic numbers

This file provides a direct instance for the nontriviality of `ℚ_[p]`, already implied by
its field structure, and an instance expressing that `2` is invertible. These instances support
finite-dimensional constructions and algebraic trace and norm calculations over the `p`-adic field.

It also records that the scalar action of `ℤ_[p]` on `ℚ_[p]` multiplies norms,
`‖a • x‖ = ‖a‖ * ‖x‖`. In particular the action is contractive, so `ℚ_[p]` itself is a
coefficient ring for Mathlib's Mahler isometry `PadicInt.mahlerEquiv` and for the Amice transform
of measures on `ℤ_p`.

Finally, it records that the inclusion `PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]` is the structure
map of the `ℤ_[p]`-algebra `ℚ_[p]`, and that it is a topological embedding
(`PadicInt.isEmbedding_algebraMap` for the structure map) of norm at most `1` whose
range is the closed unit ball (`TauCeti.range_padicInt_coe_ringHom`). These are the hypotheses
under which `ℚ_[p]`-valued measures of norm at most `1` come from `ℤ_[p]`-valued measures. It also
maps exactly the maximal ideal of `ℤ_[p]` into the open unit ball
(`PadicInt.norm_coe_ringHom_lt_one_iff`); together with the norm bound, this is the hypothesis under
which formal and normed Weierstrass degrees over `ℤ_[p]` are compared. A `ℚ_[p]`-linear form bounded
by `r` on a set is bounded by `r` on its `ℤ_[p]`-span
(`PadicInt.norm_apply_le_of_mem_span_subring`). The image of `ℤ_[p]` is a neighbourhood of zero in
`ℚ_[p]` (`PadicInt.range_algebraMap_mem_nhds_zero`), and `0` is a limit of the powers of `p`
(`PadicInt.zero_mem_closure_algebraMap_image_powers`).

For a `ℚ_[p]`-algebra `K`, the composite structure map
`TauCeti.padicIntAlgebraMap p K : ℤ_[p] →+* K` is injective when `K` is nontrivial, and continuous
when the structure map `ℚ_[p] → K` is; in a nontrivial `K` the prime `p` is nonzero
(`TauCeti.natCast_p_ne_zero`, and `TauCeti.neZero_natCast_p` as a `NeZero` fact). For a seminormed
`ℚ_[p]`-algebra `K`, it scales norms by `‖(1 : K)‖`
(`TauCeti.norm_padicIntAlgebraMap_eq_mul_norm_one`) and is bounded
(`TauCeti.exists_norm_padicIntAlgebraMap_le`), and when `‖1‖ ≤ 1`
(including the zero seminorm) it maps `ℤ_[p]` into the closed unit ball of `K`; when `‖1‖ = 1` it
is an isometry (`TauCeti.isometry_padicIntAlgebraMap`; `PadicInt.norm_algebraMap` for the structure
map of a compatible `ℤ_[p]`-algebra), the norm of a natural number in `K` is its
`p`-adic norm (`TauCeti.norm_natCast_eq_norm_padic`; for a product of nonzero natural numbers it
is `p ^ (-∑ v_p)`, `TauCeti.norm_natCast_prod_eq_rpow_neg_sum`, and multiplying by a natural number
`n` multiplies norms by `‖n‖_p`, `TauCeti.norm_natCast_mul`), so `p` itself has norm `p⁻¹`
(`TauCeti.norm_natCast_p`), less than one (`TauCeti.norm_natCast_p_lt_one`), and satisfies
`(1 : ℝ) < p` (`TauCeti.one_lt_natCast_p`; the powers `p ^ (-m)` tend to zero by
`TauCeti.tendsto_inv_natCast_p_pow`), any element of `K` is carried into the closed unit
ball by some power of `p` (`TauCeti.exists_pow_mul_norm_le_one`), and a nonzero integer
`n` has norm at least `1 / |n|` in `K` (`TauCeti.inv_abs_le_norm_intCast`; so distinct natural
numbers below `N` are at least `1 / N` apart,
`TauCeti.inv_natCast_le_norm_natCast_sub_natCast`; for natural numbers in a normed division ring,
`TauCeti.norm_inv_natCast_le` states `‖1 / n‖ ≤ n`). In a normed division
ring over `ℚ_[p]`, if `x ^ N p ^ (-m)` is a principal unit then `‖x‖ ^ N = ‖p‖ ^ m`
(`TauCeti.norm_zpow_natCast_eq_norm_natCast_zpow_of_norm_pow_mul_zpow_sub_one_lt_one`).

In such an algebra a natural number prime to `p` has norm `1`
(`TauCeti.norm_natCast_eq_one_of_not_dvd`), a nonzero integer `z` has norm `p⁻¹ ^ v_p(z)`
(`TauCeti.norm_natCast_eq_inv_pow_factorization`,
`TauCeti.norm_intCast_eq_inv_pow_factorization`), and natural numbers congruent modulo
`p ^ m` are within `p ^ (-m)` (`Nat.ModEq.norm_natCast_sub_natCast_le`). In a normed
division algebra the same holds for their integer powers when they are prime to `p`
(`Nat.ModEq.norm_natCast_zpow_sub_natCast_zpow_le`).

On the closed unit ball of an ultrametric seminormed `ℚ_[p]`-algebra, with no condition on
`‖(1 : R)‖`, the `p ^ m`-th powers of commuting elements `x` and `y` satisfy
`‖x ^ p ^ m - y ^ p ^ m‖ ≤ max (‖x - y‖ ^ 2) (p ^ (-m))`
(`TauCeti.norm_pow_prime_pow_sub_pow_prime_pow_le`).

In any seminormed `ℚ_p`-algebra, `‖p‖` is a lower bound for the norm of a positive natural number
below `p²` (`TauCeti.norm_natCast_p_le_of_lt_sq`) and for the norm of a product of positive
consecutive natural numbers both below `p²`
(`TauCeti.norm_natCast_p_le_norm_natCast_mul_succ_of_lt_sq`).

Two continuous ring homomorphisms from `ℚ_[p]` to a Hausdorff semiring are equal
(`RingHom.ext_padic_of_continuous`), since they agree on the dense subfield `ℚ`; for instance a
continuous Frobenius lift on a `p`-adic field fixes `ℚ_[p]`. For the same reason, the closure of a
subfield of a topological field over `ℚ_[p]`, such as its algebraic closure, contains `ℚ_[p]`
(`Subfield.algebraMap_padic_mem_topologicalClosure`), and so contains the field that the subfield
generates over `ℚ_[p]` (`Subfield.adjoin_padic_le_topologicalClosure`).
-/

public section

noncomputable section

namespace TauCeti

/-- A direct instance of the existing fact that the `p`-adic field has distinct zero and one. -/
-- Avoid backtracking through Henselian-ring instances during rank and freeness synthesis.
instance (p : ℕ) [Fact (Nat.Prime p)] : Nontrivial ℚ_[p] :=
  @DivisionRing.toNontrivial _ (instFieldPadic p).toDivisionRing

/-- Two is invertible in the `p`-adic field, including when `p = 2`. -/
instance instInvertibleTwoPadic (p : ℕ) [Fact (Nat.Prime p)] : Invertible (2 : ℚ_[p]) :=
  invertibleOfNonzero two_ne_zero

/-- For a prime `p`, `(1 : ℝ) < (p : ℝ)`. -/
theorem one_lt_natCast_p {p : ℕ} [Fact (Nat.Prime p)] : (1 : ℝ) < p :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

/-- For a prime `p`, `(0 : ℝ) < (p : ℝ)`. -/
theorem natCast_p_pos {p : ℕ} [Fact (Nat.Prime p)] : (0 : ℝ) < p :=
  zero_lt_one.trans one_lt_natCast_p

/-- For a prime `p`, the real numbers `p ^ (-m)` tend to zero. -/
theorem tendsto_inv_natCast_p_pow (p : ℕ) [Fact (Nat.Prime p)] :
    Filter.Tendsto (fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr natCast_p_pos.le)
    (inv_lt_one_of_one_lt₀ one_lt_natCast_p)

/-- On the closed unit ball of an ultrametric `ℚ_[p]`-algebra, the `p ^ m`-th powers of commuting
elements `x` and `y` differ by at most the larger of `‖x - y‖ ^ 2` and `p ^ (-m)`. -/
theorem norm_pow_prime_pow_sub_pow_prime_pow_le (p : ℕ) [hp : Fact p.Prime] {R : Type*}
    [SeminormedRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R] {x y : R} (hxy : Commute x y)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (m : ℕ) :
    ‖x ^ p ^ m - y ^ p ^ m‖ ≤ max (‖x - y‖ ^ 2) (((p : ℝ)⁻¹) ^ m) := by
  have hsub : ‖x - y‖ ≤ 1 := (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le hx hy)
  obtain rfl | hm := eq_or_ne m 0
  · rw [pow_zero, pow_one, pow_one, pow_zero]
    exact hsub.trans (le_max_right _ _)
  have hq : 1 < p ^ m := Nat.one_lt_pow hm hp.out.one_lt
  obtain ⟨n, hn⟩ : ∃ n, p ^ m = n + 1 + 1 := ⟨p ^ m - 2, by omega⟩
  -- The first-order term is `p ^ m` times an element of the closed unit ball.
  have hlin : ‖((n + 1 + 1 : ℕ) : R) * y ^ (n + 1) * (x - y)‖ ≤ ((p : ℝ)⁻¹) ^ m := by
    rw [← hn, mul_assoc, Nat.cast_pow, ← map_natCast (algebraMap ℚ_[p] R), ← map_pow,
      ← Algebra.smul_def, norm_smul, norm_pow, Padic.norm_p]
    refine mul_le_of_le_one_right (by positivity) ((norm_mul_le _ _).trans ?_)
    exact (mul_le_mul ((norm_pow_le' y n.succ_pos).trans (pow_le_one₀ (norm_nonneg _) hy)) hsub
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [hn, ← sub_add_cancel (x ^ (n + 1 + 1) - y ^ (n + 1 + 1))
    (((n + 1 + 1 : ℕ) : R) * y ^ (n + 1) * (x - y))]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (norm_pow_sub_pow_sub_mul_le_sq hxy hx hy (n + 1)) (hn ▸ hlin))

/-- The scalar action of `ℤ_[p]` on `ℚ_[p]` is multiplication by the inclusion, so it multiplies
norms. This also provides the contractive action `IsBoundedSMul ℤ_[p] ℚ_[p]`. -/
instance normSMulClass_padicInt_padic (p : ℕ) [Fact (Nat.Prime p)] :
    NormSMulClass ℤ_[p] ℚ_[p] :=
  ⟨fun a x ↦ by rw [Algebra.smul_def, norm_mul, PadicInt.algebraMap_apply, PadicInt.norm_coe]⟩

end TauCeti

namespace PadicInt

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- The structure map of the `ℤ_[p]`-algebra `ℚ_[p]` is the inclusion `PadicInt.Coe.ringHom`. -/
theorem algebraMap_eq_coe_ringHom : algebraMap ℤ_[p] ℚ_[p] = Coe.ringHom :=
  RingHom.ext algebraMap_apply

/-- The inclusion `ℤ_[p] → ℚ_[p]` takes values in the closed unit ball. -/
theorem norm_coe_ringHom_le_one (a : ℤ_[p]) : ‖Coe.ringHom a‖ ≤ 1 := by
  simpa using a.norm_le_one

/-- The inclusion `ℤ_[p] → ℚ_[p]` maps exactly the maximal ideal of `ℤ_[p]` into the open unit
ball. -/
theorem norm_coe_ringHom_lt_one_iff {a : ℤ_[p]} :
    ‖Coe.ringHom a‖ < 1 ↔ a ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits]
  simp

/-- The inclusion `ℤ_[p] → ℚ_[p]` is a topological embedding. -/
theorem isEmbedding_coe_ringHom : Topology.IsEmbedding (Coe.ringHom (p := p)) :=
  isometry_subtypeVal.isEmbedding

/-- The structure map `ℤ_[p] → ℚ_[p]` of the `ℤ_[p]`-algebra `ℚ_[p]` is a topological
embedding. -/
theorem isEmbedding_algebraMap : Topology.IsEmbedding (algebraMap ℤ_[p] ℚ_[p]) := by
  rw [algebraMap_eq_coe_ringHom]
  exact isEmbedding_coe_ringHom

/-- The image of `ℤ_[p]` is a neighbourhood of zero in `ℚ_[p]`. -/
theorem range_algebraMap_mem_nhds_zero :
    Set.range (algebraMap ℤ_[p] ℚ_[p]) ∈ nhds (0 : ℚ_[p]) :=
  isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨0, by simp⟩

/-- `0` is a limit of powers of `p` in `ℚ_[p]`. -/
theorem zero_mem_closure_algebraMap_image_powers :
    (0 : ℚ_[p]) ∈ closure (algebraMap ℤ_[p] ℚ_[p] '' Submonoid.powers (p : ℤ_[p])) :=
  mem_closure_of_tendsto (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one)
    (Filter.Eventually.of_forall fun n ↦ ⟨(p : ℤ_[p]) ^ n, ⟨n, rfl⟩, by simp⟩)

/-- A `ℚ_[p]`-linear form whose values on a set `s` have absolute value at most `r` has values of
absolute value at most `r` on the whole `ℤ_[p]`-span of `s`, by the ultrametric inequality. -/
theorem norm_apply_le_of_mem_span_subring {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    {f : V →ₗ[ℚ_[p]] ℚ_[p]} {s : Set V} {r : ℝ} (hr : 0 ≤ r) (hf : ∀ y ∈ s, ‖f y‖ ≤ r) {x : V}
    (hx : x ∈ Submodule.span (subring p) s) : ‖f x‖ ≤ r :=
  (f.restrictScalars (subring p)).norm_apply_le_of_mem_span
    (fun c ↦ (mem_subring_iff p).mp c.property) hr hf hx

end PadicInt

namespace TauCeti

/-- The image of the inclusion `ℤ_[p] → ℚ_[p]` is the closed unit ball. -/
@[simp]
theorem range_padicInt_coe_ringHom {p : ℕ} [Fact (Nat.Prime p)] :
    Set.range (PadicInt.Coe.ringHom (p := p)) = Metric.closedBall 0 1 := by
  rw [funext PadicInt.Coe.ringHom_apply]
  exact Subtype.range_coe_subtype.trans (Set.ext fun _ ↦ mem_closedBall_zero_iff.symm)

section Algebra

variable (p : ℕ) [Fact (Nat.Prime p)] (K : Type*) [Semiring K] [Algebra ℚ_[p] K]

/-- The structure map `ℤ_p → K` of a `ℚ_p`-algebra `K`, through `ℚ_p`. For a seminormed
`ℚ_p`-algebra with `‖1‖ = 1` it is an isometry (`TauCeti.isometry_padicIntAlgebraMap`). -/
def padicIntAlgebraMap : ℤ_[p] →+* K :=
  (algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom

variable {p K}

/-- The structure map `ℤ_p → K` is the composite of the inclusion `ℤ_p → ℚ_p` with the structure
map `ℚ_p → K`. -/
theorem padicIntAlgebraMap_def :
    padicIntAlgebraMap p K = (algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom :=
  (rfl)

@[simp]
theorem padicIntAlgebraMap_apply (a : ℤ_[p]) :
    padicIntAlgebraMap p K a = algebraMap ℚ_[p] K a := by
  rw [padicIntAlgebraMap_def, RingHom.comp_apply, PadicInt.Coe.ringHom_apply]

/-- The structure map `ℤ_p → K` is injective when `K` is nontrivial. -/
theorem padicIntAlgebraMap_injective [Nontrivial K] :
    Function.Injective (padicIntAlgebraMap p K) := by
  rw [padicIntAlgebraMap_def, RingHom.coe_comp]
  exact (algebraMap ℚ_[p] K).injective.comp PadicInt.isEmbedding_coe_ringHom.injective

/-- The structure map `ℤ_p → K` is continuous when the structure map `ℚ_p → K` is. -/
theorem continuous_padicIntAlgebraMap [TopologicalSpace K] (h : Continuous (algebraMap ℚ_[p] K)) :
    Continuous (padicIntAlgebraMap p K) := by
  rw [padicIntAlgebraMap_def, RingHom.coe_comp]
  exact h.comp PadicInt.isEmbedding_coe_ringHom.continuous

/-- In a nontrivial `ℚ_p`-algebra, the prime `p` is nonzero. -/
theorem natCast_p_ne_zero [Nontrivial K] : (p : K) ≠ 0 := by
  rw [← map_natCast (algebraMap ℚ_[p] K)]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- In a nontrivial `ℚ_p`-algebra, the prime `p` is nonzero, as a `NeZero` fact. It is not a global
instance; files that need it enable it with `attribute [local instance]`. -/
theorem neZero_natCast_p [Nontrivial K] : NeZero (p : K) := ⟨natCast_p_ne_zero⟩

end Algebra

section NormedAlgebra

variable {p : ℕ} [Fact (Nat.Prime p)] {K : Type*} [SeminormedRing K] [NormedAlgebra ℚ_[p] K]

/-- In a seminormed `ℚ_p`-algebra, the structure map `ℤ_p → K` scales norms by `‖(1 : K)‖`. -/
theorem norm_padicIntAlgebraMap_eq_mul_norm_one (a : ℤ_[p]) :
    ‖padicIntAlgebraMap p K a‖ = ‖a‖ * ‖(1 : K)‖ := by
  rw [padicIntAlgebraMap_apply, norm_algebraMap, PadicInt.norm_coe]

/-- In a seminormed `ℚ_p`-algebra with `‖1‖ = 1`, the structure map `ℤ_p → K` preserves norms. -/
theorem norm_padicIntAlgebraMap [NormOneClass K] (a : ℤ_[p]) :
    ‖padicIntAlgebraMap p K a‖ = ‖a‖ := by
  rw [norm_padicIntAlgebraMap_eq_mul_norm_one, norm_one, mul_one]

/-- In a seminormed `ℚ_p`-algebra with `‖1‖ = 1`, the structure map `ℤ_p → K` of a compatible
`ℤ_p`-algebra structure preserves norms. -/
@[simp]
theorem _root_.PadicInt.norm_algebraMap [NormOneClass K] [Algebra ℤ_[p] K]
    [IsScalarTower ℤ_[p] ℚ_[p] K] (a : ℤ_[p]) : ‖algebraMap ℤ_[p] K a‖ = ‖a‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] K, PadicInt.algebraMap_apply,
    ← padicIntAlgebraMap_apply, norm_padicIntAlgebraMap]

/-- In a seminormed `ℚ_p`-algebra, the structure map `ℤ_p → K` is bounded:
`‖padicIntAlgebraMap p K a‖ ≤ ‖(1 : K)‖ * ‖a‖`. -/
theorem exists_norm_padicIntAlgebraMap_le :
    ∃ C : ℝ, ∀ a : ℤ_[p], ‖padicIntAlgebraMap p K a‖ ≤ C * ‖a‖ :=
  ⟨‖(1 : K)‖, fun a ↦ ((norm_padicIntAlgebraMap_eq_mul_norm_one a).trans (mul_comm _ _)).le⟩

/-- In a seminormed `ℚ_p`-algebra with `‖1‖ = 1`, the structure map `ℤ_p → K` is an isometry. -/
theorem isometry_padicIntAlgebraMap [NormOneClass K] : Isometry (padicIntAlgebraMap p K) :=
  AddMonoidHomClass.isometry_of_norm _ norm_padicIntAlgebraMap

/-- In a seminormed `ℚ_p`-algebra with `‖1‖ ≤ 1`, the structure map `ℤ_p → K` takes values in the
closed unit ball. This includes the zero seminorm, where `‖1‖ = 0`. -/
theorem norm_padicIntAlgebraMap_le_one (h : ‖(1 : K)‖ ≤ 1) (a : ℤ_[p]) :
    ‖padicIntAlgebraMap p K a‖ ≤ 1 := by
  rw [norm_padicIntAlgebraMap_eq_mul_norm_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) a.norm_le_one).trans h

/-- The norm of a natural number in a seminormed `ℚ_p`-algebra with `‖1‖ = 1` is its `p`-adic
norm. -/
theorem norm_natCast_eq_norm_padic [NormOneClass K] (m : ℕ) : ‖(m : K)‖ = ‖(m : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']

/-- Multiplying by a natural number `n` in a seminormed `ℚ_p`-algebra multiplies norms by the
`p`-adic norm of `n`. -/
theorem norm_natCast_mul (n : ℕ) (z : K) : ‖(n : K) * z‖ = ‖(n : ℚ_[p])‖ * ‖z‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), ← Algebra.smul_def, norm_smul]

/-- The norm of a product of nonzero natural numbers in a seminormed `ℚ_p`-algebra with
`‖1‖ = 1` is `p ^ (-∑ v_p)`. -/
theorem norm_natCast_prod_eq_rpow_neg_sum [NormOneClass K] {ι : Type*} [Fintype ι] {L : ι → ℕ}
    (hL : ∀ i, L i ≠ 0) :
    ‖((∏ i, L i : ℕ) : K)‖ = (p : ℝ) ^ (-∑ i, (padicValNat p (L i) : ℝ)) := by
  rw [norm_natCast_eq_norm_padic (p := p), Nat.cast_prod, norm_prod, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos natCast_p_pos]
  exact Finset.prod_congr rfl fun i _ ↦ Padic.norm_natCast_eq_rpow (hL i)

/-- In a seminormed `ℚ_p`-algebra with `‖1‖ = 1`, the prime `p` has norm `p⁻¹`. -/
theorem norm_natCast_p [NormOneClass K] : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [norm_natCast_eq_norm_padic (p := p), Padic.norm_p]

/-- In a seminormed `ℚ_p`-algebra with `‖1‖ = 1`, the prime `p` has norm less than one. -/
theorem norm_natCast_p_lt_one [NormOneClass K] : ‖(p : K)‖ < 1 := by
  rw [norm_natCast_p]
  exact inv_lt_one_of_one_lt₀ one_lt_natCast_p

/-- If `x ^ N p ^ (-m)` is a principal unit of a normed division ring over `ℚ_[p]`, that is,
`‖x ^ N p ^ (-m) - 1‖ < 1`, then `‖x‖ ^ N = ‖p‖ ^ m`. -/
theorem norm_zpow_natCast_eq_norm_natCast_zpow_of_norm_pow_mul_zpow_sub_one_lt_one
    {L : Type*} [NormedDivisionRing L] [NormedAlgebra ℚ_[p] L] {x : L} {N : ℕ} {m : ℤ}
    (h : ‖x ^ N * (p : L) ^ (-m) - 1‖ < 1) : ‖x‖ ^ (N : ℤ) = ‖(p : L)‖ ^ m := by
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have hu : ‖x ^ N * (p : L) ^ (-m)‖ = 1 :=
    norm_eq_one_of_norm_one_sub_lt_one (by rwa [norm_sub_rev])
  rw [norm_mul, norm_pow, norm_zpow, zpow_neg,
    mul_inv_eq_one₀ (zpow_ne_zero _ (norm_ne_zero_iff.mpr natCast_p_ne_zero))] at hu
  rw [zpow_natCast, hu]

/-- A natural number not divisible by `p` has norm one in a seminormed `ℚ_p`-algebra with
`‖1‖ = 1`. -/
theorem norm_natCast_eq_one_of_not_dvd [NormOneClass K] {n : ℕ} (hn : ¬ p ∣ n) :
    ‖(n : K)‖ = 1 := by
  rw [norm_natCast_eq_norm_padic (p := p), Padic.norm_natCast_eq_one_iff]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn

/-- For `q` not divisible by `p`, a quotient `s / q` of natural numbers has norm at most one in a
normed division ring over `ℚ_[p]`: it is a `p`-adic integer. -/
theorem norm_natCast_div_natCast_le_one_of_not_dvd {L : Type*} [NormedDivisionRing L]
    [NormedAlgebra ℚ_[p] L] {q : ℕ} (hq : ¬ p ∣ q) (s : ℕ) : ‖(s / q : L)‖ ≤ 1 := by
  rw [norm_div, norm_natCast_eq_one_of_not_dvd hq, div_one, norm_natCast_eq_norm_padic (p := p)]
  simpa using Padic.norm_int_le_one (p := p) s

/-- A nonzero natural number `m` has norm `p⁻¹ ^ v_p(m)` in a seminormed `ℚ_p`-algebra with
`‖1‖ = 1`. -/
theorem norm_natCast_eq_inv_pow_factorization [NormOneClass K] {m : ℕ} (hm : m ≠ 0) :
    ‖(m : K)‖ = (p : ℝ)⁻¹ ^ m.factorization p := by
  have hp : p.Prime := Fact.out
  have hlt : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  rw [norm_natCast_eq_norm_padic (p := p), norm_natCast_eq_pow_multiplicity hp hlt hm,
    Nat.multiplicity_eq_factorization hp, Padic.norm_p]

/-- A nonzero integer `z` has norm `p⁻¹ ^ v_p(|z|)` in a seminormed `ℚ_p`-algebra with
`‖1‖ = 1`. -/
theorem norm_intCast_eq_inv_pow_factorization [NormOneClass K] {z : ℤ} (hz : z ≠ 0) :
    ‖(z : K)‖ = (p : ℝ)⁻¹ ^ z.natAbs.factorization p := by
  rw [← norm_natCast_eq_inv_pow_factorization (K := K) (Int.natAbs_ne_zero.mpr hz)]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z <;> simp

/-- Natural numbers congruent modulo `p ^ m` are within `p ^ (-m)` in a seminormed `ℚ_p`-algebra
with `‖1‖ = 1`. -/
theorem _root_.Nat.ModEq.norm_natCast_sub_natCast_le [NormOneClass K] {a b m : ℕ}
    (h : a ≡ b [MOD p ^ m]) : ‖(a : K) - (b : K)‖ ≤ ((p : ℝ)⁻¹) ^ m := by
  have hdvd : ((p ^ m : ℕ) : ℤ) ∣ (a : ℤ) - b := Nat.modEq_iff_dvd.mp h.symm
  have hle := (Padic.norm_int_le_pow_iff_dvd (p := p) ((a : ℤ) - b) m).mpr (by exact_mod_cast hdvd)
  rw [← map_natCast (algebraMap ℚ_[p] K) a, ← map_natCast (algebraMap ℚ_[p] K) b, ← map_sub,
    norm_algebraMap']
  simpa using hle

/-- For natural numbers prime to `p` and congruent modulo `p ^ m`, the `k`-th powers are within
`p ^ (-m)` for every integer `k`. -/
theorem _root_.Nat.ModEq.norm_natCast_zpow_sub_natCast_zpow_le {L : Type*} [NormedDivisionRing L]
    [NormedAlgebra ℚ_[p] L] {a b m : ℕ} (h : a ≡ b [MOD p ^ m]) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b)
    (k : ℤ) : ‖(a : L) ^ k - (b : L) ^ k‖ ≤ ((p : ℝ)⁻¹) ^ m :=
  have : IsUltrametricDist L := .of_normedAlgebra ℚ_[p]
  (norm_zpow_sub_zpow_le_norm_sub (norm_natCast_eq_one_of_not_dvd ha)
    (norm_natCast_eq_one_of_not_dvd hb) k).trans h.norm_natCast_sub_natCast_le

/-- Every positive natural number strictly below `p²` has norm at least `‖(p : K)‖` in a
seminormed `ℚ_p`-algebra `K`. -/
theorem norm_natCast_p_le_of_lt_sq {n : ℕ} (hn : 0 < n) (hlt : n < p ^ 2) :
    ‖(p : K)‖ ≤ ‖(n : K)‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K) p, ← map_natCast (algebraMap ℚ_[p] K) n,
    norm_algebraMap, norm_algebraMap]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hp : p.Prime := Fact.out
  by_cases hd : p ∣ n
  · obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    have hmp : m < p := by
      rwa [pow_two, Nat.mul_lt_mul_left hp.pos] at hlt
    rw [Nat.cast_mul, norm_mul,
      Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_of_lt_prime hm hmp hp), mul_one]
  · rw [Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hd), Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)

/-- In a seminormed `ℚ_p`-algebra `K`, the product of two positive consecutive natural numbers
strictly below `p²` has norm at least `‖(p : K)‖`. -/
theorem norm_natCast_p_le_norm_natCast_mul_succ_of_lt_sq {n : ℕ} (hn : 0 < n)
    (hlt : n + 1 < p ^ 2) : ‖(p : K)‖ ≤ ‖((n * (n + 1) : ℕ) : K)‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K) p, ← map_natCast (algebraMap ℚ_[p] K) (n * (n + 1)),
    norm_algebraMap, norm_algebraMap]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hp : p.Prime := Fact.out
  rw [Nat.cast_mul, norm_mul]
  by_cases hd : p ∣ n
  · have hs : ¬ p ∣ n + 1 := fun hs ↦ hp.not_dvd_one ((Nat.dvd_add_right hd).mp hs)
    rw [Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hs), mul_one]
    exact norm_natCast_p_le_of_lt_sq (K := ℚ_[p]) hn (by omega)
  · rw [Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hd), one_mul]
    exact norm_natCast_p_le_of_lt_sq (K := ℚ_[p]) n.succ_pos hlt

/-- In a seminormed `ℚ_p`-algebra `K`, multiplying any `x : K` by a sufficiently large power of
`p` puts it in the closed unit ball. -/
theorem exists_pow_mul_norm_le_one (x : K) : ∃ m : ℕ, ‖(p : K) ^ m * x‖ ≤ 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (‖(1 : K)‖ * ‖x‖) (one_lt_natCast_p (p := p))
  refine ⟨m, ?_⟩
  have hpm : ‖(p : K) ^ m‖ = ((p : ℝ) ^ m)⁻¹ * ‖(1 : K)‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] K), ← map_pow, norm_algebraMap, norm_pow, Padic.norm_p,
      inv_pow]
  have hle : ‖(p : K) ^ m * x‖ ≤ ((p : ℝ) ^ m)⁻¹ * (‖(1 : K)‖ * ‖x‖) := by
    refine (norm_mul_le _ _).trans ?_
    rw [hpm, mul_assoc]
  exact hle.trans <| (inv_mul_le_iff₀
    (pow_pos (zero_lt_one.trans (one_lt_natCast_p (p := p))) m)).2 (by simpa using hm.le)

/-- In a seminormed `ℚ_p`-algebra with `‖1‖ = 1`, an integer `n` has norm at least `1 / |n|`,
because the `p`-part of `n` divides `n`. For `n = 0` both sides are `0` by the convention
`0⁻¹ = 0`. -/
theorem inv_abs_le_norm_intCast (p : ℕ) [Fact (Nat.Prime p)] {K : Type*} [SeminormedRing K]
    [NormedAlgebra ℚ_[p] K] [NormOneClass K] (n : ℤ) : (|n| : ℝ)⁻¹ ≤ ‖(n : K)‖ := by
  rw [← norm_natAbs n, norm_natCast_eq_norm_padic (p := p), ← Int.cast_abs, ← Nat.cast_natAbs]
  exact Padic.inv_natCast_le_norm_natCast n.natAbs

/-- In a seminormed `ℚ_p`-algebra with `‖1‖ = 1`, two distinct natural numbers below `N` are at
least `1 / N` apart. -/
theorem inv_natCast_le_norm_natCast_sub_natCast (p : ℕ) [Fact (Nat.Prime p)] {K : Type*}
    [SeminormedRing K] [NormedAlgebra ℚ_[p] K] [NormOneClass K] {N i j : ℕ} (hi : i < N)
    (hj : j < N) (hij : i ≠ j) : (N : ℝ)⁻¹ ≤ ‖(i : K) - j‖ := by
  have hij' : (i : ℤ) - j ≠ 0 := sub_ne_zero.2 fun h ↦ hij (by exact_mod_cast h)
  have h := inv_abs_le_norm_intCast p (K := K) ((i : ℤ) - j)
  push_cast at h
  refine le_trans (inv_anti₀ (by exact_mod_cast abs_pos.2 hij') ?_) h
  have : |(i : ℤ) - j| ≤ N := by
    rw [abs_le]
    constructor <;> omega
  exact_mod_cast this

/-- In a normed division ring that is a normed `ℚ_p`-algebra, `‖1 / n‖ ≤ n`: the inverse form of
`Padic.inv_natCast_le_norm_natCast`. For `n = 0` the left side is `0`. -/
theorem norm_inv_natCast_le (p : ℕ) [Fact (Nat.Prime p)] {K : Type*} [NormedDivisionRing K]
    [NormedAlgebra ℚ_[p] K] (n : ℕ) : ‖(n : K)⁻¹‖ ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [norm_inv, norm_natCast_eq_norm_padic (p := p)]
  exact inv_le_of_inv_le₀ (by positivity) (Padic.inv_natCast_le_norm_natCast n)

end NormedAlgebra

/-- In a seminormed ring with `‖1‖ = 1` and a contractive `ℤ_p`-action, a natural number has norm
at most its `p`-adic norm. -/
theorem norm_natCast_le_norm_natCast_padic {p : ℕ} [Fact (Nat.Prime p)] {K : Type*}
    [SeminormedRing K] [NormOneClass K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] (m : ℕ) :
    ‖(m : K)‖ ≤ ‖(m : ℚ_[p])‖ := by
  simpa [PadicInt.norm_def] using norm_algebraMap_le_of_norm_one_le_one (A := K) norm_one.le
    (m : ℤ_[p])

end TauCeti

namespace RingHom

variable {p : ℕ} [Fact (Nat.Prime p)] {F L : Type*} [Semiring L] [TopologicalSpace L] [T2Space L]
  [FunLike F ℚ_[p] L] [RingHomClass F ℚ_[p] L]

/-- Two continuous ring homomorphisms from `ℚ_[p]` to a Hausdorff semiring are equal: they agree
on the dense subfield `ℚ`. -/
theorem ext_padic_of_continuous (f g : F) (hf : Continuous f) (hg : Continuous g) : f = g := by
  have hℚ : ∀ r : ℚ, f r = g r := fun r ↦ by
    simpa using DFunLike.congr_fun (RingHom.ext_rat
      ((f : ℚ_[p] →+* L).comp (Rat.castHom ℚ_[p])) ((g : ℚ_[p] →+* L).comp (Rat.castHom ℚ_[p]))) r
  exact DFunLike.coe_injective ((Padic.denseRange_ratCast p).equalizer hf hg (funext hℚ))

end RingHom

/-- The closure of every subfield of a topological field `L` over `ℚ_p`, for instance of `ℚ_pᵃˡᵍ`,
contains `ℚ_p`, since `ℚ` is dense in `ℚ_p`. -/
theorem Subfield.algebraMap_padic_mem_topologicalClosure {p : ℕ} [Fact p.Prime] {L : Type*}
    [Field L] [TopologicalSpace L] [IsTopologicalDivisionRing L] [Algebra ℚ_[p] L]
    [ContinuousSMul ℚ_[p] L] (s : Subfield L) (y : ℚ_[p]) :
    algebraMap ℚ_[p] L y ∈ s.topologicalClosure := by
  rw [← SetLike.mem_coe, Subfield.coe_topologicalClosure]
  refine map_mem_closure (continuous_algebraMap ℚ_[p] L) (Padic.denseRange_ratCast p y) ?_
  rintro _ ⟨q, rfl⟩
  rw [SetLike.mem_coe, map_ratCast]
  exact SubfieldClass.ratCast_mem s q

/-- **The closure of a subfield contains the field it generates over `ℚ_p`.** For a subfield `s` of
a topological field `L` over `ℚ_p`, for instance of `ℚ_pᵃˡᵍ`, every element of `ℚ_p(s)` is a limit
of elements of `s`. -/
theorem Subfield.adjoin_padic_le_topologicalClosure {p : ℕ} [Fact p.Prime] {L : Type*}
    [Field L] [TopologicalSpace L] [IsTopologicalDivisionRing L] [Algebra ℚ_[p] L]
    [ContinuousSMul ℚ_[p] L] (s : Subfield L) :
    (IntermediateField.adjoin ℚ_[p] (s : Set L)).toSubfield ≤ s.topologicalClosure := by
  rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le, Set.union_subset_iff]
  exact ⟨Set.range_subset_iff.mpr s.algebraMap_padic_mem_topologicalClosure,
    s.le_topologicalClosure⟩
