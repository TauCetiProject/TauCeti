/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.NumberTheory.Cyclotomic.Irreducible
public import TauCeti.Analysis.Normed.Field.DiscreteNorm
public import TauCeti.RingTheory.RootsOfUnity.Ultrametric
public import TauCeti.NumberTheory.Cyclotomic.NormalizedTrace.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.Analysis.Normed.Group.Ultra
public import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Normed.Field.NormalizedTrace.TowerBound
import TauCeti.FieldTheory.Trace

/-!
# Cyclotomic normalized traces over a base with uniformizer `p`

Let `K` be a characteristic-zero ultrametric field whose norm defines a rank-one discrete
valuation with uniformizer `p`. We use irreducibility of the `p`-power cyclotomic polynomials
over `K` from `TauCeti.NumberTheory.Cyclotomic.Irreducible`. For any algebraic normed extension `L`
containing the roots of unity of `p`-power order, the normalized trace to `K` loses at most the
factor `‖p‖⁻¹` on `K(μ_{p^∞})`.

When `K` is complete, write `K_n = K(μ_{p^(n+1)})`. A primitive root `ζ`
at level `n+1` has minimal polynomial `X^p - ζ^p` over `K_n`. The normalized trace to `K_n`
of `(ζ - 1)^j` for `j < p` equals `(-1)^j`. The nonzero terms in the relative expansion of an
element of `K_{n+1}` in powers of `ζ - 1` below `p` have pairwise distinct norms, so the trace
loses at most the factor `‖p‖^(-1/p^(n+1))`. Composing the traces yields the uniform bound
`‖p‖^(-1/(p^n*(p-1)))` on the entire tower. No hypothesis on the cardinality of the
residue field is required.

## Main results

* `TauCeti.normalizedTrace_primitiveRoot_succ_sub_one_pow_of_irreducible`: over an algebraic
  extension with irreducible `p^(n+2)`-th cyclotomic polynomial, the relative normalized trace
  of `(ζ - 1)^j` is `(-1)^j` for `j < p` (in `NormalizedTrace.Basic`).
* `TauCeti.norm_normalizedTrace_le_of_mem_cyclotomicTower_of_isUniformizer`: the normalized
  trace to the base of an algebraic extension loses at most the factor `‖p‖⁻¹` on the tower.
* `TauCeti.norm_normalizedTrace_adjoin_pow_eq_one_succ_le_of_isUniformizer`: over a complete
  base and an algebraic extension, the normalized trace from level `n+1` to `n` loses at most
  the factor `‖p‖^(-1/p^(n+1))`.
* `TauCeti.norm_normalizedTrace_adjoin_pow_eq_one_le_of_isUniformizer`: under the same
  hypotheses, the trace to level `n` loses at most the factor `‖p‖^(-1/(p^n*(p-1)))` on the tower.
* `TauCeti.norm_normalizedTrace_cyclotomicTower_le_of_isUniformizer`: the intrinsic bound on the
  algebraic tower for the generic completed normalized-trace construction

The corresponding level estimates over `ℚ_p` in
`TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Level.Basic` and the bound to the base
in `TauCeti.NumberTheory.Padics.AlgebraicClosure.NormalizedTrace` are instances of these results.
The intrinsic bound supplies `Algebra.normalizedTraceCompletion` from
`TauCeti.Analysis.Normed.Field.NormalizedTrace.Basic` over a complete base with uniformizer `p`.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.1.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.1.

The argument for the normalized trace to K through an expansion in powers of `ζ - 1`
is adapted from `New.Period.exists_norm_normalizedTrace_le` in `src/Lib/PadicHodge/TateSen.lean` of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

open Polynomial Algebra IntermediateField
open scoped NNReal

public section

namespace TauCeti

section Normed

variable (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
  [IsUltrametricDist K] [CharZero K]
  [(NormedField.valuation (K := K)).IsRankOneDiscrete]

local notation "v" => (NormedField.valuation (K := K))

omit [IsUltrametricDist K] [(NormedField.valuation (K := K)).IsRankOneDiscrete] in
private theorem norm_p_pos : 0 < ‖(p : K)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

section Algebraic

variable (L : Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
variable (hp : (NormedField.valuation (K := K)).IsUniformizer (p : K))
include hp

/-- The normalized trace of a p-power root of unity to an unramified base has norm at most one. -/
theorem norm_normalizedTrace_le_one_of_pow_eq_one_of_isUniformizer {ζ : L} {n : ℕ}
    (hζ : ζ ^ p ^ n = 1) : ‖normalizedTrace K L ζ‖ ≤ 1 := by
  obtain ⟨k, -, hk⟩ :=
    (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (orderOf_dvd_of_pow_eq_one hζ)
  have hprim : IsPrimitiveRoot ζ (p ^ k) := hk ▸ IsPrimitiveRoot.orderOf ζ
  rcases k with _ | m
  · rw [pow_zero, IsPrimitiveRoot.one_right_iff] at hprim
    subst hprim
    have h1 : normalizedTrace K L 1 = 1 := by
      simpa using normalizedTrace_algebraMap_apply K K L 1
    simp [h1]
  rw [normalizedTrace_minpoly, ← hprim.minpoly_eq_cyclotomic_of_irreducible
    (irreducible_cyclotomic_prime_pow_of_isUniformizer p v hp _), nextCoeff_cyclotomic_prime_pow p,
    natDegree_cyclotomic, Nat.totient_prime_pow_succ (Fact.out : p.Prime)]
  split_ifs with hm
  · subst hm
    have hcop : p.Coprime (p - 1) :=
      (Nat.coprime_self_sub_right (Fact.out : p.Prime).one_le).mpr (Nat.coprime_one_right _)
    simp [IsUltrametricDist.norm_natCast_eq_one_of_coprime
      (hp.norm_lt_one) hcop]
  · simp

/-- The normalized traces of powers of the difference from one of a p-power root of unity
are bounded by one over an unramified base. -/
theorem norm_normalizedTrace_sub_one_pow_le_one_of_isUniformizer {ζ : L} {n : ℕ}
    (hζ : ζ ^ p ^ n = 1) (i : ℕ) : ‖normalizedTrace K L ((ζ - 1) ^ i)‖ ≤ 1 := by
  rw [sub_pow, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
  have hj : (ζ ^ j) ^ p ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have h_eq : (-1) ^ (j + i) * ζ ^ j * 1 ^ (i - j) * (i.choose j : L) =
      ((((-1) ^ (j + i) * i.choose j : ℤ) : K) • ζ ^ j) := by
    rw [Algebra.smul_def]; push_cast; ring
  rw [h_eq, map_smul, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans
    (norm_normalizedTrace_le_one_of_pow_eq_one_of_isUniformizer p K L hp hj)

end Algebraic

variable (L : Type*) [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
variable (hp : (NormedField.valuation (K := K)).IsUniformizer (p : K))
include hp

section Relative

variable [Algebra.IsAlgebraic K L]

variable [CompleteSpace K]

omit [CharZero K] in
private theorem pairwise_norm_primitiveRoot_succ_smul_pow_ne
    {n : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ (n + 2)))
    (b : ℕ → K⟮ζ ^ p⟯) (s : Finset ℕ) (hs : ∀ i ∈ s, i < p ∧ b i ≠ 0) :
    (s : Set ℕ).Pairwise fun i j ↦
      ‖b i • (ζ - 1) ^ i‖ ≠ ‖b j • (ζ - 1) ^ j‖ := by
  let E := K⟮ζ ^ p⟯
  let c := ‖(p : K)‖⁻¹
  have hc : 1 < c := hp.one_lt_inv_norm
  have hμ : IsPrimitiveRoot (ζ ^ p) (p ^ (n + 1)) :=
    hζ.pow (pow_pos (Fact.out : p.Prime).pos _) (pow_succ' p (n + 1))
  have he : Module.finrank K E = p ^ n * (p - 1) := by
    have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    have : IsCyclotomicExtension {p ^ (n + 1)} K E :=
      hμ.intermediateField_adjoin_isCyclotomicExtension K
    rw [IsCyclotomicExtension.finrank E
      (irreducible_cyclotomic_prime_pow_of_isUniformizer p v hp (n + 1)),
      Nat.totient_prime_pow_succ (Fact.out : p.Prime)]
  have hπde : ‖ζ - 1‖ ^ (Module.finrank K E * p) = c⁻¹ := by
    rw [he, show p ^ n * (p - 1) * p = p ^ (n + 1) * (p - 1) by ring,
      ← Nat.totient_prime_pow_succ (Fact.out : p.Prime),
      hζ.norm'_sub_one_pow_totient_prime_pow_of_normedAlgebra K]
    exact (inv_inv _).symm
  let : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (ζ ^ p))
  have hmap (z : E) : ‖algebraMap E L z‖ = ‖z‖ := by
    rw [IntermediateField.algebraMap_apply, AddSubgroupClass.coe_norm]
  refine pairwise_norm_smul_pow_ne_of_norm_pow_eq_zpow hmap hc hπde fun j hj ↦ ?_
  obtain ⟨k, hk⟩ := hp.exists_norm_pow_finrank_eq_zpow E (hs j hj).2
  refine ⟨(hs j hj).1, -k, ?_⟩
  simpa only [c, inv_zpow', neg_neg] using hk

/-- The normalized trace between consecutive levels of the cyclotomic tower loses at most
the inverse norm of p to the power 1 / p^(n+1), over any complete base with uniformizer p. -/
theorem norm_normalizedTrace_primitiveRoot_succ_le_of_isUniformizer
    {n : ℕ} {ζ x : L} (hζ : IsPrimitiveRoot ζ (p ^ (n + 2))) (hx : x ∈ K⟮ζ⟯) :
    ‖normalizedTrace K⟮ζ ^ p⟯ L x‖ ≤
      (‖(p : K)‖⁻¹) ^ ((p : ℝ) ^ (n + 1))⁻¹ * ‖x‖ := by
  classical
  let E := K⟮ζ ^ p⟯
  obtain ⟨b, rfl⟩ :=
    TauCeti.Algebra.exists_sum_smul_sub_one_pow_eq_of_mem_adjoin (Fact.out : p.Prime).ne_zero hx
  let π := ζ - 1
  let c := ‖(p : K)‖⁻¹
  let C := c ^ ((p : ℝ) ^ (n + 1))⁻¹
  have hc : 1 < c := hp.one_lt_inv_norm
  have hC : 0 < C := Real.rpow_pos_of_pos (zero_lt_one.trans hc) _
  have hπC : ‖π‖ ^ (p - 1) * C = 1 := by
    have he : ‖π‖ ^ (p - 1) = C⁻¹ := by
      rw [hζ.norm'_sub_one_pow_sub_one K]
      simp only [C, c, Real.inv_rpow (norm_nonneg _), inv_inv]
    rw [he, inv_mul_cancel₀ hC.ne']
  have hπ1 : ‖π‖ ≤ 1 := hζ.norm'_sub_one_le_one
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  rw [← Finset.sum_filter_ne_zero]
  refine IsUltrametricDist.norm_map_sum_le_mul_of_pairwise_ne
    (normalizedTrace E L).toAddMonoidHom _ _ hC.le ?_ ?_
  · refine pairwise_norm_primitiveRoot_succ_smul_pow_ne p K L hp hζ b _ fun j hj ↦ ?_
    obtain ⟨hj, hj0⟩ := Finset.mem_filter.mp hj
    exact ⟨Finset.mem_range.mp hj, fun h ↦ hj0 (by simp [h])⟩
  intro i hi
  have hip := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  rw [LinearMap.toAddMonoidHom_coe]
  rw [map_smul, normalizedTrace_primitiveRoot_succ_sub_one_pow_of_irreducible p K L hζ
      (irreducible_cyclotomic_prime_pow_of_isUniformizer p v hp (n + 2)) hip,
    smul_eq_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  exact norm_le_mul_norm_smul_pow_of_le_one (b i)
    (by rw [IntermediateField.algebraMap_apply, AddSubgroupClass.coe_norm])
    hπ1 (Nat.le_sub_one_of_lt hip) hπC

/-- The normalized trace from the roots of order p^(n+2) to the level of order p^(n+1)
loses at most the inverse norm of p to the power 1 / p^(n+1). -/
theorem norm_normalizedTrace_adjoin_pow_eq_one_succ_le_of_isUniformizer
    (n : ℕ) [HasEnoughRootsOfUnity L (p ^ (n + 2))] {x : L}
    (hx : x ∈ IntermediateField.adjoin K {z : L | z ^ p ^ (n + 2) = 1}) :
    ‖normalizedTrace (IntermediateField.adjoin K {z : L | z ^ p ^ (n + 1) = 1}) L x‖ ≤
      (‖(p : K)‖⁻¹) ^ ((p : ℝ) ^ (n + 1))⁻¹ * ‖x‖ := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (p ^ (n + 2))
  have hμ : IsPrimitiveRoot (ζ ^ p) (p ^ (n + 1)) :=
    hζ.pow (pow_pos (Fact.out : p.Prime).pos _) (pow_succ' p (n + 1))
  rw [← hμ.adjoin_singleton_eq_adjoin_nth_roots]
  rw [← hζ.adjoin_singleton_eq_adjoin_nth_roots] at hx
  exact norm_normalizedTrace_primitiveRoot_succ_le_of_isUniformizer p K L hp hζ hx

variable [∀ n, HasEnoughRootsOfUnity L (p ^ n)]

/-- The normalized traces from the cyclotomic tower to the level generated by the roots
of order p^(n+1) are uniformly bounded. The bound tends to one as n increases. -/
theorem norm_normalizedTrace_adjoin_pow_eq_one_le_of_isUniformizer (n : ℕ) {x : L}
    (hx : x ∈ cyclotomicTower p K L) :
    ‖normalizedTrace (IntermediateField.adjoin K {z : L | z ^ p ^ (n + 1) = 1}) L x‖ ≤
      (‖(p : K)‖⁻¹) ^ ((p : ℝ) ^ n * ((p : ℝ) - 1))⁻¹ * ‖x‖ := by
  let E (j : ℕ) := IntermediateField.adjoin K {z : L | z ^ p ^ (j + 1) = 1}
  let c := ‖(p : K)‖⁻¹
  have hc : 1 < c := hp.one_lt_inv_norm
  have hmono : Monotone E := fun _ _ h ↦ monotone_adjoin_pow_eq_one p K L (Nat.succ_le_succ h)
  let : NormedAlgebra (E n) L :=
    { (inferInstance : Algebra (E n) L) with
      norm_smul_le := fun a y ↦ by
        rw [Algebra.smul_def, norm_mul, IntermediateField.algebraMap_apply,
          AddSubgroupClass.coe_norm] }
  let F (j : ℕ) : IntermediateField (E n) L :=
    IntermediateField.extendScalars (hmono (Nat.le_add_right n j))
  have hF0 : F 0 = ⊥ := by simp [F]
  let r := (p : ℝ)⁻¹
  let d := ((p : ℝ) ^ (n + 1))⁻¹
  let C (j : ℕ) := c ^ (d * r ^ j)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hp1
  have hd0 : 0 ≤ d := by positivity
  have hstep (j : ℕ) (y : L) (hy : y ∈ F (j + 1)) :
      ‖normalizedTrace (F j) L y‖ ≤ C j * ‖y‖ := by
    have hy' : y ∈ E (n + j + 1) := by
      simpa only [F, IntermediateField.mem_extendScalars, Nat.add_assoc] using hy
    have he : d * r ^ j = ((p : ℝ) ^ (n + j + 1))⁻¹ := by
      rw [show n + j + 1 = n + 1 + j by omega, pow_add]
      simp [d, r, mul_comm, inv_pow]
    -- Extending scalars leaves the subfield of L, its norm and its inclusion unchanged.
    change ‖normalizedTrace (E (n + j)) L y‖ ≤ C j * ‖y‖
    simpa only [C, c, he] using
      norm_normalizedTrace_adjoin_pow_eq_one_succ_le_of_isUniformizer p K L hp (n + j) hy'
  obtain ⟨m, hm⟩ := mem_cyclotomicTower_iff.mp hx
  let k := m - n
  have hxk : x ∈ F k := by
    simp only [F, IntermediateField.mem_extendScalars]
    exact monotone_adjoin_pow_eq_one p K L (show m ≤ n + k + 1 by omega) hm
  refine (norm_normalizedTrace_le_prod_of_step (E n) L F hF0 C hstep k x hxk).trans ?_
  have hgeom : (∑' j : ℕ, d * r ^ j) = ((p : ℝ) ^ n * ((p : ℝ) - 1))⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    dsimp [d, r]
    rw [pow_succ]
    field_simp
  have hsum : (∑ j ∈ Finset.range k, d * r ^ j) ≤ (∑' j : ℕ, d * r ^ j) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left d).sum_le_tsum _
      (fun j _ ↦ mul_nonneg hd0 (pow_nonneg hr0 j))
  rw [hgeom] at hsum
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
  rw [show (∏ j ∈ Finset.range k, C j) = c ^ (∑ j ∈ Finset.range k, d * r ^ j) by
    rw [Real.rpow_sum_of_pos (zero_lt_one.trans hc)]]
  exact Real.rpow_le_rpow_of_exponent_le hc.le hsum

end Relative

variable [∀ n, HasEnoughRootsOfUnity L (p ^ n)]

section Ambient

variable [Algebra.IsAlgebraic K L]

/-- Tate's normalized trace bound on the cyclotomic tower over a discretely normed base
whose uniformizer is p. The bound is the inverse norm of p. -/
theorem norm_normalizedTrace_le_of_mem_cyclotomicTower_of_isUniformizer {z : L}
    (hz : z ∈ cyclotomicTower p K L) :
    ‖normalizedTrace K L z‖ ≤ ‖(p : K)‖⁻¹ * ‖z‖ := by
  classical
  obtain ⟨n, hn⟩ := mem_cyclotomicTower_iff.mp hz
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (p ^ (n + 1))
  obtain ⟨a, rfl⟩ := hζ.exists_sum_smul_sub_one_pow_eq
    (monotone_adjoin_pow_eq_one p K L n.le_succ hn)
  let e := (p ^ (n + 1)).totient
  let π := ζ - 1
  have hp0 := norm_p_pos p K
  have hπe : ‖π‖ ^ e = ‖(p : K)‖ :=
    hζ.norm'_sub_one_pow_totient_prime_pow_of_normedAlgebra K
  have hπ1 : ‖π‖ ≤ 1 := hζ.norm'_sub_one_le_one
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  rw [← Finset.sum_filter_ne_zero]
  refine IsUltrametricDist.norm_map_sum_le_mul_of_pairwise_ne
    (normalizedTrace K L).toAddMonoidHom _ _ (by positivity) ?_ ?_
  · refine hp.pairwise_norm_smul_pow_ne hπe fun j hj ↦ ?_
    obtain ⟨hj, hj0⟩ := Finset.mem_filter.mp hj
    exact ⟨Finset.mem_range.mp hj, fun h ↦ hj0 (by simp [h])⟩
  intro i hi
  have hie : i ≤ e := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
  rw [LinearMap.toAddMonoidHom_coe]
  calc ‖normalizedTrace K L (a i • π ^ i)‖ ≤ ‖a i‖ := by
        rw [map_smul, norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_normalizedTrace_sub_one_pow_le_one_of_isUniformizer p K L hp hζ.pow_eq_one i)
    _ ≤ ‖(p : K)‖⁻¹ * ‖a i • π ^ i‖ :=
      norm_le_mul_norm_smul_pow_of_le_one (a i) (norm_algebraMap' L _) hπ1 hie
        (by rw [hπe, mul_inv_cancel₀ hp0.ne'])

end Ambient

/-- The uniformizer-base trace bound on the algebraic cyclotomic tower itself. -/
theorem norm_normalizedTrace_cyclotomicTower_le_of_isUniformizer
    (x : cyclotomicTower p K L) :
    ‖normalizedTrace K (cyclotomicTower p K L) x‖ ≤ ‖(p : K)‖⁻¹ * ‖x‖ := by
  let E := cyclotomicTower p K L
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension (Set.range (p ^ · : ℕ → ℕ)) K E :=
    isCyclotomicExtension_cyclotomicTower p K L
  let : Algebra.IsIntegral K E := IsCyclotomicExtension.integral (Set.range (p ^ · : ℕ → ℕ)) K E
  apply norm_normalizedTrace_le_of_mem_cyclotomicTower_of_isUniformizer p K E hp
  have hx := IsCyclotomicExtension.adjoin_roots (S := Set.range (p ^ · : ℕ → ℕ)) (A := K) x
  rw [cyclotomicTower_def, ← IntermediateField.mem_toSubalgebra]
  apply (IntermediateField.algebra_adjoin_le_adjoin K _)
  refine Algebra.adjoin_mono (fun y hy ↦ ?_) hx
  obtain ⟨_, ⟨n, rfl⟩, -, hy⟩ := hy
  exact ⟨n, hy⟩

end Normed

end TauCeti
