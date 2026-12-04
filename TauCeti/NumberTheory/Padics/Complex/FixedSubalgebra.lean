/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.FixedPoints

import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Galois characterization and approximation by integral subring towers in `ℂ_p`

By infinite Galois theory, an algebraic `y : PadicAlgCl p` belongs to a `ℚ_p`-subalgebra `K` of
`ℂ_p = PadicComplex p` whenever every `g ∈ Gal(PadicAlgCl p / ℚ_p)` fixing all `ℚ_p`-integral
elements of `K` also fixes `y` (`PadicComplex.mem_subalgebra_of_forall_fixed`).

Combined with the Ax–Sen–Tate theorem (`PadicComplex.fixedPoints_eq_closure_fixedField`), for a
monotone directed family `B : ι → Subring ℂ_[p]` of `ℚ_p`-integral subrings whose union contains
the image of a commutative ring `R` with `ℚ_p = Frac(R)`, every `t : ℂ_p` fixed by the pointwise
stabilizer of `⋃ i, B i` is arbitrarily close to an algebraic `x : PadicAlgCl p` with a nonzero
`R`-multiple eventually in `B i`. Under `R`-saturation on the closed unit ball, any `t` with
`‖t‖ ≤ 1` is eventually approximated arbitrarily closely by `B i`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/Charts.lean` (`New.Lift.Chart.mem_of_fixed_thetaPhiInvS`,
`New.Lift.Chart.eventually_exists_coeff_eq_of_fixed`).
-/

public section

open Filter Topology

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime]

/-- Scalar multiplication by an `R`-algebra base of `ℚ_[p]` on `PadicAlgCl p` is uniformly
continuous. -/
theorem uniformContinuousConstSMul_padicAlgCl (R : Type*) [CommSemiring R] [Algebra R ℚ_[p]] :
    UniformContinuousConstSMul R (PadicAlgCl p) where
  uniformContinuous_const_smul r := by
    have h : (fun x : PadicAlgCl p ↦ r • x) = fun x ↦ algebraMap R ℚ_[p] r • x :=
      funext fun x ↦ (algebraMap_smul ℚ_[p] r x).symm
    rw [h]
    exact uniformContinuous_const_smul (algebraMap R ℚ_[p] r)

/-- Scalar multiplication by `r : R` on `ℂ_[p]` agrees with scalar multiplication by
`algebraMap R ℚ_[p] r`. -/
theorem smul_eq_algebraMap_smul {R : Type*} [CommSemiring R] [Algebra R ℚ_[p]]
    (r : R) (x : ℂ_[p]) : r • x = algebraMap R ℚ_[p] r • x := by
  rw [UniformSpace.Completion.smul_def, UniformSpace.Completion.smul_def]
  congr 1
  funext a
  exact (algebraMap_smul ℚ_[p] r a).symm

/-- Scalar multiplication by `r : R` on `ℂ_[p]` is multiplication by
`algebraMap ℚ_[p] ℂ_[p] (algebraMap R ℚ_[p] r)`. -/
theorem smul_eq_algebraMap_mul {R : Type*} [CommSemiring R] [Algebra R ℚ_[p]]
    (r : R) (x : ℂ_[p]) : r • x = algebraMap ℚ_[p] ℂ_[p] (algebraMap R ℚ_[p] r) * x := by
  rw [smul_eq_algebraMap_smul, Algebra.smul_def]

/-- An algebraic `y : PadicAlgCl p` belongs to a `ℚ_p`-subalgebra `K` of `ℂ_p` whenever every
`g ∈ Gal(PadicAlgCl p / ℚ_p)` fixing all `ℚ_p`-integral elements of `K` also fixes `y`. -/
theorem mem_subalgebra_of_forall_fixed {K : Subalgebra ℚ_[p] ℂ_[p]} {y : PadicAlgCl p}
    (h : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      (∀ x ∈ K, IsIntegral ℚ_[p] x → g • x = x) → g y = y) :
    (y : ℂ_[p]) ∈ K := by
  let L : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    subalgebraEquivIntermediateField
      (K.comap (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]))
  have hL (x : PadicAlgCl p) : x ∈ L ↔ (x : ℂ_[p]) ∈ K := by
    simp [L, mem_subalgebraEquivIntermediateField, Subalgebra.mem_comap, PadicComplex.coe_eq]
  suffices hy : y ∈ IntermediateField.fixedField L.fixingSubgroup from
    (hL y).mp ((InfiniteGalois.fixedField_fixingSubgroup L).le hy)
  intro g
  refine h g.val fun x hxK hxint ↦ ?_
  obtain ⟨x', rfl⟩ := mem_range_coe_of_isIntegral hxint
  exact (UniformSpace.Completion.algEquiv_smul_coe g.val x').trans
    (congrArg ((↑) : PadicAlgCl p → ℂ_[p]) (g.property ⟨x', (hL x').mpr hxK⟩))

section DirectedTower

variable {R : Type*} [CommRing R] [Algebra R ℚ_[p]] [IsFractionRing R ℚ_[p]]
  {ι : Type*} [Preorder ι] [IsDirectedOrder ι] {B : ι → Subring ℂ_[p]}

/-- For a monotone directed family `B : ι → Subring ℂ_[p]` of `ℚ_p`-integral subrings whose union
contains the image of `R` (`ℚ_p = Frac(R)`), any `y : PadicAlgCl p` fixed by all
`g ∈ Gal(PadicAlgCl p / ℚ_p)` fixing every `B i` pointwise has a nonzero `R`-multiple eventually
in `B i`. -/
theorem exists_eventually_mul_mem_of_forall_fixed (hmono : Monotone B)
    (hint : ∀ i, ∀ x ∈ B i, IsIntegral ℚ_[p] x)
    (hR : ∀ r : R, ∃ i, algebraMap ℚ_[p] ℂ_[p] (algebraMap R ℚ_[p] r) ∈ B i)
    {y : PadicAlgCl p}
    (h : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ i, ∀ x ∈ B i, g • x = x) → g y = y) :
    ∃ a : R, a ≠ 0 ∧ ∀ᶠ i in atTop, algebraMap ℚ_[p] ℂ_[p] (algebraMap R ℚ_[p] a) * (y : ℂ_[p]) ∈
      B i := by
  have : IsDomain R := (IsFractionRing.injective R ℚ_[p]).isDomain
  have : Nonempty ι := (hR 0).elim fun i _ ↦ ⟨i⟩
  have : UniformContinuousConstSMul R (PadicAlgCl p) := uniformContinuousConstSMul_padicAlgCl R
  have : IsScalarTower R ℚ_[p] ℂ_[p] :=
    IsScalarTower.of_algebraMap_smul fun r x ↦ (smul_eq_algebraMap_smul r x).symm
  let S : Subring ℂ_[p] := ⨆ i, B i
  have hRS (r : R) : algebraMap ℚ_[p] ℂ_[p] (algebraMap R ℚ_[p] r) ∈ S :=
    (hR r).elim fun i hi ↦ le_iSup B i hi
  have hy_mem : (y : ℂ_[p]) ∈ Algebra.adjoin ℚ_[p] (S : Set ℂ_[p]) :=
    mem_subalgebra_of_forall_fixed fun g hg ↦ h g fun i x hxB ↦
      hg x (Algebra.subset_adjoin (le_iSup B i hxB)) (hint i x hxB)
  obtain ⟨⟨a, ha⟩, hay_adj⟩ :=
    multiple_mem_adjoin_of_mem_localization_adjoin (nonZeroDivisors R) ℚ_[p] (S : Set ℂ_[p])
      (y : ℂ_[p]) hy_mem
  have hay_S : (⟨a, ha⟩ : nonZeroDivisors R) • (y : ℂ_[p]) ∈ S :=
    Algebra.adjoin_induction (fun _ hx ↦ hx)
      (fun r ↦ by
        rw [IsScalarTower.algebraMap_apply R ℚ_[p] ℂ_[p]]
        exact hRS r)
      (fun _ _ _ _ ↦ S.add_mem) (fun _ _ _ _ ↦ S.mul_mem) hay_adj
  have hmem_union :
      algebraMap ℚ_[p] ℂ_[p] (algebraMap R ℚ_[p] a) * (y : ℂ_[p]) ∈ ⋃ i, (B i : Set ℂ_[p]) := by
    rw [← Subring.coe_iSup_of_directed hmono.directed_le, ← smul_eq_algebraMap_mul a (y : ℂ_[p]),
      ← Submonoid.smul_def (⟨a, ha⟩ : nonZeroDivisors R)]
    exact hay_S
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hmem_union
  exact ⟨a, nonZeroDivisors.ne_zero ha, (eventually_ge_atTop i₀).mono fun i hi ↦ hmono hi hi₀⟩

/-- Combining infinite Galois theory with Ax–Sen–Tate: any `t : ℂ_p` fixed by every
`g ∈ Gal(PadicAlgCl p / ℚ_p)` fixing each `B i` pointwise is within any `ε > 0` of an algebraic
`x : PadicAlgCl p` having a nonzero `R`-multiple eventually in `B i`. -/
theorem exists_norm_sub_lt_and_eventually_mul_mem_of_forall_fixed (hmono : Monotone B)
    (hint : ∀ i, ∀ x ∈ B i, IsIntegral ℚ_[p] x)
    (hR : ∀ r : R, ∃ i, algebraMap ℚ_[p] ℂ_[p] (algebraMap R ℚ_[p] r) ∈ B i) {t : ℂ_[p]}
    (h : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ i, ∀ x ∈ B i, g • x = x) → g • t = t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : PadicAlgCl p) (a : R), a ≠ 0 ∧ ‖t - (x : ℂ_[p])‖ < ε ∧
      ∀ᶠ i in atTop, algebraMap ℚ_[p] ℂ_[p] (algebraMap R ℚ_[p] a) * (x : ℂ_[p]) ∈ B i := by
  let H : Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    fixingSubgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (⋃ i, (B i : Set ℂ_[p]))
  have hH (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
      g ∈ H ↔ ∀ i, ∀ x ∈ B i, g • x = x := by
    simp only [H, mem_fixingSubgroup_iff, Set.mem_iUnion, forall_exists_index]
    exact ⟨fun hg i x hx ↦ hg x i hx, fun hg x i hx ↦ hg i x hx⟩
  have ht : t ∈ closure (Set.range fun y : IntermediateField.fixedField H ↦
      ((y : PadicAlgCl p) : ℂ_[p])) := by
    rw [← fixedPoints_eq_closure_fixedField H]
    exact fun g ↦ h g.val ((hH g.val).mp g.property)
  obtain ⟨_, ⟨y, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp ht ε hε
  obtain ⟨a, ha, hay⟩ := exists_eventually_mul_mem_of_forall_fixed hmono hint hR (y := y.val)
    fun g hg ↦ y.property ⟨g, (hH g).mpr hg⟩
  exact ⟨y.val, a, ha, by simpa [dist_eq_norm] using hy_dist, hay⟩

/-- If `‖t‖ ≤ 1` is fixed by the pointwise stabilizer of `⋃ i, B i` and each `B i` is `R`-saturated
on the closed unit ball of `ℂ_p`, then `t` is eventually within any `ε > 0` of `B i`. -/
theorem eventually_exists_norm_sub_lt_of_forall_fixed (hmono : Monotone B)
    (hint : ∀ i, ∀ x ∈ B i, IsIntegral ℚ_[p] x)
    (hR : ∀ r : R, ∃ i, algebraMap ℚ_[p] ℂ_[p] (algebraMap R ℚ_[p] r) ∈ B i)
    (hsat : ∀ i, ∀ a : R, a ≠ 0 → ∀ z : ℂ_[p], ‖z‖ ≤ 1 →
      algebraMap ℚ_[p] ℂ_[p] (algebraMap R ℚ_[p] a) * z ∈ B i → z ∈ B i) {t : ℂ_[p]}
    (ht : ‖t‖ ≤ 1)
    (h : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ i, ∀ x ∈ B i, g • x = x) → g • t = t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ b ∈ B i, ‖t - b‖ < ε := by
  obtain ⟨x, a, ha, hx_dist, hx_mem⟩ :=
    exists_norm_sub_lt_and_eventually_mul_mem_of_forall_fixed hmono hint hR h (lt_min hε one_pos)
  have hx_norm : ‖(x : ℂ_[p])‖ ≤ 1 := by
    rw [← sub_sub_cancel t (x : ℂ_[p]), sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max t _).trans
      (by rw [norm_neg]; exact max_le ht (hx_dist.le.trans (min_le_right ε 1)))
  exact hx_mem.mono fun i hi ↦
    ⟨(x : ℂ_[p]), hsat i a ha (x : ℂ_[p]) hx_norm hi, hx_dist.trans_le (min_le_left ε 1)⟩

end DirectedTower

end PadicComplex
