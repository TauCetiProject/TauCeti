/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.FixedPoints

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Galois characterization and approximation by integral subring towers in `ℂ_p`

Every element of `ℂ_p = PadicComplex p` integral over `ℚ_p` lies in `PadicAlgCl p`
(`PadicComplex.mem_range_coe_of_isIntegral`). By infinite Galois theory, an algebraic
`y : PadicAlgCl p` belongs to a `ℚ_p`-subalgebra `K` of `ℂ_p` whenever every
`g ∈ Gal(PadicAlgCl p / ℚ_p)` fixing all `ℚ_p`-integral elements of `K` also fixes `y`
(`PadicComplex.mem_subalgebra_of_forall_fixed`).

Combined with the Ax–Sen–Tate theorem (`PadicComplex.fixedPoints_eq_closure_fixedField`), for a
monotone directed family `B : ι → Subring ℂ_[p]` of `ℚ_p`-integral subrings whose union contains
the image of a domain `R` with `ℚ_p = Frac(R)`, every `t : ℂ_p` fixed by the pointwise stabilizer
of `⋃ i, B i` is arbitrarily close to an algebraic `x : PadicAlgCl p` with a nonzero `R`-multiple
eventually in `B i`. Under `R`-saturation on the closed unit ball, any `t` with `‖t‖ ≤ 1` is
eventually approximated arbitrarily closely by `B i` and lies in `closure (⋃ i, B i)`.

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

/-- Every element of `ℂ_p` that is integral over `ℚ_p` lies in the image of `PadicAlgCl p`. -/
theorem mem_range_coe_of_isIntegral {x : ℂ_[p]} (hx : IsIntegral ℚ_[p] x) :
    x ∈ Set.range ((↑) : PadicAlgCl p → ℂ_[p]) := by
  have hx' : IsIntegral (PadicAlgCl p) x := hx.tower_top
  have hdeg : (minpoly (PadicAlgCl p) x).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible (PadicAlgCl p) (minpoly.irreducible hx'))
  have hcoeff1 : (minpoly (PadicAlgCl p) x).coeff 1 = 1 :=
    hdeg ▸ (minpoly.monic hx').coeff_natDegree
  have hpoly : minpoly (PadicAlgCl p) x =
      Polynomial.X + Polynomial.C ((minpoly (PadicAlgCl p) x).coeff 0) := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le]
    rw [hcoeff1, map_one, one_mul]
  refine ⟨-(minpoly (PadicAlgCl p) x).coeff 0, ?_⟩
  have heval : Polynomial.aeval x (minpoly (PadicAlgCl p) x) = 0 := minpoly.aeval _ _
  rw [hpoly, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at heval
  rw [UniformSpace.Completion.coe_neg]
  exact (eq_neg_of_add_eq_zero_left heval).symm

/-- An algebraic `y : PadicAlgCl p` belongs to a `ℚ_p`-subalgebra `K` of `ℂ_p` whenever every
`g ∈ Gal(PadicAlgCl p / ℚ_p)` fixing all `ℚ_p`-integral elements of `K` also fixes `y`. -/
theorem mem_subalgebra_of_forall_fixed {K : Subalgebra ℚ_[p] ℂ_[p]} {y : PadicAlgCl p}
    (h : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      (∀ x ∈ K, IsIntegral ℚ_[p] x → g • x = x) → g y = y) :
    (y : ℂ_[p]) ∈ K := by
  let L : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    subalgebraEquivIntermediateField
      (K.comap (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]))
  suffices hy : y ∈ IntermediateField.fixedField L.fixingSubgroup by
    exact (InfiniteGalois.fixedField_fixingSubgroup L).le hy
  intro g
  refine h g.val fun x hxK hxint ↦ ?_
  obtain ⟨x', rfl⟩ := mem_range_coe_of_isIntegral hxint
  exact (UniformSpace.Completion.algEquiv_smul_coe g.val x').trans
    (congrArg ((↑) : PadicAlgCl p → ℂ_[p]) (g.property ⟨x', hxK⟩))

section DirectedTower

variable {R : Type*} [CommRing R] [IsDomain R] [Algebra R ℚ_[p]] [IsFractionRing R ℚ_[p]]
  {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {B : ι → Subring ℂ_[p]}

/-- For a monotone directed family `B : ι → Subring ℂ_[p]` of `ℚ_p`-integral subrings whose union
contains the image of `R` (`ℚ_p = Frac(R)`), any `y : PadicAlgCl p` fixed by all
`g ∈ Gal(PadicAlgCl p / ℚ_p)` fixing every `B i` pointwise has a nonzero `R`-multiple eventually
in `B i`. -/
theorem eventually_exists_mul_mem_of_forall_fixed (hmono : Monotone B)
    (hint : ∀ i, ∀ x ∈ B i, IsIntegral ℚ_[p] x)
    (hR : ∀ r : R, ∃ i, algebraMap ℚ_[p] ℂ_[p] (algebraMap R ℚ_[p] r) ∈ B i)
    {y : PadicAlgCl p}
    (h : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ i, ∀ x ∈ B i, g • x = x) → g y = y) :
    ∃ a : R, a ≠ 0 ∧ ∀ᶠ i in atTop, algebraMap ℚ_[p] ℂ_[p] (algebraMap R ℚ_[p] a) * (y : ℂ_[p]) ∈
      B i := by
  let S : Subring ℂ_[p] := ⨆ i, B i
  let φ : R →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap R ℚ_[p])
  have hRS (r : R) : φ r ∈ S := (hR r).elim fun i hi ↦ le_iSup B i hi
  have hy_mem : (y : ℂ_[p]) ∈ Algebra.adjoin ℚ_[p] (S : Set ℂ_[p]) :=
    mem_subalgebra_of_forall_fixed fun g hg ↦ h g fun i x hxB ↦
      hg x (Algebra.subset_adjoin (le_iSup B i hxB)) (hint i x hxB)
  have hclear : ∀ z ∈ Algebra.adjoin ℚ_[p] (S : Set ℂ_[p]), ∃ a : R, a ≠ 0 ∧ φ a * z ∈ S := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact ⟨1, one_ne_zero, by rwa [map_one, one_mul]⟩
    | algebraMap q =>
      obtain ⟨⟨b, ⟨a, ha⟩⟩, hq⟩ := IsLocalization.surj (nonZeroDivisors R) q
      refine ⟨a, nonZeroDivisors.ne_zero ha, ?_⟩
      have hmul : φ a * algebraMap ℚ_[p] ℂ_[p] q = φ b := by
        dsimp only [φ]
        rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, mul_comm, hq]
      rw [hmul]
      exact hRS b
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨a₁, ha₁, hx₁⟩ := ih₁
      obtain ⟨a₂, ha₂, hx₂⟩ := ih₂
      have hsum : φ (a₁ * a₂) * (x₁ + x₂) = φ a₂ * (φ a₁ * x₁) + φ a₁ * (φ a₂ * x₂) := by
        rw [map_mul]; ring
      exact ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, hsum ▸ S.add_mem (S.mul_mem (hRS a₂) hx₁)
        (S.mul_mem (hRS a₁) hx₂)⟩
    | mul x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨a₁, ha₁, hx₁⟩ := ih₁
      obtain ⟨a₂, ha₂, hx₂⟩ := ih₂
      have hprod : φ (a₁ * a₂) * (x₁ * x₂) = (φ a₁ * x₁) * (φ a₂ * x₂) := by rw [map_mul]; ring
      exact ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, hprod ▸ S.mul_mem hx₁ hx₂⟩
  obtain ⟨a, ha, hay⟩ := hclear (y : ℂ_[p]) hy_mem
  have hmem_union : φ a * (y : ℂ_[p]) ∈ ⋃ i, (B i : Set ℂ_[p]) := by
    rwa [← Subring.coe_iSup_of_directed hmono.directed_le]
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hmem_union
  exact ⟨a, ha, (eventually_ge_atTop i₀).mono fun i hi ↦ hmono hi hi₀⟩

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
    { carrier := {g | ∀ i, ∀ x ∈ B i, g • x = x}
      one_mem' := fun _ _ _ ↦ algEquiv_one_smul _
      mul_mem' := fun {g₁ g₂} h₁ h₂ i x hx ↦ by rw [algEquiv_mul_smul, h₂ i x hx, h₁ i x hx]
      inv_mem' := fun {g} hg i x hx ↦
        (congrArg (g⁻¹ • ·) (hg i x hx)).symm.trans (algEquiv_inv_smul_smul g x) }
  have ht : t ∈ closure (Set.range fun y : IntermediateField.fixedField H ↦
      ((y : PadicAlgCl p) : ℂ_[p])) := by
    rw [← fixedPoints_eq_closure_fixedField H]
    exact fun g ↦ h g.val g.property
  obtain ⟨_, ⟨y, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp ht ε hε
  obtain ⟨a, ha, hay⟩ := eventually_exists_mul_mem_of_forall_fixed hmono hint hR (y := y.val)
    fun g hg ↦ y.property ⟨g, hg⟩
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
