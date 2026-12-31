/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.CharPowerSeries.GaussContinuity
public import TauCeti.RingTheory.PowerSeries.Entire.Topology
import TauCeti.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Principal-minor series of diagonal matrices

The principal minors of a diagonal matrix `diagonal d` are the products `∏ i ∈ s, d i`, so its
principal-minor series `det (1 - T · diagonal d)` should be the product `∏ i, (1 - d i T)`. This
file proves this over a commutative ring, for an arbitrary index type:

* if `d` vanishes off a finite set `T`, the series is the polynomial `∏ i ∈ T, (1 - d i X)`
  (`Matrix.charPowerSeries_diagonal_of_support_subset`), with no topological hypothesis;
* over a complete ultrametric normed ring with `‖1‖ = 1`, if `d` tends to zero along the cofinite
  filter, the series is entire (`Matrix.isEntire_charPowerSeries_diagonal`) and is the
  unconditional infinite product of the linear factors `1 - d i X`, converging in the Gauss norm
  at every radius (`Matrix.hasProd_charPowerSeries_diagonal`).

The coefficient ring need not be a field or a domain, so this applies to diagonal operators over
Banach algebras of coefficients such as Tate algebras. The partial products are the series of the
finite truncations of `d`, which converge to `diagonal d` uniformly with the common null row
majorant `‖d i‖`; Gauss convergence then follows from
`TauCeti.tendsto_gaussNorm_charPowerSeries_sub_charPowerSeries_of_tendstoUniformly`.

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS **12** (1962), 69–85, §5.
-/

public section

open Filter Finset Polynomial Topology
open PowerSeries (IsEntire)
open scoped PowerSeries

namespace Matrix

variable {ι R : Type*} [DecidableEq ι]

/-- If `d` vanishes off a finite set `T`, the principal-minor series of `diagonal d` is the
polynomial `∏ i ∈ T, (1 - d i X)`. -/
theorem charPowerSeries_diagonal_of_support_subset [CommRing R] [TopologicalSpace R]
    {d : ι → R} (T : Finset ι) (hd : Function.support d ⊆ T) :
    (diagonal d).charPowerSeries = ((∏ i ∈ T, (1 - C (d i) * X) : R[X]) : R⟦X⟧) := by
  rw [← charPowerSeries_submatrix_of_row_eq_zero (diagonal d) (Function.Embedding.subtype (· ∈ T))
    fun i hi j ↦ ?_, Function.Embedding.coe_subtype, submatrix_diagonal _ _ Subtype.val_injective,
    charPowerSeries_eq_charpolyRev, charpolyRev_diagonal]
  · exact congrArg _ (prod_coe_sort T fun i ↦ 1 - C (d i) * X)
  · have hiT : i ∉ T := fun h ↦ hi ⟨⟨i, h⟩, rfl⟩
    simp [diagonal_apply, Function.notMem_support.mp fun h ↦ hiT (hd h)]

section Normed

variable [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]

/-- The principal-minor series of a diagonal matrix whose entries tend to zero is entire. -/
theorem isEntire_charPowerSeries_diagonal {d : ι → R} (hd : Tendsto d cofinite (𝓝 0)) :
    (diagonal d).charPowerSeries.IsEntire :=
  PowerSeries.isEntire_iff.2 <| isRestricted_charPowerSeries (r := fun i ↦ ‖d i‖)
    (norm_diagonal_apply_le d) (tendsto_norm_zero.comp hd)

/-- **Diagonal Fredholm series are infinite products.** If `d` tends to zero along the cofinite
filter, the principal-minor series of `diagonal d` is the unconditional product of the linear
factors `1 - d i X`, converging in the Gauss norm at every radius. -/
theorem hasProd_charPowerSeries_diagonal [CompleteSpace R] {d : ι → R}
    (hd : Tendsto d cofinite (𝓝 0)) :
    HasProd (fun i ↦ IsEntire.polynomialHom (1 - C (d i) * X))
      (⟨(diagonal d).charPowerSeries,
        IsEntire.mem_subring.2 (isEntire_charPowerSeries_diagonal hd)⟩ : IsEntire.subring R) := by
  classical
  -- The partial product over `T` is the series of the truncation of `d` to `T`.
  have hA (T : Finset ι) :
      ((∏ i ∈ T, IsEntire.polynomialHom (1 - C (d i) * X) : IsEntire.subring R) : R⟦X⟧) =
        (diagonal fun i ↦ if i ∈ T then d i else 0).charPowerSeries := by
    rw [charPowerSeries_diagonal_of_support_subset T fun i hi ↦ Finset.mem_coe.2 <|
      by_contra fun h ↦ hi (by simp [h]), ← map_prod, IsEntire.coe_polynomialHom]
    exact congrArg _ (prod_congr rfl fun i hi ↦ by simp [hi])
  have hdn : Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0) := tendsto_norm_zero.comp hd
  -- The truncations converge to `diagonal d` uniformly, with the null row majorant `‖d i‖`.
  have hunif : TendstoUniformly
      (fun (T : Finset ι) (p : ι × ι) ↦ (diagonal fun i ↦ if i ∈ T then d i else 0) p.1 p.2)
      (fun p ↦ diagonal d p.1 p.2) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    have hS : {i | ¬ ‖d i‖ < ε}.Finite := eventually_cofinite.1 (hdn.eventually (gt_mem_nhds hε))
    filter_upwards [eventually_ge_atTop hS.toFinset] with T hT
    rintro ⟨i, j⟩
    rw [dist_eq_norm', ← Matrix.sub_apply (diagonal _) (diagonal d), diagonal_sub]
    refine (norm_diagonal_apply_le _ i j).trans_lt ?_
    by_cases hiT : i ∈ T
    · simpa [hiT] using hε
    · simpa [hiT] using not_not.1 fun h ↦ hiT (hT (hS.mem_toFinset.2 h))
  have hbound (T : Finset ι) (i j : ι) :
      ‖(diagonal fun i ↦ if i ∈ T then d i else 0) i j‖ ≤ ‖d i‖ :=
    (norm_diagonal_apply_le _ i j).trans (by split_ifs <;> simp)
  refine TauCeti.PowerSeries.IsEntire.tendsto_iff.2 fun r ↦ ?_
  have : Fact (0 < (r : ℝ)) := ⟨r.property⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  simp only [← map_sub, TauCeti.PowerSeries.IsEntire.norm_restrict, AddSubgroupClass.coe_sub, hA]
  exact TauCeti.tendsto_gaussNorm_charPowerSeries_sub_charPowerSeries_of_tendstoUniformly hbound
    (norm_diagonal_apply_le d) hdn hunif r.property

/-- Removing the initial entry of a null diagonal splits off its linear Fredholm factor. -/
theorem charPowerSeries_diagonal_succ [CompleteSpace R] {d : ℕ → R} (hd : Tendsto d atTop (𝓝 0)) :
    (diagonal d).charPowerSeries =
      (1 - PowerSeries.C (d 0) * PowerSeries.X) * (diagonal fun i ↦ d (i + 1)).charPowerSeries := by
  have ht := hd.comp (tendsto_add_atTop_nat 1)
  rw [← Nat.cofinite_eq_atTop] at hd ht
  have hp := hasProd_charPowerSeries_diagonal (d := fun i ↦ d (i + 1)) ht
  have he := (hasProd_charPowerSeries_diagonal hd).unique
    (HasProd.zero_mul (f := fun i ↦ IsEntire.polynomialHom
      (1 - Polynomial.C (d i) * Polynomial.X)) hp)
  simpa only [Subring.coe_mul, IsEntire.coe_polynomialHom, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X] using
    congrArg Subtype.val he

end Normed

end Matrix
