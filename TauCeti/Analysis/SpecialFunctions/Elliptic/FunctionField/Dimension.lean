/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Parallelogram.Basic
import TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Torus.Genus

/-!
# Dimension of the space of elliptic functions with bounded poles

Allow poles of orders at most `n₁, …, nᵣ` at distinct points `u₁, …, uᵣ` of a half-open
period parallelogram and no other poles there. If the bounds have positive sum, the space of
elliptic functions satisfying them has dimension `n₁ + ⋯ + nᵣ` over `ℂ` (Armitage and Eberlein,
*Elliptic Functions*, Theorem 7.9, p. 191).

We use the divisor `D = ∑ nᵢ [uᵢ]` and represent functions by their descents to the torus.
Thus functions agreeing off a discrete set represent the same vector
(`PeriodPair.IsEllipticFunction.toMeromorphicFunction_eq_iff`). Membership in
`PeriodPair.ellipticFunctionSpace` is tested by the orders on the parallelogram
(`PeriodPair.IsEllipticFunction.toMeromorphicFunction_mem_ellipticFunctionSpace_iff`).

The dimension formula `PeriodPair.finrank_ellipticFunctionSpace` also allows negative
coefficients prescribing zeros. It follows from Riemann–Roch
(`TauCeti.RiemannSurface.finrank_divisorSheaf_of_degree_gt`) since the torus has genus one
(`TauCeti.RiemannSurface.analyticGenus_torus`).
-/

public noncomputable section

open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

namespace PeriodPair

variable (L : PeriodPair)

local notation "mk" => Quotient.mk (AddAction.orbitRel L.lattice ℂ)

/-- The space of elliptic functions whose orders are bounded below by `-D` on a period
parallelogram containing the support of `D`, viewed in the function field of the torus.
In general, coefficients at congruent points are added before imposing the bound. -/
def ellipticFunctionSpace (D : WeilDivisor ℂ) :
    Submodule ℂ (MeromorphicFunction (AddAction.orbitRel.Quotient L.lattice ℂ)) :=
  (divisorSections.toMeromorphic (WeilDivisor.pushforward mk D)).range

/-- The space is the image of the global sections for the divisor pushed down to the torus. -/
theorem ellipticFunctionSpace_def (D : WeilDivisor ℂ) :
    L.ellipticFunctionSpace D =
      (divisorSections.toMeromorphic (WeilDivisor.pushforward mk D)).range :=
  (rfl)

instance (D : WeilDivisor ℂ) :
    FiniteDimensional ℂ (L.ellipticFunctionSpace D) := by
  rw [ellipticFunctionSpace_def]
  infer_instance

variable {L} {D : WeilDivisor ℂ}

/-- For `D` supported in one period parallelogram, test the order bound once in each
lattice class. Positive coefficients permit poles and negative coefficients require zeros. -/
theorem mem_ellipticFunctionSpace_iff {a : ℂ} (hD : ↑D.support ⊆ L.periodParallelogram a)
    {F : MeromorphicFunction (AddAction.orbitRel.Quotient L.lattice ℂ)} :
    F ∈ L.ellipticFunctionSpace D ↔ ∀ z ∈ L.periodParallelogram a,
      ((-D z : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order (mk z) F := by
  have hbij : Set.BijOn mk (L.periodParallelogram a) Set.univ := by
    refine ⟨Set.mapsTo_univ _ _, fun _ hz _ hw h ↦
      eq_of_mem_periodParallelogram_of_sub_mem_lattice hz hw
        (L.lattice.orbitRelQuotient_mk_eq_mk_iff.mp h), ?_⟩
    intro x _
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    exact ⟨_, L.add_fract_sub_mem_periodParallelogram a z,
      L.lattice.orbitRelQuotient_mk_eq_mk_iff.mpr (L.add_fract_sub_sub_mem_lattice a z)⟩
  rw [ellipticFunctionSpace_def, divisorSections.mem_range_toMeromorphic_iff,
    ← Set.forall_mem_univ, hbij.surjOn.forall hbij.mapsTo]
  exact forall_congr' fun z ↦ forall_congr' fun hz ↦ by
    rw [WeilDivisor.pushforward_apply, Finsupp.mapDomain_apply' _ D hD hbij.injOn hz]

/-- For an elliptic function on `ℂ`, the order bounds on a single period parallelogram
characterize membership of its descent in the space attached to `D`. In particular,
there can be no pole at a point of that parallelogram where `D z = 0`. -/
theorem IsEllipticFunction.toMeromorphicFunction_mem_ellipticFunctionSpace_iff
    {f : ℂ → ℂ} (hf : L.IsEllipticFunction f) {a : ℂ}
    (hD : ↑D.support ⊆ L.periodParallelogram a) :
    hf.toMeromorphicFunction ∈ L.ellipticFunctionSpace D ↔
      ∀ z ∈ L.periodParallelogram a, ((-D z : ℤ) : WithTop ℤ) ≤ _root_.meromorphicOrderAt f z := by
  simp only [mem_ellipticFunctionSpace_iff hD, hf.order_toMeromorphicFunction_mk]

variable (L) in
/-- **Dimension of elliptic functions with prescribed pole bounds.** For a divisor of positive
degree the dimension is the sum of its coefficients. For an effective divisor supported in
a period parallelogram, this is the sum of the allowed pole orders. -/
theorem finrank_ellipticFunctionSpace (hD : 0 < WeilDivisor.degree D) :
    (Module.finrank ℂ (L.ellipticFunctionSpace D) : ℤ) = WeilDivisor.degree D := by
  let E := WeilDivisor.pushforward mk D
  have hdeg : WeilDivisor.degree E = WeilDivisor.degree D :=
    WeilDivisor.degree_pushforward _ _
  have h := finrank_divisorSheaf_of_degree_gt (D := E) (by
    rw [analyticGenus_torus, hdeg]
    omega)
  rw [analyticGenus_torus, hdeg, (divisorSheafSectionsEquiv E ⊤).finrank_eq] at h
  rw [ellipticFunctionSpace_def, LinearMap.finrank_range_of_inj
    (divisorSections.toMeromorphic_injective E)]
  simpa using h

end PeriodPair
