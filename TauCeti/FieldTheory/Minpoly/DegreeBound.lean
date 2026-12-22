/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# An irreducibility test from a degree bound

`Polynomial.irreducible_of_dvd_map_comp_of_finrank_mul_natDegree_sub_one_lt` uses the
`AdjoinRoot` construction and the degree bound on a minimal polynomial to test a divisor
of a mapped composition for irreducibility. A polynomial of positive degree is also irreducible
if every irreducible factor generates a root field of the full degree.
-/

public section

namespace Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- A polynomial of positive degree is irreducible if adjoining a root of each irreducible
factor gives an extension of the full degree. -/
theorem irreducible_of_finrank_adjoinRoot {f : K[X]} (hf : 0 < f.natDegree)
    (h : ∀ g : K[X], Irreducible g → g ∣ f → Module.finrank K (AdjoinRoot g) = f.natDegree) :
    Irreducible f := by
  obtain ⟨g, hg, hdvd⟩ := exists_irreducible_of_natDegree_pos hf
  have hdeg : g.natDegree = f.natDegree :=
    finrank_quotient_span_eq_natDegree.symm.trans (h g hg hdvd)
  exact (associated_of_dvd_of_natDegree_le hdvd (ne_zero_of_natDegree_gt hf) hdeg.ge).irreducible hg

/-- Over `L`, a positive-degree polynomial `p` dividing `(g.map _).comp b` is irreducible
if the irreducible `K`-polynomial `g` has degree greater than `[L : K] * (p.natDegree - 1)`. -/
theorem irreducible_of_dvd_map_comp_of_finrank_mul_natDegree_sub_one_lt {p b : L[X]} {g : K[X]}
    (hp : 0 < p.natDegree) (hg : Irreducible g)
    (hdeg : Module.finrank K L * (p.natDegree - 1) < g.natDegree)
    (hdvd : p ∣ (g.map (algebraMap K L)).comp b) : Irreducible p := by
  rw [irreducible_iff_lt_natDegree_lt (ne_zero_of_natDegree_gt hp)
    (fun hu ↦ hp.ne' (natDegree_eq_zero_of_isUnit hu))]
  intro q hq hqdeg hqp
  obtain ⟨hqpos, hqle⟩ := Finset.mem_Ioc.mp hqdeg
  have : Nontrivial (AdjoinRoot q) :=
    (AdjoinRoot.nontrivial_iff_of_monic hq).mpr (natDegree_pos_iff_degree_pos.mp hqpos)
  let a := AdjoinRoot.root q
  have hz : aeval (aeval a b) g = 0 := by
    have hz' : aeval a ((g.map (algebraMap K L)).comp b) = 0 :=
      (AdjoinRoot.aeval_eq _).trans (AdjoinRoot.mk_eq_zero.mpr (hqp.trans hdvd))
    simpa only [aeval_comp, aeval_map_algebraMap] using hz'
  have hmin := minpoly.eq_of_irreducible hg hz
  have : Module.Finite L (AdjoinRoot q) := (AdjoinRoot.powerBasis hq.ne_zero).finite
  have : Module.Finite K (AdjoinRoot q) := Module.Finite.trans L (AdjoinRoot q)
  have hqrank : Module.finrank L (AdjoinRoot q) = q.natDegree := finrank_quotient_span_eq_natDegree
  have hle := minpoly.natDegree_le (A := K) (x := aeval a b)
  rw [← hmin, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hg.ne_zero)),
    ← Module.finrank_mul_finrank K L (AdjoinRoot q), hqrank] at hle
  have hqpred : q.natDegree ≤ p.natDegree - 1 := by omega
  exact hdeg.not_ge (hle.trans (Nat.mul_le_mul_left _ hqpred))

end Polynomial
