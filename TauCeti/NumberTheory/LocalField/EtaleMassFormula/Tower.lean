/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.GaloisSet.Wreath
public import TauCeti.NumberTheory.LocalField.EtaleMassFormula.WreathMass
public import TauCeti.NumberTheory.LocalField.EtaleMassFormula.Relative

/-!
# Discriminant weights of towers with a field as base

Let `ρ` be a wreath Galois set with transitive base, and let `L = ρ.baseField i` be the field
fixed by the stabilizer of any base point. Its full orbits are the orbits of the relative
Galois set `ρ.fiber i`, with the same fixed fields in the separable closure. Thus its
discriminant exponent over the ground field is the relative discriminant exponent
`d_K(ρ.fiber i)` (`TauCeti.WreathGaloisSet.discriminantExponent_eq_fiber`).

The tower law gives `m * d(L/K) ≤ d(X)`, so the subtraction in Wood's counting function is
exact. In particular
`c(ρ) = d(L/K) + (d_K(ρ.fiber i) - m * d(L/K))`
(`TauCeti.WreathGaloisSet.conductor_eq_baseField_add`). The second summand is the relative
weight evaluated by Bhargava's formula over `L`; its mass is `TauCeti.tsum_relativeGaloisSet`.
This separates the base and fibre weights in the mass formula for towers of étale algebras.

## References

* K. S. Kedlaya, *Mass formulas for local Galois representations*, IMRN 2007, rnm021, §8.
* M. M. Wood, *Mass formulas for local Galois representations to wreath products and cross
  products*, Algebra & Number Theory **2** (2008), 391–405, §2, equations (4)–(5).
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti.WreathGaloisSet

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {m n : ℕ} [NeZero m]

/-- For a transitive base, the full discriminant exponent is the discriminant exponent over
`K` of the relative Galois set on any fibre. -/
theorem discriminantExponent_eq_fiber (ρ : WreathGaloisSet K m n)
    (hρ : ρ.base.IsTransitive) (i : Fin n) :
    ρ.discriminantExponent = (ρ.fiber i).discriminantExponent := by
  let := ρ.mulAction
  let := (ρ.fiber i).mulAction
  let E := ρ.fiberOrbitEquiv hρ i
  have hs (ω : MulAction.orbitRel.Quotient Gal(SeparableClosure K/K) (Fin n × Fin m)) :
      (Quotient.mk'' (i, (E.symm ω).out) :
        MulAction.orbitRel.Quotient Gal(SeparableClosure K/K) (Fin n × Fin m)) = ω := by
    calc
      _ = E (Quotient.mk'' (E.symm ω).out) := (ρ.fiberOrbitEquiv_mk hρ i _).symm
      _ = E (E.symm ω) := congrArg E (Quotient.out_eq' _)
      _ = ω := E.apply_symm_apply ω
  rw [discriminantExponent_def, orbitDiscriminantExponent_eq_finsum K _ hs,
    ← finsum_comp_equiv E, RelativeGaloisSet.discriminantExponent_def,
    subgroupOrbitDiscriminantExponent_def]
  simp only [Equiv.symm_apply_apply]
  exact finsum_congr fun ω ↦ congrArg
    (fun H ↦ (IntermediateField.fixedField H).discriminantExponent)
    (ρ.map_stabilizer_fiber i ω.out).symm

/-- Wood's counting function, when the base is a field, is the discriminant exponent of that
field plus the relative fibre weight. Thus its mass separates into a base weight and the
relative weight occurring in `tsum_relativeGaloisSet`. -/
theorem conductor_eq_baseField_add (ρ : WreathGaloisSet K m n)
    (hρ : ρ.base.IsTransitive) (i : Fin n) :
    ρ.conductor = (ρ.baseField i).discriminantExponent +
      ((ρ.fiber i).discriminantExponent - m * (ρ.baseField i).discriminantExponent) := by
  have hbase : ρ.base.discriminantExponent = (ρ.baseField i).discriminantExponent := by
    rw [baseField_def]
    exact ρ.base.discriminantExponent_of_isTransitive hρ i
  have hle : m * ρ.base.discriminantExponent ≤ ρ.discriminantExponent := by
    rw [hbase, ρ.discriminantExponent_eq_fiber hρ i, RelativeGaloisSet.discriminantExponent_eq]
    exact Nat.le_add_right _ _
  have hmul : (m - 1) * ρ.base.discriminantExponent + ρ.base.discriminantExponent =
      m * ρ.base.discriminantExponent := by
    simpa only [Nat.add_mul, Nat.one_mul] using
      congrArg (fun k ↦ k * ρ.base.discriminantExponent)
        (Nat.sub_add_cancel (NeZero.pos m))
  rw [conductor_def, ← ρ.discriminantExponent_eq_fiber hρ i, ← hbase]
  omega

end TauCeti.WreathGaloisSet
