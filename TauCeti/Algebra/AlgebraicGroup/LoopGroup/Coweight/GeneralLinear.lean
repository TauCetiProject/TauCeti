/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Points
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Cartan

/-!
# The loops `t^λ` of the diagonal cocharacters of `GL_N`

For exponents `a : Fin N → ℤ`, the cocharacter `t ↦ diag(t^{a₀}, …, t^{a_{N-1}})` of `GL_N`
through its diagonal torus is `TauCeti.GeneralLinear.weightCocharacter a`. Its loop `t^λ` over a
commutative algebra `R` (`TauCeti.Cocharacter.loopPoint`) is the invertible diagonal matrix with
entries `t^{aᵢ}` over `R⸨t⸩`, and it sends the standard lattice `R⟦t⟧ᴺ` to the diagonal lattice
`⊕ t^{aᵢ} R⟦t⟧` (`TauCeti.ProjectiveLattice.diagonal`). These are the points of the loop
Grassmannian of `GL_N` indexed by the coweights.

The loop uses the coefficientwise algebra structure of `R⸨t⸩` over the base ring; the lattices use
Mathlib's algebra structure of `R⸨t⸩` over `R⟦t⟧`, the localization at `t`. The two do not
interact: the action of `GL_N(R⸨t⸩)` on lattices only uses the ring `R⸨t⸩`.

## Main results

* `TauCeti.GeneralLinear.pointsMulEquiv_loopPoint_weightCocharacter`: `t^λ` is
  `diag(t^{a₀}, …, t^{a_{N-1}})`.
* `TauCeti.GeneralLinear.pointsMulEquiv_loopPoint_weightCocharacter_smul_standard`: `t^λ` sends
  the standard lattice to the diagonal lattice of `a`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, in
  *Geometry of Moduli Spaces and Representation Theory*, IAS/Park City Math. Ser. 24 (2017),
  §1.1 and display (2.1.2).
-/

public section

open WithConv
open scoped LaurentSeries PowerSeries

universe u w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.GeneralLinear

variable {k : Type u} [CommRing k] {N : ℕ} (R : Type w) [CommRing R] [Algebra k R]

/-- **The loop of a diagonal cocharacter of `GL_N`.** For exponents `a`, the loop `t^λ` of the
cocharacter `t ↦ diag(t^{aᵢ})` is the invertible diagonal matrix with entries `t^{aᵢ}` over
`R⸨t⸩`. -/
theorem pointsMulEquiv_loopPoint_weightCocharacter (a : Fin N → ℤ) :
    pointsMulEquiv N (Cocharacter.loopPoint R (weightCocharacter (R := k) a)) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ LaurentSeries.unitX ^ a i := by
  rw [Cocharacter.loopPoint_def, pointsMulEquiv_pointsHom_weightCocharacter]
  exact congrArg _ (funext fun i ↦ weightDiagonalUnits_apply a _ i)

/-- **The lattice of a coweight of `GL_N`.** For exponents `a`, the loop `t^λ` of the cocharacter
`t ↦ diag(t^{aᵢ})` sends the standard lattice `R⟦t⟧ᴺ` to the diagonal lattice
`⊕ t^{aᵢ} R⟦t⟧`. -/
theorem pointsMulEquiv_loopPoint_weightCocharacter_smul_standard (a : Fin N → ℤ) :
    pointsMulEquiv N (Cocharacter.loopPoint R (weightCocharacter (R := k) a)) •
        ProjectiveLattice.standard R⟦X⟧ R⸨X⸩ (Fin N) =
      ProjectiveLattice.diagonal a
        (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)) := by
  rw [pointsMulEquiv_loopPoint_weightCocharacter, ← ProjectiveLattice.diagGL_smul_standard,
    LaurentSeries.algebraMap_isUnit_X_unit_eq_unitX]

/-- For `GL₂` and the exponents `(1, 0)`, over a nontrivial ring the lattice of `t^λ` is
`t R⟦t⟧ ⊕ R⟦t⟧`: it lies in the standard lattice and differs from it. -/
example [Nontrivial R] :
    pointsMulEquiv 2 (Cocharacter.loopPoint R (weightCocharacter (R := k) ![1, 0])) •
        ProjectiveLattice.standard R⟦X⟧ R⸨X⸩ (Fin 2) <
      ProjectiveLattice.standard R⟦X⟧ R⸨X⸩ (Fin 2) := by
  have hX : ¬IsUnit (PowerSeries.X : R⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  rw [pointsMulEquiv_loopPoint_weightCocharacter_smul_standard,
    ← ProjectiveLattice.diagonal_zero
      (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧)),
    lt_iff_le_and_ne, ProjectiveLattice.diagonal_le_diagonal_iff hX, Ne,
    ProjectiveLattice.diagonal_inj hX]
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun h ↦ ?_⟩
  simpa using congrFun h 0

end TauCeti.GeneralLinear
