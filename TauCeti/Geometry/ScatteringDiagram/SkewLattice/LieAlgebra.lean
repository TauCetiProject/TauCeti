/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SkewForm.Radical
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.Basic

/-!
# The Lie algebra of a skew lattice datum

A rational skew lattice form gives a coefficient-valued alternating form on the
unfrozen sublattice over every commutative `ℚ`-algebra. Its skew Lie algebra
retains a free generator at every unfrozen exponent, including radical degrees.
The generic positive grading and abelian-ray instances apply to any positive
degree datum on this sublattice; no adapted basis or nondegeneracy is required.
If the form vanishes on the unfrozen sublattice, in particular for the zero form,
every positive part is abelian and the Poisson action vanishes.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1.1 and Appendix B, arXiv:1411.1394v2.
* M. Kontsevich and Y. Soibelman, *Stability structures, motivic Donaldson–Thomas invariants
  and cluster transformations*, arXiv:0811.2435v2; *Wall-crossing structures in Donaldson–Thomas
  invariants, integrable systems and mirror symmetry*, arXiv:1303.3253v2.

Adapted from `Mei/Geometry/ScatteringDiagram/Skew/LieAlgebra.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

namespace TauCeti.SkewLatticeDatum

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  (D : SkewLatticeDatum N) (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The rational skew form, restricted to unfrozen exponents and mapped to coefficients. -/
def coefficientForm : D.unfrozen →ₗ[ℤ] D.unfrozen →ₗ[ℤ] R :=
  (D.form.compl₁₂ D.unfrozen.subtype D.unfrozen.subtype).compr₂
    (algebraMap ℚ R).toAddMonoidHom.toIntLinearMap

/-- Evaluation of the coefficient-valued skew form on unfrozen vectors. -/
@[simp]
theorem coefficientForm_apply (n m : D.unfrozen) :
    D.coefficientForm R n m = algebraMap ℚ R (D.form n m) := (rfl)

/-- Scalar extension of the rational skew form remains alternating. -/
theorem isAlt_coefficientForm : (D.coefficientForm R).IsAlt := by
  intro n
  simp

/-- The formal skew Lie algebra of the unfrozen lattice over the coefficient algebra.
Its positive part is `SkewLieAlgebra.positiveLieAlgebra` for the chosen positive degrees. -/
abbrev skewLieAlgebra := SkewLieAlgebra (D.coefficientForm R) (D.isAlt_coefficientForm R)

/-- Vanishing on the unfrozen lattice persists after extending coefficients. -/
theorem coefficientForm_eq_zero_of_forall_form_eq_zero
    (hform : ∀ n m : D.unfrozen, D.form n m = 0) : D.coefficientForm R = 0 := by
  ext n m
  simp [hform]

/-- A zero unfrozen pairing makes the full skew Lie algebra abelian. -/
theorem isLieAbelian_skewLieAlgebra_of_forall_form_eq_zero
    (hform : ∀ n m : D.unfrozen, D.form n m = 0) : IsLieAbelian (D.skewLieAlgebra R) :=
  SkewLieAlgebra.isLieAbelian_of_eq_zero _ _
    (D.coefficientForm_eq_zero_of_forall_form_eq_zero R hform)

/-- If the form vanishes on the unfrozen sublattice, the positive skew Lie algebra is abelian,
at every choice of positive degrees. Pairings with frozen vectors are unrestricted. -/
theorem isLieAbelian_positiveLieAlgebra_of_forall_form_eq_zero {d : PositiveDegrees D.unfrozen}
    (hform : ∀ n m : D.unfrozen, D.form n m = 0) :
    IsLieAbelian
      (SkewLieAlgebra.positiveLieAlgebra (D.coefficientForm R) (D.isAlt_coefficientForm R) d) := by
  have h := D.isLieAbelian_skewLieAlgebra_of_forall_form_eq_zero R hform
  exact ⟨fun x y => Subtype.ext (h.trivial x.val y.val)⟩

/-- If the form vanishes on the unfrozen sublattice, the Poisson action of the skew Lie algebra
is identically zero. -/
theorem action_eq_zero_of_forall_form_eq_zero
    (hform : ∀ n m : D.unfrozen, D.form n m = 0) :
    SkewLieAlgebra.action (D.coefficientForm R) (D.isAlt_coefficientForm R) = 0 :=
  SkewLieAlgebra.action_eq_zero_of_eq_zero _ _
    (D.coefficientForm_eq_zero_of_forall_form_eq_zero R hform)

end TauCeti.SkewLatticeDatum
