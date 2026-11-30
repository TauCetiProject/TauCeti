/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.TwoGenerators

/-!
# Twisting cocycles on two generators

Let `m` be a twisting cocycle on two generators `p` and `q` with `ind q < ind p`, such as the
Barraud–Cornea cocycle of a Morse function with exactly two critical points. By one-sidedness its
only possibly nonzero entry is `x = m p q`, which is then a cycle
(`TauCeti.TwistingCocycle.d_m_eq_zero_of_forall_eq_or_eq`). The twisted differential on
`ℳ ⊗ ⟨p, q⟩` is

`D(α ⊗ p) = dα ⊗ p + (-1)^{|α|} α x ⊗ q`,  `D(β ⊗ q) = dβ ⊗ q`

(`TauCeti.TwistingCocycle.twistedDifferential_apply_left_of_forall_eq_or_eq` and
`TauCeti.TwistingCocycle.twistedDifferential_apply_right_of_forall_eq_or_eq`, on the functions
from the generators to the coefficients): the complex of one cell `p` attached along `x` to `q`.

When `ind p = 1`, `ind q = 0` and the coefficients `M` are concentrated in degree zero, as a
classical local system is, the complex is `M → M`, `α ↦ α x`, in degrees `-1` and `0`. So its
homology is the cokernel of right multiplication by `x` in degree `0`
(`TauCeti.TwistingCocycle.homologyZeroLinearEquivOfIsConcentratedInDegreeZero`), its kernel in
degree `-1` (`TauCeti.TwistingCocycle.homologyNegOneLinearEquivOfIsConcentratedInDegreeZero`), and
zero in every other degree
(`TauCeti.TwistingCocycle.isZero_twistedCochainComplex_homology_of_isConcentratedInDegreeZero`).
These follow from the computation for row-finite cocycles
(`TauCeti.RowFiniteTwistingCocycle.homologyZeroLinearEquivOfIsConcentratedInDegreeZero`) through
the identification `TauCeti.TwistingCocycle.twistedCochainComplexIsoToRowFinite`.

## Main results

* `TauCeti.TwistingCocycle.d_m_eq_zero_of_forall_eq_or_eq`: the entry `m p q` is a cycle.
* `TauCeti.TwistingCocycle.twistedDifferential_apply_left_of_forall_eq_or_eq`,
  `TauCeti.TwistingCocycle.twistedDifferential_apply_right_of_forall_eq_or_eq`: the two
  coefficients of the twisted differential.
* `TauCeti.TwistingCocycle.homologyZeroLinearEquivOfIsConcentratedInDegreeZero`,
  `TauCeti.TwistingCocycle.homologyNegOneLinearEquivOfIsConcentratedInDegreeZero`,
  `TauCeti.TwistingCocycle.isZero_twistedCochainComplex_homology_of_isConcentratedInDegreeZero`:
  with coefficients concentrated in degree zero, the homology is the cokernel and the kernel of
  right multiplication by `x`.
* `TauCeti.TwistingCocycle.homologyZeroLinearEquivOfIsConcentratedInDegreeZero_homologyπ`,
  `TauCeti.TwistingCocycle.coe_homologyNegOneLinearEquivOfIsConcentratedInDegreeZero_homologyπ`:
  the two equivalences read off the value at `q`, respectively `p`, of a cycle.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 1.4.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

namespace TwistingCocycle

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  {d : A →ₗ[R] A} {P : Type*} [Fintype P] {ind : P → ℤ} (m : TwistingCocycle 𝒜 d P ind)
  {p q : P} (hP : ∀ z, z = p ∨ z = q)
include hP

/-- **On two generators, the entry of a twisting cocycle is a cycle.** The diagonal entries
vanish, so the twisting equation for `m p q` has no nonzero term. -/
theorem d_m_eq_zero_of_forall_eq_or_eq : d (m.m p q) = 0 := by
  rw [m.twisting]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  rcases hP z with rfl | rfl <;> simp

variable [AddCommMonoid M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ] (dM : M →ₗ[R] M)

/-- **The twisted differential on two generators, at the lower generator.** The coefficient of
`q` in `D f` is `dM (f q) + κ (f p) · m p q`, where `κ` is the Koszul sign of the degree. -/
theorem twistedDifferential_apply_right_of_forall_eq_or_eq (f : P → M) :
    twistedDifferential m.m ℳ dM f q =
      dM (f q) + op (m.m p q) • (InternalGrading.ofDecomposition ℳ).koszulTwist 1 (f p) := by
  rw [twistedDifferential_apply, Fintype.sum_eq_single p fun z hz ↦ ?_]
  rw [(hP z).resolve_left hz, m.m_self, op_zero, zero_smul]

variable (hind : ind q < ind p)
include hind

/-- **The twisted differential on two generators, at the upper generator.** The coefficient of
`p` in `D f` is `dM (f p)`: no entry of the cocycle ends at `p`. -/
theorem twistedDifferential_apply_left_of_forall_eq_or_eq (f : P → M) :
    twistedDifferential m.m ℳ dM f p = dM (f p) := by
  rw [twistedDifferential_apply, Finset.sum_eq_zero fun z _ ↦ ?_, add_zero]
  rw [m.one_sided z p (by rcases hP z with rfl | rfl <;> omega), op_zero, zero_smul]

end TwistingCocycle

/-! ### Coefficients concentrated in degree zero -/

section DegreeZero

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {P : Type uP} [Fintype P] {ind : P → ℤ} {p q : P} {M : DGRightModuleCat.{uR, uA, uM} h}

namespace TwistingCocycle

variable (m : TwistingCocycle 𝒜 d P ind) (hP : ∀ z, z = p ∨ z = q) (hp : ind p = 1)
  (hq : ind q = 0) (hM : M.IsConcentratedInDegreeZero)
include hP hp hq hM

/-- **The homology in degree `0` of a twisted complex on two generators** of indices `1` and `0`,
with coefficients `M` concentrated in degree zero, is `M ⧸ M x`, the cokernel of right
multiplication by the entry `x = m p q`: the complex is `M → M`, `α ↦ α x`, in degrees `-1` and
`0`. -/
noncomputable def homologyZeroLinearEquivOfIsConcentratedInDegreeZero :
    (m.twistedCochainComplex M.differential M.isDGRightModule).homology 0 ≃ₗ[R]
      M ⧸ LinearMap.range (DistribSMul.toLinearMap R M (op (m.m p q))) :=
  (HomologicalComplex.homologyMapIso (m.twistedCochainComplexIsoToRowFinite M.isDGRightModule)
      0).toLinearEquiv.trans
    ((m.toRowFinite.homologyZeroLinearEquivOfIsConcentratedInDegreeZero hP hp hq hM).trans
      (Submodule.quotEquivOfEq _ _ (by rw [toRowFinite_m])))

/-- **The homology in degree `-1` of a twisted complex on two generators** of indices `1` and `0`,
with coefficients `M` concentrated in degree zero, is the kernel of right multiplication by the
entry `x = m p q`: the complex is `M → M`, `α ↦ α x`, in degrees `-1` and `0`. -/
noncomputable def homologyNegOneLinearEquivOfIsConcentratedInDegreeZero :
    (m.twistedCochainComplex M.differential M.isDGRightModule).homology (-1) ≃ₗ[R]
      LinearMap.ker (DistribSMul.toLinearMap R M (op (m.m p q))) :=
  (HomologicalComplex.homologyMapIso (m.twistedCochainComplexIsoToRowFinite M.isDGRightModule)
      (-1)).toLinearEquiv.trans
    ((m.toRowFinite.homologyNegOneLinearEquivOfIsConcentratedInDegreeZero hP hp hq hM).trans
      (LinearEquiv.ofEq _ _ (by rw [toRowFinite_m])))

/-- The equivalence `homologyZeroLinearEquivOfIsConcentratedInDegreeZero` sends the class of a
cycle to the class of its value at `q`. -/
@[simp]
theorem homologyZeroLinearEquivOfIsConcentratedInDegreeZero_homologyπ
    (z : (m.twistedCochainComplex M.differential M.isDGRightModule).cycles 0) :
    m.homologyZeroLinearEquivOfIsConcentratedInDegreeZero hP hp hq hM
        ((m.twistedCochainComplex M.differential M.isDGRightModule).homologyπ 0 z) =
      Submodule.Quotient.mk ((twistedCochainComplexXEquiv m.mem_graded m.twisting
        M.isDGRightModule 0
          ((m.twistedCochainComplex M.differential M.isDGRightModule).iCycles 0 z) : P → M) q) := by
  rw [homologyZeroLinearEquivOfIsConcentratedInDegreeZero, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply, HomologicalComplex.homologyMapIso_hom, ← ConcreteCategory.comp_apply,
    HomologicalComplex.homologyπ_naturality, ConcreteCategory.comp_apply,
    LinearEquiv.trans_apply,
    RowFiniteTwistingCocycle.homologyZeroLinearEquivOfIsConcentratedInDegreeZero_homologyπ,
    Submodule.quotEquivOfEq_mk, ← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i,
    ConcreteCategory.comp_apply,
    coefficientCochainComplexXEquiv_twistedCochainComplexIsoToRowFinite_hom_f_apply,
    Finsupp.linearEquivFunOnFinite_symm_apply]

/-- The equivalence `homologyNegOneLinearEquivOfIsConcentratedInDegreeZero` sends the class of a
cycle to its value at `p`. -/
@[simp]
theorem coe_homologyNegOneLinearEquivOfIsConcentratedInDegreeZero_homologyπ
    (z : (m.twistedCochainComplex M.differential M.isDGRightModule).cycles (-1)) :
    (m.homologyNegOneLinearEquivOfIsConcentratedInDegreeZero hP hp hq hM
        ((m.twistedCochainComplex M.differential M.isDGRightModule).homologyπ (-1) z) : M) =
      (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (-1)
        ((m.twistedCochainComplex M.differential M.isDGRightModule).iCycles (-1) z) : P → M) p := by
  rw [homologyNegOneLinearEquivOfIsConcentratedInDegreeZero, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply, HomologicalComplex.homologyMapIso_hom, ← ConcreteCategory.comp_apply,
    HomologicalComplex.homologyπ_naturality, ConcreteCategory.comp_apply,
    LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    RowFiniteTwistingCocycle.coe_homologyNegOneLinearEquivOfIsConcentratedInDegreeZero_homologyπ,
    ← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i, ConcreteCategory.comp_apply,
    coefficientCochainComplexXEquiv_twistedCochainComplexIsoToRowFinite_hom_f_apply,
    Finsupp.linearEquivFunOnFinite_symm_apply]

/-- On two generators of indices `1` and `0`, with coefficients concentrated in degree zero, the
homology of the twisted complex vanishes outside degrees `0` and `-1`. -/
theorem isZero_twistedCochainComplex_homology_of_isConcentratedInDegreeZero {n : ℤ} (h₀ : n ≠ 0)
    (h₁ : n ≠ -1) :
    Limits.IsZero ((m.twistedCochainComplex M.differential M.isDGRightModule).homology n) :=
  (m.toRowFinite.isZero_coefficientCochainComplex_homology_of_isConcentratedInDegreeZero hP hp hq
    hM h₀ h₁).of_iso <|
      HomologicalComplex.homologyMapIso (m.twistedCochainComplexIsoToRowFinite M.isDGRightModule) n

end TwistingCocycle

end DegreeZero

end TauCeti
