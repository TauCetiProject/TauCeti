/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Algebra.Homology.DG.Module.Right.Category
public import TauCeti.Algebra.Homology.DG.Twisted.Complex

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

omit [Fintype P] in
/-- A vector of total degree `n` vanishes at the lower generator `q` unless `n = 0`. -/
private theorem apply_eq_zero_of_ne_zero (hq : ind q = 0) (hM : M.IsConcentratedInDegreeZero)
    {n : ℤ} (hn : n ≠ 0) {f : P → M} (hf : f ∈ twistedTotalGrading M.grading ind n) : f q = 0 := by
  have := (mem_twistedTotalGrading_iff.1 hf) q
  rw [hq, add_zero, hM.mem_grading_iff] at this
  exact this.resolve_left hn

omit [Fintype P] in
/-- A vector of total degree `n` vanishes at the upper generator `p` unless `n = -1`. -/
private theorem apply_eq_zero_of_ne_neg_one (hp : ind p = 1) (hM : M.IsConcentratedInDegreeZero)
    {n : ℤ} (hn : n ≠ -1) {f : P → M} (hf : f ∈ twistedTotalGrading M.grading ind n) : f p = 0 := by
  have := (mem_twistedTotalGrading_iff.1 hf) p
  rw [hp, hM.mem_grading_iff] at this
  exact this.resolve_left fun h ↦ hn (by omega)

omit [Fintype P] in
/-- A vector whose values at both generators vanish is zero. -/
private theorem eq_zero_of_apply_eq_zero (hP : ∀ z, z = p ∨ z = q) {f : P → M} (h₁ : f p = 0)
    (h₂ : f q = 0) : f = 0 :=
  funext fun z ↦ by rcases hP z with rfl | rfl <;> assumption

include hP hp hq hM

/-- **On two generators of indices `1` and `0`, with coefficients concentrated in degree zero, the
twisted complex vanishes outside degrees `0` and `-1`.** -/
theorem subsingleton_twistedCochainComplex_X_of_isConcentratedInDegreeZero {n : ℤ} (h₀ : n ≠ 0)
    (h₁ : n ≠ -1) :
    Subsingleton ((m.twistedCochainComplex M.differential M.isDGRightModule).X n) := by
  refine (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule n).toEquiv
    |>.subsingleton_congr.2 ⟨fun f g ↦ Subtype.ext ?_⟩
  rw [eq_zero_of_apply_eq_zero hP (apply_eq_zero_of_ne_neg_one hp hM h₁ f.property)
      (apply_eq_zero_of_ne_zero hq hM h₀ f.property),
    eq_zero_of_apply_eq_zero hP (apply_eq_zero_of_ne_neg_one hp hM h₁ g.property)
      (apply_eq_zero_of_ne_zero hq hM h₀ g.property)]

/-- The vectors of total degree `0` are read off at the lower generator `q`. -/
private noncomputable def gradingZeroEquiv : twistedTotalGrading M.grading ind 0 ≃ₗ[R] M :=
  have := Classical.decEq P
  { toFun f := (f : P → M) q
    invFun α := ⟨Pi.single q α, mem_twistedTotalGrading_iff.2 fun z ↦ by
      by_cases hz : z = q
      · subst hz; simpa [hq] using hM.mem_grading_zero α
      · simp [Pi.single_eq_of_ne hz]⟩
    left_inv f := Subtype.ext <| funext fun z ↦ by
      by_cases hz : z = q
      · subst hz; simp
      · obtain rfl := (hP z).resolve_right hz
        exact (Pi.single_eq_of_ne hz _).trans
          (apply_eq_zero_of_ne_neg_one hp hM (by norm_num) f.property).symm
    right_inv α := by simp
    map_add' f g := by simp
    map_smul' r f := by simp }

/-- The vectors of total degree `-1` are read off at the upper generator `p`. -/
private noncomputable def gradingNegOneEquiv : twistedTotalGrading M.grading ind (-1) ≃ₗ[R] M :=
  have := Classical.decEq P
  { toFun f := (f : P → M) p
    invFun α := ⟨Pi.single p α, mem_twistedTotalGrading_iff.2 fun z ↦ by
      by_cases hz : z = p
      · subst hz; simpa [hp] using hM.mem_grading_zero α
      · simp [Pi.single_eq_of_ne hz]⟩
    left_inv f := Subtype.ext <| funext fun z ↦ by
      by_cases hz : z = p
      · subst hz; simp
      · obtain rfl := (hP z).resolve_left hz
        exact (Pi.single_eq_of_ne hz _).trans
          (apply_eq_zero_of_ne_zero hq hM (by norm_num) f.property).symm
    right_inv α := by simp
    map_add' f g := by simp
    map_smul' r f := by simp }

/-- The term of degree `0` of the twisted complex is `M` at the lower generator. -/
private noncomputable def xZeroEquiv :
    (m.twistedCochainComplex M.differential M.isDGRightModule).X 0 ≃ₗ[R] M :=
  (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule 0).trans
    (gradingZeroEquiv hP hp hq hM)

/-- The term of degree `-1` of the twisted complex is `M` at the upper generator. -/
private noncomputable def xNegOneEquiv :
    (m.twistedCochainComplex M.differential M.isDGRightModule).X (-1) ≃ₗ[R] M :=
  (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (-1)).trans
    (gradingNegOneEquiv hP hp hq hM)

private theorem xZeroEquiv_apply
    (x : (m.twistedCochainComplex M.differential M.isDGRightModule).X 0) :
    xZeroEquiv m hP hp hq hM x =
      (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule 0 x : P → M) q :=
  (rfl)

private theorem xNegOneEquiv_apply
    (x : (m.twistedCochainComplex M.differential M.isDGRightModule).X (-1)) :
    xNegOneEquiv m hP hp hq hM x =
      (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (-1) x : P → M) p :=
  (rfl)

/-- The differential from degree `-1` to degree `0`, read on `M`, is right multiplication by the
entry `m p q`. -/
private theorem xZeroEquiv_d {i : ℤ} (hi : i + 1 = 0)
    (x : (m.twistedCochainComplex M.differential M.isDGRightModule).X i) :
    xZeroEquiv m hP hp hq hM
        (((m.twistedCochainComplex M.differential M.isDGRightModule).d i 0).hom x) =
      op (m.m p q) •
        (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule i x : P → M) p := by
  obtain rfl : i = -1 := by omega
  set f := (twistedCochainComplexXEquiv m.mem_graded m.twisting M.isDGRightModule (-1) x : P → M)
  have h₀ : M.differential (f q) = 0 := by rw [hM.differential_eq_zero, LinearMap.zero_apply]
  rw [xZeroEquiv_apply, twistedCochainComplexXEquiv_d_of_add_one_eq _ _ _ hi,
    m.twistedDifferential_apply_right_of_forall_eq_or_eq hP, h₀, zero_add,
    InternalGrading.koszulTwist_apply_of_mem_zero]
  rw [InternalGrading.ofDecomposition_piece]
  exact hM.mem_grading_zero _

/-- The image of the differential into degree `0`, read on `M`, is the range of right
multiplication by `m p q`. -/
private theorem map_range_d {i : ℤ} (hi : i + 1 = 0) :
    (LinearMap.range ((m.twistedCochainComplex M.differential M.isDGRightModule).d i 0).hom).map
        (xZeroEquiv m hP hp hq hM : _ →ₗ[R] M) =
      LinearMap.range (DistribSMul.toLinearMap R M (op (m.m p q))) := by
  obtain rfl : i = -1 := by omega
  ext α
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe,
    DistribSMul.toLinearMap_apply]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (xZeroEquiv_d m hP hp hq hM hi x).symm⟩
  · rintro ⟨β, rfl⟩
    refine ⟨_, ⟨(xNegOneEquiv m hP hp hq hM).symm β, rfl⟩, ?_⟩
    rw [xZeroEquiv_d m hP hp hq hM hi, ← xNegOneEquiv_apply m hP hp hq hM,
      LinearEquiv.apply_symm_apply]

/-- The cycles of degree `-1`, read on `M`, are the kernel of right multiplication by `m p q`. -/
private theorem map_ker_d {j : ℤ} (hj : -1 + 1 = j) :
    (LinearMap.ker ((m.twistedCochainComplex M.differential M.isDGRightModule).d (-1) j).hom).map
        (xNegOneEquiv m hP hp hq hM : _ →ₗ[R] M) =
      LinearMap.ker (DistribSMul.toLinearMap R M (op (m.m p q))) := by
  obtain rfl : j = 0 := by omega
  ext α
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, ← (xZeroEquiv m hP hp hq hM).map_eq_zero_iff,
    xZeroEquiv_d m hP hp hq hM (by norm_num), ← xNegOneEquiv_apply m hP hp hq hM,
    LinearEquiv.apply_symm_apply, LinearMap.mem_ker, DistribSMul.toLinearMap_apply]

/-- **The homology in degree `0` of a twisted complex on two generators** of indices `1` and `0`,
with coefficients `M` concentrated in degree zero, is `M ⧸ M x`, the cokernel of right
multiplication by the entry `x = m p q`: the complex is `M → M`, `α ↦ α x`, in degrees `-1` and
`0`. -/
noncomputable def homologyZeroLinearEquivOfIsConcentratedInDegreeZero :
    (m.twistedCochainComplex M.differential M.isDGRightModule).homology 0 ≃ₗ[R]
      M ⧸ LinearMap.range (DistribSMul.toLinearMap R M (op (m.m p q))) :=
  have := m.subsingleton_twistedCochainComplex_X_of_isConcentratedInDegreeZero hP hp hq hM
    (n := 1) (by norm_num) (by norm_num)
  (((m.twistedCochainComplex M.differential M.isDGRightModule).isoHomologyι 0 1 (by simp)
      ((ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _) ≪≫
    ((m.twistedCochainComplex M.differential M.isDGRightModule).sc 0).moduleCatOpcyclesIso)
      |>.toLinearEquiv).trans
    (Submodule.Quotient.equiv _ _ (xZeroEquiv m hP hp hq hM) (map_range_d m hP hp hq hM (by simp)))

/-- **The homology in degree `-1` of a twisted complex on two generators** of indices `1` and `0`,
with coefficients `M` concentrated in degree zero, is the kernel of right multiplication by the
entry `x = m p q`: the complex is `M → M`, `α ↦ α x`, in degrees `-1` and `0`. -/
noncomputable def homologyNegOneLinearEquivOfIsConcentratedInDegreeZero :
    (m.twistedCochainComplex M.differential M.isDGRightModule).homology (-1) ≃ₗ[R]
      LinearMap.ker (DistribSMul.toLinearMap R M (op (m.m p q))) :=
  have := m.subsingleton_twistedCochainComplex_X_of_isConcentratedInDegreeZero hP hp hq hM
    (n := -2) (by norm_num) (by norm_num)
  ((((m.twistedCochainComplex M.differential M.isDGRightModule).isoHomologyπ (-2) (-1)
      (by simp) ((ModuleCat.isZero_of_subsingleton _).eq_of_src _ _)).symm ≪≫
    ((m.twistedCochainComplex M.differential M.isDGRightModule).sc (-1)).moduleCatCyclesIso)
      |>.toLinearEquiv).trans
    (LinearEquiv.ofSubmodules (xNegOneEquiv m hP hp hq hM) _ _ (map_ker_d m hP hp hq hM (by simp)))

/-- On two generators of indices `1` and `0`, with coefficients concentrated in degree zero, the
homology of the twisted complex vanishes outside degrees `0` and `-1`. -/
theorem isZero_twistedCochainComplex_homology_of_isConcentratedInDegreeZero {n : ℤ} (h₀ : n ≠ 0)
    (h₁ : n ≠ -1) :
    Limits.IsZero ((m.twistedCochainComplex M.differential M.isDGRightModule).homology n) := by
  have := m.subsingleton_twistedCochainComplex_X_of_isConcentratedInDegreeZero hP hp hq hM h₀ h₁
  exact ((m.twistedCochainComplex M.differential M.isDGRightModule).exactAt_iff_isZero_homology
    n).1 (((m.twistedCochainComplex M.differential M.isDGRightModule).sc n).exact_of_isZero_X₂
      (ModuleCat.isZero_of_subsingleton
        ((m.twistedCochainComplex M.differential M.isDGRightModule).X n)))

end TwistingCocycle

end DegreeZero

end TauCeti
