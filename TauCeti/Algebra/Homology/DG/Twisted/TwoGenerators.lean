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

Its cycles and boundaries are read off from the cohomology of `ℳ` and the right action of `x` on
it, as in the Wang sequence of a fibration over a sphere. A cycle `u` of total degree `n` is a
boundary as soon as its coefficient of `p` is a boundary and every cycle of `ℳ` of degree
`n + ind q` is, up to a boundary, a right multiple of `x` by a cycle
(`TauCeti.TwistingCocycle.exists_twistedDifferential_eq_of_map_eq_apply_left`). The coefficient
of `p` of a cycle `u` is a cycle `α` whose right multiple `α x` is a boundary, up to the Koszul
sign. So if right multiplication by `x` is injective on the cohomology of `ℳ` in degree `n + ind p`
and onto in degree `n + ind q`, every cycle of total degree `n` is a boundary
(`TauCeti.TwistingCocycle.exists_twistedDifferential_eq_of_forall_eq_or_eq`).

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

When the cocycle itself takes values in an algebra `A` concentrated in degree zero with zero
differential, such as the truncation of a Barraud–Cornea cocycle to the group ring of the
fundamental group, and the coefficients are `A` itself, the twisted differential of a function
`v` from the generators to `A` is `v p * x` at `q` and zero at `p`
(`TauCeti.TwistingCocycle.twistedDifferential_trivialGrading_zero_eq_single_of_forall_eq_or_eq`),
with no homogeneity condition on `v`. So `v` is a cycle exactly when `v p * x = 0`, and a boundary
exactly when `v p = 0` and `v q` is a left multiple of `x`
(`TauCeti.TwistingCocycle.twistedDifferential_trivialGrading_zero_eq_zero_iff_of_forall_eq_or_eq`,
`TauCeti.TwistingCocycle.exists_twistedDifferential_trivialGrading_zero_eq_iff_of_forall_eq_or_eq`).

## Main results

* `TauCeti.TwistingCocycle.d_m_eq_zero_of_forall_eq_or_eq`: the entry `m p q` is a cycle.
* `TauCeti.TwistingCocycle.twistedDifferential_apply_left_of_forall_eq_or_eq`,
  `TauCeti.TwistingCocycle.twistedDifferential_apply_right_of_forall_eq_or_eq`: the two
  coefficients of the twisted differential.
* `TauCeti.TwistingCocycle.exists_twistedDifferential_eq_of_map_eq_apply_left`: a cycle whose
  coefficient of `p` is a boundary is a boundary, when right multiplication by `x` is onto in
  cohomology in the degree of the coefficient of `q`.
* `TauCeti.TwistingCocycle.exists_twistedDifferential_eq_of_forall_eq_or_eq`: every cycle of total
  degree `n` is a boundary, when right multiplication by `x` is moreover injective in cohomology in
  the degree of the coefficient of `p`.
* With coefficients in a trivially graded algebra, the differential, the cycles and the boundaries,
  in the namespace `TauCeti.TwistingCocycle`:
  `twistedDifferential_trivialGrading_zero_eq_single_of_forall_eq_or_eq`,
  `twistedDifferential_trivialGrading_zero_eq_zero_iff_of_forall_eq_or_eq`,
  `exists_twistedDifferential_trivialGrading_zero_eq_iff_of_forall_eq_or_eq`.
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
* H.-C. Wang, *The homology groups of the fibre bundles over a sphere*, Duke Math. J. 16 (1949),
  33–38.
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

/-! ### Cycles and boundaries -/

namespace TwistingCocycle

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d} {P : Type*} [Fintype P] {ind : P → ℤ}
  (m : TwistingCocycle 𝒜 d P ind) {p q : P} (hP : ∀ z, z = p ∨ z = q) (hind : ind q < ind p)
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  (hM : IsDGRightModule h ℳ dM)
include hP hind hM

/-- **A cycle of a twisted complex on two generators whose upper coefficient is a boundary is a
boundary**, when right multiplication by the entry `x = m p q` is onto in cohomology in the degree
of the lower coefficient. Let `u` be a cycle of total degree `n` whose coefficient of `p` is the
boundary `dM γ`, and suppose that every cycle of `ℳ` of degree `n + ind q` is `α x + dM w` for a
cycle `α`. Subtracting the boundary of `γ ⊗ p` leaves a cycle `β ⊗ q`, and if `β = α x + dM w`,
then `β ⊗ q` is the boundary of `w ⊗ q + κ(α) ⊗ p`, with `κ` the Koszul twist. -/
theorem exists_twistedDifferential_eq_of_map_eq_apply_left {n : ℤ}
    (hsurj : ∀ β ∈ ℳ (n + ind q), dM β = 0 →
      ∃ α w, dM α = 0 ∧ MulOpposite.op (m.m p q) • α + dM w = β)
    {u : P → M} (hu : u ∈ twistedTotalGrading ℳ ind n)
    (hDu : twistedDifferential m.m ℳ dM u = 0) {γ : M} (hγ : dM γ = u p) :
    ∃ v, twistedDifferential m.m ℳ dM v = u := by
  classical
  set κ := (InternalGrading.ofDecomposition ℳ).koszulTwist 1 with hκ
  have hpq : p ≠ q := ne_of_apply_ne ind hind.ne'
  have hDp (f : P → M) : twistedDifferential m.m ℳ dM f p = dM (f p) :=
    m.twistedDifferential_apply_left_of_forall_eq_or_eq hP dM hind f
  have hDq (f : P → M) : twistedDifferential m.m ℳ dM f q =
      dM (f q) + MulOpposite.op (m.m p q) • κ (f p) :=
    m.twistedDifferential_apply_right_of_forall_eq_or_eq hP dM f
  have hu' := mem_twistedTotalGrading_iff.1 hu
  -- A homogeneous `γ'` of degree `n + ind p - 1` with the same boundary.
  obtain ⟨γ', hγ'mem, hdγ'⟩ := hM.exists_mem_and_map_eq_of_mem_range (hu' p) ⟨γ, hγ⟩
  -- Subtracting the boundary of `γ' ⊗ p` leaves a cycle `w` supported on `q`.
  set w := u - twistedDifferential m.m ℳ dM (Pi.single p γ') with hw
  have hwp : w p = 0 := by
    simp [hw, hDp, hdγ']
  have hwq : w q = u q - MulOpposite.op (m.m p q) • κ γ' := by
    simp [hw, hDq, hpq.symm]
  have hdw : dM (w q) = 0 := by
    have hDw : twistedDifferential m.m ℳ dM w = 0 := by
      rw [hw, map_sub, hDu, m.twistedDifferential_sq_zero dM hM, sub_zero]
    have := congrFun hDw q
    rwa [hDq, hwp, map_zero, smul_zero, add_zero] at this
  have hwq_mem : w q ∈ ℳ (n + ind q) := by
    rw [hwq]
    refine sub_mem (hu' q) ?_
    have := op_smul_mem_of_mem_graded (m.mem_graded p q)
      (InternalGrading.koszulTwist_mem_ofDecomposition ℳ hγ'mem 1)
    rwa [show n + ind p - 1 + (ind q - ind p + 1) = n + ind q by ring] at this
  -- The cycle `w q ⊗ q` is the boundary of `w' ⊗ q + κ(α) ⊗ p` for `w q = α x + dM w'`.
  obtain ⟨α, w', hα, hαw'⟩ := hsurj _ hwq_mem hdw
  refine ⟨Pi.single q w' + Pi.single p (κ α) + Pi.single p γ', funext fun y ↦ ?_⟩
  have hu_eq : u = w + twistedDifferential m.m ℳ dM (Pi.single p γ') := by
    rw [hw, sub_add_cancel]
  rw [map_add, hu_eq, Pi.add_apply, Pi.add_apply]
  congr 1
  rcases hP y with rfl | rfl
  · simpa [hDp, hwp, hpq] using hM.map_koszulTwist_eq_zero 1 hα
  · simp only [hDq, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hpq.symm,
      Pi.single_eq_of_ne hpq, add_zero, zero_add]
    rw [hκ, InternalGrading.koszulTwist_koszulTwist, add_comm, hαw']

/-- **A twisted complex on two generators is acyclic in total degree `n`** when right
multiplication by the entry `x = m p q` is injective in cohomology in degree `n + ind p` and onto
in degree `n + ind q`: a cycle `α` of degree `n + ind p` whose product `α x` is a boundary is a
boundary, and every cycle of degree `n + ind q` is `α x + dM w` for a cycle `α`. Then every cycle
of total degree `n` is a boundary. This is the part of the Wang sequence
`H^{n - 1 + ind p}(ℳ) → H^{n + ind q}(ℳ) → Hⁿ(ℳ ⊗ ⟨p, q⟩) → H^{n + ind p}(ℳ) → H^{n + ind q + 1}(ℳ)`
that sees the vanishing of `Hⁿ`: the first map is onto and the last is injective. -/
theorem exists_twistedDifferential_eq_of_forall_eq_or_eq {n : ℤ}
    (hinj : ∀ α ∈ ℳ (n + ind p), dM α = 0 → ∀ w, dM w = MulOpposite.op (m.m p q) • α →
      ∃ γ, dM γ = α)
    (hsurj : ∀ β ∈ ℳ (n + ind q), dM β = 0 →
      ∃ α w, dM α = 0 ∧ MulOpposite.op (m.m p q) • α + dM w = β)
    {u : P → M} (hu : u ∈ twistedTotalGrading ℳ ind n)
    (hDu : twistedDifferential m.m ℳ dM u = 0) :
    ∃ v, twistedDifferential m.m ℳ dM v = u := by
  set κ := (InternalGrading.ofDecomposition ℳ).koszulTwist 1 with hκ
  have hDup := congrFun hDu p
  have hDuq := congrFun hDu q
  rw [m.twistedDifferential_apply_left_of_forall_eq_or_eq hP dM hind, Pi.zero_apply] at hDup
  rw [m.twistedDifferential_apply_right_of_forall_eq_or_eq hP dM, Pi.zero_apply] at hDuq
  -- The coefficient `u p` is a cycle with `κ(u p) x = dM (-u q)`, so `κ(u p) = dM γ`.
  have hκu : κ (u p) ∈ ℳ (n + ind p) :=
    InternalGrading.koszulTwist_mem_ofDecomposition ℳ (mem_twistedTotalGrading_iff.1 hu p) 1
  obtain ⟨γ, hγ⟩ := hinj _ hκu (hM.map_koszulTwist_eq_zero 1 hDup) (-u q)
    (by rw [map_neg]; exact neg_eq_of_add_eq_zero_right hDuq)
  -- So `u p = dM (-κ γ)`.
  refine m.exists_twistedDifferential_eq_of_map_eq_apply_left hP hind hM hsurj hu hDu
    (γ := -κ γ) ?_
  rw [map_neg, hκ, hM.map_koszulTwist_one, hγ, InternalGrading.koszulTwist_koszulTwist, neg_neg]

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

/-! ### Coefficients in a trivially graded algebra -/

namespace TwistingCocycle

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {P : Type*} [Fintype P] {ind : P → ℤ}
  (m : TwistingCocycle (trivialGrading R A) (0 : A →ₗ[R] A) P ind) {p q : P}
  (hP : ∀ z, z = p ∨ z = q) (hind : ind q < ind p)
include hP hind

/-- **The twisted differential on two generators with coefficients in a trivially graded
algebra.** With coefficients in the algebra `A` itself, concentrated in degree `0` and with zero
differential, the twisted differential of `v` is `v p * x` at `q` and zero at `p`, where
`x = m p q`. -/
theorem twistedDifferential_trivialGrading_zero_eq_single_of_forall_eq_or_eq [DecidableEq P]
    (v : P → A) :
    twistedDifferential m.m (trivialGrading R A) (0 : A →ₗ[R] A) v =
      Pi.single q (v p * m.m p q) := by
  have hpq : p ≠ q := ne_of_apply_ne ind hind.ne'
  funext y
  rcases hP y with rfl | rfl
  · rw [m.twistedDifferential_apply_left_of_forall_eq_or_eq hP 0 hind, Pi.single_eq_of_ne hpq,
      LinearMap.zero_apply]
  · rw [m.twistedDifferential_apply_right_of_forall_eq_or_eq hP 0, Pi.single_eq_same,
      LinearMap.zero_apply, zero_add, InternalGrading.koszulTwist_ofDecomposition_trivialGrading,
      LinearMap.id_apply, op_smul_eq_mul]

/-- **The cycles of a twisted complex on two generators with coefficients in a trivially graded
algebra**: `v` is a cycle exactly when `v p * x = 0`, where `x = m p q`. -/
theorem twistedDifferential_trivialGrading_zero_eq_zero_iff_of_forall_eq_or_eq (v : P → A) :
    twistedDifferential m.m (trivialGrading R A) (0 : A →ₗ[R] A) v = 0 ↔ v p * m.m p q = 0 := by
  classical
  rw [m.twistedDifferential_trivialGrading_zero_eq_single_of_forall_eq_or_eq hP hind,
    Pi.single_eq_zero_iff]

/-- **The boundaries of a twisted complex on two generators with coefficients in a trivially
graded algebra**: `v` is a boundary exactly when `v p = 0` and `v q` is a left multiple `a * x` of
`x = m p q`. -/
theorem exists_twistedDifferential_trivialGrading_zero_eq_iff_of_forall_eq_or_eq (v : P → A) :
    (∃ w, twistedDifferential m.m (trivialGrading R A) (0 : A →ₗ[R] A) w = v) ↔
      v p = 0 ∧ ∃ a, a * m.m p q = v q := by
  classical
  have hpq : p ≠ q := ne_of_apply_ne ind hind.ne'
  simp_rw [m.twistedDifferential_trivialGrading_zero_eq_single_of_forall_eq_or_eq hP hind]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨by rw [← hw, Pi.single_eq_of_ne hpq], w p, by rw [← hw,
    Pi.single_eq_same]⟩, fun ⟨hv, a, ha⟩ ↦ ⟨Pi.single p a, funext fun y ↦ ?_⟩⟩
  rcases hP y with rfl | rfl
  · rw [Pi.single_eq_of_ne hpq, hv]
  · rw [Pi.single_eq_same, Pi.single_eq_same, ha]

end TwistingCocycle

end TauCeti
