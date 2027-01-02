/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.Algebra.Homology.DG.Module.Right.Defs
public import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.Algebra.GradedFunLike

/-!
# The cohomology of a differential graded right module

Let `M` be a differential graded right module over a differential graded algebra `A`. Its cycles
are the kernel of the module differential and its boundaries are the image. The cycles form a
right module over the algebra cycles, the boundaries form a right submodule, and the resulting
quotient `H(M)` is a right module over the cohomology algebra `H(A)`.

Right modules are represented as left modules over the opposite ring. Thus the scalar ring of the
cycle module is `cycles(A)ᵐᵒᵖ`, while that of the cohomology module is `H(A)ᵐᵒᵖ`. The latter action
is obtained by descending the former through the boundary ideal. This keeps the handedness visible
in types and ensures that multiplication in the opposite ring encodes the usual right-module
associativity law.

The cycles inherit the grading of `M`. Their homogeneous pieces form an internal direct sum and
make them a graded right module over the graded algebra of cycles. The boundaries are homogeneous,
so the grading descends to `H(M)`: its degree-`p` piece `H^p(M)` consists of the classes of the
homogeneous cycles of degree `p`, and `H(M)` is the internal direct sum of the `H^p(M)`. A class of
`H(A)` of degree `i` moves `H^p(M)` into `H^{p+i}(M)`.

This development adapts the left-module construction in
`TauCeti.Algebra.Homology.DG.Module.Cohomology` to right modules via opposite rings.

## Main definitions

* `TauCeti.IsDGRightModule.cycles`: module cycles, as a right module over algebra cycles.
* `TauCeti.IsDGRightModule.boundaries`: module boundaries inside the cycles.
* `TauCeti.IsDGRightModule.Cohomology`: cycles modulo boundaries.
* `TauCeti.IsDGRightModule.cyclesDeg`: the homogeneous cycles of a fixed degree.
* `TauCeti.IsDGRightModule.cohomologyGrading`: the classes of homogeneous cycles of a fixed degree.
* `TauCeti.IsDGRightModule.cohomologyAction`: the action of `H(A)` on `H(M)`, as an algebra map to
  the opposite of the endomorphism algebra.
* `TauCeti.IsDGRightModule.cohomologyGradingAction`: the action of a class of `H⁰(A)` on `H^p(M)`.

## Main results

* `TauCeti.IsDGRightModule.instModuleCohomology`: `H(M)` is a right module over `H(A)`.
* `TauCeti.IsDGRightModule.op_quotientMk_smul`: the descended action is computed on cycle
  representatives.
* `TauCeti.IsDGRightModule.subsingleton_cohomology_iff_exact`: `H(M)` vanishes exactly when the
  differential is exact.
* `TauCeti.IsDGRightModule.instGradedSMulCyclesDeg`: the cycles are a graded right module over the
  graded algebra of cycles.
* `TauCeti.IsDGRightModule.isInternal_cyclesDeg`: the homogeneous cycle spaces form an internal
  direct sum.
* `TauCeti.IsDGRightModule.isInternal_cohomologyGrading`: module cohomology is the internal direct
  sum of its homogeneous pieces.
* `TauCeti.IsDGRightModule.cohomologyGrading_eq_top_of_forall_ne`: module cohomology vanishing
  outside one degree is its piece in that degree.
* `TauCeti.IsDGRightModule.cohomologyAction_apply_mem_cohomologyGrading`: the action of `H(A)` on
  `H(M)` adds degrees.
* `TauCeti.IsDGRightModule.injective_cohomologyAction_of_isUnit`: a unit of `H(A)` acts
  injectively on `H(M)`.
* `TauCeti.IsDGRightModule.bijective_cohomologyGradingAction_of_isUnit`: a unit of degree zero acts
  bijectively on each `H^p(M)`.
* `TauCeti.IsDGRightModule.mem_range_of_cohomologyGrading_eq_bot`: a homogeneous cycle of a degree
  in which the cohomology vanishes is a boundary.

## References

* B. Keller, *Deriving DG categories*, Sections 1 and 2.
* B. Keller, *Introduction to A-infinity algebras and modules*, Sections 3.1 and 4.1.
-/

public section

open DirectSum MulOpposite

namespace TauCeti

universe uR uA uM

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {h : IsDGAlgebra 𝒜 d} {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  [DirectSum.Decomposition ℳ]
  {dM : M →ₗ[R] M}

namespace IsDGAlgebra

/-- Restriction of the right `A`-action to the opposite of the algebra of cycles. -/
noncomputable instance instModuleOppositeCycles (h : IsDGAlgebra 𝒜 d) :
    Module (h.cycles)ᵐᵒᵖ M :=
  Module.compHom M h.cycles.val.op.toRingHom

omit [Module R M] [IsScalarTower R Aᵐᵒᵖ M] in
/-- A cycle of the algebra acts on `M` through its underlying element of `A`. -/
theorem cycles_op_smul_def (c : h.cycles) (x : M) : op c • x = op (c : A) • x :=
  (rfl)

/-- The restricted cycle action is compatible with the action of the ground ring. -/
noncomputable instance instIsScalarTowerOppositeCycles (h : IsDGAlgebra 𝒜 d) :
    IsScalarTower R (h.cycles)ᵐᵒᵖ M :=
  ⟨fun r a x => by
    rw [Algebra.smul_def]
    -- Expose the restricted scalar action to apply the ambient scalar-tower equation.
    change h.cycles.val.op.toRingHom ((algebraMap R (h.cycles)ᵐᵒᵖ) r * a) • x = _
    rw [map_mul, mul_smul]
    change (algebraMap R Aᵐᵒᵖ) r • op (a.unop : A) • x =
      r • op (a.unop : A) • x
    rw [algebraMap_smul]⟩

end IsDGAlgebra

namespace IsDGRightModule

/-- The cycles of a differential graded right module, as a right module over the algebra cycles. -/
def cycles (hM : IsDGRightModule h ℳ dM) : Submodule (h.cycles)ᵐᵒᵖ M :=
  { (LinearMap.ker dM).toAddSubmonoid with
    smul_mem' := fun z _ hx =>
      hM.map_op_smul_eq_zero_of_map_eq_zero (h.mem_cycles.mp z.unop.property) hx }

/-- An element is a module cycle exactly when its differential vanishes. -/
@[simp]
lemma mem_cycles (hM : IsDGRightModule h ℳ dM) {x : M} :
    x ∈ hM.cycles ↔ dM x = 0 :=
  Iff.rfl

/-- The differential of every module element is a cycle. -/
theorem map_mem_cycles (hM : IsDGRightModule h ℳ dM) (x : M) : dM x ∈ hM.cycles :=
  hM.sq_zero x

/-- The boundaries of a differential graded right module, as a right submodule of its cycles. -/
noncomputable def boundaries (hM : IsDGRightModule h ℳ dM) :
    Submodule (h.cycles)ᵐᵒᵖ hM.cycles :=
  { (LinearMap.range dM).toAddSubmonoid.comap hM.cycles.subtype.toAddMonoidHom with
    smul_mem' := fun z _ hx =>
      hM.op_smul_mem_range_of_map_eq_zero (h.mem_cycles.mp z.unop.property) hx }

/-- A module cycle is a boundary exactly when its underlying element lies in the differential's
range. -/
@[simp]
lemma mem_boundaries (hM : IsDGRightModule h ℳ dM) {z : hM.cycles} :
    z ∈ hM.boundaries ↔ (z : M) ∈ LinearMap.range dM :=
  Iff.rfl

/-- The cycle represented by a differential is a boundary. -/
theorem map_mem_boundaries (hM : IsDGRightModule h ℳ dM) (x : M) :
    (⟨dM x, hM.map_mem_cycles x⟩ : hM.cycles) ∈ hM.boundaries :=
  hM.mem_boundaries.mpr ⟨x, rfl⟩

/-- The cohomology `H(M)` of a differential graded right module: cycles modulo boundaries. -/
abbrev Cohomology (hM : IsDGRightModule h ℳ dM) := hM.cycles ⧸ hM.boundaries

/-- A module cohomology class vanishes exactly when its cycle representative is a boundary. -/
theorem quotientMk_eq_zero_iff (hM : IsDGRightModule h ℳ dM) {z : hM.cycles} :
    (Submodule.Quotient.mk z : hM.Cohomology) = 0 ↔ z ∈ hM.boundaries :=
  Submodule.Quotient.mk_eq_zero _

/-- The class of a differential vanishes in module cohomology. -/
@[simp]
theorem quotientMk_map_eq_zero (hM : IsDGRightModule h ℳ dM) (x : M) :
    (Submodule.Quotient.mk (⟨dM x, hM.map_mem_cycles x⟩ : hM.cycles) : hM.Cohomology) = 0 :=
  hM.quotientMk_eq_zero_iff.mpr (hM.map_mem_boundaries x)

/-- A sign `s ∈ ℤˣ` acts on the class of a module cycle `z` as on `z`. -/
theorem units_smul_quotientMk (hM : IsDGRightModule h ℳ dM) (s : ℤˣ) (z : hM.cycles) :
    s • (Submodule.Quotient.mk z : hM.Cohomology) =
      Submodule.Quotient.mk ⟨s • (z : M), hM.mem_cycles.mpr (by
        rw [Units.smul_def, map_zsmul, hM.mem_cycles.mp z.property, smul_zero])⟩ := by
  -- A sign is `1` or `-1`. This avoids `Submodule.Quotient.mk_smul` for the `ℤ`-action on the
  -- submodule of cycles, whose instance search exceeds the instance budget.
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [one_smul]
  · rw [Units.neg_smul, one_smul, ← Submodule.Quotient.mk_neg]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (by simp only [Submodule.coe_neg, Units.neg_smul, one_smul]))

/-- Module cohomology vanishes exactly when the differential is exact, that is, when every
cycle is a boundary. -/
theorem subsingleton_cohomology_iff_exact (hM : IsDGRightModule h ℳ dM) :
    Subsingleton hM.Cohomology ↔ Function.Exact dM dM := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  refine ⟨fun hc x ↦ ⟨fun hx ↦ hM.mem_boundaries.mp (hc ⟨x, hM.mem_cycles.mpr hx⟩), ?_⟩,
    fun hc z ↦ hM.mem_boundaries.mpr ((hc z).1 (hM.mem_cycles.mp z.property))⟩
  rintro ⟨y, rfl⟩
  exact hM.sq_zero y

/-- The opposite boundary ideal of the algebra annihilates module cohomology. -/
theorem isTorsionBySet_boundaries (hM : IsDGRightModule h ℳ dM) :
    Module.IsTorsionBySet (h.cycles)ᵐᵒᵖ hM.Cohomology
      (h.boundaries.op.asIdeal : Set (h.cycles)ᵐᵒᵖ) := by
  intro x a
  refine Submodule.Quotient.induction_on _ x fun z => ?_
  rw [← Submodule.Quotient.mk_smul, hM.quotientMk_eq_zero_iff, mem_boundaries]
  have ha : a.val.unop ∈ h.boundaries := TwoSidedIdeal.mem_asIdealOpposite.mp a.property
  obtain ⟨b, hb⟩ := h.mem_boundaries.mp ha
  have hz : dM (z : M) = 0 := hM.mem_cycles.mp z.property
  have hrange := hM.op_map_smul_mem_range_of_map_eq_zero b hz
  rw [hb] at hrange
  exact hrange

/-- Module cohomology is a module over the opposite algebra of cycles modulo the opposite boundary
ideal, since by `isTorsionBySet_boundaries` that ideal annihilates it.  This is the intermediate
scalar ring through which the action of the cohomology algebra is defined. -/
noncomputable instance instModuleQuotientOpBoundaries (hM : IsDGRightModule h ℳ dM) :
    Module ((h.cycles)ᵐᵒᵖ ⧸ h.boundaries.op.asIdeal) hM.Cohomology :=
  hM.isTorsionBySet_boundaries.module

/-- The cohomology of a differential graded right module is a right module over the cohomology
algebra. -/
noncomputable instance instModuleCohomology (hM : IsDGRightModule h ℳ dM) :
    Module (h.Cohomology)ᵐᵒᵖ hM.Cohomology := by
  let quotientMkDouble : (h.cycles)ᵐᵒᵖ →+*
      ((h.cycles)ᵐᵒᵖ ⧸ h.boundaries.op.asIdeal)ᵐᵒᵖᵐᵒᵖ :=
    (RingEquiv.opOp ((h.cycles)ᵐᵒᵖ ⧸ h.boundaries.op.asIdeal)).toRingHom.comp
      (Ideal.Quotient.mk h.boundaries.op.asIdeal)
  let lift : h.Cohomology →+* ((h.cycles)ᵐᵒᵖ ⧸ h.boundaries.op.asIdeal)ᵐᵒᵖ :=
    Ideal.Quotient.lift h.boundaries.asIdeal quotientMkDouble.unop (by
      intro a ha
      apply unop_injective
      rw [unop_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr <|
        TwoSidedIdeal.mem_asIdealOpposite.mpr <| TwoSidedIdeal.mem_asIdeal.mp ha)
  let opToQuotientOp : (h.Cohomology)ᵐᵒᵖ →+*
      (h.cycles)ᵐᵒᵖ ⧸ h.boundaries.op.asIdeal :=
    (RingEquiv.opOp ((h.cycles)ᵐᵒᵖ ⧸ h.boundaries.op.asIdeal)).symm.toRingHom.comp lift.op
  exact Module.compHom hM.Cohomology opToQuotientOp

/-- The defining equation of `instModuleCohomology`: an opposite cohomology class acts as the
corresponding class of the opposite algebra of cycles modulo the opposite boundary ideal.  Stating
it separately keeps later computations from unfolding the instance. -/
private theorem op_quotientMk_smul_eq_quotientMk_op_smul (hM : IsDGRightModule h ℳ dM)
    (z : h.cycles) (x : hM.Cohomology) :
    op (Ideal.Quotient.mk h.boundaries.asIdeal z) • x =
      Ideal.Quotient.mk h.boundaries.op.asIdeal (op z) • x :=
  rfl

/-- The action on module cohomology is computed by acting with a cycle representative: the
cohomology class of `w.unop` acts as `w` does, through the opposite cycle algebra. -/
-- Not a simp lemma: the left-hand side is `op y • x` with `y : h.Cohomology`, so normalizing it
-- applies the simp rule `IsCentralScalar.op_smul_eq_smul`, which rewrites it to `y • x` and thus
-- requires the nonexistent instance `SMul h.Cohomology hM.Cohomology`; refuting that search
-- exceeds the default instance budget. Use it by explicit `rw`.
theorem op_quotientMk_smul (hM : IsDGRightModule h ℳ dM)
    (w : (h.cycles)ᵐᵒᵖ) (x : hM.Cohomology) :
    op (Ideal.Quotient.mk h.boundaries.asIdeal w.unop) • x = w • x := by
  rw [hM.op_quotientMk_smul_eq_quotientMk_op_smul]
  simpa only [op_unop] using hM.isTorsionBySet_boundaries.mk_smul w x

section Grading

/-- The degree-`p` homogeneous module cycles. -/
noncomputable def cyclesDeg (hM : IsDGRightModule h ℳ dM) (p : ℤ) :
    Submodule R hM.cycles :=
  (ℳ p).comap ((hM.cycles.subtype).restrictScalars R)

/-- A cycle belongs to degree `p` exactly when its underlying module element does. -/
@[simp]
lemma mem_cyclesDeg (hM : IsDGRightModule h ℳ dM) {p : ℤ} {z : hM.cycles} :
    z ∈ hM.cyclesDeg p ↔ (z : M) ∈ ℳ p :=
  Iff.rfl

/-- Module cycles are closed under every homogeneous projection of the ambient grading. -/
theorem isHomogeneous_cycles (hM : IsDGRightModule h ℳ dM) :
    SetLike.IsHomogeneous ℳ hM.cycles :=
  fun p _ hz => hM.mem_cycles.mpr (hM.map_decompose_eq_zero (hM.mem_cycles.mp hz) p)

/-- Module cycles inherit the grading of the ambient differential graded right module. -/
noncomputable instance instDecompositionCyclesDeg (hM : IsDGRightModule h ℳ dM) :
    DirectSum.Decomposition hM.cyclesDeg :=
  DirectSum.Decomposition.restrict ℳ hM.cyclesDeg
    ((hM.cycles.subtype).restrictScalars R) Subtype.val_injective
    (fun _ _ => hM.mem_cyclesDeg) fun p z =>
      ⟨⟨(decompose ℳ (z : M) p : M), hM.isHomogeneous_cycles p z.property⟩, rfl⟩

/-- Every module cycle is a sum of homogeneous module cycles. -/
theorem iSup_cyclesDeg_eq_top (hM : IsDGRightModule h ℳ dM) :
    ⨆ p : ℤ, hM.cyclesDeg p = ⊤ :=
  (DirectSum.Decomposition.isInternal hM.cyclesDeg).submodule_iSup_eq_top

/-- The homogeneous module cycle spaces are independent. -/
theorem iSupIndep_cyclesDeg (hM : IsDGRightModule h ℳ dM) : iSupIndep hM.cyclesDeg :=
  (DirectSum.Decomposition.isInternal hM.cyclesDeg).submodule_iSupIndep

/-- The homogeneous module cycle spaces form an internal direct sum. -/
theorem isInternal_cyclesDeg (hM : IsDGRightModule h ℳ dM) :
    DirectSum.IsInternal hM.cyclesDeg :=
  DirectSum.Decomposition.isInternal hM.cyclesDeg

/-- Homogeneous projection of a module cycle agrees with projection in the ambient module. -/
@[simp]
theorem coe_decompose_cyclesDeg (hM : IsDGRightModule h ℳ dM) (p : ℤ)
    (z : hM.cycles) :
    ((decompose hM.cyclesDeg z p : hM.cycles) : M) =
      (decompose ℳ (z : M) p : M) := by
  simpa only [LinearMap.coe_restrictScalars, Submodule.coe_subtype] using
    DirectSum.map_decompose_restrict ℳ hM.cyclesDeg
      ((hM.cycles.subtype).restrictScalars R) (fun _ _ => hM.mem_cyclesDeg.mp) p z

/-- The cycles of a differential graded right module are a graded right module over the graded
algebra of cycles. -/
instance instGradedSMulCyclesDeg (hM : IsDGRightModule h ℳ dM) :
    SetLike.GradedSMul
      (InternalGrading.ofDecomposition h.cyclesDeg).opposite.piece hM.cyclesDeg where
  smul_mem := by
    intro i j a x ha hx
    rw [InternalGrading.mem_opposite_piece_iff] at ha
    have ha' : (a.unop : h.cycles) ∈ h.cyclesDeg i := by
      simpa using ha
    have hsource : op (a.unop : A) ∈
        (InternalGrading.ofDecomposition 𝒜).opposite.piece i :=
      (InternalGrading.op_mem_opposite_piece_iff _ _ _).mpr <| by
        simpa only [InternalGrading.ofDecomposition_piece] using h.mem_cyclesDeg.mp ha'
    exact SetLike.GradedSMul.smul_mem
      (A := (InternalGrading.ofDecomposition 𝒜).opposite.piece) (B := ℳ) hsource
      (hM.mem_cyclesDeg.mp hx)

end Grading

section Action

/-- The right action of the cycles of the algebra on module cohomology, as an algebra map to the
opposite of the endomorphism algebra. -/
private noncomputable def cyclesAction (hM : IsDGRightModule h ℳ dM) :
    h.cycles →ₐ[R] (Module.End R hM.Cohomology)ᵐᵒᵖ :=
  (AlgHom.op (Algebra.lsmul R R hM.Cohomology)).comp (AlgEquiv.opOp R h.cycles).toAlgHom

private theorem cyclesAction_apply (hM : IsDGRightModule h ℳ dM) (z : h.cycles)
    (x : hM.Cohomology) : (hM.cyclesAction z).unop x = op z • x :=
  (rfl)

/-- **The right action of the cohomology algebra on module cohomology**, as an algebra map to the
opposite of the endomorphism algebra: the class of a cycle `z` acts by `x ↦ x · z`. This is the
right `H(A)`-module structure `instModuleCohomology`, packaged so that it can be composed with
algebra maps into `H(A)`. -/
noncomputable def cohomologyAction (hM : IsDGRightModule h ℳ dM) :
    h.Cohomology →ₐ[R] (Module.End R hM.Cohomology)ᵐᵒᵖ :=
  Ideal.Quotient.liftₐ h.boundaries.asIdeal hM.cyclesAction fun z hz ↦ unop_injective <|
    LinearMap.ext fun x ↦ by
      rw [cyclesAction_apply, unop_zero, LinearMap.zero_apply]
      exact hM.isTorsionBySet_boundaries (x := x)
        (a := ⟨op z, TwoSidedIdeal.mem_asIdealOpposite.mpr (TwoSidedIdeal.mem_asIdeal.mp hz)⟩)

/-- The class of a cycle `z` acts on module cohomology as `z` does. -/
-- Not a simp lemma, for the reason given at `op_quotientMk_smul`: simp would rewrite the right-hand
-- side `op z • x` by `IsCentralScalar.op_smul_eq_smul`, a search that exceeds the instance budget.
theorem cohomologyAction_mk (hM : IsDGRightModule h ℳ dM) (z : h.cycles) (x : hM.Cohomology) :
    (hM.cohomologyAction (Ideal.Quotient.mk h.boundaries.asIdeal z)).unop x = op z • x :=
  (rfl)

/-- The class of a cycle `w` of `ℳ`, acted on by the class of a cycle `z` of `A`, is the class of
`w · z`. -/
theorem cohomologyAction_mk_quotientMk (hM : IsDGRightModule h ℳ dM) (z : h.cycles)
    (w : hM.cycles) :
    (hM.cohomologyAction (Ideal.Quotient.mk h.boundaries.asIdeal z)).unop
        (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (op z • w) := by
  rw [cohomologyAction_mk, ← Submodule.Quotient.mk_smul]

/-- A sum of classes of cycles `w i` of `ℳ`, each acted on by the class of a cycle `a i` of `A`, is
the class of the sum of the `w i · a i`. -/
theorem sum_cohomologyAction_mk_quotientMk (hM : IsDGRightModule h ℳ dM) {κ : Type*}
    (s : Finset κ) (a : κ → A) (ha : ∀ i, a i ∈ h.cycles) (w : κ → M) (hw : ∀ i, w i ∈ hM.cycles) :
    ∑ i ∈ s, (hM.cohomologyAction (Ideal.Quotient.mk h.boundaries.asIdeal ⟨a i, ha i⟩)).unop
        (Submodule.Quotient.mk ⟨w i, hw i⟩) =
      Submodule.Quotient.mk ⟨∑ i ∈ s, op (a i) • w i,
        Submodule.sum_mem _ fun i _ ↦ hM.cycles.smul_mem (op ⟨a i, ha i⟩) (hw i)⟩ := by
  simp only [cohomologyAction_mk_quotientMk]
  simp only [← Submodule.mkQ_apply, ← map_sum]
  exact congrArg _ (Subtype.ext (by simp [IsDGAlgebra.cycles_op_smul_def]))

/-- A unit of the cohomology algebra acts injectively on module cohomology. -/
theorem injective_cohomologyAction_of_isUnit (hM : IsDGRightModule h ℳ dM) {a : h.Cohomology}
    (ha : IsUnit a) : Function.Injective (hM.cohomologyAction a).unop :=
  (Module.End.isUnit_iff _ |>.1 (ha.map hM.cohomologyAction).unop).injective

end Action

section CohomologyGrading

/-- The module boundaries are homogeneous in the inherited grading of the cycles. -/
theorem isHomogeneous_boundaries (hM : IsDGRightModule h ℳ dM) :
    SetLike.IsHomogeneous hM.cyclesDeg hM.boundaries := fun p z hz ↦ by
  rw [mem_boundaries] at hz ⊢
  rw [coe_decompose_cyclesDeg]
  exact hM.decompose_mem_range hz p

/-- The degree-`p` piece `H^p(M)` of module cohomology: the classes of the homogeneous cycles of
degree `p`. -/
noncomputable def cohomologyGrading (hM : IsDGRightModule h ℳ dM) (p : ℤ) :
    Submodule R hM.Cohomology :=
  (hM.cyclesDeg p).map (hM.boundaries.mkQ.restrictScalars R)

/-- The scalar action of `R` on `H^p(M)`, as a shortcut. Instance search otherwise tries the actions
of the cycles and of the chains on module cohomology first, and with many imports it exceeds the
instance budget. -/
noncomputable instance instSMulCohomologyGrading (hM : IsDGRightModule h ℳ dM)
    (p : ℤ) : SMul R (hM.cohomologyGrading p) :=
  (inferInstance : Module R (hM.cohomologyGrading p)).toSMul

/-- A module cohomology class has degree `p` exactly when it is the class of a homogeneous cycle
of degree `p`. -/
theorem mem_cohomologyGrading (hM : IsDGRightModule h ℳ dM) {p : ℤ} {x : hM.Cohomology} :
    x ∈ hM.cohomologyGrading p ↔
      ∃ z : hM.cycles, (z : M) ∈ ℳ p ∧ Submodule.Quotient.mk z = x := by
  simp [cohomologyGrading]

/-- The class of a homogeneous cycle of degree `p` has degree `p`. -/
theorem quotientMk_mem_cohomologyGrading (hM : IsDGRightModule h ℳ dM) {p : ℤ}
    {z : hM.cycles} (hz : (z : M) ∈ ℳ p) :
    (Submodule.Quotient.mk z : hM.Cohomology) ∈ hM.cohomologyGrading p :=
  hM.mem_cohomologyGrading.mpr ⟨z, hz, rfl⟩

/-- The cohomology vanishes in every degree in which the module vanishes. -/
theorem cohomologyGrading_eq_bot_of_grading_eq_bot (hM : IsDGRightModule h ℳ dM) {p : ℤ}
    (hp : ℳ p = ⊥) : hM.cohomologyGrading p = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  obtain ⟨z, hz, rfl⟩ := hM.mem_cohomologyGrading.1 hx
  rw [hp, Submodule.mem_bot] at hz
  have hz0 : z = 0 := Subtype.ext hz
  rw [hz0, Submodule.Quotient.mk_zero, Submodule.mem_bot]

/-- A homogeneous cycle of a degree in which the cohomology vanishes is a boundary. -/
theorem mem_range_of_cohomologyGrading_eq_bot (hM : IsDGRightModule h ℳ dM) {p : ℤ}
    (hp : hM.cohomologyGrading p = ⊥) {x : M} (hx : x ∈ ℳ p) (hdx : dM x = 0) :
    x ∈ LinearMap.range dM := by
  have := hM.quotientMk_mem_cohomologyGrading (z := ⟨x, hM.mem_cycles.2 hdx⟩) hx
  rwa [hp, Submodule.mem_bot, hM.quotientMk_eq_zero_iff, hM.mem_boundaries] at this

/-- **Module cohomology is graded**: it is the internal direct sum of its homogeneous pieces. -/
theorem isInternal_cohomologyGrading (hM : IsDGRightModule h ℳ dM) :
    DirectSum.IsInternal hM.cohomologyGrading := by
  -- Descend the grading of the cycles to the quotient by the boundaries as `R`-submodule, and
  -- transport it to `H(M)`, the quotient by the boundaries as a right submodule.
  let G := ((InternalGrading.ofDecomposition hM.cyclesDeg).quotient
      (hM.boundaries.restrictScalars R) ((InternalGrading.isHomogeneous_ofDecomposition_piece_iff
        _ _).mpr hM.isHomogeneous_boundaries)).map
    (Submodule.Quotient.restrictScalarsEquiv R hM.boundaries)
  have hG : G.piece = hM.cohomologyGrading := funext fun p ↦ by
    simp only [G, InternalGrading.map_piece, InternalGrading.quotient_piece,
      InternalGrading.ofDecomposition_piece, cohomologyGrading, ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext fun z ↦
      Submodule.Quotient.restrictScalarsEquiv_mk R hM.boundaries z)
  exact hG ▸ G.isInternal

/-- **Module cohomology concentrated in one degree**: if module cohomology vanishes in every degree
but `p`, its homogeneous piece of degree `p` is all of it. -/
theorem cohomologyGrading_eq_top_of_forall_ne (hM : IsDGRightModule h ℳ dM) {p : ℤ}
    (hp : ∀ q ≠ p, hM.cohomologyGrading q = ⊥) : hM.cohomologyGrading p = ⊤ :=
  hM.isInternal_cohomologyGrading.submodule_eq_top_of_forall_ne hp

/-- The decomposition of module cohomology into its homogeneous pieces. -/
noncomputable instance instDecompositionCohomologyGrading (hM : IsDGRightModule h ℳ dM) :
    DirectSum.Decomposition hM.cohomologyGrading :=
  hM.isInternal_cohomologyGrading.chooseDecomposition

/-- **The action of the cohomology algebra adds degrees**: a class of degree `i` sends a module
cohomology class of degree `p` to one of degree `p + i`. -/
theorem cohomologyAction_apply_mem_cohomologyGrading (hM : IsDGRightModule h ℳ dM) {i p : ℤ}
    {c : h.Cohomology} (hc : c ∈ h.cohomologyGrading i) {x : hM.Cohomology}
    (hx : x ∈ hM.cohomologyGrading p) :
    (hM.cohomologyAction c).unop x ∈ hM.cohomologyGrading (p + i) := by
  obtain ⟨w, hw, rfl⟩ := h.mem_cohomologyGrading.mp hc
  obtain ⟨z, hz, rfl⟩ := hM.mem_cohomologyGrading.mp hx
  rw [cohomologyAction_mk, ← Submodule.Quotient.mk_smul]
  exact hM.quotientMk_mem_cohomologyGrading (op_smul_mem_of_mem_graded hw hz)

/-- The action of a class `c` of `H⁰(A)` on `H^p(M)`: the restriction of the action of `c` on
`H(M)`, which preserves degrees. -/
noncomputable def cohomologyGradingAction (hM : IsDGRightModule h ℳ dM) {c : h.Cohomology}
    (hc : c ∈ h.cohomologyGrading 0) (p : ℤ) :
    hM.cohomologyGrading p →ₗ[R] hM.cohomologyGrading p :=
  (hM.cohomologyAction c).unop.restrict fun _ hx ↦ by
    simpa only [add_zero] using hM.cohomologyAction_apply_mem_cohomologyGrading hc hx

@[simp]
theorem coe_cohomologyGradingAction_apply (hM : IsDGRightModule h ℳ dM) {c : h.Cohomology}
    (hc : c ∈ h.cohomologyGrading 0) (p : ℤ) (x : hM.cohomologyGrading p) :
    (hM.cohomologyGradingAction hc p x : hM.Cohomology) = (hM.cohomologyAction c).unop x :=
  (rfl)

/-- **A unit of degree zero acts bijectively on each degree of module cohomology**: for a unit `c`
in `H⁰(A)`, the map `x ↦ x · c` is a bijection of `H^p(M)` onto itself. -/
theorem bijective_cohomologyGradingAction_of_isUnit (hM : IsDGRightModule h ℳ dM)
    {c : h.Cohomology} (hc : c ∈ h.cohomologyGrading 0) (hu : IsUnit c) (p : ℤ) :
    Function.Bijective (hM.cohomologyGradingAction hc p) := by
  refine ⟨fun x y hxy ↦ Subtype.ext (hM.injective_cohomologyAction_of_isUnit hu ?_), fun y ↦ ?_⟩
  · rw [← coe_cohomologyGradingAction_apply hM hc, hxy, coe_cohomologyGradingAction_apply]
  · obtain ⟨x, hx⟩ :=
      (Module.End.isUnit_iff _ |>.1 (hu.map hM.cohomologyAction).unop).surjective (y : _)
    -- The action is injective and preserves degrees, so it reflects them: `x` has degree `p`.
    exact ⟨⟨x, (Graded.map_mem_iff_of_injective_of_map_mem hM.cohomologyGrading
      hM.cohomologyGrading (hM.cohomologyAction c).unop (hM.injective_cohomologyAction_of_isUnit hu)
      (fun q w hw ↦ by simpa using hM.cohomologyAction_apply_mem_cohomologyGrading hc hw)).1
        (hx ▸ y.property)⟩, Subtype.ext hx⟩

end CohomologyGrading

end IsDGRightModule

end TauCeti
