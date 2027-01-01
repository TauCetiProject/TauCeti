/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.Algebra.Homology.DG.Module.Defs
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra
public import TauCeti.RingTheory.Ideal.Quotient.Operations

/-!
# The cohomology algebra of a differential graded algebra

Let `d` be a differential on an internally `ℤ`-graded `R`-algebra `𝒜` on a carrier `A`, in the
sense of `TauCeti.IsDGAlgebra`.  Its **cycles** are the kernel of `d` and its **boundaries** are the
image of `d`.  This file shows that the cycles form a subalgebra of `A`, that the boundaries form a
two-sided ideal of that subalgebra, and that the resulting quotient `R`-algebra -- the **cohomology
algebra** `H(A)` -- inherits a `ℤ`-grading whose degree-`p` piece is the module of classes of
homogeneous cycles of degree `p`.

Two features of the graded Leibniz rule drive everything.  First, its sign depends only on the
degree of the left factor, so a product with a cycle on the right is differentiated without any
sign; this makes the cycles closed under multiplication and makes a boundary times a cycle a
boundary.  Second, the differential is homogeneous, so it commutes with the projections of the
grading up to a shift of one.  Consequently the degree-`p` component of a boundary `d a` is
`d (a_{p-1})`, again a boundary, which is exactly the statement that the boundaries are a
homogeneous ideal -- the input to the independence half of the decomposition of `H(A)`.

Because `A` is not assumed commutative, the boundaries are recorded as a `TwoSidedIdeal` of the
cycles; its underlying ideal is two-sided, so the cohomology algebra uses Mathlib's
`Ideal.Quotient`.

## Main definitions

* `TauCeti.IsDGAlgebra.cycles`: the kernel of the differential, as a subalgebra.
* `TauCeti.IsDGAlgebra.cyclesDeg`: the homogeneous cycles of a fixed degree.
* `TauCeti.IsDGAlgebra.boundaries`: the image of the differential, as a two-sided ideal of the
  cycles.
* `TauCeti.IsDGAlgebra.Cohomology`: the cohomology algebra, implemented by Mathlib's quotient of
  the cycles by the underlying ideal of boundaries.
* `TauCeti.IsDGAlgebra.cohomologyGrading`: the grading of the cohomology algebra by the classes of
  homogeneous cycles.
* `TauCeti.IsDGAlgebra.cohomologyMap`: the additive map on cohomology induced by an additive chain
  map between two DG algebras.
* `TauCeti.algEquivCohomologyOfZero`: a graded algebra with zero differential is its own
  cohomology.

## Main results

* `TauCeti.IsDGAlgebra.iSup_cyclesDeg_eq_top`: every cycle is a sum of homogeneous ones.
* `TauCeti.IsDGAlgebra.instGradedAlgebraCohomologyGrading`: **the cohomology of a differential
  graded algebra is a graded algebra.**
* `TauCeti.map_algEquivCohomologyOfZero_eq_cohomologyGrading`: the identification of a graded
  algebra carrying the zero differential with its own cohomology matches the two gradings
  degreewise.
* `TauCeti.IsDGAlgebra.cohomologyMap_eq_iff`, `TauCeti.IsDGAlgebra.cohomologyMap_eq_of_homotopy`:
  chain-homotopic additive chain maps induce the same map on cohomology.
* `TauCeti.IsDGAlgebra.cohomologyMap_sum`: the map induced by a finite sum of additive chain maps
  is the sum of the induced maps.
* `TauCeti.IsDGAlgebra.cohomologyMap_comp`, `TauCeti.IsDGAlgebra.cohomologyMap_iterate`: the
  maps induced on cohomology by a composite and by an iterate.

The induced grading reuses `TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece` from
`TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient`, whose construction follows Mathlib PR
[#36501](https://github.com/leanprover-community/mathlib4/pull/36501) by Antoine Chambert-Loir.

## References

* B. Keller, *Deriving DG categories*, Section 1.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.1.
-/

public section

open DirectSum

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

namespace IsDGAlgebra

/-- The **cycles** of a differential graded algebra: the kernel of the differential.  It is a
subalgebra because the differential annihilates the image of the ground ring and, by the Leibniz
rule applied componentwise, a product of cycles is a cycle. -/
def cycles (h : IsDGAlgebra 𝒜 d) : Subalgebra R A :=
  (LinearMap.ker d).toSubalgebra h.map_one_eq_zero
    fun _ _ ha hb => by
      simpa only [LinearMap.mem_ker, smul_eq_mul] using
        h.isDGLeftModule.map_smul_eq_zero_of_map_eq_zero ha hb

@[simp]
lemma mem_cycles (h : IsDGAlgebra 𝒜 d) {a : A} : a ∈ h.cycles ↔ d a = 0 := Iff.rfl

/-- The differential of every element is a cycle, by the square-zero axiom. -/
theorem map_mem_cycles (h : IsDGAlgebra 𝒜 d) (a : A) : d a ∈ h.cycles :=
  h.sq_zero a

/-- If `a` commutes with a cycle `b` of degree one, then `d a` anticommutes with `b`: differentiate
`a * b = b * a`. -/
theorem map_mul_add_mul_map_of_commute (h : IsDGAlgebra 𝒜 d) {a b : A} (hb : b ∈ 𝒜 1)
    (hdb : d b = 0) (hab : Commute a b) : d a * b + b * d a = 0 := by
  have h' := congrArg d hab.eq
  rw [h.toIsNonUnitalDGAlgebra.leibniz_of_map_eq_zero a hdb, h.leibniz hb, hdb, zero_mul, zero_add,
    Int.negOnePow_one, Units.neg_smul, one_smul] at h'
  exact eq_neg_iff_add_eq_zero.mp h'

/-- The degree-`p` homogeneous cycles, as a submodule of the algebra of cycles: the grading
`Subalgebra.grading` induced on the cycles by the ambient grading. -/
@[expose] def cyclesDeg (h : IsDGAlgebra 𝒜 d) (p : ℤ) : Submodule R h.cycles :=
  h.cycles.grading 𝒜 p

@[simp]
lemma mem_cyclesDeg (h : IsDGAlgebra 𝒜 d) {p : ℤ} {z : h.cycles} :
    z ∈ h.cyclesDeg p ↔ (z : A) ∈ 𝒜 p :=
  Subalgebra.mem_grading_iff _ _

/-- The cycles are closed under every homogeneous projection of the ambient grading. -/
theorem isHomogeneous_cycles (h : IsDGAlgebra 𝒜 d) :
    SetLike.IsHomogeneous 𝒜 h.cycles.toSubmodule :=
  fun p _ hz ↦ h.mem_cycles.mpr <| by
    simpa only [GradedRing.proj_apply] using
      h.isDGLeftModule.map_decompose_eq_zero (h.mem_cycles.mp hz) p

/-- The cycles inherit the grading of the ambient differential graded algebra. -/
noncomputable instance instGradedAlgebraCyclesDeg (h : IsDGAlgebra 𝒜 d) :
    GradedAlgebra h.cyclesDeg :=
  Subalgebra.gradedAlgebra h.isHomogeneous_cycles

/-- The same grading of the cycles, written as `Subalgebra.grading`: the form in which
`TauCeti.IsDGAlgebra.restrict` grades the cycles of one differential when they are stable under
another, making them a sub-DG algebra. -/
noncomputable instance instGradedAlgebraCyclesGrading (h : IsDGAlgebra 𝒜 d) :
    GradedAlgebra (h.cycles.grading 𝒜) :=
  Subalgebra.gradedAlgebra h.isHomogeneous_cycles

/-- Every cycle is a sum of homogeneous cycles: the homogeneous components of a cycle are cycles,
and they add up to it. -/
theorem iSup_cyclesDeg_eq_top (h : IsDGAlgebra 𝒜 d) : ⨆ p : ℤ, h.cyclesDeg p = ⊤ :=
  (DirectSum.Decomposition.isInternal h.cyclesDeg).submodule_iSup_eq_top

/-- The homogeneous cycle spaces are independent, as subspaces of the independent grading of the
ambient algebra. -/
theorem iSupIndep_cyclesDeg (h : IsDGAlgebra 𝒜 d) : iSupIndep h.cyclesDeg :=
  (DirectSum.Decomposition.isInternal h.cyclesDeg).submodule_iSupIndep

/-- The homogeneous cycle spaces form an internal direct sum. -/
theorem isInternal_cyclesDeg (h : IsDGAlgebra 𝒜 d) : DirectSum.IsInternal h.cyclesDeg :=
  DirectSum.Decomposition.isInternal h.cyclesDeg

/-- The **boundaries** of a differential graded algebra: the image of the differential, viewed
inside the cycles.  It is a two-sided ideal there: a cycle times a boundary is a boundary by the
Leibniz rule read backwards, and a boundary times a cycle is the differential of the same
product. -/
def boundaries (h : IsDGAlgebra 𝒜 d) : TwoSidedIdeal h.cycles :=
  TwoSidedIdeal.mk' {z : h.cycles | (z : A) ∈ LinearMap.range d}
    (by
      simpa only [Set.mem_ofPred_eq, Subalgebra.coe_zero] using
        Submodule.zero_mem (LinearMap.range d))
    (fun {x y} hx hy => by
      simpa only [Set.mem_ofPred_eq, Subalgebra.coe_add] using
        Submodule.add_mem (LinearMap.range d) hx hy)
    (fun {x} hx => by
      simpa only [Set.mem_ofPred_eq, Subalgebra.coe_neg] using
        Submodule.neg_mem (LinearMap.range d) hx)
    (fun {x y} hy => by
      obtain ⟨b, hb⟩ := hy
      simpa only [Set.mem_ofPred_eq, Subalgebra.coe_mul, ← hb, smul_eq_mul] using
        h.isDGLeftModule.smul_mem_range_of_map_eq_zero (h.mem_cycles.mp x.property)
          (LinearMap.mem_range_self d b))
    (fun {x y} hx => by
      obtain ⟨a, ha⟩ := hx
      simp only [Set.mem_ofPred_eq, Subalgebra.coe_mul]
      exact ⟨a * (y : A), by
        simpa only [smul_eq_mul, ha] using
          h.isDGLeftModule.leibniz_of_map_eq_zero a (h.mem_cycles.mp y.property)⟩)

@[simp]
lemma mem_boundaries (h : IsDGAlgebra 𝒜 d) {z : h.cycles} :
    z ∈ h.boundaries ↔ (z : A) ∈ LinearMap.range d :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- The cycle represented by a differential is a boundary. -/
theorem map_mem_boundaries (h : IsDGAlgebra 𝒜 d) (a : A) :
    (⟨d a, h.map_mem_cycles a⟩ : h.cycles) ∈ h.boundaries :=
  h.mem_boundaries.mpr ⟨a, rfl⟩

/-- The **cohomology algebra** `H(A)` of a differential graded algebra: the cycles modulo the
underlying ideal of boundaries. -/
abbrev Cohomology (h : IsDGAlgebra 𝒜 d) := h.cycles ⧸ h.boundaries.asIdeal

/-- Under the inherited grading of the cycles, homogeneous projection agrees with homogeneous
projection in the ambient algebra. -/
@[simp]
theorem coe_decompose_cyclesDeg (h : IsDGAlgebra 𝒜 d) (p : ℤ) (z : h.cycles) :
    ((decompose h.cyclesDeg z p : h.cycles) : A) = GradedRing.proj 𝒜 p (z : A) := by
  simpa only [GradedRing.proj_apply, AlgHom.toLinearMap_apply, Subalgebra.coe_val] using
    DirectSum.map_decompose_restrict 𝒜 h.cyclesDeg h.cycles.val.toLinearMap
      (fun _ _ ↦ h.mem_cyclesDeg.mp) p z

/-- The boundary ideal is homogeneous in the inherited grading of the cycles. -/
theorem isHomogeneous_boundaries (h : IsDGAlgebra 𝒜 d) :
    h.boundaries.asIdeal.IsHomogeneous h.cyclesDeg := by
  intro p z hz
  rw [TwoSidedIdeal.mem_asIdeal, h.mem_boundaries] at hz ⊢
  rw [h.coe_decompose_cyclesDeg]
  simpa only [GradedRing.proj_apply] using h.isDGLeftModule.decompose_mem_range hz p

/-- The grading of the cohomology algebra: the degree-`p` piece consists of the classes of the
homogeneous cycles of degree `p`. -/
noncomputable abbrev cohomologyGrading (h : IsDGAlgebra 𝒜 d) (p : ℤ) :
    Submodule R h.Cohomology :=
  GradedAlgebra.quotientPiece h.cyclesDeg h.boundaries.asIdeal p

/-- A class has degree `p` exactly when it has a homogeneous cycle representative of degree `p`. -/
lemma mem_cohomologyGrading (h : IsDGAlgebra 𝒜 d) {p : ℤ} {x : h.Cohomology} :
    x ∈ h.cohomologyGrading p ↔
      ∃ z : h.cycles, (z : A) ∈ 𝒜 p ∧ Ideal.Quotient.mk h.boundaries.asIdeal z = x :=
  (GradedAlgebra.mem_quotientPiece_iff h.cyclesDeg h.boundaries.asIdeal).trans (by
    simp only [h.mem_cyclesDeg])

/-- A cohomology class vanishes exactly when the cycle representing it is a boundary: the kernel
of the quotient map onto the cohomology algebra is the ideal of boundaries. -/
theorem quotientMk_eq_zero_iff (h : IsDGAlgebra 𝒜 d) {z : h.cycles} :
    Ideal.Quotient.mk h.boundaries.asIdeal z = 0 ↔ z ∈ h.boundaries :=
  Ideal.Quotient.eq_zero_iff_mem.trans TwoSidedIdeal.mem_asIdeal

/-- Two cycles have the same cohomology class exactly when their difference is a boundary. -/
theorem quotientMk_eq_quotientMk_iff (h : IsDGAlgebra 𝒜 d) {z w : h.cycles} :
    Ideal.Quotient.mk h.boundaries.asIdeal z = Ideal.Quotient.mk h.boundaries.asIdeal w ↔
      (z : A) - w ∈ LinearMap.range d := by
  rw [Ideal.Quotient.eq, TwoSidedIdeal.mem_asIdeal, h.mem_boundaries, AddSubgroupClass.coe_sub]

/-- A scalar represents the class of `z` precisely when their difference is a boundary. -/
theorem algebraMap_eq_quotientMk_iff (h : IsDGAlgebra 𝒜 d) (r : R) (z : h.cycles) :
    algebraMap R h.Cohomology r = Ideal.Quotient.mk h.boundaries.asIdeal z ↔
      algebraMap R A r - (z : A) ∈ LinearMap.range d := by
  rw [← Ideal.Quotient.mk_algebraMap, h.quotientMk_eq_quotientMk_iff, Subalgebra.coe_algebraMap]

/-- The class of a differential vanishes in cohomology. -/
@[simp]
theorem quotientMk_map_eq_zero (h : IsDGAlgebra 𝒜 d) (a : A) :
    Ideal.Quotient.mk h.boundaries.asIdeal
        (⟨d a, h.map_mem_cycles a⟩ : h.cycles) = 0 :=
  h.quotientMk_eq_zero_iff.mpr (h.map_mem_boundaries a)

/-- **The cohomology of a differential graded algebra is a graded algebra.**  This is the generic
grading on a quotient by a homogeneous ideal. -/
noncomputable instance instGradedAlgebraCohomologyGrading (h : IsDGAlgebra 𝒜 d) :
    GradedAlgebra h.cohomologyGrading :=
  GradedAlgebra.gradedAlgebraQuotientPiece h.cyclesDeg h.boundaries.asIdeal
    h.isHomogeneous_boundaries

end IsDGAlgebra

section ZeroDifferential

variable (𝒜)

/-- With the zero differential every element is a cycle. -/
@[simp]
theorem cycles_isDGAlgebra_zero : (isDGAlgebra_zero 𝒜).cycles = ⊤ :=
  eq_top_iff.mpr fun _ _ => (isDGAlgebra_zero 𝒜).mem_cycles.mpr rfl

/-- With the zero differential the only boundary is zero. -/
@[simp]
theorem boundaries_isDGAlgebra_zero : (isDGAlgebra_zero 𝒜).boundaries = ⊥ :=
  TwoSidedIdeal.ext fun z => by
    rw [IsDGAlgebra.mem_boundaries, TwoSidedIdeal.mem_bot, LinearMap.range_zero,
      Submodule.mem_bot]
    exact ⟨fun hz => Subtype.ext (by simpa using hz), fun hz => by simp [hz]⟩

/-- **A graded algebra with zero differential is its own cohomology.**  Every element is a cycle by
`TauCeti.cycles_isDGAlgebra_zero` and the only boundary is zero, so passing to cohomology changes
nothing.  That this identification is one of *graded* algebras is
`TauCeti.map_algEquivCohomologyOfZero_eq_cohomologyGrading`. -/
noncomputable def algEquivCohomologyOfZero : A ≃ₐ[R] (isDGAlgebra_zero 𝒜).Cohomology :=
  (Subalgebra.topEquiv.symm.trans
      (Subalgebra.equivOfEq _ _ (cycles_isDGAlgebra_zero 𝒜).symm)).trans
    ((AlgEquiv.quotientBot R _).symm.trans
      (Ideal.quotientEquivAlgOfEq R (by
        rw [boundaries_isDGAlgebra_zero, TwoSidedIdeal.bot_asIdeal])))

@[simp]
theorem algEquivCohomologyOfZero_apply (a : A) :
    algEquivCohomologyOfZero 𝒜 a =
      Ideal.Quotient.mk (isDGAlgebra_zero 𝒜).boundaries.asIdeal
        ⟨a, (isDGAlgebra_zero 𝒜).mem_cycles.mpr rfl⟩ := by
  let z : (isDGAlgebra_zero 𝒜).cycles :=
    ⟨a, (isDGAlgebra_zero 𝒜).mem_cycles.mpr rfl⟩
  have htop : Subalgebra.topEquiv.symm a = (⟨a, trivial⟩ : (⊤ : Subalgebra R A)) := by
    apply Subtype.ext
    simpa only [Subalgebra.topEquiv_apply] using Subalgebra.topEquiv.apply_symm_apply a
  have hcycle :
      (Subalgebra.topEquiv.symm.trans
          (Subalgebra.equivOfEq _ _ (cycles_isDGAlgebra_zero 𝒜).symm)) a = z := by
    rw [AlgEquiv.trans_apply, htop, Subalgebra.equivOfEq_apply]
  have hbot :
      (AlgEquiv.quotientBot R (isDGAlgebra_zero 𝒜).cycles).symm z =
        Ideal.Quotient.mk ⊥ z :=
    RingEquiv.quotientBot_symm_mk z
  rw [algEquivCohomologyOfZero, AlgEquiv.trans_apply, hcycle, AlgEquiv.trans_apply,
    hbot, Ideal.quotientEquivAlgOfEq_mk]

/-- The identification of a graded algebra with zero differential with its own cohomology respects
the gradings: it carries the degree-`p` piece of `𝒜` onto the degree-`p` piece of the cohomology. -/
theorem map_algEquivCohomologyOfZero_eq_cohomologyGrading (p : ℤ) :
    (𝒜 p).map (algEquivCohomologyOfZero 𝒜).toLinearMap =
      (isDGAlgebra_zero 𝒜).cohomologyGrading p := by
  ext x
  rw [Submodule.mem_map, IsDGAlgebra.mem_cohomologyGrading]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, (isDGAlgebra_zero 𝒜).mem_cycles.mpr rfl⟩, ha, ?_⟩
    rw [AlgEquiv.toLinearMap_apply, algEquivCohomologyOfZero_apply]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z : A), hz, ?_⟩
    rw [AlgEquiv.toLinearMap_apply, algEquivCohomologyOfZero_apply]

end ZeroDifferential

section ChainMap

namespace IsDGAlgebra

variable {B : Type*} [Ring B] [Algebra R B] {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
  {dB : B →ₗ[R] B}

/-- An additive chain map `f : A →+ B` commuting with the differentials restricts to an additive
map `hA.cycles →+ hB.cycles`. -/
def cyclesMap (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB) (f : A →+ B)
    (hf : ∀ a, dB (f a) = f (d a)) : hA.cycles →+ hB.cycles :=
  (f.domRestrict hA.cycles).codRestrict hB.cycles fun z ↦ by
    rw [AddMonoidHom.domRestrict_apply, hB.mem_cycles, hf, hA.mem_cycles.mp z.property, map_zero]

/-- The underlying element of `hA.cyclesMap hB f hf z` is `f z.val`. -/
@[simp]
theorem coe_cyclesMap (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB) (f : A →+ B)
    (hf : ∀ a, dB (f a) = f (d a)) (z : hA.cycles) :
    (hA.cyclesMap hB f hf z : B) = f z.val :=
  (rfl)

/-- An additive chain map `f : A →+ B` commuting with the differentials descends to an additive
map `hA.Cohomology →+ hB.Cohomology`. -/
def cohomologyMap (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB) (f : A →+ B)
    (hf : ∀ a, dB (f a) = f (d a)) : hA.Cohomology →+ hB.Cohomology :=
  -- `Ideal.Quotient I` is definitionally `QuotientAddGroup.Quotient I.toAddSubgroup`, so
  -- `QuotientAddGroup.map` descends an additive map preserving boundaries to `Cohomology`.
  QuotientAddGroup.map hA.boundaries.asIdeal.toAddSubgroup hB.boundaries.asIdeal.toAddSubgroup
    (hA.cyclesMap hB f hf) fun z hz ↦ by
      obtain ⟨a, ha⟩ := hA.mem_boundaries.mp (TwoSidedIdeal.mem_asIdeal.mp hz)
      exact TwoSidedIdeal.mem_asIdeal.mpr
        (hB.mem_boundaries.mpr ⟨f a, by rw [hf, ha, coe_cyclesMap]⟩)

/-- On the cohomology class of a cycle `z`, `hA.cohomologyMap hB f hf` applies
`hA.cyclesMap hB f hf`. -/
@[simp]
theorem cohomologyMap_mk (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB) (f : A →+ B)
    (hf : ∀ a, dB (f a) = f (d a)) (z : hA.cycles) :
    hA.cohomologyMap hB f hf (Ideal.Quotient.mk hA.boundaries.asIdeal z) =
      Ideal.Quotient.mk hB.boundaries.asIdeal (hA.cyclesMap hB f hf z) :=
  -- `Ideal.Quotient.mk I z` is definitionally `QuotientAddGroup.mk z`.
  QuotientAddGroup.map_mk (N := hA.boundaries.asIdeal.toAddSubgroup)
    (M := hB.boundaries.asIdeal.toAddSubgroup) _ _ z

/-- `hA.cohomologyMap hB` depends only on the additive map, not the commutation proof. -/
theorem cohomologyMap_congr (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB) {f g : A →+ B}
    (hf : ∀ a, dB (f a) = f (d a)) (hg : ∀ a, dB (g a) = g (d a)) (hfg : f = g) :
    hA.cohomologyMap hB f hf = hA.cohomologyMap hB g hg := by
  subst hfg
  rfl

/-- Two additive chain maps induce the same map on cohomology if and only if they agree modulo
boundaries on every cycle. -/
theorem cohomologyMap_eq_iff (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB) {f g : A →+ B}
    (hf : ∀ a, dB (f a) = f (d a)) (hg : ∀ a, dB (g a) = g (d a)) :
    hA.cohomologyMap hB f hf = hA.cohomologyMap hB g hg ↔
      ∀ z ∈ hA.cycles, f z - g z ∈ LinearMap.range dB := by
  constructor
  · intro heq z hz
    have hmk : Ideal.Quotient.mk hB.boundaries.asIdeal (hA.cyclesMap hB f hf ⟨z, hz⟩) =
        Ideal.Quotient.mk hB.boundaries.asIdeal (hA.cyclesMap hB g hg ⟨z, hz⟩) := by
      simpa only [cohomologyMap_mk] using
        DFunLike.congr_fun heq (Ideal.Quotient.mk hA.boundaries.asIdeal ⟨z, hz⟩)
    rw [hB.quotientMk_eq_quotientMk_iff] at hmk
    simpa only [coe_cyclesMap] using hmk
  · intro hdiff
    refine Ideal.Quotient.addMonoidHom_ext fun z ↦ ?_
    rw [cohomologyMap_mk, cohomologyMap_mk, hB.quotientMk_eq_quotientMk_iff]
    simpa only [coe_cyclesMap] using hdiff z.val z.property

/-- **Chain homotopy invariance**: if `f - g = dB ∘ s + s ∘ d`, then `f` and `g` induce the same
map on cohomology. -/
theorem cohomologyMap_eq_of_homotopy (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB)
    {f g : A →+ B} (hf : ∀ a, dB (f a) = f (d a)) (hg : ∀ a, dB (g a) = g (d a))
    (s : A →+ B) (hs : ∀ a, f a - g a = dB (s a) + s (d a)) :
    hA.cohomologyMap hB f hf = hA.cohomologyMap hB g hg :=
  (hA.cohomologyMap_eq_iff hB hf hg).mpr fun z hz ↦
    ⟨s z, by rw [hs z, hA.mem_cycles.mp hz, map_zero, add_zero]⟩

/-- If `f` sends `𝒜 n` into `ℬ m`, then `hA.cohomologyMap hB f hf` sends `hA.cohomologyGrading n`
into `hB.cohomologyGrading m`. -/
theorem cohomologyMap_mem_cohomologyGrading (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB)
    (f : A →+ B) (hf : ∀ a, dB (f a) = f (d a)) {n m : ℤ} (hdeg : ∀ a ∈ 𝒜 n, f a ∈ ℬ m)
    {x : hA.Cohomology} (hx : x ∈ hA.cohomologyGrading n) :
    hA.cohomologyMap hB f hf x ∈ hB.cohomologyGrading m := by
  obtain ⟨z, hz, rfl⟩ := hA.mem_cohomologyGrading.mp hx
  exact hB.mem_cohomologyGrading.mpr
    ⟨hA.cyclesMap hB f hf z, hdeg z.val hz, (hA.cohomologyMap_mk hB _ _ z).symm⟩

/-- `hA.cohomologyMap hB` maps `0` to `0`. -/
@[simp]
theorem cohomologyMap_zero (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB) :
    hA.cohomologyMap hB 0 (fun _ ↦ by simp) = 0 :=
  Ideal.Quotient.addMonoidHom_ext fun z ↦ by
    simp only [hA.cohomologyMap_mk, _root_.zero_apply, ← map_zero (Ideal.Quotient.mk _)]
    refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
    simp only [coe_cyclesMap, _root_.zero_apply, ZeroMemClass.coe_zero]

/-- `hA.cohomologyMap hB` is additive in the chain map. -/
theorem cohomologyMap_add (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB) (f g : A →+ B)
    (hf : ∀ a, dB (f a) = f (d a)) (hg : ∀ a, dB (g a) = g (d a)) :
    hA.cohomologyMap hB (f + g) (fun a ↦ by simp [hf a, hg a]) =
      hA.cohomologyMap hB f hf + hA.cohomologyMap hB g hg :=
  Ideal.Quotient.addMonoidHom_ext fun z ↦ by
    simp only [hA.cohomologyMap_mk, _root_.add_apply, ← map_add]
    refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
    simp only [coe_cyclesMap, _root_.add_apply, Subalgebra.coe_add]

/-- `hA.cohomologyMap hB` respects negation of the chain map. -/
theorem cohomologyMap_neg (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB) (f : A →+ B)
    (hf : ∀ a, dB (f a) = f (d a)) :
    hA.cohomologyMap hB (-f) (fun a ↦ by simp [hf a]) = -hA.cohomologyMap hB f hf :=
  Ideal.Quotient.addMonoidHom_ext fun z ↦ by
    simp only [hA.cohomologyMap_mk, neg_apply, ← map_neg (Ideal.Quotient.mk _)]
    refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
    simp only [coe_cyclesMap, neg_apply, Subalgebra.coe_neg]

/-- `hA.cohomologyMap hB` respects subtraction of chain maps. -/
theorem cohomologyMap_sub (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB) (f g : A →+ B)
    (hf : ∀ a, dB (f a) = f (d a)) (hg : ∀ a, dB (g a) = g (d a)) :
    hA.cohomologyMap hB (f - g) (fun a ↦ by simp [hf a, hg a]) =
      hA.cohomologyMap hB f hf - hA.cohomologyMap hB g hg :=
  Ideal.Quotient.addMonoidHom_ext fun z ↦ by
    simp only [hA.cohomologyMap_mk, _root_.sub_apply, ← map_sub (Ideal.Quotient.mk _)]
    refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
    simp only [coe_cyclesMap, _root_.sub_apply, Subalgebra.coe_sub]

/-- `hA.cohomologyMap hB` respects finite sums of chain maps. -/
theorem cohomologyMap_sum (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB) {ι : Type*}
    (t : Finset ι) (f : ι → A →+ B) (hf : ∀ i a, dB (f i a) = f i (d a)) :
    hA.cohomologyMap hB (∑ i ∈ t, f i) (fun a ↦ by simp [hf]) =
      ∑ i ∈ t, hA.cohomologyMap hB (f i) (hf i) :=
  Ideal.Quotient.addMonoidHom_ext fun z ↦ by
    simp only [cohomologyMap_mk, FunLike.coe_sum, Finset.sum_apply, ← map_sum]
    refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
    simp only [coe_cyclesMap, AddSubmonoidClass.coe_finsetSum, FunLike.coe_sum, Finset.sum_apply]

/-- `hA.cohomologyMap hB` respects scalar multiplication by `c : R`. -/
theorem cohomologyMap_smul (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB) (c : R) (f : A →+ B)
    (hf : ∀ a, dB (f a) = f (d a)) :
    hA.cohomologyMap hB (c • f) (fun a ↦ by simp [map_smul, hf a]) =
      c • hA.cohomologyMap hB f hf :=
  Ideal.Quotient.addMonoidHom_ext fun z ↦ by
    simp only [hA.cohomologyMap_mk, AddMonoidHom.smul_apply, ← Ideal.Quotient.mk_smul]
    refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
    simp only [coe_cyclesMap, AddMonoidHom.smul_apply, SetLike.val_smul]

/-- `cohomologyMap` respects composition of additive chain maps. -/
theorem cohomologyMap_comp {C : Type*} [Ring C] [Algebra R C] {𝒞 : ℤ → Submodule R C}
    [GradedAlgebra 𝒞] {dC : C →ₗ[R] C} (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB)
    (hC : IsDGAlgebra 𝒞 dC) (f : B →+ C) (g : A →+ B)
    (hf : ∀ b, dC (f b) = f (dB b)) (hg : ∀ a, dB (g a) = g (d a)) :
    hA.cohomologyMap hC (f.comp g) (fun a ↦ by simp [hf, hg]) =
      (hB.cohomologyMap hC f hf).comp (hA.cohomologyMap hB g hg) :=
  Ideal.Quotient.addMonoidHom_ext fun z ↦ by
    simp only [cohomologyMap_mk, AddMonoidHom.comp_apply]
    refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
    simp only [coe_cyclesMap, AddMonoidHom.comp_apply]

/-- If `f 1 = 0`, then `hA.cohomologyMap hB f hf 1 = 0`. -/
theorem cohomologyMap_one (hA : IsDGAlgebra 𝒜 d) (hB : IsDGAlgebra ℬ dB) (f : A →+ B)
    (hf : ∀ a, dB (f a) = f (d a)) (h1 : f 1 = 0) : hA.cohomologyMap hB f hf 1 = 0 := by
  rw [← map_one (Ideal.Quotient.mk hA.boundaries.asIdeal), hA.cohomologyMap_mk,
    ← map_zero (Ideal.Quotient.mk hB.boundaries.asIdeal)]
  refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
  simp only [coe_cyclesMap, OneMemClass.coe_one, ZeroMemClass.coe_zero, h1]

/-- If `f` satisfies the product Leibniz rule on `A`, then `h.cohomologyMap h f hf` is a derivation
for the product on `h.Cohomology`. -/
theorem cohomologyMap_mul (h : IsDGAlgebra 𝒜 d) (f : A →+ A) (hf : ∀ a, d (f a) = f (d a))
    (hmul : ∀ a b : A, f (a * b) = f a * b + a * f b) (x y : h.Cohomology) :
    h.cohomologyMap h f hf (x * y) =
      h.cohomologyMap h f hf x * y + x * h.cohomologyMap h f hf y := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [← map_mul, h.cohomologyMap_mk, ← map_add]
  refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
  simp only [coe_cyclesMap, Subalgebra.coe_mul, Subalgebra.coe_add, hmul]

/-- `h.cohomologyMap h` maps the identity endomorphism to the identity. -/
@[simp]
theorem cohomologyMap_id (h : IsDGAlgebra 𝒜 d) :
    h.cohomologyMap h (AddMonoidHom.id A) (fun _ ↦ rfl) = AddMonoidHom.id _ :=
  Ideal.Quotient.addMonoidHom_ext fun z ↦ by
    simp only [h.cohomologyMap_mk, AddMonoidHom.id_apply]
    refine congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_)
    simp only [coe_cyclesMap, AddMonoidHom.id_apply]

/-- If `g` is the `n`-fold iterate of `f`, then `h.cohomologyMap h g hg` is the `n`-fold iterate
of `h.cohomologyMap h f hf`. -/
theorem cohomologyMap_iterate (h : IsDGAlgebra 𝒜 d) (f : A →+ A) (hf : ∀ a, d (f a) = f (d a))
    (n : ℕ) {g : A →+ A} (hg : ∀ a, d (g a) = g (d a)) (hfg : ⇑g = f^[n]) :
    ⇑(h.cohomologyMap h g hg) = (h.cohomologyMap h f hf)^[n] := by
  funext x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h₁ : Function.Semiconj (Ideal.Quotient.mk h.boundaries.asIdeal)
      (h.cyclesMap h f hf) (h.cohomologyMap h f hf) := fun z ↦ (h.cohomologyMap_mk h f hf z).symm
  have h₂ : Function.Semiconj (Subtype.val : h.cycles → A) (h.cyclesMap h f hf) f :=
    h.coe_cyclesMap h f hf
  rw [h.cohomologyMap_mk, ← h₁.iterate_right n z]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_cyclesMap, congrFun hfg z, h₂.iterate_right n z]

end IsDGAlgebra

end ChainMap

end TauCeti
