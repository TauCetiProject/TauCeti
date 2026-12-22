/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Cayley.Manifold
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Field
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.FixedLocus
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Analysis.Normed.Ring.Units

/-!
# The Banach manifolds of tame and compatible almost complex structures

Let `M` be a compact manifold with finite-dimensional model and `k` a natural number. The `C^k`
tangent endomorphism fields form a Banach algebra (`TauCeti.EndomorphismField.normedRing`), in which
the `C^k` almost complex structures are the square roots of `-1`. This file makes the `C^k` almost
complex structures tamed by a nondegenerate two-form `σ`, and those compatible with `σ`, into
analytic Banach manifolds. The Cayley coordinate `J ↦ (J₀ - J)(J₀ + J)⁻¹` relative to one structure
`J₀` of the space is a global chart, with values in an open subset of

* the variations of `J₀`, the fields `Y` with `Y J₀ + J₀ Y = 0`, in the tame case;
* the variations of `J₀` that are infinitesimally symplectic, `σ(Y v, w) + σ(v, Y w) = 0`, in the
  compatible case.

The manifold structures are those of the abstract result `TauCeti.IsCayleySlice` on square roots
of `-1` in a Banach algebra; `TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_tames` and
`TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_compatible` verify its hypotheses, for every
tame, respectively compatible, base structure `J₀`. So `TauCeti.IsCayleySlice.chartedSpace` and
`TauCeti.IsCayleySlice.isManifold` are the manifold structures,
`TauCeti.IsCayleySlice.contMDiff` says that the inclusion into the endomorphism fields is analytic,
`TauCeti.IsCayleySlice.contMDiff_iff` that a family of structures is smooth exactly when its family
of endomorphism fields is, and `TauCeti.IsCayleySlice.diffeomorph` that the smooth structure does
not depend on `J₀`. The image of the tangent space at `J` in the endomorphism fields is the space of
variations of `J` (`TauCeti.ContMDiffAlmostComplexStructure.range_mfderiv_tames`,
`TauCeti.ContMDiffAlmostComplexStructure.range_mfderiv_compatible`).

Prescribing the values of the structures on a set `S` cuts out the coordinates vanishing on `S`
(`TauCeti.IsCayleySlice.restrictFixedOn`), so the relative spaces are Banach manifolds as well. For
`S` a neighbourhood of a closed set this prescribes the germ of the structures along that set.

The base structures of the tame chart are the tame ones: compatibility of `J₀` is not needed.

## Main definitions

* `TauCeti.ContMDiffAlmostComplexStructure.topology`: the `Cⁿ` topology on `Cⁿ` almost complex
  structures.
* `TauCeti.ContMDiffAlmostComplexStructure.tangentSpace`: the variations of `J`, the endomorphism
  fields anticommuting with `J`.
* `TauCeti.ContMDiffAlmostComplexStructure.compatibleTangentSpace`: those which are moreover
  skew-adjoint for `σ`.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_isUnit_add`: the structures `J` with
  `J₀ + J` invertible form an analytic Banach manifold.
* `TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_tames`,
  `TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_compatible`: so do the tame and the
  compatible structures.
* `TauCeti.IsCayleySlice.restrictFixedOn`: so do those with prescribed values on a set.
* `TauCeti.ContMDiffAlmostComplexStructure.range_mfderiv_tames`,
  `TauCeti.ContMDiffAlmostComplexStructure.range_mfderiv_compatible`,
  `TauCeti.ContMDiffAlmostComplexStructure.range_mfderiv_restrictFixedOn`: the tangent spaces.
* `TauCeti.ContMDiffAlmostComplexStructure.mem_compatibleTangentSpace_iff_apply_add_apply_eq_zero`:
  for a `J` leaving `σ` invariant, the symmetry condition is equivalent to
  `σ(Y v, J w) + σ(J v, Y w) = 0`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.2
  (the Banach manifolds of almost complex structures of finite regularity and their tangent
  spaces).
-/

public section

noncomputable section

open Bundle Set Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.EndomorphismField

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞}

namespace ContMDiffAlmostComplexStructure

/-- The `Cⁿ` topology on `Cⁿ` almost complex structures: the topology
`TauCeti.ContMDiffAlmostComplexStructure.frameTopology` in the atlas trivializations of `End(TM)`,
induced from `TauCeti.EndomorphismField.topology`. -/
@[instance_reducible]
def topology : TopologicalSpace (ContMDiffAlmostComplexStructure I n M) :=
  frameTopology (n := n) (fun x : M ↦ trivializationAt (E →L[ℝ] E)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x)
    (fun x ↦ ⟨_, (trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x).open_baseSet⟩) fun _ ↦ subset_rfl

scoped[TauCeti.EndomorphismField] attribute [instance]
  TauCeti.ContMDiffAlmostComplexStructure.topology

/-- The endomorphism field is an embedding. -/
theorem isEmbedding_toEndomorphism :
    IsEmbedding
      (toEndomorphism : ContMDiffAlmostComplexStructure I n M → EndomorphismField I n M) := by
  have h := isEmbedding_toEndomorphism_frameTopology (n := n) (fun x : M ↦ trivializationAt
    (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x)
    (fun x ↦ ⟨_, (trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x).open_baseSet⟩) fun _ ↦ subset_rfl
  rwa [← EndomorphismField.topology_eq_frameTopology_trivializationAt] at h

/-- The topology of `TauCeti.ContMDiffAlmostComplexStructure.topology` is that of any covering frame
system. -/
theorem topology_eq_frameTopology [LocallyCompactSpace E] {ι : Type*}
    (e : ι → Trivialization (E →L[ℝ] E)
      (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i) :
    topology (I := I) (n := n) (M := M) =
      ContMDiffAlmostComplexStructure.frameTopology e U hU :=
  frameTopology_eq_of_covers _ _ _ (EndomorphismField.exists_mem_baseSet_trivializationAt I) e U hU
    hcover

/-- `J² = -1` in the ring of endomorphism fields. -/
@[simp]
theorem toEndomorphism_mul_toEndomorphism (J : ContMDiffAlmostComplexStructure I n M) :
    J.toEndomorphism * J.toEndomorphism = -1 :=
  ContMDiffSection.ext J.toEndomorphism_mul_self

/-- Every square root of `-1` in the ring of endomorphism fields is an almost complex structure. -/
theorem mem_range_toEndomorphism {s : EndomorphismField I n M} :
    s ∈ range (toEndomorphism : ContMDiffAlmostComplexStructure I n M → _) ↔ s * s = -1 := by
  refine ⟨?_, fun h ↦ ⟨⟨s, fun x ↦ ?_⟩, rfl⟩⟩
  · rintro ⟨J, rfl⟩
    exact J.toEndomorphism_mul_toEndomorphism
  · exact congrArg (fun s : EndomorphismField I n M ↦ s x) h

/-! ### The variations of an almost complex structure -/

/-- **The variations of an almost complex structure `J`**: the `Cⁿ` tangent endomorphism fields `Y`
with `Y J + J Y = 0`. Pointwise they lie in the tangent spaces
`TauCeti.AlmostComplexStructure.tangentSpace` (`mem_tangentSpace_iff_forall`), and they form the
tangent space at `J` of the manifolds of tame structures
(`TauCeti.ContMDiffAlmostComplexStructure.range_mfderiv_tames`). -/
def tangentSpace (J : ContMDiffAlmostComplexStructure I n M) :
    Submodule ℝ (EndomorphismField I n M) :=
  LinearMap.ker (LinearMap.mulRight ℝ J.toEndomorphism + LinearMap.mulLeft ℝ J.toEndomorphism)

/-- The variations of `J` are the endomorphism fields anticommuting with `J`. -/
theorem mem_tangentSpace {J : ContMDiffAlmostComplexStructure I n M} {Y : EndomorphismField I n M} :
    Y ∈ J.tangentSpace ↔ Y * J.toEndomorphism = -(J.toEndomorphism * Y) := by
  simp [tangentSpace, add_eq_zero_iff_eq_neg]

/-- The variations of `J` are the endomorphism fields whose values are tangent to the complex
structures of the tangent spaces. -/
theorem mem_tangentSpace_iff_forall {J : ContMDiffAlmostComplexStructure I n M}
    {Y : EndomorphismField I n M} :
    Y ∈ J.tangentSpace ↔ ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
      (J.almostComplexStructureAt x).tangentSpace := by
  simp only [mem_tangentSpace, AlmostComplexStructure.mem_tangentSpace_iff_apply,
    almostComplexStructureAt_apply, ContinuousLinearMap.coe_coe]
  refine ⟨fun h x v ↦ ?_, fun h ↦ ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext (h x)⟩
  exact DFunLike.congr_fun (congrArg (fun s : EndomorphismField I n M ↦ s x) h) v

/-- The variations of `J` are stable under composition with `J`. -/
theorem mul_mem_tangentSpace {J : ContMDiffAlmostComplexStructure I n M}
    {Y : EndomorphismField I n M} (hY : Y ∈ J.tangentSpace) :
    J.toEndomorphism * Y ∈ J.tangentSpace := by
  rw [mem_tangentSpace] at hY ⊢
  rw [mul_assoc, hY, mul_neg]

/-- The variations of `J` form a closed subspace. -/
theorem isClosed_tangentSpace (J : ContMDiffAlmostComplexStructure I n M) :
    IsClosed (J.tangentSpace : Set (EndomorphismField I n M)) := by
  have h := isClosed_setOf_forall_mem_tangentSpace_contMDiffSection_frameTopology (m := n)
    _ _ (fun _ ↦ subset_rfl) J (EndomorphismField.exists_mem_baseSet_trivializationAt I)
  rw [← EndomorphismField.topology_eq_frameTopology_trivializationAt] at h
  convert h using 1
  exact Set.ext fun _ ↦ mem_tangentSpace_iff_forall

section Form

variable {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

/-- **The variations of `J` among compatible structures**: the `Cⁿ` tangent endomorphism fields
`Y` with `Y J + J Y = 0` and `σ(Y v, w) + σ(v, Y w) = 0`, the field version of
`TauCeti.SymplecticForm.compatibleTangentSpace`. They form the tangent space at `J` of the manifolds
of compatible structures (`TauCeti.ContMDiffAlmostComplexStructure.range_mfderiv_compatible`). -/
def compatibleTangentSpace (J : ContMDiffAlmostComplexStructure I n M) :
    Submodule ℝ (EndomorphismField I n M) where
  carrier := {Y | ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
    (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x)}
  add_mem' hY hZ x := Submodule.add_mem _ (hY x) (hZ x)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hY x := Submodule.smul_mem _ c (hY x)

/-- The compatible variations of `J` are the fields whose values lie in the compatible tangent
spaces of the complex structures of the tangent spaces. -/
theorem mem_compatibleTangentSpace {J : ContMDiffAlmostComplexStructure I n M}
    {Y : EndomorphismField I n M} :
    Y ∈ compatibleTangentSpace hσ J ↔ ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
      (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x) := Iff.rfl

/-- A variation among compatible structures is a variation. -/
theorem compatibleTangentSpace_le (J : ContMDiffAlmostComplexStructure I n M) :
    compatibleTangentSpace hσ J ≤ J.tangentSpace := fun _ hY ↦
  mem_tangentSpace_iff_forall.2 fun x ↦
    SymplecticForm.compatibleTangentSpace_le_tangentSpace (mem_compatibleTangentSpace hσ |>.1 hY x)

/-- **The symmetry condition in terms of `J`.** For a `J` leaving `σ` invariant,
in particular for a compatible `J`, a variation `Y` of `J` is a variation among compatible
structures exactly when `σ(Y v, J w) + σ(J v, Y w) = 0`. -/
theorem mem_compatibleTangentSpace_iff_apply_add_apply_eq_zero
    {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Invariant (J.almostComplexStructureAt x))
    {Y : EndomorphismField I n M} :
    Y ∈ compatibleTangentSpace hσ J ↔ Y ∈ J.tangentSpace ∧ ∀ x (v w : TangentSpace I x),
      hσ.symplecticFormAt x (Y x v) (J x w) + hσ.symplecticFormAt x (J x v) (Y x w) = 0 := by
  rw [mem_compatibleTangentSpace, mem_tangentSpace_iff_forall, ← forall_and]
  refine forall_congr' fun x ↦ ?_
  rw [← and_iff_right_of_imp fun h ↦ SymplecticForm.compatibleTangentSpace_le_tangentSpace h]
  refine and_congr_right fun hY ↦ ?_
  rw [SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint hY]
  simp only [LinearMap.IsSelfAdjoint, LinearMap.IsAdjointPair,
    SymplecticForm.associatedBilinForm_apply]
  refine forall₂_congr fun v w ↦ ?_
  -- By invariance `σ(J v, Y w) = -σ(v, J Y w)`.
  have h := (hJ x).apply_apply_eq_neg v (Y x w)
  simp only [almostComplexStructureAt_toLinearMap, ContinuousLinearMap.coe_coe] at h ⊢
  rw [h, add_neg_eq_zero]

/-- For a `J` leaving `σ` invariant, the variations among compatible structures are
stable under composition with `J`. -/
theorem mul_mem_compatibleTangentSpace {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Invariant (J.almostComplexStructureAt x))
    {Y : EndomorphismField I n M} (hY : Y ∈ compatibleTangentSpace hσ J) :
    J.toEndomorphism * Y ∈ compatibleTangentSpace hσ J := by
  rw [mem_compatibleTangentSpace] at hY ⊢
  intro x
  have hmul : ((J.toEndomorphism * Y) x : Module.End ℝ (TangentSpace I x)) =
      (J.almostComplexStructureAt x).toLinearMap * (Y x : Module.End ℝ (TangentSpace I x)) := by
    rw [almostComplexStructureAt_toLinearMap, EndomorphismField.mul_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.toLinearMap_comp, Module.End.mul_eq_comp]
  obtain ⟨hT, hS⟩ := (hJ x).mul_mem_tangentSpace_and_isSelfAdjoint (hY x)
  rw [hmul]
  exact (SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint hT).2 hS

end Form

/-- The variations of `J` among compatible structures form a closed subspace. -/
theorem isClosed_compatibleTangentSpace {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (J : ContMDiffAlmostComplexStructure I n M) :
    IsClosed (compatibleTangentSpace hσ J : Set (EndomorphismField I n M)) := by
  have h := hσ.isClosed_setOf_forall_mem_compatibleTangentSpace_contMDiffSection_frameTopology
    (fun x : M ↦ trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x) _ (fun _ ↦ subset_rfl) (m := n) J
    (EndomorphismField.exists_mem_baseSet_trivializationAt I)
  rwa [← EndomorphismField.topology_eq_frameTopology_trivializationAt] at h

variable [FiniteDimensional ℝ E] [CompactSpace M]

/-- **Tameness is open** in the `Cⁿ` topology on a compact manifold. -/
theorem isOpen_setOf_tames {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) :
    IsOpen {J : ContMDiffAlmostComplexStructure I n M |
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} := by
  have h := hσ.isOpen_setOf_tames_frameTopology
    (fun x : M ↦ trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x) _ (fun _ ↦ subset_rfl) (n := n)
    (EndomorphismField.exists_mem_baseSet_trivializationAt I)
  rwa [← topology_eq_frameTopology _ _ _
    (EndomorphismField.exists_mem_baseSet_trivializationAt I)] at h

variable {k : ℕ} {J₀ : ContMDiffAlmostComplexStructure I (k : ℕ∞) M}

/-! ### The manifold structures -/

/-- **An open set of `C^k` almost complex structures `J` with `J₀ + J` invertible is a Banach
manifold**: it is a Cayley slice at its member `J₀`, modelled on the variations of `J₀`. -/
theorem isCayleySlice_of_isOpen {Q : ContMDiffAlmostComplexStructure I k M → Prop}
    (hQ : IsOpen {J | Q J}) (h₀ : Q J₀)
    (hunit : ∀ J, Q J → IsUnit (J₀.toEndomorphism + J.toEndomorphism)) :
    IsCayleySlice J₀.toEndomorphism J₀.tangentSpace
      fun J : {J : ContMDiffAlmostComplexStructure I k M // Q J} ↦ J.val.toEndomorphism where
  isEmbedding := isEmbedding_toEndomorphism.comp .subtypeVal
  isClosed := J₀.isClosed_tangentSpace
  base_mem := ⟨⟨J₀, h₀⟩, rfl⟩
  mul_self J := J.val.toEndomorphism_mul_toEndomorphism
  isUnit_add J := hunit J J.property
  mul_eq_neg_mul := mem_tangentSpace.1
  cayleyCoord_mem J := mem_tangentSpace.2 <| TauCeti.cayleyCoord_mul_eq_neg_mul
    J₀.toEndomorphism_mul_toEndomorphism J.val.toEndomorphism_mul_toEndomorphism
  exists_isOpen := by
    obtain ⟨O, hO, hOQ⟩ := isEmbedding_toEndomorphism.isOpen_iff.1 hQ
    refine ⟨O, hO, ?_, fun s hs hss _ _ ↦ ?_⟩
    · rintro _ ⟨J, rfl⟩
      exact (Set.ext_iff.1 hOQ J.val).2 J.property
    · obtain ⟨J, rfl⟩ := mem_range_toEndomorphism.2 hss
      exact ⟨⟨J, (Set.ext_iff.1 hOQ J).1 hs⟩, rfl⟩

variable (J₀) in
/-- **The domain of the Cayley chart of `J₀` is a Banach manifold** modelled on the variations of
`J₀`. -/
theorem isCayleySlice_isUnit_add :
    IsCayleySlice J₀.toEndomorphism J₀.tangentSpace
      fun J : {J : ContMDiffAlmostComplexStructure I k M //
        ∀ x, IsUnit (J₀.toEndomorphism x + J.toEndomorphism x)} ↦ J.val.toEndomorphism := by
  refine isCayleySlice_of_isOpen ?_
    ((EndomorphismField.isUnit_iff (s := J₀.toEndomorphism + J₀.toEndomorphism)).1 ?_)
    fun J hJ ↦ EndomorphismField.isUnit_iff.2 hJ
  · have hcont : Continuous fun J : ContMDiffAlmostComplexStructure I (k : ℕ∞) M ↦
        J₀.toEndomorphism + J.toEndomorphism :=
      continuous_const.add isEmbedding_toEndomorphism.continuous
    convert (Units.isOpen (R := EndomorphismField I (k : ℕ∞) M)).preimage hcont using 1
    exact Set.ext fun J ↦
      (EndomorphismField.isUnit_iff (s := J₀.toEndomorphism + J.toEndomorphism)).symm
  · have hJ₀ := J₀.toEndomorphism_mul_toEndomorphism
    rw [← two_mul]
    exact (IsUnit.ofNat_of_algebra (K := ℝ) two_ne_zero.isUnit).mul
      ⟨⟨J₀.toEndomorphism, -J₀.toEndomorphism, by rw [mul_neg, hJ₀, _root_.neg_neg],
        by rw [neg_mul, hJ₀, _root_.neg_neg]⟩, rfl⟩

section Form

variable {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

/-- **The `C^k` almost complex structures tamed by `σ` form a Banach manifold**, with global Cayley
chart at any tame `J₀`, modelled on the variations of `J₀`. -/
theorem isCayleySlice_tames
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x)) :
    IsCayleySlice J₀.toEndomorphism J₀.tangentSpace
      fun J : {J : ContMDiffAlmostComplexStructure I k M //
        ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} ↦
          J.val.toEndomorphism :=
  isCayleySlice_of_isOpen (isOpen_setOf_tames hσ) h₀ fun _ hJ ↦
    EndomorphismField.isUnit_iff.2 fun x ↦ isUnit_add_of_tames hσ (h₀ x) (hJ x)

omit [CompactSpace M] in
/-- **Compatibility is linear in the Cayley chart.** For `J₀` compatible with `σ` and `J` tamed by
`σ`, the structure `J` is compatible with `σ` exactly when its Cayley coordinate relative to `J₀`
is a variation of `J₀` among compatible structures. -/
theorem cayleyCoord_mem_compatibleTangentSpace_iff {J : ContMDiffAlmostComplexStructure I n M}
    {J₀ : ContMDiffAlmostComplexStructure I n M}
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (hJ : ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)) :
    TauCeti.cayleyCoord J₀.toEndomorphism J.toEndomorphism ∈ compatibleTangentSpace hσ J₀ ↔
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x) := by
  rw [mem_compatibleTangentSpace]
  refine forall_congr' fun x ↦ ?_
  have hu : IsUnit (J₀.toEndomorphism + J.toEndomorphism) :=
    EndomorphismField.isUnit_iff.2 fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (hJ x)
  have hanti : (J₀.almostComplexStructureAt x).cayley (J.almostComplexStructureAt x) ∈
      (J₀.almostComplexStructureAt x).tangentSpace := by
    rw [cayley_almostComplexStructureAt, ← EndomorphismField.cayleyCoord_apply hu]
    exact mem_tangentSpace_iff_forall.1 (mem_tangentSpace.2 <| TauCeti.cayleyCoord_mul_eq_neg_mul
      J₀.toEndomorphism_mul_toEndomorphism J.toEndomorphism_mul_toEndomorphism) x
  rw [EndomorphismField.cayleyCoord_apply hu, ← cayley_almostComplexStructureAt,
    SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint hanti,
    (h₀ x).isSelfAdjoint_cayley_iff (hJ x), SymplecticForm.compatible_iff]
  exact (and_iff_left (hJ x)).symm

/-- **The `C^k` almost complex structures compatible with `σ` form a Banach manifold**, with global
Cayley chart at any compatible `J₀`, modelled on the variations of `J₀` among compatible
structures. -/
theorem isCayleySlice_compatible
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x)) :
    IsCayleySlice J₀.toEndomorphism (compatibleTangentSpace hσ J₀)
      fun J : {J : ContMDiffAlmostComplexStructure I k M //
        ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} ↦
          J.val.toEndomorphism := by
  have h := (isCayleySlice_tames hσ fun x ↦ (h₀ x).tames).restrict
    (isClosed_compatibleTangentSpace hσ J₀)
    (ι' := fun J : {J : ContMDiffAlmostComplexStructure I k M //
        ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} ↦
          J.val.toEndomorphism) (isEmbedding_toEndomorphism.comp .subtypeVal) ?_
  · rwa [inf_eq_right.2 (compatibleTangentSpace_le hσ J₀)] at h
  · ext a
    constructor
    · rintro ⟨J, rfl⟩
      exact ⟨⟨⟨J, fun x ↦ (J.property x).tames⟩, rfl⟩,
        (cayleyCoord_mem_compatibleTangentSpace_iff hσ h₀ fun x ↦ (J.property x).tames).2
          J.property⟩
    · rintro ⟨⟨J, rfl⟩, hJ⟩
      exact ⟨⟨J, (cayleyCoord_mem_compatibleTangentSpace_iff hσ h₀ J.property).1 hJ⟩, rfl⟩

end Form

/-- **Structures with prescribed values on `S`.** If the `C^k` structures satisfying `Q` form a
Banach manifold with Cayley chart at `J₀`, so do those equal to `J₀` on `S`; the model is cut down
to the variations vanishing on `S`. -/
theorem _root_.TauCeti.IsCayleySlice.restrictFixedOn
    {Q : ContMDiffAlmostComplexStructure I k M → Prop}
    {W : Submodule ℝ (EndomorphismField I k M)}
    (h : IsCayleySlice J₀.toEndomorphism W fun J : {J // Q J} ↦ J.val.toEndomorphism)
    (S : Set M) :
    IsCayleySlice J₀.toEndomorphism (W ⊓ ContMDiffSection.vanishingOn I (E →L[ℝ] E) (k : ℕ∞)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S)
      fun J : {J // Q J ∧ J ∈ fixedOn J₀ S} ↦ J.val.toEndomorphism := by
  have hiff (J : {J // Q J}) : TauCeti.cayleyCoord J₀.toEndomorphism J.val.toEndomorphism ∈
      ContMDiffSection.vanishingOn I (E →L[ℝ] E) (k : ℕ∞)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S ↔ J.val ∈ fixedOn J₀ S := by
    have hu := h.isUnit_add J
    simp only [ContMDiffSection.mem_vanishingOn, mem_fixedOn]
    refine forall₂_congr fun x _ ↦ ?_
    rw [EndomorphismField.cayleyCoord_apply hu]
    exact cayleyCoord_eq_zero_iff (EndomorphismField.isUnit_iff.1 hu x)
  refine h.restrict (EndomorphismField.isClosed_vanishingOn S)
    (isEmbedding_toEndomorphism.comp .subtypeVal) ?_
  ext a
  constructor
  · rintro ⟨J, rfl⟩
    exact ⟨⟨⟨J, J.property.1⟩, rfl⟩, (hiff ⟨J, J.property.1⟩).2 J.property.2⟩
  · rintro ⟨⟨J, rfl⟩, hJ⟩
    exact ⟨⟨J, J.property, (hiff J).1 hJ⟩, rfl⟩

/-! ### The tangent spaces -/

section Tangent

variable {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

/-- **The tangent spaces of the manifold of tame structures**: in the endomorphism fields, the
tangent space at `J` is the space of variations of `J`. -/
theorem range_mfderiv_tames
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    (J : {J : ContMDiffAlmostComplexStructure I k M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) :
    ((isCayleySlice_tames hσ h₀).mfderiv J).range = J.val.tangentSpace :=
  (isCayleySlice_tames hσ h₀).range_mfderiv (isCayleySlice_tames hσ J.property)
    fun _ ↦ mul_mem_tangentSpace

/-- **The tangent spaces of the manifold of compatible structures**: in the endomorphism fields,
the tangent space at `J` is the space of variations of `J` among compatible structures. -/
theorem range_mfderiv_compatible
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (J : {J : ContMDiffAlmostComplexStructure I k M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)}) :
    ((isCayleySlice_compatible hσ h₀).mfderiv J).range = compatibleTangentSpace hσ J.val :=
  (isCayleySlice_compatible hσ h₀).range_mfderiv (isCayleySlice_compatible hσ J.property)
    fun _ ↦ mul_mem_compatibleTangentSpace hσ fun x ↦ (J.property x).invariant

/-- **The tangent spaces with prescribed values on `S`**: the variations `Y ∈ W₁` of `J` that
vanish on `S`, where `W₁` is the tangent space at `J` without the prescription. -/
theorem range_mfderiv_restrictFixedOn {Q : ContMDiffAlmostComplexStructure I k M → Prop}
    {W W₁ : Submodule ℝ (EndomorphismField I k M)}
    (h : IsCayleySlice J₀.toEndomorphism W fun J : {J // Q J} ↦ J.val.toEndomorphism)
    {S : Set M} (J : {J // Q J ∧ J ∈ fixedOn J₀ S})
    (h₁ : IsCayleySlice J.val.toEndomorphism W₁ fun J : {J // Q J} ↦ J.val.toEndomorphism)
    (hW₁ : ∀ Y ∈ W₁, J.val.toEndomorphism * Y ∈ W₁) :
    ((h.restrictFixedOn S).mfderiv J).range =
      W₁ ⊓ ContMDiffSection.vanishingOn I (E →L[ℝ] E) (k : ℕ∞)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S := by
  have h₂ := h₁.restrictFixedOn S
  rw [fixedOn_eq_of_mem J.property.2] at h₂
  refine (h.restrictFixedOn S).range_mfderiv h₂ fun Y hY ↦ ⟨hW₁ Y hY.1, ?_⟩
  refine ContMDiffSection.mem_vanishingOn.2 fun x hx ↦ ?_
  rw [EndomorphismField.mul_apply, ContMDiffSection.mem_vanishingOn.1 hY.2 x hx, mul_zero]

end Tangent

end ContMDiffAlmostComplexStructure

end TauCeti
