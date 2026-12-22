/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.CayleyManifold
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.EndomorphismField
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
variations of `J` (`TauCeti.ContMDiffAlmostComplexStructure.range_derivAt_tames`,
`TauCeti.ContMDiffAlmostComplexStructure.range_derivAt_compatible`).

Prescribing the values of the structures on a set `S` cuts out the coordinates vanishing on `S`
(`TauCeti.IsCayleySlice.restrictFixedOn`), so the relative spaces are Banach manifolds as well. For
`S` a neighbourhood of a closed set this prescribes the germ of the structures along that set.

The base structures of the tame chart are the tame ones: compatibility of `J₀` is not needed.

## Main definitions

* `TauCeti.ContMDiffAlmostComplexStructure.topology`: the `Cⁿ` topology on `Cⁿ` almost complex
  structures.
* `TauCeti.ContMDiffAlmostComplexStructure.variations`: the endomorphism fields anticommuting
  with `J`.
* `TauCeti.ContMDiffAlmostComplexStructure.compatibleVariations`: those which are moreover
  skew-adjoint for `σ`.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_isUnit_add`: the structures `J` with
  `J₀ + J` invertible form an analytic Banach manifold.
* `TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_tames`,
  `TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_compatible`: so do the tame and the
  compatible structures.
* `TauCeti.IsCayleySlice.restrictFixedOn`: so do those with prescribed values on a set.
* `TauCeti.ContMDiffAlmostComplexStructure.range_derivAt_tames`,
  `TauCeti.ContMDiffAlmostComplexStructure.range_derivAt_compatible`,
  `TauCeti.ContMDiffAlmostComplexStructure.range_derivAt_restrictFixedOn`: the tangent spaces.
* `TauCeti.ContMDiffAlmostComplexStructure.mem_compatibleVariations_iff_apply_add_apply_eq_zero`:
  for a `J` leaving `σ` invariant, the symmetry condition is equivalent to
  `σ(Y v, J w) + σ(J v, Y w) = 0`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.2 and
  Appendix B (the Banach manifolds of almost complex structures of finite regularity and their
  charts).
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

/-- The `Cⁿ` topology on `Cⁿ` almost complex structures, induced from that of the tangent
endomorphism fields. -/
@[instance_reducible]
def topology : TopologicalSpace (ContMDiffAlmostComplexStructure I n M) :=
  .induced toEndomorphism EndomorphismField.topology

scoped[TauCeti.EndomorphismField] attribute [instance]
  TauCeti.ContMDiffAlmostComplexStructure.topology

/-- The endomorphism field is an embedding. -/
theorem isEmbedding_toEndomorphism :
    IsEmbedding
      (toEndomorphism : ContMDiffAlmostComplexStructure I n M → EndomorphismField I n M) :=
  ⟨.induced _, toEndomorphism_injective⟩

/-- The topology of `TauCeti.ContMDiffAlmostComplexStructure.topology` is that of any covering frame
system. -/
theorem topology_eq_frameTopology [LocallyCompactSpace E] {ι : Type*}
    (e : ι → Trivialization (E →L[ℝ] E)
      (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
    [∀ i, MemTrivializationAtlas (e i)]
    (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i) :
    topology (I := I) (n := n) (M := M) =
      ContMDiffAlmostComplexStructure.frameTopology e U hU := by
  rw [topology, EndomorphismField.topology_eq_frameTopology e U hU hcover]
  let _ := ContMDiffSection.frameTopology (I := I) (n := n) e U hU
  let _ := ContMDiffAlmostComplexStructure.frameTopology (n := n) e U hU
  exact (isEmbedding_toEndomorphism_frameTopology e U hU).eq_induced.symm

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

private theorem frame_cover (y : M) :
    ∃ x : M, y ∈ (⟨(trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x).baseSet,
      (trivializationAt (E →L[ℝ] E) _ x).open_baseSet⟩ : Opens M) :=
  ⟨y, Opens.mem_mk.mpr (FiberBundle.mem_baseSet_trivializationAt' y)⟩

/-! ### The variations of an almost complex structure -/

/-- **The variations of an almost complex structure `J`**: the `Cⁿ` tangent endomorphism fields `Y`
with `Y J + J Y = 0`. -/
def variations (J : ContMDiffAlmostComplexStructure I n M) :
    Submodule ℝ (EndomorphismField I n M) :=
  LinearMap.ker (LinearMap.mulRight ℝ J.toEndomorphism + LinearMap.mulLeft ℝ J.toEndomorphism)

/-- The variations of `J` are the endomorphism fields anticommuting with `J`. -/
theorem mem_variations {J : ContMDiffAlmostComplexStructure I n M} {Y : EndomorphismField I n M} :
    Y ∈ J.variations ↔ Y * J.toEndomorphism = -(J.toEndomorphism * Y) := by
  simp [variations, add_eq_zero_iff_eq_neg]

/-- The variations of `J` are the endomorphism fields whose values are tangent to the complex
structures of the tangent spaces. -/
theorem mem_variations_iff_forall {J : ContMDiffAlmostComplexStructure I n M}
    {Y : EndomorphismField I n M} :
    Y ∈ J.variations ↔ ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
      (J.almostComplexStructureAt x).tangentSpace := by
  simp only [mem_variations, AlmostComplexStructure.mem_tangentSpace_iff_apply,
    almostComplexStructureAt_apply, ContinuousLinearMap.coe_coe]
  refine ⟨fun h x v ↦ ?_, fun h ↦ ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext (h x)⟩
  exact DFunLike.congr_fun (congrArg (fun s : EndomorphismField I n M ↦ s x) h) v

/-- The variations of `J` are stable under composition with `J`. -/
theorem mul_mem_variations {J : ContMDiffAlmostComplexStructure I n M}
    {Y : EndomorphismField I n M} (hY : Y ∈ J.variations) :
    J.toEndomorphism * Y ∈ J.variations := by
  rw [mem_variations] at hY ⊢
  rw [mul_assoc, hY, mul_neg]

/-- The variations of `J` form a closed subspace. -/
theorem isClosed_variations (J : ContMDiffAlmostComplexStructure I n M) :
    IsClosed (J.variations : Set (EndomorphismField I n M)) := by
  have h := isClosed_setOf_forall_mem_tangentSpace_contMDiffSection_frameTopology (m := n)
    _ _ (fun _ ↦ subset_rfl) J frame_cover
  rw [← EndomorphismField.topology_eq_frameTopology_trivializationAt] at h
  convert h using 1
  exact Set.ext fun _ ↦ mem_variations_iff_forall

section Form

variable {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

/-- **The variations of `J` among compatible structures**: the `Cⁿ` tangent endomorphism fields
`Y` with `Y J + J Y = 0` and `σ(Y v, w) + σ(v, Y w) = 0`. -/
def compatibleVariations (J : ContMDiffAlmostComplexStructure I n M) :
    Submodule ℝ (EndomorphismField I n M) where
  carrier := {Y | ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
    (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x)}
  add_mem' hY hZ x := Submodule.add_mem _ (hY x) (hZ x)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hY x := Submodule.smul_mem _ c (hY x)

/-- The compatible variations of `J` are the fields whose values lie in the compatible tangent
spaces of the complex structures of the tangent spaces. -/
theorem mem_compatibleVariations {J : ContMDiffAlmostComplexStructure I n M}
    {Y : EndomorphismField I n M} :
    Y ∈ compatibleVariations hσ J ↔ ∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
      (hσ.symplecticFormAt x).compatibleTangentSpace (J.almostComplexStructureAt x) := Iff.rfl

/-- A variation among compatible structures is a variation. -/
theorem compatibleVariations_le (J : ContMDiffAlmostComplexStructure I n M) :
    compatibleVariations hσ J ≤ J.variations := fun Y hY ↦ by
  rw [mem_variations_iff_forall]
  intro x
  rw [AlmostComplexStructure.mem_tangentSpace_iff_apply]
  exact (SymplecticForm.mem_compatibleTangentSpace.1 (hY x)).1

/-- **The symmetry condition in terms of `J`.** For a `J` leaving `σ` invariant,
in particular for a compatible `J`, a variation `Y` of `J` is a variation among compatible
structures exactly when `σ(Y v, J w) + σ(J v, Y w) = 0`. -/
theorem mem_compatibleVariations_iff_apply_add_apply_eq_zero
    {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Invariant (J.almostComplexStructureAt x))
    {Y : EndomorphismField I n M} :
    Y ∈ compatibleVariations hσ J ↔ Y ∈ J.variations ∧ ∀ x (v w : TangentSpace I x),
      hσ.symplecticFormAt x (Y x v) (J x w) + hσ.symplecticFormAt x (J x v) (Y x w) = 0 := by
  rw [mem_compatibleVariations, mem_variations_iff_forall, ← forall_and]
  refine forall_congr' fun x ↦ ?_
  rw [AlmostComplexStructure.mem_tangentSpace_iff_apply, SymplecticForm.mem_compatibleTangentSpace]
  refine and_congr_right fun hY ↦ ?_
  -- By invariance `σ(J v, Y w) = -σ(v, J Y w) = σ(v, Y J w)`, and every vector is some `J w`.
  have key (v w : TangentSpace I x) :
      hσ.symplecticFormAt x (J x v) (Y x w) = hσ.symplecticFormAt x v (Y x (J x w)) := by
    have h1 := (hJ x).apply_apply_eq_neg v (Y x w)
    have h2 := hY w
    simp only [almostComplexStructureAt_apply, ContinuousLinearMap.coe_coe] at h1 h2
    exact h1.trans ((map_neg _ _).symm.trans (congrArg _ h2.symm))
  refine forall_congr' fun v ↦ ⟨fun h w ↦ ?_, fun h w ↦ ?_⟩
  · rw [key]
    exact h (J x w)
  · obtain ⟨w, rfl⟩ := J.surjective x w
    have := h w
    rwa [key] at this

/-- For a `J` leaving `σ` invariant, the variations among compatible structures are
stable under composition with `J`. -/
theorem mul_mem_compatibleVariations {J : ContMDiffAlmostComplexStructure I n M}
    (hJ : ∀ x, (hσ.symplecticFormAt x).Invariant (J.almostComplexStructureAt x))
    {Y : EndomorphismField I n M} (hY : Y ∈ compatibleVariations hσ J) :
    J.toEndomorphism * Y ∈ compatibleVariations hσ J := by
  intro x
  have hmul : ((J.toEndomorphism * Y) x : Module.End ℝ (TangentSpace I x)) =
      (J.almostComplexStructureAt x).toLinearMap * (Y x : Module.End ℝ (TangentSpace I x)) := by
    rw [almostComplexStructureAt_toLinearMap]
    rfl
  obtain ⟨hT, hS⟩ := (hJ x).mul_mem_tangentSpace_and_isSelfAdjoint (hY x)
  rw [hmul]
  exact (SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint hT).2 hS

end Form

/-- The sum of two almost complex structures is a unit of the algebra of endomorphism fields
exactly when it is invertible at every point. -/
theorem isUnit_toEndomorphism_add_iff [CompleteSpace E]
    {J₀ J : ContMDiffAlmostComplexStructure I n M} :
    IsUnit (J₀.toEndomorphism + J.toEndomorphism) ↔
      ∀ x, IsUnit (J₀.toEndomorphism x + J.toEndomorphism x) :=
  EndomorphismField.isUnit_iff

/-- The endomorphism fields vanishing on a set form a closed subspace. -/
theorem isClosed_vanishingOn (S : Set M) :
    IsClosed (ContMDiffSection.vanishingOn I (E →L[ℝ] E) n
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S : Set (EndomorphismField I n M)) := by
  have h := ContMDiffSection.isClosed_vanishingOn (I := I) (n := n)
    (fun x : M ↦ trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x) _
    (fun _ ↦ subset_rfl) frame_cover S
  rwa [← EndomorphismField.topology_eq_frameTopology_trivializationAt] at h

/-- The variations of `J` among compatible structures form a closed subspace. -/
theorem isClosed_compatibleVariations {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (J : ContMDiffAlmostComplexStructure I n M) :
    IsClosed (compatibleVariations hσ J : Set (EndomorphismField I n M)) := by
  have h := hσ.isClosed_setOf_forall_mem_compatibleTangentSpace_contMDiffSection_frameTopology
    (fun x : M ↦ trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x) _ (fun _ ↦ subset_rfl) (m := n) J
    frame_cover
  rwa [← EndomorphismField.topology_eq_frameTopology_trivializationAt] at h

variable [FiniteDimensional ℝ E] [CompactSpace M]

/-- **Tameness is open** in the `Cⁿ` topology on a compact manifold. -/
theorem isOpen_setOf_tames {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) :
    IsOpen {J : ContMDiffAlmostComplexStructure I n M |
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} := by
  have h := hσ.isOpen_setOf_tames_frameTopology
    (fun x : M ↦ trivializationAt (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x) _ (fun _ ↦ subset_rfl) (n := n)
    frame_cover
  rwa [← topology_eq_frameTopology _ _ _ frame_cover] at h

variable {k : ℕ} {J₀ : ContMDiffAlmostComplexStructure I (k : ℕ∞) M}

/-! ### The manifold structures -/

/-- **An open set of `C^k` almost complex structures `J` with `J₀ + J` invertible is a Banach
manifold**: it is a Cayley slice at its member `J₀`, modelled on the variations of `J₀`. -/
theorem isCayleySlice_of_isOpen {Q : ContMDiffAlmostComplexStructure I k M → Prop}
    (hQ : IsOpen {J | Q J}) (h₀ : Q J₀)
    (hunit : ∀ J, Q J → IsUnit (J₀.toEndomorphism + J.toEndomorphism)) :
    IsCayleySlice J₀.toEndomorphism J₀.variations
      fun J : {J : ContMDiffAlmostComplexStructure I k M // Q J} ↦ J.val.toEndomorphism where
  isEmbedding := isEmbedding_toEndomorphism.comp .subtypeVal
  isClosed := J₀.isClosed_variations
  base_mem := ⟨⟨J₀, h₀⟩, rfl⟩
  mul_self J := J.val.toEndomorphism_mul_toEndomorphism
  isUnit_add J := hunit J J.property
  mul_eq_neg_mul := mem_variations.1
  cayleyCoord_mem J := mem_variations.2 <| TauCeti.cayleyCoord_mul_eq_neg_mul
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
    IsCayleySlice J₀.toEndomorphism J₀.variations
      fun J : {J : ContMDiffAlmostComplexStructure I k M //
        ∀ x, IsUnit (J₀.toEndomorphism x + J.toEndomorphism x)} ↦ J.val.toEndomorphism := by
  refine isCayleySlice_of_isOpen ?_ (isUnit_toEndomorphism_add_iff.1 ?_)
    fun J hJ ↦ isUnit_toEndomorphism_add_iff.2 hJ
  · simp only [← isUnit_toEndomorphism_add_iff]
    have hcont : Continuous fun J : ContMDiffAlmostComplexStructure I (k : ℕ∞) M ↦
        J₀.toEndomorphism + J.toEndomorphism :=
      continuous_const.add isEmbedding_toEndomorphism.continuous
    exact (Units.isOpen (R := EndomorphismField I (k : ℕ∞) M)).preimage hcont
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
    IsCayleySlice J₀.toEndomorphism J₀.variations
      fun J : {J : ContMDiffAlmostComplexStructure I k M //
        ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)} ↦
          J.val.toEndomorphism :=
  isCayleySlice_of_isOpen (isOpen_setOf_tames hσ) h₀ fun _ hJ ↦
    isUnit_toEndomorphism_add_iff.2 fun x ↦ isUnit_add_of_tames hσ (h₀ x) (hJ x)

omit [CompactSpace M] in
/-- **Compatibility is linear in the Cayley chart.** For `J₀` compatible with `σ` and `J` tamed by
`σ`, the structure `J` is compatible with `σ` exactly when its Cayley coordinate relative to `J₀`
is a variation of `J₀` among compatible structures. -/
theorem cayleyCoord_mem_compatibleVariations_iff {J : ContMDiffAlmostComplexStructure I n M}
    {J₀ : ContMDiffAlmostComplexStructure I n M}
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (hJ : ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)) :
    TauCeti.cayleyCoord J₀.toEndomorphism J.toEndomorphism ∈ compatibleVariations hσ J₀ ↔
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x) := by
  refine forall_congr' fun x ↦ ?_
  have hu : IsUnit (J₀.toEndomorphism + J.toEndomorphism) :=
    isUnit_toEndomorphism_add_iff.2 fun x ↦ isUnit_add_of_tames hσ (h₀ x).tames (hJ x)
  have hanti : (J₀.almostComplexStructureAt x).cayley (J.almostComplexStructureAt x) ∈
      (J₀.almostComplexStructureAt x).tangentSpace := by
    rw [cayley_almostComplexStructureAt, ← EndomorphismField.cayleyCoord_apply hu]
    exact mem_variations_iff_forall.1 (mem_variations.2 <| TauCeti.cayleyCoord_mul_eq_neg_mul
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
    IsCayleySlice J₀.toEndomorphism (compatibleVariations hσ J₀)
      fun J : {J : ContMDiffAlmostComplexStructure I k M //
        ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} ↦
          J.val.toEndomorphism := by
  have h := (isCayleySlice_tames hσ fun x ↦ (h₀ x).tames).restrict
    (isClosed_compatibleVariations hσ J₀)
    (ι' := fun J : {J : ContMDiffAlmostComplexStructure I k M //
        ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)} ↦
          J.val.toEndomorphism) (isEmbedding_toEndomorphism.comp .subtypeVal) ?_
  · rwa [inf_eq_right.2 (compatibleVariations_le hσ J₀)] at h
  · ext a
    constructor
    · rintro ⟨J, rfl⟩
      exact ⟨⟨⟨J, fun x ↦ (J.property x).tames⟩, rfl⟩,
        (cayleyCoord_mem_compatibleVariations_iff hσ h₀ fun x ↦ (J.property x).tames).2 J.property⟩
    · rintro ⟨⟨J, rfl⟩, hJ⟩
      exact ⟨⟨J, (cayleyCoord_mem_compatibleVariations_iff hσ h₀ J.property).1 hJ⟩, rfl⟩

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
    exact cayleyCoord_eq_zero_iff (isUnit_toEndomorphism_add_iff.1 hu x)
  refine h.restrict (isClosed_vanishingOn S) (isEmbedding_toEndomorphism.comp .subtypeVal) ?_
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
theorem range_derivAt_tames
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Tames (J₀.almostComplexStructureAt x))
    (J : {J : ContMDiffAlmostComplexStructure I k M //
      ∀ x, (hσ.symplecticFormAt x).Tames (J.almostComplexStructureAt x)}) :
    ((isCayleySlice_tames hσ h₀).derivAt J).range = J.val.variations :=
  (isCayleySlice_tames hσ h₀).range_derivAt (isCayleySlice_tames hσ J.property)
    fun _ ↦ mul_mem_variations

/-- **The tangent spaces of the manifold of compatible structures**: in the endomorphism fields,
the tangent space at `J` is the space of variations of `J` among compatible structures. -/
theorem range_derivAt_compatible
    (h₀ : ∀ x, (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    (J : {J : ContMDiffAlmostComplexStructure I k M //
      ∀ x, (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)}) :
    ((isCayleySlice_compatible hσ h₀).derivAt J).range = compatibleVariations hσ J.val :=
  (isCayleySlice_compatible hσ h₀).range_derivAt (isCayleySlice_compatible hσ J.property)
    fun _ ↦ mul_mem_compatibleVariations hσ fun x ↦ (J.property x).invariant

/-- **The tangent spaces with prescribed values on `S`**: the variations `Y ∈ W₁` of `J` that
vanish on `S`, where `W₁` is the tangent space at `J` without the prescription. -/
theorem range_derivAt_restrictFixedOn {Q : ContMDiffAlmostComplexStructure I k M → Prop}
    {W W₁ : Submodule ℝ (EndomorphismField I k M)}
    (h : IsCayleySlice J₀.toEndomorphism W fun J : {J // Q J} ↦ J.val.toEndomorphism)
    {S : Set M} (J : {J // Q J ∧ J ∈ fixedOn J₀ S})
    (h₁ : IsCayleySlice J.val.toEndomorphism W₁ fun J : {J // Q J} ↦ J.val.toEndomorphism)
    (hW₁ : ∀ Y ∈ W₁, J.val.toEndomorphism * Y ∈ W₁) :
    ((h.restrictFixedOn S).derivAt J).range =
      W₁ ⊓ ContMDiffSection.vanishingOn I (E →L[ℝ] E) (k : ℕ∞)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S := by
  have h₂ := h₁.restrictFixedOn S
  rw [fixedOn_eq_of_mem J.property.2] at h₂
  refine (h.restrictFixedOn S).range_derivAt h₂ fun Y hY ↦ ⟨hW₁ Y hY.1, ?_⟩
  refine ContMDiffSection.mem_vanishingOn.2 fun x hx ↦ ?_
  rw [EndomorphismField.mul_apply, ContMDiffSection.mem_vanishingOn.1 hY.2 x hx, mul_zero]

end Tangent

end ContMDiffAlmostComplexStructure

end TauCeti
