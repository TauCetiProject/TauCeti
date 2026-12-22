/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.CayleySlice
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Field
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff.EndomorphismField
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

* the variations of `J₀`, the fields `Y` with `Y J₀ + J₀ Y = 0`, in the tame case
  (`TauCeti.ContMDiffAlmostComplexStructure.tangentSpace`);
* the variations of `J₀` that are infinitesimally symplectic, `σ(Y v, w) + σ(v, Y w) = 0`, in the
  compatible case (`TauCeti.ContMDiffAlmostComplexStructure.compatibleTangentSpace`).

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
(`TauCeti.IsCayleySlice.restrict_fixedOn`), so the relative spaces are Banach manifolds as well. For
`S` a neighbourhood of a closed set this prescribes the germ of the structures along that set.

The base structures of the tame chart are the tame ones: compatibility of `J₀` is not needed.

## Main results

* `TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_isUnit_add`: the structures `J` with
  `J₀ + J` invertible form an analytic Banach manifold.
* `TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_tames`,
  `TauCeti.ContMDiffAlmostComplexStructure.isCayleySlice_compatible`: so do the tame and the
  compatible structures.
* `TauCeti.IsCayleySlice.restrict_fixedOn`: so do those with prescribed values on a set.
* `TauCeti.ContMDiffAlmostComplexStructure.range_mfderiv_tames`,
  `TauCeti.ContMDiffAlmostComplexStructure.range_mfderiv_compatible`,
  `TauCeti.ContMDiffAlmostComplexStructure.range_mfderiv_restrict_fixedOn`: the tangent spaces.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 3.2
  (the Banach manifolds of almost complex structures of finite regularity and their tangent
  spaces).
-/

public section

noncomputable section

open Bundle Set Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.EndomorphismField TauCeti.ContMDiffAlmostComplexStructure

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ∞}

namespace ContMDiffAlmostComplexStructure

/-! ### The Cayley chart in the algebra of endomorphism fields -/

section Algebra

variable [CompleteSpace E] {J₀ J : ContMDiffAlmostComplexStructure I n M}

/-- The Cayley parametrization of almost complex structures is the Cayley parametrization
`TauCeti.cayleyParam` in the algebra of endomorphism fields. -/
theorem cayleyParam_toEndomorphism {η : EndomorphismField I n M} (hη : ∀ x, IsUnit (1 + η x)) :
    (J₀.cayleyParam η hη).toEndomorphism = TauCeti.cayleyParam J₀.toEndomorphism η :=
  ContMDiffSection.ext fun x ↦ by
    rw [cayleyParam_toEndomorphism_apply,
      EndomorphismField.cayleyParam_apply _ (EndomorphismField.isUnit_iff.2 hη)]

/-- The Cayley coordinate of almost complex structures is the Cayley coordinate
`TauCeti.cayleyCoord` in the algebra of endomorphism fields. -/
theorem cayleyCoord_eq_cayleyCoord_toEndomorphism
    (hu : IsUnit (J₀.toEndomorphism + J.toEndomorphism)) :
    J₀.cayleyCoord J (EndomorphismField.isUnit_iff.1 hu) =
      TauCeti.cayleyCoord J₀.toEndomorphism J.toEndomorphism :=
  ContMDiffSection.ext fun x ↦ by rw [EndomorphismField.cayleyCoord_apply hu, cayleyCoord_apply]

end Algebra

variable [FiniteDimensional ℝ E] [CompactSpace M]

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
  · rw [← two_mul]
    exact isUnit_two_mul_of_mul_self_eq_neg_one
      (IsUnit.ofNat_of_algebra (K := ℝ) two_ne_zero.isUnit) J₀.toEndomorphism_mul_toEndomorphism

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
  have h := (isCayleySlice_tames hσ fun x ↦ (h₀ x).tames).restrict_subtype
    (isClosed_compatibleTangentSpace hσ J₀) fun J ↦
      ⟨fun hJ ↦ ⟨fun x ↦ (hJ x).tames,
        (cayleyCoord_mem_compatibleTangentSpace_iff hσ h₀ fun x ↦ (hJ x).tames).2 hJ⟩,
      fun hJ ↦ (cayleyCoord_mem_compatibleTangentSpace_iff hσ h₀ hJ.1).1 hJ.2⟩
  rwa [inf_eq_right.2 (compatibleTangentSpace_le_tangentSpace hσ J₀)] at h

end Form

/-- **Structures with prescribed values on `S`.** If the `C^k` structures satisfying `Q` form a
Banach manifold with Cayley chart at `J₀`, so do those equal to `J₀` on `S`; the model is cut down
to the variations vanishing on `S`. -/
theorem _root_.TauCeti.IsCayleySlice.restrict_fixedOn
    {Q : ContMDiffAlmostComplexStructure I k M → Prop}
    {W : Submodule ℝ (EndomorphismField I k M)}
    (h : IsCayleySlice J₀.toEndomorphism W fun J : {J // Q J} ↦ J.val.toEndomorphism)
    (S : Set M) :
    IsCayleySlice J₀.toEndomorphism (W ⊓ ContMDiffSection.vanishingOn I (E →L[ℝ] E) (k : ℕ∞)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S)
      fun J : {J // Q J ∧ J ∈ fixedOn J₀ S} ↦ J.val.toEndomorphism :=
  h.restrict_subtype (EndomorphismField.isClosed_vanishingOn S) fun J ↦ and_congr_right fun hQ ↦ by
    rw [← cayleyCoord_eq_cayleyCoord_toEndomorphism (h.isUnit_add ⟨J, hQ⟩)]
    exact (cayleyCoord_mem_vanishingOn_iff _).symm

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
theorem range_mfderiv_restrict_fixedOn {Q : ContMDiffAlmostComplexStructure I k M → Prop}
    {W W₁ : Submodule ℝ (EndomorphismField I k M)}
    (h : IsCayleySlice J₀.toEndomorphism W fun J : {J // Q J} ↦ J.val.toEndomorphism)
    {S : Set M} (J : {J // Q J ∧ J ∈ fixedOn J₀ S})
    (h₁ : IsCayleySlice J.val.toEndomorphism W₁ fun J : {J // Q J} ↦ J.val.toEndomorphism)
    (hW₁ : ∀ Y ∈ W₁, J.val.toEndomorphism * Y ∈ W₁) :
    ((h.restrict_fixedOn S).mfderiv J).range =
      W₁ ⊓ ContMDiffSection.vanishingOn I (E →L[ℝ] E) (k : ℕ∞)
        (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) S := by
  have h₂ := h₁.restrict_fixedOn S
  rw [fixedOn_eq_of_mem J.property.2] at h₂
  refine (h.restrict_fixedOn S).range_mfderiv h₂ fun Y hY ↦ ⟨hW₁ Y hY.1, ?_⟩
  refine ContMDiffSection.mem_vanishingOn.2 fun x hx ↦ ?_
  rw [EndomorphismField.mul_apply, ContMDiffSection.mem_vanishingOn.1 hY.2 x hx, mul_zero]

end Tangent

end ContMDiffAlmostComplexStructure

end TauCeti
