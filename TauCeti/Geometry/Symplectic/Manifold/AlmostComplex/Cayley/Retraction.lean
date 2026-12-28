/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.CompatiblePart
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Endomorphism.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Cutoff
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Topology.VectorBundle.Coordinates

/-!
# A smooth retraction onto the compatible almost complex structures

Let `σ` be a nondegenerate two-form on `M` and `J₀` a `σ`-compatible almost complex structure. The
`σ`-compatible structures on a tangent space `T_x M` form a submanifold of the vector space of all
endomorphisms of `T_x M`. This file constructs a smooth retraction of a neighbourhood of this
submanifold onto it, smoothly in `x`.

In the Cayley chart at `J₀`, a structure `J` has the coordinate `η = (J₀ + J)⁻¹ (J₀ - J)`, and the
compatible structures correspond to the endomorphisms `η` which anticommute with `J₀`, are
skew-adjoint for `σ` and lie in the open Cayley ball. The Cayley coordinate makes sense for every
endomorphism `A` with `J₀ + A` invertible. The retraction takes the Cayley coordinate of `A`,
projects it linearly to the endomorphisms anticommuting with `J₀` and skew-adjoint for `σ`
(`TauCeti.SmoothTwoForm.compatiblePart`), and applies the inverse of the Cayley chart.

With a retraction, problems for families of compatible structures whose solutions need only be
found near given ones reduce to linear problems for sections of `End(TM)`.

## Main definitions

* `TauCeti.SmoothTwoForm.compatibleRetraction`: the retraction, as a map on all tangent
  endomorphisms with junk values far from the compatible structures.

## Main results

* `TauCeti.SmoothTwoForm.Compatible.compatibleRetraction_toContinuousLinearMap`: the retraction
  fixes the compatible structures.
* `TauCeti.SmoothTwoForm.Compatible.exists_isOpen_contMDiffOn_compatibleRetraction`: for a smooth
  family of endomorphisms along a map into `M`, the retraction is smooth and takes values in the
  compatible structures over a neighbourhood of the points where the family is a compatible
  structure.
* `TauCeti.SmoothTwoForm.Compatible.contDiffAt_compatibleRetraction`: on a single tangent space the
  retraction is smooth near the compatible structures.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.5 (the Cayley chart on compatible complex structures).
-/

public section

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- **The retraction onto the compatible structures.** For an endomorphism `A` of `T_x M`, project
its Cayley coordinate at `J₀` to the endomorphisms anticommuting with `J₀` and skew-adjoint for `σ`,
and apply the inverse of the Cayley chart. This is meaningful for `A` near a `σ`-compatible
structure; elsewhere it is a junk value. -/
def compatibleRetraction (σ : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M) (x : M)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  cayleyParam (J₀.toEndomorphism x)
    (σ.compatiblePart J₀ x (cayleyCoord (J₀.toEndomorphism x) A))

omit [FiniteDimensional ℝ E] in
/-- The defining formula of `TauCeti.SmoothTwoForm.compatibleRetraction`. -/
theorem compatibleRetraction_def (σ : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M)
    (x : M) (A : TangentSpace I x →L[ℝ] TangentSpace I x) :
    σ.compatibleRetraction J₀ x A = cayleyParam (J₀.toEndomorphism x)
      (σ.compatiblePart J₀ x (cayleyCoord (J₀.toEndomorphism x) A)) :=
  (rfl)

namespace Compatible

variable (h₀ : σ.Compatible J₀) {x : M} {K : AlmostComplexStructure (TangentSpace I x)}
  (hK : (h₀.isNondegenerate.symplecticFormAt x).Compatible K)

include h₀ hK in
/-- The sum of two compatible structures is invertible. -/
private theorem isUnit_add_of_compatible :
    IsUnit (J₀.toEndomorphism x + LinearMap.toContinuousLinearMap K.toLinearMap) :=
  (isUnit_add_iff_isUnit_one_sub_mul (J₀.square_neg x)).2 <|
    SymplecticForm.Tames.isUnit_one_sub_mul_of_toLinearMap (V := E) (h₀.compatibleAt x).tames
      hK.tames (J₀.almostComplexStructureAt_toLinearMap x).symm
      (LinearMap.coe_toContinuousLinearMap _)

omit [IsManifold I ∞ M] in
/-- An almost complex structure squares to `-1` as a continuous endomorphism. -/
private theorem toContinuousLinearMap_mul_self (K : AlmostComplexStructure (TangentSpace I x)) :
    (LinearMap.toContinuousLinearMap K.toLinearMap : TangentSpace I x →L[ℝ] TangentSpace I x) *
      LinearMap.toContinuousLinearMap K.toLinearMap = -1 := by
  ext v
  exact K.apply_apply v

include hK in
/-- The Cayley coordinate of a compatible structure lies in the compatible Cayley ball. -/
private theorem cayleyCoord_mem_compatibleCayleyBall :
    (cayleyCoord (J₀.toEndomorphism x)
      (LinearMap.toContinuousLinearMap K.toLinearMap)).toLinearMap ∈
      (h₀.isNondegenerate.symplecticFormAt x).compatibleCayleyBall
        (J₀.almostComplexStructureAt x) := by
  have h : (cayleyCoord (J₀.toEndomorphism x)
      (LinearMap.toContinuousLinearMap K.toLinearMap)).toLinearMap =
        (J₀.almostComplexStructureAt x).cayley K := by
    rw [AlmostComplexStructure.cayley_eq_cayleyFormula,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      ← cayleyCoord_eq_cayleyFormula (congrArg ContinuousLinearMap.toLinearMap (J₀.square_neg x))
        (LinearMap.ext K.apply_apply)]
    exact ContinuousLinearMap.coe_cayleyCoord (V := E) _ _
  rw [h]
  exact ((h₀.compatibleAt x).cayley_mem_compatibleCayleyBall_iff hK.tames).2 hK

include h₀ hK in
/-- The Cayley coordinate of a compatible structure is its own compatible part. -/
private theorem compatiblePart_cayleyCoord :
    σ.compatiblePart J₀ x (cayleyCoord (J₀.toEndomorphism x)
      (LinearMap.toContinuousLinearMap K.toLinearMap)) =
      cayleyCoord (J₀.toEndomorphism x) (LinearMap.toContinuousLinearMap K.toLinearMap) := by
  refine h₀.isNondegenerate.compatiblePart_of_mul_eq_neg_mul
    (cayleyCoord_mul_eq_neg_mul (J₀.square_neg x) (toContinuousLinearMap_mul_self K))
    fun v w ↦ ?_
  simpa only [IsNondegenerate.symplecticFormAt_apply, ← flat_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ContinuousLinearMap.coe_coe] using
    (SymplecticForm.mem_compatibleCayleyBall.1
      (h₀.cayleyCoord_mem_compatibleCayleyBall hK)).2 v w

include h₀ hK in
/-- The retraction fixes the structures compatible with `σ`. -/
@[simp]
theorem compatibleRetraction_toContinuousLinearMap :
    σ.compatibleRetraction J₀ x (LinearMap.toContinuousLinearMap K.toLinearMap) =
      LinearMap.toContinuousLinearMap K.toLinearMap := by
  rw [compatibleRetraction_def, h₀.compatiblePart_cayleyCoord hK]
  exact cayleyParam_cayleyCoord (IsUnit.ofNat_of_algebra (K := ℝ) two_ne_zero.isUnit)
    (J₀.square_neg x) (toContinuousLinearMap_mul_self K)
    (h₀.isUnit_add_of_compatible hK)

omit hK in
/-- Where the compatible part of the Cayley coordinate lies in the compatible Cayley ball, the
retraction is a compatible structure. -/
private theorem exists_compatible_of_mem_compatibleCayleyBall
    {A : TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : (σ.compatiblePart J₀ x (cayleyCoord (J₀.toEndomorphism x) A)).toLinearMap ∈
      (h₀.isNondegenerate.symplecticFormAt x).compatibleCayleyBall
        (J₀.almostComplexStructureAt x)) :
    ∃ K : AlmostComplexStructure (TangentSpace I x),
      (h₀.isNondegenerate.symplecticFormAt x).Compatible K ∧
        LinearMap.toContinuousLinearMap K.toLinearMap = σ.compatibleRetraction J₀ x A := by
  refine ⟨_, ((h₀.compatibleAt x).compatibleCayleyEquiv.symm ⟨_, hA⟩).property, ?_⟩
  refine (SymplecticForm.Compatible.compatibleCayleyEquiv_symm_apply_toContinuousLinearMap (V := E)
    (h₀.compatibleAt x) _ hA).trans ?_
  rw [compatibleRetraction_def, cayleyParam_eq_mul_mul_inverse
    (isUnit_of_mul_self_eq_neg_one (J₀.square_neg x))
    (h₀.isNondegenerate.compatiblePart_mul_eq_neg_mul (h₀.compatibleAt x).invariant _),
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  rfl

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] {f : P → M}
  {A : ∀ q, TangentSpace I (f q) →L[ℝ] TangentSpace I (f q)}

omit hK in
/-- **The retraction near the compatible structures.** Let `A` be a smooth family of tangent
endomorphisms along a smooth map `f : P → M`. There is an open subset `W` of `P`, containing all
points at which `A` is a structure compatible with `σ`, over which the retraction of `A` is smooth
and consists of structures compatible with `σ`. -/
theorem exists_isOpen_contMDiffOn_compatibleRetraction (hf : ContMDiff IP I ∞ f)
    (hA : ContMDiff IP (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f q) (A q)) :
    ∃ W : Set P, IsOpen W ∧
      (∀ q, ∀ K : AlmostComplexStructure (TangentSpace I (f q)),
        (h₀.isNondegenerate.symplecticFormAt (f q)).Compatible K →
          A q = LinearMap.toContinuousLinearMap K.toLinearMap → q ∈ W) ∧
      (∀ q ∈ W, ∃ K : AlmostComplexStructure (TangentSpace I (f q)),
        (h₀.isNondegenerate.symplecticFormAt (f q)).Compatible K ∧
          LinearMap.toContinuousLinearMap K.toLinearMap = σ.compatibleRetraction J₀ (f q) (A q)) ∧
      ContMDiffOn IP (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f q)
          (σ.compatibleRetraction J₀ (f q) (A q))) W := by
  have hσ := h₀.isNondegenerate
  have hJ : ContMDiff IP (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f q) (J₀.toEndomorphism (f q)) :=
    J₀.toEndomorphism.contMDiff.comp hf
  -- The compatible part of the Cayley coordinate is smooth wherever `J₀ + A` is invertible.
  have hC {q : P} (hq : IsUnit (J₀.toEndomorphism (f q) + A q)) :=
    (hσ.contMDiff_compatiblePart J₀).contMDiffAt.comp q
      (ContMDiffAt.cayleyCoord_hom_bundle hf.contMDiffAt (hJ q) (hA q) hq)
  refine ⟨{q | IsUnit (J₀.toEndomorphism (f q) + A q) ∧
    (σ.compatiblePart J₀ (f q) (cayleyCoord (J₀.toEndomorphism (f q)) (A q))).toLinearMap ∈
      (hσ.symplecticFormAt (f q)).compatibleCayleyBall (J₀.almostComplexStructureAt (f q))},
    isOpen_iff_eventually.2 fun q hq ↦ .and ?_ ?_, fun q K hK hq ↦ ?_,
    fun q hq ↦ h₀.exists_compatible_of_mem_compatibleCayleyBall hq.2,
    fun q hq ↦ (ContMDiffAt.cayleyParam_hom_bundle hf.contMDiffAt (hJ q) (hC hq.1)
      ?_).contMDiffWithinAt⟩
  · -- `J₀ + A` is invertible exactly when `1 - J₀ A` is, which is an open condition.
    have hs := (contMDiff_const (c := (-1 : ℝ))).smul_totalSpace (hJ.clm_bundle_comp hA)
    have hu (q : P) : IsUnit (J₀.toEndomorphism (f q) + A q) ↔
        IsUnit (1 + (-1 : ℝ) • (J₀.toEndomorphism (f q)).comp (A q)) := by
      rw [isUnit_add_iff_isUnit_one_sub_mul (J₀.square_neg (f q)), neg_one_smul, ← sub_eq_add_neg]
      rfl
    filter_upwards [(ContinuousLinearMap.isOpen_setOf_isUnit_one_add_snd.preimage
      hs.continuous).mem_nhds ((hu q).1 hq.1)] with q' hq' using (hu q').2 hq'
  · exact hσ.eventually_mem_compatibleCayleyBall (hC hq.1).continuousAt
      (fun q ↦ hσ.compatiblePart_mem_compatibleTangentSpace (h₀.compatibleAt _).invariant _) hq.2
  · rw [Set.mem_ofPred_eq, hq, h₀.compatiblePart_cayleyCoord hK]
    exact ⟨h₀.isUnit_add_of_compatible hK, h₀.cayleyCoord_mem_compatibleCayleyBall hK⟩
  · have h : IsUnit ((1 + σ.compatiblePart J₀ (f q) (cayleyCoord (J₀.toEndomorphism (f q)) (A q)) :
        TangentSpace I (f q) →L[ℝ] TangentSpace I (f q)) :
          TangentSpace I (f q) →ₗ[ℝ] TangentSpace I (f q)) := by
      simpa using SymplecticForm.isUnit_one_add_of_mem_cayleyBall
        (SymplecticForm.compatibleCayleyBall_subset_cayleyBall hq.2)
    exact (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap (E := E)).2 h

/-- **The retraction is smooth on each fibre** near the structures compatible with `σ`. -/
theorem contDiffAt_compatibleRetraction (h₀ : σ.Compatible J₀) {x : M}
    {K : AlmostComplexStructure (TangentSpace I x)}
    (hK : (h₀.isNondegenerate.symplecticFormAt x).Compatible K) {A₀ : E →L[ℝ] E}
    (hA₀ : A₀ = LinearMap.toContinuousLinearMap K.toLinearMap) :
    ContDiffAt (F := E →L[ℝ] E) ℝ ∞ (fun A : E →L[ℝ] E ↦ σ.compatibleRetraction J₀ x A) A₀ := by
  obtain ⟨W, hW, hKW, -, hs⟩ := h₀.exists_isOpen_contMDiffOn_compatibleRetraction
    (IP := 𝓘(ℝ, E →L[ℝ] E)) (f := fun _ : E →L[ℝ] E ↦ x) (A := fun A ↦ A) contMDiff_const
    fun A ↦ Manifold.contMDiffAt_endomorphism_const_iff.2 contMDiffAt_id
  exact (Manifold.contMDiffAt_endomorphism_const_iff (V := E).1
    (hs.contMDiffAt (hW.mem_nhds (hKW A₀ K hK hA₀)))).contDiffAt

end Compatible

end TauCeti.SmoothTwoForm
