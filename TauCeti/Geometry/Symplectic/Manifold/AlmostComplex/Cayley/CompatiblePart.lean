/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Chart
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Symplectic.AlmostComplex.AntilinearAverage
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar

/-!
# The compatible part of a tangent endomorphism

Let `σ` be a nondegenerate smooth two-form and `J₀` a smooth almost complex structure compatible
with `σ`. In the Cayley chart at `J₀`, a structure is compatible with `σ` exactly where its Cayley
coordinate lies in the compatible Cayley ball
(`TauCeti.ContMDiffAlmostComplexStructure.compatible_cayleyParam_iff`): the endomorphisms in the
Cayley ball that anticommute with `J₀` and are self-adjoint for the metric `σ(·, J₀ ·)`. This file
projects an arbitrary endomorphism `C` of a tangent space onto these compatible directions.

With `S` the `σ`-skew part `TauCeti.SmoothTwoForm.skewPartAt` of `C`, the compatible part
`TauCeti.SmoothTwoForm.compatiblePart` is the average `(S + J₀ S J₀) / 2`, that is,
`ContinuousLinearMap.antilinearAverage` for `J₀` and `S`
(`TauCeti.SmoothTwoForm.compatiblePart_def`). For `σ` invariant under `J₀` (in particular for `J₀`
compatible with `σ`), averaging a `σ`-skew endomorphism with its conjugate by `J₀` lands in the
compatible tangent space `TauCeti.SymplecticForm.compatibleTangentSpace` of the fibre
(`TauCeti.SymplecticForm.Invariant.antilinearAverage_mem_compatibleTangentSpace`), so the
compatible part lies there
(`TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_mem_compatibleTangentSpace`). Hence it
anticommutes with `J₀` (`TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_mul_eq_neg_mul`), is
self-adjoint for
`σ(·, J₀ ·)` (`TauCeti.SmoothTwoForm.IsNondegenerate.flat_compatiblePart_apply_apply_eq`), and
fixes every endomorphism with both properties
(`TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_of_mul_eq_neg_mul`). It acts on the fibres
of `End(TM)` by a smooth map of the total space
(`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_compatiblePart`).

On rank-one endomorphisms the compatible part is explicit: that of `v ↦ σ(J₀ u, v) w` sends `u` to a
multiple of `w` modulo the complex line spanned by `u`
(`TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_smulRight_flat_apply`).

So the compatible part fixes the Cayley coordinate of every structure compatible with `σ`, on a
single tangent space (`TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_cayleyCoord`) and for
sections (`TauCeti.ContMDiffAlmostComplexStructure.compatiblePart_cayleyCoord`), and the Cayley
parametrization of a compatible part is compatible with `σ` wherever it is tamed by `σ`
(`TauCeti.ContMDiffAlmostComplexStructure.compatible_cayleyParam_compatiblePart`).

## Main definitions

* `TauCeti.SmoothTwoForm.compatiblePart`: the projection of an endomorphism of a tangent space onto
  the endomorphisms that anticommute with `J₀` and are self-adjoint for `σ(·, J₀ ·)`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_mem_compatibleTangentSpace`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_mul_eq_neg_mul`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.flat_compatiblePart_apply_apply_eq`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_of_mul_eq_neg_mul`: the compatible part is
  a projection onto the compatible directions.
* `TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_smulRight_flat_apply`: the compatible part
  of a rank-one endomorphism.
* `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_compatiblePart`: it is smooth on the total
  space of `End(TM)`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_cayleyCoord`,
  `TauCeti.ContMDiffAlmostComplexStructure.compatiblePart_cayleyCoord`,
  `TauCeti.ContMDiffAlmostComplexStructure.compatible_cayleyParam_compatiblePart`: the compatible
  part in the Cayley chart.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Proposition 2.5.13 (the Cayley chart on tame and compatible complex
  structures).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}

/-- The **compatible part** of an endomorphism `C` of `T_x M` relative to a two-form `σ` and an
almost complex structure `J₀`: the average `(S + J₀ S J₀) / 2` of the `σ`-skew part
`S = TauCeti.SmoothTwoForm.skewPartAt σ x C` with its conjugate by `J₀`. When `σ` is
nondegenerate and `J₀` is compatible with it, `C ↦ σ.compatiblePart J₀ x C` is a projection onto
the endomorphisms that anticommute with `J₀` and are self-adjoint for the metric `σ(·, J₀ ·)`
(`TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_mem_compatibleTangentSpace`,
`TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_of_mul_eq_neg_mul`). Those of them in the
Cayley ball form the compatible Cayley ball, the Cayley coordinates of the structures compatible
with `σ`. -/
def compatiblePart (σ : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M) (x : M)
    (C : TangentSpace I x →L[ℝ] TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (J₀.toEndomorphism x).antilinearAverage (σ.skewPartAt x C)

omit [FiniteDimensional ℝ E] in
/-- The defining formula of the compatible part: the average `(S + J₀ S J₀) / 2` of the `σ`-skew
part `S` of `C` with its conjugate by `J₀`. -/
theorem compatiblePart_def (σ : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M)
    (x : M) (C : TangentSpace I x →L[ℝ] TangentSpace I x) :
    σ.compatiblePart J₀ x C = (2⁻¹ : ℝ) • (σ.skewPartAt x C +
      (J₀.toEndomorphism x).comp ((σ.skewPartAt x C).comp (J₀.toEndomorphism x))) := by
  rw [compatiblePart, ContinuousLinearMap.antilinearAverage_def, mul_assoc,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]

omit [FiniteDimensional ℝ E] in
/-- The compatible part is additive. -/
theorem compatiblePart_add (σ : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M)
    (x : M) (C D : TangentSpace I x →L[ℝ] TangentSpace I x) :
    σ.compatiblePart J₀ x (C + D) = σ.compatiblePart J₀ x C + σ.compatiblePart J₀ x D := by
  simp only [compatiblePart, σ.skewPartAt_add, ContinuousLinearMap.antilinearAverage_add]

omit [FiniteDimensional ℝ E] in
/-- The compatible part commutes with scalar multiplication. -/
theorem compatiblePart_smul (σ : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M)
    (x : M) (a : ℝ) (C : TangentSpace I x →L[ℝ] TangentSpace I x) :
    σ.compatiblePart J₀ x (a • C) = a • σ.compatiblePart J₀ x C := by
  simp only [compatiblePart, σ.skewPartAt_smul, ContinuousLinearMap.antilinearAverage_smul]

omit [FiniteDimensional ℝ E] in
/-- The compatible part of zero is zero. -/
@[simp]
theorem compatiblePart_zero (σ : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M)
    (x : M) : σ.compatiblePart J₀ x 0 = 0 := by
  simpa using σ.compatiblePart_smul J₀ x 0 0

section Compatible

variable (hσ : σ.IsNondegenerate) {J₀ : SmoothAlmostComplexStructure I M} {x : M}

/-- **The compatible part lies in the compatible tangent space** of `J₀` for the symplectic form
`σ_x`, for `σ_x` invariant under `J₀`: it anticommutes with `J₀` and is skew-adjoint for `σ`. -/
theorem IsNondegenerate.compatiblePart_mem_compatibleTangentSpace
    (h₀ : (hσ.symplecticFormAt x).Invariant (J₀.almostComplexStructureAt x))
    (C : TangentSpace I x →L[ℝ] TangentSpace I x) :
    (σ.compatiblePart J₀ x C).toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleTangentSpace (J₀.almostComplexStructureAt x) :=
  h₀.antilinearAverage_mem_compatibleTangentSpace
    (J₀.almostComplexStructureAt_toLinearMap x).symm (hσ.skewPartAt_skew x C)

include hσ in
/-- **The compatible part fixes the compatible directions**: an endomorphism that anticommutes
with `J₀` and is self-adjoint for the metric `σ(·, J₀ ·)` is its own compatible part. -/
theorem IsNondegenerate.compatiblePart_of_mul_eq_neg_mul
    {C : TangentSpace I x →L[ℝ] TangentSpace I x}
    (hC : C * J₀.toEndomorphism x = -(J₀.toEndomorphism x * C))
    (hCs : ∀ v w, σ.flat x (C v) (J₀.toEndomorphism x w) = σ.flat x v (J₀.toEndomorphism x (C w))) :
    σ.compatiblePart J₀ x C = C := by
  have hCJ (a : TangentSpace I x) : C (J₀.toEndomorphism x a) = -J₀.toEndomorphism x (C a) := by
    simpa only [mul_apply_eq_comp, neg_apply] using
      congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x ↦ A a) hC
  have hS : σ.skewPartAt x C = C := by
    refine hσ.skewPartAt_of_skew fun v w ↦ ?_
    have h := hCs v (J₀.toEndomorphism x w)
    simp only [hCJ, SmoothAlmostComplexStructure.apply_apply, map_neg, neg_neg] at h
    simp only [IsNondegenerate.symplecticFormAt_apply, ← flat_apply]
    linarith
  ext v
  simp only [compatiblePart_def, hS, smul_apply, add_apply, ContinuousLinearMap.comp_apply, hCJ,
    map_neg, SmoothAlmostComplexStructure.apply_apply, neg_neg]
  module

/-- **The compatible part anticommutes with `J₀`**, for `σ_x` invariant under `J₀`. -/
theorem IsNondegenerate.compatiblePart_mul_eq_neg_mul
    (h₀ : (hσ.symplecticFormAt x).Invariant (J₀.almostComplexStructureAt x))
    (C : TangentSpace I x →L[ℝ] TangentSpace I x) :
    σ.compatiblePart J₀ x C * J₀.toEndomorphism x =
      -(J₀.toEndomorphism x * σ.compatiblePart J₀ x C) := by
  ext v
  simpa only [mul_apply_eq_comp, neg_apply, ContinuousLinearMap.coe_coe,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
    (SymplecticForm.mem_compatibleTangentSpace.1
      (hσ.compatiblePart_mem_compatibleTangentSpace h₀ C)).1 v

/-- **The compatible part is self-adjoint for the form `σ(·, J₀ ·)`**, for `σ_x` invariant under
`J₀`. -/
theorem IsNondegenerate.flat_compatiblePart_apply_apply_eq
    (h₀ : (hσ.symplecticFormAt x).Invariant (J₀.almostComplexStructureAt x))
    (C : TangentSpace I x →L[ℝ] TangentSpace I x) (v w : TangentSpace I x) :
    σ.flat x (σ.compatiblePart J₀ x C v) (J₀.toEndomorphism x w) =
      σ.flat x v (J₀.toEndomorphism x (σ.compatiblePart J₀ x C w)) := by
  obtain ⟨hJ, hs⟩ := SymplecticForm.mem_compatibleTangentSpace.1
    (hσ.compatiblePart_mem_compatibleTangentSpace h₀ C)
  have h := hs v (J₀.toEndomorphism x w)
  simp only [ContinuousLinearMap.coe_coe, IsNondegenerate.symplecticFormAt_apply, ← flat_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hJ h
  rw [hJ, map_neg] at h
  linarith

/-- The compatible part is idempotent, for `σ_x` invariant under `J₀`. -/
@[simp]
theorem IsNondegenerate.compatiblePart_compatiblePart
    (h₀ : (hσ.symplecticFormAt x).Invariant (J₀.almostComplexStructureAt x))
    (C : TangentSpace I x →L[ℝ] TangentSpace I x) :
    σ.compatiblePart J₀ x (σ.compatiblePart J₀ x C) = σ.compatiblePart J₀ x C :=
  hσ.compatiblePart_of_mul_eq_neg_mul (hσ.compatiblePart_mul_eq_neg_mul h₀ C)
    (hσ.flat_compatiblePart_apply_apply_eq h₀ C)

/-- The Cayley coordinate relative to `J₀` of a complex structure `K` on `T_x M` compatible with
`σ_x` lies in the compatible Cayley ball, for `J₀` compatible with `σ_x`. -/
theorem IsNondegenerate.cayleyCoord_mem_compatibleCayleyBall
    (h₀ : (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    {K : AlmostComplexStructure (TangentSpace I x)} (hK : (hσ.symplecticFormAt x).Compatible K) :
    (cayleyCoord (J₀.toEndomorphism x)
      (LinearMap.toContinuousLinearMap K.toLinearMap)).toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleCayleyBall (J₀.almostComplexStructureAt x) := by
  have h := (J₀.toContMDiff ⊤).cayley_almostComplexStructureAt_left K
  rw [SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt,
    SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] at h
  rw [← h]
  exact (h₀.cayley_mem_compatibleCayleyBall_iff hK.tames).2 hK

/-- **The compatible part fixes the Cayley coordinates of compatible structures**: for `J₀` and a
complex structure `K` on `T_x M` both compatible with `σ_x`, the Cayley coordinate of `K` relative
to `J₀` is its own compatible part. -/
theorem IsNondegenerate.compatiblePart_cayleyCoord
    (h₀ : (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))
    {K : AlmostComplexStructure (TangentSpace I x)} (hK : (hσ.symplecticFormAt x).Compatible K) :
    σ.compatiblePart J₀ x (cayleyCoord (J₀.toEndomorphism x)
      (LinearMap.toContinuousLinearMap K.toLinearMap)) =
      cayleyCoord (J₀.toEndomorphism x) (LinearMap.toContinuousLinearMap K.toLinearMap) := by
  refine hσ.compatiblePart_of_mul_eq_neg_mul (cayleyCoord_mul_eq_neg_mul (J₀.square_neg x)
    (AlmostComplexStructure.toContinuousLinearMap_mul_self (V := E) K)) fun v w ↦ ?_
  simpa only [IsNondegenerate.symplecticFormAt_apply, ← flat_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply, ContinuousLinearMap.coe_coe] using
    (SymplecticForm.mem_compatibleCayleyBall.1
      (hσ.cayleyCoord_mem_compatibleCayleyBall h₀ hK)).2 v w

include hσ in
/-- **The compatible part of a rank-one endomorphism.** For the endomorphism
`v ↦ σ(J₀ u, v) w`, the compatible part sends `u` to
`(σ(J₀ u, u) w + σ(w, u) J₀ u - σ(w, J₀ u) u) / 4`: up to the complex line spanned by `u`, a
nonzero multiple of `w` when `σ` tames `J₀` and `u ≠ 0`. So compatible variations of `J₀`
prescribe any value on `u` modulo that line. -/
theorem IsNondegenerate.compatiblePart_smulRight_flat_apply (u w : TangentSpace I x) :
    σ.compatiblePart J₀ x ((σ.flat x (J₀.toEndomorphism x u)).smulRight w) u =
      (4⁻¹ : ℝ) • (σ.flat x (J₀.toEndomorphism x u) u • w +
        σ.flat x w u • J₀.toEndomorphism x u - σ.flat x w (J₀.toEndomorphism x u) • u) := by
  have hS (v : TangentSpace I x) :
      σ.skewPartAt x ((σ.flat x (J₀.toEndomorphism x u)).smulRight w) v =
        (2⁻¹ : ℝ) • (σ.flat x (J₀.toEndomorphism x u) v • w +
          σ.flat x w v • J₀.toEndomorphism x u) := by
    refine isNondegenerate_iff_injective_flat.1 hσ x (ContinuousLinearMap.ext fun z ↦ ?_)
    rw [hσ.flat_skewPartAt_apply]
    simp only [ContinuousLinearMap.smulRight_apply, map_smul, map_add, smul_apply, add_apply,
      smul_eq_mul]
    ring
  have h0 : σ.flat x (J₀.toEndomorphism x u) (J₀.toEndomorphism x u) = 0 := by
    rw [flat_apply, SmoothBundleForm.eval₂_self]
  simp only [compatiblePart_def, smul_apply, add_apply, ContinuousLinearMap.comp_apply, hS, h0,
    zero_smul, zero_add, map_smul, SmoothAlmostComplexStructure.apply_apply]
  module

end Compatible

/-- **The compatible part is smooth on the endomorphism bundle**: for a nondegenerate `σ` and a
smooth `J₀`, the fibre maps `C ↦ σ.compatiblePart J₀ x C` form a smooth map of the total space of
`End(TM)` over the identity. -/
theorem IsNondegenerate.contMDiff_compatiblePart (hσ : σ.IsNondegenerate)
    (J₀ : SmoothAlmostComplexStructure I M) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] E)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : TotalSpace (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) ↦
        (⟨p.proj, σ.compatiblePart J₀ p.proj p.snd⟩ :
          TotalSpace (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x))) := by
  -- The average `C ↦ (C + J₀ C J₀) / 2` is smooth, as a section along the bundle projection built
  -- from the point `C` itself and `J₀`; compose it with the smooth skew part.
  have hC : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] E)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : TotalSpace (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) ↦
        TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          p.proj p.snd) :=
    contMDiff_id
  have hJ : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] E)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : TotalSpace (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) ↦
        TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          p.proj (J₀.toEndomorphism p.proj)) :=
    J₀.toEndomorphism.contMDiff.comp (contMDiff_proj _)
  have hA : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] E)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : TotalSpace (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) ↦
        TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          p.proj ((2⁻¹ : ℝ) • (p.snd + (J₀.toEndomorphism p.proj).comp
            (p.snd.comp (J₀.toEndomorphism p.proj))))) :=
    contMDiff_const.smul_totalSpace
      (hC.add_sectionAlong (hJ.clm_bundle_comp (hC.clm_bundle_comp hJ)))
  simpa only [compatiblePart_def, Function.comp_def] using hA.comp hσ.contMDiff_skewPartAt

end SmoothTwoForm

namespace ContMDiffAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ∞} {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)

/-- The compatible part relative to a smooth structure `J₀` compatible with `σ` fixes the Cayley
coordinate relative to `J₀` of a structure compatible with `σ`. -/
theorem compatiblePart_cayleyCoord {J₀ : SmoothAlmostComplexStructure I M} (h₀ : σ.Compatible J₀)
    {J : ContMDiffAlmostComplexStructure I n M}
    (hJJ : ∀ x, IsUnit ((J₀.toContMDiff n).toEndomorphism x + J.toEndomorphism x)) {x : M}
    (hJ : (hσ.symplecticFormAt x).Compatible (J.almostComplexStructureAt x)) :
    σ.compatiblePart J₀ x ((J₀.toContMDiff n).cayleyCoord J hJJ x) =
      (J₀.toContMDiff n).cayleyCoord J hJJ x := by
  have h := hσ.compatiblePart_cayleyCoord (hσ.compatible_iff.mp h₀ x) hJ
  rwa [toContinuousLinearMap_almostComplexStructureAt,
    ← SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply J₀ n x,
    ← cayleyCoord_apply hJJ] at h

/-- The Cayley parametrization, relative to a smooth structure `J₀` compatible with `σ`, of a
section whose value at `x` is a compatible part is compatible with `σ` at `x` as soon as it is
tamed by `σ` there. -/
theorem compatible_cayleyParam_compatiblePart {J₀ : SmoothAlmostComplexStructure I M}
    (h₀ : σ.Compatible J₀)
    {t : ContMDiffSection I (E →L[ℝ] E) n fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x}
    (ht : ∀ x, IsUnit (1 + t x)) {x : M} {C : TangentSpace I x →L[ℝ] TangentSpace I x}
    (htC : t x = σ.compatiblePart J₀ x C)
    (hT : (hσ.symplecticFormAt x).Tames
      (((J₀.toContMDiff n).cayleyParam t ht).almostComplexStructureAt x)) :
    (hσ.symplecticFormAt x).Compatible
      (((J₀.toContMDiff n).cayleyParam t ht).almostComplexStructureAt x) := by
  have h₀x := (hσ.compatible_iff.mp h₀ x).invariant
  have htm : t x * (J₀.toContMDiff n).toEndomorphism x =
      -((J₀.toContMDiff n).toEndomorphism x * t x) := by
    simpa only [htC, SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] using
      hσ.compatiblePart_mul_eq_neg_mul h₀x C
  refine (compatible_cayleyParam_iff hσ (hσ.compatible_toContMDiff h₀ n x) htm ht).2
    (SymplecticForm.mem_compatibleCayleyBall.2 ⟨(tames_cayleyParam_iff hσ
      (hσ.compatible_toContMDiff h₀ n x) htm ht).1 hT, fun v w ↦ ?_⟩)
  simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, ← SmoothTwoForm.flat_apply,
    almostComplexStructureAt_apply, SmoothAlmostComplexStructure.toContMDiff_apply,
    ContinuousLinearMap.coe_coe, htC] using hσ.flat_compatiblePart_apply_apply_eq h₀x C v w

end ContMDiffAlmostComplexStructure

end TauCeti
