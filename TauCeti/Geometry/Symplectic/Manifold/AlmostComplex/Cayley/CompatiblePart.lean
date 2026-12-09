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
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar

/-!
# The compatible part of a tangent endomorphism

Let `σ` be a nondegenerate smooth two-form and `J₀` a smooth almost complex structure compatible
with `σ`. In the Cayley chart at `J₀`, a structure is compatible with `σ` exactly where its Cayley
coordinate lies in the compatible Cayley ball
(`TauCeti.ContMDiffAlmostComplexStructure.compatible_cayleyParam_iff`): the endomorphisms in the
Cayley ball that anticommute with `J₀` and are self-adjoint for the metric `σ(·, J₀ ·)`. This file
projects an arbitrary endomorphism `C` of a tangent space onto these compatible directions.

With `A = (C + J₀ C J₀) / 2`, the part of `C` anticommuting with `J₀`, the compatible part
`TauCeti.SmoothTwoForm.compatiblePart` is the `σ`-skew part `TauCeti.SmoothTwoForm.skewPartAt` of
`A`. For `J₀` compatible with `σ`, it anticommutes with `J₀`
(`TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_mul_eq_neg_mul`), is self-adjoint for
`σ(·, J₀ ·)` (`TauCeti.SmoothTwoForm.IsNondegenerate.flat_compatiblePart_apply_apply_eq`), and
fixes every endomorphism with both properties
(`TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_of_mul_eq_neg_mul`). It acts on the fibres
of `End(TM)` by a smooth map of the total space
(`TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_compatiblePart`).

So the compatible part fixes the Cayley coordinate of every structure compatible with `σ`
(`TauCeti.ContMDiffAlmostComplexStructure.compatiblePart_cayleyCoord`), and the Cayley
parametrization of a compatible part is compatible with `σ` wherever it is tamed by `σ`
(`TauCeti.ContMDiffAlmostComplexStructure.compatible_cayleyParam_compatiblePart`).

## Main definitions

* `TauCeti.SmoothTwoForm.compatiblePart`: the projection of an endomorphism of a tangent space onto
  the endomorphisms that anticommute with `J₀` and are self-adjoint for `σ(·, J₀ ·)`.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_mul_eq_neg_mul`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.flat_compatiblePart_apply_apply_eq`,
  `TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_of_mul_eq_neg_mul`: the compatible part is
  a projection onto the compatible directions.
* `TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_compatiblePart`: it is smooth on the total
  space of `End(TM)`.
* `TauCeti.ContMDiffAlmostComplexStructure.compatiblePart_cayleyCoord`,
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
almost complex structure `J₀`: the `σ`-skew part `TauCeti.SmoothTwoForm.skewPartAt` of
`A = (C + J₀ C J₀) / 2`, the part of `C` anticommuting with `J₀`. When `σ` is nondegenerate and
`J₀` is compatible with it, `C ↦ σ.compatiblePart J₀ x C` is a projection onto the endomorphisms
that anticommute with `J₀` and are self-adjoint for the metric `σ(·, J₀ ·)`
(`TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_mul_eq_neg_mul`,
`TauCeti.SmoothTwoForm.IsNondegenerate.flat_compatiblePart_apply_apply_eq`,
`TauCeti.SmoothTwoForm.IsNondegenerate.compatiblePart_of_mul_eq_neg_mul`). Those of them in the
Cayley ball form the compatible Cayley ball, the Cayley coordinates of the structures compatible
with `σ`. -/
def compatiblePart (σ : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M) (x : M)
    (C : TangentSpace I x →L[ℝ] TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  σ.skewPartAt x ((2⁻¹ : ℝ) • (C + (J₀.toEndomorphism x).comp (C.comp (J₀.toEndomorphism x))))

omit [FiniteDimensional ℝ E] in
/-- The compatible part is additive. -/
theorem compatiblePart_add (σ : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M)
    (x : M) (C D : TangentSpace I x →L[ℝ] TangentSpace I x) :
    σ.compatiblePart J₀ x (C + D) = σ.compatiblePart J₀ x C + σ.compatiblePart J₀ x D := by
  rw [compatiblePart, compatiblePart, compatiblePart, ← σ.skewPartAt_add, ← smul_add]
  congr 2
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  abel

omit [FiniteDimensional ℝ E] in
/-- The compatible part commutes with scalar multiplication. -/
theorem compatiblePart_smul (σ : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M)
    (x : M) (a : ℝ) (C : TangentSpace I x →L[ℝ] TangentSpace I x) :
    σ.compatiblePart J₀ x (a • C) = a • σ.compatiblePart J₀ x C := by
  rw [compatiblePart, compatiblePart, ← σ.skewPartAt_smul, smul_comm a]
  congr 2
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_add]

omit [FiniteDimensional ℝ E] in
/-- The compatible part of zero is zero. -/
@[simp]
theorem compatiblePart_zero (σ : SmoothTwoForm I M) (J₀ : SmoothAlmostComplexStructure I M)
    (x : M) : σ.compatiblePart J₀ x 0 = 0 := by
  simpa using σ.compatiblePart_smul J₀ x 0 0

/-- The defining identity of the compatible part:
`4 σ(P C v, w) = σ(C v, w) + σ(J₀ C J₀ v, w) + σ(C w, v) + σ(J₀ C J₀ w, v)`. -/
theorem IsNondegenerate.flat_compatiblePart_apply (hσ : σ.IsNondegenerate)
    (J₀ : SmoothAlmostComplexStructure I M) (x : M)
    (C : TangentSpace I x →L[ℝ] TangentSpace I x) (v w : TangentSpace I x) :
    σ.flat x (σ.compatiblePart J₀ x C v) w = 4⁻¹ * (σ.flat x (C v) w +
      σ.flat x (J₀.toEndomorphism x (C (J₀.toEndomorphism x v))) w + σ.flat x (C w) v +
        σ.flat x (J₀.toEndomorphism x (C (J₀.toEndomorphism x w))) v) := by
  simp only [compatiblePart, hσ.flat_skewPartAt_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, map_smul, map_add, smul_eq_mul]
  ring

section Compatible

variable (hσ : σ.IsNondegenerate) {J₀ : SmoothAlmostComplexStructure I M} {x : M}
  (h₀ : (hσ.symplecticFormAt x).Compatible (J₀.almostComplexStructureAt x))

include h₀ in
omit [FiniteDimensional ℝ E] in
/-- A structure compatible with `σ` at `x` preserves the flat map of `σ` at `x`. -/
theorem IsNondegenerate.flat_apply_apply_eq_of_compatible (a b : TangentSpace I x) :
    σ.flat x (J₀.toEndomorphism x a) (J₀.toEndomorphism x b) = σ.flat x a b := by
  simpa only [IsNondegenerate.symplecticFormAt_apply, ← flat_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using h₀.invariant_apply a b

include h₀ in
omit [FiniteDimensional ℝ E] in
/-- A structure compatible with `σ` at `x` is skew-adjoint for `σ` at `x`. -/
theorem IsNondegenerate.flat_apply_apply_eq_neg_of_compatible (a b : TangentSpace I x) :
    σ.flat x (J₀.toEndomorphism x a) b = -σ.flat x a (J₀.toEndomorphism x b) := by
  simpa only [IsNondegenerate.symplecticFormAt_apply, ← flat_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
    h₀.invariant.apply_apply_eq_neg a b

include h₀ in
/-- **The compatible part anticommutes with `J₀`**, for `J₀` compatible with `σ`. -/
theorem IsNondegenerate.compatiblePart_mul_eq_neg_mul
    (C : TangentSpace I x →L[ℝ] TangentSpace I x) :
    σ.compatiblePart J₀ x C * J₀.toEndomorphism x =
      -(J₀.toEndomorphism x * σ.compatiblePart J₀ x C) := by
  ext v
  refine (hσ.isInvertible_flat x).injective (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [mul_apply_eq_comp, neg_apply, map_neg]
  rw [hσ.flat_apply_apply_eq_neg_of_compatible h₀,
    hσ.flat_compatiblePart_apply, hσ.flat_compatiblePart_apply]
  simp only [SmoothAlmostComplexStructure.apply_apply, map_neg, neg_apply]
  linarith [hσ.flat_apply_apply_eq_of_compatible h₀ (C (J₀.toEndomorphism x v)) w,
    hσ.flat_apply_apply_eq_neg_of_compatible h₀ (C v) w,
    hσ.flat_apply_apply_eq_neg_of_compatible h₀ (C w) v,
    hσ.flat_apply_apply_eq_of_compatible h₀ (C (J₀.toEndomorphism x w)) v]

include h₀ in
/-- **The compatible part is self-adjoint for the metric `σ(·, J₀ ·)`**, for `J₀` compatible with
`σ`. -/
theorem IsNondegenerate.flat_compatiblePart_apply_apply_eq
    (C : TangentSpace I x →L[ℝ] TangentSpace I x) (v w : TangentSpace I x) :
    σ.flat x (σ.compatiblePart J₀ x C v) (J₀.toEndomorphism x w) =
      σ.flat x v (J₀.toEndomorphism x (σ.compatiblePart J₀ x C w)) := by
  rw [σ.flat_apply_swap x v, hσ.flat_apply_apply_eq_neg_of_compatible h₀,
    hσ.flat_compatiblePart_apply, hσ.flat_compatiblePart_apply]
  simp only [SmoothAlmostComplexStructure.apply_apply, map_neg, neg_apply,
    neg_neg]
  linarith [hσ.flat_apply_apply_eq_of_compatible h₀ (C (J₀.toEndomorphism x v)) w,
    hσ.flat_apply_apply_eq_of_compatible h₀ (C (J₀.toEndomorphism x w)) v,
    hσ.flat_apply_apply_eq_neg_of_compatible h₀ (C w) v,
    hσ.flat_apply_apply_eq_neg_of_compatible h₀ (C v) w]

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
  ext v
  refine (hσ.isInvertible_flat x).injective (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [hσ.flat_compatiblePart_apply]
  have hw := hCs v (J₀.toEndomorphism x w)
  simp only [hCJ, SmoothAlmostComplexStructure.apply_apply, map_neg, neg_neg] at hw ⊢
  linarith [σ.flat_apply_swap x v (C w)]

include h₀ in
/-- The compatible part is idempotent, for `J₀` compatible with `σ`. -/
@[simp]
theorem IsNondegenerate.compatiblePart_compatiblePart
    (C : TangentSpace I x →L[ℝ] TangentSpace I x) :
    σ.compatiblePart J₀ x (σ.compatiblePart J₀ x C) = σ.compatiblePart J₀ x C :=
  hσ.compatiblePart_of_mul_eq_neg_mul (hσ.compatiblePart_mul_eq_neg_mul h₀ C)
    (hσ.flat_compatiblePart_apply_apply_eq h₀ C)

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
  -- The part `A = (C + J₀ C J₀) / 2` is smooth, as a section along the bundle projection built
  -- from the point `C` itself and `J₀`; then apply the smooth skew part.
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
  exact hσ.contMDiff_skewPartAt.comp hA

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
  have hηc : ((J₀.toContMDiff n).cayleyCoord J hJJ x).toLinearMap ∈
      (hσ.symplecticFormAt x).compatibleCayleyBall
        ((J₀.toContMDiff n).almostComplexStructureAt x) :=
    (compatible_cayleyParam_iff hσ (hσ.compatible_toContMDiff h₀ n x)
      (cayleyCoord_mul_eq_neg_mul hJJ x) (isUnit_one_add_cayleyCoord hJJ)).1
      (by rw [cayleyParam_cayleyCoord]; exact hJ)
  refine hσ.compatiblePart_of_mul_eq_neg_mul ?_ fun v w ↦ ?_
  · simpa only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] using
      mul_eq_neg_mul_of_mem_compatibleCayleyBall hσ hηc
  · simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, ← SmoothTwoForm.flat_apply,
      almostComplexStructureAt_apply, SmoothAlmostComplexStructure.toContMDiff_apply,
      ContinuousLinearMap.coe_coe] using (SymplecticForm.mem_compatibleCayleyBall.1 hηc).2 v w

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
  have h₀x := hσ.compatible_iff.mp h₀ x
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
