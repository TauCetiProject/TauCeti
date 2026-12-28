/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Operator
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Linearization

/-!
# The normal operator under a change of the almost complex structure

Let `f : M → X` be an embedding whose tangent spaces are invariant under an almost complex structure
`J` on `X`, and let `J'` be a second almost complex structure which agrees with `J` at the points of
`f`. Then `J` and `J'` induce the same complex structure `J_N` on the normal bundle
(`TauCeti.SmoothEmbedding.normalComplexStructure_congr`), and the normal Cauchy–Riemann operators
`D_N` for `J` and `D_N'` for `J'` act on the same sections. This file computes their difference. It
is a zeroth-order operator, given by the first derivative of `J' - J` in the normal directions:

`D_N' ν (v) = D_N ν (v) - ½ J_N [(∂_ν (J' - J)) (df v)]`

(`TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_eq_sub`), where `[·]` is the class
in the normal bundle and `∂_ν` the derivative in the direction of the representative of `ν`
orthogonal to `f`. If near the point `J' = (1 + η)⁻¹ J (1 + η)` with `η` anticommuting with `J` and
zero at the point, then `∂_ν (J' - J) = 2 J ∂_ν η`, and the formula becomes

`D_N' ν (v) = D_N ν (v) + [(∂_ν η) (df v)]`

(`TauCeti.SmoothEmbedding.fiberEquiv_normalCauchyRiemannOperator_eq_add_of_one_add_mul_eq`).

In Lean the complex normal bundles for `J` and `J'` are different types, both identified with the
normal bundle by `fiberEquiv`; the formulas are stated in the normal bundle.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 (the linearized operator) and Section 3.2 (its dependence on `J`).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace SmoothEmbedding

variable {E V P H H' M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V H'} [I.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] {n : ℕ∞ω}
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  {f : SmoothEmbedding I I' n M X} {hn : n ≠ 0}
  {j : SmoothAlmostComplexStructure I M} {J J' : SmoothAlmostComplexStructure I' X}

/-- **The chart linearization under a change of the almost complex structure.** If `J'` agrees with
`J` at `f x`, the chart linearizations of `f` for `J'` and `J` in the direction of a normal section
`ν` differ by the zeroth-order term `-(∂_w (J' - J)) (df v)`, with `w` the orthogonal representative
of `ν x`. -/
theorem normalChartLinearization_sub_normalChartLinearization (x : M)
    (h : J'.toEndomorphism (f x) = J.toEndomorphism (f x))
    (ν : Π x, f.isImmersion.NormalSpace x hn) (v : TangentSpace I x) :
    f.normalChartLinearization hn j J' ν x v - f.normalChartLinearization hn j J ν x v =
      -sectionLinearization (F := V →L[ℝ] V)
        (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id
        (fun y ↦ J'.toEndomorphism y - J.toEndomorphism y) (f x)
        (f.normalRepresentative x hn (ν x)) (mfderiv I I' f x v) := by
  have hfx : MDifferentiableAt I I' f x := (f.contMDiff x).mdifferentiableAt hn
  have hu : writtenInExtChartAt I I' x f (extChartAt I x x) = extChartAt I' (f x) (f x) :=
    writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x)
  have hval : J'.inChart (f x) (extChartAt I' (f x) (f x)) =
      J.inChart (f x) (extChartAt I' (f x) (f x)) := by
    rw [J'.inChart_extChartAt_self, J.inChart_extChartAt_self, h]
  -- The two linearizations in the chart differ only in the derivative of the structure.
  have key (ξ : E → V) (w : E) :
      cauchyRiemannLinearization (j.inChart x (extChartAt I x x)) (J'.inChart (f x))
          (writtenInExtChartAt I I' x f) ξ (extChartAt I x x) w -
        cauchyRiemannLinearization (j.inChart x (extChartAt I x x)) (J.inChart (f x))
          (writtenInExtChartAt I I' x f) ξ (extChartAt I x x) w =
      -(fderiv ℝ (J'.inChart (f x)) (extChartAt I' (f x) (f x)) (ξ (extChartAt I x x))
          (fderiv ℝ (writtenInExtChartAt I I' x f) (extChartAt I x x) w) -
        fderiv ℝ (J.inChart (f x)) (extChartAt I' (f x) (f x)) (ξ (extChartAt I x x))
          (fderiv ℝ (writtenInExtChartAt I I' x f) (extChartAt I x x) w)) := by
    rw [cauchyRiemannLinearization_apply, cauchyRiemannLinearization_apply, hu, hval]
    abel
  rw [normalChartLinearization_def, normalChartLinearization_def]
  refine (key _ v).trans (congrArg Neg.neg ?_)
  rw [normalChartLift_extChartAt, hfx.fderiv_writtenInExtChartAt]
  exact congrArg (fun L : V →L[ℝ] V ↦ L (mfderiv I I' f x v))
    (SmoothAlmostComplexStructure.fderiv_inChart_sub_fderiv_inChart J J' _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

omit [I.Boundaryless] [I'.Boundaryless] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)] in
/-- **The complex normal bundle depends only on `J` along the submanifold.** If `J'` agrees with `J`
at the points of `f`, the two structures induce the same complex structure on the normal bundle. -/
theorem normalComplexStructure_congr (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (h : ∀ x, J'.toEndomorphism (f x) = J.toEndomorphism (f x))
    (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.normalComplexStructure hn J' hdim hJ' = f.normalComplexStructure hn J hdim hJ := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  exact Bundle.ContinuousComplexStructure.ext fun x v ↦ by
    rw [normalComplexStructure_apply, normalComplexStructure_apply,
      normalComplexStructureAt_congr (h x) (hJ' x) (hJ x)]

/-- **The normal operator under a change of the almost complex structure.** If `J'` agrees with `J`
at `f x`, the normal Cauchy–Riemann operators at `x` satisfy
`D_N' ν (v) = D_N ν (v) - ½ J_N [(∂_ν (J' - J)) (df v)]`. -/
theorem fiberEquiv_normalCauchyRiemannOperator_eq_sub
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (ν : Π x, f.isImmersion.NormalSpace x hn)
    {x : M} (h : J'.toEndomorphism (f x) = J.toEndomorphism (f x)) (v : TangentSpace I x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (f.normalComplexStructure hn J' hdim hJ').fiberEquiv x
        (f.normalCauchyRiemannOperator P hn j J' hdim hJ'
          (fun y ↦ ((f.normalComplexStructure hn J' hdim hJ').fiberEquiv y).symm (ν y)) x v) =
      (f.normalComplexStructure hn J hdim hJ).fiberEquiv x
          (f.normalCauchyRiemannOperator P hn j J hdim hJ
            (fun y ↦ ((f.normalComplexStructure hn J hdim hJ).fiberEquiv y).symm (ν y)) x v) -
        (2⁻¹ : ℝ) • f.normalComplexStructureAt hn J x (hJ x) (f.isImmersion.normalClass x hn
          (sectionLinearization (F := V →L[ℝ] V)
            (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id
            (fun y ↦ J'.toEndomorphism y - J.toEndomorphism y) (f x)
            (f.normalRepresentative x hn (ν x))
            (mfderiv I I' f x v))) := by
  have hL := sub_eq_iff_eq_add.1
    (normalChartLinearization_sub_normalChartLinearization (f := f) (hn := hn) (j := j) x h ν v)
  rw [fiberEquiv_normalCauchyRiemannOperator_apply, fiberEquiv_normalCauchyRiemannOperator_apply,
    normalComplexStructureAt_congr h (hJ' x) (hJ x)]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [hL, map_add, map_add, smul_add, map_neg, map_neg, smul_neg, neg_add_eq_sub]

/-- **The normal operator under a Cayley change of the almost complex structure.** Let `η` vanish at
`f x` and anticommute with `J` near `f x`, and let `(1 + η) J' = J (1 + η)` near `f x`. Then the
normal Cauchy–Riemann operators at `x` satisfy `D_N' ν (v) = D_N ν (v) + [(∂_ν η) (df v)]`. -/
theorem fiberEquiv_normalCauchyRiemannOperator_eq_add_of_one_add_mul_eq
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (hJ' : ∀ x, MapsTo (J' (f x)) (f.isImmersion.tangentRange x hn)
      (f.isImmersion.tangentRange x hn))
    (ν : Π x, f.isImmersion.NormalSpace x hn)
    {η : Cₛ^∞⟮I'; V →L[ℝ] V, fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯} {x : M}
    (h0 : η (f x) = 0)
    (hη : ∀ᶠ y in 𝓝 (f x), η y * J.toEndomorphism y = -(J.toEndomorphism y * η y))
    (hJη : ∀ᶠ y in 𝓝 (f x),
      (1 + η y) * J'.toEndomorphism y = J.toEndomorphism y * (1 + η y))
    (v : TangentSpace I x) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (f.normalComplexStructure hn J' hdim hJ').fiberEquiv x
        (f.normalCauchyRiemannOperator P hn j J' hdim hJ'
          (fun y ↦ ((f.normalComplexStructure hn J' hdim hJ').fiberEquiv y).symm (ν y)) x v) =
      (f.normalComplexStructure hn J hdim hJ).fiberEquiv x
          (f.normalCauchyRiemannOperator P hn j J hdim hJ
            (fun y ↦ ((f.normalComplexStructure hn J hdim hJ).fiberEquiv y).symm (ν y)) x v) +
        f.isImmersion.normalClass x hn
          (sectionLinearization (F := V →L[ℝ] V)
            (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id η (f x)
            (f.normalRepresentative x hn (ν x))
            (mfderiv I I' f x v)) := by
  have h : J'.toEndomorphism (f x) = J.toEndomorphism (f x) := by
    simpa [h0] using hJη.self_of_nhds
  rw [fiberEquiv_normalCauchyRiemannOperator_eq_sub hdim hJ hJ' ν h,
    SmoothAlmostComplexStructure.sectionLinearization_sub_of_one_add_mul_eq h0 hη hJη,
    sub_eq_add_neg]
  congr 1
  set L := sectionLinearization (F := V →L[ℝ] V)
    (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id η (f x)
    (f.normalRepresentative x hn (ν x))
  -- `[J u] = J_N [u]`, and `J_N² = -1`.
  have hJL : f.isImmersion.normalClass x hn (((2 : ℝ) • (J.toEndomorphism (f x)).comp L)
      (mfderiv I I' f x v)) = (2 : ℝ) • f.normalComplexStructureAt hn J x (hJ x)
        (f.isImmersion.normalClass x hn (L (mfderiv I I' f x v))) := by
    rw [normalComplexStructureAt_normalClass, ← map_smul, smul_apply,
      ContinuousLinearMap.comp_apply]
  rw [hJL, map_smul, normalComplexStructureAt_normalComplexStructureAt, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul, neg_neg]

end SmoothEmbedding

end TauCeti
