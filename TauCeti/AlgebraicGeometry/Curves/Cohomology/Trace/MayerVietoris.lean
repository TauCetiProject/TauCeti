/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Trace.Connected
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Trace.MayerVietoris
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# The ground-field residue trace of a Mayer–Vietoris class

Let `X` be a connected smooth proper curve over a field `k`. Its global functions form a field
`k' = Γ(X, 𝒪_X)`, finite and separable over `k`, and the ground-field residue trace
`H¹(X, Ω_{X/k}) ⟶ k` is the residue trace of `X` over `k'`, after the identification
`Ω_{X/k} ≅ Ω_{X/k'}`, followed by the field trace `Tr_{k'/k}`
(`TauCeti.AlgebraicGeometry.relativeDifferentialsResidueTraceOverGroundFieldOfConnected`).

For two open subsets `U` and `V` covering `X` and a differential `ω` on `U ∩ V`, the
identification `Ω_{X/k} ≅ Ω_{X/k'}` carries the Mayer–Vietoris class of `ω` to the Mayer–Vietoris
class of the image of `ω`. Hence, if `U ∩ V` is nonempty, the ground-field trace of the class of
`ω` is `Tr_{k'/k}` of the sum of the residues over `k'` of `ω` at the points outside `V`. In
particular, if `U ∩ V` is nonempty and at each point `y` outside `V` the residue field is separable
over `k'` and `ω = (a / f) df` for a function `f` of order `1` at `y` and a function `a` regular at
`y`, the ground-field trace of the class of `ω` is `Tr_{k'/k} (∑_y Tr_{κ(y)/k'} a(y))`. The same
holds, again for `U ∩ V` nonempty, for the image in `H¹(X, Ω_{X/k})` of a connecting class with
given lifts on `U` and `V`, where `ω` is the image of the section on `U ∩ V` that maps to the
difference of the lifts.

## Main results

* `relativeDifferentialsResidueTraceOverGroundFieldOfConnected_mayerVietorisBoundaryLinear`: the
  ground-field trace of the Mayer–Vietoris class of `ω` is the field trace of the trace over the
  constants of the Mayer–Vietoris class of the image of `ω` in `Ω_{X/k'}`.
* `relativeDifferentialsResidueTraceOverGroundFieldOfConnected_cohomologyMap_cohomologyδ`: the
  same for the image in `H¹(X, Ω_{X/k})` of a connecting class with given local lifts.
* `relativeDifferentialsResidueTraceOverGroundFieldOfConnected_mayerVietorisBoundaryLinear_of_eq`:
  for `U ∩ V` nonempty and a differential with simple poles outside `V`, at points with residue
  field separable over the constants, the ground-field trace of its Mayer–Vietoris class is the
  field trace of the sum of the traces of its residues.

## References

* J.-P. Serre, *Algebraic Groups and Class Fields*, Chapter II, for the
  pairing by residues.
* J. Tate, *Residues of differentials on curves*, Ann. Sci. École Norm. Sup. (4) 1 (1968),
  Sections 3–4, in particular Section 3, Definition, p. 154, for the residue at a closed point.
* The Stacks Project, Tag 0BS2, for the duality trace.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [ConnectedSpace X]

/-- **The ground-field trace of a Mayer–Vietoris class.** Let `X` be a connected smooth proper
curve over a field `k`, with field of constants `k' = Γ(X, 𝒪_X)`, and let `U` and `V` be open
subsets covering `X`. For a differential `ω` on `U ∩ V`, the ground-field residue trace of the
Mayer–Vietoris class of `ω` is the trace `Tr_{k'/k}` of the residue trace over `k'` of the
Mayer–Vietoris class of the image of `ω` under `Ω_{X/k} ≅ Ω_{X/k'}`. -/
theorem relativeDifferentialsResidueTraceOverGroundFieldOfConnected_mayerVietorisBoundaryLinear
    (U V : X.Opens) (hUV : U ⊔ V = ⊤) (ω : Γ(X.relativeDifferentials k, U ⊓ V)) :
    letI := curveConstantsField k X
    letI := curveConstantsAlgebra k X
    letI := curveConstantsOver X
    haveI := finite_curveConstants k X
    relativeDifferentialsResidueTraceOverGroundFieldOfConnected
        (mayerVietorisBoundaryLinear (X.relativeDifferentials k) U V hUV ω) =
      Algebra.trace k Γ(X, ⊤) (relativeDifferentialsCurveConstantsResidueTrace k X
        (mayerVietorisBoundaryLinear (X.relativeDifferentials Γ(X, ⊤)) U V hUV
          ((relativeDifferentialsCurveConstantsIso k X).hom.app (U ⊓ V) ω))) := by
  rw [relativeDifferentialsResidueTraceOverGroundFieldOfConnected_apply,
    cohomologyRelativeDifferentialsCurveConstantsLinearEquiv_def,
    Scheme.Modules.cohomologyBaseLinearEquivOfIso_apply,
    Scheme.Modules.cohomologyMapBaseLinear_apply, ← cohomologyMapLinear_apply,
    mayerVietorisBoundaryLinear_naturality]

/-- **The ground-field trace of a connecting class.** Let `X` be a connected smooth proper curve
over a field `k`, with field of constants `k' = Γ(X, 𝒪_X)`, let `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` be a
short exact sequence of modules on `X`, and `φ : M₁ ⟶ Ω_{X/k}` a morphism. Let `U` and `V` be
open subsets covering `X`, let `p` be a global section of `M₃` with lifts `qU` on `U` and `qV` on
`V`, and `s` a section of `M₁` on `U ∩ V` whose image in `M₂` is the difference of the two lifts.
Then the ground-field residue trace of the image under `φ` of the connecting class of `p` is the
trace `Tr_{k'/k}` of the residue trace over `k'` of the Mayer–Vietoris class of the image of
`φ(s)` under `Ω_{X/k} ≅ Ω_{X/k'}`. The statement and its proof follow
`relativeDifferentialsResidueTrace_cohomologyMap_cohomologyδ`, the case where `k` is the field of
constants. -/
theorem relativeDifferentialsResidueTraceOverGroundFieldOfConnected_cohomologyMap_cohomologyδ
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (φ : S.X₁ ⟶ X.relativeDifferentials k)
    (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (s : Γ(S.X₁, U ⊓ V)) (p : Γ(S.X₃, ⊤)) (qU : Γ(S.X₂, U)) (qV : Γ(S.X₂, V))
    (hU : S.g.app U qU = S.X₃.presheaf.map U.leTop.op p)
    (hV : S.g.app V qV = S.X₃.presheaf.map V.leTop.op p)
    (hs : S.f.app (U ⊓ V) s = mayerVietorisSectionsDifference S.X₂ U V (qU, qV)) :
    letI := curveConstantsField k X
    letI := curveConstantsAlgebra k X
    letI := curveConstantsOver X
    haveI := finite_curveConstants k X
    relativeDifferentialsResidueTraceOverGroundFieldOfConnected
        (Scheme.Modules.cohomologyMap φ 1 (Scheme.Modules.cohomologyδ hS 0 1 rfl
          ((Scheme.Modules.cohomologyZeroEquiv S.X₃).symm p))) =
      Algebra.trace k Γ(X, ⊤) (relativeDifferentialsCurveConstantsResidueTrace k X
        (mayerVietorisBoundaryLinear (X.relativeDifferentials Γ(X, ⊤)) U V hUV
          ((relativeDifferentialsCurveConstantsIso k X).hom.app (U ⊓ V)
            (φ.app (U ⊓ V) s)))) := by
  rw [← mayerVietorisBoundaryLinear_eq_cohomologyδ hS U V hUV s p qU qV hU hV hs,
    ← Scheme.Modules.coe_cohomologyMapLinear, mayerVietorisBoundaryLinear_naturality,
    relativeDifferentialsResidueTraceOverGroundFieldOfConnected_mayerVietorisBoundaryLinear]

/-- **The ground-field trace of a Mayer–Vietoris class with simple poles.** Let `X` be a
connected smooth proper curve over a field `k`, with field of constants `k' = Γ(X, 𝒪_X)`, let
`U` and `V` be open subsets covering `X` with `U ∩ V` nonempty, and `ω` a differential on
`U ∩ V`. Suppose that at each codimension-one point `y` outside `V` the residue field of `y` is
separable over `k'` and the image of `ω` in `Ω_{X/k'}` is `(a_y / f_y) df_y`, for a rational
function `f_y` of order `1` at `y` and a germ `a_y` at `y`. Then the ground-field residue trace of
the Mayer–Vietoris class of `ω` is `Tr_{k'/k} (∑_y Tr_{κ(y)/k'} a_y(y))`, the sum being over the
points outside `V`. -/
theorem
    relativeDifferentialsResidueTraceOverGroundFieldOfConnected_mayerVietorisBoundaryLinear_of_eq
    (U V : X.Opens) [Nonempty (U ⊓ V : X.Opens)] (hUV : U ⊔ V = ⊤)
    (ω : Γ(X.relativeDifferentials k, U ⊓ V)) :
    haveI := Scheme.IsCurveOver.of_smooth_of_connected k X
    letI := curveConstantsField k X
    letI := curveConstantsAlgebra k X
    letI := curveConstantsOver X
    letI := Scheme.functionFieldBaseAlgebra Γ(X, ⊤) X
    haveI := finite_curveConstants k X
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    ∀ (f : CodimensionOnePoint X → X.functionField)
      (a : ∀ y : CodimensionOnePoint X, X.presheaf.stalk (y : X)),
      (∀ y : CodimensionOnePoint X, (y : X) ∉ V →
        Algebra.IsSeparable Γ(X, ⊤) (X.residueField (y : X))) →
      (∀ y : CodimensionOnePoint X, (y : X) ∉ V → X.ord (f y) (y : X) = 1) →
      (∀ y : CodimensionOnePoint X, (y : X) ∉ V →
        rationalDifferential Γ(X, ⊤) (U ⊓ V)
            ((relativeDifferentialsCurveConstantsIso k X).hom.app (U ⊓ V) ω) =
          (algebraMap (X.presheaf.stalk (y : X)) X.functionField (a y) * (f y)⁻¹) •
            KaehlerDifferential.D Γ(X, ⊤) X.functionField (f y)) →
      relativeDifferentialsResidueTraceOverGroundFieldOfConnected
          (mayerVietorisBoundaryLinear (X.relativeDifferentials k) U V hUV ω) =
        Algebra.trace k Γ(X, ⊤) (∑ᶠ (y : CodimensionOnePoint X) (_ : (y : X) ∉ V),
          Algebra.trace Γ(X, ⊤) (X.residueField (y : X)) (X.residue (y : X) (a y))) := by
  intro f a hsep hf hω
  have := Scheme.IsCurveOver.of_smooth_of_connected k X
  let _ := curveConstantsField k X
  let _ := curveConstantsOver X
  have := isCurveOver_curveConstants k X
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  have := Scheme.IsCurveOver.isNoetherian Γ(X, ⊤) X
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of Γ(X, ⊤)))
  have := isDiscreteValuationRing_stalk_of_smooth k (X := X)
  have := isInvertible_relativeDifferentials_curveConstants k X
  have hF := Scheme.IsCurveOver.isFunctionField (k := Γ(X, ⊤)) (X := X)
  have hk := isIntegrallyClosedIn_curveConstants k X
  have hex := Scheme.IsCurveOver.valuativeCriterion_existence Γ(X, ⊤) X
  have hdim := Scheme.IsCurveOver.coheight_le_one (k := Γ(X, ⊤)) (X := X)
  rw [relativeDifferentialsResidueTraceOverGroundFieldOfConnected_mayerVietorisBoundaryLinear,
    relativeDifferentialsCurveConstantsResidueTrace_eq k X hF hk hex hdim,
    relativeDifferentialsResidueTrace_mayerVietorisBoundaryLinear_of_eq_mul_inv_smul_D hex hdim
      hF hk U V hUV _ f a hsep hf hω]

end TauCeti.AlgebraicGeometry
