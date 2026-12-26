/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Projections
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

/-!
# Fine moduli schemes of étale moduli problems are smooth curves

Let `B` be a scheme, and let a relatively representable étale moduli problem over `Ell/B` be
represented by an elliptic curve over a scheme `M`. This file proves that `M` is smooth of relative
dimension one over `B` (`ModuliProblem.RelRepData.smoothOfRelativeDimension_one_structureMap`). In
particular, for `N ≥ 4` invertible on `B`, the fine moduli scheme `Y₁(N)` is smooth of relative
dimension one over `B` (`EllObj.smoothOfRelativeDimension_one_yOne_structureMap`).

The proof compares the problem with the moduli problem of Tate points, the sections `P` with `P`,
`2P` and `3P` nowhere zero, which is represented by the universal Tate normal form over
`B × Spec ℤ[A, B][Δ⁻¹]` (`ModuliProblem.tatePointRepresentableBy`). The scheme `V` of pairs of a
Tate point and a structure of the given problem has two descriptions. Forgetting the structure, `V`
is étale over `B × Spec ℤ[A, B][Δ⁻¹]`, which has relative dimension two over `B`. Forgetting the
Tate point, `V` is the Tate locus of the universal curve over `M`, an open subscheme of an elliptic
curve, so smooth of relative dimension one over `M`, and surjective because every elliptic curve
over an algebraically closed field has a Tate point. Hence `M` has relative dimension one
(`SmoothOfRelativeDimension.of_comp_surjective`).

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.smoothOfRelativeDimension_one_structureMap`:
  an object representing a relatively representable étale moduli problem over `Ell/B` is smooth of
  relative dimension one over `B`.
* `TauCeti.AlgebraicGeometry.EllObj.smoothOfRelativeDimension_one_yOne_structureMap`: for `N ≥ 4`
  invertible on `B`, `Y₁(N)` is smooth of relative dimension one over `B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 4.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace ModuliProblem

variable {B : Scheme.{u}}

/-- **The fine moduli scheme of an étale moduli problem is a smooth curve.** If a moduli problem
over `Ell/B` is relatively representable and étale, and is represented by an elliptic curve over a
scheme `M`, then `M` is smooth of relative dimension one over `B`. -/
theorem RelRepData.smoothOfRelativeDimension_one_structureMap {P : ModuliProblem B}
    (D : P.RelRepData) (hD : D.HasProperty @Etale) {U : EllObj B} (R : P.RepresentableBy U) :
    SmoothOfRelativeDimension 1 U.structureMap := by
  -- Let `V` be the scheme of pairs of a Tate point and a `P`-structure, represented by the
  -- universal curve over the base of `U`, pulled back to the Tate locus `W` of that curve.
  let D' := tatePointRelRepData B
  let W := D'.rep U
  let S := D'.tensorRepresentableBy R
  let V := U.baseChangeFunctor.obj W
  -- Forgetting the `P`-structure, `V` is étale over the universal Tate normal form, of relative
  -- dimension two over `B`, so `V` has relative dimension two over `B`.
  let a : V ⟶ EllObj.universalTate B :=
    (tatePointRepresentableBy B).homEquiv.symm (S.homEquiv (𝟙 V)).1
  have : Etale a.base := D.mem_base_of_forget_snd (tatePointRepresentableBy B) S a
    (Equiv.apply_symm_apply _ _) (D.hasProperty_iff.mp hD _)
  have h2 : SmoothOfRelativeDimension (0 + 2) (a.base ≫ (EllObj.universalTate B).structureMap) :=
    inferInstance
  rw [a.base_structureMap, EllObj.baseChangeFunctor_obj_structureMap] at h2
  -- the numerals `0 + 2` and `1 + 1` are equal by evaluation
  have : SmoothOfRelativeDimension (1 + 1) (W.hom ≫ U.structureMap) := h2
  -- Forgetting the Tate point, `V` is the Tate locus `W`, smooth of relative dimension one and
  -- surjective over the base of `U`.
  have : SmoothOfRelativeDimension 1 W.hom :=
    D'.hasProperty_iff.mp hasProperty_smoothOfRelativeDimension_tatePointRelRepData _
  have : Surjective W.hom := D'.hasProperty_iff.mp hasProperty_surjective_tatePointRelRepData _
  have : Smooth W.hom := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (W.hom ≫ U.structureMap) := SmoothOfRelativeDimension.smooth (1 + 1) _
  have : LocallyOfFinitePresentation U.structureMap := .of_comp_surjective W.hom _
  exact SmoothOfRelativeDimension.of_comp_surjective (m := 1) W.hom U.structureMap

end ModuliProblem

namespace EllObj

variable (B : Scheme.{u}) (N : ℕ) [NeZero N]

/-- **`Y₁(N)` is a relative curve.** For `N ≥ 4` invertible on `B`, the structure morphism of the
fine moduli scheme `Y₁(N)` to `B` is smooth of relative dimension one: every fibre of `Y₁(N)` over
`B` is a smooth scheme of pure dimension one. For example `Y₁(N)` is a smooth affine curve over
`ℤ[1/N]`. -/
theorem smoothOfRelativeDimension_one_yOne_structureMap
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    SmoothOfRelativeDimension 1 (yOne B N).structureMap :=
  ModuliProblem.gammaOneNaiveRelRepData.smoothOfRelativeDimension_one_structureMap
    (ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData hN)
    (ModuliProblem.gammaOneNaiveRepresentableBy h4)

/-- **`Y₁(N)` is smooth over `B`.** For `N ≥ 4` invertible on `B`, the structure morphism of the
fine moduli scheme `Y₁(N)` to `B` is smooth; for example `Y₁(N)` is smooth over `ℤ[1/N]`. -/
theorem smooth_yOne_structureMap (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    Smooth (yOne B N).structureMap :=
  have := smoothOfRelativeDimension_one_yOne_structureMap B N hN h4
  SmoothOfRelativeDimension.smooth 1 _

end EllObj

end TauCeti.AlgebraicGeometry
