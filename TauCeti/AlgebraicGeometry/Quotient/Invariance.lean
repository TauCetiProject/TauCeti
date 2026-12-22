/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
public import TauCeti.AlgebraicGeometry.Quotient.ComoduleAlgebra

/-!
# The affine quotient morphism is constant on orbits

Let `G = Spec H` act on `X = Spec A` over `Spec R`, by a coaction of `H` on `A`. The quotient
morphism `X ⟶ X // G = Spec A^{co H}` sends a point `x` of `X` and each translate `g • x` to the
same point of `X // G`, for points with values in any scheme over `Spec R`.

The action is `TauCeti.ComoduleAlgebra.specModObj`, the left action `g • x = x · g⁻¹` of the right
coaction.

## Main results

* `TauCeti.ComoduleAlgebra.AffineQuotient.smul_overProjection`: the statement for morphisms over
  `Spec R`.
* `TauCeti.ComoduleAlgebra.AffineQuotient.smul_left_projection`: the statement for the morphisms of
  schemes.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 0, §1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.ComoduleAlgebra.AffineQuotient

universe u

/-- The affine group scheme `G = Spec H` over `Spec R`. -/
local notation "𝐆[" R ", " H "]" =>
  Grp.X (Functor.obj (hopfSpec (CommRingCat.of R)) (op (CommHopfAlgCat.of R H)))

/-- The affine scheme `X = Spec A` over `Spec R`. -/
local notation "𝐗[" R ", " A "]" =>
  Functor.obj (algSpec (CommRingCat.of R)) (op (CommAlgCat.of R A))

attribute [local instance] specModObj

variable {R H A : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The quotient morphism over `Spec R` is invariant: a translate `g • x` of a point `x` of `X` with
values in any scheme `T` over `Spec R` has the same image in `X // G` as `x`. -/
@[reassoc (attr := simp)]
theorem smul_overProjection {T : Over (Spec (CommRingCat.of R))} (g : T ⟶ 𝐆[R, H])
    (x : T ⟶ 𝐗[R, A]) : (g • x) ≫ overProjection R H A = x ≫ overProjection R H A := by
  have h₁ : (CommAlgCat.ofHom (coactAlgHom R H A)).op ≫
        (CommAlgCat.ofHom (coinvariants R H A).val).op =
      fst (op (CommAlgCat.of R A)) (op (CommAlgCat.of R H)) ≫
        (CommAlgCat.ofHom (coinvariants R H A).val).op := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    ext a
    simpa using mem_coinvariants.1 a.property
  have h₂ := congrArg (· ≫ overProjection R H A) (specModObj_smul R H A)
  simp only [overProjection_def, Category.assoc, ← Functor.map_comp, h₁, lift_fst_assoc] at h₂
  rw [Functor.map_comp, Functor.Monoidal.μ_snd_assoc] at h₂
  rw [Hom.smul_def, Category.assoc, overProjection_def]
  exact (congrArg (lift g x ≫ ·) h₂).trans (lift_snd_assoc g x _)

/-- **The quotient morphism is constant on orbits**: a translate `g • x` of a point `x` of `X` with
values in any scheme `T` has the same image in `X // G` as `x`. -/
@[reassoc (attr := simp)]
theorem smul_left_projection {T : Over (Spec (CommRingCat.of R))} (g : T ⟶ 𝐆[R, H])
    (x : T ⟶ 𝐗[R, A]) : (g • x).left ≫ projection R H A = x.left ≫ projection R H A := by
  rw [← overProjection_left]
  exact congrArg Over.Hom.left (smul_overProjection g x)

end TauCeti.ComoduleAlgebra.AffineQuotient
