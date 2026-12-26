/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Addition
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
import TauCeti.AlgebraicGeometry.PicardFunctor.MultiplicativeAbel

/-!
# The Abel morphisms and addition of divisors

Let `f : X ⟶ S` be a smooth proper geometrically connected family of curves. The Abel morphism of
degree `d` sends a relative effective divisor `D` of degree `d` to the class of `𝒪(D)` in
`Picᵈ_{X/S}`. Since `𝒪(D + E) = 𝒪(D) ⊗ 𝒪(E)`, the Abel morphisms carry the addition of divisors
`Divᵐ ×_S Divⁿ ⟶ Divᵐ⁺ⁿ` to the addition of classes `Picᵐ ×_S Picⁿ ⟶ Picᵐ⁺ⁿ`.

The case `n = 1`, where `Div¹` is represented by the curve itself, adds a point of the curve to a
divisor.

## Main declarations

* `TauCeti.AlgebraicGeometry.val_homEquiv_comp_abelMorphismOfDegree`: the class in the relative
  Picard sheaf of a point of `Picᵈ_{X/S}` which comes from a divisor;
* `TauCeti.AlgebraicGeometry.effectiveCartierSum_comp_abelMorphismOfDegree`: the Abel morphisms
  carry sums of divisors to sums of classes;
* `TauCeti.AlgebraicGeometry.effectiveCartierAddition_comp_abelMorphismOfDegree`: the same for the
  sum of a divisor and a point.

## References

* The Stacks Project, Tags 0B9I and 0B9J, for the addition of divisors.
-/

public section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

/-- The class in the relative Picard sheaf of the image under the Abel morphism of a point `q` of a
scheme representing the divisors of degree `d` is the class of the divisor represented by `q`. -/
theorem val_homEquiv_comp_abelMorphismOfDegree {d : ℕ} {D P T : Over S}
    (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)
    (rP : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) (q : T ⟶ D) :
    (rP.homEquiv (q ≫ abelMorphismOfDegree f rD rP)).val =
      (relativePicardToFppfSheafOfMul f).app (op T)
        (abelMapMonoidHom f (op T) (rD.homEquiv q).val) := by
  rw [homEquiv_comp_abelMorphismOfDegree, abelMapMonoidHom_apply]
  exact abelMapOfDegreeToPicardDegreeFppf_app_val f (rD.homEquiv q)

section Sum

variable {m n : ℕ} {M N P : Over S}
  (em : (relativeEffectiveCartierDegreeSubfunctor f m).toFunctor.RepresentableBy M)
  (en : (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy N)
  (ep : (relativeEffectiveCartierDegreeSubfunctor f (m + n)).toFunctor.RepresentableBy P)
  [HasPicardComponent f m] [HasPicardComponent f n] [HasPicardComponent f ((m + n : ℕ) : ℤ)]

/-- A morphism `s : M ×_S N ⟶ P` between schemes representing divisors which multiplies the
ideals is carried by the Abel morphisms to the addition of classes. -/
private theorem comp_abelMorphismOfDegree_of_val_mul (s : M ⊗ N ⟶ P)
    (hs : (ep.homEquiv s).val = (em.homEquiv (fst M N)).val * (en.homEquiv (snd M N)).val) :
    s ≫ abelMorphismOfDegree f ep (picardComponentRepresentableBy f ((m + n : ℕ) : ℤ)) =
      (abelMorphismOfDegree f em (picardComponentRepresentableBy f m) ⊗ₘ
          abelMorphismOfDegree f en (picardComponentRepresentableBy f n)) ≫
        picardComponentAdd f m n ((m + n : ℕ) : ℤ) (Nat.cast_add m n).symm := by
  refine (picardComponentRepresentableBy f ((m + n : ℕ) : ℤ)).homEquiv.injective (Subtype.ext ?_)
  rw [val_homEquiv_comp_abelMorphismOfDegree, hs, map_mul,
    relativePicardToFppfSheafOfMul_app_mul, ← lift_fst_comp_snd_comp,
    picardComponentRepresentableBy_homEquiv_add_val, val_homEquiv_comp_abelMorphismOfDegree,
    val_homEquiv_comp_abelMorphismOfDegree]

/-- **The Abel morphisms carry sums of divisors to sums of classes.** The class of the sum of two
divisors of degrees `m` and `n` is the sum of their classes in `Picᵐ⁺ⁿ_{X/S}`. -/
theorem effectiveCartierSum_comp_abelMorphismOfDegree :
    em.effectiveCartierSum en ep ≫
        abelMorphismOfDegree f ep (picardComponentRepresentableBy f ((m + n : ℕ) : ℤ)) =
      (abelMorphismOfDegree f em (picardComponentRepresentableBy f m) ⊗ₘ
          abelMorphismOfDegree f en (picardComponentRepresentableBy f n)) ≫
        picardComponentAdd f m n ((m + n : ℕ) : ℤ) (Nat.cast_add m n).symm :=
  comp_abelMorphismOfDegree_of_val_mul f em en ep _ (em.homEquiv_effectiveCartierSum_val en ep)

end Sum

/-- **Adding a point to a divisor adds its class.** The class of the sum of a divisor of degree `d`
and a point of the curve is the sum of the class of the divisor and the class of the point. -/
theorem effectiveCartierAddition_comp_abelMorphismOfDegree {d : ℕ} {D D' : Over S}
    (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)
    (e' : (relativeEffectiveCartierDegreeSubfunctor f (d + 1)).toFunctor.RepresentableBy D')
    [HasPicardComponent f d] [HasPicardComponent f (1 : ℕ)]
    [HasPicardComponent f ((d + 1 : ℕ) : ℤ)] :
    e.effectiveCartierAddition e' ≫
        abelMorphismOfDegree f e' (picardComponentRepresentableBy f ((d + 1 : ℕ) : ℤ)) =
      (abelMorphismOfDegree f e (picardComponentRepresentableBy f d) ⊗ₘ
          abelMorphismOfDegree f (curveDegreeOneRepresentableBy f)
            (picardComponentRepresentableBy f (1 : ℕ))) ≫
        picardComponentAdd f d (1 : ℕ) ((d + 1 : ℕ) : ℤ) (Nat.cast_add d 1).symm := by
  refine comp_abelMorphismOfDegree_of_val_mul f e (curveDegreeOneRepresentableBy f) e' _ ?_
  rw [e.homEquiv_effectiveCartierAddition_val e', curveDegreeOneRepresentableBy_homEquiv]
  exact congrArg _ (graphDivisorDegreeOne_app_apply_val f _).symm

end

end TauCeti.AlgebraicGeometry
