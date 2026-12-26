/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Addition
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.CurveDifference

/-!
# The Abel morphisms and addition of divisors

Let `f : X ⟶ S` be a smooth proper geometrically connected family of curves. The Abel morphism of
degree `d` sends a relative effective divisor `D` of degree `d` to the class of `𝒪(D)` in
`Picᵈ_{X/S}`. Since `𝒪(D + E) = 𝒪(D) ⊗ 𝒪(E)`, the Abel morphisms carry the addition of divisors
`Divᵐ ×_S Divⁿ ⟶ Divᵐ⁺ⁿ` to the addition of classes `Picᵐ ×_S Picⁿ ⟶ Picᵐ⁺ⁿ`.

The addition of a point of the curve to a divisor is carried in the same way to the addition of the
class of the point, given by the section-free Abel morphism `X ⟶ Pic¹_{X/S}`
(`abelMorphismToPicardComponent`).

## Main declarations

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

section Sum

variable {m n : ℕ} {M N P : Over S}
  (em : (relativeEffectiveCartierDegreeSubfunctor f m).toFunctor.RepresentableBy M)
  (en : (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy N)
  (ep : (relativeEffectiveCartierDegreeSubfunctor f (m + n)).toFunctor.RepresentableBy P)
  [HasPicardComponent f m] [HasPicardComponent f n] [HasPicardComponent f ((m + n : ℕ) : ℤ)]

/-- **The Abel morphisms carry sums of divisors to sums of classes.** The class of the sum of two
divisors of degrees `m` and `n` is the sum of their classes in `Picᵐ⁺ⁿ_{X/S}`. -/
theorem effectiveCartierSum_comp_abelMorphismOfDegree :
    em.effectiveCartierSum en ep ≫
        abelMorphismOfDegree f ep (picardComponentRepresentableBy f ((m + n : ℕ) : ℤ)) =
      (abelMorphismOfDegree f em (picardComponentRepresentableBy f m) ⊗ₘ
          abelMorphismOfDegree f en (picardComponentRepresentableBy f n)) ≫
        picardComponentAdd f m n ((m + n : ℕ) : ℤ) (Nat.cast_add m n).symm := by
  refine (picardComponentRepresentableBy f ((m + n : ℕ) : ℤ)).homEquiv.injective (Subtype.ext ?_)
  rw [homEquiv_comp_abelMorphismOfDegree_val, em.homEquiv_effectiveCartierSum_val en ep, map_mul,
    relativePicardToFppfSheafOfMul_app_mul, ← lift_fst_comp_snd_comp,
    picardComponentRepresentableBy_homEquiv_add_val, homEquiv_comp_abelMorphismOfDegree_val,
    homEquiv_comp_abelMorphismOfDegree_val]

end Sum

/-- **Adding a point to a divisor adds its class.** The class of the sum of a divisor of degree `d`
and a point of the curve is the sum of the class of the divisor and the class of the point. -/
theorem effectiveCartierAddition_comp_abelMorphismOfDegree {d : ℕ} {D D' : Over S}
    (e : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D)
    (e' : (relativeEffectiveCartierDegreeSubfunctor f (d + 1)).toFunctor.RepresentableBy D')
    [HasPicardComponent f d] [HasPicardComponent f 1] [HasPicardComponent f ((d + 1 : ℕ) : ℤ)] :
    e.effectiveCartierAddition e' ≫
        abelMorphismOfDegree f e' (picardComponentRepresentableBy f ((d + 1 : ℕ) : ℤ)) =
      (abelMorphismOfDegree f e (picardComponentRepresentableBy f d) ⊗ₘ
          abelMorphismToPicardComponent f) ≫
        picardComponentAdd f d 1 ((d + 1 : ℕ) : ℤ) (Nat.cast_succ d).symm := by
  refine (picardComponentRepresentableBy f ((d + 1 : ℕ) : ℤ)).homEquiv.injective (Subtype.ext ?_)
  rw [homEquiv_comp_abelMorphismOfDegree_val, e.homEquiv_effectiveCartierAddition_val e', map_mul,
    relativePicardToFppfSheafOfMul_app_mul, ← lift_fst_comp_snd_comp,
    picardComponentRepresentableBy_homEquiv_add_val, homEquiv_comp_abelMorphismOfDegree_val,
    picardComponentRepresentableBy_homEquiv_comp_abelMorphismToPicardComponent_val,
    abelMapToPicFppf_app_eq_relativePicardToFppfSheafOfMul, abelMapMonoidHom_apply,
    abelMapMonoidHom_apply]

end

end TauCeti.AlgebraicGeometry
