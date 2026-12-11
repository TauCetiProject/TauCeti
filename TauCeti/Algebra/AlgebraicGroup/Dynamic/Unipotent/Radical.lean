/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Coinvariants
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.AffineQuotient
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Preimage
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced

/-!
# The unipotent radical of a dynamic parabolic

Let `λ : 𝔾ₘ → G` be a cocharacter of a smooth affine group of finite type over a field `k`, with
dynamic parabolic `P(λ)`, dynamic unipotent subgroup `U(λ)` and dynamic Levi subgroup `Z(λ)`. The
subgroup `U(λ)` is smooth, geometrically connected and unipotent, and it is normal in `P(λ)`, as
the kernel of the limit morphism `P(λ) → Z(λ)`. It therefore lies in the `k`-unipotent radical
`R_u(P(λ))`, the greatest smooth connected normal unipotent `k`-subgroup of `P(λ)`.

The radical is computed from the Levi subgroup: `R_u(P(λ))` is the inverse image of `R_u(Z(λ))`
under the limit morphism, that is, `R_u(P(λ)) = U(λ) ⋊ R_u(Z(λ))`. Consequently `U(λ)` is the
`k`-unipotent radical of `P(λ)` exactly when the `k`-unipotent radical of `Z(λ)` is trivial, for
instance when `Z(λ)` is reductive or pseudo-reductive. In that case `Z(λ)` is a complement of
`R_u(P(λ))` in `P(λ)`: restriction to `Z(λ)` maps the functions on `P(λ)` invariant under
`R_u(P(λ))` bijectively onto the functions on `Z(λ)`.

No connectedness or reductivity of `G` is assumed, and the field is arbitrary. Without smoothness
of `G` the subgroup `U(λ)` need not be smooth, and then it does not lie in the `k`-unipotent
radical: for `G = α_p ⋊ 𝔾ₘ` in characteristic `p`, with `𝔾ₘ` scaling `α_p`, and `λ` the inclusion
of `𝔾ₘ`, one has `P(λ) = G` and `U(λ) = α_p`, while the `k`-unipotent radical of `G` is trivial.

## Main declarations

* `BialgHom.smoothUnipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal`: `U(λ)` is
  smooth with unipotent geometric points.
* `BialgHom.isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic`: `U(λ)` is a
  connected normal smooth unipotent closed subgroup of `P(λ)`.
* `BialgHom.unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_map`:
  `R_u(P(λ))` is the inverse image of `R_u(Z(λ))` under the limit morphism.
* `BialgHom.unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_iff`: `U(λ)` is
  the `k`-unipotent radical of `P(λ)` exactly when that of `Z(λ)` is trivial.
* `BialgHom.bijective_mkₐ_comp_val_coinvariants_unipotentRadicalDefiningIdeal`: if the
  `k`-unipotent radical of `Z(λ)` is trivial, then `Z(λ)` is a complement of the `k`-unipotent
  radical of `P(λ)`.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed. (2015), §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open CategoryTheory TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The dynamic unipotent subgroup of a smooth affine group of finite type over a field is
smooth, with unipotent geometric points.** -/
theorem smoothUnipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal
    [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) :
    smoothUnipotentCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H l.unipotentDefiningHopfIdeal) := by
  rw [smoothUnipotentCommHopfAlgProperty_iff]
  refine ⟨?_, fun g ↦ isUnipotentPoint_quotient_of_le_unipotent _ _ l (AlgebraicClosure k) ?_ g⟩
  · exact (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l)
  · rw [quotientPointsSubgroup_unipotentDefiningHopfIdeal]

/-- **The dynamic unipotent subgroup is a connected normal smooth unipotent closed subgroup of the
dynamic parabolic**, for a smooth affine group of finite type over a field. -/
theorem isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic
    [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) :
    HopfIdeal.IsUnipotentRadicalCandidate
      (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l))
      (l.unipotentDefiningHopfIdeal.map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
          (parabolicDefiningHopfIdeal l)).hom) := by
  -- By the third isomorphism theorem, the subgroup of `P(λ)` cut out by the image of the ideal
  -- of `U(λ)` is `U(λ)` itself.
  let e := (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
    (parabolicDefiningHopfIdeal l)).quotientIsoQuotientQuotient rfl
      (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l)
  exact .mk (isNormal_unipotentDefiningHopfIdeal_map_parabolic l)
    ((geometricallyConnectedCommHopfAlgProperty k).prop_of_iso e
      (geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l))
    ((smoothUnipotentCommHopfAlgProperty k).prop_of_iso (ObjectProperty.isoMk _ e)
      (smoothUnipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l))

/-- **The unipotent radical of a dynamic parabolic is the inverse image of the unipotent radical
of the dynamic Levi under the limit morphism**: `R_u(P(λ)) = U(λ) ⋊ R_u(Z(λ))`, for a smooth
affine group of finite type over a field. Contravariantly, the defining ideal of the
`k`-unipotent radical of `P(λ)` is the extension, along the coordinate map of the limit morphism
`P(λ) → Z(λ)`, of the defining ideal of the `k`-unipotent radical of `Z(λ)`. -/
theorem unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_map
    [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l)) =
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))).map
          (parabolicLimitToLeviCoordinateMap l).hom := by
  have : Algebra.IsGeometricallyReduced k
      (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) :=
    (geometricallyReducedCommHopfAlgProperty_of_smooth k _
      (smoothCommHopfAlgProperty_quotient_leviDefiningHopfIdeal l)).isGeometricallyReduced
  have hU := isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic l
  rw [← kernelHopfIdeal_parabolicLimitToLeviCoordinateMap] at hU
  exact FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_map_of_isUnipotentRadicalCandidate
    (Q := FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))
    (G := FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l))
    (parabolicLimitToLeviCoordinateMap l) (faithfullyFlat_parabolicLimitToLeviCoordinateMap l) hU

/-- **The dynamic unipotent subgroup is the unipotent radical of the dynamic parabolic exactly
when the unipotent radical of the dynamic Levi is trivial**, for a smooth affine group of finite
type over a field. The radicals are the `k`-unipotent radicals. -/
theorem unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_iff
    [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k) :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l)) =
        l.unipotentDefiningHopfIdeal.map
          (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
            (parabolicDefiningHopfIdeal l)).hom ↔
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
          (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) =
        HopfIdeal.augmentation k
          (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) := by
  rw [unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_map,
    ← kernelHopfIdeal_parabolicLimitToLeviCoordinateMap]
  refine ⟨fun h ↦ TauCeti.CommHopfAlgCat.eq_augmentation_of_kernelHopfIdeal_le_map _
    (faithfullyFlat_parabolicLimitToLeviCoordinateMap l) h.ge, fun h ↦ ?_⟩
  rw [h, CommHopfAlgCat.kernelHopfIdeal_def]

/-- **The dynamic Levi is a complement of the unipotent radical of the dynamic parabolic when its
own unipotent radical is trivial.** Let `G` be a smooth affine group of finite type over a field
`k` and `λ` a cocharacter such that the `k`-unipotent radical of `Z(λ)` is trivial. With `J` the
Hopf ideal of `Z(λ)` in `O(P(λ))` and `R_u(P(λ))` the `k`-unipotent radical, the composite
`O(P(λ))^{R_u(P(λ))} → O(P(λ)) → O(P(λ)) ⧸ J` is bijective: restriction to `Z(λ)` identifies the
functions on `P(λ)` invariant under `R_u(P(λ))` with the functions on `Z(λ)`. -/
theorem bijective_mkₐ_comp_val_coinvariants_unipotentRadicalDefiningIdeal
    [Algebra.Smooth k H] (l : H →ₐc[k] LaurentPolynomial k)
    (hZ : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) =
      HopfIdeal.augmentation k (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))) :
    Function.Bijective
      ((Ideal.Quotient.mkₐ k ((leviDefiningHopfIdeal l).map
          (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
            (parabolicDefiningHopfIdeal l)).hom).toIdeal).comp
        (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
          (FiniteTypeCommHopfAlgCat.quotient H
            (parabolicDefiningHopfIdeal l))).coinvariants.val) := by
  rw [(unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_iff l).mpr hZ]
  exact bijective_mkₐ_comp_val_coinvariants_unipotentDefiningHopfIdeal_map_parabolic l

end BialgHom
