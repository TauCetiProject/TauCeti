/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Coinvariants
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.AffineQuotient
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic

/-!
# The unipotent radical of a dynamic parabolic

Let `λ : 𝔾ₘ → G` be a cocharacter of an affine group of finite type over a field `k`, with dynamic
parabolic `P(λ)`, dynamic unipotent subgroup `U(λ)` and dynamic Levi subgroup `Z(λ)`. Suppose that
`U(λ)` is smooth. This holds if `G` is smooth, by the instance
`BialgHom.smooth_quotient_unipotentDefiningHopfIdeal`. The subgroup `U(λ)` is geometrically
connected and unipotent, and it is normal in `P(λ)`, as the kernel of the limit morphism
`P(λ) → Z(λ)`. It therefore lies in the `k`-unipotent radical `R_u(P(λ))`, the greatest smooth
connected normal unipotent `k`-subgroup of `P(λ)`.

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

* `BialgHom.isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic`: `U(λ)` is a
  connected normal smooth unipotent closed subgroup of `P(λ)`.
* `BialgHom.isUnipotentRadicalCandidate_kernelHopfIdeal_parabolicLimitToLeviCoordinateMap`: the
  same statement for `U(λ)` presented as the kernel of the limit morphism `P(λ) → Z(λ)`.
* `BialgHom.unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_map`:
  `R_u(P(λ))` is the inverse image of `R_u(Z(λ))` under the limit morphism.
* `BialgHom.unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_iff`: `U(λ)` is
  the `k`-unipotent radical of `P(λ)` exactly when that of `Z(λ)` is trivial.
* `BialgHom.unipotentRadical_parabolicDefiningHopfIdeal_eq_iff`: the same statement for closed
  subgroups of `G`.
* `BialgHom.unipotentRadical_parabolicDefiningHopfIdeal_eq_of_reductive`: if `Z(λ)` is reductive,
  then `U(λ)` is the `k`-unipotent radical of `P(λ)`.
* `BialgHom.isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal_map_parabolic`: if the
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

/-- **The dynamic unipotent subgroup is a connected normal smooth unipotent closed subgroup of the
dynamic parabolic**, for an affine group of finite type over a field, if it is smooth. -/
theorem isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic
    (l : H →ₐc[k] LaurentPolynomial k)
    [Algebra.Smooth k (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] :
    HopfIdeal.IsUnipotentRadicalCandidate
      (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l))
      (l.unipotentDefiningHopfIdeal.map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
          (parabolicDefiningHopfIdeal l)).hom) :=
  .of_isNormal_map_mkQuotient (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l)
    (isNormal_unipotentDefiningHopfIdeal_map_parabolic l)
    (geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l)
    (smoothUnipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal l)

/-- **The kernel of the limit morphism `P(λ) → Z(λ)` is a connected normal smooth unipotent closed
subgroup of the dynamic parabolic**, for an affine group of finite type over a field such that the
dynamic unipotent subgroup `U(λ)` is smooth: that kernel is `U(λ)`. -/
theorem isUnipotentRadicalCandidate_kernelHopfIdeal_parabolicLimitToLeviCoordinateMap
    (l : H →ₐc[k] LaurentPolynomial k)
    [Algebra.Smooth k (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] :
    HopfIdeal.IsUnipotentRadicalCandidate
      (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l))
      (CommHopfAlgCat.kernelHopfIdeal (parabolicLimitToLeviCoordinateMap l)) := by
  rw [kernelHopfIdeal_parabolicLimitToLeviCoordinateMap]
  exact isUnipotentRadicalCandidate_unipotentDefiningHopfIdeal_map_parabolic l

/-- **The unipotent radical of a dynamic parabolic is the inverse image of the unipotent radical of
the dynamic Levi under the limit morphism**: `R_u(P(λ)) = U(λ) ⋊ R_u(Z(λ))`, for an affine group of
finite type over a field such that `U(λ)` is smooth. Contravariantly, the defining ideal of the
`k`-unipotent radical of `P(λ)` is the extension, along the coordinate map of the limit morphism
`P(λ) → Z(λ)`, of the defining ideal of the `k`-unipotent radical of `Z(λ)`. -/
theorem unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_map
    (l : H →ₐc[k] LaurentPolynomial k)
    [Algebra.Smooth k (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l)) =
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))).map
          (parabolicLimitToLeviCoordinateMap l).hom :=
  FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_map_of_isUnipotentRadicalCandidate
    (Q := FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))
    (G := FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l))
    (parabolicLimitToLeviCoordinateMap l) (faithfullyFlat_parabolicLimitToLeviCoordinateMap l)
    (isUnipotentRadicalCandidate_kernelHopfIdeal_parabolicLimitToLeviCoordinateMap l)

/-- **The dynamic unipotent subgroup is the unipotent radical of the dynamic parabolic exactly when
the unipotent radical of the dynamic Levi is trivial**, for an affine group of finite type over a
field such that the dynamic unipotent subgroup is smooth. The radicals are the `k`-unipotent
radicals. -/
theorem unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_iff
    (l : H →ₐc[k] LaurentPolynomial k)
    [Algebra.Smooth k (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] :
    FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l)) =
        l.unipotentDefiningHopfIdeal.map
          (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
            (parabolicDefiningHopfIdeal l)).hom ↔
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
          (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) =
        HopfIdeal.augmentation k
          (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) := by
  rw [← kernelHopfIdeal_parabolicLimitToLeviCoordinateMap]
  exact FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_kernelHopfIdeal_iff
    (Q := FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))
    (G := FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l))
    (parabolicLimitToLeviCoordinateMap l) (faithfullyFlat_parabolicLimitToLeviCoordinateMap l)
    (isUnipotentRadicalCandidate_kernelHopfIdeal_parabolicLimitToLeviCoordinateMap l)

/-- **The dynamic unipotent subgroup is the unipotent radical of the dynamic parabolic, as a closed
subgroup of the ambient group, exactly when the unipotent radical of the dynamic Levi is trivial**,
if the dynamic unipotent subgroup is smooth. -/
theorem unipotentRadical_parabolicDefiningHopfIdeal_eq_iff
    (l : H →ₐc[k] LaurentPolynomial k)
    [Algebra.Smooth k (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)] :
    HopfIdeal.unipotentRadical (parabolicDefiningHopfIdeal l) = l.unipotentDefiningHopfIdeal ↔
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
          (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) =
        HopfIdeal.augmentation k
          (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) := by
  rw [← unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_iff,
    HopfIdeal.unipotentRadical_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact (HopfIdeal.map_comapOfSurjective _ _ _).symm
  · rw [h]
    exact HopfIdeal.comapOfSurjective_map_mkBialgHom
      (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l)

/-- **If the dynamic Levi is reductive, then the dynamic unipotent subgroup is the unipotent radical
of the dynamic parabolic**, as closed subgroups of the ambient group, if the dynamic unipotent
subgroup is smooth. -/
theorem unipotentRadical_parabolicDefiningHopfIdeal_eq_of_reductive
    (l : H →ₐc[k] LaurentPolynomial k)
    [Algebra.Smooth k (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]
    (hZ : reductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))) :
    (parabolicDefiningHopfIdeal l).unipotentRadical = l.unipotentDefiningHopfIdeal :=
  (unipotentRadical_parabolicDefiningHopfIdeal_eq_iff l).mpr
    hZ.unipotentRadicalDefiningIdeal_eq_augmentation

/-- **The dynamic Levi is a complement of the unipotent radical of the dynamic parabolic when its
own unipotent radical is trivial.** Let `G` be an affine group of finite type over a field `k` and
`λ` a cocharacter such that `U(λ)` is smooth and the `k`-unipotent radical of `Z(λ)` is trivial.
With `J` the Hopf ideal of `Z(λ)` in `O(P(λ))` and `R_u(P(λ))` the `k`-unipotent radical, the
composite `O(P(λ))^{R_u(P(λ))} → O(P(λ)) → O(P(λ)) ⧸ J` is bijective: restriction to `Z(λ)`
identifies the functions on `P(λ)` invariant under `R_u(P(λ))` with the functions on `Z(λ)`. -/
theorem isComplement_unipotentRadicalDefiningIdeal_leviDefiningHopfIdeal_map_parabolic
    (l : H →ₐc[k] LaurentPolynomial k)
    [Algebra.Smooth k (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal)]
    (hZ : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l)) =
      HopfIdeal.augmentation k (FiniteTypeCommHopfAlgCat.quotient H (leviDefiningHopfIdeal l))) :
    (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l))).IsComplement
      ((leviDefiningHopfIdeal l).map
        (CommHopfAlgCat.mkQuotient (_root_.CommHopfAlgCat.of k H)
          (parabolicDefiningHopfIdeal l)).hom) := by
  rw [(unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_iff l).mpr hZ]
  exact isComplement_unipotentDefiningHopfIdeal_map_leviDefiningHopfIdeal_map_parabolic l

end BialgHom
