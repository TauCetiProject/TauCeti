/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Weight
public import TauCeti.Algebra.AlgebraicGroup.Centralizer.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.Group.TypeTags.Hom

/-!
# The centralizer of a homomorphism from the slope protorus

Let `G = Spec H` be an affine group over a commutative ring `R` and let `ν : D → G` be a
homomorphism from the slope protorus, that is, a rational cocharacter of `G`. Its centralizer
`Z_G(ν)` is a closed subgroup of `G`. It does not change if `ν` is multiplied by a nonzero rational
number. If a nonzero multiple of `ν` is a cocharacter `l : 𝔾ₘ → G`, then `Z_G(ν)` is therefore the
centralizer of `l`, that is, the dynamic Levi subgroup of `l`. If `G` is of finite type, then such a
multiple always exists.

Let `G` be of finite type over a field. Then this shows that `Z_G(ν)` is geometrically connected if
`G` is smooth and geometrically connected. In characteristic zero, `Z_G(ν)` is linearly reductive if
`G` is, since `D` is diagonalizable. So `Z_G(ν)` is reductive if `G` is reductive.

## Main results

* `TauCeti.SlopeProtorus.centralizerHopfIdeal_scale_comp`: `r ν` and `ν` have the same centralizer,
  for `r ≠ 0`.
* `TauCeti.SlopeProtorus.isCentralPoint_scale_comp_iff`: `r ν` is central exactly when `ν` is, for
  `r ≠ 0`.
* `TauCeti.SlopeProtorus.leviDefiningHopfIdeal_eq_centralizerHopfIdeal_of_character_one_comp_eq`: if
  `r ν = l` with `r ≠ 0`, then the centralizer of `ν` is the dynamic Levi subgroup of `l`.
* `TauCeti.SlopeProtorus.exists_leviDefiningHopfIdeal_eq_centralizerHopfIdeal`: in a group of finite
  type the centralizer of every `ν` is the dynamic Levi subgroup of a positive multiple of `ν`.
* `TauCeti.SlopeProtorus.geometricallyConnected_quotient_centralizerHopfIdeal`: the centralizer of
  `ν` in a smooth and geometrically connected group over a field is geometrically connected.
* `TauCeti.SlopeProtorus.reductive_quotient_centralizerHopfIdeal`: the centralizer of `ν` in a
  reductive group over a field of characteristic zero is reductive.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§2, 4.
* J. S. Milne, *Algebraic Groups* (2017), §17.d and Chapter 22.
-/

public section

open BialgHom Multiplicative TauCeti.Cocharacter

namespace TauCeti.SlopeProtorus

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- A nonzero rational multiple `r ν` of a homomorphism `ν` from the slope protorus has the same
centralizer as `ν`. -/
@[simp]
theorem centralizerHopfIdeal_scale_comp (ν : H →ₐc[R] CoordinateRing R) {r : ℚ} (hr : r ≠ 0) :
    centralizerHopfIdeal ((scale R r).comp ν) = centralizerHopfIdeal ν := by
  rw [scale_def, toDiagonalizable_def]
  exact centralizerHopfIdeal_mapDomainBialgHom_comp_eq_of_injective ν _
    ((AddMonoidHom.toMultiplicative_injective_iff _).mpr (mul_left_injective₀ hr))

/-- A nonzero rational multiple `r ν` of a homomorphism `ν` from the slope protorus is central if
and only if `ν` is central. -/
theorem isCentralPoint_scale_comp_iff (ν : H →ₐc[R] CoordinateRing R) {r : ℚ} (hr : r ≠ 0) :
    HopfAlgebra.IsCentralPoint (WithConv.toConv ((scale R r).comp ν).toAlgHom) ↔
      HopfAlgebra.IsCentralPoint (WithConv.toConv ν.toAlgHom) := by
  rw [← centralizerHopfIdeal_eq_bot_iff_isCentralPoint, centralizerHopfIdeal_scale_comp ν hr,
    centralizerHopfIdeal_eq_bot_iff_isCentralPoint]

/-- Let `q ≠ 0`. The centralizer of a cocharacter `l`, regarded as a homomorphism from the slope
protorus through the character of slope `q`, is the dynamic Levi subgroup of `l`. -/
@[simp]
theorem centralizerHopfIdeal_character_comp (l : H →ₐc[R] LaurentPolynomial R) {q : ℚ}
    (hq : q ≠ 0) : centralizerHopfIdeal ((character R q).comp l) = leviDefiningHopfIdeal l := by
  rw [character_def, toDiagonalizable_def, comp_assoc,
    leviDefiningHopfIdeal_eq_centralizerHopfIdeal]
  exact centralizerHopfIdeal_mapDomainBialgHom_comp_eq_of_injective _ _
    ((AddMonoidHom.toMultiplicative_injective_iff _).mpr (smul_left_injective ℤ hq))

/-- **The centralizer of a rational cocharacter is a dynamic Levi subgroup.** If the multiple `r ν`
with `r ≠ 0` is the cocharacter `l`, then the centralizer of `ν` is the dynamic Levi subgroup of
`l`. -/
theorem leviDefiningHopfIdeal_eq_centralizerHopfIdeal_of_character_one_comp_eq
    {ν : H →ₐc[R] CoordinateRing R} {l : H →ₐc[R] LaurentPolynomial R} {r : ℚ} (hr : r ≠ 0)
    (h : (character R 1).comp l = (scale R r).comp ν) :
    leviDefiningHopfIdeal l = centralizerHopfIdeal ν := by
  rw [← centralizerHopfIdeal_character_comp l one_ne_zero, h, centralizerHopfIdeal_scale_comp ν hr]

/-- In an affine group of finite type, the centralizer of every homomorphism `ν` from the slope
protorus is the dynamic Levi subgroup of a cocharacter `l` that is a positive multiple `n ν`. -/
theorem exists_leviDefiningHopfIdeal_eq_centralizerHopfIdeal [Algebra.FiniteType R H]
    (ν : H →ₐc[R] CoordinateRing R) :
    ∃ n : ℕ, 0 < n ∧ ∃ l : H →ₐc[R] LaurentPolynomial R,
      (character R 1).comp l = (scale R n).comp ν ∧
        leviDefiningHopfIdeal l = centralizerHopfIdeal ν := by
  obtain ⟨n, hn, l, hl, -⟩ := exists_pos_existsUnique_character_one_comp_eq ν
  exact ⟨n, hn, l, hl, leviDefiningHopfIdeal_eq_centralizerHopfIdeal_of_character_one_comp_eq
    (Nat.cast_ne_zero.2 hn.ne') hl⟩

section Field

universe u

variable {k : Type u} [Field k] {G : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **The centralizer of a rational cocharacter is connected.** In a smooth and geometrically
connected affine group over a field, the centralizer of a homomorphism `ν` from the slope protorus
is geometrically connected. -/
theorem geometricallyConnected_quotient_centralizerHopfIdeal [Algebra.Smooth k G]
    (hG : geometricallyConnectedCommHopfAlgProperty k G.obj) (ν : G →ₐc[k] CoordinateRing k) :
    geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G (centralizerHopfIdeal ν)).obj := by
  have := hG.connectedSpace
  obtain ⟨-, -, l, -, hl⟩ := exists_leviDefiningHopfIdeal_eq_centralizerHopfIdeal ν
  exact hl ▸ geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal l

/-- **The centralizer of a rational cocharacter in a reductive group is reductive.** Here `ν` is a
homomorphism from the slope protorus to a reductive group over a field of characteristic zero, which
need not be algebraically closed. -/
theorem reductive_quotient_centralizerHopfIdeal [CharZero k] (hG : reductiveCommHopfAlgProperty k G)
    (ν : G →ₐc[k] CoordinateRing k) :
    reductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G (centralizerHopfIdeal ν)) :=
  have := hG.smooth
  (reductiveCommHopfAlgProperty_iff_linearlyReductive _
    (geometricallyConnected_quotient_centralizerHopfIdeal hG.geometricallyConnected ν)).2 <|
      hG.linearlyReductive.quotient_centralizerHopfIdeal
        (linearlyReductiveCommHopfAlgProperty_monoidAlgebra k _) ν

end Field

end TauCeti.SlopeProtorus
