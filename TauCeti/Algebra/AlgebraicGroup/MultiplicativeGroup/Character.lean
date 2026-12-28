/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic

/-!
# Characters as homomorphisms to the multiplicative group

A character of an affine group `G = Spec H` over `R` is a homomorphism `G → 𝔾ₘ`. Contravariantly
it is a bialgebra map `R[T;T⁻¹] → H`, and such a map is determined by the image of `T`, which is a
group-like element of `H`. Conversely, in a Hopf algebra every group-like element is invertible,
so it is the image of `T` under a unique algebra map out of `R[T;T⁻¹]`, and this map respects the
comultiplication and the counit because `T` is group-like.

This file records the resulting identification of the group `GroupLike R H` of characters with the
bialgebra maps `R[T;T⁻¹] → H` under the convolution product (`BialgHom.convMul_def`). The
convolution of two such maps sends `T` to the product of the images of `T`, so the identification
is multiplicative.

## Main declarations

* `TauCeti.MultiplicativeGroup.groupLikeMulEquivBialgHom`: the multiplicative equivalence
  `GroupLike R H ≃* WithConv (R[T;T⁻¹] →ₐc[R] H)`.
* `TauCeti.MultiplicativeGroup.groupLikeMulEquivBialgHom_apply_T`: the map attached to `χ` sends
  `T n` to `χ ^ n`; in particular it sends `T` to `χ`.
* `TauCeti.MultiplicativeGroup.groupLikeMulEquivBialgHom_symm_apply`: the character attached to a
  bialgebra map is the image of the coordinate character `T`.
* `TauCeti.MultiplicativeGroup.groupLikeMulEquivBialgHom_groupLikeT`: the coordinate character of
  `𝔾ₘ` corresponds to the identity of `R[T;T⁻¹]`.
* `TauCeti.MultiplicativeGroup.val_pointsMulEquiv_id_zpow`: the powers of the unit that corresponds
  to the identity of `R[T;T⁻¹]`, as a point of `𝔾ₘ`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.a.
* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, p. 16.
-/

public section

open WithConv
open scoped LaurentPolynomial

namespace TauCeti.MultiplicativeGroup

open LaurentPolynomial

variable {R H : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]

/-- The algebra map `R[T;T⁻¹] → H` sending `T` to a group-like element `χ` is a bialgebra map. -/
private noncomputable def bialgHomOfGroupLike (χ : GroupLike R H) : R[T;T⁻¹] →ₐc[R] H :=
  .ofAlgHom (laurentEval (GroupLike.toUnits R χ))
    (algHom_ext <| by simp [χ.isGroupLikeElem_val.counit_eq_one])
    (algHom_ext <| by simp [χ.isGroupLikeElem_val.comul_eq_tmul_self])

private theorem bialgHomOfGroupLike_apply_T (χ : GroupLike R H) (n : ℤ) :
    bialgHomOfGroupLike χ (T n) = (χ ^ n).val := by
  simp [bialgHomOfGroupLike, ← map_zpow]

/-- **Characters are bialgebra maps out of `R[T;T⁻¹]`.** The group of group-like elements of a
commutative Hopf algebra `H` is multiplicatively equivalent to the bialgebra maps
`R[T;T⁻¹] → H` under convolution; a character `χ` corresponds to the map sending `T` to `χ`
(`TauCeti.MultiplicativeGroup.groupLikeMulEquivBialgHom_apply_T`). -/
noncomputable def groupLikeMulEquivBialgHom :
    GroupLike R H ≃* WithConv (R[T;T⁻¹] →ₐc[R] H) where
  toFun χ := toConv (bialgHomOfGroupLike χ)
  invFun f := f.ofConv.mapGroupLike (groupLikeT R)
  left_inv χ := GroupLike.val_injective <| by
    simpa using bialgHomOfGroupLike_apply_T χ 1
  right_inv f := WithConv.ofConv_injective <| BialgHom.coe_toAlgHom_injective <| algHom_ext <| by
    simpa using bialgHomOfGroupLike_apply_T (f.ofConv.mapGroupLike (groupLikeT R)) 1
  map_mul' χ ψ := WithConv.ofConv_injective <| BialgHom.coe_toAlgHom_injective <| algHom_ext <| by
    have h := congr(($(BialgHom.toAlgHom_convMul (toConv (bialgHomOfGroupLike χ))
      (toConv (bialgHomOfGroupLike ψ)))).ofConv (T 1))
    simp [h, AlgHom.convMul_apply, bialgHomOfGroupLike_apply_T]

/-- The bialgebra map attached to a character `χ` sends `T n` to `χ ^ n`. -/
@[simp]
theorem groupLikeMulEquivBialgHom_apply_T (χ : GroupLike R H) (n : ℤ) :
    groupLikeMulEquivBialgHom χ (T n) = (χ ^ n).val :=
  bialgHomOfGroupLike_apply_T χ n

/-- The bialgebra map attached to a character `χ` sends `T` to `χ`. -/
theorem groupLikeMulEquivBialgHom_apply_T_one (χ : GroupLike R H) :
    groupLikeMulEquivBialgHom χ (T 1) = χ.val := by
  simp

/-- The algebra map underlying the bialgebra map attached to a character `χ` is evaluation at the
unit `χ`. -/
theorem toAlgHom_groupLikeMulEquivBialgHom (χ : GroupLike R H) :
    (groupLikeMulEquivBialgHom χ).ofConv.toAlgHom = laurentEval (GroupLike.toUnits R χ) :=
  algHom_ext <| by simp

/-- The character attached to a bialgebra map `R[T;T⁻¹] → H` is the image of the coordinate
character `T`. -/
@[simp]
theorem groupLikeMulEquivBialgHom_symm_apply (f : WithConv (R[T;T⁻¹] →ₐc[R] H)) :
    groupLikeMulEquivBialgHom.symm f = f.ofConv.mapGroupLike (groupLikeT R) :=
  (rfl)

/-- The coordinate character `T` of `𝔾ₘ` corresponds to the identity map of `R[T;T⁻¹]`. -/
@[simp]
theorem groupLikeMulEquivBialgHom_groupLikeT :
    groupLikeMulEquivBialgHom (groupLikeT R) = toConv (BialgHom.id R R[T;T⁻¹]) := by
  rw [← MulEquiv.eq_symm_apply, groupLikeMulEquivBialgHom_symm_apply, ofConv_toConv,
    BialgHom.mapGroupLike_id, MonoidHom.id_apply]

/-- The identity of `R[T;T⁻¹]`, the universal point of `𝔾ₘ`, corresponds to the unit `T`: its `k`-th
power is `T k`. -/
theorem val_pointsMulEquiv_id_zpow (k : ℤ) :
    ((pointsMulEquiv (toConv (AlgHom.id R R[T;T⁻¹])) ^ k : R[T;T⁻¹]ˣ) : R[T;T⁻¹]) = T k := by
  rw [← characterValue_groupLikeT, ← GroupLike.characterValue_zpow,
    GroupLike.val_characterValue, ofConv_toConv, AlgHom.id_apply]
  exact groupLikeT_zpow_val R k

end TauCeti.MultiplicativeGroup
