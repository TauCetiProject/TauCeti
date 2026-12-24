/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
import TauCeti.Algebra.Coalgebra.GroupLike.Finite
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree
import TauCeti.GroupTheory.GroupAction.Period

/-!
# Twisted conjugacy classes of a torus which splits over the coefficient field

Let `L` be a domain over a commutative ring `k`, for instance a field extension, with an
automorphism `σ`, and let `T = Spec H` be an affine group over `k` such that `L ⊗[k] H` is
torsion-free and which becomes diagonalizable over `L`, with character group `X` over `L`. The
automorphism `σ` acts on `X` and on the group `X_* = Hom(X, ℤ)` of cocharacters over `L`.

Let `o : Lˣ → ℤ` be a surjective `σ`-invariant homomorphism, for instance the normalized valuation
of a discretely valued field. A point `b` of `T` with values in `L` has the cocharacter
`χ ↦ o (χ(b))`. If `X` is finitely generated and torsion-free, so that `T` is a torus, and for every
`n ≠ 0` each element of the kernel of `o` has the form `z / σⁿ z`, this file shows that `b` is
determined up to `σ`-conjugacy by the class of this cocharacter in the coinvariants of `σ` on `X_*`,
and that all classes occur. This is Kottwitz's description of the `σ`-conjugacy classes of an
unramified torus.

The average of the cocharacter of `b` over its orbit under `σ` is a rational cocharacter which
depends only on the class of `b`. It is the *Newton cocharacter* of the class.

## Main definitions

* `TauCeti.MultiplicativeType.cocharacterAut`: the action of `σ` on `X_*`.
* `TauCeti.MultiplicativeType.cocharacterCoinvariantsMap`: the map on the coinvariants of `σ` on
  `X_*` induced by a morphism of groups.
* `TauCeti.MultiplicativeType.cocharacterOfPoint`: the homomorphism from `T(L)` to `X_*` given by
  `o`.
* `TauCeti.MultiplicativeType.pointOfCocharacter`: the point `λ(u)` of `T`, for `λ` in `X_*` and `u`
  in `Lˣ`.
* `TauCeti.MultiplicativeType.twistedConjClassesEquivCoinvariants`: the bijection from the
  `σ`-conjugacy classes of `T(L)` to the coinvariants of `σ` on `X_*`.
* `TauCeti.MultiplicativeType.cocharacterAverage`: the average of a cocharacter over the powers of
  `σ`.
* `TauCeti.MultiplicativeType.newtonCocharacter`: the Newton cocharacter of a `σ`-conjugacy class.

## Main results

* `TauCeti.MultiplicativeType.exists_isPeriodicPt_groupLike`: some power `σⁿ` with `n ≠ 0` acts
  trivially on `X`.
* `TauCeti.MultiplicativeType.dualTensorHom_cocharacterAverage_apply`: the pairing of the average of
  a cocharacter with a character is an average over the powers of `σ`.
* `TauCeti.MultiplicativeType.rationalCocharacterRepresentation_newtonCocharacter`: Newton
  cocharacters are invariant under `σ`.
* `TauCeti.MultiplicativeType.newtonCocharacter_twistedConjClassesEquivCoinvariants_symm_mk`: the
  Newton cocharacter of the class that corresponds to `λ` is the average of `λ`.
* `TauCeti.MultiplicativeType.twistedConjClassesEquivCoinvariants_mapDomain`,
  `TauCeti.MultiplicativeType.newtonCocharacter_mapDomain`: the bijection and the Newton cocharacter
  are natural in the group.
* `TauCeti.MultiplicativeType.twistedConjClasses_mk_eq_mk_iff_of_smul_eq_inv`,
  `TauCeti.MultiplicativeType.newtonCocharacter_eq_zero_of_smul_eq_inv`: if `σ` acts on `X` by
  inversion, the classes are determined by their cocharacters modulo `2`, and all Newton
  cocharacters vanish.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 2.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  255–339, Section 4.
-/

public section

open Function Representation WithConv
open MonoidHom (commutatorMap)
open scoped TensorProduct

namespace TauCeti.MultiplicativeType

section Periodic

variable {k L : Type*} (H : Type*) [CommRing k] [CommRing L] [IsDomain L] [Algebra k L]
  [CommRing H] [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]
  [Group.FG (CharacterGroup k L H)]

/-- If the group of characters over `L` is finitely generated, every automorphism of `L` over `k`
has a power, with nonzero exponent, which acts trivially on it. -/
theorem exists_isPeriodicPt_groupLike (σ : L ≃ₐ[k] L) :
    ∃ n ≠ 0, ∀ χ : CharacterGroup k L H,
      IsPeriodicPt (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ) n χ := by
  obtain ⟨n, hn, h⟩ := MulDistribMulAction.exists_forall_pow_smul_eq
    (X := CharacterGroup k L H) ScalarAut.finite_orbit_groupLike σ
  exact ⟨n, hn, fun χ ↦ MulDistribMulAction.isPeriodicPt_toMulEquiv_iff.mpr (h χ)⟩

end Periodic

section Cocharacter

variable {k L H : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H]

variable (H) in
/-- The action of an automorphism `σ` of `L` over `k` on the group `Hom(X, ℤ)` of cocharacters over
`L`, where `X` is the group of characters over `L`: it sends `λ` to `λ ∘ σ⁻¹`. -/
noncomputable def cocharacterAut (σ : L ≃ₐ[k] L) :
    CocharacterGroup k L H ≃+ CocharacterGroup k L H :=
  (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ).intDualAddEquiv

/-- The image `σ λ` of a cocharacter `λ` pairs with a character `χ` as `λ` does with `σ⁻¹ χ`. -/
@[simp]
theorem cocharacterAut_apply_ofMul (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H)
    (χ : CharacterGroup k L H) : cocharacterAut H σ l (.ofMul χ) = l (.ofMul (σ⁻¹ • χ)) := by
  rw [cocharacterAut, MulEquiv.intDualAddEquiv_apply_ofMul,
    MulDistribMulAction.toMulEquiv_symm_apply]

/-- The image of a cocharacter `λ` under the inverse of the action of `σ` pairs with a character `χ`
as `λ` does with `σ χ`. -/
@[simp]
theorem cocharacterAut_symm_apply_ofMul (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H)
    (χ : CharacterGroup k L H) : (cocharacterAut H σ).symm l (.ofMul χ) = l (.ofMul (σ • χ)) := by
  rw [cocharacterAut, MulEquiv.intDualAddEquiv_symm_apply_ofMul,
    MulDistribMulAction.toMulEquiv_apply]

/-- The `n`-th iterate of the action of `σ` on cocharacters sends `λ` to `λ ∘ σ⁻ⁿ`. -/
@[simp]
theorem iterate_cocharacterAut_apply_ofMul (σ : L ≃ₐ[k] L) (n : ℕ) (l : CocharacterGroup k L H)
    (χ : CharacterGroup k L H) :
    (cocharacterAut H σ)^[n] l (.ofMul χ) = l (.ofMul (σ⁻¹ ^ n • χ)) := by
  induction n generalizing χ with
  | zero => rw [iterate_zero_apply, pow_zero, one_smul]
  | succ n ih => rw [iterate_succ_apply', cocharacterAut_apply_ofMul, ih, smul_smul, ← pow_succ]

/-- If `σⁿ` acts trivially on the characters, it acts trivially on the cocharacters. -/
theorem isPeriodicPt_cocharacterAut {σ : L ≃ₐ[k] L} {n : ℕ}
    (hσ : ∀ χ : CharacterGroup k L H,
      IsPeriodicPt (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ) n χ)
    (l : CocharacterGroup k L H) : IsPeriodicPt (cocharacterAut H σ) n l := by
  rw [cocharacterAut]
  exact MulEquiv.isPeriodicPt_intDualAddEquiv _ hσ l

/-- The action of `σ` on cocharacters is contragredient to the action on characters. -/
theorem cocharacterAut_apply (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H) :
    cocharacterAut H σ l = (ofMulDistribMulAction (L ≃ₐ[k] L) (CharacterGroup k L H)).dual σ l :=
  LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, cocharacterAut_apply_ofMul, dual_apply, Module.Dual.transpose_apply,
      LinearMap.comp_apply, ofMulDistribMulAction_apply_apply, toMul_ofMul]

/-- The map on characters induced by a morphism of coordinate rings commutes with `σ`. -/
theorem semiconj_characterMap {H' : Type*} [CommSemiring H'] [HopfAlgebra k H'] (φ : H →ₐc[k] H')
    (σ : L ≃ₐ[k] L) :
    Semiconj (characterMap L φ) (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ)
      (MulDistribMulAction.toMulEquiv (CharacterGroup k L H') σ) := fun χ ↦ by
  rw [MulDistribMulAction.toMulEquiv_apply, MulDistribMulAction.toMulEquiv_apply,
    characterMap_smul]

/-- If `σ` acts on the characters by inversion, it acts on the cocharacters by `-1`. -/
theorem cocharacterAut_eq_neg_of_smul_eq_inv {σ : L ≃ₐ[k] L}
    (hinv : ∀ χ : CharacterGroup k L H, σ • χ = χ⁻¹) : cocharacterAut H σ = AddEquiv.neg _ := by
  refine AddEquiv.ext fun l ↦ LinearMap.ext fun x ↦ ?_
  have h : σ⁻¹ • x.toMul = x.toMul⁻¹ := by rw [inv_smul_eq_iff, hinv, inv_inv]
  rw [← ofMul_toMul x, cocharacterAut_apply_ofMul, h, ofMul_inv, map_neg,
    AddEquiv.neg_apply, LinearMap.neg_apply]

/-- The map on cocharacters induced by a morphism of coordinate rings commutes with `σ`. -/
theorem cocharacterMap_cocharacterAut {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    (φ : H →ₐc[k] H') (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H') :
    cocharacterMap L φ (cocharacterAut H' σ l) = cocharacterAut H σ (cocharacterMap L φ l) := by
  rw [cocharacterMap_def, cocharacterAut, cocharacterAut,
    MulEquiv.dualMap_intDualAddEquiv (semiconj_characterMap φ σ)]

/-- The map on the coinvariants of `σ` on cocharacters induced by a morphism `φ : H →ₐc[k] H'` of
coordinate rings, that is, by a morphism of affine groups from `Spec H'` to `Spec H`. -/
noncomputable def cocharacterCoinvariantsMap {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    (φ : H →ₐc[k] H') (σ : L ≃ₐ[k] L) :
    (cocharacterAut H' σ).zpowersRepresentation.Coinvariants →+
      (cocharacterAut H σ).zpowersRepresentation.Coinvariants :=
  (Coinvariants.map _ _ ((cocharacterMap L φ).toAddMonoidHom.zpowersIntertwiningMap fun l ↦ by
    rw [LinearMap.toAddMonoidHom_coe, cocharacterMap_cocharacterAut])).toAddMonoidHom

/-- The induced map sends the class of a cocharacter `λ` to the class of its image. -/
@[simp]
theorem cocharacterCoinvariantsMap_mk {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    (φ : H →ₐc[k] H') (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H') :
    cocharacterCoinvariantsMap φ σ (Coinvariants.mk (cocharacterAut H' σ).zpowersRepresentation l) =
      Coinvariants.mk (cocharacterAut H σ).zpowersRepresentation (cocharacterMap L φ l) := by
  rw [cocharacterCoinvariantsMap, LinearMap.toAddMonoidHom_coe, Coinvariants.map_mk,
    AddMonoidHom.coe_zpowersIntertwiningMap, LinearMap.toAddMonoidHom_coe]

variable (H) in
/-- The identity of the coordinate ring induces the identity on coinvariants. -/
@[simp]
theorem cocharacterCoinvariantsMap_id (σ : L ≃ₐ[k] L) :
    cocharacterCoinvariantsMap (BialgHom.id k H) σ = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun x ↦ by
    obtain ⟨l, rfl⟩ := Coinvariants.mk_surjective _ x
    rw [cocharacterCoinvariantsMap_mk, cocharacterMap_id, LinearMap.id_apply, AddMonoidHom.id_apply]

/-- The map on coinvariants induced by a composite of morphisms of coordinate rings is the composite
of the induced maps, in the opposite order. -/
theorem cocharacterCoinvariantsMap_comp {H' H'' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    [CommSemiring H''] [HopfAlgebra k H''] (ψ : H' →ₐc[k] H'') (φ : H →ₐc[k] H') (σ : L ≃ₐ[k] L) :
    cocharacterCoinvariantsMap (ψ.comp φ) σ =
      (cocharacterCoinvariantsMap φ σ).comp (cocharacterCoinvariantsMap ψ σ) :=
  AddMonoidHom.ext fun x ↦ by
    obtain ⟨l, rfl⟩ := Coinvariants.mk_surjective _ x
    rw [AddMonoidHom.comp_apply, cocharacterCoinvariantsMap_mk, cocharacterCoinvariantsMap_mk,
      cocharacterCoinvariantsMap_mk, cocharacterMap_comp, LinearMap.comp_apply]

/-- The average of a cocharacter over `L` over the powers of an automorphism `σ` of `L` over `k`, as
a rational cocharacter. -/
noncomputable def cocharacterAverage (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H) :
    RationalCocharacterGroup k L H :=
  (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ).intDualAverage l

/-- If `σⁿ` fixes `λ` and `n ≠ 0`, the average of `λ` is the sum of the `σⁱ λ` for `i < n`, divided
by `n`. -/
theorem cocharacterAverage_eq {σ : L ≃ₐ[k] L} {n : ℕ} (hn : n ≠ 0) {l : CocharacterGroup k L H}
    (hl : IsPeriodicPt (cocharacterAut H σ) n l) :
    cocharacterAverage σ l =
      (∑ i ∈ Finset.range n, (cocharacterAut H σ)^[i] l) ⊗ₜ (n : ℚ)⁻¹ := by
  rw [cocharacterAut] at hl ⊢
  rw [cocharacterAverage, MulEquiv.intDualAverage_eq _ hn hl]

/-- The average of a cocharacter `λ` is `0` if `λ` is not periodic under `σ`. -/
theorem cocharacterAverage_of_notMem_periodicPts {σ : L ≃ₐ[k] L} {l : CocharacterGroup k L H}
    (hl : l ∉ periodicPts (cocharacterAut H σ)) : cocharacterAverage σ l = 0 := by
  rw [cocharacterAut] at hl
  rw [cocharacterAverage, MulEquiv.intDualAverage_of_notMem_periodicPts _ hl]

/-- The averages of `λ` and `m + λ - σ m` agree if `m` is periodic under `σ`. -/
theorem cocharacterAverage_add_sub {σ : L ≃ₐ[k] L} {m : CocharacterGroup k L H}
    (hm : m ∈ periodicPts (cocharacterAut H σ)) (l : CocharacterGroup k L H) :
    cocharacterAverage σ (m + l - cocharacterAut H σ m) = cocharacterAverage σ l := by
  rw [cocharacterAut] at hm ⊢
  rw [cocharacterAverage, MulEquiv.intDualAverage_add_sub _ hm, cocharacterAverage]

/-- **Naturality of the average.** If `λ` is periodic under `σ`, the map on cocharacters induced by
a morphism of coordinate rings carries the average of `λ` to the average of the image of `λ`. -/
theorem rTensor_cocharacterMap_cocharacterAverage {H' : Type*} [CommSemiring H'] [HopfAlgebra k H']
    (φ : H →ₐc[k] H') {σ : L ≃ₐ[k] L} {l : CocharacterGroup k L H'}
    (hl : l ∈ periodicPts (cocharacterAut H' σ)) :
    (cocharacterMap L φ).rTensor ℚ (cocharacterAverage σ l) =
      cocharacterAverage σ (cocharacterMap L φ l) := by
  rw [cocharacterAut] at hl
  rw [cocharacterMap_def, cocharacterAverage, cocharacterAverage,
    MulEquiv.rTensor_dualMap_intDualAverage (semiconj_characterMap φ σ) hl]

/-- The average of a cocharacter over the powers of `σ` is invariant under `σ`. -/
@[simp]
theorem rationalCocharacterRepresentation_cocharacterAverage (σ : L ≃ₐ[k] L)
    (l : CocharacterGroup k L H) :
    rationalCocharacterRepresentation k L H σ (cocharacterAverage σ l) =
      cocharacterAverage σ l := by
  have h : (ofMulDistribMulAction (L ≃ₐ[k] L) (CharacterGroup k L H)).dual σ =
      (cocharacterAut H σ).toAddMonoidHom.toIntLinearMap :=
    LinearMap.ext fun l ↦ (cocharacterAut_apply σ l).symm
  have htriv : Representation.trivial ℤ (L ≃ₐ[k] L) ℚ σ = LinearMap.id :=
    LinearMap.ext fun q ↦ Representation.trivial_apply ℤ σ q
  rw [rationalCocharacterRepresentation_def, tprod_apply, h, htriv, ← LinearMap.rTensor_def,
    cocharacterAut, cocharacterAverage, MulEquiv.rTensor_intDualAddEquiv_intDualAverage]

/-- If `σⁿ` fixes `λ` and `n ≠ 0`, the pairing of the average of `λ` with a character `χ`
is the average of the values of `λ` at the `σʲ χ` for `j < n`. -/
theorem dualTensorHom_cocharacterAverage_apply {σ : L ≃ₐ[k] L} {n : ℕ} (hn : n ≠ 0)
    {l : CocharacterGroup k L H} (hl : IsPeriodicPt (cocharacterAut H σ) n l)
    (χ : CharacterGroup k L H) :
    dualTensorHom ℤ _ ℚ (cocharacterAverage σ l) (.ofMul χ) =
      (∑ j ∈ Finset.range n, l (.ofMul (σ ^ j • χ)) : ℤ) / n := by
  have hl' := hl
  rw [cocharacterAut] at hl'
  -- as the average is invariant, `χ` can be replaced by `σ⁻¹ χ`
  rw [← rationalCocharacterRepresentation_cocharacterAverage,
    dualTensorHom_rationalCocharacterRepresentation_apply,
    cocharacterAverage, MulEquiv.dualTensorHom_intDualAverage_apply _ hn hl',
    ← Finset.sum_range_reflect]
  -- reversing the sum over a period turns `σ⁻¹` into `σ`
  refine congrArg (fun m : ℤ ↦ (m : ℚ) / n) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hj' : j < n := Finset.mem_range.mp hj
  have hσ : σ⁻¹ ^ (n - 1 - j) * σ⁻¹ = σ⁻¹ ^ n * σ ^ j := by
    rw [← pow_succ, show n - 1 - j + 1 = n - j by lia, inv_pow_sub σ hj'.le, inv_pow]
  conv_rhs => rw [← hl.eq]
  rw [← MulEquiv.iterate_intDualAddEquiv_apply_ofMul, ← cocharacterAut,
    iterate_cocharacterAut_apply_ofMul, iterate_cocharacterAut_apply_ofMul, smul_smul, smul_smul,
    hσ]

end Cocharacter

variable {k L H : Type*} [CommRing k] [CommRing L] [IsDomain L] [Algebra k L] [CommRing H]
  [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]

/-- If the group of characters over `L` is finitely generated, every cocharacter over `L` is
periodic under every automorphism of `L` over `k`. -/
theorem mem_periodicPts_cocharacterAut [Group.FG (CharacterGroup k L H)] (σ : L ≃ₐ[k] L)
    (l : CocharacterGroup k L H) : l ∈ periodicPts (cocharacterAut H σ) :=
  have ⟨n, hn, h⟩ := exists_isPeriodicPt_groupLike H σ
  ⟨n, Nat.pos_of_ne_zero hn, isPeriodicPt_cocharacterAut h l⟩

/-- The average of cocharacters is additive if the group of characters is finitely generated. -/
theorem cocharacterAverage_add [Group.FG (CharacterGroup k L H)] (σ : L ≃ₐ[k] L)
    (l m : CocharacterGroup k L H) :
    cocharacterAverage σ (l + m) = cocharacterAverage σ l + cocharacterAverage σ m := by
  have h := mem_periodicPts_cocharacterAut (H := H) σ
  rw [cocharacterAut] at h
  rw [cocharacterAverage, MulEquiv.intDualAverage_add _ (h l) (h m), cocharacterAverage,
    cocharacterAverage]

variable (hsplit : SplitsOver k L H)

/-- The point `λ(u)` of a group which is diagonalizable over `L`, for a cocharacter `λ` over `L` and
`u` in `Lˣ`. The character `χ` takes the value `u ^ λ(χ)` there. -/
noncomputable def pointOfCocharacter (u : Lˣ) :
    Multiplicative (CocharacterGroup k L H) →* WithConv (H →ₐ[k] L) :=
  (splitPointsMulEquiv L hsplit).symm.toMonoidHom.comp (MonoidHom.ofIntDual u)

@[simp]
theorem splitPointsMulEquiv_pointOfCocharacter (u : Lˣ)
    (l : Multiplicative (CocharacterGroup k L H)) :
    splitPointsMulEquiv L hsplit (pointOfCocharacter hsplit u l) = MonoidHom.ofIntDual u l := by
  rw [pointOfCocharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]

/-- The character `χ` takes the value `u ^ λ(χ)` at the point `λ(u)`. -/
@[simp]
theorem liftEquiv_pointOfCocharacter (u : Lˣ) (l : CocharacterGroup k L H)
    (χ : CharacterGroup k L H) :
    AlgHom.liftEquiv k L H L (pointOfCocharacter hsplit u (.ofAdd l)).ofConv χ.val =
      ((u ^ l (.ofMul χ) : Lˣ) : L) := by
  rw [← val_splitPointsMulEquiv_apply L hsplit, splitPointsMulEquiv_pointOfCocharacter,
    MonoidHom.ofIntDual_apply_apply, toAdd_ofAdd]

variable (o : Lˣ →* Multiplicative ℤ)

/-- The cocharacter `χ ↦ o (χ(b))` of a point `b` of a group which is diagonalizable over `L`, for a
homomorphism `o : Lˣ → ℤ`, such as a normalized valuation. -/
noncomputable def cocharacterOfPoint :
    WithConv (H →ₐ[k] L) →* Multiplicative (CocharacterGroup k L H) :=
  (MonoidHom.toIntDual o).comp (splitPointsMulEquiv L hsplit).toMonoidHom

theorem cocharacterOfPoint_apply (b : WithConv (H →ₐ[k] L)) :
    cocharacterOfPoint hsplit o b = MonoidHom.toIntDual o (splitPointsMulEquiv L hsplit b) :=
  (rfl)

@[simp]
theorem toAdd_cocharacterOfPoint_apply_ofMul (b : WithConv (H →ₐ[k] L))
    (χ : CharacterGroup k L H) :
    (cocharacterOfPoint hsplit o b).toAdd (.ofMul χ) =
      (o (splitPointsMulEquiv L hsplit b χ)).toAdd :=
  MonoidHom.toAdd_toIntDual_apply_ofMul o _ χ

variable {o}

/-- If `o u = 1`, the cocharacter of the point `λ(u)` is `λ`. -/
theorem cocharacterOfPoint_pointOfCocharacter {u : Lˣ} (hu : o u = .ofAdd 1)
    (l : Multiplicative (CocharacterGroup k L H)) :
    cocharacterOfPoint hsplit o (pointOfCocharacter hsplit u l) = l := by
  rw [cocharacterOfPoint_apply, splitPointsMulEquiv_pointOfCocharacter,
    MonoidHom.toIntDual_ofIntDual hu]

variable {σ : L ≃ₐ[k] L}

/-- If `o` is `σ`-invariant, the cocharacter of `σ(b)` is the image under `σ` of that of `b`. -/
theorem toAdd_cocharacterOfPoint_mapValue (ho : o.comp (Units.map (σ : L →* L)) = o)
    (b : WithConv (H →ₐ[k] L)) :
    (cocharacterOfPoint hsplit o (AlgHom.mapValue (σ : L →ₐ[k] L) b)).toAdd =
      cocharacterAut H σ (cocharacterOfPoint hsplit o b).toAdd := by
  rw [cocharacterOfPoint_apply, cocharacterOfPoint_apply, splitPointsMulEquiv_mapValue,
    MonoidHom.toAdd_toIntDual_conjComp ho, cocharacterAut]

/-- The image under `σ` of the point `λ(u)` is the point `(σ λ)(σ u)`. -/
theorem mapValue_pointOfCocharacter (σ : L ≃ₐ[k] L) (u : Lˣ) (l : CocharacterGroup k L H) :
    AlgHom.mapValue (σ : L →ₐ[k] L) (pointOfCocharacter hsplit u (.ofAdd l)) =
      pointOfCocharacter hsplit (Units.map (σ : L →* L) u) (.ofAdd (cocharacterAut H σ l)) := by
  apply (splitPointsMulEquiv L hsplit).injective
  rw [splitPointsMulEquiv_mapValue, splitPointsMulEquiv_pointOfCocharacter,
    splitPointsMulEquiv_pointOfCocharacter, MonoidHom.conjComp_ofIntDual, cocharacterAut]

section Map

variable {H' : Type*} [CommRing H'] [HopfAlgebra k H'] [Module.IsTorsionFree L (L ⊗[k] H')]
  (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H')

/-- **Naturality of the cocharacter of a point.** The cocharacter of the image `b ∘ φ` of a point
`b` is the image of the cocharacter of `b`. -/
theorem toAdd_cocharacterOfPoint_mapDomain (o : Lˣ →* Multiplicative ℤ)
    (b : WithConv (H' →ₐ[k] L)) :
    (cocharacterOfPoint hsplit o (BialgHom.mapDomain φ b)).toAdd =
      cocharacterMap L φ (cocharacterOfPoint hsplit' o b).toAdd := by
  rw [cocharacterOfPoint_apply, cocharacterOfPoint_apply,
    splitPointsMulEquiv_mapDomain L hsplit hsplit', MonoidHom.toAdd_toIntDual_comp,
    cocharacterMap_def]

/-- The image of the point `λ(u)` under a homomorphism of groups is the point `λ'(u)` for the image
`λ'` of `λ`. -/
theorem mapDomain_pointOfCocharacter (u : Lˣ) (l : CocharacterGroup k L H') :
    BialgHom.mapDomain φ (pointOfCocharacter hsplit' u (.ofAdd l)) =
      pointOfCocharacter hsplit u (.ofAdd (cocharacterMap L φ l)) := by
  apply (splitPointsMulEquiv L hsplit).injective
  rw [splitPointsMulEquiv_mapDomain L hsplit hsplit', splitPointsMulEquiv_pointOfCocharacter,
    splitPointsMulEquiv_pointOfCocharacter, MonoidHom.ofIntDual_comp, cocharacterMap_def]

end Map

section Classes

variable [Group.FG (CharacterGroup k L H)] [IsMulTorsionFree (CharacterGroup k L H)]
  (ho : o.comp (Units.map (σ : L →* L)) = o) (hsurj : Surjective o)
  (hlang : ∀ n ≠ 0, (o.ker : Set Lˣ) ⊆ Set.range (commutatorMap (Units.map (σ : L →* L))^[n]))

include hsurj hlang in
/-- The map from the `σ`-conjugacy classes to the coinvariants induced by `cocharacterOfPoint` is a
bijection. -/
private theorem bijective_toCoinvariants_cocharacterOfPoint :
    Bijective (MonoidHom.TwistedConjClasses.toCoinvariants (cocharacterOfPoint hsplit o)
      (toAdd_cocharacterOfPoint_mapValue hsplit ho)) := by
  refine ⟨fun c d h ↦ ?_, MonoidHom.TwistedConjClasses.toCoinvariants_surjective _ fun l ↦
    have ⟨_, hu⟩ := hsurj (.ofAdd 1)
    ⟨_, cocharacterOfPoint_pointOfCocharacter hsplit hu l⟩⟩
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  obtain ⟨b', rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ d
  have := Module.free_int_of_isAddTorsionFree (Additive (CharacterGroup k L H))
  obtain ⟨n, hn, hσ⟩ := exists_isPeriodicPt_groupLike H σ
  -- translate to homomorphisms `X →* Lˣ`, where the bijection is known
  rw [MonoidHom.TwistedConjClasses.toCoinvariants_mk,
    MonoidHom.TwistedConjClasses.toCoinvariants_mk, cocharacterOfPoint_apply,
    cocharacterOfPoint_apply, cocharacterAut,
    ← MonoidHom.conjCompClassesEquivCoinvariants_mk ho hsurj ⟨n, hσ, hlang n hn⟩,
    ← MonoidHom.conjCompClassesEquivCoinvariants_mk ho hsurj ⟨n, hσ, hlang n hn⟩,
    EmbeddingLike.apply_eq_iff_eq] at h
  apply (MonoidHom.TwistedConjClasses.congr (τ := MonoidHom.conjComp _ _)
    (splitPointsMulEquiv L hsplit) (splitPointsMulEquiv_comp_mapValue hsplit σ)).injective
  rw [MonoidHom.TwistedConjClasses.congr_mk, MonoidHom.TwistedConjClasses.congr_mk, h]

/-- **The `σ`-conjugacy classes of a torus which splits over `L`.** Let `T = Spec H` be an affine
group over `k` which is diagonalizable over `L` and whose group `X` of characters over `L` is
finitely generated and torsion-free. Let `o : Lˣ → ℤ` be a surjective `σ`-invariant homomorphism
such that, for every `n ≠ 0`, each element of its kernel has the form `z / σⁿ z`. Then the
`σ`-conjugacy classes of `T(L)` are in bijection with the coinvariants of `σ` on `Hom(X, ℤ)`, the
class of `b` going to the class of its cocharacter `χ ↦ o (χ(b))`. -/
noncomputable def twistedConjClassesEquivCoinvariants :
    (σ : L →ₐ[k] L).TwistedConjClasses H ≃
      (cocharacterAut H σ).zpowersRepresentation.Coinvariants :=
  .ofBijective _ (bijective_toCoinvariants_cocharacterOfPoint hsplit ho hsurj hlang)

/-- The bijection sends the class of `b` to the class of the cocharacter of `b`. -/
@[simp]
theorem twistedConjClassesEquivCoinvariants_mk (b : WithConv (H →ₐ[k] L)) :
    twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang (.mk _ b) =
      Coinvariants.mk (cocharacterAut H σ).zpowersRepresentation
        (cocharacterOfPoint hsplit o b).toAdd := by
  rw [twistedConjClassesEquivCoinvariants, Equiv.ofBijective_apply,
    MonoidHom.TwistedConjClasses.toCoinvariants_mk]

/-- The class of points that corresponds to the class of a cocharacter `λ` is the class of `λ(u)`,
for every `u` with `o u = 1`. -/
theorem twistedConjClassesEquivCoinvariants_symm_mk {u : Lˣ} (hu : o u = .ofAdd 1)
    (l : CocharacterGroup k L H) :
    (twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang).symm
        (Coinvariants.mk (cocharacterAut H σ).zpowersRepresentation l) =
      .mk _ (pointOfCocharacter hsplit u (.ofAdd l)) := by
  rw [Equiv.symm_apply_eq, twistedConjClassesEquivCoinvariants_mk,
    cocharacterOfPoint_pointOfCocharacter hsplit hu, toAdd_ofAdd]

/-- **Naturality of the bijection.** For a morphism `φ : H →ₐc[k] H'` of coordinate rings, the
bijections for `Spec H'` and `Spec H` carry the map on classes induced by `φ` to the map on
coinvariants induced by the map on cocharacters. -/
theorem twistedConjClassesEquivCoinvariants_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra k H']
    [Module.IsTorsionFree L (L ⊗[k] H')] [Group.FG (CharacterGroup k L H')]
    [IsMulTorsionFree (CharacterGroup k L H')] (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H')
    (c : (σ : L →ₐ[k] L).TwistedConjClasses H') :
    twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang
        (AlgHom.TwistedConjClasses.mapDomain (σ : L →ₐ[k] L) φ c) =
      cocharacterCoinvariantsMap φ σ
        (twistedConjClassesEquivCoinvariants hsplit' ho hsurj hlang c) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, twistedConjClassesEquivCoinvariants_mk,
    twistedConjClassesEquivCoinvariants_mk, toAdd_cocharacterOfPoint_mapDomain hsplit hsplit',
    cocharacterCoinvariantsMap_mk]

include ho hsurj hlang in
/-- If `σ` acts on the characters by inversion, two points are `σ`-conjugate exactly when their
cocharacters agree modulo `2`. -/
theorem twistedConjClasses_mk_eq_mk_iff_of_smul_eq_inv
    (hinv : ∀ χ : CharacterGroup k L H, σ • χ = χ⁻¹) (b c : WithConv (H →ₐ[k] L)) :
    (.mk _ b : (σ : L →ₐ[k] L).TwistedConjClasses H) = .mk _ c ↔
      ∃ m, m + m + (cocharacterOfPoint hsplit o b).toAdd =
        (cocharacterOfPoint hsplit o c).toAdd := by
  rw [← (twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang).injective.eq_iff,
    twistedConjClassesEquivCoinvariants_mk, twistedConjClassesEquivCoinvariants_mk,
    AddEquiv.zpowersRepresentation_mk_eq_mk_iff]
  refine exists_congr fun m ↦ ?_
  rw [cocharacterAut_eq_neg_of_smul_eq_inv hinv, AddEquiv.neg_apply, sub_neg_eq_add, add_right_comm]

end Classes

section Newton

variable [Group.FG (CharacterGroup k L H)] (ho : o.comp (Units.map (σ : L →* L)) = o)

/-- **The Newton cocharacter of a `σ`-conjugacy class** of a group which is diagonalizable over `L`:
the average over the powers of `σ` of the cocharacter `χ ↦ o (χ(b))` of a representative `b`. -/
noncomputable def newtonCocharacter :
    (σ : L →ₐ[k] L).TwistedConjClasses H →
      RationalCocharacterGroup k L H :=
  MonoidHom.TwistedConjClasses.lift
    (fun b ↦ cocharacterAverage σ (cocharacterOfPoint hsplit o b).toAdd) fun g b ↦ by
    rw [MonoidHom.toAdd_apply_mul_mul_inv_map (toAdd_cocharacterOfPoint_mapValue hsplit ho),
      add_comm (cocharacterOfPoint hsplit o b).toAdd]
    exact cocharacterAverage_add_sub (mem_periodicPts_cocharacterAut σ _) _

/-- The Newton cocharacter of the class of `b` is the average of the cocharacter of `b`. -/
@[simp]
theorem newtonCocharacter_mk (b : WithConv (H →ₐ[k] L)) :
    newtonCocharacter hsplit ho (.mk _ b) =
      cocharacterAverage σ (cocharacterOfPoint hsplit o b).toAdd := by
  rw [newtonCocharacter, MonoidHom.TwistedConjClasses.lift_mk]

/-- **The Newton cocharacter is the average of the Kottwitz invariant.** The Newton cocharacter of
the class of points that corresponds to the class of a cocharacter `λ` is the average of `λ` over
the powers of `σ`. -/
@[simp]
theorem newtonCocharacter_twistedConjClassesEquivCoinvariants_symm_mk
    [IsMulTorsionFree (CharacterGroup k L H)] (hsurj : Surjective o)
    (hlang : ∀ n ≠ 0, (o.ker : Set Lˣ) ⊆ Set.range (commutatorMap (Units.map (σ : L →* L))^[n]))
    (l : CocharacterGroup k L H) :
    newtonCocharacter hsplit ho ((twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang).symm
        (Coinvariants.mk (cocharacterAut H σ).zpowersRepresentation l)) =
      cocharacterAverage σ l := by
  obtain ⟨u, hu⟩ := hsurj (.ofAdd 1)
  rw [twistedConjClassesEquivCoinvariants_symm_mk hsplit ho hsurj hlang hu, newtonCocharacter_mk,
    cocharacterOfPoint_pointOfCocharacter hsplit hu, toAdd_ofAdd]

/-- **Newton cocharacters are invariant under `σ`.** -/
@[simp]
theorem rationalCocharacterRepresentation_newtonCocharacter
    (c : (σ : L →ₐ[k] L).TwistedConjClasses H) :
    rationalCocharacterRepresentation k L H σ (newtonCocharacter hsplit ho c) =
      newtonCocharacter hsplit ho c := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [newtonCocharacter_mk, rationalCocharacterRepresentation_cocharacterAverage]

/-- **Naturality of the Newton cocharacter.** For a morphism `φ : H →ₐc[k] H'` of coordinate rings,
the Newton cocharacter of the image of a class under the map induced by `φ` is the image of its
Newton cocharacter. -/
theorem newtonCocharacter_mapDomain {H' : Type*} [CommRing H'] [HopfAlgebra k H']
    [Module.IsTorsionFree L (L ⊗[k] H')] [Group.FG (CharacterGroup k L H')]
    (hsplit' : SplitsOver k L H') (φ : H →ₐc[k] H') (c : (σ : L →ₐ[k] L).TwistedConjClasses H') :
    newtonCocharacter hsplit ho (AlgHom.TwistedConjClasses.mapDomain (σ : L →ₐ[k] L) φ c) =
      (cocharacterMap L φ).rTensor ℚ (newtonCocharacter hsplit' ho c) := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  rw [AlgHom.TwistedConjClasses.mapDomain_mk, newtonCocharacter_mk, newtonCocharacter_mk,
    toAdd_cocharacterOfPoint_mapDomain hsplit hsplit',
    rTensor_cocharacterMap_cocharacterAverage φ (mem_periodicPts_cocharacterAut σ _)]

/-- If `σ` acts on the characters by inversion, all Newton cocharacters vanish. -/
theorem newtonCocharacter_eq_zero_of_smul_eq_inv (hinv : ∀ χ : CharacterGroup k L H, σ • χ = χ⁻¹)
    (c : (σ : L →ₐ[k] L).TwistedConjClasses H) : newtonCocharacter hsplit ho c = 0 := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  have h := cocharacterAut_eq_neg_of_smul_eq_inv hinv
  rw [newtonCocharacter_mk, cocharacterAverage_eq two_ne_zero (by
    rw [IsPeriodicPt, IsFixedPt, iterate_succ_apply, iterate_one, h]
    simp), Finset.sum_range_succ, Finset.sum_range_one, h]
  simp

end Newton

end TauCeti.MultiplicativeType
