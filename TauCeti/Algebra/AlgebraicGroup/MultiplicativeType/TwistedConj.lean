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
* `TauCeti.MultiplicativeType.twistedConjClasses_mk_eq_mk_iff_of_inv`,
  `TauCeti.MultiplicativeType.newtonCocharacter_eq_zero_of_inv`: if `σ` acts on `X` by inversion,
  the classes are determined by their cocharacters modulo `2`, and all Newton cocharacters vanish.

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
noncomputable abbrev cocharacterAut (σ : L ≃ₐ[k] L) :
    CocharacterGroup k L H ≃+ CocharacterGroup k L H :=
  (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ).intDualAddEquiv

/-- The action of `σ` on cocharacters is contragredient to the action on characters. -/
theorem cocharacterAut_apply (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H) :
    cocharacterAut H σ l = (ofMulDistribMulAction (L ≃ₐ[k] L) (CharacterGroup k L H)).dual σ l :=
  LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, MulEquiv.intDualAddEquiv_apply_ofMul, dual_apply,
      Module.Dual.transpose_apply, LinearMap.comp_apply, ofMulDistribMulAction_apply_apply,
      toMul_ofMul, MulDistribMulAction.toMulEquiv_symm_apply]

/-- If `σ` acts on the characters by inversion, it acts on the cocharacters by `-1`. -/
theorem cocharacterAut_eq_neg_of_inv {σ : L ≃ₐ[k] L}
    (hinv : ∀ χ : CharacterGroup k L H, σ • χ = χ⁻¹) : cocharacterAut H σ = AddEquiv.neg _ := by
  refine AddEquiv.ext fun l ↦ LinearMap.ext fun x ↦ ?_
  have h : (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ).symm x.toMul = x.toMul⁻¹ := by
    rw [MulEquiv.symm_apply_eq, MulDistribMulAction.toMulEquiv_apply, hinv, inv_inv]
  rw [← ofMul_toMul x, MulEquiv.intDualAddEquiv_apply_ofMul, h, ofMul_inv, map_neg,
    AddEquiv.neg_apply, LinearMap.neg_apply]

/-- The average of a cocharacter over `L` over the powers of an automorphism `σ` of `L` over `k`, as
a rational cocharacter. -/
noncomputable abbrev cocharacterAverage (σ : L ≃ₐ[k] L) (l : CocharacterGroup k L H) :
    RationalCocharacterGroup k L H :=
  (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ).intDualAverage l

/-- If `σⁿ` fixes `λ` and `n ≠ 0`, the average of `λ` is the sum of the `σⁱ λ` for `i < n`, divided
by `n`. -/
theorem cocharacterAverage_eq {σ : L ≃ₐ[k] L} {n : ℕ} (hn : n ≠ 0) {l : CocharacterGroup k L H}
    (hl : IsPeriodicPt (cocharacterAut H σ) n l) :
    cocharacterAverage σ l =
      (∑ i ∈ Finset.range n, (cocharacterAut H σ)^[i] l) ⊗ₜ (n : ℚ)⁻¹ :=
  MulEquiv.intDualAverage_eq _ hn hl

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
  rw [rationalCocharacterRepresentation_def, tprod_apply, h, htriv, ← LinearMap.rTensor_def]
  exact MulEquiv.rTensor_intDualAddEquiv_intDualAverage _ l

/-- If `σⁿ` fixes the characters and `n ≠ 0`, the pairing of the average of `λ` with a character `χ`
is the average of the values of `λ` at the `σʲ χ` for `j < n`. -/
theorem dualTensorHom_cocharacterAverage_apply {σ : L ≃ₐ[k] L} {n : ℕ} (hn : n ≠ 0)
    (hσ : ∀ χ : CharacterGroup k L H,
      IsPeriodicPt (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ) n χ)
    (l : CocharacterGroup k L H) (χ : CharacterGroup k L H) :
    dualTensorHom ℤ _ ℚ (cocharacterAverage σ l) (.ofMul χ) =
      (∑ j ∈ Finset.range n, l (.ofMul (σ ^ j • χ)) : ℤ) / n := by
  have hsymm : (MulDistribMulAction.toMulEquiv (CharacterGroup k L H) σ).symm =
      MulDistribMulAction.toMulEquiv _ σ⁻¹ :=
    MulEquiv.ext fun χ ↦ by
      rw [MulDistribMulAction.toMulEquiv_symm_apply, MulDistribMulAction.toMulEquiv_apply]
  -- as the average is invariant, `χ` can be replaced by `σ⁻¹ χ`
  rw [← rationalCocharacterRepresentation_cocharacterAverage,
    dualTensorHom_rationalCocharacterRepresentation_apply,
    MulEquiv.dualTensorHom_intDualAverage_apply _ hn (MulEquiv.isPeriodicPt_intDualAddEquiv _ hσ l),
    ← Finset.sum_range_reflect, hsymm]
  -- reversing the sum over a period turns `σ⁻¹` into `σ`
  refine congrArg (fun m : ℤ ↦ (m : ℚ) / n) (Finset.sum_congr rfl fun j hj ↦
    congrArg (fun x ↦ l (.ofMul x)) ?_)
  have hj' : n - 1 - j + 1 + j = n := by grind
  rw [MulDistribMulAction.iterate_toMulEquiv_apply, smul_smul, ← pow_succ, inv_pow,
    inv_smul_eq_iff, smul_smul, ← pow_add, hj',
    MulDistribMulAction.isPeriodicPt_toMulEquiv_iff.mp (hσ χ)]

end Cocharacter

variable {k L H : Type*} [CommRing k] [CommRing L] [IsDomain L] [Algebra k L] [CommRing H]
  [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)]

/-- The average of cocharacters is additive if the group of characters is finitely generated. -/
theorem cocharacterAverage_add [Group.FG (CharacterGroup k L H)] (σ : L ≃ₐ[k] L)
    (l m : CocharacterGroup k L H) :
    cocharacterAverage σ (l + m) = cocharacterAverage σ l + cocharacterAverage σ m :=
  have ⟨n, hn, h⟩ := exists_isPeriodicPt_groupLike H σ
  have hper (l : CocharacterGroup k L H) : l ∈ periodicPts (cocharacterAut H σ) :=
    ⟨n, Nat.pos_of_ne_zero hn, MulEquiv.isPeriodicPt_intDualAddEquiv _ h l⟩
  MulEquiv.intDualAverage_add _ (hper l) (hper m)

variable (hsplit : SplitsOver k L H)

/-- The point `λ(u)` of a group which is diagonalizable over `L`, for a cocharacter `λ` over `L` and
`u` in `Lˣ`. The character `χ` takes the value `u ^ λ(χ)` there. -/
noncomputable def pointOfCocharacter (u : Lˣ) :
    Multiplicative (CocharacterGroup k L H) →* WithConv (H →ₐ[k] L) :=
  (splitPointsMulEquiv L hsplit).symm.toMonoidHom.comp (MonoidHom.ofIntDual u)

@[simp]
theorem splitPointsMulEquiv_pointOfCocharacter (u : Lˣ)
    (l : Multiplicative (CocharacterGroup k L H)) :
    splitPointsMulEquiv L hsplit (pointOfCocharacter hsplit u l) = MonoidHom.ofIntDual u l :=
  MulEquiv.apply_symm_apply _ _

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
  rw [cocharacterOfPoint_apply, cocharacterOfPoint_apply,
    ← MonoidHom.toAdd_toIntDual_conjComp ho]
  exact congr((MonoidHom.toIntDual o ($(splitPointsMulEquiv_comp_mapValue hsplit σ) b)).toAdd)

/-- The image under `σ` of the point `λ(u)` is the point `(σ λ)(σ u)`. -/
theorem mapValue_pointOfCocharacter (σ : L ≃ₐ[k] L) (u : Lˣ) (l : CocharacterGroup k L H) :
    AlgHom.mapValue (σ : L →ₐ[k] L) (pointOfCocharacter hsplit u (.ofAdd l)) =
      pointOfCocharacter hsplit (Units.map (σ : L →* L) u) (.ofAdd (cocharacterAut H σ l)) := by
  apply (splitPointsMulEquiv L hsplit).injective
  rw [splitPointsMulEquiv_pointOfCocharacter, ← MonoidHom.conjComp_ofIntDual,
    ← splitPointsMulEquiv_pointOfCocharacter hsplit]
  exact DFunLike.congr_fun (splitPointsMulEquiv_comp_mapValue hsplit σ) _

section Classes

variable [Group.FG (CharacterGroup k L H)] [IsMulTorsionFree (CharacterGroup k L H)]
  (ho : o.comp (Units.map (σ : L →* L)) = o) (hsurj : Surjective o)
  (hlang : ∀ n ≠ 0, (o.ker : Set Lˣ) ⊆ Set.range (commutatorMap (Units.map (σ : L →* L))^[n]))

/-- **The `σ`-conjugacy classes of a torus which splits over `L`.** Let `T = Spec H` be an affine
group over `k` which is diagonalizable over `L` and whose group `X` of characters over `L` is
finitely generated and torsion-free. Let `o : Lˣ → ℤ` be a surjective `σ`-invariant homomorphism
such that, for every `n ≠ 0`, each element of its kernel has the form `z / σⁿ z`. Then the
`σ`-conjugacy classes of `T(L)` are in bijection with the coinvariants of `σ` on `Hom(X, ℤ)`, the
class of `b` going to the class of its cocharacter `χ ↦ o (χ(b))`. -/
noncomputable def twistedConjClassesEquivCoinvariants :
    (σ : L →ₐ[k] L).TwistedConjClasses H ≃
      (cocharacterAut H σ).zpowersRepresentation.Coinvariants :=
  (MonoidHom.TwistedConjClasses.congr (splitPointsMulEquiv L hsplit)
    (splitPointsMulEquiv_comp_mapValue hsplit σ)).trans <|
      have := Module.free_int_of_isAddTorsionFree (Additive (CharacterGroup k L H))
      MonoidHom.conjCompClassesEquivCoinvariants ho hsurj <|
        let ⟨n, hn, h⟩ := exists_isPeriodicPt_groupLike H σ
        ⟨n, h, hlang n hn⟩

/-- The bijection sends the class of `b` to the class of the cocharacter of `b`. -/
@[simp]
theorem twistedConjClassesEquivCoinvariants_mk (b : WithConv (H →ₐ[k] L)) :
    twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang (.mk _ b) =
      Coinvariants.mk (cocharacterAut H σ).zpowersRepresentation
        (cocharacterOfPoint hsplit o b).toAdd := by
  have := Module.free_int_of_isAddTorsionFree (Additive (CharacterGroup k L H))
  rw [twistedConjClassesEquivCoinvariants, Equiv.trans_apply, MonoidHom.TwistedConjClasses.congr_mk,
    MonoidHom.conjCompClassesEquivCoinvariants_mk, cocharacterOfPoint_apply]

/-- The class of points that corresponds to the class of a cocharacter `λ` is the class of `λ(u)`,
for every `u` with `o u = 1`. -/
theorem twistedConjClassesEquivCoinvariants_symm_mk {u : Lˣ} (hu : o u = .ofAdd 1)
    (l : CocharacterGroup k L H) :
    (twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang).symm
        (Coinvariants.mk (cocharacterAut H σ).zpowersRepresentation l) =
      .mk _ (pointOfCocharacter hsplit u (.ofAdd l)) := by
  rw [Equiv.symm_apply_eq, twistedConjClassesEquivCoinvariants_mk,
    cocharacterOfPoint_pointOfCocharacter hsplit hu, toAdd_ofAdd]

include ho hsurj hlang in
/-- If `σ` acts on the characters by inversion, two points are `σ`-conjugate exactly when their
cocharacters agree modulo `2`. -/
theorem twistedConjClasses_mk_eq_mk_iff_of_inv
    (hinv : ∀ χ : CharacterGroup k L H, σ • χ = χ⁻¹) (b c : WithConv (H →ₐ[k] L)) :
    (.mk _ b : (σ : L →ₐ[k] L).TwistedConjClasses H) = .mk _ c ↔
      ∃ m, m + m + (cocharacterOfPoint hsplit o b).toAdd =
        (cocharacterOfPoint hsplit o c).toAdd := by
  rw [← (twistedConjClassesEquivCoinvariants hsplit ho hsurj hlang).injective.eq_iff,
    twistedConjClassesEquivCoinvariants_mk, twistedConjClassesEquivCoinvariants_mk,
    AddEquiv.zpowersRepresentation_mk_eq_mk_iff]
  refine exists_congr fun m ↦ ?_
  rw [cocharacterAut_eq_neg_of_inv hinv, AddEquiv.neg_apply, sub_neg_eq_add, add_right_comm]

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
    obtain ⟨n, hn, h⟩ := exists_isPeriodicPt_groupLike H σ
    rw [MonoidHom.toAdd_apply_mul_mul_inv_map (toAdd_cocharacterOfPoint_mapValue hsplit ho),
      add_comm (cocharacterOfPoint hsplit o b).toAdd]
    exact MulEquiv.intDualAverage_add_sub _
      ⟨n, Nat.pos_of_ne_zero hn, MulEquiv.isPeriodicPt_intDualAddEquiv _ h _⟩ _

/-- The Newton cocharacter of the class of `b` is the average of the cocharacter of `b`. -/
@[simp]
theorem newtonCocharacter_mk (b : WithConv (H →ₐ[k] L)) :
    newtonCocharacter hsplit ho (.mk _ b) =
      cocharacterAverage σ (cocharacterOfPoint hsplit o b).toAdd :=
  MonoidHom.TwistedConjClasses.lift_mk _ _ b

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

/-- If `σ` acts on the characters by inversion, all Newton cocharacters vanish. -/
theorem newtonCocharacter_eq_zero_of_inv (hinv : ∀ χ : CharacterGroup k L H, σ • χ = χ⁻¹)
    (c : (σ : L →ₐ[k] L).TwistedConjClasses H) : newtonCocharacter hsplit ho c = 0 := by
  obtain ⟨b, rfl⟩ := MonoidHom.TwistedConjClasses.mk_surjective _ c
  have h := cocharacterAut_eq_neg_of_inv hinv
  rw [newtonCocharacter_mk, cocharacterAverage_eq two_ne_zero (by
    rw [IsPeriodicPt, IsFixedPt, iterate_succ_apply, iterate_one, h]
    simp), Finset.sum_range_succ, Finset.sum_range_one, h]
  simp

end Newton

end TauCeti.MultiplicativeType
