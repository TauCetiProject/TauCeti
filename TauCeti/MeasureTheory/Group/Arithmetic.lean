/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.MeasureTheory.Group.Arithmetic
public import TauCeti.Algebra.Star.SelfAdjoint
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Measurable arithmetic operations on subobjects and groups

On an additive group, measurability of subtraction gives measurability of translations
(`TauCeti.measurableAdd_of_measurableSub`).

A `SetLike` subobject closed under multiplication (`MulMemClass`) or inversion (`InvMemClass`)
inherits `MeasurableMul`, `MeasurableMul₂`, and `MeasurableInv` (and their additive counterparts)
from the ambient measurable space with respect to the subtype σ-algebra. Likewise the restriction of
a jointly measurable action to an invariant subset (a `SubMulAction`) is jointly measurable, and
the diagonal action on a product of spaces with measurable constant scalar multiplications has
measurable constant scalar multiplications. An action on configurations `I → S` by reindexing,
`m • ω = ω ∘ σ m`, such as one induced by an action on the index set,
`(g • ω) i = ω (g⁻¹ • i)`, is by measurable maps. The units of a product of monoids are
measurably the product of their units (`MeasurableEquiv.piUnits`).

## Main declarations

* `MulMemClass.measurableMul`, `AddMemClass.measurableAdd`: separately measurable multiplication
  and addition on `MulMemClass` / `AddMemClass` subobjects.
* `MulMemClass.measurableMul₂`, `AddMemClass.measurableAdd₂`: jointly measurable multiplication and
  addition on `MulMemClass` / `AddMemClass` subobjects.
* `InvMemClass.measurableInv`, `NegMemClass.measurableNeg`: measurable inversion and negation on
  `InvMemClass` / `NegMemClass` subobjects.
* `Submonoid.instMeasurableSMul₂`, `AddSubmonoid.instMeasurableVAdd₂`: joint measurability after
  restricting the acting monoid.
* `Subgroup.instMeasurableSMul₂`, `AddSubgroup.instMeasurableVAdd₂`: joint measurability after
  restricting the acting group.
* `SubMulAction.instMeasurableSMul₂`, `SubAddAction.instMeasurableVAdd₂`: the jointly measurable
  action on a `SubMulAction` / `SubAddAction`.
* `Prod.instMeasurableConstSMul`, `Prod.instMeasurableConstVAdd`: the diagonal action on a
  product of spaces with measurable constant scalar multiplications.
* `Units.instDiscreteMeasurableSpace`, `AddUnits.instDiscreteMeasurableSpace`: the units of a
  monoid with the discrete σ-algebra have the discrete σ-algebra.
* `TauCeti.measurableAdd_of_measurableSub`: on an additive group, separately measurable
  subtraction gives separately measurable addition.
* `TauCeti.measurableAdd₂_of_measurableSub₂`: on an additive group, jointly measurable subtraction
  gives jointly measurable addition.
* `TauCeti.measurableEmbedding_divLeft₀`: division of a nonzero constant by the variable is a
  measurable embedding on a group with zero.
* `TauCeti.measurableConstSMul_of_reindex`, `TauCeti.measurableConstVAdd_of_reindex`: an action
  on `I → S` by reindexing, `m • ω = ω ∘ σ m`, has measurable constant scalar multiplications,
  and likewise for additive actions.
* `TauCeti.measurableConstSMul_of_smul_apply`, `TauCeti.measurableConstVAdd_of_vadd_apply`: an
  action on `I → S` given by `(g • ω) i = ω (g⁻¹ • i)` has measurable constant scalar
  multiplications, and likewise for additive actions.
* `MeasurableEquiv.piUnits`, with `MeasurableEquiv.coe_piUnits` and
  `MeasurableEquiv.coe_piUnits_symm`: for any family of monoids with measurable spaces,
  `MulEquiv.piUnits` as a measurable equivalence `(Π i, M i)ˣ ≃ᵐ Π i, (M i)ˣ`, the units carrying
  Mathlib's σ-algebra pulled back along `Units.val`.
* `IsSelfAdjoint.measurable_mulSkewAdjoint`: left multiplication of a skew-adjoint element by a
  fixed self-adjoint element is measurable.
-/

public section

@[to_additive]
instance MulMemClass.measurableMul {M S : Type*} [Mul M] [MeasurableSpace M] [MeasurableMul M]
    [SetLike S M] [MulMemClass S M] (s : S) : MeasurableMul s where
  measurable_const_mul c := (measurable_subtypeVal.const_mul (c : M)).subtype_mk
  measurable_mul_const c := (measurable_subtypeVal.mul_const (c : M)).subtype_mk

@[to_additive AddMemClass.measurableAdd₂]
instance MulMemClass.measurableMul₂ {M S : Type*} [Mul M] [MeasurableSpace M] [MeasurableMul₂ M]
    [SetLike S M] [MulMemClass S M] (s : S) : MeasurableMul₂ s where
  measurable_mul := (measurable_fst.subtypeVal.mul measurable_snd.subtypeVal).subtype_mk

@[to_additive]
instance InvMemClass.measurableInv {G S : Type*} [Inv G] [MeasurableSpace G] [MeasurableInv G]
    [SetLike S G] [InvMemClass S G] (s : S) : MeasurableInv s where
  measurable_inv := measurable_subtypeVal.inv.subtype_mk

/-- Jointly measurable scalar multiplication remains jointly measurable when the scalars
are restricted to a submonoid. -/
@[to_additive AddSubmonoid.instMeasurableVAdd₂
  /-- Jointly measurable vector addition remains jointly measurable when the vectors
are restricted to an additive submonoid. -/]
instance Submonoid.instMeasurableSMul₂ {M X : Type*} [MulOneClass M] [SMul M X]
    [MeasurableSpace M] [MeasurableSpace X] [MeasurableSMul₂ M X] (s : Submonoid M) :
    MeasurableSMul₂ s X :=
  ⟨measurable_fst.subtypeVal.smul measurable_snd⟩

/-- Jointly measurable scalar multiplication remains jointly measurable when the scalars
are restricted to a subgroup. -/
@[to_additive AddSubgroup.instMeasurableVAdd₂
  /-- Jointly measurable vector addition remains jointly measurable when the vectors
are restricted to an additive subgroup. -/]
instance Subgroup.instMeasurableSMul₂ {G X : Type*} [Group G] [SMul G X]
    [MeasurableSpace G] [MeasurableSpace X] [MeasurableSMul₂ G X] (H : Subgroup G) :
    MeasurableSMul₂ H X :=
  H.toSubmonoid.instMeasurableSMul₂

/-- The restriction of a jointly measurable action to an invariant subset is jointly
measurable. -/
@[to_additive SubAddAction.instMeasurableVAdd₂
/-- The restriction of a jointly measurable additive action to an invariant subset is
jointly measurable. -/]
instance SubMulAction.instMeasurableSMul₂ {G X : Type*} [SMul G X] [MeasurableSpace G]
    [MeasurableSpace X] [MeasurableSMul₂ G X] (p : SubMulAction G X) : MeasurableSMul₂ G p :=
  ⟨(measurable_smul.comp (measurable_fst.prodMk (measurable_subtypeVal.comp
    measurable_snd))).subtype_mk⟩

/-- The diagonal action on a product of two spaces with measurable constant scalar
multiplications has measurable constant scalar multiplications. -/
@[to_additive /-- The diagonal additive action on a product of two spaces with measurable
constant translations has measurable constant translations. -/]
instance Prod.instMeasurableConstSMul {M X Y : Type*} [SMul M X] [SMul M Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableConstSMul M X] [MeasurableConstSMul M Y] :
    MeasurableConstSMul M (X × Y) :=
  ⟨fun c ↦ (measurable_fst.const_smul c).prodMk (measurable_snd.const_smul c)⟩

/-- The units of a monoid with the discrete σ-algebra have the discrete σ-algebra: since
`Units.val` is injective, every set of units is the preimage of its image. With a discrete
topology the units are then a Borel space, as for the reflection group `ℤˣ = {±1}`. -/
@[to_additive /-- The additive units of an additive monoid with the discrete σ-algebra have the
discrete σ-algebra: since `AddUnits.val` is injective, every set of additive units is the preimage
of its image. -/]
instance Units.instDiscreteMeasurableSpace {M : Type*} [Monoid M] [MeasurableSpace M]
    [DiscreteMeasurableSpace M] : DiscreteMeasurableSpace Mˣ where
  forall_measurableSet s := ⟨Units.val '' s, .of_discrete, Units.val_injective.preimage_image s⟩

namespace TauCeti

/-- On an additive group, separately measurable subtraction gives separately measurable
addition. -/
theorem measurableAdd_of_measurableSub {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableSub G] : MeasurableAdd G :=
  ⟨fun c ↦ by
      have h : Measurable fun x : G ↦ c - (0 - x) :=
        (measurable_const_sub c).comp (measurable_const_sub 0)
      simpa using h,
    fun c ↦ by
      have h : Measurable fun x : G ↦ x - -c := measurable_sub_const (-c)
      simpa using h⟩

/-- On an additive group, jointly measurable subtraction gives jointly measurable addition, by
`x + y = x - (0 - y)`. -/
theorem measurableAdd₂_of_measurableSub₂ {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableSub₂ G] : MeasurableAdd₂ G :=
  ⟨by
    have h : Measurable fun p : G × G ↦ p.1 - (0 - p.2) :=
      measurable_fst.sub (measurable_const.sub measurable_snd)
    simpa using h⟩

/-- On a group with zero with measurable left multiplications and inversion, division of a
nonzero constant by the variable is a measurable embedding. -/
theorem measurableEmbedding_divLeft₀ {G₀ : Type*} [GroupWithZero G₀] [MeasurableSpace G₀]
    [MeasurableConstSMul G₀ G₀] [MeasurableInv G₀] {c : G₀} (hc : c ≠ 0) :
    MeasurableEmbedding (c / ·) := by
  simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using
    (measurableEmbedding_const_smul₀ (α := G₀) hc).comp measurableEmbedding_inv

/-- An action on configurations by reindexing, `m • ω = ω ∘ σ m`, is by measurable maps. -/
@[to_additive /-- An additive action on configurations by reindexing, `m +ᵥ ω = ω ∘ σ m`, is by
measurable maps. -/]
theorem measurableConstSMul_of_reindex {M I S : Type*} [MeasurableSpace S] [SMul M (I → S)]
    {σ : M → I → I} (hsmul : ∀ (m : M) (ω : I → S), m • ω = ω ∘ σ m) :
    MeasurableConstSMul M (I → S) where
  measurable_const_smul m := by
    rw [show (fun ω : I → S => m • ω) = fun ω i => ω (σ m i) from funext (hsmul m)]
    exact Measurable.of_eval fun i => measurable_pi_apply _

/-- An action on configurations given by `(g • ω) i = ω (g⁻¹ • i)`, such as Mathlib's
`arrowAction`, is by measurable maps. -/
@[to_additive /-- An additive action on configurations given by `(g +ᵥ ω) i = ω (-g +ᵥ i)` is by
measurable maps. -/]
theorem measurableConstSMul_of_smul_apply {Γ I S : Type*} [Group Γ] [MulAction Γ I]
    [MeasurableSpace S] [SMul Γ (I → S)] (hσ : ∀ (g : Γ) (ω : I → S) i, (g • ω) i = ω (g⁻¹ • i)) :
    MeasurableConstSMul Γ (I → S) :=
  measurableConstSMul_of_reindex (σ := fun g i => g⁻¹ • i) fun g ω => funext (hσ g ω)

end TauCeti

namespace MeasurableEquiv

variable {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] [∀ i, MeasurableSpace (M i)]

/-- For any family of monoids with measurable spaces, `MulEquiv.piUnits` as a measurable
equivalence `(Π i, M i)ˣ ≃ᵐ Π i, (M i)ˣ`. Both directions are measurable because the units carry
the σ-algebra pulled back along `Units.val`, and the values of either side are coordinates of the
values of the other. -/
def piUnits : (Π i, M i)ˣ ≃ᵐ Π i, (M i)ˣ where
  toEquiv := MulEquiv.piUnits.toEquiv
  measurable_toFun := by
    refine Measurable.of_eval fun i ↦ measurable_comap_iff.2 ?_
    simp only [Function.comp_def, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
      MulEquiv.val_piUnits_apply]
    exact (measurable_pi_apply i).comp (comap_measurable Units.val)
  measurable_invFun := by
    refine measurable_comap_iff.2 <| Measurable.of_eval fun i ↦ ?_
    simp only [Function.comp_def, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv_symm,
      MulEquiv.val_piUnits_symm_apply]
    exact (comap_measurable Units.val).comp (measurable_pi_apply i)

@[simp]
theorem coe_piUnits : ⇑(piUnits (M := M)) = MulEquiv.piUnits :=
  (rfl)

@[simp]
theorem coe_piUnits_symm : ⇑(piUnits (M := M)).symm = MulEquiv.piUnits.symm :=
  (rfl)

end MeasurableEquiv

/-- Left multiplication of a skew-adjoint element by a fixed self-adjoint element is measurable. -/
theorem IsSelfAdjoint.measurable_mulSkewAdjoint {A : Type*} [NonUnitalNonAssocCommRing A]
    [StarRing A] [MeasurableSpace A] [MeasurableMul A] {u : A} (hu : IsSelfAdjoint u) :
    Measurable hu.mulSkewAdjoint := by
  refine measurable_comap_iff.mpr ?_
  simpa only [Function.comp_def, hu.coe_mulSkewAdjoint] using
    (measurable_const_mul u).comp measurable_subtypeVal
