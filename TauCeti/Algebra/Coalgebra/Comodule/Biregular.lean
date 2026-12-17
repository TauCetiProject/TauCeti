/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.LeftRegular
import TauCeti.Algebra.Coalgebra.Comodule.OfInjective

/-!
# The two-sided regular comodule of a Hopf algebra

Let `H` be a Hopf algebra over a commutative semiring `R`, for instance the coordinate algebra
of an affine group `G`. The group `G × G` acts on the functions on `G` by

```text
((a, b) · f)(g) = f(a⁻¹ g b),
```

the first factor by left translation by the inverse and the second by right translation. In
coordinates this is a right comodule structure on `H` over the tensor product coalgebra
`H ⊗ H`, the coordinate coalgebra of `G × G`, with coaction

```text
f ↦ ∑ f₍₂₎ ⊗ (S f₍₁₎ ⊗ f₍₃₎).
```

This file constructs it as `TauCeti.Comodule.biregular`. Restricting the action to the second
factor gives the regular comodule, with coaction the comultiplication, and restricting it to the
first factor gives the left regular comodule `TauCeti.Comodule.leftRegular`. A group-like
element `a`, that is, a character of `G`, satisfies `(x, y) · a = a(x)⁻¹ a(y) a`: its coaction is
`a ⊗ (S a ⊗ a)`.

The comodule laws are inherited from the regular comodule of `H ⊗ H` through the embedding
`f ↦ ∑ S f₍₁₎ ⊗ f₍₂₎`, which sends a function `f` on `G` to the function `(x, y) ↦ f(x⁻¹ y)` on
`G × G` and intertwines the action above with right translation by `G × G`.

## Main declarations

* `TauCeti.Comodule.biregularCoact`: the coaction `f ↦ ∑ f₍₂₎ ⊗ (S f₍₁₎ ⊗ f₍₃₎)`.
* `TauCeti.Comodule.biregular`: the two-sided regular comodule structure of `H` over `H ⊗ H`.
* `TauCeti.Comodule.lTensor_lid_comp_rTensor_counit_comp_biregularCoact` and
  `TauCeti.Comodule.lTensor_rid_comp_lTensor_counit_comp_biregularCoact`: the restrictions to the
  two factors are the comultiplication and the left regular coaction.
* `TauCeti.Comodule.biregularCoact_of_isGroupLikeElem`: the coaction of a group-like element.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.2.7 and I.3.7.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

universe u v

noncomputable section

variable {R : Type u} {H : Type v} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

variable (R H) in
/-- The two-sided regular coaction of a Hopf algebra `H` on itself over `H ⊗ H`,
`f ↦ ∑ f₍₂₎ ⊗ (S f₍₁₎ ⊗ f₍₃₎)`: the left regular coaction applied to the first factor of the
comultiplication. On the functions on an affine group `G` it is the action
`((a, b) · f)(g) = f(a⁻¹ g b)` of `G × G`. -/
def biregularCoact : H →ₗ[R] H ⊗[R] (H ⊗[R] H) :=
  (TensorProduct.assoc R H H H).toLinearMap ∘ₗ (leftRegularCoact R H).rTensor H ∘ₗ
    Coalgebra.comul

/-- The two-sided regular coaction is the left regular coaction applied to the first factor of
the comultiplication. -/
theorem biregularCoact_def :
    biregularCoact R H = (TensorProduct.assoc R H H H).toLinearMap ∘ₗ
      (leftRegularCoact R H).rTensor H ∘ₗ Coalgebra.comul :=
  (rfl)

/-- The two-sided regular coaction of `f` is the reassociated left regular coaction on the first
factor of `Δ f`. -/
theorem biregularCoact_apply (f : H) :
    biregularCoact R H f = TensorProduct.assoc R H H H
      ((leftRegularCoact R H).rTensor H (Coalgebra.comul f)) :=
  (rfl)

/-- The two-sided regular coaction of a group-like element `a` is `a ⊗ (S a ⊗ a)`: a character
`a` of the group satisfies `(x, y) · a = a(x)⁻¹ a(y) a`. -/
theorem biregularCoact_of_isGroupLikeElem {a : H} (ha : IsGroupLikeElem R a) :
    biregularCoact R H a = a ⊗ₜ[R] (HopfAlgebra.antipode R a ⊗ₜ[R] a) := by
  rw [biregularCoact_apply, ha.comul_eq_tmul_self, LinearMap.rTensor_tmul,
    leftRegularCoact_of_isGroupLikeElem ha, TensorProduct.assoc_tmul]

/-- **Restriction to the second factor.** Applying the counit to the first factor of `H ⊗ H`
turns the two-sided regular coaction into the comultiplication: the subgroup `1 × G` of `G × G`
acts on functions by right translation. -/
theorem lTensor_lid_comp_rTensor_counit_comp_biregularCoact :
    ((TensorProduct.lid R H).toLinearMap ∘ₗ Coalgebra.counit.rTensor H).lTensor H ∘ₗ
      biregularCoact R H = Coalgebra.comul := by
  -- On `(x ⊗ y) ⊗ z` the composite with the associator is `x ⊗ ε(y) z`, so the counit law of
  -- the left regular coaction applies to the first factor.
  have h (t : (H ⊗[R] H) ⊗[R] H) :
      ((TensorProduct.lid R H).toLinearMap ∘ₗ Coalgebra.counit.rTensor H).lTensor H
          (TensorProduct.assoc R H H H t) =
        ((TensorProduct.rid R H).toLinearMap ∘ₗ Coalgebra.counit.lTensor H).rTensor H t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t z =>
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul x y => simp [TensorProduct.smul_tmul]
  ext f
  rw [LinearMap.comp_apply, biregularCoact_apply, h, ← LinearMap.comp_apply (LinearMap.rTensor H _),
    ← LinearMap.rTensor_comp, LinearMap.comp_assoc, lTensor_counit_comp_leftRegularCoact]
  have hid : (TensorProduct.rid R H).toLinearMap ∘ₗ (TensorProduct.mk R H R).flip 1 =
      LinearMap.id := by
    ext x
    simp
  rw [hid, LinearMap.rTensor_id, LinearMap.id_apply]

/-- **Restriction to the first factor.** Applying the counit to the second factor of `H ⊗ H`
turns the two-sided regular coaction into the left regular coaction: the subgroup `G × 1` of
`G × G` acts on functions by left translation by the inverse. -/
theorem lTensor_rid_comp_lTensor_counit_comp_biregularCoact :
    ((TensorProduct.rid R H).toLinearMap ∘ₗ Coalgebra.counit.lTensor H).lTensor H ∘ₗ
      biregularCoact R H = leftRegularCoact R H := by
  -- On `(x ⊗ y) ⊗ z` the composite with the associator is `ε(z) (x ⊗ y)`, so the left regular
  -- coaction is applied to `∑ f₍₁₎ ε(f₍₂₎) = f`.
  have h (t : H ⊗[R] H) :
      ((TensorProduct.rid R H).toLinearMap ∘ₗ Coalgebra.counit.lTensor H).lTensor H
          (TensorProduct.assoc R H H H ((leftRegularCoact R H).rTensor H t)) =
        leftRegularCoact R H (TensorProduct.rid R H (Coalgebra.counit.lTensor H t)) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x z =>
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
      induction leftRegularCoact R H x using TensorProduct.inductionOn with
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, smul_add, ha, hb]
      | tmul a b => simp [TensorProduct.smul_tmul']
  ext f
  rw [LinearMap.comp_apply, biregularCoact_apply, h, Coalgebra.lTensor_counit_comul,
    TensorProduct.rid_tmul, one_smul]

/-! ### The comodule laws -/

variable (R H) in
/-- The map `f ↦ ∑ S f₍₁₎ ⊗ f₍₂₎`, which sends a function `f` on a group to the function
`(x, y) ↦ f(x⁻¹ y)` on its square. It embeds the two-sided regular comodule into the regular
comodule of `H ⊗ H`. -/
private def antipodeComul : H →ₗ[R] H ⊗[R] H :=
  (HopfAlgebra.antipode R).rTensor H ∘ₗ Coalgebra.comul

/-- Evaluating `(x, y) ↦ f(x⁻¹ y)` at `x = 1` recovers `f`. -/
private theorem lid_comp_rTensor_counit_comp_antipodeComul :
    ((TensorProduct.lid R H).toLinearMap ∘ₗ Coalgebra.counit.rTensor H) ∘ₗ antipodeComul R H =
      LinearMap.id := by
  ext f
  rw [antipodeComul, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply (LinearMap.rTensor H _), ← LinearMap.rTensor_comp,
    HopfAlgebra.counit_comp_antipode, Coalgebra.rTensor_counit_comul]
  simp

variable (R H) in
/-- The map `((a ⊗ b) ⊗ c) ⊗ d ↦ (S b ⊗ c) ⊗ (S a ⊗ d)`, through which both sides of the
equivariance of `antipodeComul` factor. -/
private def antipodeShuffle : ((H ⊗[R] H) ⊗[R] H) ⊗[R] H →ₗ[R] (H ⊗[R] H) ⊗[R] (H ⊗[R] H) :=
  (TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap ∘ₗ
    (TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) ∘ₗ
      (TensorProduct.comm R H H).toLinearMap).rTensor (H ⊗[R] H) ∘ₗ
    (TensorProduct.assoc R (H ⊗[R] H) H H).toLinearMap

/-- The shuffle on a pure tensor. -/
private theorem antipodeShuffle_tmul (a b c d : H) :
    antipodeShuffle R H (((a ⊗ₜ[R] b) ⊗ₜ[R] c) ⊗ₜ[R] d) =
      (HopfAlgebra.antipode R b ⊗ₜ[R] c) ⊗ₜ[R] (HopfAlgebra.antipode R a ⊗ₜ[R] d) := by
  simp [antipodeShuffle]

/-- The two-sided regular coaction followed by the embedding `antipodeComul` is the shuffle of
the threefold comultiplication `f ↦ ((f₍₁₎ ⊗ f₍₂₎) ⊗ f₍₃₎) ⊗ f₍₄₎`. -/
private theorem rTensor_antipodeComul_biregularCoact (f : H) :
    (antipodeComul R H).rTensor (H ⊗[R] H) (biregularCoact R H f) =
      antipodeShuffle R H ((Coalgebra.comul.rTensor H).rTensor H
        (Coalgebra.comul.rTensor H (Coalgebra.comul f))) := by
  -- The left regular coaction is the swapped comultiplication with the antipode on the right.
  have hleft : leftRegularCoact R H = ((HopfAlgebra.antipode R).lTensor H ∘ₗ
      (TensorProduct.comm R H H).toLinearMap) ∘ₗ Coalgebra.comul :=
    LinearMap.ext fun f ↦ leftRegularCoact_apply f
  -- Move the comultiplication of `antipodeComul` in front of the shuffle of the first two legs.
  have h₁ (t : (H ⊗[R] H) ⊗[R] H) :
      (antipodeComul R H).rTensor (H ⊗[R] H) (TensorProduct.assoc R H H H
          (((HopfAlgebra.antipode R).lTensor H ∘ₗ
            (TensorProduct.comm R H H).toLinearMap).rTensor H t)) =
        antipodeShuffle R H ((TensorProduct.assoc R H H H).symm.toLinearMap.rTensor H
          ((Coalgebra.comul.lTensor H).rTensor H t)) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t c =>
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a b =>
        simp only [antipodeComul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
          LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
          TensorProduct.assoc_tmul]
        induction Coalgebra.comul (R := R) b using TensorProduct.inductionOn with
        | add x y hx hy =>
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hx, hy]
        | tmul x y => simp [antipodeShuffle_tmul]
  rw [biregularCoact_apply, hleft, LinearMap.rTensor_comp, LinearMap.comp_apply, h₁,
    ← LinearMap.comp_apply (LinearMap.rTensor H _) (LinearMap.rTensor H _),
    ← LinearMap.rTensor_comp,
    ← LinearMap.comp_apply (LinearMap.rTensor H _) (LinearMap.rTensor H _),
    ← LinearMap.rTensor_comp, LinearMap.comp_assoc, Coalgebra.coassoc_symm,
    LinearMap.rTensor_comp, LinearMap.comp_apply]

/-- The embedding `antipodeComul` followed by the comultiplication of `H ⊗ H` is the shuffle of
the threefold comultiplication `f ↦ ((f₍₁₎ ⊗ f₍₂₎) ⊗ f₍₃₎) ⊗ f₍₄₎`. -/
private theorem comul_antipodeComul (f : H) :
    Coalgebra.comul (R := R) (antipodeComul R H f) =
      antipodeShuffle R H ((Coalgebra.comul.rTensor H).rTensor H
        (Coalgebra.comul.rTensor H (Coalgebra.comul f))) := by
  -- The comultiplication of `H ⊗ H` on `S x ⊗ y`, by antimultiplicativity of the antipode.
  have h₁ (t : H ⊗[R] H) :
      Coalgebra.comul (R := R) ((HopfAlgebra.antipode R).rTensor H t) =
        TensorProduct.tensorTensorTensorComm R H H H H
          ((TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R) ∘ₗ
            (TensorProduct.comm R H H).toLinearMap).rTensor (H ⊗[R] H)
              (TensorProduct.map Coalgebra.comul Coalgebra.comul t)) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.comul_tmul,
        TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, TensorProduct.map_tmul,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq]
  -- Coassociativity and the naturality of the associator in its first argument.
  have h₂ : TensorProduct.map Coalgebra.comul Coalgebra.comul (Coalgebra.comul (R := R) f) =
      TensorProduct.assoc R (H ⊗[R] H) H H ((Coalgebra.comul.rTensor H).rTensor H
        (Coalgebra.comul.rTensor H (Coalgebra.comul f))) := by
    rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, ← Coalgebra.coassoc_apply,
      LinearMap.rTensor_tensor, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [antipodeComul, LinearMap.comp_apply, h₁, h₂]
  simp only [antipodeShuffle, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

/-- The comodule structure with coaction `biregularCoact` inherited from the regular comodule of
`H ⊗ H`. The public structure `biregular` has the same coaction, definitionally. -/
@[implicit_reducible]
private def biregularOfInjective : Comodule R (H ⊗[R] H) H :=
  ofInjective (biregularCoact R H) (antipodeComul R H)
    (Function.LeftInverse.injective (g := (TensorProduct.lid R H).toLinearMap ∘ₗ
      Coalgebra.counit.rTensor H) (LinearMap.congr_fun lid_comp_rTensor_counit_comp_antipodeComul))
    (Function.LeftInverse.injective
      (g := ((TensorProduct.lid R H).toLinearMap ∘ₗ Coalgebra.counit.rTensor H).rTensor _)
      fun z ↦ by
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
          lid_comp_rTensor_counit_comp_antipodeComul, LinearMap.rTensor_id, LinearMap.id_apply])
    (LinearMap.ext fun f ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, rTensor_antipodeComul_biregularCoact,
        instSelf_coact, comul_antipodeComul])

/-- The two-sided regular coaction is coassociative. -/
theorem biregularCoact_coassoc :
    TensorProduct.assoc R H (H ⊗[R] H) (H ⊗[R] H) ∘ₗ
        (biregularCoact R H).rTensor (H ⊗[R] H) ∘ₗ biregularCoact R H =
      (Coalgebra.comul (R := R) (A := H ⊗[R] H)).lTensor H ∘ₗ biregularCoact R H := by
  have h := (biregularOfInjective (R := R) (H := H)).coassoc
  rwa [biregularOfInjective, ofInjective_coact] at h

/-- The counit law of the two-sided regular coaction. -/
theorem lTensor_counit_comp_biregularCoact :
    (Coalgebra.counit (R := R) (A := H ⊗[R] H)).lTensor H ∘ₗ biregularCoact R H =
      (TensorProduct.mk R H R).flip 1 := by
  have h := (biregularOfInjective (R := R) (H := H)).lTensor_counit_comp_coact
  rwa [biregularOfInjective, ofInjective_coact] at h

variable (R H) in
/-- The two-sided regular comodule structure of a Hopf algebra `H` over the coalgebra `H ⊗ H`,
with coaction `f ↦ ∑ f₍₂₎ ⊗ (S f₍₁₎ ⊗ f₍₃₎)`. For the coordinate algebra of an affine group `G`
it is the representation `((a, b) · f)(g) = f(a⁻¹ g b)` of `G × G` on the functions on `G`.

This is deliberately not a global instance: select it explicitly, typically as a local
instance. -/
@[instance_reducible]
def biregular : Comodule R (H ⊗[R] H) H where
  coact := biregularCoact R H
  coassoc := biregularCoact_coassoc
  lTensor_counit_comp_coact := lTensor_counit_comp_biregularCoact

/-- The coaction of the two-sided regular comodule is `biregularCoact`. -/
@[simp]
theorem biregular_coact :
    letI := biregular R H
    coact (R := R) (C := H ⊗[R] H) (M := H) = biregularCoact R H := (rfl)

end

end TauCeti.Comodule
