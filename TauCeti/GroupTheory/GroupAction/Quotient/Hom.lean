/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Equivariant maps out of a coset space

For a subgroup `H` of a group `G` and a `G`-set `S`, an equivariant map `G ⧸ H →[G] S` is
determined by the image of the base coset, and this image is a point of `S` fixed by `H`. This
describes the `G`-set maps out of a transitive `G`-set by their evaluation at one point, and it
computes the effect of a change of base point between two coset spaces.

## Main definitions

* `Subgroup.quotientHom`: the equivariant map `G ⧸ H →[G] S` sending the coset of `x` to `x • s`,
  for a point `s` fixed by `H`.
* `Subgroup.quotientHomEquivFixedPoints`: evaluation at the base coset is a bijection between
  `G ⧸ H →[G] S` and the fixed points of `H` in `S`.

## Main results

* `Subgroup.quotientHomEquivFixedPoints_symm_apply_mk`: the inverse of the evaluation sends a
  fixed point `s` to the map `x H ↦ x • s`.
* `Subgroup.quotientHomEquivFixedPoints_comp`: the evaluation is natural in `S`.
* `Subgroup.mk_mem_fixedPoints_quotient_iff`: the coset of `g` is fixed by `K` in `G ⧸ H` exactly
  when `g⁻¹ k g ∈ H` for every `k ∈ K`.
* `Subgroup.quotientHomEquivFixedPoints_comp_quotientHom`: if `K` fixes the coset of `g` in
  `G ⧸ H`, then precomposing with the map `x K ↦ x g H` and evaluating at `K` is the same as
  evaluating at `H` and applying `g`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section V.1.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G] (H K : Subgroup G) {S : Type*} [MulAction G S]

/-- The equivariant map `G ⧸ H →[G] S` sending the coset of `x` to `x • s`, for a point `s` of `S`
fixed by `H`. -/
def quotientHom (s : S) (hs : s ∈ MulAction.fixedPoints H S) : G ⧸ H →[G] S where
  toFun q := Quotient.liftOn' q (· • s) fun a b hab => by
    have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have h : (a⁻¹ * b) • s = s := MulAction.mem_fixedPoints.1 hs ⟨a⁻¹ * b, hab'⟩
    calc a • s = a • (a⁻¹ * b) • s := by rw [h]
      _ = b • s := by rw [smul_smul, mul_inv_cancel_left]
  map_smul' g q := Quotient.inductionOn q fun x => mul_smul g x s

variable {H} {s : S} {hs : s ∈ MulAction.fixedPoints H S}

/-- The map `quotientHom` sends the coset of `x` to `x • s`. -/
@[simp]
theorem quotientHom_mk (x : G) : H.quotientHom s hs (QuotientGroup.mk x) = x • s :=
  (rfl)

variable (H) (S)

/-- **Equivariant maps out of a coset space**: evaluation at the base coset is a bijection from
the equivariant maps `G ⧸ H →[G] S` to the points of `S` fixed by `H`. -/
def quotientHomEquivFixedPoints : (G ⧸ H →[G] S) ≃ MulAction.fixedPoints H S where
  toFun f := ⟨f (QuotientGroup.mk 1), MulAction.mem_fixedPoints.2 fun m => by
    have hm : (m : G) • (QuotientGroup.mk 1 : G ⧸ H) = QuotientGroup.mk 1 := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
      exact QuotientGroup.eq.2 (by simp)
    rw [Subgroup.smul_def, ← f.map_smul, hm]⟩
  invFun s := H.quotientHom s.val s.property
  left_inv f := MulActionHom.ext fun q => QuotientGroup.induction_on q fun x => by
    dsimp only
    rw [quotientHom_mk, ← f.map_smul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  right_inv s := Subtype.ext (by dsimp only; rw [quotientHom_mk, one_smul])

variable {H S}

@[simp]
theorem coe_quotientHomEquivFixedPoints_apply (f : G ⧸ H →[G] S) :
    (H.quotientHomEquivFixedPoints S f : S) = f (QuotientGroup.mk 1) :=
  (rfl)

@[simp]
theorem quotientHomEquivFixedPoints_symm_apply_mk (s : MulAction.fixedPoints H S) (x : G) :
    (H.quotientHomEquivFixedPoints S).symm s (QuotientGroup.mk x) = x • (s : S) :=
  (rfl)

/-- The evaluation `quotientHomEquivFixedPoints` is natural in the `G`-set `S`. -/
theorem quotientHomEquivFixedPoints_comp {T : Type*} [MulAction G T] (φ : S →[G] T)
    (f : G ⧸ H →[G] S) :
    (H.quotientHomEquivFixedPoints T (φ.comp f) : T) = φ (H.quotientHomEquivFixedPoints S f : S) :=
  (rfl)

variable (H)

/-- The coset of `g` in `G ⧸ H` is fixed by `K` exactly when `g⁻¹ * k * g ∈ H` for each `k ∈ K`. -/
theorem mk_mem_fixedPoints_quotient_iff (g : G) :
    (QuotientGroup.mk g : G ⧸ H) ∈ MulAction.fixedPoints K (G ⧸ H) ↔
      ∀ k ∈ K, g⁻¹ * k * g ∈ H := by
  simp only [MulAction.mem_fixedPoints, Subtype.forall, Subgroup.smul_def,
    MulAction.Quotient.smul_mk, smul_eq_mul]
  refine forall₂_congr fun k _ => ?_
  rw [eq_comm, QuotientGroup.eq]
  simp only [mul_assoc]

variable {H K}

/-- **Change of base point**: let `K` fix the coset of `g` in `G ⧸ H`, so that `x K ↦ x g H` is an
equivariant map `G ⧸ K →[G] G ⧸ H`. For an equivariant map `f : G ⧸ H →[G] S`, the value at `K`
of the composite is `g` applied to the value of `f` at `H`. -/
theorem quotientHomEquivFixedPoints_comp_quotientHom (g : G)
    (hg : (QuotientGroup.mk g : G ⧸ H) ∈ MulAction.fixedPoints K (G ⧸ H)) (f : G ⧸ H →[G] S) :
    (K.quotientHomEquivFixedPoints S (f.comp (K.quotientHom _ hg)) : S) =
      g • (H.quotientHomEquivFixedPoints S f : S) := by
  simp only [coe_quotientHomEquivFixedPoints_apply, MulActionHom.comp_apply, quotientHom_mk,
    one_smul]
  rw [← f.map_smul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

end Subgroup
