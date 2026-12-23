/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.CyclicAutomorphism
public import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.Algebra.Group.Units.Basic

/-!
# The first cohomology of the quadratic norm-one torus

Let `E/F` be a quadratic extension with a nontrivial automorphism `σ`. The norm-one torus
`S = R^1_{E/F} G_m` has the points `S(E) = Eˣ`, on which `σ` acts by `x ↦ σ(x)⁻¹`: its
cocharacter module is `ℤ` with `σ` acting by `-1`. This file computes the first cohomology of
this action, that is `H¹(F, S)` for the splitting field `E`:

`H¹(C₂, Eˣ with x ↦ σ(x)⁻¹) ≃ Fˣ / N_{E/F}(Eˣ)`.

The action is the cyclic representation (`AddEquiv.cyclicRep`) of the involution
`x ↦ σ(x)⁻¹` of `Eˣ` (`AlgEquiv.unitsInvRep`). Its norm sends `x` to `x / σ(x)`, so the norm-zero
elements are the fixed points of `σ`, that is `Fˣ`. The image of `1 - A` consists of the products
`b σ(b)`, that is the norms `N_{E/F}(b)`. In odd degree the cohomology of `C₂` is the norm-zero
elements modulo this image (`AddEquiv.groupCohomologyπOdd_cyclicRep_eq_zero_iff`), so the class
of `a ∈ Fˣ` (`AlgEquiv.unitsInvClass`) gives the isomorphism above
(`AlgEquiv.unitsInvNormQuotientEquiv`). For a nonarchimedean local field `F` the quotient has
order `2` (`AlgEquiv.natCard_groupCohomology_unitsInvRep`).

## Main definitions

* `AlgEquiv.unitsInvAddEquiv`: the involution `x ↦ σ(x)⁻¹` of `Eˣ`, written additively.
* `AlgEquiv.unitsInvRep`: its cyclic representation of `C₂`.
* `AlgEquiv.unitsInvClass`: the odd-degree class of an element of `Fˣ`.
* `AlgEquiv.unitsInvNormQuotientEquiv`: `Fˣ / N_{E/F}(Eˣ) ≃ H^i(C₂, Eˣ)` for odd `i`.

## Main results

* `AlgEquiv.unitsInvClass_surjective`: every odd-degree class is the class of an element of `Fˣ`.
* `AlgEquiv.unitsInvClass_eq_zero_iff`: the class of `a` vanishes exactly when `a` is a norm.
* `AlgEquiv.unitsInvClass_eq_iff`: the classes of `a` and `b` agree exactly when `a / b` is a norm.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter VIII,
  §4 (the cohomology of cyclic groups).
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, arXiv:1304.3292v5, §4 (the
  cohomology of tori).
-/

public section

noncomputable section

open CategoryTheory Rep.FiniteCyclicGroup Algebra.IsQuadraticExtension TauCeti
open Multiplicative (mem_zpowers_ofAdd_one)

namespace AlgEquiv

variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E)

/-- The automorphism `x ↦ σ(x)⁻¹` of `Eˣ`, written additively. -/
def unitsInvAddEquiv : Additive Eˣ ≃+ Additive Eˣ :=
  MulEquiv.toAdditive ((Units.mapEquiv (σ : E ≃* E)).trans (MulEquiv.inv Eˣ))

/-- The value of `x ↦ σ(x)⁻¹` in `E`. -/
@[simp]
theorem coe_toMul_unitsInvAddEquiv (x : Additive Eˣ) :
    ((σ.unitsInvAddEquiv x).toMul : E) = (σ (x.toMul : E))⁻¹ := by
  simp [unitsInvAddEquiv]

variable {σ} in
/-- For an involution `σ`, the map `x ↦ σ(x)⁻¹` is an involution. -/
theorem iterate_unitsInvAddEquiv_two (hσ : σ * σ = 1) : (⇑σ.unitsInvAddEquiv)^[2] = id := by
  funext x
  apply Additive.toMul.injective
  ext
  simpa using DFunLike.congr_fun hσ (x.toMul : E)

variable [Algebra.IsQuadraticExtension F E]

/-- The points `Eˣ` of the norm-one torus, as a representation of `C₂`. -/
-- An `abbrev`, so that the lemmas about `AddEquiv.cyclicRep` apply to it by rewriting.
abbrev unitsInvRep : Rep ℤ (Multiplicative (ZMod 2)) :=
  σ.unitsInvAddEquiv.cyclicRep (iterate_unitsInvAddEquiv_two (algEquiv_mul_self F E σ))

variable {σ}

/-- An element of `Eˣ` is killed by the norm of `C₂` acting by `x ↦ σ(x)⁻¹` exactly when `σ`
fixes it. -/
theorem mem_ker_unitsInvRep_norm_iff (x : Additive Eˣ) :
    x ∈ LinearMap.ker σ.unitsInvRep.norm.asHom.hom.toLinearMap ↔
      σ (x.toMul : E) = x.toMul := by
  rw [AddEquiv.mem_ker_cyclicRep_norm_iff, ← toMul_eq_one, ← Units.val_eq_one]
  simpa [Finset.sum_range_succ, mul_inv_eq_one₀] using eq_comm

/-- The image of an element of `Fˣ` is killed by the norm. -/
theorem algebraMap_mem_ker_unitsInvRep_norm (a : Fˣ) :
    Additive.ofMul (Units.map (algebraMap F E : F →* E) a) ∈
      LinearMap.ker σ.unitsInvRep.norm.asHom.hom.toLinearMap := by
  rw [mem_ker_unitsInvRep_norm_iff]
  simp

variable (σ) in
/-- The odd-degree class of `a ∈ Fˣ`, viewed in `Eˣ`, for `C₂` acting by `x ↦ σ(x)⁻¹`. -/
def unitsInvClass (i : ℕ) (hi : Odd i) : Additive Fˣ →+ groupCohomology σ.unitsInvRep i :=
  (groupCohomologyπOdd σ.unitsInvRep (.ofAdd 1) mem_zpowers_ofAdd_one i
    hi).hom.toAddMonoidHom.comp ((Units.map (algebraMap F E : F →* E)).toAdditive.codRestrict _
      fun a ↦ algebraMap_mem_ker_unitsInvRep_norm a.toMul)

/-- The class of `a` is the odd-degree class of its image in `Eˣ`. -/
theorem unitsInvClass_apply (i : ℕ) (hi : Odd i) (a : Fˣ) :
    σ.unitsInvClass i hi (Additive.ofMul a) =
      groupCohomologyπOdd σ.unitsInvRep (.ofAdd 1) mem_zpowers_ofAdd_one i hi
        ⟨_, algebraMap_mem_ker_unitsInvRep_norm a⟩ := by
  rw [unitsInvClass, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  -- The two arguments agree by the definitions of `AddMonoidHom.codRestrict` and
  -- `MonoidHom.toAdditive`. `rw [AddMonoidHom.codRestrict_apply]` fails here, because the
  -- membership proof of `unitsInvClass` has the unfolded type.
  congr 1

variable (σ) in
/-- For `σ ≠ 1`, every odd-degree class is the class of an element of `Fˣ`. -/
theorem unitsInvClass_surjective (hσ : σ ≠ 1) (i : ℕ) (hi : Odd i) :
    Function.Surjective (σ.unitsInvClass i hi) := fun c ↦ by
  obtain ⟨x, rfl⟩ := groupCohomologyπOdd_surjective _ _ mem_zpowers_ofAdd_one i hi c
  obtain ⟨a, ha⟩ := (mem_range_iff_exists_units_map_eq (algebraMap F E) x.val.toMul).1
    ((mem_range_algebraMap_iff_apply_eq_self F E hσ).2
      ((mem_ker_unitsInvRep_norm_iff _).1 x.property))
  refine ⟨Additive.ofMul a, ?_⟩
  rw [unitsInvClass_apply]
  congr 1
  -- `ofMul (toMul x) = x` holds by definition
  exact Subtype.ext (congrArg Additive.ofMul ha)

variable (σ) in
/-- For `σ ≠ 1`, the class of `a ∈ Fˣ` vanishes exactly when `a` is a norm from `E`. -/
@[simp]
theorem unitsInvClass_eq_zero_iff (hσ : σ ≠ 1) (i : ℕ) (hi : Odd i) {a : Fˣ} :
    σ.unitsInvClass i hi (Additive.ofMul a) = 0 ↔ a ∈ normGroup F E := by
  rw [unitsInvClass_apply, AddEquiv.groupCohomologyπOdd_cyclicRep_eq_zero_iff, mem_normGroup_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b.toMul, (algebraMap F E).injective ?_⟩
    rw [algebraMap_norm_eq_mul F E hσ]
    convert congr(($hb).toMul.val) using 1
    · simp [div_eq_mul_inv]
    -- `toMul (ofMul y) = y` holds by definition
    · exact (Units.coe_map (algebraMap F E : F →* E) a).symm
  · rintro ⟨b, hb⟩
    refine ⟨Additive.ofMul b, Additive.toMul.injective (Units.ext ?_)⟩
    simp [← hb, algebraMap_norm_eq_mul F E hσ, div_eq_mul_inv]

variable (σ) in
/-- For `σ ≠ 1`, the classes of `a` and `b` agree exactly when `a / b` is a norm from `E`. -/
@[simp]
theorem unitsInvClass_eq_iff (hσ : σ ≠ 1) (i : ℕ) (hi : Odd i) {a b : Fˣ} :
    σ.unitsInvClass i hi (Additive.ofMul a) = σ.unitsInvClass i hi (Additive.ofMul b) ↔
      a / b ∈ normGroup F E := by
  rw [← sub_eq_zero, ← map_sub, ← ofMul_div, unitsInvClass_eq_zero_iff σ hσ]

variable (σ) in
/-- **`H¹` of the quadratic norm-one torus.** For a quadratic extension `E/F` with nontrivial
automorphism `σ` and odd `i`, `Fˣ / N_{E/F}(Eˣ) ≃ H^i(C₂, Eˣ)` for `C₂` acting by `x ↦ σ(x)⁻¹`. It
sends the class of `a` to `σ.unitsInvClass i hi a` (`AlgEquiv.unitsInvNormQuotientEquiv_mk`). -/
def unitsInvNormQuotientEquiv (hσ : σ ≠ 1) (i : ℕ) (hi : Odd i) :
    Additive (Fˣ ⧸ normGroup F E) ≃+ groupCohomology σ.unitsInvRep i :=
  MulEquiv.toAdditiveLeft <| QuotientGroup.liftEquiv (normGroup F E)
    (φ := AddMonoidHom.toMultiplicativeRight (σ.unitsInvClass i hi))
    (unitsInvClass_surjective σ hσ i hi) (by
      ext a
      simp [hσ])

/-- `unitsInvNormQuotientEquiv` sends the class of `a ∈ Fˣ` to the class of `a`. -/
@[simp]
theorem unitsInvNormQuotientEquiv_mk (hσ : σ ≠ 1) (i : ℕ) (hi : Odd i) (a : Fˣ) :
    σ.unitsInvNormQuotientEquiv hσ i hi (Additive.ofMul (a : Fˣ ⧸ normGroup F E)) =
      σ.unitsInvClass i hi (Additive.ofMul a) := by
  rw [unitsInvNormQuotientEquiv, AddEquiv.toMultiplicativeRight_symm_apply_apply, toMul_ofMul]
  -- `rw [QuotientGroup.liftEquiv_coe]` does not find the coercion of `liftEquiv` here; the value
  -- `toAdd (toMultiplicativeRight f (ofMul a))` is `f (ofMul a)` by definition.
  exact congrArg Multiplicative.toAdd (QuotientGroup.liftEquiv_coe _ _ _ a)

end AlgEquiv

