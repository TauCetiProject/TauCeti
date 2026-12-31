/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import TauCeti.Algebra.Group.Pow

/-!
# The class of an extension of a finite cyclic group

Let `G = ⟨g⟩` be a finite cyclic group of order `n`, and let `S` be an extension of `G` by an
abelian group `M` that induces the given action on `M`. If `e` lifts `g`, then `e ^ n` is an element
of `M` fixed by `g`. Two-periodicity of the cohomology of `G` at `g` sends the elements of `M` fixed
by `g` to `H²(G, M)`. This file shows that the image of `e ^ n` is the class of `S`: for the section
`gⁱ ↦ eⁱ`, `0 ≤ i < n`, the factor set of `S` is the carry cocycle of `e ^ n`.

## Main results

* `TauCeti.GroupExtension.cohomologyClass_factorSet_eq_groupCohomologyπEven`: the class of `S` is
  the image of `e ^ n`.
-/

public section

namespace TauCeti.GroupExtension

open CategoryTheory groupCohomology Rep.FiniteCyclicGroup

/-- **The class of an extension of a finite cyclic group is a power of a lift of the generator.**
Let `S` be an extension of the finite cyclic group `G = ⟨g⟩` by an abelian group `M` that induces
the given action on `M`. If `e` lifts `g`, and `e ^ n` is the element `x` of `M`, for `n` the order
of `g`, then the class of `S` in `H²(G, M)` is the image of `x` under two-periodicity of the
cohomology of `G` at `g`. -/
theorem cohomologyClass_factorSet_eq_groupCohomologyπEven {G M : Type} [CommGroup G] [Fintype G]
    [CommGroup M] [MulDistribMulAction G M] {E : Type*} [Group E] {S : GroupExtension M E G}
    (hact : S.InducesAction) (σ : S.Section) (hσ : σ 1 = 1) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) {e : E} (he : S.rightHom e = g)
    (x : LinearMap.ker
      (Rep.applyAsHom (Rep.ofMulDistribMulAction G M) g - 𝟙 _).hom.toLinearMap)
    (hx : e ^ orderOf g = S.inl (Rep.toAdditive x.val).toMul) :
    (factorSet σ hσ hact).cohomologyClass =
      groupCohomologyπEven (Rep.ofMulDistribMulAction G M) g hg 2 even_two x := by
  -- the section `gⁱ ↦ eⁱ` for `0 ≤ i < orderOf g`
  let τ : S.Section :=
    ⟨fun y ↦ e ^ cyclicLog g hg y, fun y ↦ by rw [map_pow, he, pow_cyclicLog]⟩
  have hτ (y) : τ y = e ^ cyclicLog g hg y := rfl
  have hτ₁ : τ 1 = 1 := by
    rw [hτ, ← pow_zero g, cyclicLog_pow, Nat.zero_mod, pow_zero]
  rw [cohomologyClass_factorSet_eq σ τ hσ hτ₁ hact, FactorSet.cohomologyClass_def,
    groupCohomologyπEven_two_apply]
  congr 1
  refine cocycles₂_ext fun y z ↦ ?_
  rw [carryCocycle_apply]
  apply Rep.toAdditive.injective
  apply Additive.toMul.injective
  apply S.inl_injective
  -- The value of the cocycle at `(y, z)` is that of the factor set. The coefficients of the cocycle
  -- are `Additive M`, and `Rep.toAdditive` is the identity by definition.
  refine (congrArg S.inl
    (congrFun (factorSet τ hτ₁ hact).coe_toCocycles₂ _)).trans <|
    (inl_factorSet τ hτ₁ hact _ _).trans ?_
  have h := pow_mul_mul_pow_mul_eq hx (one_mul (orderOf g)) (cyclicLog_lt g hg y)
    (cyclicLog_lt g hg z)
  simp only [one_mul] at h
  rw [hτ, hτ, hτ, h, cyclicLog_mul]
  split_ifs
  · rw [← hx, ← pow_add, add_comm, pow_add, mul_inv_cancel_right]
  · rw [mul_one, mul_inv_cancel, map_zero, toMul_zero, map_one]

end TauCeti.GroupExtension
