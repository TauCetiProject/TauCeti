/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Pullback
public import TauCeti.GroupTheory.GroupExtension.Splitting

/-!
# The obstruction to lifting a homomorphism through a central extension

Let `1 → M → E → Q → 1` be a central extension with `M` abelian and let `q : G →* Q`. The pullback
`1 → M → G ×_Q E → G → 1` (`GroupExtension.pullback`) is again central, so it has a class in
`H²(G, M)` for the trivial action of `G` on `M`: the class of the factor set of any normalized
section (`TauCeti.GroupExtension.cohomologyClass_factorSet_eq`). This is
`GroupExtension.liftObstruction S hS q`. It vanishes exactly when the pullback splits, that is,
exactly when `q` lifts to a homomorphism `G →* E` (`GroupExtension.liftObstruction_eq_zero_iff`).
Two lifts then differ by a unique homomorphism `G →* M`, by centrality
(`GroupExtension.existsUnique_monoidHom_of_lifts`).

## Main definitions

* `GroupExtension.liftObstruction S hS q`: the class in `H²(G, M)` of the pullback of the central
  extension `S` along `q`.

## Main results

* `GroupExtension.liftObstruction_eq_cohomologyClass_factorSet`: the class may be read off any
  normalized section of the pullback.
* `GroupExtension.liftObstruction_eq_zero_iff`: **the class vanishes exactly when `q` lifts.**
* `MonoidHom.existsUnique_eq_mul_of_comp_eq` and `GroupExtension.existsUnique_monoidHom_of_lifts`:
  two lifts differ by a unique homomorphism to the kernel.
-/

public section

namespace MonoidHom

variable {M E Q G : Type*} [Group M] [Group E] [Group Q] [Group G]

/-- **Two homomorphisms with the same image modulo a central kernel differ by a unique
homomorphism to the kernel.** Let `i : M →* E` be injective with central range, and let
`π : E →* Q` have kernel the range of `i`. If `π ∘ ℓ₁ = π ∘ ℓ₂` for `ℓ₁ ℓ₂ : G →* E`, there is
exactly one homomorphism `χ : G →* M` with `ℓ₂ g = i (χ g) * ℓ₁ g` for all `g`. -/
theorem existsUnique_eq_mul_of_comp_eq {i : M →* E} (hi : Function.Injective i)
    (hc : i.range ≤ Subgroup.center E) {π : E →* Q} (hker : π.ker = i.range)
    {ℓ₁ ℓ₂ : G →* E} (h : π.comp ℓ₁ = π.comp ℓ₂) :
    ∃! χ : G →* M, ∀ g, ℓ₂ g = i (χ g) * ℓ₁ g := by
  have hmem (g : G) : ℓ₂ g * (ℓ₁ g)⁻¹ ∈ i.range := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact (DFunLike.congr_fun h g).symm
  choose χ hχ using hmem
  have hχ' (g : G) : ℓ₂ g = i (χ g) * ℓ₁ g := by rw [hχ, inv_mul_cancel_right]
  have hcomm (m : M) (e : E) : i m * e = e * i m :=
    (Subgroup.mem_center_iff.1 (hc ⟨m, rfl⟩) e).symm
  have hmul (g h : G) : χ (g * h) = χ g * χ h := by
    apply hi
    refine mul_right_cancel (b := ℓ₁ (g * h)) ?_
    -- The one real step: the central `i (χ h)` commutes past `ℓ₁ g`.
    calc i (χ (g * h)) * ℓ₁ (g * h) = ℓ₂ g * ℓ₂ h := by rw [← hχ', map_mul]
      _ = i (χ g) * (ℓ₁ g * i (χ h)) * ℓ₁ h := by rw [hχ' g, hχ' h]; group
      _ = i (χ g) * (i (χ h) * ℓ₁ g) * ℓ₁ h := by rw [hcomm (χ h) (ℓ₁ g)]
      _ = i (χ g * χ h) * ℓ₁ (g * h) := by rw [map_mul i, map_mul ℓ₁]; group
  refine ⟨MonoidHom.mk' χ hmul, hχ', ?_⟩
  · intro χ' hχ''
    ext g
    apply hi
    exact mul_right_cancel ((hχ'' g).symm.trans (hχ' g))

end MonoidHom

namespace GroupExtension

open groupCohomology TauCeti TauCeti.GroupExtension

attribute [local instance] trivialMulDistribMulAction

section Lifts

variable {M E Q G : Type*} [Group M] [Group E] [Group Q] [Group G]
  (S : GroupExtension M E Q) (hS : S.inl.range ≤ Subgroup.center E) (q : G →* Q)

include hS

/-- The pullback of a central extension induces the trivial action of `G` on the kernel. -/
theorem inducesAction_pullback :
    InducesAction (S.pullback q) :=
  (inducesAction_iff_smul_eq_self (S.range_pullback_inl_le_center q hS)).2 fun _ _ => rfl

/-- **Two lifts differ by a unique homomorphism to the kernel.** If `ℓ₁` and `ℓ₂` both lift `q`
through the central extension `S`, there is exactly one homomorphism `χ : G →* M` with
`ℓ₂ g = S.inl (χ g) * ℓ₁ g` for all `g`. -/
theorem existsUnique_monoidHom_of_lifts {ℓ₁ ℓ₂ : G →* E} (h₁ : S.rightHom.comp ℓ₁ = q)
    (h₂ : S.rightHom.comp ℓ₂ = q) :
    ∃! χ : G →* M, ∀ g, ℓ₂ g = S.inl (χ g) * ℓ₁ g :=
  MonoidHom.existsUnique_eq_mul_of_comp_eq S.inl_injective hS S.range_inl_eq_ker_rightHom.symm
    (h₁.trans h₂.symm)

end Lifts

section Obstruction

variable {M G : Type} {E Q : Type*} [CommGroup M] [Group E] [Group Q] [Group G]
  (S : GroupExtension M E Q) (hS : S.inl.range ≤ Subgroup.center E) (q : G →* Q)

include hS

/-- **The obstruction to lifting `q : G →* Q` through the central extension `S`**: the class in
`H²(G, M)` (trivial action) of the pullback of `S` along `q`, read off the factor set of a
normalized section of the pullback. By `GroupExtension.liftObstruction_eq_cohomologyClass_factorSet`
any normalized section gives the same class. -/
noncomputable def liftObstruction : H2 (Rep.ofMulDistribMulAction G M) :=
  (factorSet (normalizeSection (S.pullback q).surjInvRightHom) (normalizeSection_one _)
    (S.inducesAction_pullback hS q)).cohomologyClass

/-- The obstruction is the class of the factor set of any normalized section of the pullback. -/
theorem liftObstruction_eq_cohomologyClass_factorSet (σ : (S.pullback q).Section) (hσ : σ 1 = 1) :
    S.liftObstruction hS q =
      (factorSet σ hσ (S.inducesAction_pullback hS q)).cohomologyClass :=
  cohomologyClass_factorSet_eq _ _ _ _ _

/-- **The obstruction vanishes exactly when `q` lifts through `S`.** -/
theorem liftObstruction_eq_zero_iff :
    S.liftObstruction hS q = 0 ↔ ∃ ℓ : G →* E, S.rightHom.comp ℓ = q := by
  -- The class vanishes exactly when the pullback splits, and its splittings are the lifts of `q`.
  rw [← S.nonempty_splitting_pullback_iff q, liftObstruction,
    ← FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero]
  exact (factorSetToGroupExtensionEquiv _ (normalizeSection_one _)
    (S.inducesAction_pullback hS q)).nonempty_splitting_iff

end Obstruction

end GroupExtension
