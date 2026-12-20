/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.GroupTheory.GroupExtension.Cohomology.Comap
public import TauCeti.GroupTheory.GroupExtension.Pullback
public import TauCeti.GroupTheory.GroupExtension.Splitting

/-!
# The obstruction to lifting a homomorphism through an extension with abelian kernel

Let `1 → M → E → Q → 1` be an extension with `M` abelian and let `q : G →* Q`. The pullback
`1 → M → G ×_Q E → G → 1` (`GroupExtension.pullback`) induces an action of `G` on `M`, so it has a
class in `H²(G, M)`: the class of the factor set of any normalized section
(`TauCeti.GroupExtension.cohomologyClass_factorSet_eq`). This is
`GroupExtension.liftObstruction S q hact`, where `hact` says that the pullback induces the given
action of `G` on `M`. It vanishes exactly when the pullback splits, that is, exactly when `q` lifts
to a homomorphism `G →* E` (`GroupExtension.liftObstruction_eq_zero_iff`).

If `S` induces an action of `Q` on `M`, then `hact` is `GroupExtension.InducesAction.pullback`. For
a central extension the action of `G` is trivial (`GroupExtension.inducesAction_pullback`). Two
lifts then differ by a unique homomorphism `G →* M`
(`GroupExtension.existsUnique_monoidHom_of_lifts`).

## Main definitions

* `GroupExtension.liftObstruction S q hact`: the class in `H²(G, M)` of the pullback of the
  extension `S` along `q`.

## Main results

* `GroupExtension.liftObstruction_eq_cohomologyClass_factorSet`: the class may be read off any
  normalized section of the pullback.
* `GroupExtension.liftObstruction_eq_zero_iff`: **the class vanishes exactly when `q` lifts.**
* `GroupExtension.existsUnique_monoidHom_of_lifts`: two lifts differ by a unique homomorphism to
  the kernel.
* `GroupExtension.liftObstruction_comp`: **naturality of the class under pullback.**
-/

public section

namespace GroupExtension

open groupCohomology TauCeti TauCeti.GroupExtension

section Lifts

attribute [local instance] trivialMulDistribMulAction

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
  [MulDistribMulAction G M] (S : GroupExtension M E Q) (q : G →* Q)
  (hact : (S.pullback q).InducesAction)

include hact

/-- **The obstruction to lifting `q : G →* Q` through the extension `S`** with abelian kernel `M`:
the class in `H²(G, M)` of the pullback of `S` along `q`, read off the factor set of a normalized
section of the pullback. The action of `G` on `M` is the one that the pullback induces. By
`GroupExtension.liftObstruction_eq_cohomologyClass_factorSet` any normalized section gives the same
class. -/
noncomputable def liftObstruction : H2 (Rep.ofMulDistribMulAction G M) :=
  (factorSet (normalizeSection (S.pullback q).surjInvRightHom) (normalizeSection_one _)
    hact).cohomologyClass

/-- The obstruction is the class of the factor set of any normalized section of the pullback. -/
theorem liftObstruction_eq_cohomologyClass_factorSet (σ : (S.pullback q).Section) (hσ : σ 1 = 1) :
    S.liftObstruction q hact = (factorSet σ hσ hact).cohomologyClass :=
  cohomologyClass_factorSet_eq _ _ _ _ _

/-- **The obstruction vanishes exactly when `q` lifts through `S`.** -/
theorem liftObstruction_eq_zero_iff :
    S.liftObstruction q hact = 0 ↔ ∃ ℓ : G →* E, S.rightHom.comp ℓ = q := by
  -- The class vanishes exactly when the pullback splits, and its splittings are the lifts of `q`.
  rw [← S.nonempty_splitting_pullback_iff q, liftObstruction,
    ← FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero]
  exact (factorSetToGroupExtensionEquiv _ (normalizeSection_one _) hact).nonempty_splitting_iff

end Obstruction

section SectionComap

variable {M E Q G G' : Type*} [Group M] [Group E] [Group Q] [Group G] [Group G']
  (S : GroupExtension M E Q) (q : G →* Q) (f : G' →* G)

/-- The factor set of `GroupExtension.pullbackSectionComap` is the factor set of the original
section, read along `f`. -/
@[simp]
theorem factorSetFun_pullbackSectionComap (σ : (S.pullback q).Section) (p : G' × G') :
    factorSetFun (S.pullbackSectionComap q f σ) p = factorSetFun σ (f p.1, f p.2) := by
  obtain ⟨a, b⟩ := p
  have h₁ := congrArg (S.pullbackSnd (q.comp f))
    (inl_factorSetFun (S.pullbackSectionComap q f σ) a b)
  have h₂ := congrArg (S.pullbackSnd q) (inl_factorSetFun σ (f a) (f b))
  rw [← MonoidHom.comp_apply, pullbackSnd_comp_inl] at h₁ h₂
  apply S.inl_injective
  rw [h₁, h₂]
  simp only [map_mul, map_inv, pullbackSnd_apply, coe_pullbackSectionComap_apply]

variable [MulDistribMulAction G M] [MulDistribMulAction G' M]

/-- If the pullbacks of an extension along `q` and along `q.comp f` induce the actions of `G` and of
`G'` on the kernel, then `G'` acts through `f`. -/
theorem smul_eq_smul_of_inducesAction_pullback (hact : (S.pullback q).InducesAction)
    (hact' : (S.pullback (q.comp f)).InducesAction) (g : G') (m : M) : g • m = f g • m := by
  let σ := (S.pullback q).surjInvRightHom
  have h₁ := congrArg (S.pullbackSnd (q.comp f))
    ((S.pullbackSectionComap q f σ).inl_smul hact' g m)
  have h₂ := congrArg (S.pullbackSnd q) (σ.inl_smul hact (f g) m)
  simp only [map_mul, map_inv, ← MonoidHom.comp_apply, pullbackSnd_comp_inl] at h₁ h₂
  apply S.inl_injective
  rw [h₁, h₂]
  simp only [pullbackSnd_apply, coe_pullbackSectionComap_apply]

end SectionComap

section Naturality

variable {M G G' : Type} {E Q : Type*} [CommGroup M] [Group E] [Group Q] [Group G] [Group G']
  [MulDistribMulAction G M] [MulDistribMulAction G' M] (S : GroupExtension M E Q) (q : G →* Q)
  (f : G' →* G) (hact : (S.pullback q).InducesAction)
  (hact' : (S.pullback (q.comp f)).InducesAction)

/-- **Naturality of the lifting obstruction under pullback**: the obstruction to lifting
`q.comp f` through `S` is the image of the obstruction to lifting `q` under the map
`H²(G, M) → H²(G', M)` induced by `f` and the identity of `M`
(`TauCeti.Rep.resOfMulDistribMulActionHom`). -/
theorem liftObstruction_comp :
    S.liftObstruction (q.comp f) hact' =
      groupCohomology.map f (Rep.resOfMulDistribMulActionHom f
        (S.smul_eq_smul_of_inducesAction_pullback q f hact hact')) 2
        (S.liftObstruction q hact) := by
  set σ := normalizeSection (S.pullback q).surjInvRightHom
  have hσ : σ 1 = 1 := normalizeSection_one _
  rw [S.liftObstruction_eq_cohomologyClass_factorSet (q.comp f) hact' _
      (S.pullbackSectionComap_apply_one q f hσ),
    S.liftObstruction_eq_cohomologyClass_factorSet q hact σ hσ,
    ← FactorSet.cohomologyClass_comap]
  congr 1
  ext p
  rw [FactorSet.comap_apply, coe_factorSet, coe_factorSet, factorSetFun_pullbackSectionComap]

end Naturality

end GroupExtension
