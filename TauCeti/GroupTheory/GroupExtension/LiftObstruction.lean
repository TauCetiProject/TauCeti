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
* `GroupExtension.pullbackSectionComap`: a section of the pullback along `q`, read along `f`, as a
  section of the pullback along `q.comp f`.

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

open CategoryTheory groupCohomology TauCeti TauCeti.GroupExtension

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

section Naturality

variable {M G G' : Type} {E Q : Type*} [CommGroup M] [Group E] [Group Q] [Group G] [Group G']
  (S : GroupExtension M E Q) (q : G →* Q) (f : G' →* G)

/-- A section of the pullback of `S` along `q`, read at `f g'`, as a section of the pullback of
`S` along `q.comp f`. -/
def pullbackSectionComap (σ : (S.pullback q).Section) : (S.pullback (q.comp f)).Section where
  toFun g := ⟨(g, S.pullbackSnd q (σ (f g))), by
    rw [mem_pullbackSubgroup, MonoidHom.comp_apply, ← MonoidHom.comp_apply S.rightHom,
      rightHom_comp_pullbackSnd, MonoidHom.comp_apply, σ.rightHom_section]⟩
  rightInverse_rightHom _ := S.pullback_rightHom_apply _ _

@[simp]
theorem coe_pullbackSectionComap_apply (σ : (S.pullback q).Section) (g : G') :
    (S.pullbackSectionComap q f σ g : G' × E) = (g, S.pullbackSnd q (σ (f g))) :=
  (rfl)

variable (hS : S.inl.range ≤ Subgroup.center E)

include hS

/-- The factor set of `GroupExtension.pullbackSectionComap` is the factor set of the
original section, read along `f`. -/
theorem factorSet_pullbackSectionComap (σ : (S.pullback q).Section) (hσ : σ 1 = 1)
    (hσ' : S.pullbackSectionComap q f σ 1 = 1) (p : G' × G') :
    factorSet (S.pullbackSectionComap q f σ) hσ' (S.inducesAction_pullback hS (q.comp f)) p =
      factorSet σ hσ (S.inducesAction_pullback hS q) (f p.1, f p.2) := by
  obtain ⟨a, b⟩ := p
  have h₁ := congrArg (S.pullbackSnd (q.comp f)) (inl_factorSet (S.pullbackSectionComap q f σ) hσ'
    (S.inducesAction_pullback hS (q.comp f)) a b)
  have h₂ := congrArg (S.pullbackSnd q) (inl_factorSet σ hσ (S.inducesAction_pullback hS q)
    (f a) (f b))
  rw [← MonoidHom.comp_apply, pullbackSnd_comp_inl] at h₁ h₂
  apply S.inl_injective
  rw [h₁, h₂]
  simp only [map_mul, map_inv, pullbackSnd_apply, coe_pullbackSectionComap_apply]

/-- **Naturality of the lifting obstruction under pullback**: the obstruction to lifting
`q.comp f` through `S` is the image of the obstruction to lifting `q` under the map
`H²(G, M) → H²(G', M)` induced by `f`. -/
theorem liftObstruction_comp :
    S.liftObstruction hS (q.comp f) =
      groupCohomology.map f (𝟙 _) 2 (S.liftObstruction hS q) := by
  set σ := normalizeSection (S.pullback q).surjInvRightHom
  have hσ : σ 1 = 1 := normalizeSection_one _
  have hσ' : S.pullbackSectionComap q f σ 1 = 1 :=
    Subtype.ext (Prod.ext (by simp) (by simp [hσ]))
  -- The identity of `M` is `FactorSet.comapRepHom` for the trivial actions.
  have hmap : groupCohomology.map f (𝟙 (Rep.res f (Rep.ofMulDistribMulAction G M))) 2 =
      groupCohomology.map f (FactorSet.comapRepHom (M := M) f fun _ _ => rfl) 2 :=
    groupCohomology.map_congr rfl
      (LinearMap.ext fun x => (FactorSet.comapRepHom_hom_apply (M := M) f _ x).symm) 2
  rw [S.liftObstruction_eq_cohomologyClass_factorSet hS (q.comp f) _ hσ',
    S.liftObstruction_eq_cohomologyClass_factorSet hS q σ hσ, hmap]
  refine Eq.trans ?_ (FactorSet.cohomologyClass_comap f (fun _ _ => rfl) _)
  congr 1
  ext p
  rw [FactorSet.comap_apply]
  exact S.factorSet_pullbackSectionComap q f hS σ hσ hσ' p

end Naturality

end GroupExtension
