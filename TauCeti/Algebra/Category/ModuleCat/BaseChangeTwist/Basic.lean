/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.Twist.Inner
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Equivariance of coefficient base change for twisting actions

Fix a commutative ring `k`, a `k`-algebra `Λ` and a morphism `f : R ⟶ S` of commutative
`k`-algebras. Let a monoid `H` act by ring automorphisms on `R ⊗[k] Λ` and on `S ⊗[k] Λ`,
through `aR` and `aS`. Twisting a module by `h : H` restricts its scalars along the inverse
automorphism (`MonoidHom.restrictScalarsMonoidalLeftAction`). Assume that

* `aR h` fixes the coefficients `R` and `aS h` fixes the coefficients `S`, and
* `f ⊗ id : R ⊗[k] Λ → S ⊗[k] Λ` intertwines the actions:
  `(f ⊗ id) (aR h x) = aS h ((f ⊗ id) x)`.

Then base change `CommAlgCat.moduleCatBaseChange Λ f`, `M ↦ S ⊗[R] M`, commutes with twisting.
The first assumption makes the twist `T_h M` the same `R`-module as `M`, so that `S ⊗[R] T_h M`
and `T_h (S ⊗[R] M)` have the same underlying group `S ⊗[R] M`; the second makes the identity of
`S ⊗[R] M` linear over `S ⊗[k] Λ` between them. For a single automorphism, this is
`CommAlgCat.moduleCatBaseChangeCompRestrictScalars`.

* `CommAlgCat.moduleCatBaseChangeLeftLinear`: base change along `f` is left-linear (equivariant)
  for the twisting actions of `H`, in the sense of Mathlib's `Functor.LeftLinear`. Its lineators
  are the identity on tensors (`CommAlgCat.moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem` and
  `CommAlgCat.moduleCatBaseChangeLeftLinear_δₗ_hom_tmul`), and the axioms of a left-linear
  functor are the unit and product diagrams of the commuting isomorphisms
  `T_h ⋙ B_f ≅ B_f ⋙ T_h`, packaged by `Functor.commActionLeftIso` in
  `TauCeti.CategoryTheory.Monoidal.Action.StrongTrans`. Morphisms out of the twist of a base
  change are determined on tensors (`CommAlgCat.twist_moduleCatBaseChange_hom_ext`), also after a
  restriction of scalars (`CommAlgCat.twist_restrictScalars_moduleCatBaseChange_hom_ext`).
* `CommAlgCat.moduleCatBaseChangeLeftLinear_μₗ_comp_twistIsoOfUnit`: if `h` acts on `R ⊗[k] Λ` as
  conjugation by a unit `u`, and on `S ⊗[k] Λ` as conjugation by its image `u'`, the isomorphism
  `T_h (S ⊗[R] M) ≅ S ⊗[R] M` given by `u'` (`MonoidHom.twistIsoOfUnit`) is the base change of the
  isomorphism `T_h M ≅ M` given by `u`, up to the lineator.
* `CommAlgCat.isLeftLinear_moduleCatBaseChangeId_hom` and
  `CommAlgCat.isLeftLinear_moduleCatBaseChangeComp_hom`: the unit comparison `R ⊗[R] M ≅ M` and
  the composition comparison `T ⊗[R] M ≅ T ⊗[S] (S ⊗[R] M)` of the base-change pseudofunctor
  `CommAlgCat.moduleCatBaseChangePseudofunctor` are equivariant. So the commuting isomorphisms
  are compatible with the coherence of base change, not only with each base change separately.
  The intertwining hypotheses along `𝟙 R` and along composites hold by
  `CommAlgCat.semiconj_tensorProductMap_id` and `CommAlgCat.semiconj_tensorProductMap_comp`.

The symmetry group may itself depend on the coefficients, as for the loop groups `G(R((t)))`,
which map to `G(S((t)))` along `f`. One then applies these results with `aS` precomposed with
that monoid homomorphism, so that `h` acts on base changes through its image.

## Implementation notes

A twisted module has the same underlying abelian group as the module. `MonoidHom.twistElem`
views an element in a twist with the twisted type, so that the elementwise proofs of the coherence
diagrams rewrite type-correct terms. The lineators follow
`RingHom.leftLinearRestrictScalars`, whose lineators are identities as well.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules over a varying commutative base, their base change and
  the loop group actions on them.
* Edward Frenkel, [Langlands Correspondence for Loop Groups](https://math.berkeley.edu/~frenkel/loop.pdf),
  §1.3: twisting categories of modules by automorphisms.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped TensorProduct ModuleCat.Algebra

universe w v u

namespace CommAlgCat

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ]

variable {R S : CommAlgCat.{u} k}

section Twist

variable {H : Type*} [Monoid H]
  {aR : H →* RingAut (R ⊗[k] Λ)} {aS : H →* RingAut (S ⊗[k] Λ)} {f : R ⟶ S}
  (hR : ∀ h r, aR h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hS : ∀ h s, aS h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hf : ∀ h x, Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (aR h x) =
    aS h (Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) x))

/-- Let `H` act on a ring `A`, and restrict the scalars of a base change along a ring homomorphism
`σ : A → S ⊗[k] Λ`. A morphism out of the twist of the resulting `A`-module is determined by its
values on the twisted tensors `s ⊗ m`. -/
lemma twist_restrictScalars_moduleCatBaseChange_hom_ext {A : Type*} [Ring A] {a : H →* RingAut A}
    {σ : A →+* S ⊗[k] Λ} (c : Discrete H) {M : ModuleCat.{u} (R ⊗[k] Λ)} {P : ModuleCat.{u} A}
    {g₁ g₂ : letI := a.restrictScalarsMonoidalLeftAction.{u}
      c ⊙ₗ (moduleCatBaseChange Λ f ⋙ ModuleCat.restrictScalars.{u} σ).obj M ⟶ P}
    (h : ∀ (s : S) (m : M), g₁.hom (a.twistElem c (moduleCatBaseChangeTmul Λ f s m)) =
      g₂.hom (a.twistElem c (moduleCatBaseChangeTmul Λ f s m))) :
    g₁ = g₂ := by
  ext x
  obtain ⟨x, rfl⟩ := a.exists_twistElem_eq c x
  -- Restriction of scalars does not change the underlying group, so induction on elements of the
  -- base change applies.
  induction x using moduleCatBaseChange_obj_inductionOn with
  | tmul s m => exact h s m
  | add x y hx hy =>
    -- `x + y` is formed in the base change and not in its restriction of scalars, so
    -- `twistElem_add` is applied as a term and not by `rw`.
    have hadd := a.twistElem_add c
      (X := (moduleCatBaseChange Λ f ⋙ ModuleCat.restrictScalars.{u} σ).obj M) x y
    refine (congrArg g₁.hom hadd).trans <| .trans ?_ (congrArg g₂.hom hadd).symm
    rw [map_add, map_add, hx, hy]

/-- A morphism out of the twist of a base change is determined by its values on the twisted
tensors `s ⊗ m`. -/
lemma twist_moduleCatBaseChange_hom_ext (c : Discrete H) {M : ModuleCat.{u} (R ⊗[k] Λ)}
    {P : ModuleCat.{u} (S ⊗[k] Λ)}
    {g₁ g₂ : letI := aS.restrictScalarsMonoidalLeftAction.{u}
      c ⊙ₗ (moduleCatBaseChange Λ f).obj M ⟶ P}
    (h : ∀ (s : S) (m : M), g₁.hom (aS.twistElem c (moduleCatBaseChangeTmul Λ f s m)) =
      g₂.hom (aS.twistElem c (moduleCatBaseChangeTmul Λ f s m))) :
    g₁ = g₂ :=
  -- Restriction of scalars along the identity does not change the module, by definition.
  twist_restrictScalars_moduleCatBaseChange_hom_ext (σ := RingHom.id _) c h

include hR hS hf in
/-- The comparison `c ⊙ₗ B M ≅ B (c ⊙ₗ M)`: twisting by `c` restricts scalars along the inverse
automorphism, so this is `CommAlgCat.moduleCatBaseChangeCompRestrictScalars`. -/
private noncomputable def baseChangeTwistIso (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ)) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    c ⊙ₗ (moduleCatBaseChange Λ f).obj M ≅ (moduleCatBaseChange Λ f).obj (c ⊙ₗ M) :=
  -- `c ⊙ₗ M` is the restriction of scalars of `M` along `(aR c.as).symm`, by definition.
  (moduleCatBaseChangeCompRestrictScalars (f := f)
    (σ := ((aR c.as).symm : R ⊗[k] Λ →+* R ⊗[k] Λ)) (τ := ((aS c.as).symm : S ⊗[k] Λ →+* S ⊗[k] Λ))
    (fun r => (RingEquiv.symm_apply_eq _).2 (hR c.as r).symm)
    (fun s => (RingEquiv.symm_apply_eq _).2 (hS c.as s).symm)
    (Function.Semiconj.inverses_right (hf c.as) (aR c.as).right_inv (aS c.as).left_inv)).app M

private lemma baseChangeTwistIso_hom_twistElem (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    (baseChangeTwistIso hR hS hf c M).hom.hom
        (aS.twistElem c (moduleCatBaseChangeTmul Λ f s m)) =
      moduleCatBaseChangeTmul Λ f s (aR.twistElem c m) :=
  -- `twistElem c x` is `x`, and `c ⊙ₗ M` is the restriction of scalars of `M` along the inverse of
  -- the automorphism for `c`, by definition.
  moduleCatBaseChangeCompRestrictScalars_hom_app_hom_tmul _ _ _ M s m

private lemma baseChangeTwistIso_inv_tmul (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    (baseChangeTwistIso hR hS hf c M).inv.hom
        (moduleCatBaseChangeTmul Λ f s (aR.twistElem c m)) =
      aS.twistElem c (moduleCatBaseChangeTmul Λ f s m) :=
  -- `twistElem c x` is `x`, and `c ⊙ₗ M` is the restriction of scalars of `M` along the inverse of
  -- the automorphism for `c`, by definition.
  moduleCatBaseChangeCompRestrictScalars_inv_app_hom_tmul _ _ _ M s m

include hS hf in
/-- Base change along `f` is equivariant for the twisting actions. -/
@[instance_reducible]
noncomputable def moduleCatBaseChangeLeftLinear :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    (moduleCatBaseChange Λ f).LeftLinear (Discrete H) :=
  letI := aR.restrictScalarsMonoidalLeftAction.{u}
  letI := aS.restrictScalarsMonoidalLeftAction.{u}
  { μₗ c M := (baseChangeTwistIso hR hS hf c M).hom
    δₗ c M := (baseChangeTwistIso hR hS hf c M).inv
    μₗ_naturality_left g M := by
      obtain rfl := Discrete.ext (Discrete.eq_of_hom g)
      simp [Subsingleton.elim g (𝟙 _)]
    μₗ_naturality_right c M M' φ := twist_moduleCatBaseChange_hom_ext c fun s m ↦ by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, MonoidHom.actionHomRight_hom_twistElem,
        moduleCatBaseChange_map_hom_tmul, baseChangeTwistIso_hom_twistElem]
    μₗ_associativity c c' M := twist_moduleCatBaseChange_hom_ext (c ⊗ c') fun s m ↦ by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, MonoidHom.actionAssocIso_hom_twistElem,
        MonoidHom.actionHomRight_hom_twistElem, moduleCatBaseChange_map_hom_tmul,
        baseChangeTwistIso_hom_twistElem]
    μₗ_unitality M := twist_moduleCatBaseChange_hom_ext (𝟙_ (Discrete H)) fun s m ↦ by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, MonoidHom.actionUnitIso_hom_twistElem,
        moduleCatBaseChange_map_hom_tmul, baseChangeTwistIso_hom_twistElem]
    δₗ_naturality_left g M := by
      obtain rfl := Discrete.ext (Discrete.eq_of_hom g)
      simp [Subsingleton.elim g (𝟙 _)]
    δₗ_naturality_right c M M' φ := moduleCatBaseChange_hom_ext Λ f fun n ↦ by
      obtain ⟨m, rfl⟩ := MonoidHom.exists_twistElem_eq aR c n
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, MonoidHom.actionHomRight_hom_twistElem,
        moduleCatBaseChange_map_hom_tmul, baseChangeTwistIso_inv_tmul]
    δₗ_associativity c c' M := moduleCatBaseChange_hom_ext Λ f fun n ↦ by
      obtain ⟨m, rfl⟩ := MonoidHom.exists_twistElem_eq aR (c ⊗ c') n
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, MonoidHom.actionAssocIso_hom_twistElem,
        MonoidHom.actionHomRight_hom_twistElem, moduleCatBaseChange_map_hom_tmul,
        baseChangeTwistIso_inv_tmul]
    δₗ_unitality_inv M := moduleCatBaseChange_hom_ext Λ f fun m ↦ by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, MonoidHom.actionUnitIso_inv_twistElem,
        moduleCatBaseChange_map_hom_tmul, baseChangeTwistIso_inv_tmul]
    μₗ_comp_δₗ c M := (baseChangeTwistIso hR hS hf c M).hom_inv_id
    δₗ_comp_μₗ c M := (baseChangeTwistIso hR hS hf c M).inv_hom_id }

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

/-- The lax lineators of `CommAlgCat.moduleCatBaseChangeLeftLinear` are the identity on tensors:
`s ⊗ m` in the twist of `S ⊗[R] M` goes to `s ⊗ m` in the base change of the twist of `M`. -/
@[simp]
lemma moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem (c : Discrete H)
    (M : ModuleCat.{u} (R ⊗[k] Λ)) (s : S) (m : M) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hf
    (μₗ (moduleCatBaseChange Λ f) c M).hom (aS.twistElem c (moduleCatBaseChangeTmul Λ f s m)) =
      moduleCatBaseChangeTmul Λ f s (aR.twistElem c m) :=
  baseChangeTwistIso_hom_twistElem hR hS hf c M s m

/-- The oplax lineators of `CommAlgCat.moduleCatBaseChangeLeftLinear` are the identity on
tensors: `s ⊗ m` in the base change of the twist of `M` goes to `s ⊗ m` in the twist of
`S ⊗[R] M`. -/
@[simp]
lemma moduleCatBaseChangeLeftLinear_δₗ_hom_tmul (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hf
    (δₗ (moduleCatBaseChange Λ f) c M).hom (moduleCatBaseChangeTmul Λ f s (aR.twistElem c m)) =
      aS.twistElem c (moduleCatBaseChangeTmul Λ f s m) :=
  baseChangeTwistIso_inv_tmul hR hS hf c M s m

/-- **Twists by inner automorphisms are compatible with base change.** Let `aR c.as` and `aS c.as`
be conjugation by units `u` and `u'`, where `u'` is the image of `u`. The isomorphism
`T_c (S ⊗[R] M) ≅ S ⊗[R] M` for `u'` is the composite of the lineator
`T_c (S ⊗[R] M) ⟶ S ⊗[R] T_c M` with the base change of the isomorphism `T_c M ≅ M` for `u`. -/
theorem moduleCatBaseChangeLeftLinear_μₗ_comp_twistIsoOfUnit {c : Discrete H} {u : (R ⊗[k] Λ)ˣ}
    {u' : (S ⊗[k] Λ)ˣ} (hu : ∀ x, aR c.as x * u = u * x) (hu' : ∀ x, aS c.as x * u' = u' * x)
    (huu' : Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (u : R ⊗[k] Λ) = u')
    (M : ModuleCat.{u} (R ⊗[k] Λ)) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hf
    μₗ (moduleCatBaseChange Λ f) c M ≫
        (moduleCatBaseChange Λ f).map ((aR.twistIsoOfUnit c u hu).hom.app M) =
      (aS.twistIsoOfUnit c u' hu').hom.app ((moduleCatBaseChange Λ f).obj M) := by
  let := aR.restrictScalarsMonoidalLeftAction.{u}
  let := aS.restrictScalarsMonoidalLeftAction.{u}
  let := moduleCatBaseChangeLeftLinear hR hS hf
  refine twist_moduleCatBaseChange_hom_ext c fun s m ↦ ?_
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem]
  -- The lemmas are applied as terms, since `rw` does not identify the underlying types of a module
  -- and its twist.
  refine (moduleCatBaseChange_map_hom_tmul ..).trans <| .trans ?_
    (MonoidHom.twistIsoOfUnit_hom_app_twistElem hu' _ _).symm
  rw [← huu', tensorProductMap_smul_moduleCatBaseChangeTmul]
  exact congrArg _ (MonoidHom.twistIsoOfUnit_hom_app_twistElem hu M m)

end Twist

section Comparison

variable {H : Type*} [Monoid H] {aR : H →* RingAut (R ⊗[k] Λ)}
  (hR : ∀ h r, aR h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)

/-- The identity of `R` intertwines an action on `R ⊗[k] Λ` with itself. -/
lemma semiconj_tensorProductMap_id (h : H) :
    Function.Semiconj (Algebra.TensorProduct.map (𝟙 R : R ⟶ R).hom (AlgHom.id k Λ)) (aR h)
      (aR h) :=
  fun x ↦ by simp

/-- The unit comparison `R ⊗[R] M ≅ M` along `𝟙 R`, `r ⊗ m ↦ r • m`, is equivariant for the
twisting action. -/
lemma isLeftLinear_moduleCatBaseChangeId_hom :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hR (semiconj_tensorProductMap_id · ·)
    NatTrans.IsLeftLinear (moduleCatBaseChangeId Λ R).hom (Discrete H) :=
  letI := aR.restrictScalarsMonoidalLeftAction.{u}
  letI := moduleCatBaseChangeLeftLinear hR hR (semiconj_tensorProductMap_id · ·)
  ⟨fun c M ↦ twist_moduleCatBaseChange_hom_ext c fun r m ↦ by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Functor.LaxLeftLinear.id_μₗ,
      ModuleCat.hom_id, LinearMap.id_apply, MonoidHom.actionHomRight_hom_twistElem,
      moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem, moduleCatBaseChangeId_hom_app_hom_tmul,
      MonoidHom.twistElem_smul aR hR]⟩

variable {T : CommAlgCat.{u} k} {aS : H →* RingAut (S ⊗[k] Λ)} {aT : H →* RingAut (T ⊗[k] Λ)}
  (hS : ∀ h s, aS h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hT : ∀ h t, aT h (algebraMap T (T ⊗[k] Λ) t) = algebraMap T (T ⊗[k] Λ) t)
  {f : R ⟶ S} {g : S ⟶ T}
  (hf : ∀ h x, Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (aR h x) =
    aS h (Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) x))
  (hg : ∀ h x, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (aS h x) =
    aT h (Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) x))

include hf in
/-- If `f` intertwines the actions and `h` fixes `1 ⊗ l` in `R ⊗[k] Λ`, it fixes `1 ⊗ l` in
`S ⊗[k] Λ`. -/
lemma apply_one_tmul_of_semiconj {h : H} {l : Λ} (hl : aR h ((1 : R) ⊗ₜ[k] l) = 1 ⊗ₜ[k] l) :
    aS h ((1 : S) ⊗ₜ[k] l) = 1 ⊗ₜ[k] l := by
  simpa [hl] using (hf h (1 ⊗ₜ[k] l)).symm

include hf hg in
/-- If `f` and `g` intertwine the actions, so does their composite `fg`. -/
lemma semiconj_tensorProductMap_comp {fg : R ⟶ T} (hfg : f ≫ g = fg) (h : H) :
    Function.Semiconj (Algebra.TensorProduct.map fg.hom (AlgHom.id k Λ)) (aR h) (aT h) :=
  fun x ↦ by rw [tensorProductMap_comp_apply Λ hfg, tensorProductMap_comp_apply Λ hfg, hf, hg]

/-- The composition comparison `T ⊗[R] M ≅ T ⊗[S] (S ⊗[R] M)` along `f ≫ g = fg`,
`t ⊗ m ↦ t ⊗ (1 ⊗ m)`, is equivariant for the twisting actions. -/
lemma isLeftLinear_moduleCatBaseChangeComp_hom (fg : R ⟶ T) (hfg : f ≫ g = fg) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := aT.restrictScalarsMonoidalLeftAction.{u}
    letI := moduleCatBaseChangeLeftLinear hR hS hf
    letI := moduleCatBaseChangeLeftLinear hS hT hg
    letI := moduleCatBaseChangeLeftLinear hR hT (semiconj_tensorProductMap_comp hf hg hfg · ·)
    NatTrans.IsLeftLinear (moduleCatBaseChangeComp Λ f g fg hfg).hom (Discrete H) :=
  letI := aR.restrictScalarsMonoidalLeftAction.{u}
  letI := aS.restrictScalarsMonoidalLeftAction.{u}
  letI := aT.restrictScalarsMonoidalLeftAction.{u}
  letI := moduleCatBaseChangeLeftLinear hR hS hf
  letI := moduleCatBaseChangeLeftLinear hS hT hg
  letI := moduleCatBaseChangeLeftLinear hR hT (semiconj_tensorProductMap_comp hf hg hfg · ·)
  ⟨fun c M ↦ twist_moduleCatBaseChange_hom_ext c fun t m ↦ by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Functor.LaxLeftLinear.comp_μₗ]
    rw [moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem (f := fg) hR hT,
      moduleCatBaseChangeComp_hom_app_hom_tmul, MonoidHom.actionHomRight_hom_twistElem,
      moduleCatBaseChangeComp_hom_app_hom_tmul,
      moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem hS hT hg, moduleCatBaseChange_map_hom_tmul,
      moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem hR hS hf]⟩

end Comparison

end CommAlgCat
