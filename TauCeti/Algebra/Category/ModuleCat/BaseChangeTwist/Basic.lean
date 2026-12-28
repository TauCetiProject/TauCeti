/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Pseudofunctor
public import TauCeti.Algebra.Category.ModuleCat.Twist
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Equivariance of coefficient base change for twisting actions

Fix a commutative ring `k`, a `k`-algebra `Λ` and a morphism `f : R ⟶ S` of commutative
`k`-algebras. Let `σ` and `τ` be ring endomorphisms of `R ⊗[k] Λ` and `S ⊗[k] Λ` which fix the
coefficients and are intertwined by `f ⊗ id`. Then base change along `f` commutes with restriction
of scalars along `σ` and `τ`, by the identity on tensors
(`CommAlgCat.moduleCatBaseChangeCompRestrictScalars`).

Now let a monoid `H` act by ring automorphisms on `R ⊗[k] Λ` and on `S ⊗[k] Λ`,
through `aR` and `aS`. Twisting a module by `h : H` restricts its scalars along the inverse
automorphism (`MonoidHom.restrictScalarsMonoidalLeftAction`). Assume that

* `aR h` fixes the coefficients `R` and `aS h` fixes the coefficients `S`, and
* `f ⊗ id : R ⊗[k] Λ → S ⊗[k] Λ` intertwines the actions:
  `(f ⊗ id) (aR h x) = aS h ((f ⊗ id) x)`.

Then base change `CommAlgCat.moduleCatBaseChange Λ f`, `M ↦ S ⊗[R] M`, commutes with twisting.
The first assumption makes the twist `T_h M` the same `R`-module as `M`, so that `S ⊗[R] T_h M`
and `T_h (S ⊗[R] M)` have the same underlying group `S ⊗[R] M`; the second makes the identity of
`S ⊗[R] M` linear over `S ⊗[k] Λ` between them.

* `CommAlgCat.moduleCatBaseChangeLeftLinear`: base change along `f` is left-linear (equivariant)
  for the twisting actions of `H`, in the sense of Mathlib's `Functor.LeftLinear`. Its lineators
  are the identity on tensors (`CommAlgCat.moduleCatBaseChangeLeftLinear_μₗ_hom_twistElem` and
  `CommAlgCat.moduleCatBaseChangeLeftLinear_δₗ_hom_tmul`), and the axioms of a left-linear
  functor are the unit and product diagrams of the commuting isomorphisms
  `T_h ⋙ B_f ≅ B_f ⋙ T_h`, packaged by `Functor.commActionLeftIso` in
  `TauCeti.CategoryTheory.Monoidal.Action.StrongTrans`. Morphisms out of the twist of a base
  change are determined on tensors (`CommAlgCat.twist_moduleCatBaseChange_hom_ext`).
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

section RestrictScalars

variable {f : R ⟶ S} {σ : R ⊗[k] Λ →+* R ⊗[k] Λ} {τ : S ⊗[k] Λ →+* S ⊗[k] Λ}
  (hσ : ∀ r, σ (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hτ : ∀ s, τ (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hf : ∀ x, Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (σ x) =
    τ (Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) x))

include hτ hf in
private lemma map_tmul_of_semiconj (s : S) (l : Λ) :
    τ (s ⊗ₜ[k] l) = algebraMap S (S ⊗[k] Λ) s *
      Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (σ (1 ⊗ₜ[k] l)) := by
  rw [hf, ← hτ s, ← map_mul]
  simp

/-- The identity of `M`, as an `R`-linear map to its restriction of scalars along `σ`. -/
private def restrictScalarsLinearEquiv (M : ModuleCat.{u} (R ⊗[k] Λ)) :
    M ≃ₗ[R] (ModuleCat.restrictScalars σ).obj M :=
  { AddEquiv.refl M with
    -- `r` acts on the restriction as `σ (algebraMap r) = algebraMap r` acts on `M`.
    map_smul' r m := congrArg (· • m) (hσ r).symm }

/-- The identity of `S ⊗[R] M`, from the base change of `M` to that of its restriction. -/
private noncomputable def baseChangeRestrictAddEquiv (M : ModuleCat.{u} (R ⊗[k] Λ)) :
    (moduleCatBaseChange Λ f).obj M ≃+
      (moduleCatBaseChange Λ f).obj ((ModuleCat.restrictScalars σ).obj M) :=
  letI := f.hom.toRingHom.toAlgebra
  ((restrictScalarsLinearEquiv hσ M).lTensor S).toAddEquiv

private lemma baseChangeRestrictAddEquiv_tmul (M : ModuleCat.{u} (R ⊗[k] Λ)) (s : S) (m : M) :
    baseChangeRestrictAddEquiv (f := f) hσ M (moduleCatBaseChangeTmul Λ f s m) =
      moduleCatBaseChangeTmul Λ f s (N := (ModuleCat.restrictScalars σ).obj M) m :=
  letI := f.hom.toRingHom.toAlgebra
  -- Both sides are the raw tensor `s ⊗ m`, since `restrictScalarsLinearEquiv` is the identity.
  (congrArg _ (moduleCatBaseChangeTmul_def Λ f s m)).trans
    (moduleCatBaseChangeTmul_def Λ f s (N := (ModuleCat.restrictScalars σ).obj M) m).symm

include hτ hf in
private lemma baseChangeRestrictAddEquiv_smul (M : ModuleCat.{u} (R ⊗[k] Λ)) (t : S ⊗[k] Λ)
    (x : (moduleCatBaseChange Λ f).obj M) :
    baseChangeRestrictAddEquiv hσ M (τ t • x) = t • baseChangeRestrictAddEquiv hσ M x := by
  induction t using TensorProduct.inductionOn with
  | tmul s l =>
    induction x using moduleCatBaseChange_obj_inductionOn with
    | tmul s' m =>
      rw [map_tmul_of_semiconj hτ hf, mul_smul, tensorProductMap_smul_moduleCatBaseChangeTmul,
        algebraMap_smul_moduleCatBaseChangeTmul, baseChangeRestrictAddEquiv_tmul,
        baseChangeRestrictAddEquiv_tmul]
      -- `1 ⊗ l` acts on the restriction as its image under `σ` acts on `M`, by
      -- `ModuleCat.restrictScalars.smul_def`.
      exact (tmul_smul_moduleCatBaseChangeTmul Λ f (N := (ModuleCat.restrictScalars σ).obj M)
        s s' l m).symm
    | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | add t t' ht ht' => rw [map_add, add_smul, map_add, ht, ht', add_smul]

/-- The component at `M` of `CommAlgCat.moduleCatBaseChangeCompRestrictScalars`. -/
private noncomputable def baseChangeRestrictIso (M : ModuleCat.{u} (R ⊗[k] Λ)) :
    (ModuleCat.restrictScalars τ).obj ((moduleCatBaseChange Λ f).obj M) ≅
      (moduleCatBaseChange Λ f).obj ((ModuleCat.restrictScalars σ).obj M) :=
  τ.restrictScalarsIsoOfAddEquiv (baseChangeRestrictAddEquiv hσ M)
    (baseChangeRestrictAddEquiv_smul hσ hτ hf M)

private lemma baseChangeRestrictIso_hom_tmul (M : ModuleCat.{u} (R ⊗[k] Λ)) (s : S) (m : M) :
    (baseChangeRestrictIso hσ hτ hf M).hom.hom (moduleCatBaseChangeTmul Λ f s m) =
      moduleCatBaseChangeTmul Λ f s (N := (ModuleCat.restrictScalars σ).obj M) m :=
  (τ.restrictScalarsIsoOfAddEquiv_hom_apply _ _ _).trans (baseChangeRestrictAddEquiv_tmul hσ M s m)

/-- **Base change commutes with restriction of scalars** along endomorphisms `σ` of `R ⊗[k] Λ` and
`τ` of `S ⊗[k] Λ` which fix the coefficients and are intertwined by `f ⊗ id`. The comparison is the
identity on tensors. -/
noncomputable def moduleCatBaseChangeCompRestrictScalars :
    moduleCatBaseChange Λ f ⋙ ModuleCat.restrictScalars.{u} τ ≅
      ModuleCat.restrictScalars.{u} σ ⋙ moduleCatBaseChange Λ f :=
  NatIso.ofComponents (baseChangeRestrictIso hσ hτ hf) fun {M N} φ => by
    ext x
    induction x using moduleCatBaseChange_obj_inductionOn with
    | tmul s m =>
      -- Both composites send `s ⊗ m` to `s ⊗ φ m`; restriction of scalars does not change maps.
      exact ((congrArg (baseChangeRestrictIso hσ hτ hf N).hom.hom
          (moduleCatBaseChange_map_hom_tmul Λ f φ s m)).trans
        (baseChangeRestrictIso_hom_tmul hσ hτ hf N s (φ.hom m))).trans
        ((congrArg ((moduleCatBaseChange Λ f).map ((ModuleCat.restrictScalars σ).map φ)).hom
          (baseChangeRestrictIso_hom_tmul hσ hτ hf M s m)).trans
        (moduleCatBaseChange_map_hom_tmul Λ f ((ModuleCat.restrictScalars σ).map φ) s m)).symm
    | add x y hx hy =>
      exact (map_add _ _ _).trans ((congrArg₂ _ hx hy).trans (map_add _ _ _).symm)

/-- The comparison sends `s ⊗ m` to `s ⊗ m`. -/
lemma moduleCatBaseChangeCompRestrictScalars_hom_app_hom_tmul (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    ((moduleCatBaseChangeCompRestrictScalars hσ hτ hf).hom.app M).hom
        (moduleCatBaseChangeTmul Λ f s m) =
      moduleCatBaseChangeTmul Λ f s (N := (ModuleCat.restrictScalars σ).obj M) m :=
  baseChangeRestrictIso_hom_tmul hσ hτ hf M s m

/-- The inverse comparison sends `s ⊗ m` to `s ⊗ m`. -/
lemma moduleCatBaseChangeCompRestrictScalars_inv_app_hom_tmul (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    ((moduleCatBaseChangeCompRestrictScalars hσ hτ hf).inv.app M).hom
        (moduleCatBaseChangeTmul Λ f s (N := (ModuleCat.restrictScalars σ).obj M) m) =
      moduleCatBaseChangeTmul Λ f s m :=
  (congrArg _ (baseChangeRestrictIso_hom_tmul hσ hτ hf M s m).symm).trans
    ((baseChangeRestrictIso hσ hτ hf M).hom_inv_id_apply _)

end RestrictScalars

section Twist

variable {H : Type*} [Monoid H]
  {aR : H →* RingAut (R ⊗[k] Λ)} {aS : H →* RingAut (S ⊗[k] Λ)} {f : R ⟶ S}
  (hR : ∀ h r, aR h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hS : ∀ h s, aS h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hf : ∀ h x, Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) (aR h x) =
    aS h (Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) x))

/-- A morphism out of the twist of a base change is determined by its values on the twisted
tensors `s ⊗ m`. -/
lemma twist_moduleCatBaseChange_hom_ext (c : Discrete H) {M : ModuleCat.{u} (R ⊗[k] Λ)}
    {P : ModuleCat.{u} (S ⊗[k] Λ)}
    {g₁ g₂ : letI := aS.restrictScalarsMonoidalLeftAction.{u}
      c ⊙ₗ (moduleCatBaseChange Λ f).obj M ⟶ P}
    (h : ∀ (s : S) (m : M), g₁.hom (aS.twistElem c (moduleCatBaseChangeTmul Λ f s m)) =
      g₂.hom (aS.twistElem c (moduleCatBaseChangeTmul Λ f s m))) :
    g₁ = g₂ := by
  ext x
  obtain ⟨x, rfl⟩ := MonoidHom.exists_twistElem_eq aS c x
  induction x using moduleCatBaseChange_obj_inductionOn with
  | tmul s m => exact h s m
  | add x y hx hy => rw [MonoidHom.twistElem_add, map_add, map_add, hx, hy]

include hR hS hf in
/-- The comparison `c ⊙ₗ B M ≅ B (c ⊙ₗ M)`: twisting by `c` restricts scalars along the inverse
automorphism, so this is `CommAlgCat.moduleCatBaseChangeCompRestrictScalars`. -/
private noncomputable def baseChangeTwistIso (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ)) :
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    c ⊙ₗ (moduleCatBaseChange Λ f).obj M ≅ (moduleCatBaseChange Λ f).obj (c ⊙ₗ M) :=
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
  moduleCatBaseChangeCompRestrictScalars_hom_app_hom_tmul _ _ _ M s m

private lemma baseChangeTwistIso_inv_tmul (c : Discrete H) (M : ModuleCat.{u} (R ⊗[k] Λ))
    (s : S) (m : M) :
    (baseChangeTwistIso hR hS hf c M).inv.hom
        (moduleCatBaseChangeTmul Λ f s (aR.twistElem c m)) =
      aS.twistElem c (moduleCatBaseChangeTmul Λ f s m) :=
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
