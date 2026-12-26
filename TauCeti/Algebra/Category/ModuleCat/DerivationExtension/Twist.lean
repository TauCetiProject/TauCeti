/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Ext
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.Twist
public import TauCeti.Algebra.Lie.Derivation.InnerCorrection
public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
import TauCeti.Algebra.Homology.Ext.Realization

/-!
# Equivariance of derivation self-extensions

Let a monoid `H` act on an `R`-algebra `A` by ring automorphisms `a h`, and let `T_h M` be the twist
of an `A`-module `M`, on which `x` acts as `(a h)⁻¹ x` acts on `M`. Let `δ` be a derivation of `A`
and `E_δ(M)` its self-extension `0 → M → E_δ(M) → M → 0`, the pairs `(u, v)` with
`x • (u, v) = (x • u + δ x • v, x • v)`.

If conjugating `δ` by `a h` adds the inner derivation `ad e`, that is
`a h ∘ δ ∘ (a h)⁻¹ = δ + ad e`, then `T_h E_δ(M)` is the self-extension of `T_h M` along `δ + ad e`,
with the same coordinates, and the inner comparison `DerivationExtension.innerEquiv` identifies it
with `E_δ(T_h M)`. The resulting isomorphism `T_h E_δ(M) ≅ E_δ(T_h M)` is
`(u, v) ↦ (u - e • v, v)`, where `e` acts on `T_h M`.

The isomorphism depends on `e`, and not only on `ad e`. If elements `b h` with
`a h ∘ δ ∘ (a h)⁻¹ = δ + ad (b h)` satisfy the cocycle identity `b (g * h) = b g + a g (b h)`
(`TauCeti.derivationLieAlgebra.IsInnerCorrection`), then the isomorphisms for `g`, `h` and `g * h`
are compatible with `T_g T_h ≅ T_(g * h)`, and `M ↦ E_δ(M)` is an `H`-equivariant functor.

## Main definitions

* `TauCeti.DerivationExtension.twistIso`: the isomorphism `T_h E_δ(M) ≅ E_δ(T_h M)`.
* `TauCeti.DerivationExtension.functorTwistIso`: the same comparison for the short complexes
  `0 → M → E_δ(M) → M → 0`, naturally in `M` and with identities on both ends.
* `TauCeti.DerivationExtension.leftLinearExtension`: for an inner correction `b` of `δ`, the
  functor `M ↦ E_δ(M)` commutes coherently with the twisting action of `H`.
* `TauCeti.DerivationExtension.discreteFunctorTwistIso` and
  `TauCeti.DerivationExtension.leftLinearDiscreteExtension`: the versions for a continuous
  derivation and discrete modules over a topological algebra.

## Main results

* `TauCeti.DerivationExtension.twistIso_hom_comp_map_actionAssocIso_hom` and
  `TauCeti.DerivationExtension.twistIso_hom_comp_map_actionUnitIso_hom`: the compatibility of the
  isomorphisms `twistIso` with products and with the identity of `H`.
* `TauCeti.DerivationExtension.isLeftLinear_functorInnerIso_hom`: replacing `δ` by `δ + ad f` and
  `b h` by `b h + (a h f - f)` gives an isomorphic equivariant functor, and
  `TauCeti.DerivationExtension.isLeftLinear_discreteFunctorInnerIso_hom`: the same on discrete
  modules.
* `TauCeti.DerivationExtension.mapExactFunctor_actionLeft_extClass`: twisting by `h` sends the class
  of `E_δ(M)` in `Ext¹(M, M)` to the class of `E_δ(T_h M)` in `Ext¹(T_h M, T_h M)`.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the
  derivations of the completed enveloping algebra at the critical level.
* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §1.3, for the twisting action.
-/

public section

universe w v u

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear TauCeti.derivationLieAlgebra

namespace TauCeti.DerivationExtension

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*} [Monoid H] {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A]
  {a : H →* RingAut A} {δ : derivationLieAlgebra R A}

section TwistIso

variable {c : Discrete H} {e : A}
  (he : ∀ x, a c.as ((δ : Module.End R A) x) =
    (δ : Module.End R A) (a c.as x) + ⁅e, a c.as x⁆)

/-- If conjugating `δ` by `a h` adds the inner derivation `ad e`, then the twist by `h` of the
self-extension `E_δ(M)` is isomorphic to the self-extension `E_δ` of the twist of `M`. The twist of
`E_δ(M)` is the self-extension of the twist along `δ + ad e` with the same coordinates, by
`restrictScalarsIso`, and the inner comparison `innerEquiv` for `e` takes `δ + ad e` back to `δ`.
-/
noncomputable def twistIso (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    c ⊙ₗ ModuleCat.of A (DerivationExtension δ M) ≅
      ModuleCat.of A (DerivationExtension δ ↑(c ⊙ₗ M : ModuleCat.{v} A)) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  restrictScalarsIso ((a c.as).symm : A →+* A) (apply_ringEquiv_symm_apply he) M ≪≫
    (innerEquiv (c ⊙ₗ M : ModuleCat.{v} A) rfl).symm.toModuleIso

/-- The comparison `twistIso` is `(u, v) ↦ (u - (a h)⁻¹ e • v, v)`, in terms of the module
structure of `M`. -/
@[simp]
theorem twistIso_hom_twistElem (M : ModuleCat.{v} A) (x : DerivationExtension δ M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (twistIso he M).hom (a.twistElem c (X := ModuleCat.of A (DerivationExtension δ M)) x) =
      (⟨a.twistElem c (x.fst - (a c.as).symm e • x.snd), a.twistElem c x.snd⟩ :
        DerivationExtension δ ↑(c ⊙ₗ M : ModuleCat.{v} A)) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  -- `twistElem c` is by definition the identity of the underlying group, so it does not change the
  -- coordinates, which `restrictScalarsIso` keeps.
  have hx : (restrictScalarsIso ((a c.as).symm : A →+* A) (apply_ringEquiv_symm_apply he) M).hom
      (a.twistElem c (X := ModuleCat.of A (DerivationExtension δ M)) x) =
        (⟨a.twistElem c x.fst, a.twistElem c x.snd⟩ :
          DerivationExtension (δ + innerDerivation R e) ↑(c ⊙ₗ M : ModuleCat.{v} A)) :=
    (restrictScalarsIso_hom_apply _ (apply_ringEquiv_symm_apply he) M x).trans <|
      DerivationExtension.ext (fst_mapAddEquiv _ _ _ x) (snd_mapAddEquiv _ _ _ x)
  refine (congrArg (innerEquiv (c ⊙ₗ M : ModuleCat.{v} A) rfl).symm hx).trans ?_
  ext
  · rw [fst_innerEquiv_symm, sub_eq_iff_eq_add, a.smul_twistElem, ← a.twistElem_add,
      sub_add_cancel]
  · rw [snd_innerEquiv_symm]

/-- The inverse of the comparison `twistIso` is `(u, v) ↦ (u + (a h)⁻¹ e • v, v)`, in terms of the
module structure of `M`. -/
@[simp]
theorem twistIso_inv_mk_twistElem (M : ModuleCat.{v} A) (u v : M) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (twistIso he M).inv (⟨a.twistElem c u, a.twistElem c v⟩ :
        DerivationExtension δ ↑(c ⊙ₗ M : ModuleCat.{v} A)) =
      a.twistElem c (X := ModuleCat.of A (DerivationExtension δ M))
        ⟨u + (a c.as).symm e • v, v⟩ := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  refine (congrArg (twistIso he M).inv ?_).trans (Iso.hom_inv_id_apply (twistIso he M) _)
  rw [twistIso_hom_twistElem, add_sub_cancel_right]

/-- If conjugating `δ` by `a h` adds an inner derivation, then the formation of the short complex
`0 → M → E_δ(M) → M → 0` commutes with twisting by `h`, naturally in `M`. The comparison is
`twistIso` in the middle and the identity on both ends: it is the comparison
`functorRestrictScalarsIso` followed by the inverse of the inner comparison `functorInnerIso`. -/
noncomputable def functorTwistIso :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (functor δ : ModuleCat.{v} A ⥤ _) ⋙ (actionLeft (ModuleCat.{v} A) c).mapShortComplex ≅
      actionLeft (ModuleCat.{v} A) c ⋙ functor δ :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  -- The twist by `c` is by definition restriction of scalars along `(a c.as)⁻¹`.
  functorRestrictScalarsIso ((a c.as).symm : A →+* A) (apply_ringEquiv_symm_apply he) ≪≫
    Functor.isoWhiskerLeft (actionLeft (ModuleCat.{v} A) c) (functorInnerIso rfl).symm

@[simp]
theorem functorTwistIso_hom_app_τ₁ (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ((functorTwistIso he).hom.app M).τ₁ = 𝟙 (c ⊙ₗ M) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  (congrArg₂ (· ≫ ·) (functorRestrictScalarsIso_hom_app_τ₁ _ (apply_ringEquiv_symm_apply he) M)
    (functorInnerIso_inv_app_τ₁ (c ⊙ₗ M : ModuleCat.{v} A) rfl)).trans (Category.comp_id _)

@[simp]
theorem functorTwistIso_hom_app_τ₂ (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ((functorTwistIso he).hom.app M).τ₂ = (twistIso he M).hom :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  congrArg₂ (· ≫ ·) (functorRestrictScalarsIso_hom_app_τ₂ _ (apply_ringEquiv_symm_apply he) M)
    (functorInnerIso_inv_app_τ₂ (c ⊙ₗ M : ModuleCat.{v} A) rfl)

@[simp]
theorem functorTwistIso_hom_app_τ₃ (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ((functorTwistIso he).hom.app M).τ₃ = 𝟙 (c ⊙ₗ M) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  (congrArg₂ (· ≫ ·) (functorRestrictScalarsIso_hom_app_τ₃ _ (apply_ringEquiv_symm_apply he) M)
    (functorInnerIso_inv_app_τ₃ (c ⊙ₗ M : ModuleCat.{v} A) rfl)).trans (Category.comp_id _)

@[simp]
theorem functorTwistIso_inv_app_τ₁ (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ((functorTwistIso he).inv.app M).τ₁ = 𝟙 (c ⊙ₗ M) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  (congrArg₂ (· ≫ ·) (functorInnerIso_hom_app_τ₁ (c ⊙ₗ M : ModuleCat.{v} A) rfl)
    (functorRestrictScalarsIso_inv_app_τ₁ _ (apply_ringEquiv_symm_apply he) M)).trans
      (Category.comp_id _)

@[simp]
theorem functorTwistIso_inv_app_τ₂ (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ((functorTwistIso he).inv.app M).τ₂ = (twistIso he M).inv :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  congrArg₂ (· ≫ ·) (functorInnerIso_hom_app_τ₂ (c ⊙ₗ M : ModuleCat.{v} A) rfl)
    (functorRestrictScalarsIso_inv_app_τ₂ _ (apply_ringEquiv_symm_apply he) M)

@[simp]
theorem functorTwistIso_inv_app_τ₃ (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ((functorTwistIso he).inv.app M).τ₃ = 𝟙 (c ⊙ₗ M) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  (congrArg₂ (· ≫ ·) (functorInnerIso_hom_app_τ₃ (c ⊙ₗ M : ModuleCat.{v} A) rfl)
    (functorRestrictScalarsIso_inv_app_τ₃ _ (apply_ringEquiv_symm_apply he) M)).trans
      (Category.comp_id _)

/-- The comparison `twistIso` is natural in the module. -/
@[reassoc]
theorem twistIso_hom_naturality {M N : ModuleCat.{v} A} (g : M ⟶ N) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    c ⊴ₗ ((functor δ).map g).τ₂ ≫ (twistIso he N).hom =
      (twistIso he M).hom ≫ ((functor δ).map (c ⊴ₗ g)).τ₂ := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  have h := congrArg ShortComplex.Hom.τ₂ ((functorTwistIso he).hom.naturality g)
  rwa [ShortComplex.comp_τ₂, ShortComplex.comp_τ₂, functorTwistIso_hom_app_τ₂,
    functorTwistIso_hom_app_τ₂] at h

/-- The comparison `twistIso` restricts to the identity on the twist of the submodule `M`. -/
@[reassoc]
theorem actionHomRight_f_comp_twistIso_hom (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    c ⊴ₗ (shortComplex δ M).f ≫ (twistIso he M).hom = (shortComplex δ (c ⊙ₗ M)).f := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  have h := ((functorTwistIso he).hom.app M).comm₁₂
  rw [functorTwistIso_hom_app_τ₁, functorTwistIso_hom_app_τ₂] at h
  exact h.symm.trans (Category.id_comp _)

/-- The comparison `twistIso` induces the identity on the twist of the quotient `M`. -/
@[reassoc]
theorem twistIso_hom_comp_g (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (twistIso he M).hom ≫ (shortComplex δ (c ⊙ₗ M)).g = c ⊴ₗ (shortComplex δ M).g := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  have h := ((functorTwistIso he).hom.app M).comm₂₃
  rw [functorTwistIso_hom_app_τ₂, functorTwistIso_hom_app_τ₃] at h
  exact h.trans (Category.comp_id _)

/-- Replacing the derivation `δ` by `δ + ad f`, and `e` by `e + (a h f - f)`, is compatible
with the comparisons `twistIso`, through the inner comparison `functorInnerIso` for `f`. -/
@[reassoc]
theorem twistIso_hom_comp_functorInnerIso_hom_app_τ₂ (f : A) (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (twistIso he M).hom ≫
        ((functorInnerIso (δ' := δ + innerDerivation R f) rfl).hom.app (c ⊙ₗ M)).τ₂ =
      c ⊴ₗ ((functorInnerIso (δ' := δ + innerDerivation R f) rfl).hom.app M).τ₂ ≫
        (twistIso (ringEquiv_apply_add_innerDerivation_apply he f) M).hom := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := a.exists_twistElem_eq (X := ModuleCat.of A (DerivationExtension δ M)) c x
  rw [functorInnerIso_hom_app_τ₂, functorInnerIso_hom_app_τ₂]
  -- The steps are given explicitly here and in the coherence proofs below: `simp` does not see
  -- through the action objects to the modules in which `twistElem` and `twistIso` are stated.
  refine (congrArg (innerEquiv (δ' := δ + innerDerivation R f) (c ⊙ₗ M : ModuleCat.{v} A) rfl)
    (twistIso_hom_twistElem he M x)).trans <| .trans ?_ <| .symm <|
      (congrArg (twistIso (ringEquiv_apply_add_innerDerivation_apply he f) M).hom
        (a.actionHomRight_hom_twistElem c (innerEquiv M rfl).toModuleIso.hom x)).trans
          (twistIso_hom_twistElem (ringEquiv_apply_add_innerDerivation_apply he f) M
            (innerEquiv M rfl x))
  ext
  · rw [fst_innerEquiv, fst_innerEquiv, snd_innerEquiv, a.smul_twistElem, ← a.twistElem_add]
    have key : x.fst - (a c.as).symm e • x.snd + (a c.as).symm f • x.snd =
        x.fst + f • x.snd - (a c.as).symm (e + (a c.as f - f)) • x.snd := by
      simp only [map_add, map_sub, RingEquiv.symm_apply_apply, add_smul, sub_smul]
      abel
    exact congrArg (a.twistElem c) key
  · rw [snd_innerEquiv, snd_innerEquiv]

end TwistIso

section InnerCorrection

variable {b : H → A} (hb : IsInnerCorrection a δ b)

/-- The comparisons `twistIso` for an inner correction `b` of `δ` are compatible with products:
under `T_(g * h) ≅ T_g T_h`, the comparison for `g * h` is the twist by `g` of the comparison for
`h` followed by the comparison for `g`. -/
@[reassoc]
theorem twistIso_hom_comp_map_actionAssocIso_hom (c c' : Discrete H) (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (twistIso (hb.conj_apply (c ⊗ c').as) M).hom ≫ ((functor δ).map (αₗ c c' M).hom).τ₂ =
      (αₗ c c' (ModuleCat.of A (DerivationExtension δ M))).hom ≫
        c ⊴ₗ (twistIso (hb.conj_apply c'.as) M).hom ≫
          (twistIso (hb.conj_apply c.as) (c' ⊙ₗ M)).hom := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ :=
    a.exists_twistElem_eq (X := ModuleCat.of A (DerivationExtension δ M)) (c ⊗ c') x
  refine (congrArg (map (δ := δ) (αₗ c c' M).hom.hom) (twistIso_hom_twistElem _ M x)).trans ?_
  -- On the right, the associator and then the twist by `c` of the comparison for `c'`.
  have hr : (c ⊴ₗ (twistIso (hb.conj_apply c'.as) M).hom).hom
      ((αₗ c c' (ModuleCat.of A (DerivationExtension δ M))).hom.hom (a.twistElem (c ⊗ c')
        (X := ModuleCat.of A (DerivationExtension δ M)) x)) = a.twistElem c _ :=
    (congrArg _ (a.actionAssocIso_hom_twistElem c c' x)).trans <|
      (a.actionHomRight_hom_twistElem c (twistIso (hb.conj_apply c'.as) M).hom _).trans <|
        congrArg (a.twistElem c) (twistIso_hom_twistElem (hb.conj_apply c'.as) M x)
  refine .trans ?_ ((congrArg (twistIso (hb.conj_apply c.as) (c' ⊙ₗ M)).hom hr).trans
    (twistIso_hom_twistElem (hb.conj_apply c.as) (c' ⊙ₗ M) _)).symm
  ext
  · rw [fst_map, a.actionAssocIso_hom_twistElem]
    have key : a.twistElem c' (x.fst - (a (c ⊗ c').as).symm (b (c ⊗ c').as) • x.snd) =
        a.twistElem c' (x.fst - (a c'.as).symm (b c'.as) • x.snd) -
          (a c.as).symm (b c.as) • a.twistElem c' x.snd := by
      rw [a.smul_twistElem, eq_sub_iff_add_eq, ← a.twistElem_add]
      refine congrArg (a.twistElem c') ?_
      rw [Discrete.monoidal_tensorObj_as, hb.symm_apply_mul, add_smul]
      abel
    exact congrArg (a.twistElem c) key
  · rw [snd_map, a.actionAssocIso_hom_twistElem]

/-- The comparison `twistIso` for the identity of `H` and an inner correction `b` of `δ` is the unit
comparison `T_1 ≅ 𝟭`. -/
@[reassoc]
theorem twistIso_hom_comp_map_actionUnitIso_hom (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    (twistIso (hb.conj_apply (𝟙_ (Discrete H)).as) M).hom ≫
        ((functor δ).map (λₗ[Discrete H] M).hom).τ₂ =
      (λₗ[Discrete H] (ModuleCat.of A (DerivationExtension δ M))).hom := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ :=
    a.exists_twistElem_eq (X := ModuleCat.of A (DerivationExtension δ M)) (𝟙_ (Discrete H)) x
  refine (congrArg (map (δ := δ) (λₗ[Discrete H] M).hom.hom)
    (twistIso_hom_twistElem _ M x)).trans ?_
  refine .trans ?_ (a.actionUnitIso_hom_twistElem
    (X := ModuleCat.of A (DerivationExtension δ M)) x).symm
  ext
  · rw [fst_map, a.actionUnitIso_hom_twistElem]
    simp [hb.apply_one]
  · rw [snd_map, a.actionUnitIso_hom_twistElem]

/-- For an inner correction `b` of `δ`, the functor `M ↦ E_δ(M)` is lax equivariant for the twisting
action, with lineators `twistIso`. These are isomorphisms; see `leftLinearExtension`. -/
@[instance_reducible]
private noncomputable def laxLeftLinearExtension :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ((functor δ : ModuleCat.{v} A ⥤ _) ⋙ ShortComplex.π₂).LaxLeftLinear (Discrete H) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  { μₗ c M := (twistIso (hb.conj_apply c.as) M).hom
    μₗ_naturality_left := by
      rintro c c' f M
      obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      rw [id_actionHomLeft, id_actionHomLeft, CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    μₗ_naturality_right c _ _ g := twistIso_hom_naturality (hb.conj_apply c.as) g
    μₗ_associativity c c' M := twistIso_hom_comp_map_actionAssocIso_hom hb c c' M
    μₗ_unitality M := (twistIso_hom_comp_map_actionUnitIso_hom hb M).symm }

/-- The lineators of `laxLeftLinearExtension` are isomorphisms. -/
private theorem isIso_laxLeftLinearExtension_μₗ (c : Discrete H) (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := laxLeftLinearExtension.{v} hb
    IsIso (μₗ ((functor δ : ModuleCat.{v} A ⥤ _) ⋙ ShortComplex.π₂) c M) :=
  (twistIso (hb.conj_apply c.as) M).isIso_hom

/-- For an inner correction `b` of `δ`, the functor `M ↦ E_δ(M)` is equivariant for the twisting
action of `H`: the isomorphisms `twistIso` are compatible with products and with the identity of
`H`. -/
@[instance_reducible]
noncomputable def leftLinearExtension :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    ((functor δ : ModuleCat.{v} A ⥤ _) ⋙ ShortComplex.π₂).LeftLinear (Discrete H) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := laxLeftLinearExtension.{v} hb
  haveI := isIso_laxLeftLinearExtension_μₗ.{v} hb
  .ofLaxLeftLinear _

/-- The lax lineators of `leftLinearExtension` are the comparisons `twistIso`. -/
@[simp]
theorem leftLinearExtension_μₗ (c : Discrete H) (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearExtension.{v} hb
    μₗ ((functor δ : ModuleCat.{v} A ⥤ _) ⋙ ShortComplex.π₂) c M =
      (twistIso (hb.conj_apply c.as) M).hom :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := laxLeftLinearExtension.{v} hb
  haveI := isIso_laxLeftLinearExtension_μₗ.{v} hb
  Functor.LeftLinear.ofLaxLeftLinear_μₗ _ c M

/-- The oplax lineators of `leftLinearExtension` are the inverses of the comparisons `twistIso`. -/
@[simp]
theorem leftLinearExtension_δₗ (c : Discrete H) (M : ModuleCat.{v} A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearExtension.{v} hb
    δₗ ((functor δ : ModuleCat.{v} A ⥤ _) ⋙ ShortComplex.π₂) c M =
      (twistIso (hb.conj_apply c.as) M).inv :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := laxLeftLinearExtension.{v} hb
  haveI := isIso_laxLeftLinearExtension_μₗ.{v} hb
  (Functor.LeftLinear.ofLaxLeftLinear_δₗ _ c M).trans
    (IsIso.Iso.inv_hom (twistIso (hb.conj_apply c.as) M))

/-- Replacing the derivation `δ` by `δ + ad f`, and the correction `b h` by `b h + (a h f - f)`,
gives an isomorphic equivariant functor `M ↦ E_δ(M)`: the inner comparison `functorInnerIso` for `f`
is equivariant. -/
theorem isLeftLinear_functorInnerIso_hom (f : A) :
    letI := a.restrictScalarsMonoidalLeftAction.{v}
    letI := leftLinearExtension.{v} hb
    letI := leftLinearExtension.{v} (hb.add_innerDerivation f)
    NatTrans.IsLeftLinear (Functor.whiskerRight
      (functorInnerIso (δ := δ) (δ' := δ + innerDerivation R f) rfl).hom
      (ShortComplex.π₂ (C := ModuleCat.{v} A))) (Discrete H) := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  let := leftLinearExtension.{v} hb
  let := leftLinearExtension.{v} (hb.add_innerDerivation f)
  refine ⟨fun c M ↦ ?_⟩
  rw [leftLinearExtension_μₗ, leftLinearExtension_μₗ]
  exact twistIso_hom_comp_functorInnerIso_hom_app_τ₂ (hb.conj_apply c.as) f M

end InnerCorrection

section Discrete

/-! The twist of a discrete module, and of a morphism, is by definition the twist of the underlying
module or morphism (`MonoidHom.discreteModulesMonoidalLeftAction_actionObj_obj` and
`MonoidHom.discreteModulesMonoidalLeftAction_actionHomRight_hom`). The results on all modules
therefore apply to the underlying modules as they stand. -/

variable [TopologicalSpace A] (ha : ∀ h, Continuous (a h).symm)
  (hδ : Continuous (δ : Module.End R A))

section TwistIso

variable {c : Discrete H} {e : A}
  (he : ∀ x, a c.as ((δ : Module.End R A) x) =
    (δ : Module.End R A) (a c.as x) + ⁅e, a c.as x⁆)

/-- The comparison `twistIso` as an isomorphism of discrete modules, for a continuous derivation
`δ` and an action of `H` by homeomorphisms. -/
noncomputable def discreteTwistIso (M : (discreteModules.{v} A).FullSubcategory) :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    c ⊙ₗ (discreteShortComplex hδ M).X₂ ≅ (discreteShortComplex hδ (c ⊙ₗ M)).X₂ :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  (discreteModules.{v} A).isoMk (twistIso he M.obj)

@[simp]
theorem discreteTwistIso_hom_hom (M : (discreteModules.{v} A).FullSubcategory) :
    (discreteTwistIso ha hδ he M).hom.hom = (twistIso he M.obj).hom :=
  (rfl)

@[simp]
theorem discreteTwistIso_inv_hom (M : (discreteModules.{v} A).FullSubcategory) :
    (discreteTwistIso ha hδ he M).inv.hom = (twistIso he M.obj).inv :=
  (rfl)

/-- For a continuous derivation `δ` such that conjugation by `a h` adds an inner derivation, the
formation of the short complex `0 → M → E_δ(M) → M → 0` of discrete modules commutes with twisting
by `h`, naturally in `M`. The comparison is `discreteTwistIso` in the middle and the identity on
both ends. -/
noncomputable def discreteFunctorTwistIso :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    (discreteFunctor hδ : (discreteModules.{v} A).FullSubcategory ⥤ _) ⋙
        (actionLeft (discreteModules.{v} A).FullSubcategory c).mapShortComplex ≅
      actionLeft (discreteModules.{v} A).FullSubcategory c ⋙ discreteFunctor hδ :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := a.discreteModulesMonoidalLeftAction.{v} ha
  NatIso.ofComponents (fun M ↦ ShortComplex.isoMk (Iso.refl (c ⊙ₗ M)) (discreteTwistIso ha hδ he M)
    (Iso.refl (c ⊙ₗ M))
    ((Category.id_comp _).trans <| InducedCategory.hom_ext <|
      (actionHomRight_f_comp_twistIso_hom he M.obj).symm)
    (InducedCategory.hom_ext <|
      (twistIso_hom_comp_g he M.obj).trans (Category.comp_id _).symm)) fun g ↦ by
      ext : 1
      · exact (Category.comp_id (c ⊴ₗ g)).trans (Category.id_comp (c ⊴ₗ g)).symm
      · exact InducedCategory.hom_ext (twistIso_hom_naturality he g.hom)
      · exact (Category.comp_id (c ⊴ₗ g)).trans (Category.id_comp (c ⊴ₗ g)).symm

@[simp]
theorem discreteFunctorTwistIso_hom_app_τ₁ (M : (discreteModules.{v} A).FullSubcategory) :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    ((discreteFunctorTwistIso ha hδ he).hom.app M).τ₁ = 𝟙 (c ⊙ₗ M) :=
  (rfl)

@[simp]
theorem discreteFunctorTwistIso_hom_app_τ₂ (M : (discreteModules.{v} A).FullSubcategory) :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    ((discreteFunctorTwistIso ha hδ he).hom.app M).τ₂ = (discreteTwistIso ha hδ he M).hom :=
  (rfl)

@[simp]
theorem discreteFunctorTwistIso_hom_app_τ₃ (M : (discreteModules.{v} A).FullSubcategory) :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    ((discreteFunctorTwistIso ha hδ he).hom.app M).τ₃ = 𝟙 (c ⊙ₗ M) :=
  (rfl)

@[simp]
theorem discreteFunctorTwistIso_inv_app_τ₁ (M : (discreteModules.{v} A).FullSubcategory) :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    ((discreteFunctorTwistIso ha hδ he).inv.app M).τ₁ = 𝟙 (c ⊙ₗ M) :=
  (rfl)

@[simp]
theorem discreteFunctorTwistIso_inv_app_τ₂ (M : (discreteModules.{v} A).FullSubcategory) :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    ((discreteFunctorTwistIso ha hδ he).inv.app M).τ₂ = (discreteTwistIso ha hδ he M).inv :=
  (rfl)

@[simp]
theorem discreteFunctorTwistIso_inv_app_τ₃ (M : (discreteModules.{v} A).FullSubcategory) :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    ((discreteFunctorTwistIso ha hδ he).inv.app M).τ₃ = 𝟙 (c ⊙ₗ M) :=
  (rfl)

include he in
/-- **Twisting of extension classes.** If conjugating the continuous derivation `δ` by `a h` adds an
inner derivation, then the twist by `h` of the class of `E_δ(M)` in `Ext¹(M, M)` is the class of
`E_δ` of the twist of `M`. -/
theorem mapExactFunctor_actionLeft_extClass [SeparatelyContinuousAdd A]
    (M : (discreteModules.{max u w} A).FullSubcategory) :
    letI := a.discreteModulesMonoidalLeftAction.{max u w} ha
    (extClass.{u, w} hδ M).mapExactFunctor
        (actionLeft (discreteModules.{max u w} A).FullSubcategory c) =
      extClass.{u, w} hδ (c ⊙ₗ M) := by
  let := a.discreteModulesMonoidalLeftAction.{max u w} ha
  refine (congrArg (Abelian.Ext.mapExactFunctor _) (extClass_def hδ M)).trans <|
    (Abelian.Ext.mapExactFunctor_extClass _ (shortExact_discreteShortComplex hδ M)).trans <|
      .trans ?_ (extClass_def hδ (c ⊙ₗ M)).symm
  exact (ShortComplex.ShortExact.exists_hom_iff_extClass_eq _
    (shortExact_discreteShortComplex hδ (c ⊙ₗ M))).mp
      ⟨(discreteFunctorTwistIso ha hδ he).hom.app M, discreteFunctorTwistIso_hom_app_τ₁ ha hδ he M,
        discreteFunctorTwistIso_hom_app_τ₃ ha hδ he M⟩

end TwistIso

variable {b : H → A} (hb : IsInnerCorrection a δ b)

/-- For a continuous derivation `δ`, an inner correction `b` of `δ` and an action of `H` by
homeomorphisms, the functor `M ↦ E_δ(M)` on discrete modules is equivariant for the twisting action
of `H`. -/
@[instance_reducible]
noncomputable def leftLinearDiscreteExtension :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    ((discreteFunctor hδ : (discreteModules.{v} A).FullSubcategory ⥤ _) ⋙
      ShortComplex.π₂).LeftLinear (Discrete H) :=
  letI := a.restrictScalarsMonoidalLeftAction.{v}
  letI := a.isStableUnderLeftAction_discreteModules.{v} ha
  letI := leftLinearExtension.{v} hb
  letI : ((discreteModules.{v} A).ι ⋙ (functor δ ⋙ ShortComplex.π₂)).LeftLinear (Discrete H) :=
    Functor.LeftLinear.comp _ _
  -- The functor on discrete modules is the lift of the functor on all modules.
  (discreteModules.{v} A).leftLinearLift (C := Discrete H)
    ((discreteModules.{v} A).ι ⋙ (functor δ ⋙ ShortComplex.π₂))
    fun M ↦ (discreteShortComplex hδ M).X₂.property

/-- The lax lineators of `leftLinearDiscreteExtension` are the comparisons `discreteTwistIso`. -/
@[simp]
theorem leftLinearDiscreteExtension_μₗ (c : Discrete H)
    (M : (discreteModules.{v} A).FullSubcategory) :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    letI := leftLinearDiscreteExtension.{v} ha hδ hb
    μₗ ((discreteFunctor hδ : (discreteModules.{v} A).FullSubcategory ⥤ _) ⋙ ShortComplex.π₂) c M =
      (discreteTwistIso ha hδ (hb.conj_apply c.as) M).hom := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  let := a.isStableUnderLeftAction_discreteModules.{v} ha
  let := leftLinearExtension.{v} hb
  ext : 1
  -- `leftLinearDiscreteExtension` is by definition the structure of the lift of
  -- `ι ⋙ functor δ ⋙ π₂` to discrete modules.
  refine (ObjectProperty.lift_μₗ_hom _ ((discreteModules.{v} A).ι ⋙ functor δ ⋙ ShortComplex.π₂)
    (fun M ↦ (discreteShortComplex hδ M).X₂.property) c M).trans ?_
  rw [Functor.LaxLeftLinear.comp_μₗ, ObjectProperty.ι_μₗ, leftLinearExtension_μₗ,
    CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The oplax lineators of `leftLinearDiscreteExtension` are the inverses of the comparisons
`discreteTwistIso`. -/
@[simp]
theorem leftLinearDiscreteExtension_δₗ (c : Discrete H)
    (M : (discreteModules.{v} A).FullSubcategory) :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    letI := leftLinearDiscreteExtension.{v} ha hδ hb
    δₗ ((discreteFunctor hδ : (discreteModules.{v} A).FullSubcategory ⥤ _) ⋙ ShortComplex.π₂) c M =
      (discreteTwistIso ha hδ (hb.conj_apply c.as) M).inv := by
  let := a.restrictScalarsMonoidalLeftAction.{v}
  let := a.isStableUnderLeftAction_discreteModules.{v} ha
  let := leftLinearExtension.{v} hb
  ext : 1
  -- As for `leftLinearDiscreteExtension_μₗ`, the structure is that of a lift.
  refine (ObjectProperty.lift_δₗ_hom _ ((discreteModules.{v} A).ι ⋙ functor δ ⋙ ShortComplex.π₂)
    (fun M ↦ (discreteShortComplex hδ M).X₂.property) c M).trans ?_
  rw [Functor.OplaxLeftLinear.comp_δₗ, ObjectProperty.ι_δₗ, leftLinearExtension_δₗ,
    CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- For continuous `δ` and `δ + ad f`, replacing `δ` by `δ + ad f` and the correction `b h` by
`b h + (a h f - f)` gives an isomorphic equivariant functor `M ↦ E_δ(M)` on discrete modules: the
inner comparison `discreteFunctorInnerIso` for `f` is equivariant. -/
theorem isLeftLinear_discreteFunctorInnerIso_hom (f : A)
    (hδ' : Continuous ((δ + innerDerivation R f : derivationLieAlgebra R A) : Module.End R A)) :
    letI := a.discreteModulesMonoidalLeftAction.{v} ha
    letI := leftLinearDiscreteExtension.{v} ha hδ hb
    letI := leftLinearDiscreteExtension.{v} ha hδ' (hb.add_innerDerivation f)
    NatTrans.IsLeftLinear (Functor.whiskerRight (discreteFunctorInnerIso hδ hδ' rfl).hom
      (ShortComplex.π₂ (C := (discreteModules.{v} A).FullSubcategory))) (Discrete H) := by
  let := a.discreteModulesMonoidalLeftAction.{v} ha
  let := leftLinearDiscreteExtension.{v} ha hδ hb
  let := leftLinearDiscreteExtension.{v} ha hδ' (hb.add_innerDerivation f)
  refine ⟨fun c M ↦ ?_⟩
  have hi (N : (discreteModules.{v} A).FullSubcategory) :
      (Functor.whiskerRight (discreteFunctorInnerIso hδ hδ' rfl).hom ShortComplex.π₂).app N =
        ObjectProperty.homMk (ModuleCat.ofHom (innerEquiv N.obj rfl).toLinearMap) :=
    (congrArg ShortComplex.Hom.τ₂ (discreteFunctorInnerIso_hom_app hδ hδ' rfl N)).trans
      (discreteInnerIso_hom_τ₂ hδ hδ' rfl N)
  rw [leftLinearDiscreteExtension_μₗ, leftLinearDiscreteExtension_μₗ, hi, hi]
  have h := twistIso_hom_comp_functorInnerIso_hom_app_τ₂ (hb.conj_apply c.as) f M.obj
  rw [functorInnerIso_hom_app_τ₂, functorInnerIso_hom_app_τ₂] at h
  exact InducedCategory.hom_ext h

end Discrete

end TauCeti.DerivationExtension
