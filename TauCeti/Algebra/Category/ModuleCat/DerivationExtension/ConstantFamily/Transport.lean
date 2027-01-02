/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Twist
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.ConstantFamily.Basic
public import TauCeti.Algebra.Category.ModuleCat.DerivationExtension.Inner
public import TauCeti.Algebra.Central.TensorProduct

/-!
# The first-order transport between character fibers and the self-extensions `E_D(N)`

Let `D` be a continuous derivation of a topological `k`-algebra `Λ` with center `Z`, let `s : S ⟶ R`
be a section of a first-order thickening of commutative `k`-algebras with parameter `e`, and let
`χ : Z → S` be a character. A discrete module `N` over `S ⊗[k] Λ` with central character `χ` gives
the constant family `R ⊗[S] N`, with central character `ψ = s ∘ χ`. Restriction along the
automorphism `1 + e D` of `R ⊗[k] Λ` is an equivalence from the modules with character `ψ` to those
with character `ψ' = ψ + e (ψ ∘ D)`
(`TauCeti.derivationLieAlgebra.firstOrderTransport`).

If every element of `R` killed by `e` is a multiple of `e`, as for the dual numbers of `S`, then the
transport of the constant family is, as a module over `S ⊗[k] Λ`, the self-extension `E_D(N)` of `N`
by `N`. The isomorphism is `(u, v) ↦ e ⊗ u + 1 ⊗ v`, and it is natural in `N`. It is the restriction
to the character fibers of `CommAlgCat.extensionIsoConstantFamilyRestriction`. This file compares
three structures on its two sides.

* **Inner derivations.** Replacing `D` by `D + ad z` is `(u, v) ↦ (u + z • v, v)` on the
  self-extensions and multiplication by `1 + e ⊗ z` on the transports. If `z` is central, the
  derivation does not change, but the comparison is the automorphism `(u, v) ↦ (u + χ z • v, v)`,
  which is multiplication by the scalar `1 + e ψ z` on the transport.
* **Isomorphisms of transports.** An isomorphism between the transports along `D` and `D'` gives
  a natural isomorphism `E_D(N) ≅ E_D'(N)`. If the first is multiplication by `1 + e ⊗ z`, the
  second is `(u, v) ↦ (u + z • v, v)`.
* **Twists.** Let a monoid `H` act on `S ⊗[k] Λ` and on `R ⊗[k] Λ`, compatibly and fixing the
  coefficients and the center. An inner correction of `D` makes the self-extension and the transport
  equivariant functors of `N`, and the isomorphism between them is equivariant.

## Main definitions

* `CommAlgCat.extensionIsoFirstOrderTransport`: the isomorphism of `E_D(N)` with the transport of
  the constant family of `N`.
* `CommAlgCat.extensionIsoOfFirstOrderTransportIso`: the isomorphism of self-extensions given by an
  isomorphism of transports.

## Main results

* `CommAlgCat.functorInnerIso_trans_extensionIsoFirstOrderTransport` and
  `CommAlgCat.extensionIsoFirstOrderTransport_hom_app_hom_centralInnerHom`: inner derivations
  and central elements.
* `CommAlgCat.extensionIsoOfFirstOrderTransportIso_hom_app` and
  `CommAlgCat.extensionIsoOfFirstOrderTransportIso_hom_app_hom_apply_of_smul`: the components of the
  isomorphism of self-extensions, and their values when the isomorphism of transports is
  multiplication by `1 + e ⊗ z`.
* `CommAlgCat.extensionIsoOfFirstOrderTransportIso_refl`,
  `CommAlgCat.extensionIsoOfFirstOrderTransportIso_symm` and
  `CommAlgCat.extensionIsoOfFirstOrderTransportIso_trans`: identities, inverses and composites of
  isomorphisms of transports.
* `CommAlgCat.isLeftLinear_extensionIsoFirstOrderTransport_hom`: the isomorphism with the transport
  is equivariant.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4, for the
  derivations of the completed enveloping algebra at the critical level.
* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §1.3 and §10.1, for the twisting action and the
  categories of modules with a fixed central character.
-/

public section

universe w v u

open CategoryTheory TauCeti MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear
open TauCeti.derivationLieAlgebra (IsInnerCorrection)
open scoped TensorProduct ModuleCat.Algebra

namespace CommAlgCat

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] {R S : CommAlgCat.{u} k}
  {f : R ⟶ S} {e : R} (h : IsFirstOrderThickening f e) {s : S ⟶ R} (hs : s ≫ f = 𝟙 S)
  (D : derivationLieAlgebra k Λ)

variable [TopologicalSpace Λ] (hD : Continuous (D : Module.End k Λ))
  {χ : Subalgebra.center k Λ →ₐ[k] S} {ψ ψ' : Subalgebra.center k Λ →ₐ[k] R}
  (hψ : s.hom.comp χ = ψ)
  (hψ' : (derivationLieAlgebra.restrictCenter k Λ D).firstOrderCharacter e h.mul_self ψ = ψ')

/-- **The self-extension underlying first-order transport.** Let `N` be a discrete module with
central character `χ`. Its constant family has the character `ψ = s ∘ χ`, and the transport of this
family along `D` has the character `ψ' = ψ + e (ψ ∘ D)`. As a module over `S ⊗[k] Λ`, the transport
is isomorphic to `E_D(N)`, naturally in `N`, by `(u, v) ↦ e ⊗ u + 1 ⊗ v`. -/
noncomputable def extensionIsoFirstOrderTransport (he : ∀ r : R, e * r = 0 → e ∣ r) :
    (relativeDiscreteCentralCharacterModules.{u} χ).ι ⋙
        DerivationExtension.functor (derivationLieAlgebra.baseChange S D) ⋙ ShortComplex.π₂ ≅
      relativeDiscreteCentralCharacterBaseChange s hψ ⋙
        (derivationLieAlgebra.firstOrderTransport e h.mul_self hD hψ').functor ⋙
          (relativeDiscreteCentralCharacterModules.{u} ψ').ι ⋙
            ModuleCat.restrictScalars
              (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ)).toRingHom :=
  -- The modules and maps underlying base change and transport between the fibers are those of
  -- `moduleCatBaseChange` and `firstOrderRestriction`, by definition.
  Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules.{u} χ).ι
    (extensionIsoConstantFamilyRestriction h hs D he)

/-- The isomorphism with the transport is, at each module, the natural map
`CommAlgCat.extensionToConstantFamilyRestriction`. -/
theorem extensionIsoFirstOrderTransport_hom_app (he : ∀ r : R, e * r = 0 → e ∣ r)
    (N : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    (extensionIsoFirstOrderTransport h hs D hD hψ hψ' he).hom.app N =
      (extensionToConstantFamilyRestriction h.mul_self D s).app N.obj :=
  -- By definition, the component at `N` is that of `extensionIsoConstantFamilyRestriction` at
  -- `N.obj`.
  congrArg (NatTrans.app · N.obj) (extensionIsoConstantFamilyRestriction_hom h hs D he)

/-- On elements, the isomorphism with the transport is `(u, v) ↦ e ⊗ u + 1 ⊗ v`. -/
-- `simp↓` for the same reason as in `extensionToConstantFamilyRestriction_app_hom_apply`.
@[simp↓]
theorem extensionIsoFirstOrderTransport_hom_app_hom_apply (he : ∀ r : R, e * r = 0 → e ∣ r)
    (N : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory)
    (x : DerivationExtension (derivationLieAlgebra.baseChange S D) N.obj) :
    ((extensionIsoFirstOrderTransport h hs D hD hψ hψ' he).hom.app N).hom x =
      toConstantFamilyRestriction h.mul_self D s
        (extensionToConstantFamily h.mul_self D s N.obj x) :=
  -- By definition, the component at `N` is that of `extensionIsoConstantFamilyRestriction` at
  -- `N.obj`.
  extensionIsoConstantFamilyRestriction_hom_app_hom_apply h hs D he N.obj x

/-- The inverse of the isomorphism with the transport sends `(s a + e s b) ⊗ n` to
`(b • n, a • n)`.

Not a simp lemma, for the same reason as
`extensionIsoConstantFamilyRestriction_inv_app_hom_tmul`. -/
theorem extensionIsoFirstOrderTransport_inv_app_hom_tmul (he : ∀ r : R, e * r = 0 → e ∣ r)
    (N : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) (a b : S) (n : N.obj) :
    ((extensionIsoFirstOrderTransport h hs D hD hψ hψ' he).inv.app N).hom
        (toConstantFamilyRestriction h.mul_self D s
          (moduleCatBaseChangeTmul Λ s (s.hom a + e * s.hom b) n)) =
      (⟨b • n, a • n⟩ : DerivationExtension (derivationLieAlgebra.baseChange S D) N.obj) :=
  -- By definition, as in `extensionIsoFirstOrderTransport_hom_app_hom_apply`.
  extensionIsoConstantFamilyRestriction_inv_app_hom_tmul h hs D he N.obj a b n

section Inner

variable {D} {D' : derivationLieAlgebra k Λ} (hD' : Continuous (D' : Module.End k Λ))

/-- **Inner changes of the derivation.** If `D' = D + ad z`, the comparisons of `E_D(N)` and
`E_D'(N)` with the transports along `D` and `D'` identify the map `(u, v) ↦ (u + z • v, v)` with
multiplication by `1 + e ⊗ z`. -/
theorem functorInnerIso_trans_extensionIsoFirstOrderTransport
    (he : ∀ r : R, e * r = 0 → e ∣ r) (z : Λ) (hz : D' = D + innerDerivation k z) :
    Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModules.{u} χ).ι
        (Functor.isoWhiskerRight (DerivationExtension.functorInnerIso
          (derivationLieAlgebra.baseChange_eq_add_innerDerivation S hz)) ShortComplex.π₂) ≪≫
        extensionIsoFirstOrderTransport h hs D' hD' hψ
          (by rw [hz, derivationLieAlgebra.restrictCenter_add_innerDerivation, hψ']) he =
      extensionIsoFirstOrderTransport h hs D hD hψ hψ' he ≪≫
        Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterBaseChange s hψ)
          (Functor.isoWhiskerRight
            (derivationLieAlgebra.firstOrderTransportInnerIso e h.mul_self hD hD' hψ' z hz)
            ((relativeDiscreteCentralCharacterModules.{u} ψ').ι ⋙ ModuleCat.restrictScalars
              (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ)).toRingHom)) := by
  ext N : 3
  have h₁ := NatTrans.congr_app
    (whiskerRight_functorInnerIso_hom_comp_extensionToConstantFamilyRestriction h.mul_self D s hz)
    N.obj
  simp only [Iso.trans_hom, NatTrans.comp_app, extensionIsoFirstOrderTransport_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.comp_map, ObjectProperty.ι_map,
    derivationLieAlgebra.firstOrderTransportInnerIso_hom_app_hom]
  -- The modules underlying base change and transport are by definition those of all modules.
  exact h₁

/-- **Central comparisons.** For `z` in the center of `Λ`, the derivation `D + ad z` is `D`, and the
inner comparison `TauCeti.DerivationExtension.centralInnerHom` for `z` is an automorphism of
`E_D(N)` which need not be the identity. If `N` has central character `χ`, it is
`(u, v) ↦ (u + χ z • v, v)`, and on the transport of the constant family it is multiplication by the
scalar `1 + e ψ z` of `R`. -/
theorem extensionIsoFirstOrderTransport_hom_app_hom_centralInnerHom
    (he : ∀ r : R, e * r = 0 → e ∣ r)
    (N : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory)
    (z : Subalgebra.center k Λ)
    (x : DerivationExtension (derivationLieAlgebra.baseChange S D) N.obj) :
    ((extensionIsoFirstOrderTransport h hs D hD hψ hψ' he).hom.app N).hom
        (DerivationExtension.centralInnerHom N.obj (derivationLieAlgebra.baseChange S D)
          (.ofAdd ⟨(1 : S) ⊗ₜ[k] (z : Λ),
            Algebra.TensorProduct.tmul_mem_center (one_mem _) z.property⟩) x) =
      toConstantFamilyRestriction h.mul_self D s
        ((1 + e * ψ z) • extensionToConstantFamily h.mul_self D s N.obj x) := by
  have hN := (relativeCentralCharacterModules_iff χ N.obj).1
    ((relativeDiscreteCentralCharacterModules_iff χ N.obj).1 N.property).2 z x.snd
  refine (extensionIsoFirstOrderTransport_hom_app_hom_apply h hs D hD hψ hψ' he N _).trans
    (congrArg _ ?_)
  rw [← hψ, AlgHom.comp_apply, ← extensionToConstantFamily_mk_add_coeff_smul h.mul_self D s D]
  congr 1
  ext <;> simp [hN]

/-- **An isomorphism of transports gives an isomorphism of self-extensions.** An isomorphism between
the transports along `D` and `D'` gives an isomorphism of the modules `E_D(N)` and `E_D'(N)`,
natural in the discrete modules `N` with central character `χ`. -/
noncomputable def extensionIsoOfFirstOrderTransportIso (he : ∀ r : R, e * r = 0 → e ∣ r)
    (hψD' : (derivationLieAlgebra.restrictCenter k Λ D').firstOrderCharacter e h.mul_self ψ = ψ')
    (i : (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD hψ').functor ≅
      (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD' hψD').functor) :
    (relativeDiscreteCentralCharacterModules.{u} χ).ι ⋙
        DerivationExtension.functor (derivationLieAlgebra.baseChange S D) ⋙ ShortComplex.π₂ ≅
      (relativeDiscreteCentralCharacterModules.{u} χ).ι ⋙
        DerivationExtension.functor (derivationLieAlgebra.baseChange S D') ⋙ ShortComplex.π₂ :=
  extensionIsoFirstOrderTransport h hs D hD hψ hψ' he ≪≫
    Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterBaseChange s hψ)
      (Functor.isoWhiskerRight i ((relativeDiscreteCentralCharacterModules.{u} ψ').ι ⋙
        ModuleCat.restrictScalars
          (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ)).toRingHom)) ≪≫
    (extensionIsoFirstOrderTransport h hs D' hD' hψ hψD' he).symm

/-- The inverse isomorphism of self-extensions is given by the inverse isomorphism of transports. -/
-- Not a simp lemma, unlike the laws for identities and composites below, as for Mathlib's
-- `Functor.isoWhiskerLeft_symm`, `Functor.isoWhiskerLeft_refl` and `Functor.isoWhiskerLeft_trans`.
theorem extensionIsoOfFirstOrderTransportIso_symm (he : ∀ r : R, e * r = 0 → e ∣ r)
    (hψD' : (derivationLieAlgebra.restrictCenter k Λ D').firstOrderCharacter e h.mul_self ψ = ψ')
    (i : (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD hψ').functor ≅
      (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD' hψD').functor) :
    (extensionIsoOfFirstOrderTransportIso h hs hD hψ hψ' hD' he hψD' i).symm =
      extensionIsoOfFirstOrderTransportIso h hs hD' hψ hψD' hD he hψ' i.symm := by
  simp only [extensionIsoOfFirstOrderTransportIso, Iso.trans_symm, Iso.symm_symm_eq,
    Iso.trans_assoc, Functor.isoWhiskerLeft_symm, Functor.isoWhiskerRight_symm]

/-- The identity of the transport along `D` gives the identity of `E_D(N)`. -/
@[simp]
theorem extensionIsoOfFirstOrderTransportIso_refl (he : ∀ r : R, e * r = 0 → e ∣ r) :
    extensionIsoOfFirstOrderTransportIso h hs hD hψ hψ' hD he hψ' (Iso.refl _) = Iso.refl _ := by
  simp only [extensionIsoOfFirstOrderTransportIso, Functor.isoWhiskerRight_refl,
    Functor.isoWhiskerLeft_refl, Iso.refl_trans, Iso.self_symm_id]

/-- A composite of isomorphisms of transports gives the composite of the isomorphisms of
self-extensions. -/
@[simp]
theorem extensionIsoOfFirstOrderTransportIso_trans {D'' : derivationLieAlgebra k Λ}
    (hD'' : Continuous (D'' : Module.End k Λ)) (he : ∀ r : R, e * r = 0 → e ∣ r)
    (hψD' : (derivationLieAlgebra.restrictCenter k Λ D').firstOrderCharacter e h.mul_self ψ = ψ')
    (hψD'' : (derivationLieAlgebra.restrictCenter k Λ D'').firstOrderCharacter e h.mul_self ψ = ψ')
    (i : (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD hψ').functor ≅
      (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD' hψD').functor)
    (j : (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD' hψD').functor ≅
      (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD'' hψD'').functor) :
    extensionIsoOfFirstOrderTransportIso h hs hD hψ hψ' hD'' he hψD'' (i ≪≫ j) =
      extensionIsoOfFirstOrderTransportIso h hs hD hψ hψ' hD' he hψD' i ≪≫
        extensionIsoOfFirstOrderTransportIso h hs hD' hψ hψD' hD'' he hψD'' j := by
  simp only [extensionIsoOfFirstOrderTransportIso, Functor.isoWhiskerRight_trans,
    Functor.isoWhiskerLeft_trans, Iso.trans_assoc, Iso.symm_self_id_assoc]

/-- The isomorphism of self-extensions given by an isomorphism `i` of transports is, at each module,
the comparison of `E_D(N)` with the transport along `D`, then `i` at the constant family of `N`,
then the inverse of the comparison for `D'`. -/
theorem extensionIsoOfFirstOrderTransportIso_hom_app (he : ∀ r : R, e * r = 0 → e ∣ r)
    (hψD' : (derivationLieAlgebra.restrictCenter k Λ D').firstOrderCharacter e h.mul_self ψ = ψ')
    (i : (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD hψ').functor ≅
      (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD' hψD').functor)
    (N : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    (extensionIsoOfFirstOrderTransportIso h hs hD hψ hψ' hD' he hψD' i).hom.app N =
      (extensionIsoFirstOrderTransport h hs D hD hψ hψ' he).hom.app N ≫
        (ModuleCat.restrictScalars (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ)).toRingHom).map
          (i.hom.app ((relativeDiscreteCentralCharacterBaseChange s hψ).obj N)).hom ≫
        (extensionIsoFirstOrderTransport h hs D' hD' hψ hψD' he).inv.app N := by
  simp only [extensionIsoOfFirstOrderTransportIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.comp_map, ObjectProperty.ι_map, Iso.symm_hom]

/-- The inverse of the isomorphism of self-extensions is, at each module, the comparison for `D'`,
then the inverse of `i` at the constant family, then the inverse of the comparison for `D`. -/
theorem extensionIsoOfFirstOrderTransportIso_inv_app (he : ∀ r : R, e * r = 0 → e ∣ r)
    (hψD' : (derivationLieAlgebra.restrictCenter k Λ D').firstOrderCharacter e h.mul_self ψ = ψ')
    (i : (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD hψ').functor ≅
      (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD' hψD').functor)
    (N : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    (extensionIsoOfFirstOrderTransportIso h hs hD hψ hψ' hD' he hψD' i).inv.app N =
      (extensionIsoFirstOrderTransport h hs D' hD' hψ hψD' he).hom.app N ≫
        (ModuleCat.restrictScalars (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ)).toRingHom).map
          (i.inv.app ((relativeDiscreteCentralCharacterBaseChange s hψ).obj N)).hom ≫
        (extensionIsoFirstOrderTransport h hs D hD hψ hψ' he).inv.app N := by
  rw [← Iso.symm_hom, extensionIsoOfFirstOrderTransportIso_symm,
    extensionIsoOfFirstOrderTransportIso_hom_app, Iso.symm_hom]

/-- If the isomorphism `i` of transports is multiplication by `1 + e ⊗ z`, as is
`TauCeti.derivationLieAlgebra.firstOrderTransportInnerIso` for `D' = D + ad z`, the isomorphism of
self-extensions is `(u, v) ↦ (u + z • v, v)`. -/
theorem extensionIsoOfFirstOrderTransportIso_hom_app_hom_apply_of_smul
    (he : ∀ r : R, e * r = 0 → e ∣ r)
    (hψD' : (derivationLieAlgebra.restrictCenter k Λ D').firstOrderCharacter e h.mul_self ψ = ψ')
    (i : (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD hψ').functor ≅
      (derivationLieAlgebra.firstOrderTransport.{u} e h.mul_self hD' hψD').functor) (z : Λ)
    (hi : ∀ (M : (relativeDiscreteCentralCharacterModules.{u} ψ).FullSubcategory) (m : M.obj),
      (i.hom.app M).hom.hom m = (1 + e ⊗ₜ[k] z : R ⊗[k] Λ) • m)
    (N : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory)
    (x : DerivationExtension (derivationLieAlgebra.baseChange S D) N.obj) :
    ((extensionIsoOfFirstOrderTransportIso h hs hD hψ hψ' hD' he hψD' i).hom.app N).hom x =
      (⟨x.fst + ((1 : S) ⊗ₜ[k] z) • x.snd, x.snd⟩ :
        DerivationExtension (derivationLieAlgebra.baseChange S D') N.obj) := by
  let j := extensionIsoFirstOrderTransport h hs D' hD' hψ hψD' he
  let y : DerivationExtension (derivationLieAlgebra.baseChange S D') N.obj :=
    ⟨x.fst + ((1 : S) ⊗ₜ[k] z) • x.snd, x.snd⟩
  have hj : (j.inv.app N).hom ((j.hom.app N).hom y) = y :=
    ConcreteCategory.congr_hom (j.hom_inv_id_app N) y
  have hx := extensionIsoFirstOrderTransport_hom_app_hom_apply h hs D hD hψ hψ' he N x
  have hy := extensionIsoFirstOrderTransport_hom_app_hom_apply h hs D' hD' hψ hψD' he N y
  have hm := restrictScalars_map_hom_toConstantFamilyRestriction (he := h.mul_self) (D := D)
    (D' := D') (s := s) (N := N.obj)
    (i.hom.app ((relativeDiscreteCentralCharacterBaseChange s hψ).obj N)).hom
    ((hi _ (extensionToConstantFamily h.mul_self D s N.obj x)).trans
      (extensionToConstantFamily_mk_add_one_tmul_smul h.mul_self D s D' z x).symm)
  rw [extensionIsoOfFirstOrderTransportIso_hom_app]
  -- The three factors of the isomorphism are evaluated one after the other.
  exact (congrArg (j.inv.app N).hom ((congrArg _ hx).trans (hm.trans hy.symm))).trans hj

end Inner

section Equivariance

variable {D} {H : Type*} [Monoid H] {aS : H →* RingAut (S ⊗[k] Λ)} {aR : H →* RingAut (R ⊗[k] Λ)}
  (haS : ∀ g, IsCoefficientwiseContinuous fun l ↦ (aS g).symm ((1 : S) ⊗ₜ[k] l))
  (hS : ∀ g r, aS g (algebraMap S (S ⊗[k] Λ) r) = algebraMap S (S ⊗[k] Λ) r)
  (hzS : ∀ g (z : Subalgebra.center k Λ), aS g ((1 : S) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))
  (hR : ∀ g r, aR g (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hsa : ∀ g x, Algebra.TensorProduct.map s.hom (AlgHom.id k Λ) (aS g x) =
    aR g (Algebra.TensorProduct.map s.hom (AlgHom.id k Λ) x))
  {b : H → S ⊗[k] Λ} (hb : IsInnerCorrection aS (derivationLieAlgebra.baseChange S D) b)

/-- **The comparison with the transport is equivariant.** Let `b` be an inner correction of `D`. It
makes the self-extension `E_D(N)` and the transport along `D` equivariant functors of `N`, for the
twists of modules by `H`. The isomorphism `(u, v) ↦ e ⊗ u + 1 ⊗ v` from `E_D(N)` to the transport of
the constant family of `N` commutes with the lineators of the two functors. -/
theorem isLeftLinear_extensionIsoFirstOrderTransport_hom (he : ∀ r : R, e * r = 0 → e ∣ r) :
    haveI haR g := isCoefficientwiseContinuous_symm_of_semiconj (hsa g) (haS g)
    haveI hzR g (z : Subalgebra.center k Λ) := apply_one_tmul_of_semiconj hsa (hzS g z)
    letI := aS.restrictScalarsMonoidalLeftAction.{u}
    letI := aR.restrictScalarsMonoidalLeftAction.{u}
    letI := aS.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} χ haS hS hzS
    letI := aR.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} ψ haR hR hzR
    letI := aR.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} ψ' haR hR hzR
    letI := DerivationExtension.leftLinearExtension.{u} hb
    letI := relativeDiscreteCentralCharacterBaseChangeLeftLinear haS hS hzS hR hsa hψ
    letI := derivationLieAlgebra.leftLinearFirstOrderTransport.{u} haR hR hzR h.mul_self hD
      (hb.map_baseChange s.hom hR hsa) hψ'
    letI := (Algebra.TensorProduct.map s.hom
      (AlgHom.id k Λ)).toRingHom.leftLinearRestrictScalars.{u} hsa
    NatTrans.IsLeftLinear (extensionIsoFirstOrderTransport h hs D hD hψ hψ' he).hom
      (Discrete H) := by
  let := aS.restrictScalarsMonoidalLeftAction.{u}
  let := aR.restrictScalarsMonoidalLeftAction.{u}
  have haR g := isCoefficientwiseContinuous_symm_of_semiconj (hsa g) (haS g)
  have hzR g (z : Subalgebra.center k Λ) := apply_one_tmul_of_semiconj hsa (hzS g z)
  let := aS.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} χ haS hS hzS
  let := aR.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} ψ haR hR hzR
  let := aR.relativeDiscreteCentralCharacterMonoidalLeftAction.{u} ψ' haR hR hzR
  let := DerivationExtension.leftLinearExtension.{u} hb
  let := relativeDiscreteCentralCharacterBaseChangeLeftLinear haS hS hzS hR hsa hψ
  let := derivationLieAlgebra.leftLinearFirstOrderTransport.{u} haR hR hzR h.mul_self hD
      (hb.map_baseChange s.hom hR hsa) hψ'
  let := (Algebra.TensorProduct.map s.hom
      (AlgHom.id k Λ)).toRingHom.leftLinearRestrictScalars.{u} hsa
  let := constantFamilyRestrictionLeftLinear h.mul_self hS hR hsa hb
  have key := isLeftLinear_extensionToConstantFamilyRestriction h.mul_self hS hR hsa hb
  refine ⟨fun c N ↦ ?_⟩
  have h₁ := key.μₗ_comp_app c N.obj
  rw [constantFamilyRestrictionLeftLinear_μₗ] at h₁
  have hA := relativeDiscreteCentralCharacterBaseChangeLeftLinear_μₗ_hom haS hS hzS hR hsa hψ c N
  have hT := derivationLieAlgebra.leftLinearFirstOrderTransport_μₗ_hom.{u} haR hR hzR h.mul_self hD
    (hb.map_baseChange s.hom hR hsa) hψ' c
    ((relativeDiscreteCentralCharacterBaseChange s hψ).obj N)
  -- The inclusion of the character fiber is strictly equivariant.
  have hF : μₗ ((relativeDiscreteCentralCharacterModules.{u} χ).ι ⋙
      DerivationExtension.functor (derivationLieAlgebra.baseChange S D) ⋙ ShortComplex.π₂) c N =
        μₗ (DerivationExtension.functor (derivationLieAlgebra.baseChange S D) ⋙ ShortComplex.π₂) c
          N.obj := by
    simp only [Functor.LaxLeftLinear.comp_μₗ, ObjectProperty.ι_μₗ, CategoryTheory.Functor.map_id,
      Category.comp_id, ObjectProperty.ι_obj]
  rw [extensionIsoFirstOrderTransport_hom_app, extensionIsoFirstOrderTransport_hom_app, hF]
  simp only [Functor.LaxLeftLinear.comp_μₗ, ObjectProperty.ι_μₗ] at h₁ ⊢
  simp only [Functor.comp_map, ObjectProperty.ι_map]
  rw [hT, derivationLieAlgebra.firstOrderTransport_functor_map_hom, hA]
  -- The modules and maps in the character fibers are by definition those of all modules.
  exact h₁

end Equivariance

end CommAlgCat
