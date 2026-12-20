/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.Basic
public import TauCeti.RingTheory.Isocrystal.Equiv


/-!
# Finite isocrystals and Mathlib's `WittVector.Isocrystal`

Let `k` be a perfect integral domain of characteristic `p` and `K(p, k)` the fraction ring of
its Witt vectors. Let `σ` be an automorphism of `K(p, k)` over a coefficient ring `E` whose
underlying ring homomorphism is the Witt vector Frobenius `φ(p, k)`. A finite-dimensional
`WittVector.Isocrystal` is a finite isocrystal over `(K(p, k), σ)`, and the morphisms and the
isomorphisms of the two notions agree.

## Main definitions

* `TauCeti.FiniteIsocrystal.toWitt` forgets finiteness and retains the Frobenius.

* `TauCeti.FiniteIsocrystal.ofWitt`: a finite-dimensional `WittVector.Isocrystal` as a finite
  isocrystal over `(K(p, k), σ)`.
* `TauCeti.FiniteIsocrystal.ofWittHom`, `TauCeti.FiniteIsocrystal.toWittHom`: the two
  directions between `WittVector.IsocrystalHom` and morphisms of finite isocrystals.
* `TauCeti.FiniteIsocrystal.ofWittIso`, `TauCeti.FiniteIsocrystal.toWittEquiv`: the two
  directions between `WittVector.IsocrystalEquiv` and isomorphisms of finite isocrystals.

## Main results

* `TauCeti.FiniteIsocrystal.toWittHomOfFinite_bijective` and
  `TauCeti.FiniteIsocrystal.isoEquivWittEquiv` compare arbitrary finite objects.

* `TauCeti.FiniteIsocrystal.ofWittHom_bijective`: `ofWittHom` is a bijection, so the
  comparison is fully faithful.
* `TauCeti.FiniteIsocrystal.nonempty_equiv_iff_nonempty_iso`: two Witt isocrystals are
  isomorphic as `WittVector.Isocrystal`s iff they are isomorphic as finite isocrystals.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, Definition 8.2.5.
-/

public section

open CategoryTheory
open scoped Isocrystal

universe u

namespace TauCeti.FiniteIsocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p] {E : Type*} [CommRing E] [Algebra E K(p, k)]
  (σ : K(p, k) ≃ₐ[E] K(p, k)) (hσ : (σ : K(p, k) →+* K(p, k)) = φ(p, k))
  {V V' : Type u} [AddCommGroup V] [WittVector.Isocrystal p k V] [Module.Finite K(p, k) V]
  [AddCommGroup V'] [WittVector.Isocrystal p k V'] [Module.Finite K(p, k) V']

/-- The Witt isocrystal structure on the underlying space of a finite isocrystal. -/
noncomputable abbrev toWitt (D : FiniteIsocrystal.{u} σ) : WittVector.Isocrystal p k D where
  frob := LinearEquiv.ofBijective
    { toFun := D.frobenius
      map_add' := map_add D.frobenius
      map_smul' := fun c x => by rw [map_smulₛₗ, ← hσ] }
    D.frobenius_bijective

/-- The Frobenius of the forgotten Witt isocrystal is the original Frobenius. -/
@[simp]
theorem toWitt_frobenius (D : FiniteIsocrystal.{u} σ) (x : D) :
    letI := toWitt σ hσ D
    Φ(p, k) x = D.frobenius x := (rfl)

variable (V) in
/-- A finite-dimensional `WittVector.Isocrystal` is a finite isocrystal over `(K(p, k), σ)` when
`σ` has underlying ring homomorphism `φ(p, k)`. -/
noncomputable abbrev ofWitt : FiniteIsocrystal.{u} σ :=
  of σ V
    { toFun := WittVector.Isocrystal.frobenius p k (V := V)
      map_add' := map_add (WittVector.Isocrystal.frobenius p k (V := V))
      map_smul' := fun c x => by
        rw [RingHom.congr_fun hσ c]
        exact map_smulₛₗ (WittVector.Isocrystal.frobenius p k (V := V)) c x }
    (WittVector.Isocrystal.frobenius p k (V := V)).bijective

/-- The Frobenius of `ofWitt σ hσ V` is the Frobenius `Φ(p, k)` of `V`. -/
@[simp]
theorem ofWitt_frobenius (x : V) :
    (ofWitt σ hσ V).frobenius x = Φ(p, k) x := (rfl)

variable (V) in
/-- Restoring finiteness and forgetting it preserves the entire Witt isocrystal structure. -/
@[simp]
theorem toWitt_ofWitt :
    toWitt σ hσ (ofWitt σ hσ V) = (inferInstance : WittVector.Isocrystal p k V) := by
  change WittVector.Isocrystal.mk (toWitt σ hσ (ofWitt σ hσ V)).frob =
     WittVector.Isocrystal.mk
    (WittVector.Isocrystal.frobenius p k (V := V))
  congr 1
  ext
  rfl

/-- A morphism of finite isocrystals induces a morphism of their underlying Witt isocrystals. -/
def toWittHomOfFinite {D D' : FiniteIsocrystal.{u} σ} (f : D ⟶ D') :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    D →ᶠⁱ[p, k] D' := by
  letI := toWitt σ hσ D
  letI := toWitt σ hσ D'
  exact ⟨f.hom, fun x => (f.hom_frobenius x).symm⟩

/-- Forgetting finiteness and restoring it recovers the original finite isocrystal. -/
noncomputable def ofWittToWittIso (D : FiniteIsocrystal.{u} σ) :
    letI := toWitt σ hσ D
    letI : Module.Finite K(p, k) D := D.finite
    ofWitt σ hσ D ≅ D := by
  letI := toWitt σ hσ D
  letI : Module.Finite K(p, k) D := D.finite
  exact isoMk (LinearEquiv.refl _ _) (fun _ => rfl)

/-- A morphism of `WittVector.Isocrystal`s is a morphism of the associated finite isocrystals. -/
noncomputable def ofWittHom (f : V →ᶠⁱ[p, k] V') : ofWitt σ hσ V ⟶ ofWitt σ hσ V' :=
  ofHom f.toLinearMap fun x => (f.frob_equivariant x).symm

/-- A morphism of the finite isocrystals associated to `WittVector.Isocrystal`s is a morphism of
`WittVector.Isocrystal`s. -/
def toWittHom (g : ofWitt σ hσ V ⟶ ofWitt σ hσ V') : V →ᶠⁱ[p, k] V' where
  toLinearMap := g.hom
  frob_equivariant x := (g.hom_frobenius x).symm

@[simp]
theorem hom_ofWittHom (f : V →ᶠⁱ[p, k] V') : (ofWittHom σ hσ f).hom = f.toLinearMap := by
  simp [ofWittHom]

@[simp]
theorem toLinearMap_toWittHom (g : ofWitt σ hσ V ⟶ ofWitt σ hσ V') :
    (toWittHom σ hσ g).toLinearMap = g.hom := (rfl)

@[simp]
theorem toWittHom_ofWittHom (f : V →ᶠⁱ[p, k] V') :
    toWittHom σ hσ (ofWittHom σ hσ f) = f := (rfl)

@[simp]
theorem ofWittHom_toWittHom (g : ofWitt σ hσ V ⟶ ofWitt σ hσ V') :
    ofWittHom σ hσ (toWittHom σ hσ g) = g := (rfl)

/-- The comparison from `WittVector.IsocrystalHom` to morphisms of finite isocrystals is a
bijection. -/
theorem ofWittHom_bijective :
    Function.Bijective (ofWittHom σ hσ (V := V) (V' := V')) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨toWittHom σ hσ, toWittHom_ofWittHom σ hσ, ofWittHom_toWittHom σ hσ⟩

/-- An isomorphism of `WittVector.Isocrystal`s is an isomorphism of the associated finite
isocrystals. -/
noncomputable def ofWittIso (e : V ≃ᶠⁱ[p, k] V') : ofWitt σ hσ V ≅ ofWitt σ hσ V' :=
  isoMk e.toLinearEquiv fun x => (e.frob_equivariant x).symm

/-- An isomorphism of the finite isocrystals associated to `WittVector.Isocrystal`s is an
isomorphism of `WittVector.Isocrystal`s. -/
noncomputable def toWittEquiv (i : ofWitt σ hσ V ≅ ofWitt σ hσ V') : V ≃ᶠⁱ[p, k] V' where
  toLinearEquiv := ((forget₂ (FiniteIsocrystal σ) (ModuleCat K(p, k))).mapIso i).toLinearEquiv
  frob_equivariant x := (i.hom.hom_frobenius x).symm

@[simp]
theorem hom_hom_ofWittIso (e : V ≃ᶠⁱ[p, k] V') :
    (ofWittIso σ hσ e).hom.hom = e.toLinearEquiv.toLinearMap := by
  simp [ofWittIso]

@[simp]
theorem hom_inv_ofWittIso (e : V ≃ᶠⁱ[p, k] V') :
    (ofWittIso σ hσ e).inv.hom = e.toLinearEquiv.symm.toLinearMap := by
  simp [ofWittIso]

@[simp]
theorem toLinearEquiv_toWittEquiv_apply (i : ofWitt σ hσ V ≅ ofWitt σ hσ V') (x : V) :
    (toWittEquiv σ hσ i).toLinearEquiv x = i.hom.hom x := by
  rfl

@[simp]
theorem toLinearEquiv_symm_toWittEquiv_apply (i : ofWitt σ hσ V ≅ ofWitt σ hσ V') (y : V') :
    (toWittEquiv σ hσ i).toLinearEquiv.symm y = i.inv.hom y := (rfl)

@[simp]
theorem toWittEquiv_ofWittIso (e : V ≃ᶠⁱ[p, k] V') :
    toWittEquiv σ hσ (ofWittIso σ hσ e) = e := by
  apply WittVector.IsocrystalEquiv.ext
  intro x
  simp [ofWittIso]

@[simp]
theorem ofWittIso_toWittEquiv (i : ofWitt σ hσ V ≅ ofWitt σ hσ V') :
    ofWittIso σ hσ (toWittEquiv σ hσ i) = i :=
  Iso.ext (hom_ext (LinearMap.ext fun x => by simp [ofWittIso]))

/-- Two finite-dimensional `WittVector.Isocrystal`s are isomorphic as `WittVector.Isocrystal`s
iff the associated finite isocrystals are isomorphic. -/
theorem nonempty_equiv_iff_nonempty_iso :
    Nonempty (V ≃ᶠⁱ[p, k] V') ↔ Nonempty (ofWitt σ hσ V ≅ ofWitt σ hσ V') :=
  ⟨fun ⟨e⟩ => ⟨ofWittIso σ hσ e⟩, fun ⟨i⟩ => ⟨toWittEquiv σ hσ i⟩⟩

@[simp]
theorem toLinearMap_toWittHomOfFinite {D D' : FiniteIsocrystal.{u} σ} (f : D ⟶ D') :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    (toWittHomOfFinite σ hσ f).toLinearMap = f.hom := (rfl)

@[simp]
theorem hom_hom_ofWittToWittIso (D : FiniteIsocrystal.{u} σ) :
    letI := toWitt σ hσ D
    letI : Module.Finite K(p, k) D := D.finite
    (ofWittToWittIso σ hσ D).hom.hom = LinearMap.id := by
  let := toWitt σ hσ D
  let : Module.Finite K(p, k) D := D.finite
  exact isoMk_hom_hom (D := (ofWitt σ hσ D)) (D' := D) (LinearEquiv.refl _ _) (fun _ => rfl)

@[simp]
theorem hom_inv_ofWittToWittIso (D : FiniteIsocrystal.{u} σ) :
    letI := toWitt σ hσ D
    letI : Module.Finite K(p, k) D := D.finite
    (ofWittToWittIso σ hσ D).inv.hom = LinearMap.id := by
  let := toWitt σ hσ D
  let : Module.Finite K(p, k) D := D.finite
  exact isoMk_inv_hom (D := (ofWitt σ hσ D)) (D' := D) (LinearEquiv.refl _ _) (fun _ => rfl)

/-- Forgetting finiteness is fully faithful on arbitrary finite isocrystals. -/
theorem toWittHomOfFinite_bijective (D D' : FiniteIsocrystal.{u} σ) :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    Function.Bijective (toWittHomOfFinite σ hσ (D := D) (D' := D')) := by
  let := toWitt σ hσ D
  let := toWitt σ hσ D'
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun f => ofHom f.toLinearMap fun x => (f.frob_equivariant x).symm,
      fun _ => rfl, fun _ => rfl⟩

/-- Isomorphisms of finite isocrystals correspond to equivalences of their Witt isocrystals. -/
noncomputable def isoEquivWittEquiv (D D' : FiniteIsocrystal.{u} σ) :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    (D ≅ D') ≃ (D ≃ᶠⁱ[p, k] D') := by
  letI := toWitt σ hσ D
  letI := toWitt σ hσ D'
  letI : Module.Finite K(p, k) D := D.finite
  letI : Module.Finite K(p, k) D' := D'.finite
  exact (Iso.isoCongr (ofWittToWittIso σ hσ D) (ofWittToWittIso σ hσ D')).symm.trans
    ⟨toWittEquiv σ hσ, ofWittIso σ hσ, ofWittIso_toWittEquiv σ hσ, toWittEquiv_ofWittIso σ hσ⟩


@[simp]
theorem isoEquivWittEquiv_apply_hom {D D' : FiniteIsocrystal.{u} σ} (i : D ≅ D') :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    (isoEquivWittEquiv σ hσ D D' i).toLinearEquiv.toLinearMap = i.hom.hom := by
  ext x
  simp only [isoEquivWittEquiv, Iso.isoCongr, ofWittToWittIso, ModuleCat.of_coe, Equiv.symm_mk,
    Equiv.trans_apply, Equiv.coe_fn_mk, LinearEquiv.coe_toLinearMap,
    toLinearEquiv_toWittEquiv_apply, Iso.trans_hom, Iso.symm_hom, hom_comp, LinearMap.coe_comp,
    Function.comp_apply]
  erw [isoMk_hom_hom, isoMk_inv_hom]
  rfl

@[simp]
theorem isoEquivWittEquiv_symm_apply_hom {D D' : FiniteIsocrystal.{u} σ} :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    ∀ e : D ≃ᶠⁱ[p, k] D', ((isoEquivWittEquiv σ hσ D D').symm e).hom.hom =
      e.toLinearEquiv.toLinearMap := by
  intro e
  ext x
  simp only [isoEquivWittEquiv, Iso.isoCongr, ofWittToWittIso, ModuleCat.of_coe, Equiv.symm_mk,
    Equiv.symm_trans, Equiv.trans_apply, Equiv.coe_fn_mk, Iso.trans_hom, Iso.symm_hom, hom_comp,
    hom_hom_ofWittIso, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply]
  erw [isoMk_hom_hom, isoMk_inv_hom]
  rfl

@[simp]
theorem isoEquivWittEquiv_apply_inv {D D' : FiniteIsocrystal.{u} σ} (i : D ≅ D') :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    (isoEquivWittEquiv σ hσ D D' i).toLinearEquiv.symm.toLinearMap = i.inv.hom := by
  ext x
  simp only [isoEquivWittEquiv, Iso.isoCongr, ofWittToWittIso, ModuleCat.of_coe, Equiv.symm_mk,
    Equiv.trans_apply, Equiv.coe_fn_mk, LinearEquiv.coe_toLinearMap,
    toLinearEquiv_symm_toWittEquiv_apply, Iso.trans_inv, Iso.symm_inv, Category.assoc, hom_comp,
    LinearMap.coe_comp, Function.comp_apply]
  erw [isoMk_hom_hom, isoMk_inv_hom]
  rfl

@[simp]
theorem isoEquivWittEquiv_symm_apply_inv {D D' : FiniteIsocrystal.{u} σ} :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    ∀ e : D ≃ᶠⁱ[p, k] D', ((isoEquivWittEquiv σ hσ D D').symm e).inv.hom =
      e.toLinearEquiv.symm.toLinearMap := by
  intro e
  ext x
  simp only [isoEquivWittEquiv, Iso.isoCongr, ofWittToWittIso, ModuleCat.of_coe, Equiv.symm_mk,
    Equiv.symm_trans, Equiv.trans_apply, Equiv.coe_fn_mk, Iso.trans_inv, Iso.symm_inv,
    Category.assoc, hom_comp, hom_inv_ofWittIso, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, Function.comp_apply]
  erw [isoMk_hom_hom, isoMk_inv_hom]
  rfl

end TauCeti.FiniteIsocrystal
