/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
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
* `TauCeti.FiniteIsocrystal.ofWittHomEquiv` and `TauCeti.FiniteIsocrystal.ofWittIsoEquiv`
  bundle the two correspondences.
* `TauCeti.FiniteIsocrystal.standardBlockOneIsoOfWitt`: for `π = p`, the standard block `D(m, 1)` is
  Mathlib's `WittVector.StandardOneDimIsocrystal p k m`.

## Main results

* `TauCeti.FiniteIsocrystal.homEquivWittHom` and
  `TauCeti.FiniteIsocrystal.isoEquivWittEquiv` compare arbitrary finite objects.

* `TauCeti.FiniteIsocrystal.ofWittHomEquiv` gives a bijection on each hom-set.
* `TauCeti.FiniteIsocrystal.ofWittIsoEquiv` identifies Witt isocrystal equivalences with
  isomorphisms of the associated finite isocrystals.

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
  -- Both carriers have the original module structure. Expose the sole Frobenius field.
  change WittVector.Isocrystal.mk (toWitt σ hσ (ofWitt σ hσ V)).frob =
     WittVector.Isocrystal.mk
    (WittVector.Isocrystal.frobenius p k (V := V))
  congr 1
  ext
  rfl

/-- Forgetting finiteness and restoring it recovers the original finite isocrystal. -/
theorem ofWitt_toWitt (D : FiniteIsocrystal.{u} σ) :
    letI := toWitt σ hσ D
    letI : Module.Finite K(p, k) D := D.finite
    ofWitt σ hσ D = D := (rfl)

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

/-- Morphisms of Witt isocrystals correspond to morphisms of finite isocrystals. -/
noncomputable def ofWittHomEquiv :
    (V →ᶠⁱ[p, k] V') ≃ (ofWitt σ hσ V ⟶ ofWitt σ hσ V') where
  toFun := ofWittHom σ hσ
  invFun := toWittHom σ hσ
  left_inv := toWittHom_ofWittHom σ hσ
  right_inv := ofWittHom_toWittHom σ hσ

@[simp]
theorem ofWittHomEquiv_apply (f : V →ᶠⁱ[p, k] V') :
    ofWittHomEquiv σ hσ f = ofWittHom σ hσ f := (rfl)

@[simp]
theorem ofWittHomEquiv_symm_apply (g : ofWitt σ hσ V ⟶ ofWitt σ hσ V') :
    (ofWittHomEquiv σ hσ).symm g = toWittHom σ hσ g := (rfl)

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

variable (V) in
@[simp]
theorem ofWittIso_refl :
    ofWittIso σ hσ (WittVector.IsocrystalEquiv.refl p k V) = Iso.refl _ := by
  apply Iso.ext
  apply hom_ext
  ext x
  simp

@[simp]
theorem ofWittIso_symm (e : V ≃ᶠⁱ[p, k] V') :
    ofWittIso σ hσ e.symm = (ofWittIso σ hσ e).symm := by
  apply Iso.ext
  apply hom_ext
  simp

variable {V'' : Type u} [AddCommGroup V''] [WittVector.Isocrystal p k V'']
  [Module.Finite K(p, k) V''] in
@[simp]
theorem ofWittIso_trans (e : V ≃ᶠⁱ[p, k] V') (e' : V' ≃ᶠⁱ[p, k] V'') :
    ofWittIso σ hσ (e.trans e') = ofWittIso σ hσ e ≪≫ ofWittIso σ hσ e' := by
  apply Iso.ext
  apply hom_ext
  ext x
  simp

@[simp]
theorem toLinearEquiv_toWittEquiv_apply (i : ofWitt σ hσ V ≅ ofWitt σ hσ V') (x : V) :
    (toWittEquiv σ hσ i).toLinearEquiv x = i.hom.hom x := by
  rfl

@[simp]
theorem toLinearEquiv_symm_toWittEquiv_apply (i : ofWitt σ hσ V ≅ ofWitt σ hσ V') (y : V') :
    (toWittEquiv σ hσ i).toLinearEquiv.symm y = i.inv.hom y := by
  rfl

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

/-- Equivalences of Witt isocrystals correspond to isomorphisms of finite isocrystals. -/
noncomputable def ofWittIsoEquiv :
    (V ≃ᶠⁱ[p, k] V') ≃ (ofWitt σ hσ V ≅ ofWitt σ hσ V') where
  toFun := ofWittIso σ hσ
  invFun := toWittEquiv σ hσ
  left_inv := toWittEquiv_ofWittIso σ hσ
  right_inv := ofWittIso_toWittEquiv σ hσ

@[simp]
theorem ofWittIsoEquiv_apply (f : V ≃ᶠⁱ[p, k] V') :
    ofWittIsoEquiv σ hσ f = ofWittIso σ hσ f := (rfl)

@[simp]
theorem ofWittIsoEquiv_symm_apply (g : ofWitt σ hσ V ≅ ofWitt σ hσ V') :
    (ofWittIsoEquiv σ hσ).symm g = toWittEquiv σ hσ g := (rfl)

/-- Morphisms of finite isocrystals correspond to morphisms of their Witt isocrystals. -/
noncomputable def homEquivWittHom (D D' : FiniteIsocrystal.{u} σ) :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    (D ⟶ D') ≃ (D →ᶠⁱ[p, k] D') := by
  letI := toWitt σ hσ D
  letI := toWitt σ hσ D'
  letI : Module.Finite K(p, k) D := D.finite
  letI : Module.Finite K(p, k) D' := D'.finite
  -- The round trip is definitionally the identity on both objects, as in ofWitt_toWitt.
  exact (ofWittHomEquiv σ hσ (V := D) (V' := D')).symm

/-- Isomorphisms of finite isocrystals correspond to equivalences of their Witt isocrystals. -/
noncomputable def isoEquivWittEquiv (D D' : FiniteIsocrystal.{u} σ) :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    (D ≅ D') ≃ (D ≃ᶠⁱ[p, k] D') := by
  letI := toWitt σ hσ D
  letI := toWitt σ hσ D'
  letI : Module.Finite K(p, k) D := D.finite
  letI : Module.Finite K(p, k) D' := D'.finite
  -- The round trip is definitionally the identity on both objects, as in ofWitt_toWitt.
  exact (ofWittIsoEquiv σ hσ (V := D) (V' := D')).symm

section

variable {D D' : FiniteIsocrystal.{u} σ}

@[simp]
theorem homEquivWittHom_apply (i : D ⟶ D') :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    letI : Module.Finite K(p, k) D := D.finite
    letI : Module.Finite K(p, k) D' := D'.finite
    homEquivWittHom σ hσ D D' i = toWittHom σ hσ (V := D) (V' := D') i := (rfl)

@[simp]
theorem homEquivWittHom_symm_apply :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    letI : Module.Finite K(p, k) D := D.finite
    letI : Module.Finite K(p, k) D' := D'.finite
    ∀ e : D →ᶠⁱ[p, k] D', (homEquivWittHom σ hσ D D').symm e =
      ofWittHom σ hσ (V := D) (V' := D') e :=
  fun _ ↦ (rfl)

@[simp]
theorem isoEquivWittEquiv_apply (i : D ≅ D') :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    letI : Module.Finite K(p, k) D := D.finite
    letI : Module.Finite K(p, k) D' := D'.finite
    isoEquivWittEquiv σ hσ D D' i = toWittEquiv σ hσ (V := D) (V' := D') i := (rfl)

@[simp]
theorem isoEquivWittEquiv_symm_apply :
    letI := toWitt σ hσ D
    letI := toWitt σ hσ D'
    letI : Module.Finite K(p, k) D := D.finite
    letI : Module.Finite K(p, k) D' := D'.finite
    ∀ e : D ≃ᶠⁱ[p, k] D', (isoEquivWittEquiv σ hσ D D').symm e =
      ofWittIso σ hσ (V := D) (V' := D') e :=
  fun _ ↦ (rfl)

end

end TauCeti.FiniteIsocrystal

/-! ### Standard one-dimensional isocrystals -/

namespace TauCeti.FiniteIsocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type u} [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p] {E : Type*} [CommRing E] [Algebra E K(p, k)] (σ : K(p, k) ≃ₐ[E] K(p, k))
  (hσ : (σ : K(p, k) →+* K(p, k)) = φ(p, k))

instance (m : ℤ) : Module.Finite K(p, k) (WittVector.StandardOneDimIsocrystal p k m) :=
  -- `StandardOneDimIsocrystal p k m` is a type synonym for `K(p, k)`.
  inferInstanceAs (Module.Finite K(p, k) K(p, k))

include hσ in
private theorem standardBlockFrobenius_one_apply_zero (m : ℤ) (x : Fin 1 → K(p, k)) :
    standardBlockFrobenius σ.toRingEquiv (p : K(p, k)) m 1 x 0 =
      WittVector.Isocrystal.frobenius p k (V := WittVector.StandardOneDimIsocrystal p k m)
        (x 0) := by
  have h : σ.toRingEquiv = WittVector.FractionRing.frobenius p k :=
    RingEquiv.ext fun a => RingHom.congr_fun hσ a
  rw [h, standardBlockFrobenius_one_apply_zero_eq_frobenius]

/-- The rank-one standard block `D(m, 1)` over `K(p, k)`, for `π = p`, is Mathlib's standard
one-dimensional isocrystal `WittVector.StandardOneDimIsocrystal p k m`. The isomorphism takes the
only coordinate. -/
noncomputable def standardBlockOneIsoOfWitt (hp : (p : K(p, k)) ≠ 0) (m : ℤ) :
    standardBlock σ hp m 1 ≅ ofWitt σ hσ (WittVector.StandardOneDimIsocrystal p k m) :=
  -- The Frobenii of the two isocrystals are the maps in `standardBlockFrobenius_one_apply_zero` by
  -- definition.
  isoMk (D := standardBlock σ hp m 1)
    (D' := ofWitt σ hσ (WittVector.StandardOneDimIsocrystal p k m))
    (LinearEquiv.funUnique (Fin 1) K(p, k) K(p, k))
    (standardBlockFrobenius_one_apply_zero σ hσ m)

/-- The isomorphism `standardBlockOneIsoOfWitt` takes the only coordinate. -/
@[simp]
theorem standardBlockOneIsoOfWitt_hom_hom (hp : (p : K(p, k)) ≠ 0) (m : ℤ) :
    (standardBlockOneIsoOfWitt σ hσ hp m).hom.hom =
      (LinearEquiv.funUnique (Fin 1) K(p, k) K(p, k)).toLinearMap :=
  isoMk_hom_hom _ _

/-- The inverse of `standardBlockOneIsoOfWitt` sends `a` to the vector with only coordinate `a`. -/
@[simp]
theorem standardBlockOneIsoOfWitt_inv_hom (hp : (p : K(p, k)) ≠ 0) (m : ℤ) :
    (standardBlockOneIsoOfWitt σ hσ hp m).inv.hom =
      (LinearEquiv.funUnique (Fin 1) K(p, k) K(p, k)).symm.toLinearMap :=
  isoMk_inv_hom _ _

end TauCeti.FiniteIsocrystal
