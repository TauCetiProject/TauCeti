/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Submodule
public import TauCeti.CategoryTheory.Sites.CommRingCat

import Mathlib.Algebra.Ring.Subring.Units
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
import TauCeti.Algebra.Category.Ring.Presheaf.Coefficients

/-!
# Eigensheaves of an endomorphism of a sheaf of rings

Let `B` be a sheaf of commutative rings on a site with an endomorphism `φ`, and let `ι : A ⟶ B` be
a morphism of sheaves of commutative rings with `ι ≫ φ = ι`, for instance the inclusion of the
sheaf of `φ`-invariant sections. For a global section `a` of `A`, a section over a terminal
object, the sections `s` of `B` with

```text
φ s = a * s
```

form a sheaf of `A`-modules, the *eigensheaf* of `φ` for the eigenvalue `a`. Descent of a rank-one
module with a semilinear Frobenius produces such sheaves: if `a` is a unit, the eigensheaf for `a`
consists of the invariants of the semilinear endomorphism `a⁻¹ φ` of `B`.

Suppose that `A` is the sheaf of all `φ`-invariant sections
(`TauCeti.SheafOfModules.IsFixedSubsheaf`). The eigensheaf for the eigenvalue `1` is then `A`
itself. If moreover, locally on the site, `B` has a unit `u` with `φ u = a * u`
(`TauCeti.SheafOfModules.HasLocalEigenunits`), then multiplication by `u` identifies the
invariant sections with the eigensections for `a`, so the eigensheaf is an invertible sheaf of
`A`-modules.

Products of eigensheaves are the subject of
`TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.TensorProduct`, and the eigensheaves for the integer
powers of a unit that of `TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Zpow`.

## Main definitions

* `TauCeti.SheafOfModules.IsEigensection`: the condition `φ s = a * s` on a section `s` of `B`.
* `TauCeti.SheafOfModules.eigenSubmodule`, `TauCeti.SheafOfModules.eigensheaf`: the eigensheaf, as a
  submodule of the sheaf of `A`-modules `B` and as a sheaf of `A`-modules. Its sections are built by
  `eigensheaf.mk` and read by `eigensheaf.coe`; `eigensheaf.mulₗ` is the multiplication of
  eigensections as a bilinear map.
* `TauCeti.SheafOfModules.eigensheafCongr`: equal eigenvalues have the same eigensheaf.
* `TauCeti.SheafOfModules.HasLocalEigenunits`: locally there are units which are eigensections.
* `TauCeti.SheafOfModules.unitIsoEigensheafOne`: the eigensheaf for the eigenvalue `1` is `A`, when
  `A` is the fixed subsheaf of `φ`.

## Main results

* `TauCeti.SheafOfModules.IsEigensection.exists_mul_eq`: a unit eigensection for `a` divides every
  eigensection for `a * b`, with quotient an eigensection for `b`.
* `TauCeti.SheafOfModules.HasLocalEigenunits.zpow`: the units `a` with local eigenunits are closed
  under integer powers.
* `TauCeti.SheafOfModules.isEigensection_zpow_iff`, with versions for `n` and `-n` where `n` is a
  natural number: the eigensections for an integer power of a unit.
* `TauCeti.SheafOfModules.IsFixedSubsheaf.isUnit_hom_app_iff`: a section of the fixed subsheaf is
  invertible exactly when it is invertible in `B`.
* `TauCeti.SheafOfModules.isInvertible_eigensheaf`: the eigensheaf is invertible when `A` is the
  fixed subsheaf of `φ` and there are local eigenunits.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

universe u v₁ u₁

noncomputable section

namespace SheafOfModules

open _root_.SheafOfModules (unit)

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {A B : Sheaf J CommRingCat.{u}}

/-! ### Eigensections -/

section Eigensections

variable (ι : A ⟶ B) (φ : B ⟶ B) {T : C} (hT : IsTerminal T)

/-- A section `s` of `B` over `U` is an *eigensection* of the endomorphism `φ`, for the eigenvalue
`a` in the global sections of `A`, if `φ s = a * s`. Here `a` acts through its restriction to `U`
and the morphism `ι : A ⟶ B`. -/
def IsEigensection (a : A.obj.obj (op T)) {U : Cᵒᵖ} (s : B.obj.obj U) : Prop :=
  φ.hom.app U s = ι.hom.app U (A.obj.map (hT.from U.unop).op a) * s

variable {ι φ hT} {a b : A.obj.obj (op T)} {U : Cᵒᵖ} {s t : B.obj.obj U}

theorem isEigensection_iff :
    IsEigensection ι φ hT a s ↔
      φ.hom.app U s = ι.hom.app U (A.obj.map (hT.from U.unop).op a) * s :=
  Iff.rfl

/-- The eigensections for the eigenvalue `1` are the invariant sections. -/
@[simp]
theorem isEigensection_one_iff : IsEigensection ι φ hT 1 s ↔ φ.hom.app U s = s := by
  simp [isEigensection_iff]

/-- The sections in the image of `A` are eigensections for the eigenvalue `1`. -/
theorem isEigensection_app (hφ : ι ≫ φ = ι) (r : A.obj.obj U) :
    IsEigensection ι φ hT 1 (ι.hom.app U r) := by
  rw [isEigensection_one_iff, ← CommRingCat.comp_apply, ← NatTrans.comp_app,
    ← ObjectProperty.FullSubcategory.comp_hom, hφ]

namespace IsEigensection

protected theorem zero : IsEigensection ι φ hT a (0 : B.obj.obj U) := by simp [isEigensection_iff]

protected theorem one : IsEigensection ι φ hT 1 (1 : B.obj.obj U) :=
  isEigensection_one_iff.mpr (map_one _)

protected theorem add (hs : IsEigensection ι φ hT a s) (ht : IsEigensection ι φ hT a t) :
    IsEigensection ι φ hT a (s + t) := by
  rw [isEigensection_iff] at hs ht ⊢
  rw [map_add, hs, ht, mul_add]

protected theorem neg (hs : IsEigensection ι φ hT a s) : IsEigensection ι φ hT a (-s) := by
  rw [isEigensection_iff] at hs ⊢
  rw [map_neg, hs, mul_neg]

protected theorem sub (hs : IsEigensection ι φ hT a s) (ht : IsEigensection ι φ hT a t) :
    IsEigensection ι φ hT a (s - t) :=
  sub_eq_add_neg s t ▸ hs.add ht.neg

/-- The product of eigensections for `a` and `b` is an eigensection for `a * b`. -/
protected theorem mul (hs : IsEigensection ι φ hT a s) (ht : IsEigensection ι φ hT b t) :
    IsEigensection ι φ hT (a * b) (s * t) := by
  rw [isEigensection_iff] at hs ht ⊢
  rw [map_mul, hs, ht, map_mul, map_mul, mul_mul_mul_comm]

/-- Powers of eigensections are eigensections, for the powers of the eigenvalue. -/
protected theorem pow (hs : IsEigensection ι φ hT a s) (n : ℕ) :
    IsEigensection ι φ hT (a ^ n) (s ^ n) := by
  rw [isEigensection_iff] at hs ⊢
  simp only [map_pow, hs, mul_pow]

/-- The product of an eigensection with a section of `A` is an eigensection. -/
theorem app_mul (hφ : ι ≫ φ = ι) (r : A.obj.obj U) (hs : IsEigensection ι φ hT a s) :
    IsEigensection ι φ hT a (ι.hom.app U r * s) :=
  one_mul a ▸ (isEigensection_app hφ r).mul hs

/-- Restrictions of eigensections are eigensections. -/
theorem map (hs : IsEigensection ι φ hT a s) {V : Cᵒᵖ} (f : U ⟶ V) :
    IsEigensection ι φ hT a (B.obj.map f s) := by
  have ha : A.obj.map f (A.obj.map (hT.from U.unop).op a) = A.obj.map (hT.from V.unop).op a := by
    simpa only [Functor.coefficientHom_apply, RingHom.id_apply] using
      Functor.map_coefficientHom hT (RingHom.id _) f a
  rw [isEigensection_iff] at hs ⊢
  rw [NatTrans.naturality_apply, hs, map_mul, ← NatTrans.naturality_apply, ha]

/-- Being an eigensection is a local condition. -/
theorem of_locally [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {S : Sieve U.unop}
    (hS : S ∈ J U.unop)
    (h : ∀ ⦃V : C⦄ (f : V ⟶ U.unop), S f → IsEigensection ι φ hT a (B.obj.map f.op s)) :
    IsEigensection ι φ hT a s := by
  -- `B` is separated, as the sheaf underlying `unit (ringCatSheaf B)`: by definition the sections
  -- and restriction maps of that sheaf of modules are those of `B`
  have hsep {x y : B.obj.obj U}
      (hxy : ∀ ⦃V : C⦄ (f : V ⟶ U.unop), S f → B.obj.map f.op x = B.obj.map f.op y) : x = y :=
    (unit (ringCatSheaf B)).isSheaf.isSeparated _ _ hS x y hxy
  refine hsep fun V f hf ↦ ?_
  have ha : A.obj.map f.op (A.obj.map (hT.from U.unop).op a) = A.obj.map (hT.from V).op a := by
    simpa only [Functor.coefficientHom_apply, RingHom.id_apply] using
      Functor.map_coefficientHom hT (RingHom.id _) f.op a
  have h := isEigensection_iff.mp (h f hf)
  rwa [NatTrans.naturality_apply, ← ha, NatTrans.naturality_apply, ← map_mul] at h

/-- A unit `u` which is an eigensection for `a` divides every eigensection for `a * b`, and the
quotient is an eigensection for `b`. -/
theorem exists_mul_eq (hu : IsEigensection ι φ hT a t) (hunit : IsUnit t)
    (hs : IsEigensection ι φ hT (a * b) s) :
    ∃ r, IsEigensection ι φ hT b r ∧ t * r = s := by
  obtain ⟨r, rfl⟩ := hunit.dvd (a := s)
  refine ⟨r, ?_, rfl⟩
  rw [isEigensection_iff] at hu hs ⊢
  refine (hunit.map (φ.hom.app U).hom).mul_left_cancel ?_
  rw [map_mul, map_mul, map_mul] at hs
  exact hs.trans ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) hu.symm))

end IsEigensection

/-- If a unit `a` of the global sections of `A` induces the unit `v` of the sections of `B` over `U`,
then `aⁿ` induces `vⁿ`, for every integer `n`. -/
theorem hom_app_map_from_zpow (ι : A ⟶ B) (hT : IsTerminal T) {a : (A.obj.obj (op T))ˣ}
    {v : (B.obj.obj U)ˣ}
    (hv : (v : B.obj.obj U) = ι.hom.app U (A.obj.map (hT.from U.unop).op a)) (n : ℤ) :
    ι.hom.app U (A.obj.map (hT.from U.unop).op ↑(a ^ n)) = ↑(v ^ n) := by
  let ψ : A.obj.obj (op T) →+* B.obj.obj U :=
    (ι.hom.app U).hom.comp (A.obj.map (hT.from U.unop).op).hom
  have hψ : Units.map ψ.toMonoidHom a = v := Units.ext hv.symm
  rw [← hψ, ← map_zpow]
  -- the two sides are `ψ (aⁿ)`, as a composite and through `Units.map ψ`
  rfl

/-- Eigensections for an integer power of a unit `a`, in terms of the unit `v` that `a` induces on
the sections of `B` over `U`: they are the sections `s` with `φ s = vⁿ * s`. -/
theorem isEigensection_zpow_iff {a : (A.obj.obj (op T))ˣ} {v : (B.obj.obj U)ˣ}
    (hv : (v : B.obj.obj U) = ι.hom.app U (A.obj.map (hT.from U.unop).op a)) {n : ℤ} :
    IsEigensection ι φ hT ↑(a ^ n) s ↔ φ.hom.app U s = ↑(v ^ n) * s := by
  rw [isEigensection_iff, hom_app_map_from_zpow ι hT hv]

/-- Eigensections for a natural power of a unit. -/
theorem isEigensection_zpow_natCast_iff {a : (A.obj.obj (op T))ˣ} {n : ℕ} :
    IsEigensection ι φ hT ↑(a ^ (n : ℤ)) s ↔
      φ.hom.app U s = ι.hom.app U (A.obj.map (hT.from U.unop).op a) ^ n * s := by
  rw [isEigensection_iff, zpow_natCast, Units.val_pow_eq_pow_val, map_pow, map_pow]

/-- Eigensections for the inverse of a natural power of a unit. -/
theorem isEigensection_zpow_neg_natCast_iff {a : (A.obj.obj (op T))ˣ} {n : ℕ} :
    IsEigensection ι φ hT ↑(a ^ (-n : ℤ)) s ↔
      ι.hom.app U (A.obj.map (hT.from U.unop).op a) ^ n * φ.hom.app U s = s := by
  have ha : IsUnit (ι.hom.app U (A.obj.map (hT.from U.unop).op a)) :=
    (a.isUnit.map (A.obj.map _).hom).map (ι.hom.app U).hom
  rw [isEigensection_zpow_iff ha.unit_spec, zpow_neg, zpow_natCast, Units.eq_inv_mul_iff_mul_eq,
    Units.val_pow_eq_pow_val, ha.unit_spec]

end Eigensections

/-! ### Local eigenunits -/

section LocalEigenunits

variable (ι : A ⟶ B) (φ : B ⟶ B) {T : C} (hT : IsTerminal T)

/-- The eigenvalue `a` *has local eigenunits* if the site is covered by objects over which `B` has
a unit `u` with `φ u = a * u`. -/
def HasLocalEigenunits (a : A.obj.obj (op T)) : Prop :=
  J.CoversTop fun V : {V : C // ∃ u : B.obj.obj (op V), IsUnit u ∧ IsEigensection ι φ hT a u} ↦
    V.val

/-- The sheaf of rings `A` is the *fixed subsheaf* of the endomorphism `φ` of `B`: on sections,
`ι : A ⟶ B` is injective with image the `φ`-invariant sections. -/
structure IsFixedSubsheaf : Prop where
  /-- `ι` is injective on sections. -/
  injective (U : Cᵒᵖ) : Function.Injective (ι.hom.app U)
  /-- The image of `ι` consists of the invariant sections. -/
  range_eq (U : Cᵒᵖ) : Set.range (ι.hom.app U) = {s | φ.hom.app U s = s}

variable {ι φ hT} {a b : A.obj.obj (op T)}

/-- The inclusion of the fixed subsheaf is `φ`-invariant. -/
theorem IsFixedSubsheaf.comp_eq (h : IsFixedSubsheaf ι φ) : ι ≫ φ = ι := by
  ext U r
  -- the composite is evaluated on sections one morphism at a time, by definition
  exact (h.range_eq U).le ⟨r, rfl⟩

/-- An invariant section of `B` is invertible in `B` exactly when it is invertible as a section of
`A`, since its inverse is also invariant. -/
theorem IsFixedSubsheaf.isUnit_hom_app_iff (h : IsFixedSubsheaf ι φ) {U : Cᵒᵖ} {r : A.obj.obj U} :
    IsUnit (ι.hom.app U r) ↔ IsUnit r := by
  refine ⟨fun hr ↦ ?_, fun hr ↦ hr.map (ι.hom.app U).hom⟩
  -- the inverse lies in the equalizer of `φ` and the identity, which is the image of `ι`
  obtain ⟨⟨s, hφ⟩, hs⟩ := ((RingHom.isUnit_eqLocus_mk_iff (φ.hom.app U).hom (RingHom.id _)
    ((h.range_eq U).le ⟨r, rfl⟩)).mpr hr).exists_right_inv
  obtain ⟨t, rfl⟩ := (h.range_eq U).ge hφ
  exact .of_mul_eq_one t (h.injective U <| by
    rw [map_mul, map_one]
    exact congrArg Subtype.val hs)

/-- Eigenunits over the members of a cover are local eigenunits. -/
theorem HasLocalEigenunits.of_coversTop {I : Type*} {X : I → C} (hX : J.CoversTop X)
    (h : ∀ i, ∃ u : B.obj.obj (op (X i)), IsUnit u ∧ IsEigensection ι φ hT a u) :
    HasLocalEigenunits ι φ hT a := fun U ↦
  J.superset_covering (S := Sieve.ofObjects X U) (fun _ _ ⟨i, hi⟩ ↦ ⟨⟨X i, h i⟩, hi⟩) (hX U)

/-- Every object has a covering sieve over whose members there are eigenunits. -/
theorem HasLocalEigenunits.exists_sieve (h : HasLocalEigenunits ι φ hT a) (U : C) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      ∃ u : B.obj.obj (op V), IsUnit u ∧ IsEigensection ι φ hT a u :=
  ⟨_, h U, fun _ _ ⟨⟨_, u, hu, hu'⟩, ⟨g⟩⟩ ↦
    ⟨B.obj.map g.op u, hu.map (B.obj.map g.op).hom, hu'.map g.op⟩⟩

variable (ι φ hT) in
/-- The unit section is a global eigenunit for the eigenvalue `1`. -/
protected theorem HasLocalEigenunits.one : HasLocalEigenunits ι φ hT 1 := fun U ↦
  J.superset_covering (fun V _ _ ↦ ⟨⟨V, 1, isUnit_one, .one⟩, ⟨𝟙 V⟩⟩) (J.top_mem U)

/-- Products of eigenunits are eigenunits for the product of the eigenvalues. -/
protected theorem HasLocalEigenunits.mul (ha : HasLocalEigenunits ι φ hT a)
    (hb : HasLocalEigenunits ι φ hT b) : HasLocalEigenunits ι φ hT (a * b) := fun U ↦ by
  obtain ⟨S, hS, hS'⟩ := ha.exists_sieve U
  obtain ⟨S', hSb, hSb'⟩ := hb.exists_sieve U
  refine J.superset_covering (fun V f hf ↦ ?_) (J.intersection_covering hS hSb)
  obtain ⟨u, hu, hu'⟩ := hS' f hf.left
  obtain ⟨v, hv, hv'⟩ := hSb' f hf.right
  exact ⟨⟨V, u * v, hu.mul hv, hu'.mul hv'⟩, ⟨𝟙 V⟩⟩

/-- Inverses of eigenunits are eigenunits for the inverse eigenvalue. -/
protected theorem HasLocalEigenunits.inv {a : (A.obj.obj (op T))ˣ}
    (ha : HasLocalEigenunits ι φ hT a) :
    HasLocalEigenunits ι φ hT (↑a⁻¹ : A.obj.obj (op T)) :=
  .of_coversTop ha fun ⟨_, _, hu, hu'⟩ ↦
    have ⟨t, ht, htu⟩ := hu'.exists_mul_eq hu (b := ↑a⁻¹) (a.mul_inv.symm ▸ .one)
    ⟨t, .of_mul_eq_one_right _ htu, ht⟩

/-- Integer powers of an eigenvalue with local eigenunits have local eigenunits. -/
protected theorem HasLocalEigenunits.zpow {a : (A.obj.obj (op T))ˣ}
    (ha : HasLocalEigenunits ι φ hT a) (n : ℤ) :
    HasLocalEigenunits ι φ hT (↑(a ^ n) : A.obj.obj (op T)) := by
  induction n using Int.induction_on with
  | zero => simpa using HasLocalEigenunits.one ι φ hT
  | succ n ih => simpa [zpow_add_one] using ih.mul ha
  | pred n ih => simpa [zpow_sub_one] using ih.mul ha.inv

end LocalEigenunits

/-! ### The eigensheaf -/

section Eigensheaf

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]

/-- The sheaf of rings `B` as a sheaf of modules over `A`, along a morphism `ι : A ⟶ B`. -/
abbrev restrictedUnit (ι : A ⟶ B) : _root_.SheafOfModules.{u} (ringCatSheaf A) :=
  (_root_.SheafOfModules.restrictScalars
    ((sheafCompose J (forget₂ CommRingCat RingCat.{u})).map ι)).obj (unit (ringCatSheaf B))

variable (ι : A ⟶ B) (φ : B ⟶ B) (hφ : ι ≫ φ = ι) {T : C} (hT : IsTerminal T)

/-- The eigensections of `φ` for the eigenvalue `a`, as a submodule of the sheaf of `A`-modules
`B`. -/
-- By definition the sections and restriction maps of `restrictedUnit ι` are those of `B`, and a
-- section `r` of `A` acts on them as multiplication by its image under `ι`.
def eigenSubmodule (a : A.obj.obj (op T)) : (restrictedUnit ι).Submodule where
  obj U :=
    { carrier := {s : B.obj.obj U | IsEigensection ι φ hT a s}
      add_mem' := .add
      zero_mem' := .zero
      smul_mem' r _ := .app_mul hφ r }
  map f _ hs := hs.map f
  isSheaf _ _ hs := .of_locally hs fun _ _ h ↦ h

/-- Membership in the eigensubmodule is the eigensection condition. -/
@[simp]
theorem mem_eigenSubmodule_iff (a : A.obj.obj (op T)) (U : Cᵒᵖ) (s : B.obj.obj U) :
    s ∈ (eigenSubmodule ι φ hφ hT a).toSubmodule.obj U ↔ IsEigensection ι φ hT a s :=
  Iff.rfl

/-- **The eigensheaf** of `φ` for the eigenvalue `a`: the sheaf of `A`-modules of sections `s` of
`B` with `φ s = a * s`. -/
abbrev eigensheaf (a : A.obj.obj (op T)) : _root_.SheafOfModules.{u} (ringCatSheaf A) :=
  (eigenSubmodule ι φ hφ hT a).toSheafOfModules

variable {ι φ hφ hT} {a b : A.obj.obj (op T)} {U : Cᵒᵖ}

namespace eigensheaf

/-- The section of the eigensheaf given by an eigensection. -/
def mk (s : B.obj.obj U) (hs : IsEigensection ι φ hT a s) :
    (eigensheaf ι φ hφ hT a).val.obj U :=
  ⟨s, (mem_eigenSubmodule_iff ι φ hφ hT a U s).mpr hs⟩

/-- The section of `B` underlying a section of the eigensheaf. -/
def coe (s : (eigensheaf ι φ hφ hT a).val.obj U) : B.obj.obj U := s.val

/-- The section underlying a section of the eigensheaf is an eigensection. -/
theorem isEigensection_coe (s : (eigensheaf ι φ hφ hT a).val.obj U) :
    IsEigensection ι φ hT a (coe s) :=
  (mem_eigenSubmodule_iff ι φ hφ hT a U _).mp s.property

@[ext]
theorem ext {s t : (eigensheaf ι φ hφ hT a).val.obj U} (h : coe s = coe t) : s = t :=
  Subtype.ext h

@[simp]
theorem coe_mk (s : B.obj.obj U) (hs : IsEigensection ι φ hT a s) :
    coe (mk (hφ := hφ) s hs) = s :=
  (rfl)

@[simp]
theorem mk_coe (s : (eigensheaf ι φ hφ hT a).val.obj U) : mk (coe s) (isEigensection_coe s) = s :=
  (rfl)

/-- `A` acts on the eigensheaf by multiplication through `ι`. -/
@[simp]
theorem coe_smul (r : A.obj.obj U) (s : (eigensheaf ι φ hφ hT a).val.obj U) :
    coe (r • s) = ι.hom.app U r * coe s :=
  (rfl)

@[simp]
theorem coe_zero : coe (0 : (eigensheaf ι φ hφ hT a).val.obj U) = 0 :=
  (rfl)

@[simp]
theorem coe_add (s t : (eigensheaf ι φ hφ hT a).val.obj U) : coe (s + t) = coe s + coe t :=
  (rfl)

@[simp]
theorem coe_neg (s : (eigensheaf ι φ hφ hT a).val.obj U) : coe (-s) = -coe s :=
  (rfl)

@[simp]
theorem coe_sub (s t : (eigensheaf ι φ hφ hT a).val.obj U) : coe (s - t) = coe s - coe t :=
  (rfl)

/-- The restriction maps of the eigensheaf are those of `B`. -/
-- Not `@[simp]`: the module of sections is over the ring `(ringCatSheaf A).obj.obj U`, which `simp`
-- rewrites to `A.obj.obj U`, so the `simpNF` linter rejects the left-hand side. The same
-- holds for the lemmas below that evaluate a morphism on sections.
theorem coe_map {V : Cᵒᵖ} (f : U ⟶ V) (s : (eigensheaf ι φ hφ hT a).val.obj U) :
    coe (hφ := hφ) ((eigensheaf ι φ hφ hT a).val.map f s) = B.obj.map f (coe s) :=
  (rfl)

variable (ι φ hφ hT a b U) in
/-- Multiplication of eigensections for `a` and `b`, as a bilinear map to the eigensections for
`a * b` over the sections of `A`. -/
def mulₗ : (eigensheaf ι φ hφ hT a).val.obj U →ₗ[A.obj.obj U]
    (eigensheaf ι φ hφ hT b).val.obj U →ₗ[A.obj.obj U] (eigensheaf ι φ hφ hT (a * b)).val.obj U :=
  LinearMap.mk₂ (A.obj.obj U)
    (fun s t ↦ mk (coe s * coe t) ((isEigensection_coe s).mul (isEigensection_coe t)))
    (fun s s' t ↦ ext (by simp [add_mul])) (fun r s t ↦ ext (by simp [mul_assoc]))
    (fun s t t' ↦ ext (by simp [mul_add])) (fun r s t ↦ ext (by simp [mul_left_comm]))

@[simp]
theorem coe_mulₗ (s : (eigensheaf ι φ hφ hT a).val.obj U)
    (t : (eigensheaf ι φ hφ hT b).val.obj U) :
    coe (mulₗ ι φ hφ hT a b U s t) = coe s * coe t :=
  (rfl)

/-- Multiplication of eigensections is compatible with restriction. -/
theorem map_mulₗ {V : Cᵒᵖ} (f : U ⟶ V) (s : (eigensheaf ι φ hφ hT a).val.obj U)
    (t : (eigensheaf ι φ hφ hT b).val.obj U) :
    (eigensheaf ι φ hφ hT (a * b)).val.map f (mulₗ ι φ hφ hT a b U s t) =
      mulₗ ι φ hφ hT a b V ((eigensheaf ι φ hφ hT a).val.map f s)
        ((eigensheaf ι φ hφ hT b).val.map f t) :=
  -- the restriction maps are those of `B` by `coe_map`, which cannot rewrite here because they take
  -- values in a restriction of scalars of the module of sections
  ext (map_mul (B.obj.map f).hom (coe s) (coe t))

end eigensheaf

variable (ι φ hφ hT) in
/-- Equal eigenvalues have the same eigensheaf. -/
def eigensheafCongr (h : a = b) : eigensheaf ι φ hφ hT a ≅ eigensheaf ι φ hφ hT b :=
  eqToIso (congrArg _ h)

/-- `eigensheafCongr` does not change the underlying section of `B`. -/
theorem coe_eigensheafCongr_hom_app (h : a = b) (s : (eigensheaf ι φ hφ hT a).val.obj U) :
    eigensheaf.coe ((eigensheafCongr ι φ hφ hT h).hom.val.app U s) = eigensheaf.coe s := by
  subst h
  -- `eqToIso rfl` is the identity, whose components are the identity maps by definition
  rfl

/-- The inverse of `eigensheafCongr` does not change the underlying section of `B`. -/
theorem coe_eigensheafCongr_inv_app (h : a = b) (s : (eigensheaf ι φ hφ hT b).val.obj U) :
    eigensheaf.coe ((eigensheafCongr ι φ hφ hT h).inv.val.app U s) = eigensheaf.coe s := by
  subst h
  -- `eqToIso rfl` is the identity, whose components are the identity maps by definition
  rfl

/-! ### Unit eigensections and the eigenvalue `1` -/

/-- When `A` is the fixed subsheaf of `φ`, a unit eigensection for `a` is a basis of the sections of
the eigensheaf for `a`: every eigensection is a unique multiple of it by an invariant section. -/
theorem bijective_smul_eigensheaf_mk (hfix : IsFixedSubsheaf ι φ) {t : B.obj.obj U}
    (hunit : IsUnit t) (ht : IsEigensection ι φ hT a t) :
    Function.Bijective fun r : A.obj.obj U ↦ r • eigensheaf.mk (hφ := hφ) t ht := by
  refine ⟨fun r r' h ↦ hfix.injective U (hunit.mul_right_cancel ?_), fun s ↦ ?_⟩
  · simpa using congrArg eigensheaf.coe h
  · obtain ⟨r, hr, hrs⟩ := ht.exists_mul_eq hunit (b := 1)
      (by simpa only [mul_one] using eigensheaf.isEigensection_coe s)
    obtain ⟨r, rfl⟩ := (hfix.range_eq U).ge (isEigensection_one_iff.mp hr)
    exact ⟨r, eigensheaf.ext (by simpa [mul_comm] using hrs)⟩

variable (hφ hT) in
/-- **The eigensheaf for the eigenvalue `1`** is the sheaf of rings `A` of `φ`-invariant sections of
`B`: the section `1` is a global basis. -/
def unitIsoEigensheafOne (hfix : IsFixedSubsheaf ι φ) :
    unit (ringCatSheaf A) ≅ eigensheaf ι φ hφ hT 1 :=
  let e : (eigensheaf ι φ hφ hT 1).sections := PresheafOfModules.sectionsMk
    (fun _ ↦ eigensheaf.mk 1 .one) fun _ _ f ↦ eigensheaf.ext <| by
      rw [eigensheaf.coe_map, eigensheaf.coe_mk, eigensheaf.coe_mk, map_one]
  -- by definition the value of `e` over each object is `eigensheaf.mk 1 .one`
  have := isIso_unitHomEquiv_symm e fun _ ↦ bijective_smul_eigensheaf_mk hfix isUnit_one .one
  asIso ((eigensheaf ι φ hφ hT 1).unitHomEquiv.symm e)

/-- `unitIsoEigensheafOne` is the morphism `ι : A ⟶ B` on sections. -/
theorem coe_unitIsoEigensheafOne_hom_app (hfix : IsFixedSubsheaf ι φ) (r : A.obj.obj U) :
    eigensheaf.coe ((unitIsoEigensheafOne hφ hT hfix).hom.val.app U r) = ι.hom.app U r := by
  unfold unitIsoEigensheafOne
  refine (congrArg eigensheaf.coe (unitHomEquiv_symm_val_app _ U r)).trans ?_
  -- the global section defining the isomorphism has the value `eigensheaf.mk 1 .one` over `U`, by
  -- definition of `PresheafOfModules.sectionsMk`
  refine (eigensheaf.coe_smul r (eigensheaf.mk 1 .one)).trans ?_
  rw [eigensheaf.coe_mk, mul_one]

/-- The inverse of `unitIsoEigensheafOne` sends an invariant section of `B` to the section of `A` it
comes from. -/
theorem app_unitIsoEigensheafOne_inv_app (hfix : IsFixedSubsheaf ι φ)
    (s : (eigensheaf ι φ hφ hT 1).val.obj U) :
    ι.hom.app U ((unitIsoEigensheafOne hφ hT hfix).inv.val.app U s) = eigensheaf.coe s :=
  -- the composite of the isomorphism with its inverse is evaluated on sections one map at a time
  (coe_unitIsoEigensheafOne_hom_app hfix _).symm.trans <|
    congrArg (fun f ↦ eigensheaf.coe (f.val.app U s)) (unitIsoEigensheafOne hφ hT hfix).inv_hom_id

/-! ### Invertibility -/

/-- **The eigensheaf is invertible** when `A` is the sheaf of invariant sections and there are
local eigenunits, which are local bases. -/
theorem isInvertible_eigensheaf [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
    [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hfix : IsFixedSubsheaf ι φ) (ha : HasLocalEigenunits ι φ hT a) :
    IsInvertible (eigensheaf ι φ hφ hT a) :=
  .of_bijective_smul
    (fun V : {V : C // ∃ u : B.obj.obj (op V), IsUnit u ∧ IsEigensection ι φ hT a u} ↦ V.val) ha
    (fun V ↦ eigensheaf.mk V.property.choose V.property.choose_spec.right) fun V _ f ↦
      -- by `eigensheaf.coe_map`, which holds by definition, the section given by an eigenunit
      -- restricts along `f` to the section given by the restriction of the eigenunit
      bijective_smul_eigensheaf_mk hfix (V.property.choose_spec.left.map (B.obj.map f.op).hom)
        (V.property.choose_spec.right.map f.op)

end Eigensheaf

/-! ### The inclusion of the eigensheaf -/

section Inclusion

-- Sheaves of commutative rings are sheaves of rings on any site. Without the priority, Mathlib's
-- instances for limit-preserving functors are tried first and leave a universe constraint.
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafCompose_forget₂_commRingCat

/-- On sections, the inclusion of the eigensheaf into `B` is `eigensheaf.coe`. -/
-- Not `@[simp]`, for the reason given at `eigensheaf.coe_map`.
theorem eigenSubmodule_ι_val_app {ι : A ⟶ B} {φ : B ⟶ B} {hφ : ι ≫ φ = ι} {T : C}
    {hT : IsTerminal T} {a : A.obj.obj (op T)} {U : Cᵒᵖ}
    (s : (eigensheaf ι φ hφ hT a).val.obj U) :
    (eigenSubmodule ι φ hφ hT a).ι.val.app U s = eigensheaf.coe s :=
  (rfl)

end Inclusion

end SheafOfModules

end

end TauCeti
