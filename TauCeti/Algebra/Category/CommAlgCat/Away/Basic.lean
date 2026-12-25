/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
import TauCeti.RingTheory.Localization.Away.Gluing

/-!
# Principal localizations of bundled commutative algebras

For a commutative `R`-algebra `A` and `f : A`, this file packages the localization
`A ⟶ A[1/f]` as a morphism of `CommAlgCat R` together with the maps out of it.

## Main declarations

* `CommAlgCat.principalLocalizationMap`: the localization arrow `A ⟶ A[1/f]`, an epimorphism.
* `CommAlgCat.awayLift`: the map out of `A[1/f]` induced by an algebra map sending `f` to a unit;
  `CommAlgCat.existsUnique_principalLocalizationMap_comp_eq_iff` characterizes such maps.
* `CommAlgCat.awayMap`: the map `A[1/f] ⟶ B[1/φ f]` induced by `φ : A ⟶ B`, wrapping
  `IsLocalization.Away.mapₐ`; `CommAlgCat.isPushout_awayMap` shows that the resulting square is
  a pushout.
* `CommAlgCat.awayToAwayRight`, `CommAlgCat.awayToAwayLeft`: the maps `A[1/f] ⟶ A[1/(f g)]` and
  `A[1/g] ⟶ A[1/(f g)]`, forming a pushout square
  (`CommAlgCat.isPushout_awayToAwayRight_awayToAwayLeft`).
  They are Mathlib's `IsLocalization.Away.awayToAwayRight` and `IsLocalization.Away.awayToAwayLeft`
  (`CommAlgCat.awayToAwayRight_toRingHom`, `CommAlgCat.awayToAwayLeft_toRingHom`).
* `TauCeti.CommAlgCat.existsUnique_comp_principalLocalizationMap_eq`: algebra maps into the
  localizations `A[1/fᵢ]` at a family generating the unit ideal that agree on the overlaps glue to
  a unique algebra map into `A`.
* `CommAlgCat.exists_principalLocalizationMap_comp_comp_eq`: an iterated principal localization
  is dominated by a single principal localization.
* `TauCeti.CommAlgCat.exists_restrictScalars_map_principalLocalizationMap_comp_eq`: a map from the
  restriction of scalars of `A` which inverts `a` factors through that of `A[1/a]`.
-/

public section

open CategoryTheory

universe u

namespace CommAlgCat

variable {R : Type u} [CommRing R]

/-- The algebra map `A ⟶ A[1/f]` to the principal localization of `A` at `f`. -/
noncomputable def principalLocalizationMap (A : CommAlgCat.{u} R) (f : A) :
    A ⟶ of R (Localization.Away f) :=
  ofHom (IsScalarTower.toAlgHom R A (Localization.Away f))

/-- The principal localization map acts as the algebra map to the localization. -/
@[simp]
theorem principalLocalizationMap_apply (A : CommAlgCat.{u} R) (f a : A) :
    principalLocalizationMap A f a = algebraMap A (Localization.Away f) a := (rfl)

/-- The underlying algebra map of the principal localization map is the algebra map. -/
@[simp]
theorem principalLocalizationMap_hom_apply (A : CommAlgCat.{u} R) (f a : A) :
    (principalLocalizationMap A f).hom a = algebraMap A (Localization.Away f) a := (rfl)

/-- The underlying ring map of the principal localization map is the algebra map. -/
@[simp]
theorem principalLocalizationMap_hom_toRingHom (A : CommAlgCat.{u} R) (f : A) :
    ((principalLocalizationMap A f).hom : A →+* Localization.Away f) =
      algebraMap A (Localization.Away f) :=
  RingHom.ext (principalLocalizationMap_hom_apply A f)

/-- Two maps out of a principal localization agree if they agree on `A`. -/
theorem away_hom_ext {A B : CommAlgCat.{u} R} {f : A} {g₁ g₂ : of R (Localization.Away f) ⟶ B}
    (h : principalLocalizationMap A f ≫ g₁ = principalLocalizationMap A f ≫ g₂) : g₁ = g₂ := by
  ext x
  exact congr($h x)

instance (A : CommAlgCat.{u} R) (f : A) : Epi (principalLocalizationMap A f) :=
  ⟨fun _ _ h ↦ away_hom_ext h⟩

/-- A map out of `A[1/f]`, precomposed with the localization map, sends `f` to a unit. -/
theorem isUnit_principalLocalizationMap_comp_apply {A B : CommAlgCat.{u} R} (f : A)
    (u : of R (Localization.Away f) ⟶ B) : IsUnit ((principalLocalizationMap A f ≫ u) f) :=
  (IsLocalization.Away.algebraMap_isUnit f).map u.hom

/-- The localization map `A ⟶ A[1/f]` sends `f` to a unit. -/
theorem isUnit_principalLocalizationMap_apply {A : CommAlgCat.{u} R} (f : A) :
    IsUnit (principalLocalizationMap A f f) :=
  IsLocalization.Away.algebraMap_isUnit f

/-- The image of an ideal under the principal localization map is its image under the algebra
map. -/
@[simp]
theorem map_principalLocalizationMap_hom {A : CommAlgCat.{u} R} (f : A) (J : Ideal A) :
    J.map (principalLocalizationMap A f).hom = J.map (algebraMap A (Localization.Away f)) :=
  congrArg (Ideal.map · J) (RingHom.ext (principalLocalizationMap_hom_apply A f))

/-- The map out of `A[1/f]` induced by an algebra map sending `f` to a unit. -/
noncomputable def awayLift {A B : CommAlgCat.{u} R} (f : A) (g : A ⟶ B) (hg : IsUnit (g f)) :
    of R (Localization.Away f) ⟶ B :=
  ofHom (IsLocalization.Away.liftAlgHom (A := R) (S := Localization.Away f) f (f := g.hom) hg)

/-- `awayLift f g hg` extends `g` along the localization map. -/
@[reassoc (attr := simp)]
theorem principalLocalizationMap_awayLift {A B : CommAlgCat.{u} R} (f : A) (g : A ⟶ B)
    (hg : IsUnit (g f)) : principalLocalizationMap A f ≫ awayLift f g hg = g := by
  ext a
  exact IsLocalization.Away.lift_eq f hg a

/-- `awayLift f g hg` acts as `g` on elements of `A`. -/
@[simp]
theorem awayLift_algebraMap {A B : CommAlgCat.{u} R} (f : A) (g : A ⟶ B) (hg : IsUnit (g f))
    (a : A) : awayLift f g hg (algebraMap A (Localization.Away f) a) = g a :=
  IsLocalization.Away.lift_eq f hg a

/-- An algebra map factors through the localization map `A ⟶ A[1/f]`, necessarily uniquely, iff
it sends `f` to a unit. -/
theorem existsUnique_principalLocalizationMap_comp_eq_iff {A B : CommAlgCat.{u} R} (f : A)
    (g : A ⟶ B) : (∃! u : of R (Localization.Away f) ⟶ B, principalLocalizationMap A f ≫ u = g) ↔
      IsUnit (g f) := by
  refine ⟨fun ⟨u, hu, _⟩ ↦ hu ▸ isUnit_principalLocalizationMap_comp_apply f u,
    fun hg ↦ ⟨awayLift f g hg, principalLocalizationMap_awayLift f g hg, fun u hu ↦ ?_⟩⟩
  exact away_hom_ext (by rw [hu, principalLocalizationMap_awayLift])

/-- The map `A[1/f] ⟶ B[1/φ f]` induced by an algebra map `φ : A ⟶ B`. -/
noncomputable def awayMap {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (f : A) :
    of R (Localization.Away f) ⟶ of R (Localization.Away (φ f)) :=
  ofHom (IsLocalization.Away.mapₐ (Localization.Away f) (Localization.Away (φ f)) φ.hom f)

/-- The ring homomorphism underlying `awayMap φ f` is the localization of `φ` at `f`. -/
@[simp]
theorem awayMap_hom_toRingHom {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (f : A) :
    ((awayMap φ f).hom : Localization.Away f →+* Localization.Away (φ f)) =
      Localization.awayMap φ.hom.toRingHom f :=
  RingHom.ext (IsLocalization.Away.mapₐ_apply (Localization.Away f)
    (Localization.Away (φ f)) φ.hom f)

/-- `awayMap φ f` acts as `φ` on elements of `A`. -/
@[simp]
theorem awayMap_algebraMap {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (f a : A) :
    awayMap φ f (algebraMap A (Localization.Away f) a) =
      algebraMap B (Localization.Away (φ f)) (φ a) := by
  rw [awayMap, ConcreteCategory.hom_ofHom, IsLocalization.Away.mapₐ_apply]
  unfold IsLocalization.Away.map
  exact IsLocalization.map_eq _ a

/-- The square from the localization of `A` at `f` to the localization of `B` at `φ f`
commutes: `awayMap φ f` extends `φ` along the localization maps. -/
@[reassoc (attr := simp)]
theorem principalLocalizationMap_comp_awayMap {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (f : A) :
    principalLocalizationMap A f ≫ awayMap φ f = φ ≫ principalLocalizationMap B (φ f) := by
  ext a
  exact awayMap_algebraMap φ f a

/-- Localizing along the identity is the identity. -/
@[simp]
theorem awayMap_id (A : CommAlgCat.{u} R) (f : A) : awayMap (𝟙 A) f = 𝟙 _ :=
  away_hom_ext (by ext a; exact awayMap_algebraMap (𝟙 A) f a)

/-- Localizing along a composite is the composite of the localized maps. -/
@[simp]
theorem awayMap_comp {A B C : CommAlgCat.{u} R} (φ : A ⟶ B) (ψ : B ⟶ C) (f : A) :
    awayMap (φ ≫ ψ) f = awayMap φ f ≫ awayMap ψ (φ f) :=
  away_hom_ext (by
    ext a
    -- The two sides live in `Localization.Away ((φ ≫ ψ) f)` and `Localization.Away (ψ (φ f))`,
    -- which agree only definitionally: rewriting `(φ ≫ ψ) f` with `CommAlgCat.comp_apply` gives an
    -- ill-typed motive, so we unfold the composites by `change` and close the final goal, which
    -- has the same dependent shape, by `rfl`.
    change awayMap (φ ≫ ψ) f (algebraMap A _ a) =
      awayMap ψ (φ f) (awayMap φ f (algebraMap A _ a))
    rw [awayMap_algebraMap, awayMap_algebraMap, awayMap_algebraMap]
    rfl)

/-- The square formed by `φ : A ⟶ B` and the localizations of `A` at `f` and of `B` at `φ f` is
a pushout of commutative `R`-algebras. -/
theorem isPushout_awayMap {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (f : A) :
    IsPushout (principalLocalizationMap A f) φ (awayMap φ f)
      (principalLocalizationMap B (φ f)) := by
  have hu (s : Limits.PushoutCocone (principalLocalizationMap A f) φ) :
      IsUnit (s.inr (φ f)) := by
    rw [← CommAlgCat.comp_apply, ← s.condition]
    exact isUnit_principalLocalizationMap_comp_apply f s.inl
  refine .of_isColimit (Limits.PushoutCocone.IsColimit.mk
    (principalLocalizationMap_comp_awayMap φ f) (fun s ↦ awayLift (φ f) s.inr (hu s))
    (fun s ↦ away_hom_ext ?_) (fun s ↦ by simp) (fun s m _ hm ↦ away_hom_ext (by simp [hm])))
  simp [s.condition]

/-- The map `A[1/f] ⟶ A[1/(f g)]`. -/
noncomputable def awayToAwayRight {A : CommAlgCat.{u} R} (f g : A) :
    of R (Localization.Away f) ⟶ of R (Localization.Away (f * g)) :=
  awayLift f (principalLocalizationMap A (f * g))
    (IsLocalization.Away.isUnit_of_dvd (f * g) (dvd_mul_right f g))

/-- `awayToAwayRight f g` is compatible with the localization maps. -/
@[reassoc (attr := simp)]
theorem principalLocalizationMap_awayToAwayRight {A : CommAlgCat.{u} R} (f g : A) :
    principalLocalizationMap A f ≫ awayToAwayRight f g = principalLocalizationMap A (f * g) :=
  principalLocalizationMap_awayLift _ _ _

/-- `awayToAwayRight f g` sends the image of `a` to the image of `a`. -/
@[simp]
theorem awayToAwayRight_algebraMap {A : CommAlgCat.{u} R} (f g a : A) :
    awayToAwayRight f g (algebraMap A (Localization.Away f) a) =
      algebraMap A (Localization.Away (f * g)) a :=
  awayLift_algebraMap _ _ _ a

/-- The map `A[1/f] ⟶ A[1/(g f)]`. -/
noncomputable def awayToAwayLeft {A : CommAlgCat.{u} R} (f g : A) :
    of R (Localization.Away f) ⟶ of R (Localization.Away (g * f)) :=
  awayLift f (principalLocalizationMap A (g * f))
    (IsLocalization.Away.isUnit_of_dvd (g * f) (dvd_mul_left f g))

/-- `awayToAwayLeft f g` is compatible with the localization maps. -/
@[reassoc (attr := simp)]
theorem principalLocalizationMap_awayToAwayLeft {A : CommAlgCat.{u} R} (f g : A) :
    principalLocalizationMap A f ≫ awayToAwayLeft f g = principalLocalizationMap A (g * f) :=
  principalLocalizationMap_awayLift _ _ _

/-- `awayToAwayLeft f g` sends the image of `a` to the image of `a`. -/
@[simp]
theorem awayToAwayLeft_algebraMap {A : CommAlgCat.{u} R} (f g a : A) :
    awayToAwayLeft f g (algebraMap A (Localization.Away f) a) =
      algebraMap A (Localization.Away (g * f)) a :=
  awayLift_algebraMap _ _ _ a

/-- The overlap map `A[1/f] ⟶ A[1/(f g)]` is `IsLocalization.Away.awayToAwayRight`. -/
theorem awayToAwayRight_toRingHom {A : CommAlgCat.{u} R} (f g : A) :
    (awayToAwayRight f g).hom.toRingHom =
      IsLocalization.Away.awayToAwayRight f g (P := Localization.Away (f * g)) :=
  IsLocalization.ringHom_ext (Submonoid.powers f) <| RingHom.ext fun a ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq]
    exact awayToAwayRight_algebraMap f g a

/-- The overlap map `A[1/g] ⟶ A[1/(f g)]` is `IsLocalization.Away.awayToAwayLeft`. -/
theorem awayToAwayLeft_toRingHom {A : CommAlgCat.{u} R} (f g : A) :
    (awayToAwayLeft g f).hom.toRingHom =
      IsLocalization.Away.awayToAwayLeft g f (P := Localization.Away (f * g)) :=
  IsLocalization.ringHom_ext (Submonoid.powers g) <| RingHom.ext fun a ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq]
    exact awayToAwayLeft_algebraMap g f a

/-- The square formed by the localizations of `A` at `f`, at `g` and at `f g` is a pushout of
commutative `R`-algebras. -/
theorem isPushout_awayToAwayRight_awayToAwayLeft (A : CommAlgCat.{u} R) (f g : A) :
    IsPushout (principalLocalizationMap A f) (principalLocalizationMap A g)
      (awayToAwayRight f g) (awayToAwayLeft g f) := by
  have hu (s : Limits.PushoutCocone (principalLocalizationMap A f)
      (principalLocalizationMap A g)) :
      IsUnit ((principalLocalizationMap A f ≫ s.inl) (f * g)) := by
    rw [map_mul, s.condition]
    refine .mul ?_ (isUnit_principalLocalizationMap_comp_apply g s.inr)
    rw [← s.condition]
    exact isUnit_principalLocalizationMap_comp_apply f s.inl
  have hw : principalLocalizationMap A f ≫ awayToAwayRight f g =
      principalLocalizationMap A g ≫ awayToAwayLeft g f := by
    rw [principalLocalizationMap_awayToAwayRight, principalLocalizationMap_awayToAwayLeft]
  refine IsPushout.of_isColimit (c := Limits.PushoutCocone.mk _ _ hw)
    (Limits.PushoutCocone.IsColimit.mk hw
    (fun s ↦ awayLift (f * g) _ (hu s)) (fun s ↦ away_hom_ext (by simp))
    (fun s ↦ away_hom_ext (by simp [s.condition])) (fun s m hm _ ↦ away_hom_ext ?_))
  rw [principalLocalizationMap_awayLift, ← hm, principalLocalizationMap_awayToAwayRight_assoc]

/-- Localizing `A[1/f]` at a fraction `x` with `x fᵏ = a` factors through the localization of `A`
at any common multiple `h` of `f` and `a`. -/
theorem exists_principalLocalizationMap_comp_comp_eq {A : CommAlgCat.{u} R} {f h a : A}
    {x : Localization.Away f} {k : ℕ}
    (hx : x * algebraMap A (Localization.Away f) (f ^ k) = algebraMap A _ a)
    (hf : f ∣ h) (ha : a ∣ h) :
    ∃ v : of R (Localization.Away x) ⟶ of R (Localization.Away h),
      principalLocalizationMap A f ≫
        principalLocalizationMap (of R (Localization.Away f)) x ≫ v =
          principalLocalizationMap A h := by
  have hu₁ : IsUnit (principalLocalizationMap A h f) := IsLocalization.Away.isUnit_of_dvd h hf
  have hu₂ : IsUnit (awayLift f _ hu₁ x) := by
    have hs := congr(awayLift f _ hu₁ $hx)
    rw [map_mul, awayLift_algebraMap, awayLift_algebraMap] at hs
    have hu : IsUnit (principalLocalizationMap A h a) := IsLocalization.Away.isUnit_of_dvd h ha
    rw [← hs] at hu
    exact isUnit_of_mul_isUnit_left hu
  refine ⟨awayLift (A := of R (Localization.Away f)) x (awayLift f _ hu₁) hu₂, ?_⟩
  rw [principalLocalizationMap_awayLift, principalLocalizationMap_awayLift]

end CommAlgCat

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

variable {R : Type u} [CommRing R]

/-- **Gluing of algebra maps.** If `(fᵢ)` generates the unit ideal of `A`, algebra maps
`gᵢ : B ⟶ A[1/fᵢ]` that agree in every `A[1/(fᵢ fⱼ)]` factor through a unique algebra map
`B ⟶ A`. -/
theorem existsUnique_comp_principalLocalizationMap_eq {A B : CommAlgCat.{u} R} {ι : Type*}
    {f : ι → A} (hf : Ideal.span (Set.range f) = ⊤) (g : ∀ i, B ⟶ of R (Localization.Away (f i)))
    (hg : ∀ i j, g i ≫ awayToAwayRight (f i) (f j) = g j ≫ awayToAwayLeft (f j) (f i)) :
    ∃! t : B ⟶ A, ∀ i, t ≫ principalLocalizationMap A (f i) = g i := by
  -- Elements of `A` glue uniquely from compatible elements of the `A[1/fᵢ]`.
  have glue (x : ∀ i, Localization.Away (f i))
      (hx : ∀ i j, awayToAwayRight (f i) (f j) (x i) = awayToAwayLeft (f j) (f i) (x j)) :
      ∃! a : A, ∀ i, algebraMap A (Localization.Away (f i)) a = x i :=
    IsLocalization.Away.existsUnique_algebraMap_eq_of_span_eq_top
      (Bi := fun i ↦ Localization.Away (f i)) (Bij := fun i j ↦ Localization.Away (f i * f j))
      (ρl := fun i j ↦ (awayToAwayRight (f i) (f j)).hom.toRingHom)
      (ρr := fun i j ↦ (awayToAwayLeft (f j) (f i)).hom.toRingHom)
      (fun _ _ _ ↦ awayToAwayRight_algebraMap _ _ _)
      (fun _ _ _ ↦ awayToAwayLeft_algebraMap _ _ _) hf x hx
  have hinj (a a' : A) (h : ∀ i, algebraMap A (Localization.Away (f i)) a =
      algebraMap A (Localization.Away (f i)) a') : a = a' :=
    (glue _ fun i j ↦ (awayToAwayRight_algebraMap _ _ a).trans
      (awayToAwayLeft_algebraMap _ _ a).symm).unique (fun _ ↦ rfl) fun i ↦ (h i).symm
  choose t ht using fun b ↦ (glue (fun i ↦ g i b) fun i j ↦ congr($(hg i j) b)).exists
  -- The glued map is an algebra map, since its images in every `A[1/fᵢ]` are.
  let T : B →ₐ[R] A :=
    { toFun := t
      map_one' := hinj _ _ fun i ↦ by simp [ht]
      map_mul' x y := hinj _ _ fun i ↦ by simp [ht]
      map_zero' := hinj _ _ fun i ↦ by simp [ht]
      map_add' x y := hinj _ _ fun i ↦ by simp [ht]
      commutes' r := hinj _ _ fun i ↦ by simp [ht, ← IsScalarTower.algebraMap_apply] }
  refine ⟨ofHom T, fun i ↦ ?_, fun t' ht' ↦ ?_⟩
  · ext b
    rw [CommAlgCat.comp_apply, principalLocalizationMap_apply]
    exact ht b i
  · ext b
    refine hinj _ _ fun i ↦ ?_
    rw [← principalLocalizationMap_apply, ← CommAlgCat.comp_apply, ht' i]
    exact (ht b i).symm

/-- Let `A` be an `R`-algebra and `f : R₀ →+* R`. A map of `R₀`-algebras from `A` which inverts an
element `a` of `A` factors through the localization of `A` at `a` over `R`. -/
theorem exists_restrictScalars_map_principalLocalizationMap_comp_eq {R₀ : Type u} [CommRing R₀]
    (f : R₀ →+* R) {A : CommAlgCat.{u} R} {D : CommAlgCat.{u} R₀} (a : A)
    (l : restrictScalarsObj f A ⟶ D) (hl : IsUnit (l.hom a)) :
    ∃ r, (restrictScalars f).map (principalLocalizationMap A a) ≫ r = l := by
  have hr (b : A) : IsLocalization.Away.lift (S := Localization.Away a) a
      (g := (l.hom : A →+* D)) hl (algebraMap A _ b) = l.hom b :=
    IsLocalization.Away.lift_eq a hl b
  refine ⟨restrictScalarsHomMk f (A := of R (Localization.Away a))
    (IsLocalization.Away.lift a (g := (l.hom : A →+* D)) hl) (RingHom.ext fun r ↦ ?_), ?_⟩
  · refine (congrArg _ (IsScalarTower.algebraMap_apply R A _ (f r))).trans ((hr _).trans ?_)
    exact (congrArg l.hom (algebraMap_restrictScalarsObj f A r)).symm.trans (l.hom.commutes r)
  · ext b
    exact (restrictScalarsHomMk_hom_apply f _ _ _).trans
      ((congrArg _ (principalLocalizationMap_hom_apply A a b)).trans (hr b))

end TauCeti.CommAlgCat
