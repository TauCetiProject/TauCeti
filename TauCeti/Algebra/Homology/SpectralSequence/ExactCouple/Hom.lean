/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.ExactCouple.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Comparison

/-!
# Morphisms of exact couples

A morphism `f : X ⟶ Y` of exact couples of the same degrees `a`, `b` and `c` consists of maps
`f.homD x : X.D x ⟶ Y.D x` and `f.homE x : X.E x ⟶ Y.E x` commuting with `i`, `j` and `k`. Exact
couples of fixed degrees form a category.

A morphism induces a morphism of derived couples (`TauCeti.ExactCouple.derivedMap`): on `D' = im i`
it is the restriction of `f.homD`, and on `E' = ker d / im d` it is the map induced in homology by
`f.homE`, which commutes with `d = j ∘ k`. This is functorial, so iterating gives morphisms of all
the derived couples (`TauCeti.ExactCouple.iterateMap`), and hence a morphism of the spectral
sequences (`TauCeti.ExactCouple.spectralSequenceMap`), whose component on page `r` is the
component on `E` of the morphism of `(r - 1)`-th derived couples. The spectral sequence of an
exact couple is thus a functor (`TauCeti.ExactCouple.spectralSequenceFunctor`).

A morphism which is an isomorphism on every `E x` induces an isomorphism of spectral sequences
(`TauCeti.ExactCouple.isIso_spectralSequenceMap`), whatever it does on `D`.

## Main declarations

* `TauCeti.ExactCouple.Hom`: morphisms of exact couples, and the category of exact couples.
* `TauCeti.ExactCouple.isoMk`: an isomorphism of exact couples from isomorphisms of the components.
* `TauCeti.ExactCouple.derivedMap`, `TauCeti.ExactCouple.derivedFunctor`: the derived couple as
  a functor.
* `TauCeti.ExactCouple.iterateMap`, `TauCeti.ExactCouple.iterateFunctor`: the iterated derived
  couples as functors.
* `TauCeti.ExactCouple.spectralSequenceMap`, `TauCeti.ExactCouple.spectralSequenceFunctor`: the
  spectral sequence of an exact couple as a functor.

## References

* W. S. Massey, *Exact couples in algebraic topology I, II*, Ann. of Math. 56 (1952).
-/

public noncomputable section

namespace TauCeti

open CategoryTheory Category Limits Preadditive

universe v u

namespace ExactCouple

variable {C : Type u} [Category.{v} C]

section HasZeroMorphisms

variable [HasZeroMorphisms C] {κ : Type*} [Add κ] {a b c : κ}

/-- A morphism of exact couples of the same degrees: maps `homD x : D x ⟶ D' x` and
`homE x : E x ⟶ E' x` commuting with the maps `i`, `j` and `k`. -/
@[ext]
structure Hom (X Y : ExactCouple C a b c) where
  /-- The component `X.D x ⟶ Y.D x`. -/
  homD (x : κ) : X.D x ⟶ Y.D x
  /-- The component `X.E x ⟶ Y.E x`. -/
  homE (x : κ) : X.E x ⟶ Y.E x
  comm_i ⦃x y : κ⦄ (h : x + a = y) : homD x ≫ Y.i h = X.i h ≫ homD y := by cat_disch
  comm_j ⦃x y : κ⦄ (h : x + b = y) : homD x ≫ Y.j h = X.j h ≫ homE y := by cat_disch
  comm_k ⦃x y : κ⦄ (h : x + c = y) : homE x ≫ Y.k h = X.k h ≫ homD y := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm_i Hom.comm_j Hom.comm_k

instance : Category (ExactCouple C a b c) where
  Hom := Hom
  id _ := { homD _ := 𝟙 _, homE _ := 𝟙 _ }
  comp f g := { homD x := f.homD x ≫ g.homD x, homE x := f.homE x ≫ g.homE x }

variable {X Y Z : ExactCouple C a b c}

@[ext]
lemma hom_ext {f g : X ⟶ Y} (hD : ∀ x, f.homD x = g.homD x) (hE : ∀ x, f.homE x = g.homE x) :
    f = g :=
  Hom.ext (funext hD) (funext hE)

@[simp]
lemma id_homD (x : κ) : Hom.homD (𝟙 X) x = 𝟙 _ :=
  rfl

@[simp]
lemma id_homE (x : κ) : Hom.homE (𝟙 X) x = 𝟙 _ :=
  rfl

@[reassoc, simp]
lemma comp_homD (f : X ⟶ Y) (g : Y ⟶ Z) (x : κ) :
    (f ≫ g).homD x = f.homD x ≫ g.homD x :=
  rfl

@[reassoc, simp]
lemma comp_homE (f : X ⟶ Y) (g : Y ⟶ Z) (x : κ) :
    (f ≫ g).homE x = f.homE x ≫ g.homE x :=
  rfl

/-- A morphism of exact couples commutes with the differentials `d = j ∘ k`. -/
@[reassoc (attr := simp)]
lemma Hom.comm_d (f : X ⟶ Y) ⦃x y : κ⦄ (h : x + c + b = y) :
    f.homE x ≫ Y.d h = X.d h ≫ f.homE y := by
  rw [X.d_eq h rfl h, Y.d_eq h rfl h]
  simp

instance (f : X ⟶ Y) [IsIso f] (x : κ) : IsIso (f.homD x) :=
  ⟨(inv f).homD x, by simp [← comp_homD], by simp [← comp_homD]⟩

instance (f : X ⟶ Y) [IsIso f] (x : κ) : IsIso (f.homE x) :=
  ⟨(inv f).homE x, by simp [← comp_homE], by simp [← comp_homE]⟩

/-- An isomorphism of exact couples, from isomorphisms of the components commuting with `i`, `j`
and `k`. -/
def isoMk (eD : ∀ x, X.D x ≅ Y.D x) (eE : ∀ x, X.E x ≅ Y.E x)
    (comm_i : ∀ ⦃x y : κ⦄ (h : x + a = y), (eD x).hom ≫ Y.i h = X.i h ≫ (eD y).hom := by
      cat_disch)
    (comm_j : ∀ ⦃x y : κ⦄ (h : x + b = y), (eD x).hom ≫ Y.j h = X.j h ≫ (eE y).hom := by
      cat_disch)
    (comm_k : ∀ ⦃x y : κ⦄ (h : x + c = y), (eE x).hom ≫ Y.k h = X.k h ≫ (eD y).hom := by
      cat_disch) :
    X ≅ Y where
  hom := { homD x := (eD x).hom, homE x := (eE x).hom, comm_i, comm_j, comm_k }
  inv :=
    { homD x := (eD x).inv
      homE x := (eE x).inv
      comm_i x y h := by rw [Iso.inv_comp_eq, reassoc_of% comm_i, Iso.hom_inv_id, comp_id]
      comm_j x y h := by rw [Iso.inv_comp_eq, reassoc_of% comm_j, Iso.hom_inv_id, comp_id]
      comm_k x y h := by rw [Iso.inv_comp_eq, reassoc_of% comm_k, Iso.hom_inv_id, comp_id] }

section isoMk

variable (eD : ∀ x, X.D x ≅ Y.D x) (eE : ∀ x, X.E x ≅ Y.E x)
  (comm_i : ∀ ⦃x y : κ⦄ (h : x + a = y), (eD x).hom ≫ Y.i h = X.i h ≫ (eD y).hom)
  (comm_j : ∀ ⦃x y : κ⦄ (h : x + b = y), (eD x).hom ≫ Y.j h = X.j h ≫ (eE y).hom)
  (comm_k : ∀ ⦃x y : κ⦄ (h : x + c = y), (eE x).hom ≫ Y.k h = X.k h ≫ (eD y).hom)

@[simp]
lemma isoMk_hom_homD (x : κ) : (isoMk eD eE comm_i comm_j comm_k).hom.homD x = (eD x).hom :=
  (rfl)

@[simp]
lemma isoMk_hom_homE (x : κ) : (isoMk eD eE comm_i comm_j comm_k).hom.homE x = (eE x).hom :=
  (rfl)

@[simp]
lemma isoMk_inv_homD (x : κ) : (isoMk eD eE comm_i comm_j comm_k).inv.homD x = (eD x).inv :=
  (rfl)

@[simp]
lemma isoMk_inv_homE (x : κ) : (isoMk eD eE comm_i comm_j comm_k).inv.homE x = (eE x).inv :=
  (rfl)

end isoMk

/-- A morphism of exact couples is an isomorphism when all its components are. -/
lemma isIso_of_isIso (f : X ⟶ Y) [∀ x, IsIso (f.homD x)] [∀ x, IsIso (f.homE x)] : IsIso f :=
  (isoMk (fun x ↦ asIso (f.homD x)) (fun x ↦ asIso (f.homE x)) f.comm_i f.comm_j
    f.comm_k).isIso_hom

/-- A morphism of exact couples is an isomorphism exactly when all its components are. -/
lemma isIso_iff (f : X ⟶ Y) : IsIso f ↔ (∀ x, IsIso (f.homD x)) ∧ ∀ x, IsIso (f.homE x) := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ isIso_of_isIso f⟩

/-- The morphism `X.ofDegreeEq hb ⟶ Y.ofDegreeEq hb` with the same components as `f`. -/
def ofDegreeEqMap (f : X ⟶ Y) {b' : κ} (hb : b = b') : X.ofDegreeEq hb ⟶ Y.ofDegreeEq hb where
  homD := f.homD
  homE := f.homE
  comm_i _ _ h := f.comm_i h
  comm_j _ _ _ := f.comm_j _
  comm_k _ _ h := f.comm_k h

@[simp]
lemma ofDegreeEqMap_homD (f : X ⟶ Y) {b' : κ} (hb : b = b') (x : κ) :
    (ofDegreeEqMap f hb).homD x = f.homD x :=
  (rfl)

@[simp]
lemma ofDegreeEqMap_homE (f : X ⟶ Y) {b' : κ} (hb : b = b') (x : κ) :
    (ofDegreeEqMap f hb).homE x = f.homE x :=
  (rfl)

end HasZeroMorphisms

section Abelian

variable [Abelian C] {κ : Type*} [AddCommGroup κ] {a b c : κ} {X Y Z : ExactCouple C a b c}

/-! ### The morphism of derived couples -/

/-- The morphism `X.derivedD y ⟶ Y.derivedD y` of images of `i` induced by a morphism of exact
couples: the restriction of `f.homD y`. -/
def derivedDMap (f : X ⟶ Y) (y : κ) : X.derivedD y ⟶ Y.derivedD y :=
  Abelian.monoLift (Y.derivedDι y) (X.derivedDι y ≫ f.homD y) (by
    rw [← cancel_epi (X.toDerivedD (sub_add_cancel y a))]
    simp [← f.comm_i_assoc])

@[reassoc (attr := simp)]
lemma derivedDMap_ι (f : X ⟶ Y) (y : κ) :
    derivedDMap f y ≫ Y.derivedDι y = X.derivedDι y ≫ f.homD y :=
  Abelian.monoLift_comp _ _ _

@[reassoc (attr := simp)]
lemma toDerivedD_comp_derivedDMap (f : X ⟶ Y) ⦃x y : κ⦄ (h : x + a = y) :
    X.toDerivedD h ≫ derivedDMap f y = f.homD x ≫ Y.toDerivedD h := by
  simp [← cancel_mono (Y.derivedDι y)]

/-- The morphism `X.shortComplex y ⟶ Y.shortComplex y` of short complexes of differentials
`d = j ∘ k` induced by a morphism of exact couples. -/
def shortComplexMap (f : X ⟶ Y) (y : κ) : X.shortComplex y ⟶ Y.shortComplex y where
  τ₁ := f.homE _
  τ₂ := f.homE y
  τ₃ := f.homE _

@[simp]
lemma shortComplexMap_τ₁ (f : X ⟶ Y) (y : κ) : (shortComplexMap f y).τ₁ = f.homE (y - (c + b)) :=
  (rfl)

@[simp]
lemma shortComplexMap_τ₂ (f : X ⟶ Y) (y : κ) : (shortComplexMap f y).τ₂ = f.homE y :=
  (rfl)

@[simp]
lemma shortComplexMap_τ₃ (f : X ⟶ Y) (y : κ) : (shortComplexMap f y).τ₃ = f.homE (y + (c + b)) :=
  (rfl)

/-- The morphism `X.derivedE y ⟶ Y.derivedE y` of homologies of `d` induced by a morphism of
exact couples. -/
def derivedEMap (f : X ⟶ Y) (y : κ) : X.derivedE y ⟶ Y.derivedE y :=
  ShortComplex.homologyMap (shortComplexMap f y)

@[reassoc (attr := simp)]
lemma homologyπ_derivedEMap (f : X ⟶ Y) (y : κ) :
    (X.shortComplex y).homologyπ ≫ derivedEMap f y =
      ShortComplex.cyclesMap (shortComplexMap f y) ≫ (Y.shortComplex y).homologyπ :=
  ShortComplex.homologyπ_naturality _

@[reassoc (attr := simp)]
lemma derivedDMap_comp_derivedI (f : X ⟶ Y) ⦃x y : κ⦄ (h : x + a = y) :
    derivedDMap f x ≫ Y.derivedI h = X.derivedI h ≫ derivedDMap f y := by
  simp [← cancel_mono (Y.derivedDι y)]

@[reassoc (attr := simp)]
lemma derivedDMap_comp_derivedJ (f : X ⟶ Y) {b' : κ} (hb : b' + a = b) ⦃x y : κ⦄
    (h : x + b' = y) :
    derivedDMap f x ≫ Y.derivedJ hb h = X.derivedJ hb h ≫ derivedEMap f y := by
  have hxy : x - a + b = y := by rw [← h, ← hb]; abel
  rw [← cancel_epi (X.toDerivedD (sub_add_cancel x a))]
  simp [Y.toDerivedD_comp_derivedJ hb _ h hxy, X.toDerivedD_comp_derivedJ_assoc hb _ h hxy,
    ShortComplex.comp_liftCycles_assoc]

@[reassoc (attr := simp)]
lemma derivedEMap_comp_derivedK (f : X ⟶ Y) ⦃x y : κ⦄ (h : x + c = y) :
    derivedEMap f x ≫ Y.derivedK h = X.derivedK h ≫ derivedDMap f y := by
  rw [← cancel_epi (X.shortComplex x).homologyπ, ← cancel_mono (Y.derivedDι y)]
  simp

/-- The morphism of derived couples induced by a morphism of exact couples: the restriction of
`f.homD` to the images of `i`, and the map induced by `f.homE` on the homology of `d`. -/
def derivedMap (f : X ⟶ Y) (b' : κ) (hb : b' + a = b) : X.derived b' hb ⟶ Y.derived b' hb where
  homD := derivedDMap f
  homE := derivedEMap f
  comm_i _ _ h := derivedDMap_comp_derivedI f h
  comm_j _ _ h := derivedDMap_comp_derivedJ f hb h
  comm_k _ _ h := derivedEMap_comp_derivedK f h

@[simp]
lemma derivedMap_homD (f : X ⟶ Y) (b' : κ) (hb : b' + a = b) (y : κ) :
    (derivedMap f b' hb).homD y = derivedDMap f y :=
  (rfl)

@[simp]
lemma derivedMap_homE (f : X ⟶ Y) (b' : κ) (hb : b' + a = b) (y : κ) :
    (derivedMap f b' hb).homE y = derivedEMap f y :=
  (rfl)

@[simp]
lemma derivedDMap_id (y : κ) : derivedDMap (𝟙 X) y = 𝟙 _ := by
  simp [← cancel_mono (X.derivedDι y)]

@[reassoc, simp]
lemma derivedDMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (y : κ) :
    derivedDMap (f ≫ g) y = derivedDMap f y ≫ derivedDMap g y := by
  simp [← cancel_mono (Z.derivedDι y)]

@[simp]
lemma shortComplexMap_id (y : κ) : shortComplexMap (𝟙 X) y = 𝟙 _ := by
  ext <;> simp

@[reassoc, simp]
lemma shortComplexMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (y : κ) :
    shortComplexMap (f ≫ g) y = shortComplexMap f y ≫ shortComplexMap g y := by
  ext <;> simp

@[simp]
lemma derivedEMap_id (y : κ) : derivedEMap (𝟙 X) y = 𝟙 _ := by
  simp [derivedEMap]

@[reassoc, simp]
lemma derivedEMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (y : κ) :
    derivedEMap (f ≫ g) y = derivedEMap f y ≫ derivedEMap g y := by
  simp [derivedEMap, ShortComplex.homologyMap_comp]

@[simp]
lemma derivedMap_id (b' : κ) (hb : b' + a = b) : derivedMap (𝟙 X) b' hb = 𝟙 _ := by
  ext <;> simp

@[reassoc, simp]
lemma derivedMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (b' : κ) (hb : b' + a = b) :
    derivedMap (f ≫ g) b' hb = derivedMap f b' hb ≫ derivedMap g b' hb := by
  ext <;> simp

variable (C a b c) in
/-- The derived couple, as a functor from exact couples of degrees `a`, `b`, `c` to exact couples
of degrees `a`, `b'`, `c`, where `b' + a = b`. -/
@[expose, simps]
def derivedFunctor (b' : κ) (hb : b' + a = b) : ExactCouple C a b c ⥤ ExactCouple C a b' c where
  obj X := X.derived b' hb
  map f := derivedMap f b' hb

/-! ### Iterated derived couples -/

/-- The morphism of `n`-th derived couples induced by a morphism of exact couples. -/
def iterateMap (f : X ⟶ Y) : (n : ℕ) → (X.iterate n ⟶ Y.iterate n)
  | 0 => ofDegreeEqMap f _
  | n + 1 => derivedMap (iterateMap f n) _ _

@[simp]
lemma iterateMap_zero_homD (f : X ⟶ Y) (x : κ) : (iterateMap f 0).homD x = f.homD x :=
  (rfl)

@[simp]
lemma iterateMap_zero_homE (f : X ⟶ Y) (x : κ) : (iterateMap f 0).homE x = f.homE x :=
  (rfl)

lemma iterateMap_succ (f : X ⟶ Y) (n : ℕ) :
    iterateMap f (n + 1) = derivedMap (iterateMap f n) _ (by rw [succ_nsmul]; abel) :=
  (rfl)

@[simp]
lemma iterateMap_id (n : ℕ) : iterateMap (𝟙 X) n = 𝟙 _ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [iterateMap_succ, ih]
    exact derivedMap_id _ _

@[reassoc, simp]
lemma iterateMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    iterateMap (f ≫ g) n = iterateMap f n ≫ iterateMap g n := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [iterateMap_succ, ih]
    exact derivedMap_comp _ _ _ _

/-- Under the identification `TauCeti.ExactCouple.iterate_E_eq_derivedE` of `E` of the `m`-th
derived couple with `E'` of the `n`-th one, for `n + 1 = m`, the morphism of `m`-th derived couples
is the morphism `TauCeti.ExactCouple.derivedEMap` of the `n`-th one. -/
lemma eqToHom_comp_iterateMap_homE (f : X ⟶ Y) ⦃n m : ℕ⦄ (h : n + 1 = m) (y : κ) :
    eqToHom (X.iterate_E_eq_derivedE h y).symm ≫ (iterateMap f m).homE y =
      derivedEMap (iterateMap f n) y ≫ eqToHom (Y.iterate_E_eq_derivedE h y).symm := by
  subst h
  rw [iterateMap_succ]
  -- After `subst`, both `eqToHom` are identities by definition, though not syntactically so.
  exact (id_comp _).trans (comp_id _).symm

variable (C a b c) in
/-- The `n`-th derived couple, as a functor. -/
@[expose, simps]
def iterateFunctor (n : ℕ) : ExactCouple C a b c ⥤ ExactCouple C a (b - n • a) c where
  obj X := X.iterate n
  map f := iterateMap f n

/-! ### The morphism of spectral sequences -/

/-- The morphism of complexes `X.eComplex v hv ⟶ Y.eComplex v hv` of differentials `d` induced by
a morphism of exact couples. -/
def eComplexMap (f : X ⟶ Y) (v : κ) (hv : c + b = v) : X.eComplex v hv ⟶ Y.eComplex v hv where
  f := f.homE
  comm' x y h := by
    have h' : x + c + b = y := by rw [add_assoc, hv]; exact h
    rw [X.eComplex_d v hv h h', Y.eComplex_d v hv h h']
    exact f.comm_d h'

@[simp]
lemma eComplexMap_f (f : X ⟶ Y) (v : κ) (hv : c + b = v) (x : κ) :
    (eComplexMap f v hv).f x = f.homE x :=
  (rfl)

/-- The map from the cycles of `TauCeti.ExactCouple.eComplex` to the cycles of
`TauCeti.ExactCouple.shortComplex` commutes with the maps induced by a morphism of exact couples. -/
@[reassoc]
lemma cyclesMap_eComplexMap_comp_liftCycles (f : X ⟶ Y) (v : κ) (hv : c + b = v) (y : κ) :
    HomologicalComplex.cyclesMap (eComplexMap f v hv) y ≫
        (Y.shortComplex y).liftCycles ((Y.eComplex v hv).iCycles y)
          (Y.eComplex_iCycles_comp_shortComplex_g v hv y) =
      (X.shortComplex y).liftCycles ((X.eComplex v hv).iCycles y)
          (X.eComplex_iCycles_comp_shortComplex_g v hv y) ≫
        ShortComplex.cyclesMap (shortComplexMap f y) := by
  rw [← cancel_mono (Y.shortComplex y).iCycles]
  simp only [assoc, ShortComplex.cyclesMap_i, shortComplexMap_τ₂]
  -- The cycles of `eComplex` and of `shortComplex` live over objects that agree only up to
  -- unfolding `eComplex`, so `rw` cannot match `liftCycles_i` here; these terms are checked up to
  -- definitional equality instead.
  exact (congrArg (_ ≫ ·) ((Y.shortComplex y).liftCycles_i _ _)).trans
    ((HomologicalComplex.cyclesMap_i _ _).trans ((X.shortComplex y).liftCycles_i_assoc _ _ _).symm)

/-- The isomorphism `TauCeti.ExactCouple.eComplexHomologyIso` is natural. -/
@[reassoc (attr := simp)]
lemma homologyMap_eComplexMap_comp_eComplexHomologyIso_hom (f : X ⟶ Y) (v : κ) (hv : c + b = v)
    (y : κ) :
    HomologicalComplex.homologyMap (eComplexMap f v hv) y ≫ (Y.eComplexHomologyIso v hv y).hom =
      (X.eComplexHomologyIso v hv y).hom ≫ derivedEMap f y := by
  rw [← cancel_epi ((X.eComplex v hv).homologyπ y)]
  simp only [HomologicalComplex.homologyπ_naturality_assoc, homologyπ_comp_eComplexHomologyIso_hom,
    homologyπ_comp_eComplexHomologyIso_hom_assoc, homologyπ_derivedEMap,
    cyclesMap_eComplexMap_comp_liftCycles_assoc]

/-- The commutation of the morphisms of pages of `TauCeti.ExactCouple.spectralSequenceMap` with
the isomorphisms from the homology of a page to the next page. -/
private lemma homologyMap_eComplexMap_comp_eComplexHomologyIso_hom_comp_eqToHom (f : X ⟶ Y)
    ⦃n m : ℕ⦄ (h : n + 1 = m) (v : κ) (hv : c + (b - n • a) = v) (y : κ) :
    HomologicalComplex.homologyMap (eComplexMap (iterateMap f n) v hv) y ≫
        ((Y.iterate n).eComplexHomologyIso v hv y).hom ≫
          eqToHom (Y.iterate_E_eq_derivedE h y).symm =
      (((X.iterate n).eComplexHomologyIso v hv y).hom ≫
        eqToHom (X.iterate_E_eq_derivedE h y).symm) ≫ (iterateMap f m).homE y := by
  rw [homologyMap_eComplexMap_comp_eComplexHomologyIso_hom_assoc, assoc,
    eqToHom_comp_iterateMap_homE f h y]

/-- The morphism of spectral sequences induced by a morphism of exact couples: on the page `r`, it
is the morphism of complexes induced by the morphism of `(r - 1)`-th derived couples. -/
def spectralSequenceMap (f : X ⟶ Y) : X.spectralSequence ⟶ Y.spectralSequence where
  hom r hr := eComplexMap (iterateMap f (r - 1).toNat) (c + b - (r - 1) • a)
    (add_sub_toNat_smul_eq r hr)
  comm r r' y hrr' hr := homologyMap_eComplexMap_comp_eComplexHomologyIso_hom_comp_eqToHom f
    (n := (r - 1).toNat) (m := (r' - 1).toNat) (by omega) (c + b - (r - 1) • a)
    (add_sub_toNat_smul_eq r hr) y

@[simp]
lemma spectralSequenceMap_hom_f (f : X ⟶ Y) (r : ℤ) (hr : 1 ≤ r) (y : κ) :
    ((spectralSequenceMap f).hom r hr).f y = (iterateMap f (r - 1).toNat).homE y :=
  (rfl)

/-- On the first page, the morphism of spectral sequences induced by a morphism of exact couples is
its component on `E`. -/
lemma spectralSequenceMap_hom_one_f (f : X ⟶ Y) (y : κ) :
    ((spectralSequenceMap f).hom 1).f y = f.homE y :=
  (rfl)

@[simp]
lemma spectralSequenceMap_id : spectralSequenceMap (𝟙 X) = 𝟙 _ := by
  ext r hr y
  simp

@[reassoc, simp]
lemma spectralSequenceMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    spectralSequenceMap (f ≫ g) = spectralSequenceMap f ≫ spectralSequenceMap g := by
  ext r hr y
  simp

variable (C a b c) in
/-- The spectral sequence of an exact couple, as a functor. -/
@[expose, simps]
def spectralSequenceFunctor :
    ExactCouple C a b c ⥤
      SpectralSequence C (fun r ↦ ComplexShape.up' (c + b - (r - 1) • a)) 1 where
  obj X := X.spectralSequence
  map f := spectralSequenceMap f

/-- A morphism of exact couples which is an isomorphism on every `E x` induces an isomorphism of
spectral sequences. -/
lemma isIso_spectralSequenceMap (f : X ⟶ Y) [∀ x, IsIso (f.homE x)] :
    IsIso (spectralSequenceMap f) :=
  SpectralSequence.Hom.isIso_of_isIso_hom_f _ fun y ↦ by
    rw [spectralSequenceMap_hom_one_f]
    exact inferInstanceAs (IsIso (f.homE y))

end Abelian

end ExactCouple

end TauCeti
