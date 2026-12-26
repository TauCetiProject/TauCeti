/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.VectorBundle.ElementaryModification
public import TauCeti.AlgebraicGeometry.VectorBundle.FrobeniusTwist
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

/-!
# Two-leg shtukas

Let `k` be a finite field with `q` elements, `X` a scheme over `k` (in the applications a smooth
projective curve) and `S` a scheme over `k`. Write `Frob_S` for the `q`-power Frobenius of `S`. A
_two-leg shtuka_ of rank `r` over `S`, with pole `x : S ⟶ X` and zero `y : S ⟶ X`, is a diagram

```text
E₀ --j--> E₁ <--t-- E₂,      (Frob_S × id_X)^* E₀ ≅ E₂,
```

of vector bundles of rank `r` on `S × X`, where `j` and `t` are injective, the cokernel of `j` is a
line bundle on the graph of `x`, and the cokernel of `t` is a line bundle on the graph of `y`. This
is Drinfeld's notion of a right shtuka. The Frobenius acts on `S` and not on `X`: the absolute
Frobenius of `S × X` gives a different moduli problem.

A morphism of shtukas consists of maps of the three bundles commuting with `j`, `t` and the
Frobenius isomorphism. The moduli problem parametrizes shtukas up to isomorphism in this category;
its groupoid of `S`-points over a given pair of legs is `CategoryTheory.Core` of it.

We write the product as `S × X`, following `TauCeti.AlgebraicGeometry.graphSection`.

## Main declarations

* `TauCeti.AlgebraicGeometry.TwoLegShtuka`: two-leg shtukas of rank `r` over `S` with given legs.
* `TauCeti.AlgebraicGeometry.TwoLegShtuka.isoMk`: isomorphisms of shtukas from compatible
  isomorphisms of the three bundles.
* `TauCeti.AlgebraicGeometry.TwoLegShtuka.π₀`, `π₁`, `π₂`: the bundles of a shtuka.
* `TauCeti.AlgebraicGeometry.TwoLegShtuka.ofModifications`: a vector bundle `V` on `X` and two
  elementary modifications, with the same target, of its pullback to `S × X` along the graphs of
  `x` and `y` give a shtuka with pole `x` and zero `y`.

## References

* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002),
  Chapter I, Definitions I.1 and I.2.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}

/-- A **two-leg shtuka** of rank `r` over `S`, with legs `pole zero : S ⟶ X`, is a diagram
`E₀ ⟶ E₁ ⟵ E₂` of vector bundles of rank `r` on `S × X` in which `E₀ ⟶ E₁` is an elementary
modification along the graph of the pole and `E₂ ⟶ E₁` is one along the graph of the zero, together
with an isomorphism `(Frob_S × id_X)^* E₀ ≅ E₂`. Here `ha : Nat.card k = p ^ a` records the
number of elements `q = p ^ a` of the finite field `k`.

The rank of `E₂` is not a field, since it follows from the Frobenius isomorphism
(`TwoLegShtuka.rank₂`). -/
structure TwoLegShtuka (ha : Nat.card k = p ^ a) (pole zero : S ⟶ Over.mk f) (r : ℕ) where
  /-- The source of the modification at the pole. Its Frobenius twist is `E₂`. -/
  E₀ : FiniteLocallyFreeSheaf (pullback S.hom f)
  /-- The common target of the two modifications. -/
  E₁ : FiniteLocallyFreeSheaf (pullback S.hom f)
  /-- The source of the modification at the zero, identified with the Frobenius twist of `E₀`. -/
  E₂ : FiniteLocallyFreeSheaf (pullback S.hom f)
  rank₀ : ∀ z, E₀.rank z = r
  rank₁ : ∀ z, E₁.rank z = r
  /-- The modification `E₀ ⟶ E₁` at the pole. -/
  map₀₁ : E₀ ⟶ E₁
  /-- The modification `E₂ ⟶ E₁` at the zero. -/
  map₂₁ : E₂ ⟶ E₁
  /-- The isomorphism `(Frob_S × id_X)^* E₀ ≅ E₂`. -/
  frobeniusIso :
    (FiniteLocallyFreeSheaf.pullback
      (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).obj E₀ ≅ E₂
  isElementaryModification_map₀₁ :
    map₀₁.hom.IsElementaryModification (graphSection pole)
  isElementaryModification_map₂₁ :
    map₂₁.hom.IsElementaryModification (graphSection zero)

namespace TwoLegShtuka

attribute [simp] rank₀ rank₁

variable {ha : Nat.card k = p ^ a} {pole zero : S ⟶ Over.mk f} {r : ℕ}

/-- The bundle `E₂` of a two-leg shtuka of rank `r` has rank `r`. -/
@[simp]
theorem rank₂ (E : TwoLegShtuka ha pole zero r) (z : ↥(pullback S.hom f)) : E.E₂.rank z = r := by
  rw [← FiniteLocallyFreeSheaf.rank_eq_of_iso
    ((ObjectProperty.ι _).mapIso E.frobeniusIso), FiniteLocallyFreeSheaf.rank_pullback_apply]
  exact E.rank₀ _

instance (E : TwoLegShtuka ha pole zero r) : Mono E.map₀₁ :=
  have := E.isElementaryModification_map₀₁.mono
  (ObjectProperty.ι _).mono_of_mono_map (inferInstanceAs (Mono E.map₀₁.hom))

instance (E : TwoLegShtuka ha pole zero r) : Mono E.map₂₁ :=
  have := E.isElementaryModification_map₂₁.mono
  (ObjectProperty.ι _).mono_of_mono_map (inferInstanceAs (Mono E.map₂₁.hom))

/-- A morphism of two-leg shtukas: maps of the three bundles that commute with the two
modifications and with the Frobenius isomorphisms. -/
@[ext]
structure Hom (E F : TwoLegShtuka ha pole zero r) where
  /-- The map of the bundles `E₀`. -/
  hom₀ : E.E₀ ⟶ F.E₀
  /-- The map of the bundles `E₁`. -/
  hom₁ : E.E₁ ⟶ F.E₁
  /-- The map of the bundles `E₂`. -/
  hom₂ : E.E₂ ⟶ F.E₂
  map₀₁_comm : E.map₀₁ ≫ hom₁ = hom₀ ≫ F.map₀₁ := by cat_disch
  map₂₁_comm : E.map₂₁ ≫ hom₁ = hom₂ ≫ F.map₂₁ := by cat_disch
  frobeniusIso_comm : E.frobeniusIso.hom ≫ hom₂ =
    (FiniteLocallyFreeSheaf.pullback
        (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map hom₀ ≫
      F.frobeniusIso.hom := by cat_disch

attribute [reassoc] Hom.map₀₁_comm Hom.map₂₁_comm Hom.frobeniusIso_comm

instance : Category (TwoLegShtuka ha pole zero r) where
  Hom := Hom
  id E := { hom₀ := 𝟙 _, hom₁ := 𝟙 _, hom₂ := 𝟙 _ }
  comp φ ψ :=
    { hom₀ := φ.hom₀ ≫ ψ.hom₀
      hom₁ := φ.hom₁ ≫ ψ.hom₁
      hom₂ := φ.hom₂ ≫ ψ.hom₂
      map₀₁_comm := by simp [Hom.map₀₁_comm, Hom.map₀₁_comm_assoc]
      map₂₁_comm := by simp [Hom.map₂₁_comm, Hom.map₂₁_comm_assoc]
      frobeniusIso_comm := by simp [Hom.frobeniusIso_comm, Hom.frobeniusIso_comm_assoc] }

/-- Two morphisms of shtukas are equal if they agree on the three bundles. -/
@[ext]
theorem hom_ext {E F : TwoLegShtuka ha pole zero r} {φ ψ : E ⟶ F} (h₀ : φ.hom₀ = ψ.hom₀)
    (h₁ : φ.hom₁ = ψ.hom₁) (h₂ : φ.hom₂ = ψ.hom₂) : φ = ψ :=
  Hom.ext h₀ h₁ h₂

@[simp]
theorem id_hom₀ (E : TwoLegShtuka ha pole zero r) : Hom.hom₀ (𝟙 E) = 𝟙 E.E₀ := (rfl)

@[simp]
theorem id_hom₁ (E : TwoLegShtuka ha pole zero r) : Hom.hom₁ (𝟙 E) = 𝟙 E.E₁ := (rfl)

@[simp]
theorem id_hom₂ (E : TwoLegShtuka ha pole zero r) : Hom.hom₂ (𝟙 E) = 𝟙 E.E₂ := (rfl)

@[simp, reassoc]
theorem comp_hom₀ {E F G : TwoLegShtuka ha pole zero r} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).hom₀ = φ.hom₀ ≫ ψ.hom₀ := (rfl)

@[simp, reassoc]
theorem comp_hom₁ {E F G : TwoLegShtuka ha pole zero r} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).hom₁ = φ.hom₁ ≫ ψ.hom₁ := (rfl)

@[simp, reassoc]
theorem comp_hom₂ {E F G : TwoLegShtuka ha pole zero r} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).hom₂ = φ.hom₂ ≫ ψ.hom₂ := (rfl)

/-- A morphism of shtukas is determined by its component on `E₁`, since `E₀` and `E₂` are
subsheaves of `E₁`. -/
theorem hom_ext_of_hom₁ {E F : TwoLegShtuka ha pole zero r} {φ ψ : E ⟶ F}
    (h : φ.hom₁ = ψ.hom₁) : φ = ψ := by
  ext1
  · rw [← cancel_mono F.map₀₁, ← φ.map₀₁_comm, ← ψ.map₀₁_comm, h]
  · exact h
  · rw [← cancel_mono F.map₂₁, ← φ.map₂₁_comm, ← ψ.map₂₁_comm, h]

variable (ha pole zero r) in
/-- The functor sending a two-leg shtuka to its bundle `E₀`. -/
@[expose, simps]
def π₀ : TwoLegShtuka ha pole zero r ⥤ FiniteLocallyFreeSheaf (pullback S.hom f) where
  obj E := E.E₀
  map φ := φ.hom₀

variable (ha pole zero r) in
/-- The functor sending a two-leg shtuka to its bundle `E₁`. -/
@[expose, simps]
def π₁ : TwoLegShtuka ha pole zero r ⥤ FiniteLocallyFreeSheaf (pullback S.hom f) where
  obj E := E.E₁
  map φ := φ.hom₁

instance : (π₁ ha pole zero r).Faithful where
  map_injective h := hom_ext_of_hom₁ h

variable (ha pole zero r) in
/-- The functor sending a two-leg shtuka to its bundle `E₂`. -/
@[expose, simps]
def π₂ : TwoLegShtuka ha pole zero r ⥤ FiniteLocallyFreeSheaf (pullback S.hom f) where
  obj E := E.E₂
  map φ := φ.hom₂

/-! The components of an isomorphism of shtukas are isomorphisms, with the expected inverses. -/

section

variable {E F : TwoLegShtuka ha pole zero r} (φ : E ⟶ F) [IsIso φ]

instance : IsIso φ.hom₀ := (π₀ ha pole zero r).map_isIso φ

instance : IsIso φ.hom₁ := (π₁ ha pole zero r).map_isIso φ

instance : IsIso φ.hom₂ := (π₂ ha pole zero r).map_isIso φ

@[simp]
theorem inv_hom₀ : (inv φ).hom₀ = inv φ.hom₀ := (π₀ ha pole zero r).map_inv φ

@[simp]
theorem inv_hom₁ : (inv φ).hom₁ = inv φ.hom₁ := (π₁ ha pole zero r).map_inv φ

@[simp]
theorem inv_hom₂ : (inv φ).hom₂ = inv φ.hom₂ := (π₂ ha pole zero r).map_inv φ

end

/-- Isomorphisms of the three bundles of two shtukas that commute with the modifications and with
the Frobenius isomorphisms give an isomorphism of shtukas. -/
@[expose, simps]
def isoMk {E F : TwoLegShtuka ha pole zero r} (e₀ : E.E₀ ≅ F.E₀) (e₁ : E.E₁ ≅ F.E₁)
    (e₂ : E.E₂ ≅ F.E₂) (h : E.map₀₁ ≫ e₁.hom = e₀.hom ≫ F.map₀₁)
    (h' : E.map₂₁ ≫ e₁.hom = e₂.hom ≫ F.map₂₁)
    (hσ : E.frobeniusIso.hom ≫ e₂.hom =
      (FiniteLocallyFreeSheaf.pullback
          (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map e₀.hom ≫
        F.frobeniusIso.hom) :
    E ≅ F where
  hom := { hom₀ := e₀.hom, hom₁ := e₁.hom, hom₂ := e₂.hom }
  inv :=
    { hom₀ := e₀.inv
      hom₁ := e₁.inv
      hom₂ := e₂.inv
      map₀₁_comm := by rw [Iso.eq_inv_comp, ← reassoc_of% h, e₁.hom_inv_id, Category.comp_id]
      map₂₁_comm := by rw [Iso.eq_inv_comp, ← reassoc_of% h', e₁.hom_inv_id, Category.comp_id]
      frobeniusIso_comm := by
        rw [← Functor.mapIso_inv, Iso.eq_inv_comp, Functor.mapIso_hom, ← reassoc_of% hσ,
          e₂.hom_inv_id, Category.comp_id] }

/-- A morphism of shtukas is an isomorphism exactly when it is one on the bundles `E₁`. It is then
one on `E₀`, since `E₀ ⟶ E₁` is a modification along an immersion, and on `E₂` by the Frobenius
isomorphisms. -/
theorem isIso_iff {E F : TwoLegShtuka ha pole zero r} (φ : E ⟶ F) :
    IsIso φ ↔ IsIso φ.hom₁ := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  have : IsImmersion (graphSection pole ≫ pullback.fst S.hom f) := by
    rw [graphSection_fst]
    infer_instance
  have : IsImmersion (graphSection pole) := .of_comp _ (pullback.fst S.hom f)
  have : IsIso φ.hom₀.hom := E.isElementaryModification_map₀₁.isIso_of_isIso
    F.isElementaryModification_map₀₁ ((ObjectProperty.ι _).congr_map φ.map₀₁_comm)
  have : IsIso φ.hom₀ := (ObjectProperty.isIso_hom_iff _).mp this
  have : IsIso (E.frobeniusIso.hom ≫ φ.hom₂) := by
    rw [φ.frobeniusIso_comm]
    infer_instance
  have : IsIso φ.hom₂ := IsIso.of_isIso_comp_left E.frobeniusIso.hom _
  exact (isoMk (asIso φ.hom₀) (asIso φ.hom₁) (asIso φ.hom₂) φ.map₀₁_comm φ.map₂₁_comm
    φ.frobeniusIso_comm).isIso_hom

/-- **Shtukas from a bundle on `X`.** Let `V` be a vector bundle of rank `r` on `X` with pullback
`V_S` to `S × X`, and let `j t : V_S ⟶ E₁` be elementary modifications along the graphs of
`x : S ⟶ X` and `y : S ⟶ X`. As `V_S` is its own Frobenius twist, `j` and `t` form a two-leg shtuka
`V_S ⟶ E₁ ⟵ V_S` with pole `x` and zero `y`. Taking `t = j` gives a shtuka whose legs coincide. -/
@[expose, simps]
def ofModifications (ha : Nat.card k = p ^ a) (x y : S ⟶ Over.mk f) (V : FiniteLocallyFreeSheaf X)
    (hV : ∀ z, V.rank z = r) (E₁ : FiniteLocallyFreeSheaf (pullback S.hom f))
    (hE₁ : ∀ z, E₁.rank z = r)
    (j t : (FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom f)).obj V ⟶ E₁)
    (hj : j.hom.IsElementaryModification (graphSection x))
    (ht : t.hom.IsElementaryModification (graphSection y)) :
    TwoLegShtuka ha x y r where
  E₀ := (FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom f)).obj V
  E₁ := E₁
  E₂ := (FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom f)).obj V
  rank₀ z := (FiniteLocallyFreeSheaf.rank_pullback_apply _ V z).trans (hV _)
  rank₁ := hE₁
  map₀₁ := j
  map₂₁ := t
  frobeniusIso := (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq
    (partialFrobenius_fst (IsPullback.of_hasPullback S.hom f).flip ha)).app V
  isElementaryModification_map₀₁ := hj
  isElementaryModification_map₂₁ := ht

end TwoLegShtuka

end

end TauCeti.AlgebraicGeometry
