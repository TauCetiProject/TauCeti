/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Frobenius.GroupScheme
public import TauCeti.AlgebraicGeometry.VectorBundle.ElementaryModification
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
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
* `TauCeti.AlgebraicGeometry.TwoLegShtuka.forget₀`, `forget₁`, `forget₂`: the bundles of a shtuka.
* `TauCeti.AlgebraicGeometry.TwoLegShtuka.ofModification`: a vector bundle `V` on `X` and an
  elementary modification of its pullback to `S × X` along the graph of `x` give a shtuka whose two
  legs are both `x`.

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
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {S : Over (Spec (.of k))}

namespace TwoLegShtuka

/-- The morphism `φ × id_X : S' × X ⟶ S × X` induced by a morphism `φ : S' ⟶ S` over `k`. It is the
value on `φ` of the functor `Over.pullback f` (`baseChangeMap_def`), named so that simplification
does not expand it into a `pullback.lift` inside pullback functors. -/
def baseChangeMap {S' S : Over (Spec (.of k))} (φ : S' ⟶ S) :
    pullback S'.hom f ⟶ pullback S.hom f :=
  ((Over.pullback f).map φ).left

/-- The morphism `φ × id_X` is the value on `φ` of the base change functor `S ↦ S × X`, the form in
which it appears in the API of `graphSection`. -/
theorem baseChangeMap_def {S' S : Over (Spec (.of k))} (φ : S' ⟶ S) :
    baseChangeMap f φ = ((Over.pullback f).map φ).left :=
  (rfl)

@[reassoc (attr := simp)]
theorem baseChangeMap_fst {S' S : Over (Spec (.of k))} (φ : S' ⟶ S) :
    baseChangeMap f φ ≫ pullback.fst S.hom f = pullback.fst S'.hom f ≫ φ.left := by
  simp [baseChangeMap]

@[reassoc (attr := simp)]
theorem baseChangeMap_snd {S' S : Over (Spec (.of k))} (φ : S' ⟶ S) :
    baseChangeMap f φ ≫ pullback.snd S.hom f = pullback.snd S'.hom f := by
  simp [baseChangeMap]

@[simp]
theorem baseChangeMap_id (S : Over (Spec (.of k))) : baseChangeMap f (𝟙 S) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp

@[reassoc]
theorem baseChangeMap_comp {S'' S' S : Over (Spec (.of k))} (ψ : S'' ⟶ S') (φ : S' ⟶ S) :
    baseChangeMap f (ψ ≫ φ) = baseChangeMap f ψ ≫ baseChangeMap f φ := by
  apply pullback.hom_ext <;> simp

/-- The endomorphism `Frob_S × id_X` of `S × X`, for the `q`-power Frobenius `Frob_S` of `S`. -/
abbrev frobeniusMap (ha : Nat.card k = p ^ a) (S : Over (Spec (.of k))) :
    pullback S.hom f ⟶ pullback S.hom f :=
  baseChangeMap f (qPowerFrobeniusOver k a ha S)

end TwoLegShtuka

variable {f}

/-- A **two-leg shtuka** of rank `r` over `S`, with legs `pole zero : S ⟶ X`, is a diagram
`E₀ ⟶ E₁ ⟵ E₂` of vector bundles of rank `r` on `S × X` in which `E₀ ⟶ E₁` is an elementary
modification along the graph of the pole and `E₂ ⟶ E₁` is one along the graph of the zero, together
with an isomorphism `(Frob_S × id_X)^* E₀ ≅ E₂`. Here `ha : Nat.card k = p ^ a` records the
number of elements `q = p ^ a` of the finite field `k`.

The rank of `E₂` is not a field, since it follows from the Frobenius isomorphism
(`TwoLegShtuka.rank₂`). -/
structure TwoLegShtuka (ha : Nat.card k = p ^ a) (pole zero : S ⟶ Over.mk f) (r : ℕ) where
  /-- The bundle `E` whose Frobenius twist is modified. -/
  E₀ : FiniteLocallyFreeSheaf (pullback S.hom f)
  /-- The common upper modification `E'` of `E₀` and of its Frobenius twist. -/
  E₁ : FiniteLocallyFreeSheaf (pullback S.hom f)
  /-- The bundle `E''`, identified with the Frobenius twist of `E₀`. -/
  E₂ : FiniteLocallyFreeSheaf (pullback S.hom f)
  rank₀ : ∀ z, E₀.rank z = r
  rank₁ : ∀ z, E₁.rank z = r
  /-- The modification `E₀ ⟶ E₁` at the pole. -/
  poleMap : E₀ ⟶ E₁
  /-- The modification `E₂ ⟶ E₁` at the zero. -/
  zeroMap : E₂ ⟶ E₁
  /-- The isomorphism `(Frob_S × id_X)^* E₀ ≅ E₂`. -/
  frobeniusIso :
    (FiniteLocallyFreeSheaf.pullback (TwoLegShtuka.frobeniusMap f ha S)).obj E₀ ≅ E₂
  isElementaryModification_poleMap :
    Scheme.Modules.IsElementaryModification (graphSection pole) poleMap.hom
  isElementaryModification_zeroMap :
    Scheme.Modules.IsElementaryModification (graphSection zero) zeroMap.hom

namespace TwoLegShtuka

variable {ha : Nat.card k = p ^ a} {pole zero : S ⟶ Over.mk f} {r : ℕ}

/-- The bundle `E₂` of a two-leg shtuka of rank `r` has rank `r`. -/
theorem rank₂ (E : TwoLegShtuka ha pole zero r) (z : ↥(pullback S.hom f)) : E.E₂.rank z = r := by
  rw [← FiniteLocallyFreeSheaf.rank_eq_of_iso
    ((ObjectProperty.ι _).mapIso E.frobeniusIso), FiniteLocallyFreeSheaf.rank_pullback_apply]
  exact E.rank₀ _

instance (E : TwoLegShtuka ha pole zero r) : Mono E.poleMap :=
  have := E.isElementaryModification_poleMap.mono
  (ObjectProperty.ι _).mono_of_mono_map (inferInstanceAs (Mono E.poleMap.hom))

instance (E : TwoLegShtuka ha pole zero r) : Mono E.zeroMap :=
  have := E.isElementaryModification_zeroMap.mono
  (ObjectProperty.ι _).mono_of_mono_map (inferInstanceAs (Mono E.zeroMap.hom))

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
  poleMap_comm : E.poleMap ≫ hom₁ = hom₀ ≫ F.poleMap := by cat_disch
  zeroMap_comm : E.zeroMap ≫ hom₁ = hom₂ ≫ F.zeroMap := by cat_disch
  frobeniusIso_comm : E.frobeniusIso.hom ≫ hom₂ =
    (FiniteLocallyFreeSheaf.pullback (frobeniusMap f ha S)).map hom₀ ≫ F.frobeniusIso.hom := by
      cat_disch

attribute [reassoc] Hom.poleMap_comm Hom.zeroMap_comm Hom.frobeniusIso_comm

instance : Category (TwoLegShtuka ha pole zero r) where
  Hom := Hom
  id E := { hom₀ := 𝟙 _, hom₁ := 𝟙 _, hom₂ := 𝟙 _ }
  comp φ ψ :=
    { hom₀ := φ.hom₀ ≫ ψ.hom₀
      hom₁ := φ.hom₁ ≫ ψ.hom₁
      hom₂ := φ.hom₂ ≫ ψ.hom₂
      poleMap_comm := by simp [Hom.poleMap_comm, Hom.poleMap_comm_assoc]
      zeroMap_comm := by simp [Hom.zeroMap_comm, Hom.zeroMap_comm_assoc]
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
  · rw [← cancel_mono F.poleMap, ← φ.poleMap_comm, ← ψ.poleMap_comm, h]
  · exact h
  · rw [← cancel_mono F.zeroMap, ← φ.zeroMap_comm, ← ψ.zeroMap_comm, h]

variable (ha pole zero r) in
/-- The functor sending a two-leg shtuka to its bundle `E₀`. -/
@[expose, simps]
def forget₀ : TwoLegShtuka ha pole zero r ⥤ FiniteLocallyFreeSheaf (pullback S.hom f) where
  obj E := E.E₀
  map φ := φ.hom₀

variable (ha pole zero r) in
/-- The functor sending a two-leg shtuka to its bundle `E₁`. -/
@[expose, simps]
def forget₁ : TwoLegShtuka ha pole zero r ⥤ FiniteLocallyFreeSheaf (pullback S.hom f) where
  obj E := E.E₁
  map φ := φ.hom₁

instance : (forget₁ ha pole zero r).Faithful where
  map_injective h := hom_ext_of_hom₁ h

variable (ha pole zero r) in
/-- The functor sending a two-leg shtuka to its bundle `E₂`. -/
@[expose, simps]
def forget₂ : TwoLegShtuka ha pole zero r ⥤ FiniteLocallyFreeSheaf (pullback S.hom f) where
  obj E := E.E₂
  map φ := φ.hom₂

/-- Isomorphisms of the three bundles of two shtukas that commute with the modifications and with
the Frobenius isomorphisms give an isomorphism of shtukas. -/
@[expose, simps]
def isoMk {E F : TwoLegShtuka ha pole zero r} (e₀ : E.E₀ ≅ F.E₀) (e₁ : E.E₁ ≅ F.E₁)
    (e₂ : E.E₂ ≅ F.E₂) (h : E.poleMap ≫ e₁.hom = e₀.hom ≫ F.poleMap)
    (h' : E.zeroMap ≫ e₁.hom = e₂.hom ≫ F.zeroMap)
    (hσ : E.frobeniusIso.hom ≫ e₂.hom =
      (FiniteLocallyFreeSheaf.pullback (frobeniusMap f ha S)).map e₀.hom ≫ F.frobeniusIso.hom) :
    E ≅ F where
  hom := { hom₀ := e₀.hom, hom₁ := e₁.hom, hom₂ := e₂.hom }
  inv :=
    { hom₀ := e₀.inv
      hom₁ := e₁.inv
      hom₂ := e₂.inv
      poleMap_comm := by rw [Iso.eq_inv_comp, ← reassoc_of% h, e₁.hom_inv_id, Category.comp_id]
      zeroMap_comm := by rw [Iso.eq_inv_comp, ← reassoc_of% h', e₁.hom_inv_id, Category.comp_id]
      frobeniusIso_comm := by
        rw [← Functor.mapIso_inv, Iso.eq_inv_comp, Functor.mapIso_hom, ← reassoc_of% hσ,
          e₂.hom_inv_id, Category.comp_id] }

/-- A morphism of shtukas is an isomorphism exactly when it is one on the bundles `E₀` and `E₁`; on
`E₂` this follows from the Frobenius isomorphisms. -/
theorem isIso_iff {E F : TwoLegShtuka ha pole zero r} (φ : E ⟶ F) :
    IsIso φ ↔ IsIso φ.hom₀ ∧ IsIso φ.hom₁ := by
  refine ⟨fun _ ↦ ⟨inferInstanceAs (IsIso ((forget₀ ha pole zero r).map φ)),
    inferInstanceAs (IsIso ((forget₁ ha pole zero r).map φ))⟩, fun ⟨_, _⟩ ↦ ?_⟩
  have : IsIso (E.frobeniusIso.hom ≫ φ.hom₂) := by
    rw [φ.frobeniusIso_comm]
    infer_instance
  have : IsIso φ.hom₂ := IsIso.of_isIso_comp_left E.frobeniusIso.hom _
  exact (isoMk (asIso φ.hom₀) (asIso φ.hom₁) (asIso φ.hom₂) φ.poleMap_comm φ.zeroMap_comm
    φ.frobeniusIso_comm).isIso_hom

/-- The pullback to `S × X` of a sheaf on `X` is canonically its own Frobenius twist, since
`Frob_S × id_X` is a morphism over `X`. -/
def frobeniusPullbackIso (ha : Nat.card k = p ^ a) (S : Over (Spec (.of k))) :
    FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom f) ⋙
        FiniteLocallyFreeSheaf.pullback (frobeniusMap f ha S) ≅
      FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom f) :=
  FiniteLocallyFreeSheaf.pullbackComp _ _ ≪≫
    eqToIso (congrArg (fun g ↦ FiniteLocallyFreeSheaf.pullback g) (by simp))

/-- The isomorphism `(Frob_S × id_X)^* V_S ≅ V_S` is the composition isomorphism of pullback,
followed by transport along `(Frob_S × id_X) ≫ pr_X = pr_X`. -/
theorem frobeniusPullbackIso_hom_app (ha : Nat.card k = p ^ a) (S : Over (Spec (.of k)))
    (V : FiniteLocallyFreeSheaf X) :
    (frobeniusPullbackIso (f := f) ha S).hom.app V =
      (FiniteLocallyFreeSheaf.pullbackComp (frobeniusMap f ha S) (pullback.snd S.hom f)).hom.app V ≫
        eqToHom (by simp) := by
  simp [frobeniusPullbackIso]

/-- **Shtukas with coinciding legs.** Let `V` be a vector bundle of rank `r` on `X`, and let
`j : V_S ⟶ E₁` be an elementary modification, along the graph of `x : S ⟶ X`, of its pullback `V_S`
to `S × X`. As `V_S` is its own Frobenius twist, `V_S ⟶ E₁ ⟵ V_S` is a two-leg shtuka
whose pole and zero are both `x`. -/
@[expose, simps]
def ofModification (ha : Nat.card k = p ^ a) (x : S ⟶ Over.mk f) (V : FiniteLocallyFreeSheaf X)
    (hV : ∀ z, V.rank z = r) (E₁ : FiniteLocallyFreeSheaf (pullback S.hom f))
    (hE₁ : ∀ z, E₁.rank z = r)
    (j : (FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom f)).obj V ⟶ E₁)
    (hj : Scheme.Modules.IsElementaryModification (graphSection x) j.hom) :
    TwoLegShtuka ha x x r where
  E₀ := (FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom f)).obj V
  E₁ := E₁
  E₂ := (FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom f)).obj V
  rank₀ z := (FiniteLocallyFreeSheaf.rank_pullback_apply _ V z).trans (hV _)
  rank₁ := hE₁
  poleMap := j
  zeroMap := j
  frobeniusIso := (frobeniusPullbackIso ha S).app V
  isElementaryModification_poleMap := hj
  isElementaryModification_zeroMap := hj

end TwoLegShtuka

end

end TauCeti.AlgebraicGeometry
