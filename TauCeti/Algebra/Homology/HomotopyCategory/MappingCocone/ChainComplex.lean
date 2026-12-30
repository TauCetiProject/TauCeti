/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.CategoryTheory.Comma.Arrow
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic
import TauCeti.Algebra.Homology.Embedding.HomotopyEquiv
import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Homotopy

/-!
# Homotopy fibres of maps of chain complexes

The homotopy fibre of a map `f : K ⟶ L` of chain complexes indexed by `ℕ` has a term `L₀` in
homological degree `-1`, so it is not a chain complex indexed by `ℕ`. This file defines it as a
cochain complex indexed by `ℤ`: the mapping cocone of `f`, where `K` and `L` are regarded as cochain
complexes in nonpositive degrees, with the term of degree `n` placed in degree `-n`. In degree `-n`
it consists of the pairs `(x, y)` of `Kₙ` and `Lₙ₊₁`, with differential `(x, y) ↦ (d x, f x - d y)`.
These are the relative coordinates `CochainComplex.mappingCocone.relativeCoordinates`: `x` is the
first projection `mappingCocone.fst` and `y` is the negative of the second one, `mappingCocone.snd`.
Mathlib's `HomologicalComplex.homotopyFiber f` is a different complex: it is again indexed by `ℕ`,
so it has no term in homological degree `-1`.

The homotopy fibre is functorial in commutative squares, and homotopies of the two vertical maps of
a square which are compatible with the horizontal maps induce a homotopy of maps of homotopy fibres.
For a functor `F` from a category `D` to chain complexes, the homotopy fibre of `F.map φ` is a
functor of the arrow `φ` of `D`. The typical use is for a functor of chains on spaces and the
restriction to an open subspace, where the homotopy fibre is a complex of chains with supports in
the closed complement.

## Main definitions

* `ChainComplex.intHomotopyFiber`: the homotopy fibre of a map of chain complexes.
* `ChainComplex.intHomotopyFiber.map`: the map of homotopy fibres induced by a commutative square.
* `ChainComplex.intHomotopyFiber.mapHomotopy`: the homotopy of maps of homotopy fibres induced by
  compatible homotopies.
* `CategoryTheory.Functor.intHomotopyFiber`: the homotopy fibre of `F.map φ`, as a functor of the
  arrow `φ`.
* `CategoryTheory.NatTrans.intHomotopyFiber`: the map of homotopy fibres induced by a natural
  transformation of functors to chain complexes.

## Main results

* `ChainComplex.acyclic_intHomotopyFiber_iff_quasiIso`: the homotopy fibre of a map is acyclic
  exactly when the map is a quasi-isomorphism.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex
open ComplexShape (embeddingDownNat)
open CochainComplex (mappingCocone)

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

namespace ChainComplex

/-- The **homotopy fibre** of a map of chain complexes indexed by `ℕ`: the mapping cocone of the
map, for chain complexes regarded as cochain complexes in nonpositive degrees. -/
abbrev intHomotopyFiber {K L : ChainComplex C ℕ} (f : K ⟶ L) : CochainComplex C ℤ :=
  mappingCocone (extendMap f embeddingDownNat)

namespace intHomotopyFiber

variable {K₁ L₁ K₂ L₂ K₃ L₃ : ChainComplex C ℕ} {f₁ : K₁ ⟶ L₁} {f₂ : K₂ ⟶ L₂} {f₃ : K₃ ⟶ L₃}

/-- The map of homotopy fibres induced by a commutative square. -/
def map (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : f₁ ≫ b = a ≫ f₂) :
    intHomotopyFiber f₁ ⟶ intHomotopyFiber f₂ :=
  mappingCocone.map _ _ (extendMap a embeddingDownNat) (extendMap b embeddingDownNat) (by
    rw [← extendMap_comp, ← extendMap_comp, comm])

/-- The map of homotopy fibres induced by a commutative square is a map of mapping cocones. -/
lemma map_def (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : f₁ ≫ b = a ≫ f₂) :
    map a b comm = mappingCocone.map _ _ (extendMap a embeddingDownNat)
      (extendMap b embeddingDownNat) (by rw [← extendMap_comp, ← extendMap_comp, comm]) :=
  (rfl)

/-- The map of homotopy fibres commutes with the first projections. -/
@[reassoc (attr := simp)]
lemma map_fst (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : f₁ ≫ b = a ≫ f₂) :
    map a b comm ≫ mappingCocone.fst _ = mappingCocone.fst _ ≫ extendMap a embeddingDownNat :=
  mappingCocone.map_fst ..

/-- The map of homotopy fibres commutes with the first projections, in each degree. -/
@[reassoc (attr := simp)]
lemma map_f_fst_f (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : f₁ ≫ b = a ≫ f₂) (p : ℤ) :
    (map a b comm).f p ≫ (mappingCocone.fst _).f p =
      (mappingCocone.fst _).f p ≫ (extendMap a embeddingDownNat).f p :=
  mappingCocone.map_f_fst_f ..

/-- The map of homotopy fibres commutes with the second projections. -/
@[reassoc (attr := simp)]
lemma map_f_snd_v (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : f₁ ≫ b = a ≫ f₂) (p : ℤ) :
    (map a b comm).f p ≫ (mappingCocone.snd _).v p (p + -1) rfl =
      (mappingCocone.snd _).v p (p + -1) rfl ≫ (extendMap b embeddingDownNat).f (p + -1) :=
  mappingCocone.map_f_snd_v ..

/-- The identity square induces the identity of the homotopy fibre. -/
@[simp]
lemma map_id {K L : ChainComplex C ℕ} (f : K ⟶ L) :
    map (𝟙 K) (𝟙 L) ((Category.comp_id f).trans (Category.id_comp f).symm) =
      𝟙 (intHomotopyFiber f) := by
  simp [map_def]

/-- Maps of homotopy fibres are compatible with the composition of commutative squares. -/
@[reassoc]
lemma map_comp (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : f₁ ≫ b = a ≫ f₂) (a' : K₂ ⟶ K₃)
    (b' : L₂ ⟶ L₃) (comm' : f₂ ≫ b' = a' ≫ f₃) :
    map (a ≫ a') (b ≫ b') (by rw [reassoc_of% comm, comm', Category.assoc]) =
      map a b comm ≫ map a' b' comm' := by
  simp only [map_def, extendMap_comp]
  exact mappingCocone.map_comp ..

/-- The composite of the maps of homotopy fibres induced by two commutative squares is the map
induced by any square whose vertical maps are the composites. Unlike `map_comp`, this applies as a
term when the homotopy fibres are given as values of functors, where `rw` does not find the
composite. -/
lemma map_comp_map_eq {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂} (comm : f₁ ≫ b = a ≫ f₂) {a' : K₂ ⟶ K₃}
    {b' : L₂ ⟶ L₃} (comm' : f₂ ≫ b' = a' ≫ f₃) {a'' : K₁ ⟶ K₃} {b'' : L₁ ⟶ L₃}
    (ha : a ≫ a' = a'') (hb : b ≫ b' = b'') :
    map a b comm ≫ map a' b' comm' =
      map a'' b'' (by rw [← ha, ← hb, reassoc_of% comm, comm', Category.assoc]) := by
  subst ha hb
  exact (map_comp ..).symm

/-- Homotopies `ha` and `hb` of the vertical maps of a commutative square which are compatible with
its horizontal maps, `f₁ ≫ hb = ha ≫ f₂` in every pair of degrees, induce a homotopy of the maps of
homotopy fibres. -/
def mapHomotopy {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (comm : f₁ ≫ b = a ≫ f₂)
    (comm' : f₁ ≫ b' = a' ≫ f₂) (ha : Homotopy a a') (hb : Homotopy b b')
    (h : ∀ m n, f₁.f m ≫ hb.hom m n = ha.hom m n ≫ f₂.f n) :
    Homotopy (map a b comm) (map a' b' comm') :=
  mappingCocone.mapHomotopy _ _ (ha.extend embeddingDownNat) (hb.extend embeddingDownNat)
    (Homotopy.extend_hom_comm _ _ _ _ _ h)

/-- The first projection of the homotopy of maps of homotopy fibres is the homotopy `ha`. -/
@[reassoc (attr := simp)]
lemma mapHomotopy_hom_fst_f {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (comm : f₁ ≫ b = a ≫ f₂)
    (comm' : f₁ ≫ b' = a' ≫ f₂) (ha : Homotopy a a') (hb : Homotopy b b')
    (h : ∀ m n, f₁.f m ≫ hb.hom m n = ha.hom m n ≫ f₂.f n) (p q : ℤ) :
    (mapHomotopy comm comm' ha hb h).hom p q ≫ (mappingCocone.fst _).f q =
      (mappingCocone.fst _).f p ≫ (ha.extend embeddingDownNat).hom p q :=
  mappingCocone.mapHomotopy_hom_fst_f ..

/-- The second projection of the homotopy of maps of homotopy fibres is minus the homotopy
`hb`. -/
@[reassoc (attr := simp)]
lemma mapHomotopy_hom_snd_v {a a' : K₁ ⟶ K₂} {b b' : L₁ ⟶ L₂} (comm : f₁ ≫ b = a ≫ f₂)
    (comm' : f₁ ≫ b' = a' ≫ f₂) (ha : Homotopy a a') (hb : Homotopy b b')
    (h : ∀ m n, f₁.f m ≫ hb.hom m n = ha.hom m n ≫ f₂.f n) (p q : ℤ) :
    (mapHomotopy comm comm' ha hb h).hom p q ≫ (mappingCocone.snd _).v q (q + -1) rfl =
      -((mappingCocone.snd _).v p (p + -1) rfl ≫
        (hb.extend embeddingDownNat).hom (p + -1) (q + -1)) :=
  mappingCocone.mapHomotopy_hom_snd_v ..

/-- The homotopies of maps of homotopy fibres are natural: if the vertical maps of two squares, `u`
and `v` between the sources and `u'` and `v'` between the targets, commute with the homotopies `ha`,
`ha'` and `hb`, `hb'`, then the maps of homotopy fibres which they induce commute with the induced
homotopies. -/
@[reassoc]
lemma map_f_comp_mapHomotopy_hom {K₄ L₄ : ChainComplex C ℕ} {f₄ : K₄ ⟶ L₄} {a₀ a₁ : K₁ ⟶ K₂}
    {b₀ b₁ : L₁ ⟶ L₂} {a₀' a₁' : K₃ ⟶ K₄} {b₀' b₁' : L₃ ⟶ L₄} (comm₀ : f₁ ≫ b₀ = a₀ ≫ f₂)
    (comm₁ : f₁ ≫ b₁ = a₁ ≫ f₂) (comm₀' : f₃ ≫ b₀' = a₀' ≫ f₄) (comm₁' : f₃ ≫ b₁' = a₁' ≫ f₄)
    (ha : Homotopy a₀ a₁) (hb : Homotopy b₀ b₁) (ha' : Homotopy a₀' a₁') (hb' : Homotopy b₀' b₁')
    (h : ∀ m n, f₁.f m ≫ hb.hom m n = ha.hom m n ≫ f₂.f n)
    (h' : ∀ m n, f₃.f m ≫ hb'.hom m n = ha'.hom m n ≫ f₄.f n) (u : K₁ ⟶ K₃) (v : L₁ ⟶ L₃)
    (u' : K₂ ⟶ K₄) (v' : L₂ ⟶ L₄) (w : f₁ ≫ v = u ≫ f₃) (w' : f₂ ≫ v' = u' ≫ f₄)
    (hu : ∀ m n, u.f m ≫ ha'.hom m n = ha.hom m n ≫ u'.f n)
    (hv : ∀ m n, v.f m ≫ hb'.hom m n = hb.hom m n ≫ v'.f n) (p q : ℤ) :
    (map u v w).f p ≫ (mapHomotopy comm₀' comm₁' ha' hb' h').hom p q =
      (mapHomotopy comm₀ comm₁ ha hb h).hom p q ≫ (map u' v' w').f q :=
  mappingCocone.map_f_comp_mapHomotopy_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Homotopy.extend_hom_comm ha ha' u u' _ hu) (Homotopy.extend_hom_comm hb hb' v v' _ hv) p q

end intHomotopyFiber

/-- The homotopy fibre of a map of chain complexes is acyclic exactly when the map is a
quasi-isomorphism. -/
theorem acyclic_intHomotopyFiber_iff_quasiIso {C : Type*} [Category* C] [Abelian C]
    {K L : ChainComplex C ℕ} (f : K ⟶ L) : (intHomotopyFiber f).Acyclic ↔ QuasiIso f := by
  rw [intHomotopyFiber, mappingCocone.acyclic_mappingCocone_iff_quasiIso, quasiIso_extendMap_iff]

end ChainComplex

namespace CategoryTheory

open ChainComplex

variable {D : Type*} [Category* D]

/-- The **homotopy fibre** of the map of chain complexes `F.map φ`, as a functor of the arrow
`φ`. -/
@[expose] def Functor.intHomotopyFiber (F : D ⥤ ChainComplex C ℕ) :
    Arrow D ⥤ CochainComplex C ℤ :=
  NatTrans.mappingCoconeFunctor
    (Functor.whiskerRight Arrow.leftToRight (F ⋙ embeddingDownNat.extendFunctor C))

@[simp]
theorem Functor.intHomotopyFiber_obj (F : D ⥤ ChainComplex C ℕ) (φ : Arrow D) :
    F.intHomotopyFiber.obj φ = ChainComplex.intHomotopyFiber (F.map φ.hom) :=
  (rfl)

@[simp]
theorem Functor.intHomotopyFiber_map (F : D ⥤ ChainComplex C ℕ) {φ ψ : Arrow D} (α : φ ⟶ ψ) :
    F.intHomotopyFiber.map α =
      intHomotopyFiber.map (f₁ := F.map φ.hom) (f₂ := F.map ψ.hom) (F.map α.left) (F.map α.right)
        (by rw [← F.map_comp, ← F.map_comp, Arrow.w]) :=
  (NatTrans.mappingCoconeFunctor_map _ α).trans (intHomotopyFiber.map_def ..).symm

/-- The map of homotopy fibres induced by a natural transformation of functors to chain
complexes. -/
def NatTrans.intHomotopyFiber {F G : D ⥤ ChainComplex C ℕ} (τ : F ⟶ G) :
    F.intHomotopyFiber ⟶ G.intHomotopyFiber where
  app φ := intHomotopyFiber.map (τ.app φ.left) (τ.app φ.right) (τ.naturality φ.hom)
  naturality φ ψ α := by
    rw [Functor.intHomotopyFiber_map, Functor.intHomotopyFiber_map]
    exact (intHomotopyFiber.map_comp_map_eq _ _ (τ.naturality _) (τ.naturality _)).trans
      (intHomotopyFiber.map_comp ..)

/-- The components of the map of homotopy fibres. This is not a `simp` lemma: it would replace a
morphism between values of functors by one between homotopy fibres, and `simp` does not identify
these objects in a composition. -/
theorem NatTrans.intHomotopyFiber_app {F G : D ⥤ ChainComplex C ℕ} (τ : F ⟶ G) (φ : Arrow D) :
    (NatTrans.intHomotopyFiber τ).app φ =
      intHomotopyFiber.map (τ.app φ.left) (τ.app φ.right) (τ.naturality φ.hom) :=
  (rfl)

@[simp]
theorem NatTrans.intHomotopyFiber_id (F : D ⥤ ChainComplex C ℕ) :
    NatTrans.intHomotopyFiber (𝟙 F) = 𝟙 F.intHomotopyFiber := by
  ext φ : 2
  rw [NatTrans.intHomotopyFiber_app]
  -- The components of an identity transformation are identities by definition; `rw` cannot replace
  -- them, because the proof that the square commutes mentions them.
  exact intHomotopyFiber.map_id _

@[reassoc, simp]
theorem NatTrans.intHomotopyFiber_comp {F G H : D ⥤ ChainComplex C ℕ} (τ : F ⟶ G) (σ : G ⟶ H) :
    NatTrans.intHomotopyFiber (τ ≫ σ) =
      NatTrans.intHomotopyFiber τ ≫ NatTrans.intHomotopyFiber σ := by
  ext φ : 2
  rw [NatTrans.comp_app, NatTrans.intHomotopyFiber_app, NatTrans.intHomotopyFiber_app,
    NatTrans.intHomotopyFiber_app]
  -- As for the identity, the components of `τ ≫ σ` are the composites by definition.
  exact intHomotopyFiber.map_comp _ _ (τ.naturality φ.hom) _ _ (σ.naturality φ.hom)

end CategoryTheory
