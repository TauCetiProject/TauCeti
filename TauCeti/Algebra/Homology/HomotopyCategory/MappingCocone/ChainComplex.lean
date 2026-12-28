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
import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Homotopy fibres of maps of chain complexes

The homotopy fibre of a map `f : K ⟶ L` of chain complexes indexed by `ℕ` has a term `L₀` in
homological degree `-1`, so it is not a chain complex indexed by `ℕ`. This file defines it as a
cochain complex indexed by `ℤ`: the mapping cocone of `f`, where `K` and `L` are regarded as cochain
complexes in nonpositive degrees, with the term of degree `n` placed in degree `-n`. In degree `-n`
it consists of the pairs `(x, y)` of `Kₙ` and `Lₙ₊₁`, with differential `(x, y) ↦ (d x, f x - d y)`.

The homotopy fibre is functorial in commutative squares, and homotopies of the two vertical maps of
a square which are compatible with the horizontal maps induce a homotopy of maps of homotopy fibres.
For a functor `F` from a category `D` to chain complexes, the homotopy fibre of `F.map φ` is a
functor of the arrow `φ` of `D`. The typical use is for a functor of chains on spaces and the
restriction to an open subspace, where the homotopy fibre is a complex of chains with supports in
the closed complement.

## Main definitions

* `ChainComplex.homotopyFiber`: the homotopy fibre of a map of chain complexes.
* `ChainComplex.homotopyFiber.map`: the map of homotopy fibres induced by a commutative square.
* `ChainComplex.homotopyFiber.mapHomotopy`: the homotopy of maps of homotopy fibres induced by
  compatible homotopies.
* `CategoryTheory.Functor.homotopyFiber`: the homotopy fibre of `F.map φ`, as a functor of the
  arrow `φ`.
* `CategoryTheory.NatTrans.homotopyFiber`: the map of homotopy fibres induced by a natural
  transformation of functors to chain complexes.

## Main results

* `ChainComplex.acyclic_homotopyFiber_iff_quasiIso`: the homotopy fibre of a map is acyclic exactly
  when the map is a quasi-isomorphism.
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
abbrev homotopyFiber {K L : ChainComplex C ℕ} (f : K ⟶ L) : CochainComplex C ℤ :=
  mappingCocone (extendMap f embeddingDownNat)

namespace homotopyFiber

variable {K₁ L₁ K₂ L₂ K₃ L₃ : ChainComplex C ℕ} {f₁ : K₁ ⟶ L₁} {f₂ : K₂ ⟶ L₂} {f₃ : K₃ ⟶ L₃}

/-- The map of homotopy fibres induced by a commutative square. -/
def map (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : f₁ ≫ b = a ≫ f₂) :
    homotopyFiber f₁ ⟶ homotopyFiber f₂ :=
  mappingCocone.map _ _ (extendMap a embeddingDownNat) (extendMap b embeddingDownNat) (by
    rw [← extendMap_comp, ← extendMap_comp, comm])

/-- The map of homotopy fibres induced by a commutative square is a map of mapping cocones. -/
lemma map_def (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : f₁ ≫ b = a ≫ f₂) :
    map a b comm = mappingCocone.map _ _ (extendMap a embeddingDownNat)
      (extendMap b embeddingDownNat) (by rw [← extendMap_comp, ← extendMap_comp, comm]) :=
  (rfl)

/-- The identity square induces the identity of the homotopy fibre. -/
@[simp]
lemma map_id {K L : ChainComplex C ℕ} (f : K ⟶ L) :
    map (𝟙 K) (𝟙 L) ((Category.comp_id f).trans (Category.id_comp f).symm) =
      𝟙 (homotopyFiber f) := by
  simp [map_def]

/-- Maps of homotopy fibres are compatible with the composition of commutative squares. -/
@[reassoc]
lemma map_comp (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : f₁ ≫ b = a ≫ f₂) (a' : K₂ ⟶ K₃)
    (b' : L₂ ⟶ L₃) (comm' : f₂ ≫ b' = a' ≫ f₃) :
    map (a ≫ a') (b ≫ b') (by rw [reassoc_of% comm, comm', Category.assoc]) =
      map a b comm ≫ map a' b' comm' := by
  simp only [map_def, extendMap_comp]
  exact mappingCocone.map_comp ..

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

end homotopyFiber

/-- The homotopy fibre of a map of chain complexes is acyclic exactly when the map is a
quasi-isomorphism. -/
theorem acyclic_homotopyFiber_iff_quasiIso {C : Type*} [Category* C] [Abelian C]
    {K L : ChainComplex C ℕ} (f : K ⟶ L) : (homotopyFiber f).Acyclic ↔ QuasiIso f := by
  rw [homotopyFiber, mappingCocone, CochainComplex.acyclic_shift_iff,
    ← CochainComplex.quasiIso_iff_acyclic_mappingCone, quasiIso_extendMap_iff]

end ChainComplex

namespace CategoryTheory

open ChainComplex

variable {D : Type*} [Category* D]

/-- The **homotopy fibre** of the map of chain complexes `F.map φ`, as a functor of the arrow
`φ`. -/
@[expose, simps] def Functor.homotopyFiber (F : D ⥤ ChainComplex C ℕ) :
    Arrow D ⥤ CochainComplex C ℤ where
  obj φ := ChainComplex.homotopyFiber (F.map φ.hom)
  map α := homotopyFiber.map (F.map α.left) (F.map α.right)
    (by rw [← F.map_comp, ← F.map_comp, Arrow.w])
  map_id φ := by simp
  map_comp α β := by simp [← homotopyFiber.map_comp]

/-- The map of homotopy fibres induced by a natural transformation of functors to chain
complexes. -/
@[expose, simps] def NatTrans.homotopyFiber {F G : D ⥤ ChainComplex C ℕ} (τ : F ⟶ G) :
    F.homotopyFiber ⟶ G.homotopyFiber where
  app φ := homotopyFiber.map (τ.app φ.left) (τ.app φ.right) (τ.naturality φ.hom)
  naturality φ ψ α :=
    (homotopyFiber.map_comp ..).symm.trans <| Eq.trans
      (by congr 1 <;> exact τ.naturality _) (homotopyFiber.map_comp ..)

@[simp]
theorem NatTrans.homotopyFiber_id (F : D ⥤ ChainComplex C ℕ) :
    NatTrans.homotopyFiber (𝟙 F) = 𝟙 F.homotopyFiber := by
  ext φ : 2
  exact homotopyFiber.map_id _

@[reassoc]
theorem NatTrans.homotopyFiber_comp {F G H : D ⥤ ChainComplex C ℕ} (τ : F ⟶ G) (σ : G ⟶ H) :
    NatTrans.homotopyFiber (τ ≫ σ) = NatTrans.homotopyFiber τ ≫ NatTrans.homotopyFiber σ := by
  ext φ : 2
  exact homotopyFiber.map_comp _ _ (τ.naturality φ.hom) _ _ (σ.naturality φ.hom)

end CategoryTheory
