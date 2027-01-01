/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ElementaryModification.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Hermitian

/-!
# Chains of modifications of hermitian bundles

Let `τ` be an involution of a scheme `Z` over `X`, and `γ₀, …, γ_{r-1} : T ⟶ Z` morphisms. This file
defines chains of hermitian bundles `E₀, …, E_r` on `Z` in which `E_i` and `E_{i + 1}` have a common
subsheaf `E♭_i`, with cokernels that are line bundles on `γ_i` and on `τ ∘ γ_i`, on which the two
forms agree. Hermitian shtukas (`TauCeti/AlgebraicGeometry/Shtuka/Hermitian.lean`) are such chains
with a Frobenius isomorphism, where `Z` is the product of the test scheme with a curve and the
`γ_i` are the graphs of the legs.

Unlike the chains of `TauCeti/AlgebraicGeometry/VectorBundle/ModificationChain/Basic.lean`, which
consist of isomorphisms over open subschemes, these contain the bundles `E♭_i`.

## Main declarations

* `TauCeti.AlgebraicGeometry.HermitianChain`: chains of `r` elementary modifications of hermitian
  bundles, and their morphisms;
* `TauCeti.AlgebraicGeometry.HermitianChain.isoMk`: isomorphisms of chains from isometries;
* `TauCeti.AlgebraicGeometry.HermitianChain.bundleFunctor`: the `j`-th hermitian bundle;
* `TauCeti.AlgebraicGeometry.HermitianChain.singleFunctor`: a hermitian bundle as a chain of
  length `0`.

## References

* T. Feng, Z. Yun, W. Zhang, *Higher Siegel–Weil formula for unitary groups: the non-singular
  terms*, Invent. Math. 235 (2024), §6, Definitions 6.3 and 6.5. There `E♭_i` and the legs are
  numbered from `1`.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank)

noncomputable section

variable {X Z T : Scheme.{u}} {w : Z ⟶ X} {r : ℕ}

/-- A **chain of modifications of hermitian bundles** of rank `n` on `Z` with values in `L`, along
`γ₀, …, γ_{r-1} : T ⟶ Z`, for an involution `τ` of `w : Z ⟶ X`: hermitian bundles `E₀, …, E_r` and,
for `0 ≤ i < r`, a bundle `E♭_i` with elementary modifications `E♭_i ⟶ E_i` along `γ_i` and
`E♭_i ⟶ E_{i + 1}` along `τ ∘ γ_i`, for which the two forms agree on `E♭_i`. For a shtuka `Z` is
`S × X'` and the `γ_i` are the graphs of the legs. -/
structure HermitianChain (τ : InvolutionOver w) (L : FiniteLocallyFreeSheaf X) (n : ℕ)
    (γ : Fin r → (T ⟶ Z)) where
  /-- The hermitian bundles `E₀, …, E_r`. -/
  bundle : Fin (r + 1) → HermitianBundle τ L n
  /-- The common subsheaf `E♭_i` of `E_i` and `E_{i + 1}`. -/
  lower : Fin r → FixedRank Z n
  /-- The inclusion `E♭_i ⟶ E_i`. -/
  left (i : Fin r) : (lower i).obj ⟶ (bundle i.castSucc).obj.carrier
  /-- The inclusion `E♭_i ⟶ E_{i + 1}`. -/
  right (i : Fin r) : (lower i).obj ⟶ (bundle i.succ).obj.carrier
  isElementaryModification_left (i : Fin r) :
    (left i).hom.IsElementaryModification (γ i)
  isElementaryModification_right (i : Fin r) :
    (right i).hom.IsElementaryModification (γ i ≫ τ.hom)
  /-- The forms of `E_i` and `E_{i + 1}` induce the same map from `E♭_i` to its conjugate dual. -/
  left_form_comm (i : Fin r) :
    left i ≫ (bundle i.castSucc).obj.form.hom ≫
        (τ.duality L).dual.map (left i).op =
      right i ≫ (bundle i.succ).obj.form.hom ≫
        (τ.duality L).dual.map (right i).op

namespace HermitianChain

variable {τ : InvolutionOver w} {L : FiniteLocallyFreeSheaf X} {n : ℕ} {γ : Fin r → (T ⟶ Z)}

/-- A morphism of chains: form-preserving maps of the hermitian bundles and maps of the common
subsheaves that commute with the inclusions. -/
@[ext]
structure Hom (E F : HermitianChain τ L n γ) where
  /-- The maps of the hermitian bundles. -/
  app (j : Fin (r + 1)) : E.bundle j ⟶ F.bundle j
  /-- The maps of the common subsheaves. -/
  lowerApp (i : Fin r) : E.lower i ⟶ F.lower i
  left_comm (i : Fin r) :
    E.left i ≫ (app i.castSucc).hom.hom = (lowerApp i).hom ≫ F.left i := by cat_disch
  right_comm (i : Fin r) :
    E.right i ≫ (app i.succ).hom.hom = (lowerApp i).hom ≫ F.right i := by cat_disch

attribute [reassoc] Hom.left_comm Hom.right_comm

instance : Category (HermitianChain τ L n γ) where
  Hom := Hom
  id E := { app := fun _ ↦ 𝟙 _, lowerApp := fun _ ↦ 𝟙 _ }
  comp φ ψ :=
    { app := fun j ↦ φ.app j ≫ ψ.app j
      lowerApp := fun i ↦ φ.lowerApp i ≫ ψ.lowerApp i
      left_comm := fun i ↦ by simp [Hom.left_comm, Hom.left_comm_assoc]
      right_comm := fun i ↦ by simp [Hom.right_comm, Hom.right_comm_assoc] }

@[simp]
theorem id_app (E : HermitianChain τ L n γ) (j : Fin (r + 1)) : Hom.app (𝟙 E) j = 𝟙 _ := (rfl)

@[simp]
theorem id_lowerApp (E : HermitianChain τ L n γ) (i : Fin r) : Hom.lowerApp (𝟙 E) i = 𝟙 _ :=
  (rfl)

@[simp, reassoc]
theorem comp_app {E F G : HermitianChain τ L n γ} (φ : E ⟶ F) (ψ : F ⟶ G) (j : Fin (r + 1)) :
    (φ ≫ ψ).app j = φ.app j ≫ ψ.app j := (rfl)

@[simp, reassoc]
theorem comp_lowerApp {E F G : HermitianChain τ L n γ} (φ : E ⟶ F) (ψ : F ⟶ G) (i : Fin r) :
    (φ ≫ ψ).lowerApp i = φ.lowerApp i ≫ ψ.lowerApp i := (rfl)

instance (E : HermitianChain τ L n γ) (i : Fin r) : Mono (E.left i) :=
  have := (E.isElementaryModification_left i).mono
  (ObjectProperty.ι _).mono_of_mono_map (inferInstanceAs (Mono (E.left i).hom))

instance (E : HermitianChain τ L n γ) (i : Fin r) : Mono (E.right i) :=
  have := (E.isElementaryModification_right i).mono
  (ObjectProperty.ι _).mono_of_mono_map (inferInstanceAs (Mono (E.right i).hom))

/-- A morphism of chains is determined by its maps of the hermitian bundles, since the bundles
`E♭_i` are subsheaves of them. -/
@[ext]
theorem hom_ext {E F : HermitianChain τ L n γ} {φ ψ : E ⟶ F} (h : ∀ j, φ.app j = ψ.app j) :
    φ = ψ :=
  Hom.ext (funext h) <| funext fun i ↦ ObjectProperty.hom_ext _ <| by
    rw [← cancel_mono (F.left i), ← φ.left_comm, ← ψ.left_comm, h]

/-- An isomorphism of chains from isometries of the hermitian bundles and isomorphisms of the common
subsheaves that commute with the inclusions. -/
@[expose, simps]
def isoMk {E F : HermitianChain τ L n γ} (e : ∀ j, E.bundle j ≅ F.bundle j)
    (e' : ∀ i, E.lower i ≅ F.lower i)
    (hl : ∀ i, E.left i ≫ (e i.castSucc).hom.hom.hom = (e' i).hom.hom ≫ F.left i)
    (hr : ∀ i, E.right i ≫ (e i.succ).hom.hom.hom = (e' i).hom.hom ≫ F.right i) : E ≅ F where
  hom := { app := fun j ↦ (e j).hom, lowerApp := fun i ↦ (e' i).hom }
  -- By definition the components of the two `mapIso` are the underlying maps of `e' i` and of
  -- `e i.castSucc` or `e i.succ`.
  inv :=
    { app := fun j ↦ (e j).inv
      lowerApp := fun i ↦ (e' i).inv
      left_comm := fun i ↦ (CommSq.vert_inv
        (g := (FixedRank.toFiniteLocallyFree _ _).mapIso (e' i))
        (h := (HermitianBundle.toFixedRank τ L n ⋙ FixedRank.toFiniteLocallyFree _ _).mapIso
          (e i.castSucc)) ⟨hl i⟩).w
      right_comm := fun i ↦ (CommSq.vert_inv
        (g := (FixedRank.toFiniteLocallyFree _ _).mapIso (e' i))
        (h := (HermitianBundle.toFixedRank τ L n ⋙ FixedRank.toFiniteLocallyFree _ _).mapIso
          (e i.succ)) ⟨hr i⟩).w }
  hom_inv_id := hom_ext fun j ↦ (e j).hom_inv_id
  inv_hom_id := hom_ext fun j ↦ (e j).inv_hom_id

variable (τ L n γ) in
/-- The functor sending a chain to its `j`-th hermitian bundle `E_j`. -/
@[expose, simps]
def bundleFunctor (j : Fin (r + 1)) :
    HermitianChain τ L n γ ⥤ HermitianBundle τ L n where
  obj E := E.bundle j
  map φ := φ.app j

variable (γ : Fin 0 → (T ⟶ Z))

/-- The chain of length `0` of a single hermitian bundle. -/
@[expose, simps bundle]
def single (E : HermitianBundle τ L n) : HermitianChain τ L n γ where
  bundle _ := E
  -- There is no index `i : Fin 0`, so the choices for `E♭_i` do not matter.
  lower _ := (HermitianBundle.toFixedRank τ L n).obj E
  left _ := 𝟙 E.obj.carrier
  right _ := 𝟙 E.obj.carrier
  isElementaryModification_left i := i.elim0
  isElementaryModification_right i := i.elim0
  left_form_comm i := i.elim0

/-- The morphism of chains of length `0` given by a morphism of hermitian bundles. -/
@[expose, simps app]
def singleMap {E F : HermitianBundle τ L n} (φ : E ⟶ F) : single γ E ⟶ single γ F where
  app _ := φ
  lowerApp _ := (HermitianBundle.toFixedRank τ L n).map φ
  left_comm i := i.elim0
  right_comm i := i.elim0

variable (τ L n) in
/-- A single hermitian bundle as a chain of length `0`, as a functor. -/
@[expose, simps]
def singleFunctor : HermitianBundle τ L n ⥤ HermitianChain τ L n γ where
  obj := single γ
  map := singleMap γ
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

end HermitianChain

end

end TauCeti.AlgebraicGeometry
