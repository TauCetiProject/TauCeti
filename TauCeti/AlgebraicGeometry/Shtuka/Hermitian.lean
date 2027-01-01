/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FrobeniusTwist
public import TauCeti.AlgebraicGeometry.VectorBundle.Hermitian

/-!
# Hermitian shtukas

Let `k` be a finite field with `q` elements, `ν : X' ⟶ X` a morphism of schemes over `k` with an
involution `σ` of `X'` over `X` (in the applications a double cover of smooth projective curves) and
`L` a line bundle on `X`. Let `S` be a scheme over `k` and `x₁, …, x_r : S ⟶ X'` morphisms over `k`,
the _legs_. A _hermitian shtuka_ of rank `n` over `S` consists of

* hermitian bundles `(E₀, h₀), …, (E_r, h_r)` of rank `n` on `S × X'` with values in `L`;
* for `1 ≤ i ≤ r` a vector bundle `E♭_i` with injections `E♭_i ⟶ E_{i - 1}` and `E♭_i ⟶ E_i`, whose
  cokernels are line bundles on the graphs of `x_i` and of `σ ∘ x_i`, such that `h_{i - 1}` and
  `h_i` induce the same map from `E♭_i` to its `σ`-conjugate dual;
* an isomorphism `(Frob_S × id)^* (E₀, h₀) ≅ (E_r, h_r)` of hermitian bundles.

The Frobenius acts on `S` and not on `X'`.

Hermitian bundles are those of `TauCeti.AlgebraicGeometry.HermitianBundle`, for the involution
`id_S × σ` of `S × X'`, and their Frobenius twist is the pullback along `Frob_S × id`, which
commutes with that involution. Morphisms of shtukas preserve the forms. The moduli problem uses
the isomorphisms.

Chains of modifications of hermitian bundles make sense along any morphisms `γ_i : T ⟶ Z` to a
scheme `Z` with an involution, and are defined in that generality. The graph of the conjugate leg
`σ ∘ x_i` is the image of the graph of `x_i` under `id_S × σ`
(`TauCeti.AlgebraicGeometry.graphSection_comp_overHom`).

## Main declarations

* `TauCeti.AlgebraicGeometry.HermitianChain`: chains of `r` elementary modifications of hermitian
  bundles, and their morphisms;
* `TauCeti.AlgebraicGeometry.HermitianBundle.frobeniusTwist`: the Frobenius twist of a hermitian
  bundle on `S × X'`;
* `TauCeti.AlgebraicGeometry.HermitianShtuka`: hermitian shtukas, with isomorphisms
  `TauCeti.AlgebraicGeometry.HermitianShtuka.isoMk` from isomorphisms of the chains;
* `TauCeti.AlgebraicGeometry.HermitianShtuka.constant`: the constant shtuka without legs of
  a hermitian bundle on `X'`.

## References

* T. Feng, Z. Yun, W. Zhang, *Higher Siegel–Weil formula for unitary groups: the non-singular
  terms*, Invent. Math. 235 (2024), §6, Definitions 6.3, 6.5 and 6.6. There the Frobenius
  isomorphism goes from `E_r` to the twist of `E₀`.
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
`γ₁, …, γ_r : T ⟶ Z`, for an involution `τ` of `w : Z ⟶ X`: hermitian bundles `E₀, …, E_r` and, for
each `i`, a bundle `E♭_i` with elementary modifications `E♭_i ⟶ E_{i - 1}` along `γ_i` and
`E♭_i ⟶ E_i` along `τ ∘ γ_i`, for which the two forms agree on `E♭_i`. For a shtuka `Z` is `S × X'`
and the `γ_i` are the graphs of the legs. In Lean the `γ_i` are numbered from `0`. -/
structure HermitianChain (τ : InvolutionOver w) (L : FiniteLocallyFreeSheaf X) (n : ℕ)
    (γ : Fin r → (T ⟶ Z)) where
  /-- The hermitian bundles `E₀, …, E_r`. -/
  bundle : Fin (r + 1) → HermitianBundle τ L n
  /-- The common subsheaf `E♭_i` of two successive bundles. -/
  lower : Fin r → FixedRank Z n
  /-- The inclusion `E♭_i ⟶ E_{i - 1}`. -/
  left (i : Fin r) : (lower i).obj ⟶ (bundle i.castSucc).obj.carrier
  /-- The inclusion `E♭_i ⟶ E_i`. -/
  right (i : Fin r) : (lower i).obj ⟶ (bundle i.succ).obj.carrier
  isElementaryModification_left (i : Fin r) :
    (left i).hom.IsElementaryModification (γ i)
  isElementaryModification_right (i : Fin r) :
    (right i).hom.IsElementaryModification (γ i ≫ τ.hom)
  /-- The forms of `E_{i - 1}` and `E_i` induce the same map from `E♭_i` to its conjugate dual. -/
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

variable {k : Type u} [Field k] {X' : Scheme.{u}} {ν : X' ⟶ X} (σ : InvolutionOver ν)
  (f : X ⟶ Spec (.of k)) (L : FiniteLocallyFreeSheaf X) (n : ℕ) {S : Over (Spec (.of k))}

/-- An involution `σ` of `X'` over `X`, as an endomorphism of `X'` over the base field. -/
def InvolutionOver.overHom : Over.mk (ν ≫ f) ⟶ Over.mk (ν ≫ f) :=
  Over.homMk σ.hom (σ.hom_comp_assoc f)

/-- The underlying morphism of `overHom` is the involution. -/
@[simp]
theorem InvolutionOver.overHom_left : (σ.overHom f).left = σ.hom := (rfl)

/-- The graph of the conjugate `σ ∘ x` of a point `x` is the image of the graph of `x` under
`id_S × σ`. -/
theorem graphSection_comp_overHom (x : S ⟶ Over.mk (ν ≫ f)) :
    graphSection (x ≫ σ.overHom f) = graphSection x ≫ (σ.baseChange S.hom f).hom := by
  apply Limits.pullback.hom_ext
  · simp
  · simp

variable {p : ℕ} [Fact p.Prime] [CharP k p] {a : ℕ}

variable {σ f L n} in
/-- The **Frobenius twist** of hermitian bundles on `S × X'`: the pullback along `Frob_S × id`,
which commutes with the involution `id_S × σ`. -/
@[expose, simps! obj_obj_carrier map_hom_hom]
def HermitianBundle.frobeniusTwist (ha : Nat.card k = p ^ a) :
    HermitianBundle (σ.baseChange S.hom f) L n ⥤ HermitianBundle (σ.baseChange S.hom f) L n :=
  HermitianBundle.pullback
    (partialFrobenius (IsPullback.of_hasPullback S.hom (ν ≫ f)).flip ha)
    (partialFrobenius_fst_assoc _ ha _)
    (partialFrobenius_comp_mapSnd ha S.hom σ.hom (σ.hom_comp_assoc f)).symm

/-- A **hermitian shtuka** of rank `n` over `S` with values in `L` and legs `x₁, …, x_r`: a chain of
modifications of hermitian bundles `E₀, …, E_r` at the legs, with an isomorphism
`(Frob_S × id)^* E₀ ≅ E_r` that preserves the forms. Here `ha : Nat.card k = p ^ a` records the
number of elements `q = p ^ a` of the finite field `k`. -/
structure HermitianShtuka (ha : Nat.card k = p ^ a) (x : Fin r → (S ⟶ Over.mk (ν ≫ f))) where
  /-- The chain of modifications of hermitian bundles. -/
  chain : HermitianChain (σ.baseChange S.hom f) L n fun i ↦ graphSection (x i)
  /-- The isometry `(Frob_S × id)^* E₀ ≅ E_r`. -/
  frobeniusIso :
    (HermitianBundle.frobeniusTwist ha).obj (chain.bundle 0) ≅ chain.bundle (Fin.last r)

namespace HermitianShtuka

variable {σ f L n} {ha : Nat.card k = p ^ a} {x : Fin r → (S ⟶ Over.mk (ν ≫ f))}

/-- The modification `E♭_i ⟶ E_i` of a hermitian shtuka lies on the graph of the conjugate leg
`σ ∘ x_i`. -/
theorem isElementaryModification_right (E : HermitianShtuka σ f L n ha x) (i : Fin r) :
    (E.chain.right i).hom.IsElementaryModification (graphSection (x i ≫ σ.overHom f)) := by
  rw [graphSection_comp_overHom]
  exact E.chain.isElementaryModification_right i

/-- A morphism of hermitian shtukas: a morphism of the chains that commutes with the Frobenius
isomorphisms. -/
@[ext]
structure Hom (E F : HermitianShtuka σ f L n ha x) where
  /-- The underlying morphism of chains. -/
  hom : E.chain ⟶ F.chain
  frobeniusIso_comm : E.frobeniusIso.hom ≫ hom.app (Fin.last r) =
    (HermitianBundle.frobeniusTwist ha).map (hom.app 0) ≫ F.frobeniusIso.hom

attribute [reassoc] Hom.frobeniusIso_comm

/-- The identity morphism of a hermitian shtuka. -/
@[expose]
def Hom.id (E : HermitianShtuka σ f L n ha x) : Hom E E where
  hom := 𝟙 E.chain
  frobeniusIso_comm := by simp

/-- The composite of two morphisms of hermitian shtukas. -/
@[expose]
def Hom.comp {E F G : HermitianShtuka σ f L n ha x} (φ : Hom E F) (ψ : Hom F G) : Hom E G where
  hom := φ.hom ≫ ψ.hom
  frobeniusIso_comm := by
    rw [HermitianChain.comp_app, HermitianChain.comp_app, CategoryTheory.Functor.map_comp,
      Category.assoc, φ.frobeniusIso_comm_assoc, ψ.frobeniusIso_comm]

/-- An isomorphism of chains that commutes with the Frobenius isomorphisms, as a morphism of
hermitian shtukas in the other direction. -/
@[expose]
def Hom.ofInv {E F : HermitianShtuka σ f L n ha x} (e : E.chain ≅ F.chain)
    (h : E.frobeniusIso.hom ≫ e.hom.app (Fin.last r) =
      (HermitianBundle.frobeniusTwist ha).map (e.hom.app 0) ≫ F.frobeniusIso.hom) : Hom F E where
  hom := e.inv
  frobeniusIso_comm := (CommSq.vert_inv
    (g := (HermitianBundle.frobeniusTwist ha).mapIso
      ((HermitianChain.bundleFunctor _ L n _ 0).mapIso e))
    (h := (HermitianChain.bundleFunctor _ L n _ (Fin.last r)).mapIso e) ⟨h⟩).w

instance : Category (HermitianShtuka σ f L n ha x) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp φ := Hom.ext (Category.id_comp φ.hom)
  comp_id φ := Hom.ext (Category.comp_id φ.hom)
  assoc φ ψ χ := Hom.ext (Category.assoc φ.hom ψ.hom χ.hom)

@[simp]
theorem id_hom (E : HermitianShtuka σ f L n ha x) : Hom.hom (𝟙 E) = 𝟙 E.chain := (rfl)

@[simp, reassoc]
theorem comp_hom {E F G : HermitianShtuka σ f L n ha x} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).hom = φ.hom ≫ ψ.hom := (rfl)

/-- Two morphisms of hermitian shtukas are equal if they agree on the hermitian bundles. -/
@[ext]
theorem hom_ext {E F : HermitianShtuka σ f L n ha x} {φ ψ : E ⟶ F}
    (h : ∀ j, φ.hom.app j = ψ.hom.app j) : φ = ψ :=
  Hom.ext (HermitianChain.hom_ext h)

/-- An isomorphism of chains that commutes with the Frobenius isomorphisms is an isomorphism of
hermitian shtukas. -/
@[expose, simps]
def isoMk {E F : HermitianShtuka σ f L n ha x} (e : E.chain ≅ F.chain)
    (h : E.frobeniusIso.hom ≫ e.hom.app (Fin.last r) =
      (HermitianBundle.frobeniusTwist ha).map (e.hom.app 0) ≫ F.frobeniusIso.hom) : E ≅ F where
  hom := ⟨e.hom, h⟩
  inv := .ofInv e h
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

variable (σ f L n ha x) in
/-- The functor sending a hermitian shtuka to its chain of modifications. -/
@[expose, simps]
def forget :
    HermitianShtuka σ f L n ha x ⥤
      HermitianChain (σ.baseChange S.hom f) L n fun i ↦ graphSection (x i) where
  obj E := E.chain
  map φ := φ.hom

instance : (forget σ f L n ha x).Faithful where
  map_injective h := Hom.ext h

/-- A morphism of hermitian shtukas is an isomorphism if it is one on the chains. -/
instance : (forget σ f L n ha x).ReflectsIsomorphisms where
  reflects φ hφ := by
    have : IsIso φ.hom := hφ
    exact (isoMk (asIso φ.hom) φ.frobeniusIso_comm).isIso_hom

/-! ### Constant shtukas -/

variable (σ f n S) in
/-- The pullback of hermitian bundles from `X'` to `S × X'`. -/
abbrev constantBundle : HermitianBundle σ L n ⥤ HermitianBundle (σ.baseChange S.hom f) L n :=
  HermitianBundle.pullback (Limits.pullback.snd S.hom (ν ≫ f)) rfl (by simp)

variable (σ f L n S ha) in
/-- The pullback of a hermitian bundle from `X'` to `S × X'` is isometric to its own Frobenius
twist, since `pr ∘ (Frob_S × id) = pr` for the projection `pr : S × X' ⟶ X'`. -/
def constantBundleTwistIso :
    constantBundle σ f n S ⋙ HermitianBundle.frobeniusTwist ha ≅ constantBundle (L := L) σ f n S :=
  HermitianBundle.pullbackCompIso (partialFrobenius_fst _ ha) _ _ _ _ _ _

/-- On the underlying vector bundles, `constantBundleTwistIso` is the comparison of the
pullbacks. -/
@[simp]
theorem constantBundleTwistIso_hom_app_hom_hom (E : HermitianBundle σ L n) :
    ((constantBundleTwistIso σ f L n S ha).hom.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq
        (partialFrobenius_fst (IsPullback.of_hasPullback S.hom (ν ≫ f)).flip ha)).hom.app
          E.obj.carrier :=
  HermitianBundle.pullbackCompIso_hom_app_hom_hom _ _ _ _ _ _ _ E

/-- On the underlying vector bundles, the inverse of `constantBundleTwistIso` is the inverse
comparison of the pullbacks. -/
@[simp]
theorem constantBundleTwistIso_inv_app_hom_hom (E : HermitianBundle σ L n) :
    ((constantBundleTwistIso σ f L n S ha).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq
        (partialFrobenius_fst (IsPullback.of_hasPullback S.hom (ν ≫ f)).flip ha)).inv.app
          E.obj.carrier :=
  HermitianBundle.pullbackCompIso_inv_app_hom_hom _ _ _ _ _ _ _ E

/-- The **constant hermitian shtuka** without legs of a hermitian bundle `E` on `X'`: its bundle is
the pullback `E_S` of `E` to `S × X'`, with the canonical isometry `(Frob_S × id)^* E_S ≅ E_S`. -/
@[expose, simps]
def constant (ha : Nat.card k = p ^ a) (x : Fin 0 → (S ⟶ Over.mk (ν ≫ f)))
    (E : HermitianBundle σ L n) : HermitianShtuka σ f L n ha x where
  chain := .single _ ((constantBundle σ f n S).obj E)
  frobeniusIso := (constantBundleTwistIso σ f L n S ha).app E

end HermitianShtuka

end

end TauCeti.AlgebraicGeometry
