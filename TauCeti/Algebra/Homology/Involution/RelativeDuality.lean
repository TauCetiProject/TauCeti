/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Involution.SymmetricPair

/-!
# The duality class of a relative symmetric structure

Let `J` be a module with involution on `M` over a ring `R`, and write `S(K) = Hom_R(K, DK)^{hC₂}`
for the complex of symmetric structures of a chain complex `K` of left `R`-modules. A relative
symmetric structure on `g : K' ⟶ K` is a class `η` of degree `n + 1` in the homology of the mapping
cone of the pullback `S(K) ⟶ S(K')`
(`TauCeti.ModuleWithInvolution.relativeSymmetricPairingComplex`), represented by an element `φ` of
`S(K)` of degree `n` and an element `ψ` of `S(K')` of degree `n + 1`. This file constructs its
**duality class** (`TauCeti.ModuleWithInvolution.relativeDualityClass`), a homology class of degree
`n` of pairings of the mapping cone of `g` with `K'`, and so a homotopy class of maps
`cone(g) ⟶ DK'[-n]`. For `g = Df : DC' ⟶ DC`, where `f : C ⟶ C'`, this is a map
`cone(DC' ⟶ DC)[n] ⟶ DDC'`: up to the bidual map of `C'`, the map whose invertibility is the second
condition for a relative symmetric structure on `f` to be a Poincaré pair.

**Pairings of a mapping cone.** The construction rests on a statement about pairings alone: the
pairings `Hom_R(cone(g), DL)` are, up to a shift by one degree, the mapping cone of the pullback
`Hom_R(K, DL) ⟶ Hom_R(K', DL)`. An element `(φ, ψ)` of the latter, with `φ` of degree `n`, gives the
pairing `(x, y) ↦ φ(x₂, y) - (-1)ⁿ ψ(x₁, y)`, for `x = (x₁, x₂)` in `cone(g)_p = K'_(p-1) ⊕ K_p`
(`TauCeti.ModuleWithInvolution.pairingConeMap`). The duality class is the image of `(φ, ψ)`, after
replacing `φ` and `ψ` by the pairings `φ₀(·, g ·)` and `ψ₀` of `K` and `K'` with `K'`.

The relative Wu class (`TauCeti.ModuleWithInvolution.relativeWuClass`) is defined on the dual of the
mapping cone of `f` instead, which is the mapping cone of `Df` shifted by one degree.

## Main definitions

* `TauCeti.ModuleWithInvolution.pairingConeMap`,
  `TauCeti.ModuleWithInvolution.pairingConeHomologyMap`: from the mapping cone of the pullback of
  pairings along `g` to the pairings of the mapping cone of `g`, on complexes and on homology.
* `TauCeti.ModuleWithInvolution.relativeDualityClass`: the duality class of a relative symmetric
  structure.

## Main results

* `TauCeti.ModuleWithInvolution.exists_relativeDualityClass_homologyπ_eq`: the duality class of the
  class of a cycle `(φ, ψ)` is represented by the pairing with the values given above.
* `TauCeti.ModuleWithInvolution.homologyMap_inr_relativeDualityClass`: the restriction of the
  duality class to `K` is the pullback along `𝟙` and `g` of the pairing underlying the boundary.
* `TauCeti.ModuleWithInvolution.relativeDualityClass_homologyMap`: the duality class is natural in
  maps of pairs.

## References

* A. Ranicki, *The algebraic theory of surgery I. Foundations*, Proc. London Math. Soc. (3) 40
  (1980), 87–192, §3, pp. 133–139.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Definition 1.2.19.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex ComplexShape
open scoped ZeroObject

universe u v

namespace TauCeti.ModuleWithInvolution

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  (J : ModuleWithInvolution R M) {K K' K₁ K₁' L L' : ChainComplex (ModuleCat.{v} R) ℤ}

/-! ### Pairings of a mapping cone -/

/-- An element `(φ, ψ)` of degree `m = n + 1` of the cone of the pullback of pairings along
`g : K' ⟶ K`, as a pairing of degree `n` of the cone of `g`. -/
private def pairingConeHom (g : K' ⟶ K) (L : ChainComplex (ModuleCat.{v} R) ℤ) {m n : ℤ}
    (hmn : (down ℤ).Rel m n) :
    (homotopyCofiber (J.pairingComplexMap g (𝟙 L))).X m →+
      (J.pairingComplex (homotopyCofiber g) L).X n :=
  let restrictSnd : (J.pairingComplex K L).X n →+ (J.pairingComplex (homotopyCofiber g) L).X n :=
    { toFun φ p q h := φ p q h ∘ₗ (homotopyCofiber.sndX g p).hom
      map_zero' := rfl
      map_add' _ _ := rfl }
  let restrictFst : (J.pairingComplex K' L).X m →+ (J.pairingComplex (homotopyCofiber g) L).X n :=
    { toFun ψ p q h := ψ (p - 1) q
        ⟨by have := h.down; have : n + 1 = m := hmn; omega⟩ ∘ₗ
          (homotopyCofiber.fstX g p (p - 1) (by simp)).hom
      map_zero' := rfl
      map_add' _ _ := rfl }
  restrictSnd.comp (homotopyCofiber.fstX (J.pairingComplexMap g (𝟙 L)) m n hmn).hom -
    (n.negOnePow : ℤ) • restrictFst.comp (homotopyCofiber.sndX (J.pairingComplexMap g (𝟙 L)) m).hom

variable {J} in
private lemma pairingConeHom_apply (g : K' ⟶ K) {m n : ℤ} (hmn : (down ℤ).Rel m n)
    (η : (homotopyCofiber (J.pairingComplexMap g (𝟙 L))).X m) (p q r : ℤ) (h : p + q + n = 0)
    (hr : (down ℤ).Rel p r) (x : (homotopyCofiber g).X p) (y : L.X q) :
    J.pairingConeHom g L hmn η p q ⟨h⟩ x y =
      ((homotopyCofiber.fstX (J.pairingComplexMap g (𝟙 L)) m n hmn).hom η) p q ⟨h⟩
          ((homotopyCofiber.sndX g p).hom x) y -
        n.negOnePow • ((homotopyCofiber.sndX (J.pairingComplexMap g (𝟙 L)) m).hom η) r q
          ⟨by have : r + 1 = p := hr; have : n + 1 = m := hmn; omega⟩
            ((homotopyCofiber.fstX g p r hr).hom x) y := by
  obtain rfl : r = p - 1 := by have : r + 1 = p := hr; omega
  -- For `r = p - 1` this is the definition of `pairingConeHom`.
  rfl

variable {J} in
private lemma d_pairingConeHom (g : K' ⟶ K) {m n l : ℤ} (hmn : (down ℤ).Rel m n)
    (hnl : (down ℤ).Rel n l) (η : (homotopyCofiber (J.pairingComplexMap g (𝟙 L))).X m) :
    ((J.pairingComplex (homotopyCofiber g) L).d n l).hom (J.pairingConeHom g L hmn η) =
      -J.pairingConeHom g L hnl
        (((homotopyCofiber (J.pairingComplexMap g (𝟙 L))).d m n).hom η) := by
  obtain rfl : n = l + 1 := hnl.symm
  obtain rfl : m = l + 1 + 1 := hmn.symm
  refine pairingComplex_X_ext fun p q h x y ↦ ?_
  have h₁ : (homotopyCofiber.fstX (J.pairingComplexMap g (𝟙 L)) (l + 1) l hnl).hom
      (((homotopyCofiber (J.pairingComplexMap g (𝟙 L))).d (l + 1 + 1) (l + 1)).hom η) =
        -((J.pairingComplex K L).d (l + 1) l).hom
          ((homotopyCofiber.fstX (J.pairingComplexMap g (𝟙 L)) _ _ hmn).hom η) :=
    congr(($(homotopyCofiber.d_fstX (J.pairingComplexMap g (𝟙 L)) _ _ _ hmn hnl)).hom η)
  have h₂ : (homotopyCofiber.sndX (J.pairingComplexMap g (𝟙 L)) (l + 1)).hom
      (((homotopyCofiber (J.pairingComplexMap g (𝟙 L))).d (l + 1 + 1) (l + 1)).hom η) =
        ((J.pairingComplexMap g (𝟙 L)).f (l + 1)).hom
            ((homotopyCofiber.fstX (J.pairingComplexMap g (𝟙 L)) _ _ hmn).hom η) +
          ((J.pairingComplex K' L).d (l + 1 + 1) (l + 1)).hom
            ((homotopyCofiber.sndX (J.pairingComplexMap g (𝟙 L)) (l + 1 + 1)).hom η) :=
    congr(($(homotopyCofiber.d_sndX (J.pairingComplexMap g (𝟙 L)) _ _ hmn)).hom η)
  have hr : (down ℤ).Rel p (p - 1) := by simp
  have hr' : (down ℤ).Rel (p - 1) (p - 1 - 1) := by simp
  have e₁ : (homotopyCofiber.sndX g (p - 1)).hom (((homotopyCofiber g).d p (p - 1)).hom x) =
      (g.f (p - 1)).hom ((homotopyCofiber.fstX g p (p - 1) hr).hom x) +
        (K.d p (p - 1)).hom ((homotopyCofiber.sndX g p).hom x) :=
    congr(($(homotopyCofiber.d_sndX g _ _ hr)).hom x)
  have e₂ : (homotopyCofiber.fstX g (p - 1) (p - 1 - 1) hr').hom
      (((homotopyCofiber g).d p (p - 1)).hom x) =
        -(K'.d (p - 1) (p - 1 - 1)).hom ((homotopyCofiber.fstX g p (p - 1) hr).hom x) :=
    congr(($(homotopyCofiber.d_fstX g _ _ _ hr hr')).hom x)
  -- Both sides are now sums of values of `φ` and `ψ`; the terms `φ (g x', g y)` cancel.
  rw [pairingComplex_d_eq _ h (p' := p - 1) (q' := q - 1) (by omega) (by omega)]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, formDualMap_apply,
    pairingComplex_X_neg_apply, LinearMap.neg_apply, _root_.neg_apply, _root_.add_apply,
    _root_.smul_apply, Units.smul_def]
  rw [pairingConeHom_apply _ _ _ _ _ _ _ hr, pairingConeHom_apply _ _ _ _ _ _ _ hr',
    pairingConeHom_apply _ _ _ _ _ _ _ hr, h₁, h₂, e₁, e₂]
  simp only [map_neg, map_add, pairingComplex_X_neg_apply, pairingComplex_X_add_apply,
    LinearMap.neg_apply, LinearMap.add_apply, _root_.neg_apply, _root_.add_apply,
    pairingComplexMap_f_apply, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
  rw [pairingComplex_d_eq _ h (p' := p - 1) (q' := q - 1) (by omega) (by omega),
    pairingComplex_d_eq _ _ (p' := p - 1 - 1) (q' := q - 1) (by omega) (by omega)]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, formDualMap_apply,
    _root_.add_apply, _root_.smul_apply, Units.smul_def]
  rw [show (p + q).negOnePow = l.negOnePow from
      (Int.negOnePow_eq_iff _ _).2 ⟨-l, by omega⟩,
    show (p - 1 + q).negOnePow = -l.negOnePow by
      rw [← Int.negOnePow_succ, Int.negOnePow_eq_iff]
      exact ⟨-l - 1, by omega⟩, Int.negOnePow_succ]
  rcases Int.units_eq_one_or l.negOnePow with hε | hε <;> simp only [hε] <;> push_cast <;> module

/-- The homomorphism `pairingConeHom`, as a morphism. -/
private def pairingConeX (g : K' ⟶ K) (L : ChainComplex (ModuleCat.{v} R) ℤ) {m n : ℤ}
    (hmn : (down ℤ).Rel m n) :
    (homotopyCofiber (J.pairingComplexMap g (𝟙 L))).X m ⟶
      (J.pairingComplex (homotopyCofiber g) L).X n :=
  AddCommGrpCat.ofHom (J.pairingConeHom g L hmn)

/-- The map `pairingConeX` anticommutes with the differentials. -/
private lemma pairingConeX_comp_d (g : K' ⟶ K) (L : ChainComplex (ModuleCat.{v} R) ℤ) {m n l : ℤ}
    (hmn : (down ℤ).Rel m n) (hnl : (down ℤ).Rel n l) :
    J.pairingConeX g L hmn ≫ (J.pairingComplex (homotopyCofiber g) L).d n l =
      -((homotopyCofiber (J.pairingComplexMap g (𝟙 L))).d m n ≫ J.pairingConeX g L hnl) :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext fun η ↦ d_pairingConeHom g hmn hnl η)

/-- **Pairings of a mapping cone.** The chain map which sends an element `(φ, ψ)` of the cone of the
pullback of pairings `Hom_R(K, DL) ⟶ Hom_R(K', DL)` along `g : K' ⟶ K` to the pairing
`(x, y) ↦ φ (x₂, y) - (-1)ⁿ ψ (x₁, y)` of the cone of `g` with `L`, for `x = (x₁, x₂)` and `φ` of
degree `n`. This lowers the degree by one and anticommutes with the differentials, so it is a chain
map to the shift of the complex of pairings, the cone of its map to `0`. -/
def pairingConeMap (g : K' ⟶ K) (L : ChainComplex (ModuleCat.{v} R) ℤ) :
    homotopyCofiber (J.pairingComplexMap g (𝟙 L)) ⟶
      homotopyCofiber (0 : J.pairingComplex (homotopyCofiber g) L ⟶ 0) where
  f m := J.pairingConeX g L (show (down ℤ).Rel m (m - 1) by simp) ≫
    homotopyCofiber.inlX (0 : J.pairingComplex (homotopyCofiber g) L ⟶ 0) (m - 1) m (by simp)
  comm' m n hmn := by
    obtain rfl : n = m - 1 := by have : n + 1 = m := hmn; omega
    have h : (down ℤ).Rel (m - 1) (m - 1 - 1) := by simp
    rw [Category.assoc, homotopyCofiber_d,
      homotopyCofiber.inlX_d (0 : J.pairingComplex (homotopyCofiber g) L ⟶ 0) _ _ _ hmn h,
      HomologicalComplex.zero_f, zero_comp, add_zero, Preadditive.comp_neg,
      reassoc_of% J.pairingConeX_comp_d g L hmn h, Preadditive.neg_comp, neg_neg, Category.assoc]

/-- The values of the pairing of the cone of `g` given by an element `(φ, ψ)`. -/
theorem pairingConeMap_f_fstX_apply (g : K' ⟶ K) {m n p q r : ℤ} (hmn : (down ℤ).Rel m n)
    (η : (homotopyCofiber (J.pairingComplexMap g (𝟙 L))).X m) (h : p + q + n = 0)
    (hr : (down ℤ).Rel p r) (x : (homotopyCofiber g).X p) (y : L.X q) :
    ((J.pairingConeMap g L).f m ≫ homotopyCofiber.fstX
        (0 : J.pairingComplex (homotopyCofiber g) L ⟶ 0) m n hmn).hom η p q ⟨h⟩ x y =
      ((homotopyCofiber.fstX (J.pairingComplexMap g (𝟙 L)) m n hmn).hom η) p q ⟨h⟩
          ((homotopyCofiber.sndX g p).hom x) y -
        n.negOnePow • ((homotopyCofiber.sndX (J.pairingComplexMap g (𝟙 L)) m).hom η) r q
          ⟨by have : r + 1 = p := hr; have : n + 1 = m := hmn; omega⟩
            ((homotopyCofiber.fstX g p r hr).hom x) y := by
  obtain rfl : n = m - 1 := by have : n + 1 = m := hmn; omega
  rw [← pairingConeHom_apply g hmn η p q r h hr x y, pairingConeMap, Category.assoc,
    homotopyCofiber.inlX_fstX, Category.comp_id]
  -- `pairingConeX` is `pairingConeHom` as a morphism.
  rfl

/-- Restricting the pairing of the cone of `g` given by `(φ, ψ)` to `K` gives `φ`. -/
private lemma pairingConeMap_comp_mapArrowHom_inr (g : K' ⟶ K)
    (L : ChainComplex (ModuleCat.{v} R) ℤ) :
    J.pairingConeMap g L ≫ homotopyCofiber.mapArrowHom
        (0 : J.pairingComplex (homotopyCofiber g) L ⟶ 0) (0 : J.pairingComplex K L ⟶ 0)
        (fun j ↦ ⟨j + 1, rfl⟩)
        (Arrow.homMk (J.pairingComplexMap (homotopyCofiber.inr g) (𝟙 L)) 0 (by simp)) =
      homotopyCofiber.mapArrowHom (J.pairingComplexMap g (𝟙 L)) (0 : J.pairingComplex K L ⟶ 0)
        (fun j ↦ ⟨j + 1, rfl⟩) (Arrow.homMk (𝟙 (J.pairingComplex K L)) 0 (by simp)) := by
  refine homotopyCofiber.hom_ext_zero fun m n hmn ↦ ?_
  have h₁ : (homotopyCofiber.mapArrowHom (J.pairingComplexMap g (𝟙 L))
      (0 : J.pairingComplex K L ⟶ 0) (fun j ↦ ⟨j + 1, rfl⟩)
        (Arrow.homMk (𝟙 (J.pairingComplex K L)) 0 (by simp))).f m ≫
          homotopyCofiber.fstX (0 : J.pairingComplex K L ⟶ 0) m n hmn =
      homotopyCofiber.fstX (J.pairingComplexMap g (𝟙 L)) m n hmn :=
    by simp
  rw [h₁, HomologicalComplex.comp_f, Category.assoc, homotopyCofiber.mapArrowHom_f_fstX,
    ← Category.assoc]
  simp only [Arrow.homMk_left]
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun η ↦ pairingComplex_X_ext fun p q h x y ↦ ?_)
  have e₁ : (homotopyCofiber.sndX g p).hom ((homotopyCofiber.inrX g p).hom x) = x :=
    congr(($(homotopyCofiber.inrX_sndX g p)).hom x)
  have e₂ : (homotopyCofiber.fstX g p (p - 1) (by simp)).hom ((homotopyCofiber.inrX g p).hom x) =
      0 := congr(($(homotopyCofiber.inrX_fstX g p (p - 1) (by simp))).hom x)
  rw [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, pairingComplexMap_f_apply,
    J.pairingConeMap_f_fstX_apply g (r := p - 1) hmn η h (by simp), homotopyCofiber.inr_f, e₁, e₂]
  simp

/-- **Naturality of the pairings of a mapping cone.** -/
private lemma pairingConeMap_comp_mapArrowHom {g : K' ⟶ K} {g₁ : K₁' ⟶ K₁} (a : K₁' ⟶ K')
    (b : K₁ ⟶ K) (w : a ≫ g = g₁ ≫ b) (ψ : L' ⟶ L) :
    J.pairingConeMap g L ≫ homotopyCofiber.mapArrowHom
        (0 : J.pairingComplex (homotopyCofiber g) L ⟶ 0)
        (0 : J.pairingComplex (homotopyCofiber g₁) L' ⟶ 0) (fun j ↦ ⟨j + 1, rfl⟩)
        (Arrow.homMk (J.pairingComplexMap (homotopyCofiber.mapArrowHom g₁ g
          (fun j ↦ ⟨j + 1, rfl⟩) (Arrow.homMk a b w)) ψ) 0 (by simp)) =
      homotopyCofiber.mapArrowHom (J.pairingComplexMap g (𝟙 L)) (J.pairingComplexMap g₁ (𝟙 L'))
        (fun j ↦ ⟨j + 1, rfl⟩)
        (Arrow.homMk (J.pairingComplexMap b ψ) (J.pairingComplexMap a ψ)
          (by simp [← pairingComplexMap_comp, w])) ≫ J.pairingConeMap g₁ L' := by
  refine homotopyCofiber.hom_ext_zero fun m n hmn ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
    homotopyCofiber.mapArrowHom_f_fstX, ← Category.assoc]
  simp only [Arrow.homMk_left]
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun η ↦ pairingComplex_X_ext fun p q h x y ↦ ?_)
  have hp : (down ℤ).Rel p (p - 1) := by simp
  let F := J.pairingComplexMap g (𝟙 L)
  let F₁ := J.pairingComplexMap g₁ (𝟙 L')
  let β : Arrow.mk F ⟶ Arrow.mk F₁ :=
    Arrow.homMk (J.pairingComplexMap b ψ) (J.pairingComplexMap a ψ)
      (by simp [F, F₁, ← pairingComplexMap_comp, w])
  let B := homotopyCofiber.mapArrowHom F F₁ (fun j ↦ ⟨j + 1, rfl⟩) β
  -- The components of the images of `η` and of `x`.
  have h₁ : (homotopyCofiber.fstX F₁ m n hmn).hom ((B.f m).hom η) =
      ((J.pairingComplexMap b ψ).f n).hom ((homotopyCofiber.fstX F m n hmn).hom η) :=
    congr(($(homotopyCofiber.mapArrowHom_f_fstX F F₁ (fun j ↦ ⟨j + 1, rfl⟩) β m n hmn)).hom η)
  have h₂ : (homotopyCofiber.sndX F₁ m).hom ((B.f m).hom η) =
      ((J.pairingComplexMap a ψ).f m).hom ((homotopyCofiber.sndX F m).hom η) :=
    congr(($(homotopyCofiber.mapArrowHom_f_sndX F F₁ (fun j ↦ ⟨j + 1, rfl⟩) β m)).hom η)
  have e₁ : (homotopyCofiber.fstX g p (p - 1) hp).hom (((homotopyCofiber.mapArrowHom g₁ g
      (fun j ↦ ⟨j + 1, rfl⟩) (Arrow.homMk a b w)).f p).hom x) =
        (a.f (p - 1)).hom ((homotopyCofiber.fstX g₁ p (p - 1) hp).hom x) :=
    congr(($(homotopyCofiber.mapArrowHom_f_fstX g₁ g (fun j ↦ ⟨j + 1, rfl⟩)
      (Arrow.homMk a b w) p (p - 1) hp)).hom x)
  have e₂ : (homotopyCofiber.sndX g p).hom (((homotopyCofiber.mapArrowHom g₁ g
      (fun j ↦ ⟨j + 1, rfl⟩) (Arrow.homMk a b w)).f p).hom x) =
        (b.f p).hom ((homotopyCofiber.sndX g₁ p).hom x) :=
    congr(($(homotopyCofiber.mapArrowHom_f_sndX g₁ g (fun j ↦ ⟨j + 1, rfl⟩)
      (Arrow.homMk a b w) p)).hom x)
  rw [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, pairingComplexMap_f_apply,
    J.pairingConeMap_f_fstX_apply g hmn η h hp, e₁, e₂, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, J.pairingConeMap_f_fstX_apply g₁ hmn _ h hp, h₁, h₂,
    pairingComplexMap_f_apply, pairingComplexMap_f_apply]

/-- **The class of a relative pairing on the mapping cone.** The homomorphism from the homology of
the cone of `Hom_R(K, DL) ⟶ Hom_R(K', DL)`, the pullback along `g : K' ⟶ K`, to the homology of the
pairings of the cone of `g` with `L`, one degree lower. -/
def pairingConeHomologyMap (g : K' ⟶ K) (L : ChainComplex (ModuleCat.{v} R) ℤ) {m n : ℤ}
    (hmn : (down ℤ).Rel m n) :
    (homotopyCofiber (J.pairingComplexMap g (𝟙 L))).homology m ⟶
      (J.pairingComplex (homotopyCofiber g) L).homology n :=
  homologyMap (J.pairingConeMap g L) m ≫
    homotopyCofiber.homologyδ (0 : J.pairingComplex (homotopyCofiber g) L ⟶ 0)
      (fun j ↦ ⟨j + 1, rfl⟩) m n hmn

/-- The map `pairingConeHomologyMap` sends the class of a cycle `(φ, ψ)` to the class of the pairing
which `pairingConeMap` assigns to it. Its values are given by `pairingConeMap_f_fstX_apply`. -/
@[reassoc]
theorem homologyπ_pairingConeHomologyMap (g : K' ⟶ K) (L : ChainComplex (ModuleCat.{v} R) ℤ)
    {m n : ℤ} (hmn : (down ℤ).Rel m n) :
    (homotopyCofiber (J.pairingComplexMap g (𝟙 L))).homologyπ m ≫ J.pairingConeHomologyMap g L hmn =
      (J.pairingComplex (homotopyCofiber g) L).liftCycles
        ((homotopyCofiber (J.pairingComplexMap g (𝟙 L))).iCycles m ≫ (J.pairingConeMap g L).f m ≫
          homotopyCofiber.fstX (0 : J.pairingComplex (homotopyCofiber g) L ⟶ 0) m n hmn)
        ((down ℤ).next n) rfl (by simp [← cyclesMap_i_assoc]) ≫
          (J.pairingComplex (homotopyCofiber g) L).homologyπ n := by
  rw [pairingConeHomologyMap, homologyπ_naturality_assoc, homotopyCofiber.homologyπ_homologyδ,
    comp_liftCycles_assoc]
  simp only [cyclesMap_i_assoc]

/-- Restricting the class on the cone of `g` to `K` gives the image under the connecting map. -/
@[reassoc (attr := simp)]
theorem pairingConeHomologyMap_comp_homologyMap_inr (g : K' ⟶ K)
    (L : ChainComplex (ModuleCat.{v} R) ℤ) {m n : ℤ} (hmn : (down ℤ).Rel m n) :
    J.pairingConeHomologyMap g L hmn ≫
        homologyMap (J.pairingComplexMap (homotopyCofiber.inr g) (𝟙 L)) n =
      homotopyCofiber.homologyδ (J.pairingComplexMap g (𝟙 L)) (fun j ↦ ⟨j + 1, rfl⟩) m n hmn := by
  have h := homotopyCofiber.homologyMap_mapArrowHom_comp_homologyδ
    (0 : J.pairingComplex (homotopyCofiber g) L ⟶ 0) (fun j ↦ ⟨j + 1, rfl⟩)
    (0 : J.pairingComplex K L ⟶ 0)
    (Arrow.homMk (J.pairingComplexMap (homotopyCofiber.inr g) (𝟙 L)) 0 (by simp)) m n hmn
  simp only [Arrow.homMk_left] at h
  rw [pairingConeHomologyMap, Category.assoc, ← h, ← homologyMap_comp_assoc,
    pairingConeMap_comp_mapArrowHom_inr, homotopyCofiber.homologyMap_mapArrowHom_comp_homologyδ]
  simp only [Arrow.homMk_left]
  -- The sources of the two arrows are `J.pairingComplex K L` by definition.
  exact (congrArg _ (homologyMap_id _ n)).trans (Category.comp_id _)

/-- **Naturality** in `g` and `L`. -/
@[reassoc]
theorem pairingConeHomologyMap_naturality {g : K' ⟶ K} {g₁ : K₁' ⟶ K₁} (a : K₁' ⟶ K')
    (b : K₁ ⟶ K) (w : a ≫ g = g₁ ≫ b) (ψ : L' ⟶ L) {m n : ℤ} (hmn : (down ℤ).Rel m n) :
    J.pairingConeHomologyMap g L hmn ≫ homologyMap (J.pairingComplexMap
        (homotopyCofiber.mapArrowHom g₁ g (fun j ↦ ⟨j + 1, rfl⟩) (Arrow.homMk a b w)) ψ) n =
      homologyMap (homotopyCofiber.mapArrowHom (J.pairingComplexMap g (𝟙 L))
        (J.pairingComplexMap g₁ (𝟙 L')) (fun j ↦ ⟨j + 1, rfl⟩)
        (Arrow.homMk (J.pairingComplexMap b ψ) (J.pairingComplexMap a ψ)
          (by simp [← pairingComplexMap_comp, w]))) m ≫ J.pairingConeHomologyMap g₁ L' hmn := by
  have h := homotopyCofiber.homologyMap_mapArrowHom_comp_homologyδ
    (0 : J.pairingComplex (homotopyCofiber g) L ⟶ 0) (fun j ↦ ⟨j + 1, rfl⟩)
    (0 : J.pairingComplex (homotopyCofiber g₁) L' ⟶ 0)
    (Arrow.homMk (J.pairingComplexMap (homotopyCofiber.mapArrowHom g₁ g
      (fun j ↦ ⟨j + 1, rfl⟩) (Arrow.homMk a b w)) ψ) 0 (by simp)) m n hmn
  simp only [Arrow.homMk_left] at h
  rw [pairingConeHomologyMap, pairingConeHomologyMap, Category.assoc, ← h,
    ← homologyMap_comp_assoc, pairingConeMap_comp_mapArrowHom, homologyMap_comp, Category.assoc]

/-! ### The duality class of a relative symmetric structure -/

/-- The map from the pullback of symmetric structures along `g : K' ⟶ K` to the pullback
`Hom_R(K, DK') ⟶ Hom_R(K', DK')` of pairings which sends `φ` to `φ₀ (·, g ·)` and `ψ` to `ψ₀`. -/
private def relativePairingArrowHom (g : K' ⟶ K) :
    Arrow.mk (J.symmetricPairingComplexMap g) ⟶ Arrow.mk (J.pairingComplexMap g (𝟙 K')) :=
  Arrow.homMk ((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
      (J.pairingTranspose_comp_pairingTranspose K K) ≫ J.pairingComplexMap (𝟙 K) g)
    ((J.pairingComplex K' K').homotopyFixedPointsπ (J.pairingTranspose K' K')
      (J.pairingTranspose_comp_pairingTranspose K' K'))
    (by simp [← pairingComplexMap_comp])

private lemma relativePairingArrowHom_left (g : K' ⟶ K) : (J.relativePairingArrowHom g).left =
    (J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
      (J.pairingTranspose_comp_pairingTranspose K K) ≫ J.pairingComplexMap (𝟙 K) g :=
  rfl

private lemma relativePairingArrowHom_right (g : K' ⟶ K) : (J.relativePairingArrowHom g).right =
    (J.pairingComplex K' K').homotopyFixedPointsπ (J.pairingTranspose K' K')
      (J.pairingTranspose_comp_pairingTranspose K' K') :=
  rfl

/-- **The duality class of a relative symmetric structure** `η` on `g : K' ⟶ K`: the class of
pairings of the mapping cone of `g` with `K'` given on a representative `(φ, ψ)` of `η`, with `φ` of
degree `n`, by `(x, y) ↦ φ₀(x₂, g y) - (-1)ⁿ ψ₀(x₁, y)` for `x = (x₁, x₂)`. -/
def relativeDualityClass (g : K' ⟶ K) {m n : ℤ} (hmn : (down ℤ).Rel m n) :
    (J.relativeSymmetricPairingComplex g).homology m →+
      (J.pairingComplex (homotopyCofiber g) K').homology n :=
  (homologyMap (homotopyCofiber.mapArrowHom (J.symmetricPairingComplexMap g)
    (J.pairingComplexMap g (𝟙 K')) (fun j ↦ ⟨j + 1, rfl⟩) (J.relativePairingArrowHom g)) m ≫
      J.pairingConeHomologyMap g K' hmn).hom

/-- **The values of the duality class.** The duality class of the class of a cycle `(φ, ψ)`, with `φ`
of degree `n`, is the class of a cycle with values `(x, y) ↦ φ₀(x₂, g y) - (-1)ⁿ ψ₀(x₁, y)` for
`x = (x₁, x₂)`. -/
theorem exists_relativeDualityClass_homologyπ_eq (g : K' ⟶ K) {m n : ℤ} (hmn : (down ℤ).Rel m n)
    (z : (J.relativeSymmetricPairingComplex g).cycles m) :
    ∃ w : (J.pairingComplex (homotopyCofiber g) K').cycles n,
      J.relativeDualityClass g hmn (((J.relativeSymmetricPairingComplex g).homologyπ m).hom z) =
        ((J.pairingComplex (homotopyCofiber g) K').homologyπ n).hom w ∧
      ∀ (p q r : ℤ) (h : p + q + n = 0) (hr : (down ℤ).Rel p r) (x : (homotopyCofiber g).X p)
        (y : K'.X q),
        ((J.pairingComplex (homotopyCofiber g) K').iCycles n).hom w p q ⟨h⟩ x y =
          (((J.pairingComplex K K).homotopyFixedPointsπ (J.pairingTranspose K K)
              (J.pairingTranspose_comp_pairingTranspose K K)).f n).hom
                ((homotopyCofiber.fstX (J.symmetricPairingComplexMap g) m n hmn).hom
                  (((J.relativeSymmetricPairingComplex g).iCycles m).hom z)) p q ⟨h⟩
              ((homotopyCofiber.sndX g p).hom x) ((g.f q).hom y) -
            n.negOnePow • (((J.pairingComplex K' K').homotopyFixedPointsπ (J.pairingTranspose K' K')
              (J.pairingTranspose_comp_pairingTranspose K' K')).f m).hom
                ((homotopyCofiber.sndX (J.symmetricPairingComplexMap g) m).hom
                  (((J.relativeSymmetricPairingComplex g).iCycles m).hom z)) r q
              ⟨by have : r + 1 = p := hr; have : n + 1 = m := hmn; omega⟩
                ((homotopyCofiber.fstX g p r hr).hom x) y := by
  let A := homotopyCofiber.mapArrowHom (J.symmetricPairingComplexMap g)
    (J.pairingComplexMap g (𝟙 K')) (fun j ↦ ⟨j + 1, rfl⟩) (J.relativePairingArrowHom g)
  have hd : ((homotopyCofiber (J.pairingComplexMap g (𝟙 K'))).iCycles m ≫
      (J.pairingConeMap g K').f m ≫ homotopyCofiber.fstX
        (0 : J.pairingComplex (homotopyCofiber g) K' ⟶ 0) m n hmn) ≫
          (J.pairingComplex (homotopyCofiber g) K').d n ((down ℤ).next n) = 0 := by
    simp [← cyclesMap_i_assoc]
  refine ⟨((J.pairingComplex (homotopyCofiber g) K').liftCycles _ _ rfl hd).hom
    ((cyclesMap A m).hom z), ?_, fun p q r h hr x y ↦ ?_⟩
  · rw [relativeDualityClass, AddCommGrpCat.comp_apply, addCommGrpCat_homologyMap_homologyπ_apply,
      ← AddCommGrpCat.comp_apply, homologyπ_pairingConeHomologyMap, AddCommGrpCat.comp_apply]
  · have h₁ := congr(($(homotopyCofiber.mapArrowHom_f_fstX (J.symmetricPairingComplexMap g)
      (J.pairingComplexMap g (𝟙 K')) (fun j ↦ ⟨j + 1, rfl⟩) (J.relativePairingArrowHom g)
      m n hmn)).hom (((J.relativeSymmetricPairingComplex g).iCycles m).hom z))
    have h₂ := congr(($(homotopyCofiber.mapArrowHom_f_sndX (J.symmetricPairingComplexMap g)
      (J.pairingComplexMap g (𝟙 K')) (fun j ↦ ⟨j + 1, rfl⟩) (J.relativePairingArrowHom g)
      m)).hom (((J.relativeSymmetricPairingComplex g).iCycles m).hom z))
    rw [relativePairingArrowHom_left] at h₁
    rw [relativePairingArrowHom_right] at h₂
    rw [← AddCommGrpCat.comp_apply, liftCycles_i, AddCommGrpCat.comp_apply,
      addCommGrpCat_iCycles_cyclesMap_apply, pairingConeMap_f_fstX_apply _ _ hmn _ h hr]
    simp only [HomologicalComplex.comp_f, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h₁ h₂
    rw [h₁, h₂, pairingComplexMap_f_apply, HomologicalComplex.id_f, ModuleCat.hom_id,
      LinearMap.id_apply]

/-- **The duality class restricts to the boundary.** Restricting the duality class of `η` along the
inclusion of `K` into the mapping cone of `g : K' ⟶ K` gives the pairing underlying the boundary of
`η`, pulled back along `g` in the second variable. -/
theorem homologyMap_inr_relativeDualityClass (g : K' ⟶ K) {m n : ℤ} (hmn : (down ℤ).Rel m n)
    (η : (J.relativeSymmetricPairingComplex g).homology m) :
    (homologyMap (J.pairingComplexMap (homotopyCofiber.inr g) (𝟙 K')) n).hom
        (J.relativeDualityClass g hmn η) =
      (homologyMap (J.pairingComplexMap (𝟙 K) g) n).hom (J.symmetricPairingHomologyForget K n
        ((homotopyCofiber.homologyδ (J.symmetricPairingComplexMap g) (fun j ↦ ⟨j + 1, rfl⟩)
          m n hmn).hom η)) := by
  have h := homotopyCofiber.homologyMap_mapArrowHom_comp_homologyδ (J.symmetricPairingComplexMap g)
    (fun j ↦ ⟨j + 1, rfl⟩) (J.pairingComplexMap g (𝟙 K')) (J.relativePairingArrowHom g) m n hmn
  rw [relativeDualityClass, ← AddCommGrpCat.comp_apply, Category.assoc,
    pairingConeHomologyMap_comp_homologyMap_inr, h, relativePairingArrowHom_left,
    homologyMap_comp, AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply,
    symmetricPairingHomologyForget_def]

section Naturality

variable {C C' B B' : ChainComplex (ModuleCat.{v} R) ℤ} {f : C ⟶ C'} {f₁ : B ⟶ B'}

/-- **Naturality of the duality class.** For a map of pairs `α` from `f` to `f₁`, the duality class
of the image of `η` is the pullback of the duality class of `η` along the map from the mapping cone
of `Df₁` to that of `Df` and the dual of the map of targets. -/
theorem relativeDualityClass_homologyMap (α : Arrow.mk f ⟶ Arrow.mk f₁) {m n : ℤ}
    (hmn : (down ℤ).Rel m n)
    (η : (J.relativeSymmetricPairingComplex (J.formDualComplexMap f)).homology m) :
    J.relativeDualityClass (J.formDualComplexMap f₁) hmn
        ((homologyMap (J.relativeSymmetricPairingComplexMap α) m).hom η) =
      (homologyMap (J.pairingComplexMap (homotopyCofiber.mapArrowHom _ _ (fun j ↦ ⟨j + 1, rfl⟩)
        (J.formDualArrowFunctor.map α.op)) (J.formDualComplexMap α.right)) n).hom
          (J.relativeDualityClass (J.formDualComplexMap f) hmn η) := by
  have w : J.formDualComplexMap α.right ≫ J.formDualComplexMap f =
      J.formDualComplexMap f₁ ≫ J.formDualComplexMap α.left := by
    simpa using (J.formDualArrowFunctor.map α.op).w
  let β : Arrow.mk (J.pairingComplexMap (J.formDualComplexMap f) (𝟙 _)) ⟶
      Arrow.mk (J.pairingComplexMap (J.formDualComplexMap f₁) (𝟙 _)) :=
    Arrow.homMk (J.pairingComplexMap (J.formDualComplexMap α.left) (J.formDualComplexMap α.right))
      (J.pairingComplexMap (J.formDualComplexMap α.right) (J.formDualComplexMap α.right))
      (by simp [← pairingComplexMap_comp, w])
  have hl : J.symmetricPairingComplexMap (J.formDualComplexMap α.left) ≫
      (J.relativePairingArrowHom (J.formDualComplexMap f₁)).left =
        (J.relativePairingArrowHom (J.formDualComplexMap f)).left ≫ β.left := by
    simp [relativePairingArrowHom_left, β, ← pairingComplexMap_comp, w]
  have hr : J.symmetricPairingComplexMap (J.formDualComplexMap α.right) ≫
      (J.relativePairingArrowHom (J.formDualComplexMap f₁)).right =
        (J.relativePairingArrowHom (J.formDualComplexMap f)).right ≫ β.right := by
    simp [relativePairingArrowHom_right, β]
  have key : J.relativeSymmetricPairingComplexMap α ≫ homotopyCofiber.mapArrowHom _ _
      (fun j ↦ ⟨j + 1, rfl⟩) (J.relativePairingArrowHom (J.formDualComplexMap f₁)) =
        homotopyCofiber.mapArrowHom _ _ (fun j ↦ ⟨j + 1, rfl⟩)
          (J.relativePairingArrowHom (J.formDualComplexMap f)) ≫
        homotopyCofiber.mapArrowHom _ _ (fun j ↦ ⟨j + 1, rfl⟩) β := by
    ext n : 1
    refine homotopyCofiber.ext_from_X (J.symmetricPairingComplexMap (J.formDualComplexMap f))
      (n - 1) n (by simp) ?_ ?_
    · simpa using congr(($hl).f (n - 1) ≫ homotopyCofiber.inlX _ (n - 1) n (by simp))
    · simpa using congr(($hr).f n ≫ homotopyCofiber.inrX _ n)
  have h := congr(homologyMap $key m ≫ J.pairingConeHomologyMap (J.formDualComplexMap f₁) _ hmn)
  rw [homologyMap_comp, homologyMap_comp, Category.assoc, Category.assoc,
    ← J.pairingConeHomologyMap_naturality _ _ w] at h
  rw [relativeDualityClass, relativeDualityClass, ← AddCommGrpCat.comp_apply,
    ← AddCommGrpCat.comp_apply]
  -- `J.formDualArrowFunctor.map α.op` is `Arrow.homMk _ _ w` by definition, and
  -- `J.relativeSymmetricPairingComplex` is the mapping cone in `h`.
  exact congr(($h).hom η)

end Naturality

end TauCeti.ModuleWithInvolution
