/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.LocalExtension
public import TauCeti.AlgebraicGeometry.Shtuka.Global.PartialFrobenius.BaseChange
public import TauCeti.AlgebraicGeometry.Shtuka.Global.PartialFrobenius.Iterate
import TauCeti.CategoryTheory.CommSq
import TauCeti.CategoryTheory.Functor.Basic

/-!
# The partial Frobenius of isomorphisms of shtukas over an open of the curve

Let `X` be a scheme over a finite field `k` with `q` elements, in the applications a smooth
projective curve. The partial Frobenius sends a global shtuka `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_{m + 1} ≅ E₀^τ` over
`S` to the shtuka `E₁ ⤳ ⋯ ⤳ E_{m + 1} ≅ E₀^τ ⤳ E₁^τ`. An isomorphism `e` over an open `U` of `X`
between two shtukas consists of isomorphisms `e_j` of the bundles over `S × U`. Since `S × U` is
stable under `Frob_S × id_X`, the isomorphisms `e₁, …, e_{m + 1}, e₁^τ` form an isomorphism over `U`
between the partial Frobenii. If `U` is the complement of a finite set `T` of closed points, this is
the action of the partial Frobenius on modifications along `T`.

We show that this action is compatible with composition, with restriction to smaller opens and with
the partial Frobenius of isomorphisms of shtukas. The comparison of the partial Frobenius with base
change in `S`, and that of the composite of the partial Frobenii of all `m + 1` blocks of legs with
the base change along the `q`-power Frobenius of `S`, are natural for isomorphisms over `U`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.IsoOver.partialFrobenius`: the partial Frobenius of an
  isomorphism over `U`;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LocalExtension.partialFrobenius`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.LocalExtension.iteratePartialFrobenius`: the partial
  Frobenius and its iterates as functors which act on isomorphisms over opens;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.partialFrobeniusBaseChange_naturality_isoOver`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.iteratePartialFrobeniusIso_naturality_isoOver`:
  naturality of the two comparisons.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Construction 2.20 and Section 3.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Hom (pullbackOpenHom)
open FiniteLocallyFreeSheaf (frobeniusTwist restrictOpenHom)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I I' : Type*} [Fintype I] [Fintype I'] {m n : ℕ} {ha : Nat.card k = p ^ a}
  {c : I → Fin (m + 1)} {x : I → (S ⟶ Over.mk f)}
  {c' : I' → Fin (m + 1)} {x' : I' → (S ⟶ Over.mk f)}
  {U : X.Opens} {E F : GlobalShtuka ha c n x}

namespace IsoOver

/-- An isomorphism over `U` commutes with the isomorphisms `E_{m + 1} ≅ E₀^τ ⤳ E₁^τ` closing the
rotated chains, over every open on which these are defined. -/
theorem restrictOpenHom_app_last_comp_closingIso_hom (e : IsoOver U E F)
    {W : (pullback S.hom f).Opens} (hU : W ≤ curveOpen f S U) (hW) :
    restrictOpenHom hU (e.app (Fin.last (m + 1))).hom ≫ (F.closingIso (W := W) hW).hom =
      (E.closingIso hW).hom ≫
        pullbackOpenHom _ (hU.trans (partialFrobenius_preimage_curveOpen f S ha U).ge)
          (e.app 1).hom := by
  have h₁ := e.frobeniusIso_hom_comp_restrictOpenHom_app_last hU
  have hW' : W ≤ Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha ⁻¹ᵁ
      (curveOpen f S U ⊓ legsCompl c x 0) :=
    le_inf (hU.trans (partialFrobenius_preimage_curveOpen f S ha U).ge) hW
  have h₂ := congrArg (pullbackOpenHom _ hW')
    (e.comm 0 inf_le_left inf_le_right inf_le_right)
  simp only [Scheme.Hom.pullbackOpenHom_comp, Scheme.Hom.pullbackOpenHom_restrictOpenHom] at h₂
  -- The square `h₂` is stated at the indices `Fin.castSucc 0` and `Fin.succ 0`, which agree with
  -- `0` and `1` only by unfolding. The types of the components depend on the index, so instead of
  -- rewriting the indices we paste the squares as terms.
  exact CommSq.vert_comp_w_of_eq
    (CommSq.horiz_inv (f := (FiniteLocallyFreeSheaf.pullback W.ι).mapIso E.frobeniusIso)
      (i := (FiniteLocallyFreeSheaf.pullback W.ι).mapIso F.frobeniusIso) ⟨h₁⟩).w.symm
    h₂.symm (F.closingIso_hom hW).symm (E.closingIso_hom hW).symm

variable (h : IsPartialFrobeniusAdmissible ha c x c' x')

/-- The components of `IsoOver.partialFrobenius`. -/
private def partialFrobeniusApp (e : IsoOver U E F) (j : Fin (m + 2)) :
    (FiniteLocallyFreeSheaf.pullback (curveOpen f S U).ι).obj
        (((partialFrobenius h).obj E).chain.bundle j).obj ≅
      (FiniteLocallyFreeSheaf.pullback (curveOpen f S U).ι).obj
        (((partialFrobenius h).obj F).chain.bundle j).obj :=
  j.lastCases
    ((FiniteLocallyFreeSheaf.pullback _).mapIso (partialFrobeniusLastIso h E) ≪≫
      (asIso (pullbackOpenHom _ (partialFrobenius_preimage_curveOpen f S ha U).ge
        (e.app 1).hom) :) ≪≫
          ((FiniteLocallyFreeSheaf.pullback _).mapIso (partialFrobeniusLastIso h F)).symm)
    fun j ↦ (FiniteLocallyFreeSheaf.pullback _).mapIso (partialFrobeniusCastSuccIso h E j) ≪≫
      e.app j.succ ≪≫
        ((FiniteLocallyFreeSheaf.pullback _).mapIso (partialFrobeniusCastSuccIso h F j)).symm

private theorem partialFrobeniusApp_castSucc_hom_comp (e : IsoOver U E F) (j : Fin (m + 1)) :
    (partialFrobeniusApp h e j.castSucc).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusCastSuccIso h F j).hom =
      (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusCastSuccIso h E j).hom ≫
        (e.app j.succ).hom := by
  simp [partialFrobeniusApp, ← Functor.map_comp]

private theorem partialFrobeniusApp_last_hom_comp (e : IsoOver U E F) :
    (partialFrobeniusApp h e (Fin.last (m + 1))).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusLastIso h F).hom =
      (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusLastIso h E).hom ≫
        pullbackOpenHom _ (partialFrobenius_preimage_curveOpen f S ha U).ge (e.app 1).hom := by
  simp [partialFrobeniusApp, ← Functor.map_comp]

/-- The **partial Frobenius of an isomorphism over `U`**: the isomorphisms `e₁, …, e_{m + 1}` on the
first `m + 1` bundles, and the Frobenius twist of `e₁` on the last one. -/
protected def partialFrobenius (e : IsoOver U E F) :
    IsoOver U ((GlobalShtuka.partialFrobenius h).obj E)
      ((GlobalShtuka.partialFrobenius h).obj F) where
  app := partialFrobeniusApp h e
  -- In both fields the faces of the cubes agree with the given squares only by unfolding indices:
  -- `j.castSucc.succ` is `j.succ.castSucc`, `(Fin.last m).succ` is `Fin.last (m + 1)`, and
  -- `Fin.castSucc 0` and `Fin.succ 0` are `0` and `1`. The types of the components depend on the
  -- index, so the cubes are composed as terms.
  comm j W hV hA _ := by
    induction j using Fin.lastCases with
    | cast j =>
      have hE := CommSq.restrictOpenHom hA ⟨partialFrobenius_obj_modification_castSucc h E j⟩
      have hF := CommSq.restrictOpenHom hA ⟨partialFrobenius_obj_modification_castSucc h F j⟩
      rw [FiniteLocallyFreeSheaf.restrictOpenHom_trans] at hE hF
      exact cube_lemma_of_mono (h0xx := hE.w) (h1xx := hF.w)
        (hx0x := (CommSq.restrictOpenHom hV
          ⟨partialFrobeniusApp_castSucc_hom_comp h e j.castSucc⟩).w)
        (hx1x := (CommSq.restrictOpenHom hV ⟨partialFrobeniusApp_castSucc_hom_comp h e j.succ⟩).w)
        (hxx1 := e.comm j.succ hV (hA.trans (h.castSucc_le j)) (hA.trans (h.castSucc_le j)))
    | last =>
      have hE := CommSq.restrictOpenHom hA ⟨partialFrobenius_obj_modification_last h E⟩
      have hF := CommSq.restrictOpenHom hA ⟨partialFrobenius_obj_modification_last h F⟩
      rw [restrictOpenHom_closingIso_hom] at hE hF
      have hl := CommSq.restrictOpenHom hV ⟨partialFrobeniusApp_last_hom_comp h e⟩
      rw [Scheme.Hom.restrictOpenHom_pullbackOpenHom] at hl
      exact cube_lemma_of_mono (h0xx := hE.w) (h1xx := hF.w)
        (hx0x := (CommSq.restrictOpenHom hV
          ⟨partialFrobeniusApp_castSucc_hom_comp h e (Fin.last m)⟩).w)
        (hx1x := hl.w) (hxx1 := (e.restrictOpenHom_app_last_comp_closingIso_hom hV _).symm)
  frobeniusIso_hom_comp_app_last := by
    have hE := congrArg (FiniteLocallyFreeSheaf.pullback (curveOpen f S U).ι).map
      (partialFrobenius_obj_frobeniusIso_hom h E)
    have hF := congrArg (FiniteLocallyFreeSheaf.pullback (curveOpen f S U).ι).map
      (partialFrobenius_obj_frobeniusIso_hom h F)
    rw [Functor.map_comp] at hE hF
    exact cube_lemma_of_mono (h0xx := hE.trans (Category.comp_id _).symm)
      (h1xx := hF.trans (Category.comp_id _).symm)
      (hx0x := (CommSq.pullbackOpenHom _ (partialFrobenius_preimage_curveOpen f S ha U).ge
        ⟨partialFrobeniusApp_castSucc_hom_comp h e 0⟩).w)
      (hx1x := partialFrobeniusApp_last_hom_comp h e)
      (hxx1 := (Category.id_comp _).trans (Category.comp_id _).symm)

section

variable (e : IsoOver U E F)

/-- The partial Frobenius of `e` is `e_{j + 1}` on the bundle `E_{j + 1}`, for `j ≤ m`. -/
@[reassoc (attr := simp)]
theorem partialFrobenius_app_castSucc_hom_comp (j : Fin (m + 1)) :
    ((e.partialFrobenius h).app j.castSucc).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusCastSuccIso h F j).hom =
      (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusCastSuccIso h E j).hom ≫
        (e.app j.succ).hom :=
  partialFrobeniusApp_castSucc_hom_comp h e j

/-- The partial Frobenius of `e` is the Frobenius twist of `e₁` on the last bundle `E₁^τ`. -/
@[reassoc (attr := simp)]
theorem partialFrobenius_app_last_hom_comp :
    ((e.partialFrobenius h).app (Fin.last (m + 1))).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusLastIso h F).hom =
      (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusLastIso h E).hom ≫
        pullbackOpenHom _ (partialFrobenius_preimage_curveOpen f S ha U).ge (e.app 1).hom :=
  partialFrobeniusApp_last_hom_comp h e

@[reassoc (attr := simp)]
theorem partialFrobenius_app_castSucc_inv_comp (j : Fin (m + 1)) :
    ((e.partialFrobenius h).app j.castSucc).inv ≫
        (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusCastSuccIso h E j).hom =
      (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusCastSuccIso h F j).hom ≫
        (e.app j.succ).inv := by
  rw [Iso.inv_comp_eq, partialFrobenius_app_castSucc_hom_comp_assoc, Iso.hom_inv_id,
    Category.comp_id]

@[reassoc (attr := simp)]
theorem partialFrobenius_app_last_inv_comp :
    ((e.partialFrobenius h).app (Fin.last (m + 1))).inv ≫
        (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusLastIso h E).hom =
      (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusLastIso h F).hom ≫
        pullbackOpenHom _ (partialFrobenius_preimage_curveOpen f S ha U).ge (e.app 1).inv := by
  rw [Iso.inv_comp_eq, partialFrobenius_app_last_hom_comp_assoc,
    ← Scheme.Hom.pullbackOpenHom_comp, Iso.hom_inv_id]
  simp

/-- Isomorphisms over `U` to the partial Frobenius of `F` are equal if their composites with the
identifications of the first `m + 1` bundles with `F₁, …, F_{m + 1}` agree. -/
theorem ext_partialFrobenius {G : GlobalShtuka ha c' n x'}
    {d d' : IsoOver U G ((GlobalShtuka.partialFrobenius h).obj F)}
    (H : ∀ j : Fin (m + 1), (d.app j.castSucc).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusCastSuccIso h F j).hom =
      (d'.app j.castSucc).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (partialFrobeniusCastSuccIso h F j).hom) : d = d' :=
  ext_of_app_castSucc fun j ↦ (cancel_mono _).1 (H j)

@[simp] theorem partialFrobenius_ofIso (e : E ≅ F) (U : X.Opens) :
    (ofIso e U).partialFrobenius h = ofIso ((GlobalShtuka.partialFrobenius h).mapIso e) U :=
  ext_partialFrobenius h fun j ↦ by
    simp [← Functor.map_comp]

@[simp] theorem partialFrobenius_trans {G : GlobalShtuka ha c n x} (e' : IsoOver U F G) :
    (e.trans e').partialFrobenius h = (e.partialFrobenius h).trans (e'.partialFrobenius h) :=
  ext_partialFrobenius h fun j ↦ by simp

@[simp] theorem partialFrobenius_mono {U' : X.Opens} (hU : U' ≤ U) :
    (e.mono hU).partialFrobenius h = (e.partialFrobenius h).mono hU :=
  ext_partialFrobenius h fun j ↦ by
    have := (CommSq.restrictOpenHom (curveOpen_mono f S hU)
      ⟨e.partialFrobenius_app_castSucc_hom_comp h j⟩).w
    simp [this]

@[simp] theorem partialFrobenius_refl (U : X.Opens) (E : GlobalShtuka ha c n x) :
    (refl U E).partialFrobenius h = refl U ((GlobalShtuka.partialFrobenius h).obj E) :=
  ext_partialFrobenius h fun j ↦ by simp

@[simp] theorem partialFrobenius_symm : e.symm.partialFrobenius h = (e.partialFrobenius h).symm :=
  ext_partialFrobenius h fun j ↦ by simp

end

end IsoOver

/-- The partial Frobenius acts on isomorphisms over `U` by `IsoOver.partialFrobenius`. -/
protected def LocalExtension.partialFrobenius (h : IsPartialFrobeniusAdmissible ha c x c' x') :
    LocalExtension (partialFrobenius (n := n) h) where
  map e := e.partialFrobenius h
  map_ofIso e U := IsoOver.partialFrobenius_ofIso h e U
  map_trans e e' := e.partialFrobenius_trans h e'
  map_mono e hU := e.partialFrobenius_mono h hU

@[simp] theorem LocalExtension.partialFrobenius_map (h : IsPartialFrobeniusAdmissible ha c x c' x')
    (e : IsoOver U E F) : (LocalExtension.partialFrobenius h).map e = e.partialFrobenius h := (rfl)

section BaseChange

variable {S' : Over (Spec (.of k))} {J J' : Type*} [Fintype J] [Fintype J']
  {d : J → Fin (m + 1)} {y : J → (S' ⟶ Over.mk f)}
  {d' : J' → Fin (m + 1)} {y' : J' → (S' ⟶ Over.mk f)} (φ : S' ⟶ S)
  (hφ : ∀ j, legsCompl d y j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c x j)
  (hφ' : ∀ j, legsCompl d' y' j ≤ baseChangeMap f φ ⁻¹ᵁ legsCompl c' x' j)
  (h : IsPartialFrobeniusAdmissible ha c x c' x') (h' : IsPartialFrobeniusAdmissible ha d y d' y')

/-- The isomorphism `partialFrobeniusBaseChange` between the partial Frobenius of a base change and
the base change of the partial Frobenius is natural for isomorphisms over opens of `X`. -/
theorem partialFrobeniusBaseChange_naturality_isoOver (e : IsoOver U E F) :
    (((LocalExtension.partialFrobenius h).comp (.baseChange φ hφ')).map e).trans
        (.ofIso ((partialFrobeniusBaseChange φ hφ hφ' h h').app F) U) =
      (IsoOver.ofIso ((partialFrobeniusBaseChange φ hφ hφ' h h').app E) U).trans
        (((LocalExtension.baseChange φ hφ).comp (.partialFrobenius h')).map e) := by
  refine IsoOver.ext_partialFrobenius h' fun j ↦ ?_
  have h₁ := (CommSq.pullbackOpenHom _ (baseChangeMap_preimage_curveOpen f φ U).ge
    ⟨e.partialFrobenius_app_castSucc_hom_comp h j⟩).w
  have h₂ := ((LocalExtension.baseChange φ hφ).map e).partialFrobenius_app_castSucc_hom_comp h' j
  rw [LocalExtension.baseChange_map_app_hom] at h₂
  have h₃ (E : GlobalShtuka ha c n x) := congrArg (FiniteLocallyFreeSheaf.pullback
    (curveOpen f S' U).ι).map
      (partialFrobeniusBaseChange_hom_app_hom_hom_app_castSucc φ hφ hφ' h h' E j)
  simp only [Functor.map_comp] at h₃
  simp only [IsoOver.trans_toIsoOver, ModificationChain.IsoOver.trans_app, Iso.trans_hom,
    IsoOver.ofIso_app_hom, Iso.app_hom, LocalExtension.comp_map, Category.assoc,
    LocalExtension.partialFrobenius_map]
  -- the bundles of a base change agree with the pulled back bundles only by unfolding, so the
  -- equations are composed as terms
  exact (congrArg₂ (· ≫ ·) (LocalExtension.baseChange_map_app_hom φ hφ' _ _) (h₃ F)).trans
    (h₁.trans ((congrArg (· ≫ _) (h₃ E)).symm.trans
      ((Category.assoc _ _ _).trans (congrArg _ h₂.symm))))

end BaseChange

section Iterate

/-- The `r`-fold partial Frobenius acts on isomorphisms over `U` by the `r`-fold composite of
`IsoOver.partialFrobenius`. -/
-- The body is exposed because the statements of the isomorphisms relating the iterated partial
-- Frobenius of Hecke correspondences to the partial Frobenius typecheck only by unfolding it.
@[expose]
protected def LocalExtension.iteratePartialFrobenius {I : ℕ → Type*} [∀ i, Fintype (I i)]
    {c : ∀ i, I i → Fin (m + 1)} {x : ∀ i, I i → (S ⟶ Over.mk f)} : ∀ {r : ℕ}
    (h : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1))),
    LocalExtension (iteratePartialFrobenius (n := n) h)
  | 0, _ => .id ha n _ _
  | r + 1, h => (LocalExtension.partialFrobenius (h 0 r.succ_pos)).comp <|
      LocalExtension.iteratePartialFrobenius (I := fun i ↦ I (i + 1))
        fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)

variable {I : ℕ → Type*} [∀ i, Fintype (I i)] {c : ∀ i, I i → Fin (m + 1)}
  {x : ∀ i, I i → (S ⟶ Over.mk f)} {E F : GlobalShtuka ha (c 0) n (x 0)}

/-! The functor `GlobalShtuka.iteratePartialFrobenius` is by definition the identity for `r = 0`,
and the first partial Frobenius followed by the `r`-fold one for `r + 1`. The bundles of an iterated
partial Frobenius, and so the types of the morphisms below, agree with those of the identity and of
the composite only by unfolding it. Rewriting the functor would change these types, so in this
section the equations are composed as terms. -/

theorem LocalExtension.iteratePartialFrobenius_zero_map
    (h : ∀ i < 0, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
    (e : IsoOver U E F) : (LocalExtension.iteratePartialFrobenius h).map e = e :=
  LocalExtension.id_map e

theorem LocalExtension.iteratePartialFrobenius_succ_map {r : ℕ}
    (h : ∀ i < r + 1, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
    (e : IsoOver U E F) : (LocalExtension.iteratePartialFrobenius h).map e =
      (LocalExtension.iteratePartialFrobenius (I := fun i ↦ I (i + 1))
        fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)).map (e.partialFrobenius (h 0 r.succ_pos)) :=
  LocalExtension.comp_map ..

/-- `iterateBundleIso` is natural for isomorphisms over opens of `X`. -/
theorem iterateBundleIso_naturality_isoOver {r : ℕ}
    (h : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
    (e : IsoOver U E F) {j i : ℕ} (hr : j + r = i) (hi : i < m + 2) :
    (((LocalExtension.iteratePartialFrobenius h).map e).app ⟨j, by omega⟩).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (iterateBundleIso h F j i hr hi).hom =
      (FiniteLocallyFreeSheaf.pullback _).map (iterateBundleIso h E j i hr hi).hom ≫
        (e.app ⟨i, hi⟩).hom := by
  induction r generalizing j i I with
  | zero =>
    obtain rfl : j = i := hr
    rw [iterateBundleIso_zero_hom, iterateBundleIso_zero_hom,
      LocalExtension.iteratePartialFrobenius_zero_map]
    exact (Functor.map_id_comp_eq_comp_map_id _ _ rfl).symm
  | succ r ih =>
    obtain _ | i := i
    · omega
    have h' := fun i (hi : i < r) ↦ h (i + 1) (Nat.succ_lt_succ hi)
    rw [iterateBundleIso_succ_hom h F (by omega) (by omega),
      iterateBundleIso_succ_hom h E (by omega) (by omega),
      LocalExtension.iteratePartialFrobenius_succ_map]
    exact CommSq.vert_comp_w_of_eq
      (ih h' (e.partialFrobenius (h 0 r.succ_pos)) (i := i) (by omega) (by omega))
      (e.partialFrobenius_app_castSucc_hom_comp (h 0 r.succ_pos) ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
      (Functor.map_comp _ _ _).symm (Functor.map_comp _ _ _).symm

/-- `iterateBundleTwistIso` is natural for isomorphisms over opens of `X`. -/
theorem iterateBundleTwistIso_naturality_isoOver {r : ℕ}
    (h : ∀ i < r, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
    (e : IsoOver U E F) {j i : ℕ} (hr : j + r = i + (m + 1)) (hj : j < m + 2) (hi : i < m + 2) :
    (((LocalExtension.iteratePartialFrobenius h).map e).app ⟨j, hj⟩).hom ≫
        (FiniteLocallyFreeSheaf.pullback _).map (iterateBundleTwistIso h F j i hr hj hi).hom =
      (FiniteLocallyFreeSheaf.pullback _).map (iterateBundleTwistIso h E j i hr hj hi).hom ≫
        pullbackOpenHom _ (partialFrobenius_preimage_curveOpen f S ha U).ge
          (e.app ⟨i, hi⟩).hom := by
  induction i generalizing r I with
  | zero =>
    rw [iterateBundleTwistIso_zero_hom h F (by omega),
      iterateBundleTwistIso_zero_hom h E (by omega)]
    exact CommSq.vert_comp_w_of_eq
      (iterateBundleIso_naturality_isoOver h e (i := m + 1) (by omega) (by omega))
      (CommSq.horiz_inv (f := (FiniteLocallyFreeSheaf.pullback _).mapIso E.frobeniusIso)
        (i := (FiniteLocallyFreeSheaf.pullback _).mapIso F.frobeniusIso)
          ⟨e.frobeniusIso_hom_comp_app_last⟩).w.symm
      (Functor.map_comp _ _ _).symm (Functor.map_comp _ _ _).symm
  | succ i ih =>
    obtain _ | r := r
    · omega
    have h' := fun i (hi : i < r) ↦ h (i + 1) (Nat.succ_lt_succ hi)
    rw [iterateBundleTwistIso_succ_hom h F (by omega) (by omega) (by omega),
      iterateBundleTwistIso_succ_hom h E (by omega) (by omega) (by omega),
      LocalExtension.iteratePartialFrobenius_succ_map]
    exact CommSq.vert_comp_w_of_eq
      (ih h' (e.partialFrobenius (h 0 r.succ_pos)) (by omega) (by omega))
      (CommSq.pullbackOpenHom _ (partialFrobenius_preimage_curveOpen f S ha U).ge
        ⟨e.partialFrobenius_app_castSucc_hom_comp (h 0 r.succ_pos) ⟨i, by omega⟩⟩).w
      (Functor.map_comp _ _ _).symm (Functor.map_comp _ _ _).symm

/-- The isomorphism `iteratePartialFrobeniusIso` between the `(m + 1)`-fold partial Frobenius and
the base change along the `q`-power Frobenius of `S` is natural for isomorphisms over opens of `X`.
-/
theorem iteratePartialFrobeniusIso_naturality_isoOver
    (h : ∀ i < m + 1, IsPartialFrobeniusAdmissible ha (c i) (x i) (c (i + 1)) (x (i + 1)))
    (e : IsoOver U E F) :
    ((LocalExtension.iteratePartialFrobenius h).map e).trans
        (.ofIso ((iteratePartialFrobeniusIso h).app F) U) =
      (IsoOver.ofIso ((iteratePartialFrobeniusIso h).app E) U).trans
        ((LocalExtension.baseChange (qPowerFrobeniusOver k a ha S)
          (legsCompl_iterate_le_baseChangeMap_preimage h)).map e) := by
  refine IsoOver.ext_of_app fun j ↦ ?_
  simp only [IsoOver.trans_toIsoOver, ModificationChain.IsoOver.trans_app, Iso.trans_hom,
    IsoOver.ofIso_app_hom, Iso.app_hom, iteratePartialFrobeniusIso_hom_app_hom_hom_app,
    LocalExtension.baseChange_map_app_hom]
  -- the bundles of a base change agree with the pulled back bundles only by unfolding `baseChange`,
  -- so the squares are pasted as terms
  exact CommSq.vert_comp_w_of_eq
    (iterateBundleTwistIso_naturality_isoOver h e rfl j.isLt j.isLt)
    (FiniteLocallyFreeSheaf.pullbackOpenHom_comp_map_frobeniusTwistIso_hom_app _ _)
    (Functor.map_comp _ _ _).symm (Functor.map_comp _ _ _).symm

end Iterate

end
end TauCeti.AlgebraicGeometry.GlobalShtuka
