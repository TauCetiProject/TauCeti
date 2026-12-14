/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Edge
public import TauCeti.Algebra.Homology.SpectralObject.SpectralSequenceMap

/-!
# The edge map from the abutment to the first page

Let `X` be a spectral object in an abelian category, indexed by `EInt`, with its `E₂` cohomological
spectral sequence, whose first page (numbered `2`) has at `(p, q)` the object `H^n(q ≤ q + 1)`,
`n = p + q`. Suppose that `H^{n-1}(q + 1 ≤ ⊤)` and `H^n(q + 1 ≤ ⊤)` vanish: no differential
reaches the object at `(p, q)` on any page, and the piece `F_{q+1} H^n` of the filtration of the
abutment is the whole abutment. For a first-quadrant spectral object this is the case of the column
`p = 0`, that is `q = n`.

Then `H^n(q ≤ q + 1) ⟶ H^n(q ≤ ⊤)` is an isomorphism, and the **edge map**
`X.abutmentToFirstPageX pq n` from the abutment `H^n(⊥ ≤ ⊤)` to the object at `pq = (p, q)` on the
first page is the map `H^n(⊥ ≤ ⊤) ⟶ H^n(q ≤ ⊤)` followed by the inverse of this isomorphism and by
the identification of `H^n(q ≤ q + 1)` with the first page. On the classes coming from
`H^n(⊥ ≤ q + 1)` it is the map `H^n(⊥ ≤ q + 1) ⟶ H^n(q ≤ q + 1)`
(`H_map_comp_abutmentToFirstPageX`), its kernel is the piece `F_q H^n` of the filtration
(`abutmentToFirstPageX_exact`), and it is natural in `X` (`abutmentToFirstPageX_naturality`).

It factors as the projection `X.abutmentToEInfty q n` of the abutment onto the graded piece
`E_∞ = F_{q+1} H^n / F_q H^n`, followed by a monomorphism `X.EInftyToFirstPageX pq n` from `E_∞`
to the first page (`abutmentToEInfty_EInftyToFirstPageX`): this is the classical description
`H^n ↠ E_∞^{p,q} ↪ E₂^{p,q}` of the edge map onto a column from which no differential starts.

This is the edge map dual to the edge map `X.EInftyToAbutment` from the bottom row into the
abutment, of `TauCeti.Algebra.Homology.SpectralObject.Edge`.

## Main definitions and results

* `CategoryTheory.Abelian.SpectralObject.abutmentToFirstPageX`: the edge map
  `H^n(⊥ ≤ ⊤) ⟶ E₂^{p,q}`, characterized by `H_map_comp_abutmentToFirstPageX`.
* `CategoryTheory.Abelian.SpectralObject.abutmentToFirstPageX_exact`: the sequence
  `F_q H^n ⟶ H^n(⊥ ≤ ⊤) ⟶ E₂^{p,q}` is exact.
* `CategoryTheory.Abelian.SpectralObject.abutmentToFirstPageX_naturality`: naturality.
* `CategoryTheory.Abelian.SpectralObject.EInftyToFirstPageX`: the monomorphism
  `E_∞^{p,q} ⟶ E₂^{p,q}` through which the edge map factors.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Section 5.2, for the edge maps of a first-quadrant spectral sequence.
-/

public section

namespace CategoryTheory.Abelian.SpectralObject

open ComposableArrows Limits

variable {C : Type*} [Category* C] [Abelian C] (X : SpectralObject C EInt)

section

variable (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2)
  (h₀ : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)))))
  (h₁ : IsZero ((X.H n).obj (mk₁ (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)))))

include h₀ h₁ in
/-- When `H^{n-1}(q + 1 ≤ ⊤)` and `H^n(q + 1 ≤ ⊤)` vanish, the map
`H^n(q ≤ q + 1) ⟶ H^n(q ≤ ⊤)` is an isomorphism. -/
private lemma isIso_H_map_twoδ₂Toδ₁_of_isZero :
    IsIso ((X.H n).map (twoδ₂Toδ₁ (homOfLE (coe_le_coe_add_one pq.2))
      (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (homOfLE le_top) (Subsingleton.elim _ _))) :=
  X.isIso_H_map_twoδ₂Toδ₁ (n - 1) n (by omega) _ _ _ _ h₀ h₁

/-- **The edge map from the abutment to the first page.** When `H^{n-1}(q + 1 ≤ ⊤)` and
`H^n(q + 1 ≤ ⊤)` vanish, the map `H^n(⊥ ≤ ⊤) ⟶ H^n(q ≤ ⊤) ≅ H^n(q ≤ q + 1)` to the object at
`pq = (p, q)`, `n = p + q`, on the first page (numbered `2`) of the spectral sequence. -/
noncomputable def abutmentToFirstPageX :
    X.abutment n ⟶ ((X.spectralSequence coreE₂Cohomological).page 2).X pq :=
  have := X.isIso_H_map_twoδ₂Toδ₁_of_isZero pq n h₀ h₁
  (X.H n).map (twoδ₁Toδ₀ (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
      (homOfLE (le_top : (pq.2 : EInt) ≤ ⊤)) (homOfLE bot_le) (Subsingleton.elim _ _)) ≫
    CategoryTheory.inv ((X.H n).map (twoδ₂Toδ₁ (homOfLE (coe_le_coe_add_one pq.2))
      (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (homOfLE le_top) (Subsingleton.elim _ _))) ≫
    (X.spectralSequenceFirstPageXIso coreE₂Cohomological pq pq.2 ((pq.2 + 1 : ℤ) : EInt)
      rfl rfl n hn).inv

/-- The edge map `X.abutmentToFirstPageX`, followed by the identification of the first page with
`H^n(q ≤ q + 1)` and by `H^n(q ≤ q + 1) ⟶ H^n(q ≤ ⊤)`, is the map `H^n(⊥ ≤ ⊤) ⟶ H^n(q ≤ ⊤)`. -/
@[reassoc]
lemma abutmentToFirstPageX_comp_spectralSequenceFirstPageXIso_hom_comp_H_map :
    X.abutmentToFirstPageX pq n hn h₀ h₁ ≫
        (X.spectralSequenceFirstPageXIso coreE₂Cohomological pq pq.2 ((pq.2 + 1 : ℤ) : EInt)
          rfl rfl n hn).hom ≫
        (X.H n).map (twoδ₂Toδ₁ (homOfLE (coe_le_coe_add_one pq.2))
          (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (homOfLE le_top)
          (Subsingleton.elim _ _)) =
      (X.H n).map (twoδ₁Toδ₀ (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
        (homOfLE (le_top : (pq.2 : EInt) ≤ ⊤)) (homOfLE bot_le) (Subsingleton.elim _ _)) := by
  simp [abutmentToFirstPageX]

/-- **The edge map on the classes coming from `H^n(⊥ ≤ q + 1)`.** The map
`H^n(⊥ ≤ q + 1) ⟶ H^n(⊥ ≤ ⊤)` followed by the edge map `X.abutmentToFirstPageX` is the map
`H^n(⊥ ≤ q + 1) ⟶ H^n(q ≤ q + 1)` followed by the identification with the first page. Since the
first map is an epimorphism (`F_{q+1} H^n` is the whole abutment), this characterizes the edge
map. -/
@[reassoc]
lemma H_map_comp_abutmentToFirstPageX :
    (X.H n).map (twoδ₂Toδ₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((pq.2 + 1 : ℤ) : EInt)))
        (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (homOfLE bot_le)
        (Subsingleton.elim _ _)) ≫ X.abutmentToFirstPageX pq n hn h₀ h₁ =
      (X.H n).map (twoδ₁Toδ₀ (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
        (homOfLE (coe_le_coe_add_one pq.2)) (homOfLE bot_le) (Subsingleton.elim _ _)) ≫
      (X.spectralSequenceFirstPageXIso coreE₂Cohomological pq pq.2 ((pq.2 + 1 : ℤ) : EInt)
        rfl rfl n hn).inv := by
  have := X.isIso_H_map_twoδ₂Toδ₁_of_isZero pq n h₀ h₁
  rw [← cancel_mono ((X.spectralSequenceFirstPageXIso coreE₂Cohomological pq pq.2
      ((pq.2 + 1 : ℤ) : EInt) rfl rfl n hn).hom ≫ (X.H n).map (twoδ₂Toδ₁
        (homOfLE (coe_le_coe_add_one pq.2)) (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤))
        (homOfLE le_top) (Subsingleton.elim _ _))), Category.assoc,
    abutmentToFirstPageX_comp_spectralSequenceFirstPageXIso_hom_comp_H_map, Category.assoc,
    Iso.inv_hom_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
  -- both sides are induced by the unique morphism from `⊥ ≤ q + 1` to `q ≤ ⊤`
  congr 1

/-- The edge map `X.abutmentToFirstPageX` vanishes on the piece `F_q H^n` of the filtration. -/
@[reassoc (attr := simp)]
lemma abutmentFiltrationι_abutmentToFirstPageX :
    X.abutmentFiltrationι pq.2 n ≫ X.abutmentToFirstPageX pq n hn h₀ h₁ = 0 := by
  rw [← cancel_epi (X.pOpcycles (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2))
    (homOfLE (le_top : (pq.2 : EInt) ≤ ⊤)) n), pOpcycles_abutmentFiltrationι_assoc,
    abutmentToFirstPageX, X.zero₂_assoc, zero_comp, comp_zero]

/-- **The kernel of the edge map.** The sequence `F_q H^n ⟶ H^n(⊥ ≤ ⊤) ⟶ E₂^{p,q}`, the embedding
of the piece `F_q H^n` of the filtration followed by the edge map `X.abutmentToFirstPageX`, is
exact. -/
theorem abutmentToFirstPageX_exact :
    (ShortComplex.mk _ _ (X.abutmentFiltrationι_abutmentToFirstPageX pq n hn h₀ h₁)).Exact := by
  have := X.isIso_H_map_twoδ₂Toδ₁_of_isZero pq n h₀ h₁
  -- Up to the isomorphism `H^n(q ≤ ⊤) ≅ E₂^{p,q}`, it is the exact sequence
  -- `H^n(⊥ ≤ q) ⟶ H^n(⊥ ≤ ⊤) ⟶ H^n(q ≤ ⊤)`, whose first map factors through the epimorphism
  -- `H^n(⊥ ≤ q) ⟶ F_q H^n`.
  have hS := X.exact₂ (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2)) (homOfLE (le_top : (pq.2 : EInt) ≤ ⊤))
    (homOfLE bot_le) (Subsingleton.elim _ _) n
  let ψ : X.sc₂ (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2)) (homOfLE (le_top : (pq.2 : EInt) ≤ ⊤))
      (homOfLE bot_le) (Subsingleton.elim _ _) n ⟶
      ShortComplex.mk _ _ (X.abutmentFiltrationι_abutmentToFirstPageX pq n hn h₀ h₁) :=
    ShortComplex.homMk
      (X.pOpcycles (homOfLE (bot_le : (⊥ : EInt) ≤ pq.2)) (homOfLE (le_top : (pq.2 : EInt) ≤ ⊤)) n)
      (𝟙 _) (CategoryTheory.inv ((X.H n).map (twoδ₂Toδ₁ (homOfLE (coe_le_coe_add_one pq.2))
        (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)) (homOfLE le_top)
        (Subsingleton.elim _ _))) ≫
        (X.spectralSequenceFirstPageXIso coreE₂Cohomological pq pq.2 ((pq.2 + 1 : ℤ) : EInt)
          rfl rfl n hn).inv) (by simp [sc₂]) (by simp [sc₂, abutmentToFirstPageX])
  have : Epi ψ.τ₁ := inferInstanceAs (Epi (cokernel.π _))
  have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono ψ.τ₃ := inferInstanceAs (Mono (CategoryTheory.inv _ ≫ _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1 hS

variable {Y : SpectralObject C EInt} (φ : X ⟶ Y)
  (h₀' : IsZero ((Y.H (n - 1)).obj (mk₁ (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)))))
  (h₁' : IsZero ((Y.H n).obj (mk₁ (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)))))

/-- **Naturality of the edge map.** The edge maps `abutmentToFirstPageX` commute with the maps
induced by a morphism `φ` of spectral objects on the abutments and on the first pages. -/
@[reassoc]
lemma abutmentToFirstPageX_naturality :
    (φ.hom n).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        Y.abutmentToFirstPageX pq n hn h₀' h₁' =
      X.abutmentToFirstPageX pq n hn h₀ h₁ ≫
        spectralSequencePageXMap coreE₂Cohomological φ 2 le_rfl pq := by
  have := Y.isIso_H_map_twoδ₂Toδ₁_of_isZero pq n h₀' h₁'
  rw [← cancel_mono ((Y.spectralSequenceFirstPageXIso coreE₂Cohomological pq pq.2
      ((pq.2 + 1 : ℤ) : EInt) rfl rfl n hn).hom ≫ (Y.H n).map (twoδ₂Toδ₁
        (homOfLE (coe_le_coe_add_one pq.2)) (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤))
        (homOfLE le_top) (Subsingleton.elim _ _))), Category.assoc,
    abutmentToFirstPageX_comp_spectralSequenceFirstPageXIso_hom_comp_H_map, Category.assoc,
    spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom_assoc,
    ← (φ.hom n).naturality, ← (φ.hom n).naturality,
    abutmentToFirstPageX_comp_spectralSequenceFirstPageXIso_hom_comp_H_map_assoc]

end

section EInfty

variable (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2)
  (h₀ : IsZero ((X.H (n - 1)).obj (mk₁ (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)))))
  (h₁ : IsZero ((X.H n).obj (mk₁ (homOfLE (le_top : ((pq.2 + 1 : ℤ) : EInt) ≤ ⊤)))))

/-- The monomorphism `E_∞^{p,q} ⟶ E₂^{p,q}` from the graded piece `F_{q+1} H^n / F_q H^n` of the
abutment to the first page, when no differential reaches `(p, q)`: the map induced by the edge
map `X.abutmentToFirstPageX` on the cokernel of `F_q H^n ⟶ F_{q+1} H^n`. -/
noncomputable def EInftyToFirstPageX :
    X.EInfty pq.2 n ⟶ ((X.spectralSequence coreE₂Cohomological).page 2).X pq :=
  (X.EInftyIsoCokernel pq.2 n).hom ≫
    cokernel.desc (X.abutmentFiltrationMap pq.2 n)
      (X.abutmentFiltrationι (pq.2 + 1) n ≫ X.abutmentToFirstPageX pq n hn h₀ h₁)
      (by simp)

/-- **The edge map factors through `E_∞`.** The edge map `X.abutmentToFirstPageX` is the
projection `X.abutmentToEInfty q n` of the abutment onto `E_∞^{p,q}`, followed by the
monomorphism `X.EInftyToFirstPageX` into the first page. -/
@[reassoc]
lemma abutmentToEInfty_EInftyToFirstPageX :
    have := X.isIso_abutmentFiltrationι h₁
    X.abutmentToEInfty pq.2 n ≫ X.EInftyToFirstPageX pq n hn h₀ h₁ =
      X.abutmentToFirstPageX pq n hn h₀ h₁ := by
  have := X.isIso_abutmentFiltrationι h₁
  simp [abutmentToEInfty_def, EInftyToFirstPageX]

/-- The map `X.EInftyToFirstPageX` from `E_∞^{p,q}` to the first page is a monomorphism. -/
instance mono_EInftyToFirstPageX : Mono (X.EInftyToFirstPageX pq n hn h₀ h₁) := by
  have := X.isIso_abutmentFiltrationι h₁
  -- `F_q H^n ⟶ F_{q+1} H^n ⟶ E₂^{p,q}` is exact, being isomorphic to the exact sequence
  -- `F_q H^n ⟶ H^n(⊥ ≤ ⊤) ⟶ E₂^{p,q}` through the embedding of `F_{q+1} H^n`.
  have hS : (ShortComplex.mk (X.abutmentFiltrationMap pq.2 n)
      (X.abutmentFiltrationι (pq.2 + 1) n ≫ X.abutmentToFirstPageX pq n hn h₀ h₁)
      (by simp)).Exact :=
    ShortComplex.exact_of_iso (S₁ := ShortComplex.mk _ _
        (X.abutmentFiltrationι_abutmentToFirstPageX pq n hn h₀ h₁))
      (ShortComplex.isoMk (Iso.refl _) (asIso (X.abutmentFiltrationι (pq.2 + 1) n)).symm
        (Iso.refl _) (by simp) (by simp))
      (X.abutmentToFirstPageX_exact pq n hn h₀ h₁)
  have := (ShortComplex.exact_iff_mono_cokernel_desc _).1 hS
  rw [EInftyToFirstPageX]
  infer_instance

include hn in
/-- The limit object `E_∞^{p,q}` vanishes when the object at `pq = (p, q)` on the first page
does, being a subquotient of it. -/
lemma isZero_EInfty_of_isZero_page_two
    (h : IsZero (((X.spectralSequence coreE₂Cohomological).page 2).X pq)) :
    IsZero (X.EInfty pq.2 n) :=
  X.isZero_E_of_isZero_H _ _ _ _ _ _ (h.of_iso (X.spectralSequenceFirstPageXIso
    coreE₂Cohomological pq pq.2 ((pq.2 + 1 : ℤ) : EInt) rfl rfl n hn).symm)

/-- The edge map from `E_∞^{n-a,a}` into the abutment, for `a < q` with `F_a H^n = 0`, followed by
the edge map `X.abutmentToFirstPageX` to `E₂^{p,q}`, vanishes. -/
@[reassoc (attr := simp)]
lemma EInftyToAbutment_abutmentToFirstPageX (a : ℤ) (h : IsZero (X.abutmentFiltration a n))
    (ha : a < pq.2) :
    X.EInftyToAbutment a n h ≫ X.abutmentToFirstPageX pq n hn h₀ h₁ = 0 := by
  rw [EInftyToAbutment_def, Category.assoc, ← cancel_epi (X.EInftyIsoCokernel a n).inv,
    Iso.inv_hom_id_assoc, ← cancel_epi (cokernel.π _), cokernel.π_desc_assoc,
    ← X.abutmentFiltrationMapOfLE_ι (a + 1) pq.2 n (by omega), Category.assoc,
    abutmentFiltrationι_abutmentToFirstPageX, comp_zero, comp_zero, comp_zero]

/-- **Exactness at the abutment of the two edge maps.** Let `a < q` be such that the piece
`F_a H^n` of the filtration vanishes, and the objects `E₂^{n-s,s}` of the first page vanish for
`a < s < q`. Then the edge map `E_∞^{n-a,a} ⟶ H^n(⊥ ≤ ⊤)` (`X.EInftyToAbutment`), followed by the
edge map `H^n(⊥ ≤ ⊤) ⟶ E₂^{p,q}` (`X.abutmentToFirstPageX`), is exact. For a first-quadrant
spectral object, with `a = 0` and `q = n ≥ 1`, this is the exactness of
`E_∞^{n,0} ⟶ H^n ⟶ E₂^{0,n}` when `E₂^{n-s,s} = 0` for `0 < s < n`. -/
theorem EInftyToAbutment_abutmentToFirstPageX_exact (a : ℤ)
    (h : IsZero (X.abutmentFiltration a n)) (ha : a < pq.2)
    (hE : ∀ s : ℤ, a < s → s < pq.2 →
      IsZero (((X.spectralSequence coreE₂Cohomological).page 2).X (n - s, s))) :
    (ShortComplex.mk _ _ (X.EInftyToAbutment_abutmentToFirstPageX pq n hn h₀ h₁ a h ha)).Exact := by
  have := X.isIso_cokernel_π_abutmentFiltrationMap_of_isZero h
  -- `F_{a+1} H^n ⟶ F_q H^n` is an isomorphism, since the graded pieces in between vanish
  have := X.isIso_abutmentFiltrationMapOfLE_of_isZero_EInfty (a := a + 1) (b := pq.2) (n := n)
    (by omega) fun s hs hs' ↦
      X.isZero_EInfty_of_isZero_page_two (n - s, s) n (by simp) (hE s (by omega) hs')
  -- so `E_∞^{n-a,a} ≅ F_{a+1} H^n ≅ F_q H^n` identifies the sequence with
  -- `F_q H^n ⟶ H^n(⊥ ≤ ⊤) ⟶ E₂^{p,q}`
  let ψ : ShortComplex.mk _ _ (X.EInftyToAbutment_abutmentToFirstPageX pq n hn h₀ h₁ a h ha) ⟶
      ShortComplex.mk _ _ (X.abutmentFiltrationι_abutmentToFirstPageX pq n hn h₀ h₁) :=
    ShortComplex.homMk ((X.EInftyIsoCokernel a n).hom ≫
        CategoryTheory.inv (cokernel.π (X.abutmentFiltrationMap a n)) ≫
        X.abutmentFiltrationMapOfLE (a + 1) pq.2 n (by omega)) (𝟙 _) (𝟙 _)
      (by simp [EInftyToAbutment_eq]) (by simp)
  have : IsIso ψ.τ₁ := inferInstanceAs (IsIso (_ ≫ _ ≫ _))
  have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso ψ.τ₃ := inferInstanceAs (IsIso (𝟙 _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).2
    (X.abutmentToFirstPageX_exact pq n hn h₀ h₁)

end EInfty

end CategoryTheory.Abelian.SpectralObject
