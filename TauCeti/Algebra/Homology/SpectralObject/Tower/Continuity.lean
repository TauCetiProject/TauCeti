/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralObject.Tower.Terminal
import TauCeti.CategoryTheory.Subobject.Image

/-!
# Continuity of a spectral object at `⊤` and the infinite boundaries

Let `X` be a spectral object indexed by `EInt` and `(p, q)` a native position of the recipe
`coreE₂Cohomological`, with `n = p + q`. The objects `H^{n-1}(q + 1 ≤ q + 1 + k)`, `k : ℕ`, form
a sequential diagram (`SpectralObject.terminalTopDiagram`) with a cocone to
`H^{n-1}(q + 1 ≤ ⊤)` (`SpectralObject.terminalTopCocone`). If the canonical map from its colimit
to `H^{n-1}(q + 1 ≤ ⊤)` is an epimorphism, then the terminal boundaries are the least upper bound
of the boundary tower, so the infinite boundaries `B_∞(p, q)` exist and equal them
(`SpectralObject.infiniteBoundaries_eq_terminalBoundaries_of_epi`).

The proof: `B_{k+2}` is the image under `δ` of `H^{n-1}(q + 1 ≤ q + 1 + k)`, and `δ` from
`H^{n-1}(q + 1 ≤ ⊤)` restricts to these by naturality, so a subobject containing every `B_r`
receives a factorization of `δ` through the colimit, and the epimorphism transfers it to the
terminal boundaries. No exactness of the colimits is used, and the canonical map need not be an
isomorphism.
-/

public section

open CategoryTheory Limits ComposableArrows Subobject

namespace TauCeti.EInt

/-- The arrows `q + 1 ≤ q + 1 + k` of `EInt`, as a functor of `k : ℕ`. -/
@[expose]
noncomputable def truncatedTopArrows (q : ℤ) : ℕ ⥤ ComposableArrows EInt 1 where
  obj k := mk₁ (homOfLE (WithBotTop.coe_le_coe.2 (by lia : q + 1 ≤ q + 1 + k)))
  map {k k'} h := homMk₁ (𝟙 _)
    (homOfLE (WithBotTop.coe_le_coe.2 (by have := leOfHom h; lia)))
    (Subsingleton.elim _ _)
  map_id _ := hom_ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  map_comp _ _ := hom_ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The `k`th arrow of `truncatedTopArrows q` is `q + 1 ≤ q + 1 + k`. -/
@[simp]
theorem truncatedTopArrows_obj (q : ℤ) (k : ℕ) :
    (truncatedTopArrows q).obj k =
      mk₁ (homOfLE (WithBotTop.coe_le_coe.2 (by lia : q + 1 ≤ q + 1 + k))) := (rfl)

/-- The transition maps of `truncatedTopArrows q` are the identity at the source `q + 1`. -/
@[simp]
theorem truncatedTopArrows_map (q : ℤ) {k k' : ℕ} (f : k ⟶ k') :
    (truncatedTopArrows q).map f =
      homMk₁ (F := (truncatedTopArrows q).obj k) (G := (truncatedTopArrows q).obj k') (𝟙 _)
      (homOfLE (WithBotTop.coe_le_coe.2 (by have := leOfHom f; lia)))
      (Subsingleton.elim _ _) := (rfl)

/-- The arrow `q + 1 ≤ ⊤` of `EInt`. -/
noncomputable abbrev topArrow (q : ℤ) : ComposableArrows EInt 1 :=
  mk₁ (homOfLE (le_top : ((q + 1 : ℤ) : EInt) ≤ ⊤))

/-- The morphism of arrows from `q + 1 ≤ q + 1 + k` to `q + 1 ≤ ⊤`. -/
noncomputable def truncatedTopArrowsToTop (q : ℤ) (k : ℕ) :
    (truncatedTopArrows q).obj k ⟶ topArrow q :=
  homMk₁ (F := (truncatedTopArrows q).obj k) (G := topArrow q) (𝟙 _) (homOfLE le_top)
    (Subsingleton.elim _ _)

/-- The morphisms to `q + 1 ≤ ⊤` are compatible with the transition maps. -/
theorem truncatedTopArrows_map_comp_truncatedTopArrowsToTop (q : ℤ) {k k' : ℕ}
    (f : k ⟶ k') :
    (truncatedTopArrows q).map f ≫ truncatedTopArrowsToTop q k' = truncatedTopArrowsToTop q k :=
  hom_ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end TauCeti.EInt

open TauCeti.EInt

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type*} [Category* C] [Abelian C] (X : SpectralObject C EInt)

local notation "E₂" => coreE₂Cohomological

/-- The sequential diagram `k ↦ H^{n-1}(q + 1 ≤ q + 1 + k)` at the native position `pq`, where
`q = pq.2` and `n = pq.1 + pq.2`. -/
@[expose]
noncomputable def terminalTopDiagram (pq : ℤ × ℤ) : ℕ ⥤ C :=
  truncatedTopArrows pq.2 ⋙ X.H (pq.1 + pq.2 - 1)

/-- The `k`th term of the diagram is `H^{n-1}` of the `k`th arrow of `truncatedTopArrows`. -/
@[simp]
theorem terminalTopDiagram_obj (pq : ℤ × ℤ) (k : ℕ) :
    (X.terminalTopDiagram pq).obj k =
      (X.H (pq.1 + pq.2 - 1)).obj ((truncatedTopArrows pq.2).obj k) := (rfl)

/-- The transition maps of the diagram are `H^{n-1}` of those of `truncatedTopArrows`. -/
@[simp]
theorem terminalTopDiagram_map (pq : ℤ × ℤ) {k k' : ℕ} (f : k ⟶ k') :
    (X.terminalTopDiagram pq).map f =
      (X.H (pq.1 + pq.2 - 1)).map ((truncatedTopArrows pq.2).map f) := (rfl)

/-- The cocone of the maps `H^{n-1}(q + 1 ≤ q + 1 + k) ⟶ H^{n-1}(q + 1 ≤ ⊤)`. -/
@[expose]
noncomputable def terminalTopCocone (pq : ℤ × ℤ) : Cocone (X.terminalTopDiagram pq) :=
  Cocone.mk ((X.H (pq.1 + pq.2 - 1)).obj (topArrow pq.2))
    { app k := (X.H (pq.1 + pq.2 - 1)).map (truncatedTopArrowsToTop pq.2 k)
      naturality {k k'} f := by
        dsimp only [terminalTopDiagram, Functor.comp_map, Functor.const_obj_map]
        rw [← Functor.map_comp, truncatedTopArrows_map_comp_truncatedTopArrowsToTop]
        exact (Category.comp_id _).symm }

/-- The cone point is `H^{n-1}(q + 1 ≤ ⊤)`. -/
@[simp]
theorem terminalTopCocone_pt (pq : ℤ × ℤ) :
    (X.terminalTopCocone pq).pt = (X.H (pq.1 + pq.2 - 1)).obj (topArrow pq.2) := (rfl)

/-- The leg of the cocone at `k`. -/
@[simp]
theorem terminalTopCocone_ι_app (pq : ℤ × ℤ) (k : ℕ) :
    (X.terminalTopCocone pq).ι.app k =
      (X.H (pq.1 + pq.2 - 1)).map (truncatedTopArrowsToTop pq.2 k) := (rfl)

/-- The boundary map `δ : H^{n-1}(q + 1 ≤ q + 1 + k) ⟶ E_2(p, q)` whose image is `B_{k+2}`. -/
noncomputable def towerBoundaryMap (pq : ℤ × ℤ) (k : ℕ) :
    (X.terminalTopDiagram pq).obj k ⟶ ((X.spectralSequence E₂).page 2).X pq :=
  X.δ (homOfLE (coe_le_coe_add_one pq.2))
      (homOfLE (WithBotTop.coe_le_coe.2 (by lia : pq.2 + 1 ≤ pq.2 + 1 + k)))
      (pq.1 + pq.2 - 1) (pq.1 + pq.2) ≫ (X.terminalMiddleIso pq).inv

/-- The boundary map is `δ` followed by the identification with the `E_2` page. -/
theorem towerBoundaryMap_eq (pq : ℤ × ℤ) (k : ℕ) :
    X.towerBoundaryMap pq k = X.δ (homOfLE (coe_le_coe_add_one pq.2))
      (homOfLE (WithBotTop.coe_le_coe.2 (by lia : pq.2 + 1 ≤ pq.2 + 1 + k)))
      (pq.1 + pq.2 - 1) (pq.1 + pq.2) ≫ (X.terminalMiddleIso pq).inv := (rfl)

/-- The boundaries `B_{k+2}(p, q)` are the image of the boundary map. -/
theorem boundariesSubobject_eq_imageSubobject_towerBoundaryMap (pq : ℤ × ℤ) (k : ℕ) :
    (X.spectralSequence E₂).boundariesSubobject pq ((k : ℤ) + 2) (by lia) =
      imageSubobject (X.towerBoundaryMap pq k) := by
  rw [X.boundariesSubobject_spectralSequence_eq_imageSubobject_δ E₂ pq _ _ (pq.2 : EInt)
    ((pq.2 + 1 : ℤ) : EInt) ((pq.2 + 1 + k : ℤ) : EInt) rfl rfl (congrArg _ (by lia))
    (pq.1 + pq.2) rfl, towerBoundaryMap_eq, terminalMiddleIso_eq]
  -- The two images differ only in the implicit source object, `(X.terminalTopDiagram pq).obj k`
  -- against `(X.H _).obj (mk₁ _)`, which agree by `terminalTopDiagram_obj` and
  -- `truncatedTopArrows_obj`.
  rfl

/-- The terminal boundary map restricts to the boundary maps, by naturality of `δ`. -/
@[reassoc]
theorem terminalTopCocone_ι_app_comp_terminalShortComplex_f_comp_terminalMiddleIso_inv
    (pq : ℤ × ℤ) (k : ℕ) :
    (X.terminalTopCocone pq).ι.app k ≫ (X.terminalShortComplex pq).f ≫
        (X.terminalMiddleIso pq).inv =
      X.towerBoundaryMap pq k := by
  have hnat := X.δ_naturality (homOfLE (coe_le_coe_add_one pq.2))
    (homOfLE (WithBotTop.coe_le_coe.2 (by lia : pq.2 + 1 ≤ pq.2 + 1 + k)))
    (homOfLE (coe_le_coe_add_one pq.2)) (homOfLE le_top) (𝟙 _) (truncatedTopArrowsToTop pq.2 k)
    (pq.1 + pq.2 - 1) (pq.1 + pq.2) (Subsingleton.elim _ _) (by lia)
  rw [Functor.map_id, Category.comp_id] at hnat
  rw [terminalTopCocone_ι_app, terminalShortComplex_f, towerBoundaryMap_eq]
  exact (reassoc_of% hnat) _

/-- **Continuity at `⊤`.** If the canonical map from the colimit of
`H^{n-1}(q + 1 ≤ q + 1 + k)` to `H^{n-1}(q + 1 ≤ ⊤)` is an epimorphism, the terminal boundaries
are the least upper bound of the boundary tower at `(p, q)`. -/
theorem isLUB_terminalBoundaries_of_epi (pq : ℤ × ℤ)
    [HasColimit (X.terminalTopDiagram pq)]
    [Epi (colimit.desc (X.terminalTopDiagram pq) (X.terminalTopCocone pq))] :
    IsLUB (Set.range fun r : {r : ℤ // 2 ≤ r} ↦
      (X.spectralSequence E₂).boundariesSubobject pq r.val r.property)
      (X.terminalBoundaries pq) := by
  refine ⟨?_, fun U hU ↦ ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact X.boundariesSubobject_le_terminalBoundaries pq r.val r.property
  have hk (k : ℕ) : U.Factors (X.towerBoundaryMap pq k) := by
    refine Subobject.factors_of_le _ ?_ ((Subobject.factors_iff _ _).2
      ⟨_, imageSubobject_arrow_comp _⟩)
    rw [← boundariesSubobject_eq_imageSubobject_towerBoundaryMap]
    exact hU ⟨⟨(k : ℤ) + 2, by lia⟩, rfl⟩
  -- The factorizations of the boundary maps through `U` form a cocone.
  let c : Cocone (X.terminalTopDiagram pq) := Cocone.mk U
    { app k := U.factorThru _ (hk k)
      naturality {k k'} f := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        rw [← cancel_mono U.arrow]
        simp only [Category.assoc, Subobject.factorThru_arrow]
        rw [← X.terminalTopCocone_ι_app_comp_terminalShortComplex_f_comp_terminalMiddleIso_inv pq k,
          ← X.terminalTopCocone_ι_app_comp_terminalShortComplex_f_comp_terminalMiddleIso_inv pq k']
        exact (X.terminalTopCocone pq).w_assoc f _ }
  rw [terminalBoundaries_eq_imageSubobject]
  refine (le_of_eq (imageSubobject_comp_eq_of_epi
    (colimit.desc (X.terminalTopDiagram pq) (X.terminalTopCocone pq)) _).symm).trans ?_
  refine imageSubobject_le _ (colimit.desc _ c) (colimit.hom_ext fun k ↦ ?_)
  simp only [colimit.ι_desc_assoc, c, Subobject.factorThru_arrow]
  exact Eq.trans
    (X.terminalTopCocone_ι_app_comp_terminalShortComplex_f_comp_terminalMiddleIso_inv pq k).symm
    (colimit.ι_desc_assoc _ _ _).symm

/-- Under continuity at `⊤`, the boundary tower has a least upper bound. -/
theorem hasInfiniteBoundariesAt_of_epi (pq : ℤ × ℤ) [HasColimit (X.terminalTopDiagram pq)]
    [Epi (colimit.desc (X.terminalTopDiagram pq) (X.terminalTopCocone pq))] :
    (X.spectralSequence E₂).HasInfiniteBoundariesAt pq :=
  ⟨⟨_, X.isLUB_terminalBoundaries_of_epi pq⟩⟩

/-- **Continuity at `⊤` identifies the infinite boundaries with the terminal boundaries.** -/
theorem infiniteBoundaries_eq_terminalBoundaries_of_epi (pq : ℤ × ℤ)
    [HasColimit (X.terminalTopDiagram pq)]
    [Epi (colimit.desc (X.terminalTopDiagram pq) (X.terminalTopCocone pq))]
    [(X.spectralSequence E₂).HasInfiniteBoundariesAt pq] :
    (X.spectralSequence E₂).infiniteBoundaries pq = X.terminalBoundaries pq :=
  (X.spectralSequence E₂).infiniteBoundaries_eq_of_isLUB pq
    (X.isLUB_terminalBoundaries_of_epi pq)

end CategoryTheory.Abelian.SpectralObject
