/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequence
public import TauCeti.Algebra.Homology.ComplexShape.Basic
public import TauCeti.Algebra.Homology.HomotopyCofiber

/-!
# The homology sequence of a mapping cone

For a morphism `φ : F ⟶ G` of homological complexes in an abelian category, the mapping cone
`homotopyCofiber φ` sits in the long exact sequence

`⋯ ⟶ H_i(F) ⟶ H_i(G) ⟶ H_i(cone φ) ⟶ H_j(F) ⟶ H_j(G) ⟶ ⋯`, for `c.Rel i j`,

whose maps are `homologyMap φ`, the map `homologyMap (inr φ)` induced by the inclusion of `G`
into the cone, and the connecting map `homotopyCofiber.homologyδ φ hc i j hij`. For chain
complexes indexed by `ℕ` this is the sequence
`H_m(F) ⟶ H_m(G) ⟶ H_m(cone φ) ⟶ H_(m-1)(F) ⟶ H_(m-1)(G)`, ending with the surjection
`H_0(G) ⟶ H_0(cone φ)`. It is how relative homology, the homology of a mapping cone, compares the
homologies of `F` and of `G`: the cone is acyclic in a range of degrees exactly when `φ` is an
isomorphism on homology in the corresponding range.

The sequence is the homology sequence of the degreewise split short exact sequence
`G ⟶ homotopyCofiber φ ⟶ homotopyCofiber (F ⟶ 0)` (`homotopyCofiber.coneShortComplex`). The cone
of `F ⟶ 0` is `F` shifted by one degree with negated differential, so that its homology in degree
`i` is that of `F` in degree `j` (`homotopyCofiber.homologyZeroIso`). Under this identification
the connecting map of the short exact sequence is `homologyMap φ`
(`homotopyCofiber.δ_coneShortComplex_eq`).

As for `homotopyCofiber.coneShortComplex`, every index of the complex shape is assumed to be the
target of some relation; this holds for `ComplexShape.down ℕ`, `ComplexShape.up ℤ` and
`ComplexShape.down ℤ`.

## Main definitions

* `HomologicalComplex.homotopyCofiber.zeroXIso`: the term of the cone of `F ⟶ 0` in degree `i` is
  the term of `F` in degree `j`, for `c.Rel i j`.
* `HomologicalComplex.homotopyCofiber.homologyZeroIso`: the homology of the cone of `F ⟶ 0` in
  degree `i` is the homology of `F` in degree `j`, for `c.Rel i j`.
* `HomologicalComplex.homotopyCofiber.homologyδ`: the connecting map
  `H_i(cone φ) ⟶ H_j(F)` of the homology sequence of a mapping cone.

## Main results

* `HomologicalComplex.homotopyCofiber.δ_coneShortComplex_eq`: the connecting map of the short
  exact sequence `G ⟶ cone φ ⟶ cone (F ⟶ 0)` is `homologyMap φ`.
* `HomologicalComplex.homotopyCofiber.homologyπ_homologyδ`: the connecting map sends the class of
  a cycle `(x, y)` of the cone to the class of `x`.
* `HomologicalComplex.homotopyCofiber.homologyMap_mapArrowHom_comp_homologyδ`: the connecting map
  is natural in the morphism `φ`.
* `HomologicalComplex.homotopyCofiber.exact_homologyMap_homologyMap_inr`,
  `HomologicalComplex.homotopyCofiber.exact_homologyMap_inr_homologyδ`,
  `HomologicalComplex.homotopyCofiber.exact_homologyδ_homologyMap`: exactness of the homology
  sequence of a mapping cone at `H_i(G)`, at `H_i(cone φ)` and at `H_j(F)`.
* `HomologicalComplex.homotopyCofiber.epi_homologyMap_inr`: in a degree with no successor, such as
  degree `0` of a chain complex, `H_i(G) ⟶ H_i(cone φ)` is onto.
* `HomologicalComplex.homotopyCofiber.mono_homologyMap_of_isZero`,
  `HomologicalComplex.homotopyCofiber.epi_homologyMap_of_isZero`,
  `HomologicalComplex.homotopyCofiber.isZero_homology_of_epi_of_mono`: vanishing of the homology
  of the cone against injectivity and surjectivity of `homologyMap φ`.
* `CategoryTheory.ShortComplex.ShortExact.homologyMap_homotopyCofiberDesc_comp_δ`: for a short
  exact sequence `X₁ ⟶ X₂ ⟶ X₃`, the comparison `cone (X₁ ⟶ X₂) ⟶ X₃` identifies the connecting
  map of the sequence with the negative of `HomologicalComplex.homotopyCofiber.homologyδ`.

## References

* C. A. Weibel, *An introduction to homological algebra*, Section 1.5.
-/

public section

open CategoryTheory Category Limits ZeroObject

namespace HomologicalComplex.homotopyCofiber

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι} [DecidableRel c.Rel]

/-- The `F`-component `fstX x` of a cycle `x` of the mapping cone of `φ : F ⟶ G` in degree `i`,
read in degree `j` for `c.Rel i j`, is a cycle of `F`. -/
@[reassoc (attr := simp)]
lemma iCycles_fstX_d {F G : HomologicalComplex C c} (φ : F ⟶ G) (i j k : ι) (hij : c.Rel i j) :
    (homotopyCofiber φ).iCycles i ≫ fstX φ i j hij ≫ F.d j k = 0 := by
  by_cases hjk : c.Rel j k
  · have h := (homotopyCofiber φ).iCycles_d i j =≫ fstX φ j k hjk
    simpa [d_fstX φ i j k hij hjk] using h
  · simp [F.shape _ _ hjk]

/-! ### The homology of the cone of `F ⟶ 0` -/

section Zero

variable (F : HomologicalComplex C c) (hc : ∀ j, ∃ i, c.Rel i j)

/-- In the mapping cone of `F ⟶ 0`, the term in degree `i` is the term of `F` in degree `j`, for
`c.Rel i j`, through the projection `fstX` and the inclusion `inlX`. -/
noncomputable def zeroXIso (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber (0 : F ⟶ 0)).X i ≅ F.X j where
  hom := fstX (0 : F ⟶ 0) i j hij
  inv := inlX (0 : F ⟶ 0) j i hij
  hom_inv_id := fstX_inlX_zero (F := F) i j hij
  inv_hom_id := inlX_fstX _ _ _ hij

@[simp]
lemma zeroXIso_hom (i j : ι) (hij : c.Rel i j) :
    (zeroXIso F i j hij).hom = fstX (0 : F ⟶ 0) i j hij := (rfl)

@[simp]
lemma zeroXIso_inv (i j : ι) (hij : c.Rel i j) :
    (zeroXIso F i j hij).inv = inlX (0 : F ⟶ 0) j i hij := (rfl)

/-- In a degree `i` with no successor, such as degree `0` of a chain complex, the term of the
cone of `F ⟶ 0` vanishes. -/
lemma isZero_X_zero_of_not_rel (i : ι) (hi : ¬ c.Rel i (c.next i)) :
    IsZero ((homotopyCofiber (0 : F ⟶ 0)).X i) :=
  isZero_X (0 : F ⟶ 0) i ((eval C c i).map_isZero (Limits.isZero_zero _))
    fun _ hij => absurd (c.next_eq' hij ▸ hij) hi

/-- The morphism from the short complex of the mapping cone of `F ⟶ 0` in degree `i` to that of
`F` in degree `j`, for `c.Rel i j`, given by `-fstX`, `fstX` and `-fstX`, written through the
isomorphisms `zeroXIso`. -/
private noncomputable def zeroScHom (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber (0 : F ⟶ 0)).sc' (c.prev i) i j ⟶ F.sc' i j (c.next j) where
  τ₁ := -(zeroXIso F (c.prev i) i (c.rel_prev_of_forall_exists_rel hc i)).hom
  τ₂ := (zeroXIso F i j hij).hom
  τ₃ := if hj : c.Rel j (c.next j) then -(zeroXIso F j (c.next j) hj).hom else 0
  comm₁₂ := by
    simp [d_fstX (0 : F ⟶ 0) _ _ _ (c.rel_prev_of_forall_exists_rel hc i) hij]
  comm₂₃ := by
    split_ifs with hj
    · simp [d_fstX (0 : F ⟶ 0) _ _ _ hij hj]
    · simp [F.shape _ _ hj]

private lemma isIso_homologyMap_zeroScHom (i j : ι) (hij : c.Rel i j) :
    IsIso (ShortComplex.homologyMap (zeroScHom F hc i j hij)) := by
  refine ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono' _ ?_ ?_ ?_ <;>
    dsimp only [zeroScHom]
  · infer_instance
  · infer_instance
  · split_ifs with hj
    · infer_instance
    · exact ⟨fun _ _ _ => (isZero_X_zero_of_not_rel F j hj).eq_of_tgt _ _⟩

/-- **The homology of the cone of `F ⟶ 0`.** In degree `i`, it is the homology of `F` in degree
`j`, for `c.Rel i j`: the cone of `F ⟶ 0` is `F` shifted by one degree, with negated
differential. -/
noncomputable def homologyZeroIso (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber (0 : F ⟶ 0)).homology i ≅ F.homology j :=
  (homotopyCofiber (0 : F ⟶ 0)).homologyIsoSc' (c.prev i) i j rfl (c.next_eq' hij) ≪≫
    @asIso _ _ _ _ (ShortComplex.homologyMap (zeroScHom F hc i j hij))
      (isIso_homologyMap_zeroScHom F hc i j hij) ≪≫
    (F.homologyIsoSc' i j (c.next j) (c.prev_eq' hij) rfl).symm

/-- The isomorphism `homologyZeroIso` sends the class of a cycle `x` of the cone of `F ⟶ 0` in
degree `i` to the class of the cycle `fstX x` of `F` in degree `j`. -/
@[reassoc]
lemma homologyπ_homologyZeroIso_hom (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber (0 : F ⟶ 0)).homologyπ i ≫ (homologyZeroIso F hc i j hij).hom =
      F.liftCycles ((homotopyCofiber (0 : F ⟶ 0)).iCycles i ≫ fstX (0 : F ⟶ 0) i j hij)
        (c.next j) rfl (by simp) ≫ F.homologyπ j := by
  rw [← cancel_mono (F.homologyIsoSc' i j (c.next j) (c.prev_eq' hij) rfl).hom]
  simp only [homologyZeroIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, assoc,
    Iso.inv_hom_id, comp_id, π_homologyIsoSc'_hom_assoc, π_homologyIsoSc'_hom,
    ShortComplex.homologyπ_naturality]
  rw [← assoc, ← assoc]
  congr 1
  rw [← cancel_mono (F.sc' i j (c.next j)).iCycles]
  simp [zeroScHom]

end Zero

/-! ### The homology sequence of a mapping cone -/

section Cone

variable {F G : HomologicalComplex C c} (φ : F ⟶ G) (hc : ∀ j, ∃ i, c.Rel i j)

/-- **The connecting map of a mapping cone.** The connecting map of the short exact sequence
`G ⟶ cone φ ⟶ cone (F ⟶ 0)`, under the identification of the homology of the cone of `F ⟶ 0` in
degree `i` with the homology of `F` in degree `j`, is `homologyMap φ`. -/
theorem δ_coneShortComplex_eq (i j : ι) (hij : c.Rel i j) :
    (coneShortComplex_shortExact φ hc).δ i j hij =
      (homologyZeroIso F hc i j hij).hom ≫ homologyMap φ j := by
  rw [← cancel_epi ((homotopyCofiber (0 : F ⟶ 0)).homologyπ i),
    homologyπ_homologyZeroIso_hom_assoc, homologyπ_naturality, liftCycles_comp_cyclesMap_assoc]
  -- Lift a cycle `x` of the cone of `F ⟶ 0` to the cone of `φ` by `inlX`: its boundary there is
  -- the image of the cycle `φ x` of `G`.
  have h := (coneShortComplex_shortExact φ hc).δ_eq i j hij
    ((homotopyCofiber (0 : F ⟶ 0)).iCycles i) ((homotopyCofiber (0 : F ⟶ 0)).iCycles_d i j)
    ((homotopyCofiber (0 : F ⟶ 0)).iCycles i ≫ fstX (0 : F ⟶ 0) i j hij ≫ inlX φ j i hij)
    (by
      simpa using ((homotopyCofiber (0 : F ⟶ 0)).iCycles i ≫=
        fstX_inlX_zero (F := F) i j hij).trans (comp_id _))
    ((homotopyCofiber (0 : F ⟶ 0)).iCycles i ≫ fstX (0 : F ⟶ 0) i j hij ≫ φ.f j)
    (by
      by_cases hj : c.Rel j (c.next j)
      · simp [inlX_d φ i j _ hij hj, iCycles_fstX_d_assoc]
      · simp [inlX_d' φ i j hij hj])
    (c.next j) rfl
  have hK : (homotopyCofiber (0 : F ⟶ 0)).liftCycles ((homotopyCofiber (0 : F ⟶ 0)).iCycles i) j
      (c.next_eq' hij) ((homotopyCofiber (0 : F ⟶ 0)).iCycles_d i j) = 𝟙 _ := by
    rw [← cancel_mono ((homotopyCofiber (0 : F ⟶ 0)).iCycles i)]
    simp
  dsimp only at h
  rw [hK, id_comp] at h
  simpa using h

/-- **The connecting map of the homology sequence of a mapping cone**, `H_i(cone φ) ⟶ H_j(F)` for
`c.Rel i j`. On the class of a cycle `(x, y)` of the cone, `x` in `F` and `y` in `G`, it is the
class of the cycle `x` of `F`. -/
noncomputable def homologyδ (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber φ).homology i ⟶ F.homology j :=
  homologyMap (coneShortComplex φ hc).g i ≫ (homologyZeroIso F hc i j hij).hom

/-- The connecting map `homologyδ` sends the class of a cycle `(x, y)` of the cone of `φ` in
degree `i`, `x` in `F` and `y` in `G`, to the class of the cycle `x` of `F` in degree `j`. -/
@[reassoc]
lemma homologyπ_homologyδ (i j : ι) (hij : c.Rel i j) :
    (homotopyCofiber φ).homologyπ i ≫ homologyδ φ hc i j hij =
      F.liftCycles ((homotopyCofiber φ).iCycles i ≫ fstX φ i j hij) (c.next j) rfl (by simp) ≫
        F.homologyπ j := by
  rw [homologyδ, homologyπ_naturality_assoc, homologyπ_homologyZeroIso_hom, comp_liftCycles_assoc]
  congr 2
  simp

/-- **Naturality of the connecting map of a mapping cone.** The connecting maps `homologyδ` commute
with the maps induced on homology by a morphism of arrows `α` from `φ` to `φ'`. -/
@[reassoc]
lemma homologyMap_mapArrowHom_comp_homologyδ {F' G' : HomologicalComplex C c} (φ' : F' ⟶ G')
    (α : Arrow.mk φ ⟶ Arrow.mk φ') (i j : ι) (hij : c.Rel i j) :
    homologyMap (mapArrowHom φ φ' hc α) i ≫ homologyδ φ' hc i j hij =
      homologyδ φ hc i j hij ≫ homologyMap α.left j := by
  rw [← cancel_epi ((homotopyCofiber φ).homologyπ i), homologyπ_naturality_assoc,
    homologyπ_homologyδ, homologyπ_homologyδ_assoc, homologyπ_naturality, comp_liftCycles_assoc,
    liftCycles_comp_cyclesMap_assoc]
  congr 2
  simp

include hc in
@[reassoc (attr := simp)]
lemma homologyMap_comp_homologyMap_inr (j : ι) :
    homologyMap φ j ≫ homologyMap (inr φ) j = 0 := by
  rw [← homologyMap_comp, (inrCompHomotopy φ hc).homologyMap_eq, homologyMap_zero]

@[reassoc (attr := simp)]
lemma homologyMap_inr_comp_homologyδ (i j : ι) (hij : c.Rel i j) :
    homologyMap (inr φ) i ≫ homologyδ φ hc i j hij = 0 := by
  rw [homologyδ, ← assoc, ← homologyMap_comp]
  simp

@[reassoc (attr := simp)]
lemma homologyδ_comp_homologyMap (i j : ι) (hij : c.Rel i j) :
    homologyδ φ hc i j hij ≫ homologyMap φ j = 0 := by
  rw [homologyδ, assoc, ← δ_coneShortComplex_eq]
  exact (coneShortComplex_shortExact φ hc).comp_δ i j hij

/-- Exactness of `H_j(F) ⟶ H_j(G) ⟶ H_j(cone φ)`. -/
theorem exact_homologyMap_homologyMap_inr (j : ι) :
    (ShortComplex.mk _ _ (homologyMap_comp_homologyMap_inr φ hc j)).Exact := by
  obtain ⟨i, hij⟩ := hc j
  have hS := coneShortComplex_shortExact φ hc
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk _ _ (hS.δ_comp i j hij))
    (S₂ := ShortComplex.mk _ _ (homologyMap_comp_homologyMap_inr φ hc j))
    { τ₁ := (homologyZeroIso F hc i j hij).hom
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [δ_coneShortComplex_eq] }).1 (hS.homology_exact₁ i j hij)

/-- Exactness of `H_i(G) ⟶ H_i(cone φ) ⟶ H_j(F)`, for `c.Rel i j`. -/
theorem exact_homologyMap_inr_homologyδ (i j : ι) (hij : c.Rel i j) :
    (ShortComplex.mk _ _ (homologyMap_inr_comp_homologyδ φ hc i j hij)).Exact := by
  have hS := coneShortComplex_shortExact φ hc
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk (homologyMap (inr φ) i) (homologyMap (coneShortComplex φ hc).g i)
      (by rw [← homologyMap_comp, (coneShortComplex φ hc).zero, homologyMap_zero]))
    (S₂ := ShortComplex.mk _ _ (homologyMap_inr_comp_homologyδ φ hc i j hij))
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := (homologyZeroIso F hc i j hij).hom
      comm₂₃ := by simp [homologyδ] }).1 (hS.homology_exact₂ i)

/-- Exactness of `H_i(cone φ) ⟶ H_j(F) ⟶ H_j(G)`, for `c.Rel i j`. -/
theorem exact_homologyδ_homologyMap (i j : ι) (hij : c.Rel i j) :
    (ShortComplex.mk _ _ (homologyδ_comp_homologyMap φ hc i j hij)).Exact := by
  have hS := coneShortComplex_shortExact φ hc
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
    (S₁ := ShortComplex.mk _ _ (hS.comp_δ i j hij))
    (S₂ := ShortComplex.mk _ _ (homologyδ_comp_homologyMap φ hc i j hij))
    { τ₁ := 𝟙 _
      τ₂ := (homologyZeroIso F hc i j hij).hom
      τ₃ := 𝟙 _
      comm₁₂ := by simp [homologyδ]
      comm₂₃ := by simp [δ_coneShortComplex_eq] }).1 (hS.homology_exact₃ i j hij)

include hc in
/-- In a degree `i` with no successor, such as degree `0` of a chain complex, the map
`H_i(G) ⟶ H_i(cone φ)` is onto. -/
theorem epi_homologyMap_inr (i : ι) (hi : ¬ c.Rel i (c.next i)) :
    Epi (homologyMap (inr φ) i) := by
  have hz : IsZero ((homotopyCofiber (0 : F ⟶ 0)).homology i) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_X_zero_of_not_rel F i hi)
  exact ((coneShortComplex_shortExact φ hc).homology_exact₂ i).epi_f (hz.eq_of_tgt _ _)

include hc in
/-- If the homology of the cone of `φ` vanishes in degree `j`, then `homologyMap φ j` is onto. -/
theorem epi_homologyMap_of_isZero (j : ι) (h : IsZero ((homotopyCofiber φ).homology j)) :
    Epi (homologyMap φ j) :=
  (exact_homologyMap_homologyMap_inr φ hc j).epi_f (h.eq_of_tgt _ _)

include hc in
/-- If the homology of the cone of `φ` vanishes in degree `i`, then `homologyMap φ j` is
injective, for `c.Rel i j`. -/
theorem mono_homologyMap_of_isZero (i j : ι) (hij : c.Rel i j)
    (h : IsZero ((homotopyCofiber φ).homology i)) : Mono (homologyMap φ j) :=
  (exact_homologyδ_homologyMap φ hc i j hij).mono_g (h.eq_of_src _ _)

include hc in
/-- If `homologyMap φ i` is onto, then `H_i(G) ⟶ H_i(cone φ)` is zero. -/
lemma homologyMap_inr_eq_zero_of_epi (i : ι) [Epi (homologyMap φ i)] :
    homologyMap (inr φ) i = 0 := by
  rw [← cancel_epi (homologyMap φ i)]
  simp [homologyMap_comp_homologyMap_inr φ hc]

include hc in
/-- If `homologyMap φ i` is onto and `homologyMap φ j` is injective, for `c.Rel i j`, then the
homology of the cone of `φ` vanishes in degree `i`. -/
theorem isZero_homology_of_epi_of_mono (i j : ι) (hij : c.Rel i j) [Epi (homologyMap φ i)]
    [Mono (homologyMap φ j)] : IsZero ((homotopyCofiber φ).homology i) :=
  (exact_homologyMap_inr_homologyδ φ hc i j hij).isZero_X₂
    (homologyMap_inr_eq_zero_of_epi φ hc i)
    (by rw [← cancel_mono (homologyMap φ j)]; simp)

include hc in
/-- In a degree `i` with no successor, such as degree `0` of a chain complex, the homology of the
cone of `φ` vanishes when `homologyMap φ i` is onto. -/
theorem isZero_homology_of_epi (i : ι) (hi : ¬ c.Rel i (c.next i)) [Epi (homologyMap φ i)] :
    IsZero ((homotopyCofiber φ).homology i) := by
  have := epi_homologyMap_inr φ hc i hi
  exact IsZero.of_epi_eq_zero _ (homologyMap_inr_eq_zero_of_epi φ hc i)

end Cone

end HomologicalComplex.homotopyCofiber

/-! ### Comparison with the homology sequence of a short exact sequence -/

namespace CategoryTheory.ShortComplex.ShortExact

open HomologicalComplex HomologicalComplex.homotopyCofiber

variable {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι} [DecidableRel c.Rel]
  {S : ShortComplex (HomologicalComplex C c)} (hS : S.ShortExact) (hc : ∀ j, ∃ i, c.Rel i j)

/-- For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of complexes, the comparison
`cone (X₁ ⟶ X₂) ⟶ X₃` carries the connecting map of the short exact sequence to the negative of
the connecting map `homologyδ` of the mapping cone: a cycle `(x, y)` of the cone has
`d y = - S.f x`, so `- x` is the boundary of the lift `y` of its image in `X₃`. -/
@[reassoc]
theorem homologyMap_homotopyCofiberDesc_comp_δ (i j : ι) (hij : c.Rel i j) :
    HomologicalComplex.homologyMap (desc S.f S.g (_root_.Homotopy.ofEq S.zero)) i ≫ hS.δ i j hij =
      -homologyδ S.f hc i j hij := by
  rw [← cancel_epi ((homotopyCofiber S.f).homologyπ i), Preadditive.comp_neg,
    homologyπ_homologyδ, HomologicalComplex.homologyπ_naturality_assoc]
  have hd : (homotopyCofiber S.f).iCycles i ≫ fstX S.f i j hij ≫ S.f.f j +
      (homotopyCofiber S.f).iCycles i ≫ sndX S.f i ≫ S.X₂.d i j = 0 := by
    simpa [d_sndX S.f i j hij] using (homotopyCofiber S.f).iCycles_d i j =≫ sndX S.f j
  have h := hS.δ_eq i j hij
    ((homotopyCofiber S.f).iCycles i ≫ (desc S.f S.g (_root_.Homotopy.ofEq S.zero)).f i)
    (by rw [assoc, Hom.comm, iCycles_d_assoc, zero_comp])
    ((homotopyCofiber S.f).iCycles i ≫ sndX S.f i) (by simp)
    (-((homotopyCofiber S.f).iCycles i ≫ fstX S.f i j hij))
    (by simpa using neg_eq_of_add_eq_zero_right hd) (c.next j) rfl
  have hz : S.X₃.liftCycles
      ((homotopyCofiber S.f).iCycles i ≫ (desc S.f S.g (_root_.Homotopy.ofEq S.zero)).f i) j
      (c.next_eq' hij) (by rw [assoc, Hom.comm, iCycles_d_assoc, zero_comp]) =
      HomologicalComplex.cyclesMap (desc S.f S.g (_root_.Homotopy.ofEq S.zero)) i := by
    rw [← cancel_mono (S.X₃.iCycles i), HomologicalComplex.liftCycles_i,
      HomologicalComplex.cyclesMap_i]
  have hx : S.X₁.liftCycles (-((homotopyCofiber S.f).iCycles i ≫ fstX S.f i j hij)) (c.next j) rfl
      (by simp) = -S.X₁.liftCycles ((homotopyCofiber S.f).iCycles i ≫ fstX S.f i j hij)
        (c.next j) rfl (by simp) := by
    rw [← cancel_mono (S.X₁.iCycles j)]
    simp
  rw [← hz, h, hx, Preadditive.neg_comp]

end CategoryTheory.ShortComplex.ShortExact
