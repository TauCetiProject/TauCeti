/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Op
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Lifting against horn inclusions

A map of simplicial sets `Λ[n + 1, i] ⟶ X` out of a horn is the same as a compatible family of
`n`-simplices of `X`, one for each face `j ≠ i` (`SSet.horn.IsCompatible`). Accordingly, a map
`p : X ⟶ Y` has the right lifting property with respect to the horn inclusion
`Λ[n + 1, i] ⟶ Δ[n + 1]` exactly when every compatible family of faces lying over the faces of
an `(n + 1)`-simplex of `Y` extends to an `(n + 1)`-simplex of `X` over it
(`SSet.hasLiftingProperty_horn_ι_iff`). This is the relative form of Mathlib's criterion
`SSet.KanComplex.iff` for Kan complexes, which also gives the horn-extension criterion
`SSet.kanComplex_of_hornFilling`. It reduces horn-lifting conditions to statements about
simplices and their faces, which is how such conditions are transported along constructions
that act on simplices, such as universe lifts. In dimension one, lifting against `Λ[1, i] ⟶ Δ[1]` is
lifting edges with one prescribed endpoint, the target for `i = 1` and the source for `i = 0`
(`SSet.Edge.hasLiftingProperty_horn_one_of_exists_edge`,
`SSet.Edge.exists_edge_of_hasLiftingProperty_horn_one`).

Kan fibrations and inner fibrations are the maps with the right lifting property with respect
to all horn inclusions, respectively all inner horn inclusions
(`SSet.modelCategoryQuillen.rlp_J_iff`, `SSet.mem_innerFibrations_iff`). Through the horn-reversal
isomorphism `SSet.horn.opIso`, the opposite functor `SSet.opFunctor` exchanges lifting against
`Λ[n, i]` and `Λ[n, i.rev]` (`SSet.hasLiftingProperty_horn_ι_opFunctor_map_iff`), and therefore
preserves and reflects Kan fibrations, inner fibrations, Kan complexes and quasicategories.

The map `SSet.horn.IsCompatible.desc` induced by a compatible family `f` sends a simplex of the
face `j` to its image under `f j` (`SSet.horn.IsCompatible.desc_app_ι_app`), and when it extends
to a simplex `σ`, the faces of `σ` are the members of `f`
(`SSet.horn.IsCompatible.δ_yonedaEquiv_of_desc_eq`). A family of simplices whose faces other than
the `0`th are constant at a vertex is compatible on the horn `Λ[n + 2, 0]`
(`SSet.horn.IsCompatible.of_δ_succ`). More generally, a family is compatible when the faces of
its members are given by a symmetric function of the two omitted vertices
(`SSet.horn.IsCompatible.of_δ_eq`), and then the faces of the remaining face of a filler are given
by the same function (`SSet.stdSimplex.δ_comp_δ_comp_eq_of_forall_ne`). An edge of a face of a horn
is an edge of the horn (`SSet.horn.ι_app_edge`); in particular the initial edges of `Λ[2, 0]` and
`Λ[3, 0]` are edges of their last faces (`SSet.horn.edge_two_zero_eq_ι_app`,
`SSet.horn.edge_three_zero_eq_ι_app`).
The two targets of the span `Λ[2, 0]` and the two sources of the cospan `Λ[2, 2]` include into
these horns through `SSet.horn₂₀.ιTargets` and `SSet.horn₂₂.ιSources`, which horn reversal
exchanges (`SSet.horn₂₂.ιSources_comp_opIso_inv`). The first source of `Λ[2, 2]`, Mathlib's vertex
`SSet.horn.const 0 2 0`, is the source of its edge from `0` to `2`
(`SSet.horn₂₂.const_horn_const_zero`).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Simplicial
open SSet.modelCategoryQuillen

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- The edge from `a` to `b` of the face `j` of a horn `Λ[n + 1, i]` is the edge of the horn
between the corresponding vertices `j.succAbove a` and `j.succAbove b`. -/
lemma horn.ι_app_edge {n : ℕ} (i j : Fin (n + 2)) (hj : j ≠ i) (a b : Fin (n + 1))
    (hab : a ≤ b) :
    (horn.ι.{u} i j hj).app _ (stdSimplex.edge n a b hab) =
      horn.edge (n + 1) i (j.succAbove a) (j.succAbove b)
        (Fin.strictMono_succAbove j |>.monotone hab)
        ((Finset.card_le_card (t := Finset.univ.erase j) (by
          simp [Finset.insert_subset_iff, hj.symm, Fin.succAbove_ne])).trans (by simp)) := by
  refine injective_of_mono (Subcomplex.ι.{u} Λ[n + 1, i] |>.app _) ?_
  rw [← NatTrans.comp_app_apply, horn.ι_ι]
  refine stdSimplex.ext _ _ fun k ↦ ?_
  fin_cases k <;> rfl

/-- The initial edge, from `0` to `1`, of the horn `Λ[2, 0]` is the edge of its face `2`. -/
lemma horn.edge_two_zero_eq_ι_app :
    horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by simp) =
      (horn.ι 0 2 (by decide)).app _ (yonedaEquiv (𝟙 Δ[1])) := by
  refine (horn.ι_app_edge 0 2 (by decide) 0 1 (Fin.zero_le _)).symm.trans (congrArg _ ?_)
  exact stdSimplex.edge_zero_one_eq_yonedaEquiv_id

/-- The initial edge, from `0` to `1`, of the horn `Λ[3, 0]` is the edge `δ 2` of its face `3`. -/
lemma horn.edge_three_zero_eq_ι_app :
    horn.edge.{u} 3 0 0 1 (Fin.zero_le _) (by simp) =
      (horn.ι 0 3 (by decide)).app _ (yonedaEquiv (stdSimplex.δ 2)) := by
  refine (horn.ι_app_edge 0 3 (by decide) 0 1 (Fin.zero_le _)).symm.trans (congrArg _ ?_)
  ext i
  fin_cases i <;> rfl

namespace horn.IsCompatible

variable {n : ℕ} {i : Fin (n + 2)} {f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ X}

/-- The map out of a horn induced by a compatible family `f` sends a simplex `x` of the face `j`
to its image under `f j`. -/
lemma desc_app_ι_app (hf : horn.IsCompatible f) (j : Fin (n + 2)) (hj : j ≠ i)
    {d : SimplexCategoryᵒᵖ} (x : Δ[n].obj d) :
    hf.desc.app _ ((horn.ι i j hj).app _ x) = (f j hj).app _ x := by
  rw [← NatTrans.comp_app_apply, hf.ι_desc]

/-- If the map out of a horn induced by a compatible family `f` extends along
`Λ[n + 1, i] ⟶ Δ[n + 1]` to a simplex `σ`, then the faces of `σ` are the members of `f`. -/
lemma δ_yonedaEquiv_of_desc_eq (hf : horn.IsCompatible f) {σ : Δ[n + 1] ⟶ X}
    (hσ : hf.desc = Λ[n + 1, i].ι ≫ σ) (j : Fin (n + 2)) (hj : j ≠ i) :
    X.δ j (yonedaEquiv σ) = yonedaEquiv (f j hj) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc i j hj, ← hσ, hf.ι_desc]

end horn.IsCompatible

/-- A family of `(n + 1)`-simplices indexed by the nonzero `j : Fin (n + 3)` whose faces other than
the `0`th are constant is compatible on the horn `Λ[n + 2, 0]`. -/
lemma horn.IsCompatible.of_δ_succ {n : ℕ} {x : X _⦋0⦌}
    {f : ∀ j : Fin (n + 3), j ≠ 0 → (Δ[n + 1] ⟶ X)}
    (hf : ∀ j hj (l : Fin (n + 1)), stdSimplex.δ l.succ ≫ f j hj = SSet.const x) :
    horn.IsCompatible f := by
  have hf' (j hj) (m : Fin (n + 2)) (hm : m ≠ 0) : stdSimplex.δ m ≫ f j hj = SSet.const x := by
    obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hm
    exact hf j hj l
  rw [horn.isCompatible_iff]
  intro j k hj hk hjk
  rw [hf' j hj _ (fun h ↦ ?_), hf' k hk _ (fun h ↦ ?_)]
  · exact hj (by simpa using congrArg Fin.castSucc h)
  · rw [Fin.pred_eq_iff_eq_succ] at h
    subst h
    exact hj (Fin.ext (by simpa [Fin.lt_def] using hjk))

/-- A family of `(n + 1)`-simplices indexed by the faces `j ≠ i` of `Δ[n + 2]` is compatible on the
horn `Λ[n + 2, i]` when the faces of its members are the values of a symmetric function `G` of pairs
of vertices of `Δ[n + 2]`: the face `l` of the member `j` omits the vertices `j` and
`j.succAbove l`, and is `G j (j.succAbove l)`. -/
lemma horn.IsCompatible.of_δ_eq {n : ℕ} {i : Fin (n + 3)}
    {f : ∀ j : Fin (n + 3), j ≠ i → (Δ[n + 1] ⟶ X)} (G : Fin (n + 3) → Fin (n + 3) → (Δ[n] ⟶ X))
    (hG : ∀ a b, G a b = G b a)
    (hf : ∀ j hj (l : Fin (n + 2)), stdSimplex.δ l ≫ f j hj = G j (j.succAbove l)) :
    horn.IsCompatible f := by
  rw [horn.isCompatible_iff]
  intro j k hj hk hjk
  rw [hf, hf, Fin.succAbove_pred_of_lt _ _ hjk, Fin.succAbove_castPred_of_lt _ _ hjk, hG]

/-- Let `G` be a symmetric function of pairs of vertices of `Δ[n + 2]`, and `φ` an
`(n + 2)`-simplex such that for every `j ≠ i` the face `l` of the face `j` of `φ` is
`G j (j.succAbove l)`. Then the faces of the face `i` of `φ` are given by `G` as well. This
computes the remaining face of a filler of a horn whose faces are described as in
`SSet.horn.IsCompatible.of_δ_eq`. -/
lemma stdSimplex.δ_comp_δ_comp_eq_of_forall_ne {n : ℕ} (φ : Δ[n + 2] ⟶ X)
    (G : Fin (n + 3) → Fin (n + 3) → (Δ[n] ⟶ X)) (hG : ∀ a b, G a b = G b a) (i : Fin (n + 3))
    (hφ : ∀ j, j ≠ i → ∀ l : Fin (n + 2),
      stdSimplex.δ l ≫ stdSimplex.δ j ≫ φ = G j (j.succAbove l))
    (l : Fin (n + 2)) :
    stdSimplex.δ l ≫ stdSimplex.δ i ≫ φ = G i (i.succAbove l) := by
  rcases lt_or_ge l.castSucc i with h | h
  · obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h)
    have hl : l ≤ i := Fin.castSucc_lt_succ_iff.1 h
    rw [Fin.succAbove_of_castSucc_lt _ _ h, ← Category.assoc, stdSimplex.δ_comp_δ hl,
      Category.assoc, hφ _ (Fin.ne_of_lt h), hG,
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hl)]
  · obtain ⟨i, rfl⟩ :=
      Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt (h.trans_lt (Fin.castSucc_lt_last l)))
    have hl : i ≤ l := Fin.castSucc_le_castSucc_iff.1 h
    rw [Fin.succAbove_of_le_castSucc _ _ h, ← Category.assoc, ← stdSimplex.δ_comp_δ hl,
      Category.assoc, hφ _ (Fin.ne_of_gt (Fin.castSucc_lt_succ_iff.2 hl)), hG,
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 hl)]

/-- A map `p` has the right lifting property with respect to the horn inclusion
`Λ[n + 1, i] ⟶ Δ[n + 1]` exactly when every compatible family of faces in the source of `p`,
lying over the faces of an `(n + 1)`-simplex `b` of the target, extends to an
`(n + 1)`-simplex over `b`. -/
theorem hasLiftingProperty_horn_ι_iff (p : X ⟶ Y) {n : ℕ} (i : Fin (n + 2)) :
    HasLiftingProperty Λ[n + 1, i].ι p ↔
      ∀ (f : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ X) (_ : horn.IsCompatible f)
        (b : Δ[n + 1] ⟶ Y) (_ : ∀ (j : Fin (n + 2)) (hj : j ≠ i),
          f j hj ≫ p = stdSimplex.δ j ≫ b),
        ∃ φ : Δ[n + 1] ⟶ X,
          (∀ (j : Fin (n + 2)) (hj : j ≠ i), stdSimplex.δ j ≫ φ = f j hj) ∧ φ ≫ p = b := by
  refine ⟨fun _ f hf b comm ↦ ?_, fun h ↦ ⟨fun {t b} sq ↦ ?_⟩⟩
  · have sq : CommSq hf.desc Λ[n + 1, i].ι p b :=
      ⟨horn.hom_ext' fun j hj ↦ by simpa using comm j hj⟩
    exact ⟨sq.lift, fun j hj ↦ by simp [← horn.ι_ι_assoc i j hj], by simp⟩
  · obtain ⟨φ, hφ, hφp⟩ := h _ (horn.IsCompatible.of_hom t) b fun j hj ↦ by
      rw [Category.assoc, sq.w, ← horn.ι_ι_assoc i j hj]
    exact ⟨⟨{ l := φ
              fac_left := horn.hom_ext' fun j hj ↦ by rw [horn.ι_ι_assoc, hφ]
              fac_right := hφp }⟩⟩

/-- A map is a Kan fibration exactly when it has the right lifting property with respect to every
horn inclusion. -/
theorem modelCategoryQuillen.rlp_J_iff (p : X ⟶ Y) :
    J.rlp p ↔ ∀ (n : ℕ) (i : Fin (n + 2)), HasLiftingProperty Λ[n + 1, i].ι p := by
  refine ⟨fun h n i ↦ h _ ?_, fun h _ _ _ hj ↦ ?_⟩
  · simp only [J, MorphismProperty.iSup_iff]
    exact ⟨n, ⟨i⟩⟩
  · simp only [J, MorphismProperty.iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    exact h n i

/-- A map is an inner fibration exactly when it has the right lifting property with respect to
every inner horn inclusion. -/
theorem mem_innerFibrations_iff (p : X ⟶ Y) :
    innerFibrations p ↔ ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
      HasLiftingProperty Λ[n + 2, i].ι p := by
  refine ⟨fun h n i h0 hn ↦ h _ ⟨i, h0, hn⟩, ?_⟩
  rintro h _ _ _ ⟨i, h0, hn⟩
  exact h _ i h0 hn

/-- A simplicial set in which every horn `Λ[n + 1, i] ⟶ Z` extends to `Δ[n + 1] ⟶ Z` is a Kan
complex. -/
theorem kanComplex_of_hornFilling (Z : SSet.{u})
    (h : ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 2)⦄ (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ Z),
      ∃ σ : Δ[n + 1] ⟶ Z, σ₀ = Λ[n + 1, i].ι ≫ σ) : KanComplex Z := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨σ, hσ⟩ := h hf.desc
  exact ⟨σ, fun j hj ↦ by rw [← horn.ι_ι_assoc i j hj, ← hσ, hf.ι_desc]⟩

/-- A simplicial set is a Kan complex if and only if every horn `Λ[n + 1, i] ⟶ Z` extends to
`Δ[n + 1] ⟶ Z`. -/
theorem kanComplex_iff_hornFilling (Z : SSet.{u}) :
    KanComplex Z ↔ ∀ ⦃n : ℕ⦄ ⦃i : Fin (n + 2)⦄ (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ Z),
      ∃ σ : Δ[n + 1] ⟶ Z, σ₀ = Λ[n + 1, i].ι ≫ σ :=
  ⟨fun _ _ _ σ₀ ↦ KanComplex.hornFilling σ₀, kanComplex_of_hornFilling Z⟩

/-- The monoidal unit `𝟙_ SSet` is terminal, hence a Kan complex. -/
instance : KanComplex (MonoidalCategory.tensorUnit SSet.{u}) :=
  (isFibrant_iff_of_isTerminal (𝟙 _) CartesianMonoidalCategory.isTerminalTensorUnit).2 inferInstance

/-- Every map out of a `1`-horn `Λ[1, i]` extends to a degenerate `1`-simplex. -/
lemma horn.exists_extension_one (i : Fin 2) (σ₀ : (Λ[1, i] : SSet.{u}) ⟶ X) :
    ∃ σ : Δ[1] ⟶ X, σ₀ = Λ[1, i].ι ≫ σ := by
  have hi : i.rev ≠ i := by fin_cases i <;> decide
  refine ⟨SSet.const (σ₀.app _ (horn.face i i.rev hi)), horn.hom_ext _ _ fun j hj ↦ ?_⟩
  have hji : j = i.rev := by fin_cases i <;> fin_cases j <;> simp_all
  subst hji
  simp [SSet.const, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)]

/-- The `1`-horn `Λ[1, i]` is the vertex `i` of `Δ[1]`: the inclusion `Δ[0] ⟶ Λ[1, i]` of its
unique face is an isomorphism. -/
lemma horn.isIso_ι_one (i j : Fin 2) (hij : j ≠ i) : IsIso (horn.ι.{u} i j hij) :=
  ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
    horn.hom_ext' fun k hk ↦ by
      obtain rfl : k = j := by omega
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (horn.ι i k hk ≫ _) (𝟙 _),
        Category.id_comp, Category.comp_id]⟩

/-- Restricting an edge to a one-dimensional horn specifies its corresponding vertex. -/
lemma horn.δ_yonedaEquiv_eq_iff_one {i j : Fin 2} (hj : j ≠ i)
    {a : (Λ[1, i] : SSet) ⟶ X} {b : Δ[1] ⟶ X} :
    X.δ j (yonedaEquiv b) = yonedaEquiv (horn.ι i j hj ≫ a) ↔ Λ[1, i].ι ≫ b = a := by
  have := horn.isIso_ι_one i j hj
  rw [← cancel_epi (horn.ι i j hj), horn.ι_ι_assoc, ← stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_eq_iff_eq]

/-- Lifting edges with prescribed `j`-th face, that is with prescribed target for `j = 0` and with
prescribed source for `j = 1`, suffices to lift against `Λ[1, i] ⟶ Δ[1]` for `i ≠ j`. -/
lemma Edge.hasLiftingProperty_horn_one_of_exists_edge (q : X ⟶ Y) {i j : Fin 2} (hj : j ≠ i)
    (lift : ∀ (x : X _⦋0⦌) (e : Y _⦋1⦌), Y.δ j e = q.app _ x →
      ∃ g : X _⦋1⦌, X.δ j g = x ∧ q.app _ g = e) :
    HasLiftingProperty Λ[1, i].ι q where
  sq_hasLift {a b} sq := by
    let x := yonedaEquiv (horn.ι i j hj ≫ a)
    have hx : Y.δ j (yonedaEquiv b) = q.app _ x := by
      simpa only [x, ← Category.assoc, yonedaEquiv_comp] using
        (horn.δ_yonedaEquiv_eq_iff_one hj).2 sq.w.symm
    obtain ⟨g, hg, hqg⟩ := lift x _ hx
    refine ⟨⟨{ l := yonedaEquiv.symm g, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (horn.δ_yonedaEquiv_eq_iff_one hj).1
      simpa only [Equiv.apply_symm_apply] using hg
    · rw [yonedaEquiv_symm_comp, hqg, Equiv.symm_apply_apply]

/-- If `q : X ⟶ Y` has the right lifting property with respect to `Λ[1, i] ⟶ Δ[1]` and `j ≠ i`,
every edge of `Y` whose `j`-th face is the image of a vertex `x` of `X` is the image of an edge of
`X` with `j`-th face `x`. So `Λ[1, 1]` lifts edges with prescribed target, and `Λ[1, 0]` lifts edges
with prescribed source. -/
lemma Edge.exists_edge_of_hasLiftingProperty_horn_one (q : X ⟶ Y) {i j : Fin 2} (hj : j ≠ i)
    [HasLiftingProperty Λ[1, i].ι q] (x : X _⦋0⦌) (f : Y _⦋1⦌) (hf : Y.δ j f = q.app _ x) :
    ∃ g : X _⦋1⦌, X.δ j g = x ∧ q.app _ g = f := by
  have := horn.isIso_ι_one i j hj
  have sq : CommSq (inv (horn.ι i j hj) ≫ yonedaEquiv.symm x) Λ[1, i].ι q (yonedaEquiv.symm f) :=
    ⟨((horn.δ_yonedaEquiv_eq_iff_one hj).1 (by simp [hf, yonedaEquiv_const])).symm⟩
  obtain ⟨g, hg⟩ := yonedaEquiv.symm.surjective sq.lift
  refine ⟨g, ?_, yonedaEquiv.symm.injective ?_⟩
  · have := (horn.δ_yonedaEquiv_eq_iff_one hj).2 sq.fac_left
    rwa [← hg, IsIso.hom_inv_id_assoc, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  · rw [← yonedaEquiv_symm_comp, hg, sq.fac_right]

namespace horn₂₀

/-- The inclusion of the two targets `1` and `2` of the span `Λ[2, 0]`. -/
noncomputable def ιTargets : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ (Λ[2, 0] : SSet.{u}) :=
  coprod.desc (stdSimplex.δ 0 ≫ ι₀₁) (stdSimplex.δ 0 ≫ ι₀₂)

@[reassoc (attr := simp)]
lemma inl_ιTargets : coprod.inl ≫ ιTargets.{u} = stdSimplex.δ 0 ≫ ι₀₁ :=
  coprod.inl_desc _ _

@[reassoc (attr := simp)]
lemma inr_ιTargets : coprod.inr ≫ ιTargets.{u} = stdSimplex.δ 0 ≫ ι₀₂ :=
  coprod.inr_desc _ _

end horn₂₀

namespace horn₂₂

/-- The inclusion of the two sources `0` and `1` of the cospan `Λ[2, 2]`. -/
noncomputable def ιSources : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ (Λ[2, 2] : SSet.{u}) :=
  coprod.desc (stdSimplex.δ 1 ≫ ι₀₂) (stdSimplex.δ 1 ≫ ι₁₂)

@[reassoc (attr := simp)]
lemma inl_ιSources : coprod.inl ≫ ιSources.{u} = stdSimplex.δ 1 ≫ ι₀₂ :=
  coprod.inl_desc _ _

@[reassoc (attr := simp)]
lemma inr_ιSources : coprod.inr ≫ ιSources.{u} = stdSimplex.δ 1 ≫ ι₁₂ :=
  coprod.inr_desc _ _

/-- The vertex `0` of `Λ[2, 2]` is the source of its edge from `0` to `2`. -/
lemma const_horn_const_zero :
    (const (horn.const 0 2 0 (.op ⦋0⦌)) : Δ[0] ⟶ (Λ[2, 2] : SSet.{u})) =
      stdSimplex.δ 1 ≫ ι₀₂ := by
  rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_eq]
  apply Subtype.ext
  ext i
  fin_cases i
  rfl

/-- The vertex `1` of `Λ[2, 2]` is the source of its edge from `1` to `2`. -/
lemma const_horn_const_one :
    (const (horn.const 0 2 1 (.op ⦋0⦌)) : Δ[0] ⟶ (Λ[2, 2] : SSet.{u})) =
      stdSimplex.δ 1 ≫ ι₁₂ := by
  rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_eq]
  apply Subtype.ext
  ext i
  fin_cases i
  rfl

/-- Reversal exchanges the vertices `0` and `2` and fixes the vertex `1`, so through
`SSet.horn.opIso` it carries the two sources of the cospan `Λ[2, 2]` to the two targets of the
span `Λ[2, 0]`, in swapped order. -/
lemma ιSources_comp_opIso_inv :
    ιSources.{u} ≫ (horn.opIso 2 0).inv =
      ((coprod.braiding (Δ[0] : SSet.{u}) Δ[0]).hom ≫
        coprod.map (stdSimplex.opIso ⦋0⦌).inv (stdSimplex.opIso ⦋0⦌).inv ≫
          coprodComparison opFunctor (Δ[0] : SSet.{u}) Δ[0]) ≫ opFunctor.map horn₂₀.ιTargets := by
  -- The two vertex identities, with each side written through Mathlib's face inclusions.
  have h₁ : stdSimplex.δ 1 ≫ ι₀₂ ≫ (horn.opIso 2 0).inv =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₂) :=
    horn.map_ι_comp_opIso_inv (i := 0) (SimplexCategory.δ 0) (SimplexCategory.δ 1)
      1 (by decide) 1 (by decide) (by decide)
  have h₂ : stdSimplex.δ 1 ≫ ι₁₂ ≫ (horn.opIso 2 0).inv =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ 0 ≫ horn₂₀.ι₀₁) :=
    horn.map_ι_comp_opIso_inv (i := 0) (SimplexCategory.δ 0) (SimplexCategory.δ 1)
      2 (by decide) 0 (by decide) (by decide)
  apply coprod.hom_ext
  · simpa only [Category.assoc, coprod.braiding_hom, coprod.inl_desc_assoc, coprod.inr_map_assoc,
      inr_coprodComparison_assoc, ← Functor.map_comp, horn₂₀.inr_ιTargets,
      inl_ιSources_assoc] using h₁
  · simpa only [Category.assoc, coprod.braiding_hom, coprod.inr_desc_assoc, coprod.inl_map_assoc,
      inl_coprodComparison_assoc, ← Functor.map_comp, horn₂₀.inl_ιTargets,
      inr_ιSources_assoc] using h₂

/-- The edge of the cospan `Λ[2, 2]` from `0` to `2`. -/
noncomputable def edge₀₂ : (Λ[2, 2] : SSet.{u}).Edge
    ((Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv ι₀₂)) ((Λ[2, 2] : SSet.{u}).δ 0 (yonedaEquiv ι₀₂)) :=
  Edge.mk (yonedaEquiv ι₀₂) rfl rfl

/-- The edge of the cospan `Λ[2, 2]` from `1` to `2`. -/
noncomputable def edge₁₂ : (Λ[2, 2] : SSet.{u}).Edge
    ((Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv ι₁₂)) ((Λ[2, 2] : SSet.{u}).δ 0 (yonedaEquiv ι₀₂)) :=
  Edge.mk (yonedaEquiv ι₁₂) rfl (by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, isPushout.w])

@[simp]
lemma edge₀₂_edge : edge₀₂.{u}.edge = yonedaEquiv ι₀₂ := (rfl)

@[simp]
lemma edge₁₂_edge : edge₁₂.{u}.edge = yonedaEquiv ι₁₂ := (rfl)

/-- The vertices of the cospan `Λ[2, 2]` are its two sources and its target. -/
lemma vertex_cases (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    k = (Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv ι₀₂) ∨
      k = (Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv ι₁₂) ∨
        k = (Λ[2, 2] : SSet.{u}).δ 0 (yonedaEquiv ι₀₂) := by
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective k.val
  fin_cases i
  · refine .inl (Subtype.ext (hi.symm.trans ?_))
    ext t; fin_cases t; rfl
  · refine .inr (.inl (Subtype.ext (hi.symm.trans ?_)))
    ext t; fin_cases t; rfl
  · refine .inr (.inr (Subtype.ext (hi.symm.trans ?_)))
    ext t; fin_cases t; rfl

/-- The source of the edge of the cospan from `0` to `2` is the vertex `0`. Not a `simp` lemma: the
left side occurs in the type of `SSet.horn₂₂.edge₀₂`. -/
lemma δ_one_yonedaEquiv_ι₀₂ : (Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv ι₀₂) =
    horn.const 0 2 0 (.op ⦋0⦌) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← const_horn_const_zero, yonedaEquiv_const]

/-- The source of the edge of the cospan from `1` to `2` is the vertex `1`. Not a `simp` lemma: the
left side occurs in the type of `SSet.horn₂₂.edge₁₂`. -/
lemma δ_one_yonedaEquiv_ι₁₂ : (Λ[2, 2] : SSet.{u}).δ 1 (yonedaEquiv ι₁₂) =
    horn.const 0 2 1 (.op ⦋0⦌) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← const_horn_const_one, yonedaEquiv_const]

end horn₂₂

/-- A quasicategory in which all outer horns `Λ[n + 2, 0]` and `Λ[n + 2, Fin.last (n + 2)]` extend
to `Δ[n + 2]` is a Kan complex. -/
theorem kanComplex_of_outerHornFilling (Z : SSet.{u}) [Quasicategory Z]
    (h₀ : ∀ ⦃n : ℕ⦄ (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ Z),
      ∃ σ : Δ[n + 2] ⟶ Z, σ₀ = Λ[n + 2, 0].ι ≫ σ)
    (hₙ : ∀ ⦃n : ℕ⦄ (σ₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ Z),
      ∃ σ : Δ[n + 2] ⟶ Z, σ₀ = Λ[n + 2, Fin.last (n + 2)].ι ≫ σ) :
    KanComplex Z := by
  refine kanComplex_of_hornFilling Z fun {n} {i} σ₀ ↦ ?_
  obtain _ | m := n
  · exact horn.exists_extension_one i σ₀
  · by_cases hi₀ : i = 0
    · subst hi₀
      exact h₀ σ₀
    · by_cases hiₙ : i = Fin.last (m + 2)
      · subst hiₙ
        exact hₙ σ₀
      · exact Quasicategory.hornFilling (Fin.pos_iff_ne_zero.2 hi₀)
          (lt_of_le_of_ne (Fin.le_last i) hiₙ) σ₀

/-- The opposite of a map `p` has the right lifting property with respect to `Λ[n, i] ⟶ Δ[n]`
exactly when `p` has the right lifting property with respect to the reversed horn inclusion
`Λ[n, i.rev] ⟶ Δ[n]`. -/
theorem hasLiftingProperty_horn_ι_opFunctor_map_iff (p : X ⟶ Y) {n : ℕ} (i : Fin (n + 1)) :
    HasLiftingProperty Λ[n, i].ι (opFunctor.map p) ↔
      HasLiftingProperty Λ[n, i.rev].ι p :=
  (opEquivalence.toAdjunction.hasLiftingProperty_iff Λ[n, i].ι p).symm.trans
    (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoMk (horn.opIso n i) (stdSimplex.opIso ⦋n⦌) (horn.opIso_hom_ι n i)) p)

/-- The opposite functor preserves and reflects Kan fibrations. -/
theorem fibration_opFunctor_map_iff (p : X ⟶ Y) :
    Fibration (opFunctor.map p) ↔ Fibration p := by
  simp only [fibration_iff, rlp_J_iff, hasLiftingProperty_horn_ι_opFunctor_map_iff]
  exact ⟨fun h n i ↦ Fin.rev_rev i ▸ h n i.rev, fun h n i ↦ h n i.rev⟩

instance (p : X ⟶ Y) [Fibration p] : Fibration (opFunctor.map p) :=
  (fibration_opFunctor_map_iff p).2 inferInstance

/-- The opposite functor preserves and reflects inner fibrations. -/
theorem innerFibration_opFunctor_map_iff (p : X ⟶ Y) :
    InnerFibration (opFunctor.map p) ↔ InnerFibration p := by
  simp only [innerFibration_iff, mem_innerFibrations_iff,
    hasLiftingProperty_horn_ι_opFunctor_map_iff]
  refine ⟨fun h n i h0 hn ↦ ?_, fun h n i h0 hn ↦ h n i.rev
    (by simpa using Fin.rev_lt_rev.2 hn) (by simpa using Fin.rev_lt_rev.2 h0)⟩
  exact Fin.rev_rev i ▸ h n i.rev
    (by simpa using Fin.rev_lt_rev.2 hn) (by simpa using Fin.rev_lt_rev.2 h0)

instance (p : X ⟶ Y) [InnerFibration p] : InnerFibration (opFunctor.map p) :=
  (innerFibration_opFunctor_map_iff p).2 inferInstance

/-- The opposite functor preserves and reflects Kan complexes. -/
theorem kanComplex_op_iff (X : SSet.{u}) :
    KanComplex X.op ↔ KanComplex X :=
  ⟨fun _ ↦
    have : IsFibrant ((opFunctor ⋙ opFunctor).obj X) := inferInstanceAs (KanComplex X.op.op)
    isFibrant_of_fibration (X := X) (opFunctorCompOpFunctorIso.inv.app X),
    fun _ ↦ inferInstance⟩

/-- The opposite functor preserves and reflects quasicategories. -/
theorem quasicategory_op_iff (X : SSet.{u}) :
    Quasicategory X.op ↔ Quasicategory X := by
  rw [quasicategory_iff_of_isTerminal (opFunctor.map (stdSimplex.isTerminalObj₀.from X))
      stdSimplex.isTerminalOpObj₀, innerFibration_opFunctor_map_iff,
    ← quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀]

instance (X : SSet.{u}) [Quasicategory X] : Quasicategory X.op :=
  (quasicategory_op_iff X).2 inferInstance

end SSet
