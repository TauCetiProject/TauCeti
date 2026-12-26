/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Span
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Glue

/-!
# Composition of correspondences

A triangle of correspondences consists of a Cartesian square and a choice of composites
of its two projections with the remaining legs. The other rectangles have a constant
coordinate. This description gives the inner horn fillers in dimension two.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SSet.corr

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)}

private lemma diagonal_mem (hE : IsGeometricSetup C E) (s : Δ[2] ⟶ C)
    (ha : yonedaEquiv (stdSimplex.δ 2 ≫ s) ∈ E)
    (hb : yonedaEquiv (stdSimplex.δ 0 ≫ s) ∈ E) :
    yonedaEquiv (stdSimplex.δ 1 ≫ s) ∈ E := by
  obtain ⟨_, _, _, _, _, _, t, ht⟩ := Edge.CompStruct.exists_of_simplex (yonedaEquiv s)
  rw [stdSimplex.yonedaEquiv_δ_comp, ← ht, t.d₂] at ha
  rw [stdSimplex.yonedaEquiv_δ_comp, ← ht, t.d₀] at hb
  rw [stdSimplex.yonedaEquiv_δ_comp, ← ht, t.d₁]
  exact hE.mem_of_compStruct t ha hb

private lemma horizontal_mem (hE : IsGeometricSetup C E) (f : shape.obj ⦋2⦌ ⟶ C)
    (ha : yonedaEquiv (right ≫ shape.map (SimplexCategory.δ 2) ≫ f) ∈ E)
    (hb : yonedaEquiv (right ≫ shape.map (SimplexCategory.δ 0) ≫ f) ∈ E)
    (hs : IsPullbackSquare (middle ≫ f)) (a : ⦋1⦌ ⟶ ⦋2⦌)
    (j : Fin 3) (h : a.toOrderHom 1 ≤ j) : yonedaEquiv (horizontal a j h ≫ f) ∈ E := by
  have ht : (square.edgeFst (middle ≫ f) 1).edge ∈ E := by
    rw [square.edgeFst_edge, ← right_δ_two_assoc]
    exact ha
  have hu := hE.mem_of_isPullbackSquare hs ht
  rw [square.edgeFst_edge] at hu
  rcases SimplexCategory.eq_of_one_to_two' a with rfl | rfl | rfl | ⟨i, rfl⟩
  · obtain rfl : j = 2 := le_antisymm (Fin.le_last _) h
    exact hb
  · obtain rfl : j = 2 := le_antisymm (Fin.le_last _) h
    change yonedaEquiv (right ≫ shape.map (SimplexCategory.δ 1) ≫ f) ∈ E
    rw [right_δ_one_assoc]
    apply diagonal_mem hE
    · rw [δ_two_rightTriangle_assoc]
      exact hu
    · rwa [← right_δ_zero_assoc]
  · match j with
    | 0 => exact False.elim (by revert h; decide)
    | 1 => exact ha
    | 2 => exact hu
  · exact horizontal_const_mem hE f i j h

/-- Only the central square and the admissibility of the two short spans need checking. -/
lemma isSimplex_two_iff [Quasicategory C] (hE : IsGeometricSetup C E)
    (f : shape.obj ⦋2⦌ ⟶ C) : IsSimplex E f ↔
      yonedaEquiv (right ≫ shape.map (SimplexCategory.δ 2) ≫ f) ∈ E ∧
      yonedaEquiv (right ≫ shape.map (SimplexCategory.δ 0) ≫ f) ∈ E ∧
      IsPullbackSquare (middle ≫ f) := by
  refine ⟨fun hf ↦ ⟨(hf.precomp _).mem (𝟙 _) 1 le_rfl,
    (hf.precomp _).mem (𝟙 _) 1 le_rfl, hf.cartesian _ _ _⟩, ?_⟩
  rintro ⟨ha, hb, hs⟩
  refine ⟨horizontal_mem hE f ha hb hs, ?_⟩
  intro a b h
  rcases SimplexCategory.eq_of_one_to_two a with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases SimplexCategory.eq_of_one_to_two b with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hij : i = 2 ∧ j = 0 :=
        (by decide : ∀ i j : Fin 3, (SimplexCategory.δ (n := 1) i).toOrderHom 1 ≤
          (SimplexCategory.δ (n := 1) j).toOrderHom 0 → i = 2 ∧ j = 0) i j h
      obtain ⟨rfl, rfl⟩ := hij
      exact hs
    · exact cartesian_of_const_snd f _ _ _
  · exact cartesian_of_const_fst f _ _ _

variable (t : (corr C E) _⦋2⦌)

/-- The pullback square computing a composite. -/
def pullback : Δ[1] ⊗ Δ[1] ⟶ C := middle ≫ t.val

lemma isPullbackSquare : IsPullbackSquare (pullback t) :=
  t.property.cartesian _ _ _

lemma edgeFst_one : (square.edgeFst (pullback t) 1).edge =
    sndLeg ((corr C E).δ 2 t) := by
  rw [square.edgeFst_edge, pullback, ← right_δ_two_assoc]
  rfl

lemma edgeSnd_one : (square.edgeSnd (pullback t) 1).edge =
    fstLeg ((corr C E).δ 0 t) := by
  rw [square.edgeSnd_edge, pullback, ← left_δ_zero_assoc]
  rfl

/-- The left leg of the composite is the composite of the vertical projection and
the left leg of the first span. -/
lemma fstLeg_comp :
    ∃ l : C _⦋2⦌, C.δ 2 l = (square.edgeSnd (pullback t) 0).edge ∧
      C.δ 0 l = fstLeg ((corr C E).δ 2 t) ∧ C.δ 1 l = fstLeg ((corr C E).δ 1 t) := by
  refine ⟨yonedaEquiv (leftTriangle ≫ t.val), ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, δ_two_leftTriangle_assoc, square.edgeSnd_edge]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← left_δ_two_assoc]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← left_δ_one_assoc]
    rfl

/-- The right leg of the composite is the composite of the horizontal projection and
the right leg of the second span. -/
lemma sndLeg_comp :
    ∃ r : C _⦋2⦌, C.δ 2 r = (square.edgeFst (pullback t) 0).edge ∧
      C.δ 0 r = sndLeg ((corr C E).δ 0 t) ∧ C.δ 1 r = sndLeg ((corr C E).δ 1 t) := by
  refine ⟨yonedaEquiv (rightTriangle ≫ t.val), ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, δ_two_rightTriangle_assoc, square.edgeFst_edge]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← right_δ_zero_assoc]
    rfl
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← right_δ_one_assoc]
    rfl

variable {a b : (corr C E) _⦋1⦌} {p : Δ[1] ⊗ Δ[1] ⟶ C}

/-- Any choice of pullback and of the two composition triangles gives a unique
correspondence triangle with those data and the prescribed short sides. -/
lemma existsUnique_two [Quasicategory C] (hE : IsGeometricSetup C E)
    (hp : IsPullbackSquare p) (ha : (square.edgeFst p 1).edge = sndLeg a)
    (hb : (square.edgeSnd p 1).edge = fstLeg b)
    {l r : C _⦋2⦌} (hl : C.δ 2 l = (square.edgeSnd p 0).edge)
    (hl' : C.δ 0 l = fstLeg a) (hr : C.δ 2 r = (square.edgeFst p 0).edge)
    (hr' : C.δ 0 r = sndLeg b) :
    ∃! t : (corr C E) _⦋2⦌, (corr C E).δ 2 t = a ∧ (corr C E).δ 0 t = b ∧
      pullback t = p ∧ yonedaEquiv (leftTriangle ≫ t.val) = l ∧
      yonedaEquiv (rightTriangle ≫ t.val) = r := by
  rw [square.edgeSnd_edge] at hl hb
  rw [square.edgeFst_edge] at hr ha
  obtain ⟨f, hL, hR, hM⟩ := exists_glue (s := p) (l := yonedaEquiv.symm l)
    (r := yonedaEquiv.symm r)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, hl, Equiv.symm_apply_apply]; rfl)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, hr, Equiv.symm_apply_apply]; rfl)
  have h₂ : shape.map (SimplexCategory.δ 2) ≫ f = a.val := by
    apply leg_ext
    · rw [left_δ_two_assoc, hL, stdSimplex.δ_comp_yonedaEquiv_symm, hl', fstLeg,
        Equiv.symm_apply_apply]
    · rw [right_δ_two_assoc, hM]
      exact yonedaEquiv.injective ha
  have h₀ : shape.map (SimplexCategory.δ 0) ≫ f = b.val := by
    apply leg_ext
    · rw [left_δ_zero_assoc, hM]
      exact yonedaEquiv.injective hb
    · rw [right_δ_zero_assoc, hR, stdSimplex.δ_comp_yonedaEquiv_symm, hr', sndLeg,
        Equiv.symm_apply_apply]
  have hf := (isSimplex_two_iff hE f).2 (by
    rw [h₂, h₀, hM]
    exact ⟨sndLeg_mem a, sndLeg_mem b, hp⟩)
  refine ⟨⟨f, hf⟩, ⟨Subtype.ext h₂, Subtype.ext h₀, hM,
    yonedaEquiv.eq_symm_apply.mp hL, yonedaEquiv.eq_symm_apply.mp hR⟩, ?_⟩
  rintro t ⟨-, -, ht, hl, hr⟩
  exact Subtype.ext (diagram_ext ((yonedaEquiv.eq_symm_apply.mpr hl).trans hL.symm)
    ((yonedaEquiv.eq_symm_apply.mpr hr).trans hR.symm) (ht.trans hM.symm))

/-- Every pullback of the two inner legs can be used to compose the spans. -/
lemma exists_two_of_isPullbackSquare [Quasicategory C] (hE : IsGeometricSetup C E)
    (hp : IsPullbackSquare p) (ha : (square.edgeFst p 1).edge = sndLeg a)
    (hb : (square.edgeSnd p 1).edge = fstLeg b) :
    ∃ t : (corr C E) _⦋2⦌, (corr C E).δ 2 t = a ∧ (corr C E).δ 0 t = b ∧ pullback t = p := by
  let u := Edge.mk (fstLeg a) ((src_fstLeg a).trans ((congrArg (C.δ 1) ha.symm).trans
    (square.edgeFst p 1).src_eq)) rfl
  let v := Edge.mk (sndLeg b) ((src_fstLeg b).symm.trans ((congrArg (C.δ 1) hb.symm).trans
    (square.edgeSnd p 1).src_eq)) rfl
  obtain ⟨_, ⟨l⟩⟩ := (square.edgeSnd p 0).exists_compStruct u
  obtain ⟨_, ⟨r⟩⟩ := (square.edgeFst p 0).exists_compStruct v
  obtain ⟨t, ⟨h₂, h₀, h, -⟩, -⟩ := existsUnique_two hE hp ha hb l.d₂ l.d₀ r.d₂ r.d₀
  exact ⟨t, h₂, h₀, h⟩

/-- Consecutive spans have a composite, obtained by pulling back the first right leg
along the second left leg. -/
lemma exists_two [Quasicategory C] (hE : IsGeometricSetup C E)
    (h : (corr C E).δ 0 a = (corr C E).δ 1 b) :
    ∃ t : (corr C E) _⦋2⦌, (corr C E).δ 2 t = a ∧ (corr C E).δ 0 t = b := by
  have e := (tgt_sndLeg a).trans ((congrArg obj h).trans (tgt_fstLeg b).symm)
  obtain ⟨p, hb, ha, hp⟩ := hE.exists_isPullbackSquare_of_mem
    (Edge.mk' (fstLeg b)) (Edge.mk (sndLeg a) rfl e) (sndLeg_mem a)
  obtain ⟨t, h₂, h₀, -⟩ := exists_two_of_isPullbackSquare hE hp (a := a) (b := b) ha hb
  exact ⟨t, h₂, h₀⟩

/-- Inner horn filling in dimension two for the simplicial set of correspondences. -/
theorem exists_horn₂₁_filler [Quasicategory C] (hE : IsGeometricSetup C E)
    (φ : (Λ[2, 1] : SSet.{u}) ⟶ corr C E) :
    ∃ ψ : Δ[2] ⟶ corr C E, Λ[2, 1].ι ≫ ψ = φ := by
  have h : (corr C E).δ 0 (yonedaEquiv (horn₂₁.ι₀₁ ≫ φ)) =
      (corr C E).δ 1 (yonedaEquiv (horn₂₁.ι₁₂ ≫ φ)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      reassoc_of% horn₂₁.isPushout.w]
  obtain ⟨t, h₂, h₀⟩ := exists_two hE h
  refine ⟨yonedaEquiv.symm t, horn₂₁.isPushout.hom_ext ?_ ?_⟩
  · rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h₂, Equiv.symm_apply_apply]
  · rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, h₀, Equiv.symm_apply_apply]

end SSet.corr
