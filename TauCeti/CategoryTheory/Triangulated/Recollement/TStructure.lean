/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Recollement.Triangle
public import TauCeti.CategoryTheory.Triangulated.TStructure.TExact
import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded

/-!
# Gluing t-structures along a recollement

Let `i : Z ⥤ D` and `j : D ⥤ U` be triangulated functors in a recollement, and suppose that `D`
satisfies the octahedral axiom. Two t-structures on `Z` and `U` glue to a t-structure on `D`:

* `X ≤ n` if and only if `iL X ≤ n` and `j X ≤ n`;
* `X ≥ n` if and only if `iR X ≥ n` and `j X ≥ n`.

For sheaves on a space with a closed subspace and its open complement, `iL = i^*`, `iR = i^!` and
`j = j^*`. Perverse t-structures are glued in this way from the strata.

## Main definitions

* `TauCeti.CategoryTheory.Recollement.gluedTStructure`: the glued t-structure.

## Main results

* `TauCeti.CategoryTheory.Recollement.isLE_gluedTStructure_iff`,
  `TauCeti.CategoryTheory.Recollement.isGE_gluedTStructure_iff`: the two conditions above.
* `TauCeti.CategoryTheory.Recollement.tExact_i_gluedTStructure`,
  `TauCeti.CategoryTheory.Recollement.tExact_j_gluedTStructure`: `i` and `j` are t-exact.
* `TauCeti.CategoryTheory.Recollement.rightTExact_iL_gluedTStructure`,
  `TauCeti.CategoryTheory.Recollement.rightTExact_jL_gluedTStructure`,
  `TauCeti.CategoryTheory.Recollement.leftTExact_iR_gluedTStructure`,
  `TauCeti.CategoryTheory.Recollement.leftTExact_jR_gluedTStructure`: the exactness of the four
  adjoints, if they are triangulated functors.
* `TauCeti.CategoryTheory.Recollement.eq_gluedTStructure`: the glued t-structure is the only one on
  `D` for which `i` and `j` are t-exact.

## References

* A. A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
  Théorème 1.4.10, p. 48, Proposition 1.4.12, p. 49, and Proposition 1.4.16, p. 51.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

namespace TauCeti.CategoryTheory.Recollement

/-- For a reflection `L ⊣ R` onto a category with a t-structure, each object `X` has a map to some
`R V` with `V ≥ 1` whose fibre `A` satisfies `L A ≤ 0`. -/
private theorem exists_triangle_of_adjunction {C E : Type*} [Category* C] [Category* E]
    [Preadditive C] [Preadditive E] [HasZeroObject C] [HasZeroObject E]
    [HasShift C ℤ] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated C] [Pretriangulated E]
    {L : C ⥤ E} {R : E ⥤ C} (adj : L ⊣ R) [R.Full] [R.Faithful] [L.CommShift ℤ]
    [L.IsTriangulated] (t : TStructure E) (X : C) :
    ∃ (A : C) (V : E) (f : A ⟶ X) (g : X ⟶ R.obj V) (h : R.obj V ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C ∧ t.IsLE (L.obj A) 0 ∧ t.IsGE V 1 := by
  obtain ⟨E₀, E₁, h₀, h₁, a, b, c, hT⟩ := t.exists_triangle_zero_one (L.obj X)
  obtain ⟨A, f, h, hA⟩ := distinguished_cocone_triangle₁ (adj.homEquiv X E₁ b)
  refine ⟨A, E₁, f, _, h, hA, ?_, ⟨h₁⟩⟩
  have hb : L.map (adj.homEquiv X E₁ b) ≫ adj.counit.app E₁ = b := by
    simp [adj.homEquiv_unit]
  let e := isoTriangleOfIso₁₂ _ _ (rot_of_distTriang _ (L.map_distinguished _ hA))
    (rot_of_distTriang _ hT) (Iso.refl _) (asIso (adj.counit.app E₁)) (by simpa using hb)
  have : t.IsLE E₀ 0 := ⟨h₀⟩
  have : t.IsLE (E₀⟦(1 : ℤ)⟧) (-1) := t.isLE_shift E₀ 0 1 (-1)
  let e₃ : E₀⟦(1 : ℤ)⟧ ≅ (L.obj A)⟦(1 : ℤ)⟧ := (Triangle.π₃.mapIso e).symm
  have : t.IsLE ((L.obj A)⟦(1 : ℤ)⟧) (-1) := t.isLE_of_iso e₃ (-1)
  exact t.isLE_of_shift (L.obj A) 0 1 (-1)

variable {Z D U : Type*} [Category* Z] [Category* D] [Category* U]
  [Preadditive Z] [Preadditive D] [Preadditive U]
  [HasZeroObject Z] [HasZeroObject D] [HasZeroObject U]
  [HasShift Z ℤ] [HasShift D ℤ] [HasShift U ℤ]
  [∀ n : ℤ, (shiftFunctor Z n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor U n).Additive]
  [Pretriangulated Z] [Pretriangulated D] [Pretriangulated U]
  {i : Z ⥤ D} {j : D ⥤ U} (r : Recollement i j)
  [i.CommShift ℤ] [i.IsTriangulated] [j.CommShift ℤ] [j.IsTriangulated]
  (tZ : TStructure Z) (tU : TStructure U)

omit [i.CommShift ℤ] [i.IsTriangulated] [j.IsTriangulated] in
/-- Orthogonality for the glued t-structure. -/
private theorem hom_eq_zero {X Y : D} (f : X ⟶ Y) [tZ.IsLE (r.iL.obj X) 0]
    [tU.IsLE (j.obj X) 0] [tZ.IsGE (r.iR.obj Y) 1] [tU.IsGE (j.obj Y) 1] : f = 0 := by
  have hf : r.adjJ.adj₁.counit.app X ≫ f = 0 := (r.adjJ.adj₁.homEquiv _ _).injective <|
    (tU.zero_of_isLE_of_isGE _ 0 1 one_pos ‹_› ‹_›).trans
      (tU.zero_of_isLE_of_isGE _ 0 1 one_pos ‹_› ‹_›).symm
  obtain ⟨(g : i.obj (r.iL.obj X) ⟶ Y), (hg : f = r.adjI.adj₁.unit.app X ≫ g)⟩ :=
    Triangle.yoneda_exact₂ _ (r.leftTriangle_distinguished X) f hf
  have hg₀ : g = 0 := (r.adjI.adj₂.homEquiv _ _).injective <|
    (tZ.zero_of_isLE_of_isGE _ 0 1 one_pos ‹_› ‹_›).trans
      (tZ.zero_of_isLE_of_isGE _ 0 1 one_pos ‹_› ‹_›).symm
  rw [hg, hg₀, comp_zero]

omit [i.CommShift ℤ] [i.IsTriangulated] in
/-- The truncation triangle of the glued t-structure. -/
private theorem exists_triangle [IsTriangulated D] [r.iL.CommShift ℤ] [r.iL.IsTriangulated]
    [r.iR.CommShift ℤ] [r.iR.IsTriangulated] (X : D) :
    ∃ (A B : D) (f : A ⟶ X) (g : X ⟶ B) (h : B ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang D ∧ (tZ.IsLE (r.iL.obj A) 0 ∧ tU.IsLE (j.obj A) 0) ∧
        tZ.IsGE (r.iR.obj B) 1 ∧ tU.IsGE (j.obj B) 1 := by
  have := r.full_i
  have := r.faithful_i
  obtain ⟨Y, V, f, g, h, hY, hjY, hV⟩ := exists_triangle_of_adjunction r.adjJ.adj₂ tU X
  obtain ⟨A, W, f', g', h', hA, hiA, hW⟩ := exists_triangle_of_adjunction r.adjI.adj₁ tZ Y
  obtain ⟨B, v, w, hB⟩ := distinguished_cocone_triangle (f' ≫ f)
  let o := someOctahedron rfl hA hY hB
  refine ⟨A, B, f' ≫ f, v, w, hB, ⟨hiA, ?_⟩, ?_, ?_⟩
  · have : IsIso (j.map f') :=
      (Triangle.isZero₃_iff_isIso₁ _ (j.map_distinguished _ hA)).1 (r.isZero_j_obj_i_obj W)
    exact tU.isLE_of_iso (asIso (j.map f')).symm 0
  · have : IsIso (r.iR.map o.m₁) :=
      (Triangle.isZero₃_iff_isIso₁ _ (r.iR.map_distinguished _ o.mem)).1 (r.isZero_iR_obj_jR_obj V)
    exact tZ.isGE_of_iso (X := W)
      (asIso (r.adjI.adj₂.unit.app W) ≪≫ asIso (r.iR.map o.m₁)) 1
  · have : IsIso (j.map o.m₃) :=
      (Triangle.isZero₁_iff_isIso₂ _ (j.map_distinguished _ o.mem)).1 (r.isZero_j_obj_i_obj W)
    exact tU.isGE_of_iso (X := V)
      (asIso (j.map o.m₃) ≪≫ asIso (r.adjJ.adj₂.counit.app V)).symm 1

/-- **The glued t-structure** of a recollement of triangulated categories. An object `X` is `≤ n`
if `iL X` and `j X` are `≤ n`, and it is `≥ n` if `iR X` and `j X` are `≥ n`. -/
def gluedTStructure [IsTriangulated D] : TStructure D where
  le n X := tZ.le n (r.iL.obj X) ∧ tU.le n (j.obj X)
  ge n X := tZ.ge n (r.iR.obj X) ∧ tU.ge n (j.obj X)
  le_isClosedUnderIsomorphisms n :=
    { of_iso e h := ⟨(tZ.le n).prop_of_iso (r.iL.mapIso e) h.1,
        (tU.le n).prop_of_iso (j.mapIso e) h.2⟩ }
  ge_isClosedUnderIsomorphisms n :=
    { of_iso e h := ⟨(tZ.ge n).prop_of_iso (r.iR.mapIso e) h.1,
        (tU.ge n).prop_of_iso (j.mapIso e) h.2⟩ }
  le_shift n a n' h X hX := by
    let := r.adjI.adj₁.leftAdjointCommShift ℤ
    exact ⟨(tZ.le n').prop_of_iso ((r.iL.commShiftIso a).symm.app X) (tZ.le_shift n a n' h _ hX.1),
      (tU.le n').prop_of_iso ((j.commShiftIso a).symm.app X) (tU.le_shift n a n' h _ hX.2)⟩
  ge_shift n a n' h X hX := by
    let := r.adjI.adj₂.rightAdjointCommShift ℤ
    exact ⟨(tZ.ge n').prop_of_iso ((r.iR.commShiftIso a).symm.app X) (tZ.ge_shift n a n' h _ hX.1),
      (tU.ge n').prop_of_iso ((j.commShiftIso a).symm.app X) (tU.ge_shift n a n' h _ hX.2)⟩
  zero' X Y f hX hY :=
    have : tZ.IsLE (r.iL.obj X) 0 := ⟨hX.1⟩
    have : tU.IsLE (j.obj X) 0 := ⟨hX.2⟩
    have : tZ.IsGE (r.iR.obj Y) 1 := ⟨hY.1⟩
    have : tU.IsGE (j.obj Y) 1 := ⟨hY.2⟩
    r.hom_eq_zero tZ tU f
  le_zero_le _ h := ⟨tZ.le_zero_le _ h.1, tU.le_zero_le _ h.2⟩
  ge_one_le _ h := ⟨tZ.ge_one_le _ h.1, tU.ge_one_le _ h.2⟩
  exists_triangle_zero_one X := by
    let := r.adjI.adj₁.leftAdjointCommShift ℤ
    have := r.adjI.adj₁.commShift_of_rightAdjoint ℤ
    have := r.adjI.adj₁.isTriangulated_leftAdjoint
    let := r.adjI.adj₂.rightAdjointCommShift ℤ
    have := r.adjI.adj₂.commShift_of_leftAdjoint ℤ
    have := r.adjI.adj₂.isTriangulated_rightAdjoint
    obtain ⟨A, B, f, g, h, hT, ⟨hA, hA'⟩, hB, hB'⟩ := r.exists_triangle tZ tU X
    exact ⟨A, B, ⟨hA.le, hA'.le⟩, ⟨hB.ge, hB'.ge⟩, f, g, h, hT⟩

variable [IsTriangulated D]

/-- An object `X` is `≤ n` for the glued t-structure if and only if `iL X` and `j X` are `≤ n`. -/
theorem isLE_gluedTStructure_iff {X : D} {n : ℤ} :
    (r.gluedTStructure tZ tU).IsLE X n ↔ tZ.IsLE (r.iL.obj X) n ∧ tU.IsLE (j.obj X) n :=
  ⟨fun h ↦ ⟨⟨h.le.1⟩, ⟨h.le.2⟩⟩, fun h ↦ ⟨⟨h.1.le, h.2.le⟩⟩⟩

/-- An object `X` is `≥ n` for the glued t-structure if and only if `iR X` and `j X` are `≥ n`. -/
theorem isGE_gluedTStructure_iff {X : D} {n : ℤ} :
    (r.gluedTStructure tZ tU).IsGE X n ↔ tZ.IsGE (r.iR.obj X) n ∧ tU.IsGE (j.obj X) n :=
  ⟨fun h ↦ ⟨⟨h.ge.1⟩, ⟨h.ge.2⟩⟩, fun h ↦ ⟨⟨h.1.ge, h.2.ge⟩⟩⟩

/-- The functor `i` is t-exact for the glued t-structure. For sheaves this is `i_*`. -/
theorem tExact_i_gluedTStructure : i.TExact tZ (r.gluedTStructure tZ tU) where
  rightTExact := .mk _ _ _ fun X _ ↦ by
    have := r.full_i
    have := r.faithful_i
    exact (r.isLE_gluedTStructure_iff tZ tU).2
      ⟨tZ.isLE_of_iso (X := X) (asIso (r.adjI.adj₁.counit.app X)).symm 0,
        tU.isLE_of_isZero (r.isZero_j_obj_i_obj X) 0⟩
  leftTExact := .mk _ _ _ fun X _ ↦ by
    have := r.full_i
    have := r.faithful_i
    exact (r.isGE_gluedTStructure_iff tZ tU).2
      ⟨tZ.isGE_of_iso (X := X) (asIso (r.adjI.adj₂.unit.app X)) 0,
        tU.isGE_of_isZero (r.isZero_j_obj_i_obj X) 0⟩

/-- The functor `j` is t-exact for the glued t-structure. For sheaves this is `j^*`. -/
theorem tExact_j_gluedTStructure : j.TExact (r.gluedTStructure tZ tU) tU where
  rightTExact := .mk _ _ _ fun _ h ↦ ((r.isLE_gluedTStructure_iff tZ tU).1 h).2
  leftTExact := .mk _ _ _ fun _ h ↦ ((r.isGE_gluedTStructure_iff tZ tU).1 h).2

/-- The left adjoint of `i` is right t-exact for the glued t-structure. For sheaves this is
`i^*`. -/
theorem rightTExact_iL_gluedTStructure [r.iL.CommShift ℤ] [r.iL.IsTriangulated] :
    r.iL.RightTExact (r.gluedTStructure tZ tU) tZ :=
  .mk _ _ _ fun _ h ↦ ((r.isLE_gluedTStructure_iff tZ tU).1 h).1

/-- The right adjoint of `i` is left t-exact for the glued t-structure. For sheaves this is
`i^!`. -/
theorem leftTExact_iR_gluedTStructure [r.iR.CommShift ℤ] [r.iR.IsTriangulated] :
    r.iR.LeftTExact (r.gluedTStructure tZ tU) tZ :=
  .mk _ _ _ fun _ h ↦ ((r.isGE_gluedTStructure_iff tZ tU).1 h).1

/-- The left adjoint of `j` is right t-exact for the glued t-structure. For sheaves this is
`j_!`. -/
theorem rightTExact_jL_gluedTStructure [r.jL.CommShift ℤ] [r.jL.IsTriangulated] :
    r.jL.RightTExact tU (r.gluedTStructure tZ tU) :=
  have := r.tExact_j_gluedTStructure tZ tU
  (r.adjJ.adj₁.rightTExact_iff_leftTExact _ _).2 inferInstance

/-- The right adjoint of `j` is left t-exact for the glued t-structure. For sheaves this is
`j_*`. -/
theorem leftTExact_jR_gluedTStructure [r.jR.CommShift ℤ] [r.jR.IsTriangulated] :
    r.jR.LeftTExact tU (r.gluedTStructure tZ tU) :=
  have := r.tExact_j_gluedTStructure tZ tU
  (r.adjJ.adj₂.rightTExact_iff_leftTExact _ _).1 inferInstance

/-- **Uniqueness of the glued t-structure.** A t-structure on `D` for which `i` and `j` are t-exact
is the glued t-structure. -/
theorem eq_gluedTStructure (t : TStructure D) [i.TExact tZ t] [j.TExact t tU] :
    t = r.gluedTStructure tZ tU := by
  have hle (X : D) (n : ℤ) (_ : t.IsLE X n) : (r.gluedTStructure tZ tU).IsLE X n :=
    (r.isLE_gluedTStructure_iff tZ tU).2 ⟨(r.adjI.adj₁.forall_isLE_obj_iff_forall_isGE_obj t tZ
      rfl rfl).2 (fun Y _ ↦ i.isGE_obj tZ t Y (n + 1)) X ‹_›, j.isLE_obj t tU X n⟩
  have hge (X : D) (n : ℤ) (_ : t.IsGE X n) : (r.gluedTStructure tZ tU).IsGE X n :=
    (r.isGE_gluedTStructure_iff tZ tU).2 ⟨(r.adjI.adj₂.forall_isLE_obj_iff_forall_isGE_obj tZ t
      (sub_add_cancel n 1) (sub_add_cancel n 1)).1 (fun Y _ ↦ i.isLE_obj tZ t Y (n - 1)) X ‹_›,
      j.isGE_obj t tU X n⟩
  ext n X
  · refine ⟨fun h ↦ (hle X n ⟨h⟩).le, fun h ↦ ?_⟩
    refine ((t.isLE_iff_orthogonal n (n + 1) rfl X).2 fun Y f hY ↦ ?_).le
    exact (r.gluedTStructure tZ tU).zero_of_isLE_of_isGE f n (n + 1) (lt_add_one n) ⟨h⟩
      (hge Y _ hY)
  · refine ⟨fun h ↦ (hge X n ⟨h⟩).ge, fun h ↦ ?_⟩
    refine ((t.isGE_iff_orthogonal (n - 1) n (sub_add_cancel n 1) X).2 fun Y f hY ↦ ?_).ge
    exact (r.gluedTStructure tZ tU).zero_of_isLE_of_isGE f (n - 1) n (sub_one_lt n) (hle Y _ hY)
      ⟨h⟩

end TauCeti.CategoryTheory.Recollement
