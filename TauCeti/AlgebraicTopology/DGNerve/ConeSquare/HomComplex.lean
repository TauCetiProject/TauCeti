/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGNerve.ConeSquare.Basic
public import TauCeti.AlgebraicTopology.DGNerve.Equivalence
public import TauCeti.AlgebraicTopology.DGNerve.Zero
public import TauCeti.Algebra.Homology.LinearHomComplex.MappingCocone.Basic
public import TauCeti.Algebra.Homology.LinearHomComplex.MappingCocone.Precomp
public import TauCeti.Algebra.Homology.LinearHomComplex.MappingCone
public import TauCeti.Algebra.Homology.LinearHomComplex.MappingConePrecomp

/-!
# Hom complexes and the cone squares of the dg nerve

Let `f : X ⟶ Y` be a map of cochain complexes. The Hom complexes into and out of its mapping cone
and its mapping cocone are mapping cones and cocones of postcomposition and precomposition by `f`
(`TauCeti.linearHomComplexMappingConeIso`, `TauCeti.linearHomComplexMappingConePrecompIso`,
`TauCeti.linearHomComplexMappingCoconeIso`, `TauCeti.linearHomComplexMappingCoconePrecompIso`).
This file identifies the components of these isomorphisms with composition, in the dg category of
complexes, with the edges and the filling cochain of the triangles
`TauCeti.dgNerve.mappingConeTriangle` and `TauCeti.dgNerve.mappingCoconeTriangle` of the dg nerve.
These are the triangles with nonzero coherence in the cone square and the cocone square. The
formulas express the comparisons of Hom complexes through composition with the edges and the filling
cochains of the triangles. They are the input for comparing the universal properties of the two
squares with mapping cones of Hom complexes, which is not done here.

The objects of a simplex built by `TauCeti.DGNerve.Simplex.mk₂` agree with the given ones only
propositionally from the outside. So the filling cochain enters the statements as a homogeneous
morphism `γ` that is heterogeneously equal to the coherence of the triangle, and an edge as a closed
morphism `e` whose edge is the given face. The composition `TauCeti.dgComp` carries a Koszul sign,
which accounts for the signs in the formulas.

A strictly commuting square of maps of complexes induces maps of mapping cones and cocones. The
edges and the filling cochains of the triangles are compatible with these maps on the nose. For the
edge `X ⟶ Y` of both triangles this is the given square, and the long edges are zero.

Some special cases are checked. The mapping cone and the mapping cocone of an identity are zero
vertices of the dg nerve. If `X` is zero, then the edge from `Y` to the mapping cone of `f` is an
equivalence. For every `f`, the third map of the mapping cone triangle carries the filling cochain
to minus the canonical degree `-1` cochain from `X` to `X⟦1⟧`; if `Y` is zero, then this map is an
equivalence from the mapping cone of `f` to `X⟦1⟧`.

## References

* J. Lurie, *Higher Algebra*, Construction 1.3.1.6 and §1.3.2.
-/

public section

noncomputable section

universe v u

open CategoryTheory Limits Simplicial CochainComplex HomComplex SSet HomologicalComplex

namespace TauCeti.dgNerve

variable (R : Type v) [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {X Y : CochainComplex C ℤ} (f : X ⟶ Y) [HasHomotopyCofiber f] {Z : CochainComplex C ℤ}

/-! ### The filling cochains and the edges -/

variable {R f}

-- The filling cochains and the edges of the two triangles, in terms of Mathlib's inclusions and
-- projections.
private lemma eq_inl {γ : DGHom R (-1) X (mappingCone f)}
    (hγ : (mappingConeTriangle R f).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ) :
    γ = mappingCone.inl f :=
  eq_of_heq (hγ.symm.trans (mappingConeTriangle_coh R f))

private lemma eq_neg_snd {γ : DGHom R (-1) (mappingCocone f) Y}
    (hγ : (mappingCoconeTriangle R f).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ) :
    γ = -mappingCocone.snd f :=
  eq_of_heq (hγ.symm.trans (mappingCoconeTriangle_coh R f))

private lemma eq_inr {e : dgCycles R Y (mappingCone f)}
    (he : (dgNerve R (CochainComplex C ℤ)).δ 0 (mappingConeTriangle R f) =
      DGNerve.Simplex.edge e) :
    e.val = Cochain.ofHom (mappingCone.inr f) := by
  rw [δ_zero_mappingConeTriangle] at he
  rw [← DGNerve.Simplex.edge_injective he, cochainHomLinearEquivDGCycles_apply_coe]

private lemma eq_fst {e : dgCycles R (mappingCocone f) X}
    (he : (dgNerve R (CochainComplex C ℤ)).δ 2 (mappingCoconeTriangle R f) =
      DGNerve.Simplex.edge e) :
    e.val = Cochain.ofHom (mappingCocone.fst f) := by
  rw [δ_two_mappingCoconeTriangle] at he
  rw [← DGNerve.Simplex.edge_injective he, cochainHomLinearEquivDGCycles_apply_coe]

/-! ### The Hom complex into the mapping cone -/

/-- On the shifted `Hom(Z, X)` summand, the comparison for the Hom complex into the mapping cone is,
up to the Koszul sign, composition with the filling cochain of the cone triangle. -/
theorem linearHomComplexMappingConeIso_hom_f_inl_eq_dgComp {γ : DGHom R (-1) X (mappingCone f)}
    (hγ : (mappingConeTriangle R f).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ)
    (n m : ℤ) (hm : m + -1 = n) (a : DGHom R m Z X) :
    ((linearHomComplexMappingConeIso R f Z).hom.f n).hom
        (((mappingCone.inl (linearHomComplexPostcomp R Z f)).v m n hm).hom a) =
      m.negOnePow • dgComp R a γ hm := by
  obtain rfl : m = n + 1 := by omega
  rw [eq_inl hγ, dgComp_linearHomComplex, smul_smul, mul_neg_one, Int.negOnePow_neg,
    Int.units_mul_self, one_smul]
  exact linearHomComplexMappingConeIso_hom_f_inl R f Z n a

/-- On the `Hom(Z, Y)` summand, the comparison for the Hom complex into the mapping cone is
composition with the edge from `Y` to the mapping cone in the cone triangle. -/
theorem linearHomComplexMappingConeIso_hom_f_inr_eq_dgComp {e : dgCycles R Y (mappingCone f)}
    (he : (dgNerve R (CochainComplex C ℤ)).δ 0 (mappingConeTriangle R f) =
      DGNerve.Simplex.edge e) (n : ℤ) (b : DGHom R n Z Y) :
    ((linearHomComplexMappingConeIso R f Z).hom.f n).hom
        (((mappingCone.inr (linearHomComplexPostcomp R Z f)).f n).hom b) =
      dgComp R b e.val (add_zero n) := by
  rw [eq_inr he, dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul]
  exact (congrArg (fun g ↦ (g.f n).hom b) (linearHomComplexMappingConeIso_inr_hom R f Z)).trans
    (linearHomComplexPostcomp_f_apply Z (mappingCone.inr f) n b)

/-! ### The Hom complex out of the mapping cone -/

/-- The first coordinate of a cochain out of the mapping cone is its composition with the edge from
`Y` to the mapping cone in the cone triangle. -/
theorem linearHomComplexMappingConePrecompIso_hom_f_fst_eq_dgComp
    {e : dgCycles R Y (mappingCone f)}
    (he : (dgNerve R (CochainComplex C ℤ)).δ 0 (mappingConeTriangle R f) =
      DGNerve.Simplex.edge e) (n : ℤ) (z : DGHom R n (mappingCone f) Z) :
    ((mappingCocone.fst (linearHomComplexPrecomp R f Z)).f n).hom
        (((linearHomComplexMappingConePrecompIso R f Z).hom.f n).hom z) =
      dgComp R e.val z (zero_add n) := by
  rw [eq_inr he, dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul]
  exact linearHomComplexMappingConePrecompIso_hom_f_fst R f Z n z

/-- The second coordinate of a cochain out of the mapping cone is minus its composition with the
filling cochain of the cone triangle. -/
theorem linearHomComplexMappingConePrecompIso_hom_f_snd_eq_neg_dgComp
    {γ : DGHom R (-1) X (mappingCone f)}
    (hγ : (mappingConeTriangle R f).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ)
    (n m : ℤ) (hm : n + -1 = m) (z : DGHom R n (mappingCone f) Z) :
    ((mappingCocone.snd (linearHomComplexPrecomp R f Z)).v n m hm).hom
        (((linearHomComplexMappingConePrecompIso R f Z).hom.f n).hom z) =
      -dgComp R γ z (by omega) := by
  rw [eq_inl hγ, dgComp_linearHomComplex, neg_one_mul, Int.negOnePow_neg, ← Units.neg_smul,
    ← Int.negOnePow_succ]
  exact linearHomComplexMappingConePrecompIso_hom_f_snd R f Z n m hm z

/-! ### The Hom complex into the mapping cocone -/

/-- The first coordinate of a cochain into the mapping cocone is its composition with the edge from
the mapping cocone to `X` in the cocone triangle. -/
theorem dgComp_linearHomComplexMappingCoconeIso_hom_f_edge {e : dgCycles R (mappingCocone f) X}
    (he : (dgNerve R (CochainComplex C ℤ)).δ 2 (mappingCoconeTriangle R f) =
      DGNerve.Simplex.edge e) (n : ℤ)
    (z : (mappingCocone (linearHomComplexPostcomp R Z f)).X n) :
    dgComp R (((linearHomComplexMappingCoconeIso R f Z).hom.f n).hom z : DGHom R n Z _) e.val
        (add_zero n) =
      ((mappingCocone.fst (linearHomComplexPostcomp R Z f)).f n).hom z := by
  rw [eq_fst he, dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul]
  exact (linearHomComplexPostcomp_f_apply Z (mappingCocone.fst f) n _).symm.trans
    (congrArg (fun g ↦ (g.f n).hom z) (linearHomComplexMappingCoconeIso_hom_fst R f Z))

/-- The second coordinate of a cochain into the mapping cocone is, up to sign, its composition with
the filling cochain of the cocone triangle. -/
theorem dgComp_linearHomComplexMappingCoconeIso_hom_f_coh {γ : DGHom R (-1) (mappingCocone f) Y}
    (hγ : (mappingCoconeTriangle R f).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ)
    (n m : ℤ) (hm : n + -1 = m) (z : (mappingCocone (linearHomComplexPostcomp R Z f)).X n) :
    dgComp R (((linearHomComplexMappingCoconeIso R f Z).hom.f n).hom z : DGHom R n Z _) γ hm =
      m.negOnePow • ((mappingCocone.snd (linearHomComplexPostcomp R Z f)).v n m hm).hom z := by
  obtain rfl : n = m + 1 := by omega
  rw [eq_neg_snd hγ, dgComp_linearHomComplex, mul_neg_one, Int.negOnePow_neg, Int.negOnePow_succ,
    Cochain.comp_neg, Units.neg_smul, smul_neg, neg_neg]
  exact congrArg (m.negOnePow • ·) (linearHomComplexMappingCoconeIso_hom_f_comp_snd R f Z _ m hm z)

/-! ### The Hom complex out of the mapping cocone -/

/-- On the `Hom(X, Z)` summand, the inverse comparison for the Hom complex out of the mapping cocone
is composition with the edge from the mapping cocone to `X` in the cocone triangle. -/
theorem linearHomComplexMappingCoconePrecompIso_inv_f_inr_eq_dgComp
    {e : dgCycles R (mappingCocone f) X}
    (he : (dgNerve R (CochainComplex C ℤ)).δ 2 (mappingCoconeTriangle R f) =
      DGNerve.Simplex.edge e) (n : ℤ) (a : DGHom R n X Z) :
    ((linearHomComplexMappingCoconePrecompIso R f Z).inv.f n).hom
        (((mappingCone.inr (linearHomComplexPrecomp R f Z)).f n).hom a) =
      dgComp R e.val a (zero_add n) := by
  rw [eq_fst he, dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul]
  have h := (Iso.eq_comp_inv _).2
    (linearHomComplexPrecomp_fst_comp_linearHomComplexMappingCoconePrecompIso_hom R f Z)
  exact (congrArg (fun g ↦ (g.f n).hom a) h.symm).trans
    (linearHomComplexPrecomp_f_apply (mappingCocone.fst f) Z n a)

/-- On the shifted `Hom(Y, Z)` summand (the source of precomposition by `f`), the inverse comparison
for the Hom complex out of the mapping cocone is composition with the filling cochain of the cocone
triangle. -/
theorem linearHomComplexMappingCoconePrecompIso_inv_f_inl_eq_dgComp
    {γ : DGHom R (-1) (mappingCocone f) Y}
    (hγ : (mappingCoconeTriangle R f).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ)
    (n m : ℤ) (hm : m + -1 = n) (b : DGHom R m Y Z) :
    ((linearHomComplexMappingCoconePrecompIso R f Z).inv.f n).hom
        (((mappingCone.inl (linearHomComplexPrecomp R f Z)).v m n hm).hom b) =
      dgComp R γ b (by omega) := by
  obtain rfl : m = n + 1 := by omega
  rw [eq_neg_snd hγ, dgComp_linearHomComplex, neg_one_mul, Int.negOnePow_neg, Int.negOnePow_succ,
    Cochain.neg_comp, Units.neg_smul, smul_neg, neg_neg]
  exact linearHomComplexMappingCoconePrecompIso_inv_f_inl R f Z n _ hm b

/-! ### Naturality in strictly commuting squares -/

section Naturality

variable [HasBinaryBiproducts C] {X₁ Y₁ X₂ Y₂ : CochainComplex C ℤ} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
  {a : X₁ ⟶ X₂} {b : Y₁ ⟶ Y₂} (comm : f₁ ≫ b = a ≫ f₂)

/-- The edges `Y ⟶ mappingCone f` of the cone triangles commute with the map of mapping cones
induced by a commuting square. -/
theorem dgComp_edge_mappingCone_map {e₁ : dgCycles R Y₁ (mappingCone f₁)}
    {e₂ : dgCycles R Y₂ (mappingCone f₂)}
    (he₁ : (dgNerve R (CochainComplex C ℤ)).δ 0 (mappingConeTriangle R f₁) =
      DGNerve.Simplex.edge e₁)
    (he₂ : (dgNerve R (CochainComplex C ℤ)).δ 0 (mappingConeTriangle R f₂) =
      DGNerve.Simplex.edge e₂) :
    dgComp R e₁.val (cochainHomLinearEquivDGCycles R _ _ (mappingCone.map f₁ f₂ a b comm)).val
        (add_zero 0) =
      dgComp R (cochainHomLinearEquivDGCycles R _ _ b).val e₂.val (zero_add 0) := by
  rw [eq_inr he₁, eq_inr he₂]
  simp only [cochainHomLinearEquivDGCycles_apply_coe, dgComp_linearHomComplex, mul_zero,
    Int.negOnePow_zero, one_smul]
  refine Cochain.ext₀ _ _ fun p ↦ ?_
  simp

/-- The filling cochains of the cone triangles commute with the map of mapping cones induced by a
commuting square. -/
theorem dgComp_coh_mappingCone_map {γ₁ : DGHom R (-1) X₁ (mappingCone f₁)}
    {γ₂ : DGHom R (-1) X₂ (mappingCone f₂)}
    (hγ₁ : (mappingConeTriangle R f₁).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ₁)
    (hγ₂ : (mappingConeTriangle R f₂).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ₂) :
    dgComp R γ₁ (cochainHomLinearEquivDGCycles R _ _ (mappingCone.map f₁ f₂ a b comm)).val
        (add_zero (-1)) =
      dgComp R (cochainHomLinearEquivDGCycles R _ _ a).val γ₂ (zero_add (-1)) := by
  rw [eq_inl hγ₁, eq_inl hγ₂]
  simp only [cochainHomLinearEquivDGCycles_apply_coe, dgComp_linearHomComplex, mul_zero, zero_mul,
    Int.negOnePow_zero, one_smul]
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  simp

/-- The edges `mappingCocone f ⟶ X` of the cocone triangles commute with the map of mapping cocones
induced by a commuting square. -/
theorem dgComp_mappingCocone_map_edge {e₁ : dgCycles R (mappingCocone f₁) X₁}
    {e₂ : dgCycles R (mappingCocone f₂) X₂}
    (he₁ : (dgNerve R (CochainComplex C ℤ)).δ 2 (mappingCoconeTriangle R f₁) =
      DGNerve.Simplex.edge e₁)
    (he₂ : (dgNerve R (CochainComplex C ℤ)).δ 2 (mappingCoconeTriangle R f₂) =
      DGNerve.Simplex.edge e₂) :
    dgComp R (cochainHomLinearEquivDGCycles R (mappingCocone f₁) (mappingCocone f₂)
          ((mappingCone.map f₁ f₂ a b comm)⟦(-1 : ℤ)⟧')).val e₂.val (zero_add 0) =
      dgComp R e₁.val (cochainHomLinearEquivDGCycles R _ _ a).val (add_zero 0) := by
  -- The shifted cone map is typed between shifted cones, which are the mapping cocones only up to
  -- unfolding; `ψ` is typed between mapping cocones.
  have key (ψ : mappingCocone f₁ ⟶ mappingCocone f₂)
      (h : ψ ≫ mappingCocone.fst f₂ = mappingCocone.fst f₁ ≫ a) :
      dgComp R (cochainHomLinearEquivDGCycles R _ _ ψ).val e₂.val (zero_add 0) =
        dgComp R e₁.val (cochainHomLinearEquivDGCycles R _ _ a).val (add_zero 0) := by
    rw [eq_fst he₁, eq_fst he₂]
    simp only [cochainHomLinearEquivDGCycles_apply_coe, dgComp_linearHomComplex, mul_zero,
      Int.negOnePow_zero, one_smul]
    rw [← Cochain.ofHom_comp, ← Cochain.ofHom_comp, h]
  exact key _ (mappingCocone.shiftFunctor_map_mappingCone_map_comp_fst f₁ f₂ a b comm)

/-- The filling cochains of the cocone triangles commute with the map of mapping cocones induced by
a commuting square. -/
theorem dgComp_mappingCocone_map_coh {γ₁ : DGHom R (-1) (mappingCocone f₁) Y₁}
    {γ₂ : DGHom R (-1) (mappingCocone f₂) Y₂}
    (hγ₁ : (mappingCoconeTriangle R f₁).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ₁)
    (hγ₂ : (mappingCoconeTriangle R f₂).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ₂) :
    dgComp R (cochainHomLinearEquivDGCycles R (mappingCocone f₁) (mappingCocone f₂)
          ((mappingCone.map f₁ f₂ a b comm)⟦(-1 : ℤ)⟧')).val γ₂ (zero_add (-1)) =
      dgComp R γ₁ (cochainHomLinearEquivDGCycles R _ _ b).val (add_zero (-1)) := by
  -- As in `dgComp_mappingCocone_map_edge`, `ψ` is typed between mapping cocones.
  have key (ψ : mappingCocone f₁ ⟶ mappingCocone f₂)
      (h : (Cochain.ofHom ψ).comp (mappingCocone.snd f₂) (zero_add (-1)) =
        (mappingCocone.snd f₁).comp (Cochain.ofHom b) (add_zero (-1))) :
      dgComp R (cochainHomLinearEquivDGCycles R _ _ ψ).val γ₂ (zero_add (-1)) =
        dgComp R γ₁ (cochainHomLinearEquivDGCycles R _ _ b).val (add_zero (-1)) := by
    rw [eq_neg_snd hγ₁, eq_neg_snd hγ₂]
    simp only [cochainHomLinearEquivDGCycles_apply_coe, dgComp_linearHomComplex, mul_zero, zero_mul,
      Int.negOnePow_zero, one_smul, Cochain.comp_neg, Cochain.neg_comp, h]
  exact key _ (mappingCocone.ofHom_shiftFunctor_map_mappingCone_map_comp_snd f₁ f₂ a b comm)

end Naturality

/-! ### The cone of an identity, and the cones of maps from and to a zero complex -/

section Checks

variable (R) in
/-- The mapping cone of an identity is a zero vertex of the dg nerve of complexes. -/
theorem isZeroVertex_mappingCone_id (K : CochainComplex C ℤ) [HasHomotopyCofiber (𝟙 K)] :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm (mappingCone (𝟙 K))) :=
  isZeroVertex_cochainComplex_of_homotopy_id_zero R
    (homotopyCofiber.homotopyToZeroOfId K fun j ↦ ⟨j - 1, by simp⟩)

variable (R) in
/-- The mapping cocone of an identity is a zero vertex of the dg nerve of complexes. -/
theorem isZeroVertex_mappingCocone_id (K : CochainComplex C ℤ) [HasHomotopyCofiber (𝟙 K)] :
    (dgNerve R (CochainComplex C ℤ)).IsZeroVertex
      ((dgNerveEquiv R (CochainComplex C ℤ)).symm (mappingCocone (𝟙 K))) :=
  -- The shifted homotopy is typed on the shifted cone `(mappingCone (𝟙 K))⟦-1⟧`, which is
  -- `mappingCocone (𝟙 K)` only up to unfolding.
  isZeroVertex_cochainComplex_of_homotopy_id_zero R
    (((Homotopy.ofEq (CategoryTheory.Functor.map_id _ _).symm).trans
      (Homotopy.shift (K := mappingCone (𝟙 K)) (L := mappingCone (𝟙 K))
        (homotopyCofiber.homotopyToZeroOfId K fun j ↦ ⟨j - 1, by simp⟩) (-1))).trans
        (Homotopy.ofEq (Functor.map_zero _ _ _)))

/-- If `K` is zero, the edge from `L` to the mapping cone of `g : K ⟶ L` in the cone triangle is an
equivalence. -/
theorem isEquivalence_edgeMk_inr_of_isZero {K L : CochainComplex C ℤ} (hK : IsZero K) (g : K ⟶ L)
    [HasHomotopyCofiber g] :
    (edgeMk R (CochainComplex C ℤ)
      (cochainHomLinearEquivDGCycles R _ _ (mappingCone.inr g))).IsEquivalence := by
  have := mappingCone.isIso_inr_of_isZero g hK
  rw [isEquivalence_edgeMk_cochainComplex_iff]
  infer_instance

variable [HasBinaryBiproducts C]

/-- If `L` is zero, the third morphism of the mapping cone triangle of `g : K ⟶ L` is an equivalence
from the mapping cone to the cochain shift `K⟦1⟧`. -/
theorem isEquivalence_edgeMk_triangle_mor₃_of_isZero {K L : CochainComplex C ℤ} (hL : IsZero L)
    (g : K ⟶ L) :
    (edgeMk R (CochainComplex C ℤ) (cochainHomLinearEquivDGCycles R _ _
      (mappingCone.triangle g).mor₃)).IsEquivalence := by
  have := mappingCone.isIso_triangle_mor₃_of_isZero g hL
  rw [isEquivalence_edgeMk_cochainComplex_iff]
  infer_instance

/-- The third morphism of the mapping cone triangle carries the filling cochain of the cone triangle
to minus the degree `-1` cochain from `K` to `K⟦1⟧` given by the identity. -/
theorem dgComp_coh_triangle_mor₃ {K L : CochainComplex C ℤ} {g : K ⟶ L}
    {γ : DGHom R (-1) K (mappingCone g)}
    (hγ : (mappingConeTriangle R g).coh 0 2 {1} (-1) (by decide) (by decide) (by simp) ≍ γ) :
    dgComp R γ (cochainHomLinearEquivDGCycles R _ _ (mappingCone.triangle g).mor₃).val
        (add_zero (-1)) =
      -(Cochain.ofHom (𝟙 K)).rightShift 1 (-1) (by omega) := by
  rw [eq_inl hγ, cochainHomLinearEquivDGCycles_apply_coe, dgComp_linearHomComplex, mul_zero,
    Int.negOnePow_zero, one_smul]
  exact mappingCone.inl_comp_triangle_mor₃ g

end Checks

end TauCeti.dgNerve
