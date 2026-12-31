/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.Algebra.Homology.LinearYoneda

import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.Algebra.Homology.Homotopy

/-!
# Chain maps from K-projective complexes

A morphism in the derived category from a K-projective complex can be represented by a
chain map. This is the chain-level form of Mathlib's
`CochainComplex.IsKProjective.Qh_map_bijective`, and lets one form mapping cones of derived
morphisms using specified projective models. A chain map from a K-projective complex lifts
through any quasi-isomorphism up to homotopy
(`CochainComplex.IsKProjective.exists_homotopy_comp`).

A complex of projective objects indexed by `ℕ` that is zero in large degrees, extended by zero to a
complex indexed by `ℤ`, is K-projective (`CochainComplex.isKProjective_extend_embeddingUpNat`).

Bounded below chain complexes of projective objects, graded by `ℤ`, are K-projective after regrading
to cochain complexes (`ChainComplex.isKProjective_restriction_of_projective`). So a morphism between
two such complexes is a quasi-isomorphism if and only if it is a chain homotopy equivalence
(`ChainComplex.quasiIso_iff_homotopyEquivalences_of_projective`).

In a distinguished triangle with K-projective third term, the connecting morphism lifts to
a chain map whose mapping cocone represents the middle term
(`DerivedCategory.exists_iso_Q_obj_mappingCocone`).

A quasi-isomorphism between `ℕ`-graded chain complexes of projective objects is a chain homotopy
equivalence (Mathlib's `ChainComplex.quasiIso_iff_of_projective`), with forward map the given
quasi-isomorphism (`HomotopyEquiv.ofQuasiIsoOfProjective`). So the contravariant functor
`Hom(-, Y)` takes it to a cochain homotopy equivalence, and in particular to a quasi-isomorphism
(`ChainComplex.homotopyEquivalences_linearYonedaFunctor_map_of_projective`,
`ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective`). This is how a map of spaces
inducing isomorphisms on homology with projective chain coefficients is seen to induce
isomorphisms on cohomology with values in every coefficient object.
-/

public section

open CategoryTheory DerivedCategory

namespace CochainComplex.IsKProjective

variable {C : Type*} [Category* C] [Abelian C]

variable [HasDerivedCategory C] in
/-- Every derived morphism from a K-projective complex is represented by a chain map. -/
theorem Q_map_surjective (K L : CochainComplex C ℤ) [K.IsKProjective] :
    Function.Surjective (Q.map : (K ⟶ L) → (Q.obj K ⟶ Q.obj L)) := by
  intro f
  obtain ⟨g, hg⟩ := (Qh_map_bijective K ((HomotopyCategory.quotient _ _).obj L)).surjective
    ((quotientCompQhIso C).hom.app K ≫ f ≫ (quotientCompQhIso C).inv.app L)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨g, ?_⟩
  rw [← cancel_epi ((quotientCompQhIso C).hom.app K),
    ← quotientCompQhIso_hom_naturality, hg]
  simp

attribute [local instance] HasDerivedCategory.standard in
/-- A map from a K-projective complex lifts up to homotopy through a quasi-isomorphism. -/
theorem exists_homotopy_comp {K L M : CochainComplex C ℤ} [K.IsKProjective]
    (f : K ⟶ M) (q : L ⟶ M) [QuasiIso q] : ∃ s : K ⟶ L, Nonempty (Homotopy (s ≫ q) f) := by
  obtain ⟨s, hs⟩ := Q_map_surjective K L (Q.map f ≫ inv (Q.map q))
  refine ⟨s, ⟨HomotopyCategory.homotopyOfEq _ _ ((Qh_map_bijective K _).injective ?_)⟩⟩
  rw [← cancel_mono ((quotientCompQhIso C).hom.app M),
    quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality]
  rw [Functor.map_comp, hs, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end CochainComplex.IsKProjective

namespace DerivedCategory

open Pretriangulated CochainComplex

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- If `F` represents `Y` and `Y ⟶ Y' ⟶ G ⟶ Y⟦1⟧` is distinguished with `G` K-projective, the
connecting map lifts to a chain map `z : G ⟶ F⟦1⟧`. Its mapping cocone represents `Y'`, with
projection to `G` representing the second map of the triangle. -/
theorem exists_iso_Q_obj_mappingCocone {F G : CochainComplex C ℤ} [G.IsKProjective]
    {Y Y' : DerivedCategory C} (a : Q.obj F ≅ Y) {f : Y ⟶ Y'} {g : Y' ⟶ Q.obj G}
    {h : Q.obj G ⟶ Y⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang _) :
    ∃ (z : G ⟶ F⟦(1 : ℤ)⟧) (e : Q.obj (mappingCocone z) ≅ Y'),
      Q.map z ≫ (Q.commShiftIso (1 : ℤ)).hom.app F ≫ a.hom⟦(1 : ℤ)⟧' = h ∧
        e.hom ≫ g = Q.map (mappingCocone.fst z) := by
  -- Lift the connecting morphism to a chain map to form the extension.
  obtain ⟨z, hz⟩ := CochainComplex.IsKProjective.Q_map_surjective G (F⟦(1 : ℤ)⟧)
    (h ≫ a.inv⟦(1 : ℤ)⟧' ≫ (Q.commShiftIso (1 : ℤ)).inv.app F)
  let c : Q.obj (F⟦(1 : ℤ)⟧) ≅ Y⟦(1 : ℤ)⟧ :=
    (Q.commShiftIso (1 : ℤ)).app F ≪≫ (CategoryTheory.shiftFunctor _ (1 : ℤ)).mapIso a
  have hc : Q.map z ≫ c.hom = h := by simp [c, hz, ← Functor.map_comp]
  obtain ⟨e, he₁, he₂⟩ := complete_distinguished_triangle_morphism₁ _ _
    (mappingCocone_triangle_distinguished z) (rot_of_distTriang _ hT) (𝟙 (Q.obj G)) c.hom
    (hc.trans (Category.id_comp h).symm)
  have : IsIso e := isIso₁_of_isIso₂₃
    (Triangle.homMk _ _ e (𝟙 (Q.obj G)) c.hom he₁ (hc.trans (Category.id_comp h).symm) he₂)
    (mappingCocone_triangle_distinguished z) (rot_of_distTriang _ hT)
    (inferInstanceAs (IsIso (𝟙 (Q.obj G)))) (inferInstanceAs (IsIso c.hom))
  exact ⟨z, asIso e, by simpa [c] using hc, he₁.symm.trans (Category.comp_id _)⟩

end DerivedCategory

/-- The extension by zero to `ℤ` of a cochain complex of projective objects that is zero above
degree `n` is K-projective. -/
theorem CochainComplex.isKProjective_extend_embeddingUpNat {C : Type*} [Category* C] [Abelian C]
    {K : CochainComplex C ℕ} [∀ i, Projective (K.X i)] {n : ℕ}
    (hK : ∀ i, n < i → Limits.IsZero (K.X i)) :
    IsKProjective (K.extend ComplexShape.embeddingUpNat) :=
  have := isStrictlyLE_extend_embeddingUpNat hK
  isKProjective_of_projective _ n

namespace ChainComplex

open HomologicalComplex

/-- A bounded below chain complex of projective objects, regraded to a cochain complex by
`Kⁱ = K_(-i)`, is K-projective. -/
theorem isKProjective_restriction_of_projective {C : Type*} [Category* C] [Abelian C]
    (K : ChainComplex C ℤ) (a : ℤ) (hK : ∀ i < a, Limits.IsZero (K.X i))
    [∀ i, Projective (K.X i)] :
    CochainComplex.IsKProjective (K.restriction ComplexShape.embeddingUpIntDownInt) := by
  -- `embeddingUpIntDownInt.f i` is `-i` by definition.
  have hX (i : ℤ) : (K.restriction ComplexShape.embeddingUpIntDownInt).X i = K.X (-i) := rfl
  have : CochainComplex.IsStrictlyLE (K.restriction ComplexShape.embeddingUpIntDownInt) (-a) := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    rw [hX]
    exact hK (-i) (by lia)
  have (i : ℤ) : Projective ((K.restriction ComplexShape.embeddingUpIntDownInt).X i) := by
    rw [hX]
    infer_instance
  exact CochainComplex.isKProjective_of_projective _ (-a)

/-- A morphism between bounded below chain complexes of projective objects, graded by `ℤ`, is a
quasi-isomorphism if and only if it is a chain homotopy equivalence. For complexes graded by `ℕ`
this is Mathlib's `ChainComplex.quasiIso_iff_of_projective`. -/
theorem quasiIso_iff_homotopyEquivalences_of_projective {C : Type*} [Category* C] [Abelian C]
    {K L : ChainComplex C ℤ} {a b : ℤ} (hK : ∀ i < a, Limits.IsZero (K.X i))
    (hL : ∀ i < b, Limits.IsZero (L.X i)) [∀ i, Projective (K.X i)] [∀ i, Projective (L.X i)]
    (φ : K ⟶ L) : QuasiIso φ ↔ homotopyEquivalences C (.down ℤ) φ := by
  -- Regrade to cochain complexes along `i ↦ -i`, as Mathlib does for complexes graded by `ℕ`.
  have key (M : ChainComplex C ℤ) (c : ℤ) (hM : ∀ i < c, Limits.IsZero (M.X i))
      [∀ i, Projective (M.X i)] :
      CochainComplex.IsKProjective (M.extend ComplexShape.embeddingDownIntUpInt) := by
    have : CochainComplex.IsStrictlyLE (M.extend ComplexShape.embeddingDownIntUpInt) (-c) :=
      (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦ (hM (-i) (by lia)).of_iso
        (M.extendXIso ComplexShape.embeddingDownIntUpInt (by simp))
    exact CochainComplex.isKProjective_of_projective _ (-c)
  have := key K a hK
  have := key L b hL
  rw [← quasiIso_extendMap_iff _ ComplexShape.embeddingDownIntUpInt,
    CochainComplex.IsKProjective.quasiIso_iff, homotopyEquivalences_extendMap_iff]

variable {C : Type*} [Category* C] [Abelian C] {K L : ChainComplex C ℕ}
  [∀ n, Projective (K.X n)] [∀ n, Projective (L.X n)]

/-- A quasi-isomorphism `φ : K ⟶ L` of `ℕ`-graded chain complexes of projective objects, as a chain
homotopy equivalence with forward map `φ` (Mathlib's `ChainComplex.quasiIso_iff_of_projective`). -/
noncomputable def _root_.HomotopyEquiv.ofQuasiIsoOfProjective (φ : K ⟶ L) [QuasiIso φ] :
    HomotopyEquiv K L :=
  let h := (quasiIso_iff_of_projective φ).1 ‹_›
  h.choose.copy (Homotopy.ofEq h.choose_spec)

/-- The forward map of `HomotopyEquiv.ofQuasiIsoOfProjective φ` is `φ`. -/
@[simp]
theorem _root_.HomotopyEquiv.ofQuasiIsoOfProjective_hom (φ : K ⟶ L) [QuasiIso φ] :
    (HomotopyEquiv.ofQuasiIsoOfProjective φ).hom = φ := by
  rw [HomotopyEquiv.ofQuasiIsoOfProjective, HomotopyEquiv.copy_hom]

/-- The map induced on homology by the inverse of `HomotopyEquiv.ofQuasiIsoOfProjective φ` is the
inverse of the map induced by `φ`. -/
@[simp]
theorem _root_.HomotopyEquiv.homologyMap_ofQuasiIsoOfProjective_inv (φ : K ⟶ L) [QuasiIso φ]
    (n : ℕ) :
    homologyMap (HomotopyEquiv.ofQuasiIsoOfProjective φ).inv n = (asIso (homologyMap φ n)).inv := by
  simp only [HomotopyEquiv.homologyMap_inv, HomotopyEquiv.ofQuasiIsoOfProjective_hom, asIso_inv]

/-- A quasi-isomorphism `φ : K ⟶ L` of `ℕ`-graded chain complexes of projective objects induces a
cochain homotopy equivalence `Hom(L, Y) ⟶ Hom(K, Y)` by precomposition, for every object `Y`. -/
theorem homotopyEquivalences_linearYonedaFunctor_map_of_projective (φ : K ⟶ L) [QuasiIso φ]
    (k : Type*) [Ring k] [Linear k C] (Y : C) :
    homotopyEquivalences _ _ ((TauCeti.ChainComplex.linearYonedaFunctor k Y).map φ.op) :=
  TauCeti.ChainComplex.homotopyEquivalences_linearYonedaFunctor_map k Y
    ((quasiIso_iff_of_projective φ).1 ‹_›)

/-- A quasi-isomorphism `φ : K ⟶ L` of `ℕ`-graded chain complexes of projective objects induces a
quasi-isomorphism `Hom(L, Y) ⟶ Hom(K, Y)` by precomposition, for every object `Y`. -/
theorem quasiIso_linearYonedaFunctor_map_of_projective (φ : K ⟶ L) [QuasiIso φ]
    (k : Type*) [Ring k] [Linear k C] (Y : C) :
    QuasiIso ((TauCeti.ChainComplex.linearYonedaFunctor k Y).map φ.op) :=
  homotopyEquivalences_le_quasiIso _ _ _
    (homotopyEquivalences_linearYonedaFunctor_map_of_projective φ k Y)

end ChainComplex
