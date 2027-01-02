/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex
public import TauCeti.Geometry.Manifold.DeRham.Functor

/-!
# The de Rham bicomplex of a simplicial manifold

For a simplicial manifold `X`, the differential forms on its levels form a bicomplex with terms
`Ω^q(X_p)`, studied by Bott, Shulman and Stasheff: the vertical differential is the exterior
derivative, and the horizontal one is the alternating sum `∑ᵢ (-1)ⁱ δᵢ^*` of the pullbacks along the
faces. With the signs of Mathlib's `HomologicalComplex₂.total`, the differential of its total
complex is `d_h + (-1)^p d_v` on `Ω^q(X_p)` (`HomologicalComplex₂.ιTotal_total_d_up`).

The simplicial manifolds here have all their levels modelled on one model with corners, as does the
nerve of an étale groupoid.

## Main definitions and results

* `TauCeti.simplicialDeRhamBicomplex`: the de Rham bicomplex of a simplicial manifold.
* `TauCeti.simplicialDeRhamBicomplexXIso`, `TauCeti.simplicialDeRhamBicomplexXXIso`: its columns are
  the de Rham complexes of the levels, and its terms are spaces of smooth forms.
* `TauCeti.SmoothForm.faceSum`: the alternating sum of the face pullbacks, on forms with values in
  any normed space.
* `TauCeti.simplicialDeRhamBicomplex_d`: the horizontal differential as a map between de Rham
  complexes.
* `TauCeti.simplicialDeRhamBicomplex_X_d`, `TauCeti.simplicialDeRhamBicomplex_d_f_inv_apply`: the
  vertical and horizontal differentials in terms of forms.
* `TauCeti.simplicialDeRhamBicomplex_d_f_inv_apply_eq_zero_iff`: the kernel of the horizontal
  differential.

## References

* R. Bott, H. Shulman, J. Stasheff, *On the de Rham theory of certain classifying spaces*,
  Adv. Math. **20** (1976), 43–56.
-/

public noncomputable section

open CategoryTheory Opposite Simplicial
open scoped Manifold ContDiff

namespace TauCeti

universe w uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

variable {I} (X : SimplicialObject (ModelWithCorners.MfldCat.{w} I ∞))

/-- **The de Rham bicomplex of a simplicial manifold** `X`: the column of index `p` is the de Rham
complex of the manifold of `p`-simplices, and the horizontal differential is the alternating sum of
the maps induced by the faces. It is the alternating coface map complex of the cosimplicial complex
obtained by applying the de Rham complex to `X`. -/
def simplicialDeRhamBicomplex :
    HomologicalComplex₂ (ModuleCat.{max uE w} ℝ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj (X.rightOp ⋙ deRhamFunctor I)

/-- The column of index `p` of the de Rham bicomplex is the de Rham complex of the manifold of
`p`-simplices. -/
def simplicialDeRhamBicomplexXIso (p : ℕ) :
    (simplicialDeRhamBicomplex X).X p ≅ deRhamComplex I (X _⦋p⦌) :=
  Iso.refl _

/-- The term of bidegree `(p, q)` of the de Rham bicomplex is the space of smooth `q`-forms on the
manifold of `p`-simplices. -/
def simplicialDeRhamBicomplexXXIso (p q : ℕ) :
    ((simplicialDeRhamBicomplex X).X p).X q ≅ ModuleCat.of ℝ (SmoothForm I (X _⦋p⦌) ℝ q) :=
  (HomologicalComplex.eval _ _ q).mapIso (simplicialDeRhamBicomplexXIso X p) ≪≫
    deRhamComplexXIso I q

/-- The identification of the terms of the de Rham bicomplex with spaces of forms goes through the
identification of its columns with de Rham complexes. -/
@[reassoc]
theorem simplicialDeRhamBicomplexXXIso_hom (p q : ℕ) :
    (simplicialDeRhamBicomplexXXIso X p q).hom =
      (simplicialDeRhamBicomplexXIso X p).hom.f q ≫ (deRhamComplexXIso I q).hom :=
  (rfl)

/-- The inverse identification of spaces of forms with the terms of the de Rham bicomplex goes
through the identification of de Rham complexes with its columns. -/
@[reassoc]
theorem simplicialDeRhamBicomplexXXIso_inv (p q : ℕ) :
    (simplicialDeRhamBicomplexXXIso X p q).inv =
      (deRhamComplexXIso I q).inv ≫ (simplicialDeRhamBicomplexXIso X p).inv.f q :=
  (rfl)

/-- The vertical differential of the de Rham bicomplex is the exterior derivative. -/
@[reassoc]
theorem simplicialDeRhamBicomplex_X_d (p q : ℕ) :
    ((simplicialDeRhamBicomplex X).X p).d q (q + 1) ≫
        (simplicialDeRhamBicomplexXXIso X p (q + 1)).hom =
      (simplicialDeRhamBicomplexXXIso X p q).hom ≫ ModuleCat.ofHom (mextDerivₗ I (F := ℝ) q) := by
  rw [simplicialDeRhamBicomplexXXIso_hom, simplicialDeRhamBicomplexXXIso_hom,
    ← HomologicalComplex.Hom.comm_assoc, deRhamComplex_d, Category.assoc]

namespace SmoothForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℕ}

/-- The alternating sum `∑ᵢ (-1)ⁱ δᵢ^*` of the pullbacks along the faces of a simplicial manifold,
from forms on `p`-simplices to forms on `(p + 1)`-simplices. -/
def faceSum (p : ℕ) : SmoothForm I (X _⦋p⦌) F q →ₗ[ℝ] SmoothForm I (X _⦋p + 1⦌) F q :=
  ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • mpullback (X.δ i) (X.δ i).hom.contMDiff

/-- The alternating sum of the face pullbacks of a form. -/
theorem faceSum_apply (p : ℕ) (φ : SmoothForm I (X _⦋p⦌) F q) :
    faceSum X p φ = ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
      mpullback (X.δ i) (X.δ i).hom.contMDiff φ := by
  simp [faceSum]

end SmoothForm

/-- The horizontal differential of the de Rham bicomplex, as a map between de Rham complexes, is the
alternating sum of the maps induced by the faces. -/
@[reassoc]
theorem simplicialDeRhamBicomplex_d (p : ℕ) :
    (simplicialDeRhamBicomplex X).d p (p + 1) ≫ (simplicialDeRhamBicomplexXIso X (p + 1)).hom =
      (simplicialDeRhamBicomplexXIso X p).hom ≫ ∑ i : Fin (p + 2),
        (-1 : ℤ) ^ (i : ℕ) • deRhamComplex.map (X.δ i) (X.δ i).hom.contMDiff := by
  -- The identifications of the columns with de Rham complexes are identities by definition.
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine (AlgebraicTopology.AlternatingCofaceMapComplex.obj_d_eq
    (X.rightOp ⋙ deRhamFunctor I) p).trans ?_
  simp only [CosimplicialObject.δ, Functor.comp_map, Functor.rightOp_map, Quiver.Hom.unop_op,
    deRhamFunctor_map, ← SimplicialObject.δ_def]
  -- The two sums agree; only the names of the source and target differ, `(deRhamFunctor I).obj _`
  -- and `deRhamComplex I _`, which are equal by `deRhamFunctor_obj`.
  rfl

/-- The horizontal differential of the de Rham bicomplex is the alternating sum of the pullbacks
along the faces. -/
theorem simplicialDeRhamBicomplex_d_f_inv_apply (p q : ℕ) (φ : SmoothForm I (X _⦋p⦌) ℝ q) :
    ((simplicialDeRhamBicomplex X).d p (p + 1)).f q
        ((simplicialDeRhamBicomplexXXIso X p q).inv φ) =
      (simplicialDeRhamBicomplexXXIso X (p + 1) q).inv (SmoothForm.faceSum X p φ) := by
  have hd : (simplicialDeRhamBicomplexXIso X p).inv ≫ (simplicialDeRhamBicomplex X).d p (p + 1) =
      (∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        deRhamComplex.map (X.δ i) (X.δ i).hom.contMDiff) ≫
          (simplicialDeRhamBicomplexXIso X (p + 1)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, simplicialDeRhamBicomplex_d]
  rw [simplicialDeRhamBicomplexXXIso_inv, simplicialDeRhamBicomplexXXIso_inv, ModuleCat.comp_apply,
    ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, hd,
    HomologicalComplex.comp_f, ModuleCat.comp_apply]
  congr 1
  simp only [HomologicalComplex.sum_f, HomologicalComplex.zsmul_f_apply, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, SmoothForm.faceSum_apply,
    map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _
    (deRhamComplex.map_f_inv_apply (X.δ i) (X.δ i).hom.contMDiff q φ)

/-- A form lies in the kernel of the horizontal differential of the de Rham bicomplex exactly when
the alternating sum of its face pullbacks vanishes. -/
theorem simplicialDeRhamBicomplex_d_f_inv_apply_eq_zero_iff (p q : ℕ)
    (φ : SmoothForm I (X _⦋p⦌) ℝ q) :
    ((simplicialDeRhamBicomplex X).d p (p + 1)).f q
        ((simplicialDeRhamBicomplexXXIso X p q).inv φ) = 0 ↔
      SmoothForm.faceSum X p φ = 0 := by
  rw [simplicialDeRhamBicomplex_d_f_inv_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  simpa using congrArg (simplicialDeRhamBicomplexXXIso X (p + 1) q).hom h

end TauCeti
