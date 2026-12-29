/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Grassmannian.Basic
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Basic
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Local sections of the projection from `GL_N` to a Grassmannian

Let `R` be a commutative ring and `S` a set of coordinates of `Rᴺ`. Write `F_S` for the coordinate
subspace of the vectors supported on `S`, and let `w` be a weight whose weight parabolic `P_w` is
the stabilizer of `F_S`: `w i < w j` exactly when `i ∉ S` and `j ∈ S`. The Grassmannian `Gr` of
quotients of `Rᴺ` of rank `#Sᶜ` represents the fppf quotient `GL_N / P_w`
(`TauCeti.GeneralLinear.fppfHomogeneousQuotientIsoGrassmannian`), and the projection
`GL_N ⟶ Gr` is `g ↦ g · F_S`. This file proves that the projection has a section over the
chart of `Gr` at any `#Sᶜ` vectors of a basis of `Rᴺ`. The charts at coordinate vectors cover `Gr`,
so the projection splits locally for the Zariski topology.

The section is an invertible matrix over the coordinate ring of the chart that carries `F_S` to
the universal point of the chart. It exists because every point of a chart at basis vectors is
`g · F_S` for some `g` (`Module.Basis.exists_grassmannianOrbitPoint_eq_of_mem_chart`).

## Main declarations

All declarations below are in the `TauCeti.GeneralLinear` namespace.

* `mapMulEquiv_left_comp_representedQuotientProjection_left_eq_toSchemeHom`: the projection
  sends `g` to the morphism classifying `g · F_S`.
* `exists_comp_representedQuotientProjection_left_eq_chartι`: **the projection has a section over
  each chart at basis vectors.**
* `generate_singleton_representedQuotientProjection_left_mem_zariskiTopology`: the projection
  generates a covering sieve for the Zariski topology.

## References

* M. Brion, *Lectures on the geometry of flag varieties*, §1.2, where the local triviality of
  `G ⟶ G/P` over the complex numbers follows Definition 1.2.4.
* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.7, for
  the Grassmannian and its standard charts.
-/

public section

open CategoryTheory AlgebraicGeometry CommHopfAlgCat Matrix Module Module.Grassmannian TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] {N : ℕ} (S : Finset (Fin N)) {α : Type*} [LinearOrder α]
  (w : Fin N → α) (hw : ∀ i j, w i < w j ↔ i ∉ S ∧ j ∈ S)

/-- The projection from `GL_N` to the Grassmannian representing `GL_N / P_w` sends a point `g` of
`GL_N` over `A` to the morphism classifying `g · F_S`. -/
@[reassoc (attr := simp)]
theorem mapMulEquiv_left_comp_representedQuotientProjection_left_eq_toSchemeHom
    {A : CommAlgCat.{u} R} (g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R N) A) :
    (Spec.mapMulEquiv g).left ≫ (representedQuotientProjection (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w)
        (fppfHomogeneousQuotientIsoGrassmannian R S w hw)).left =
      toSchemeHom (grassmannianOrbitPoint R S (pointsMulEquiv N g)) := by
  have h := mapMulEquiv_comp_representedQuotientProjection (coordinateHopfAlgebra R N)
    (weightParabolicDefiningHopfIdeal R w) (fppfHomogeneousQuotientIsoGrassmannian R S w hw) g
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    fppfHomogeneousQuotientIsoGrassmannian_hom,
    fppfHomogeneousQuotientProjection_comp_fppfHomogeneousQuotientToGrassmannian] at h
  exact (congrArg Over.Hom.left h).trans (grassmannianOrbitPoints_app_apply R S (.op (.op A)) g)

/-- **The projection from `GL_N` has a section over each chart at basis vectors.** Let
`b` be a basis of `Rᴺ` and `σ` a family of `#Sᶜ` indices. The projection from `GL_N` to the
Grassmannian representing `GL_N / P_w` has a section `s` over the chart at the vectors `b (σ i)`.
Both the projection and the chart are morphisms over `Spec R`, hence so is `s`. -/
theorem exists_comp_representedQuotientProjection_left_eq_chartι
    (b : Basis (Fin N) R (Fin N → R)) (σ : Fin Sᶜ.card → Fin N) :
    ∃ s : Spec (.of (ChartAlgebra R (b ∘ σ))) ⟶
        ((Spec (.of (coordinateHopfAlgebra R N))).asOver (Spec (.of R))).left,
      s ≫ (representedQuotientProjection (coordinateHopfAlgebra R N)
        (weightParabolicDefiningHopfIdeal R w)
        (fppfHomogeneousQuotientIsoGrassmannian R S w hw)).left = chartι R (b ∘ σ) := by
  -- lift the universal point `W` of the chart to a matrix `g` over its coordinate ring
  let A := ChartAlgebra R (b ∘ σ)
  let W := chartHomEquiv R (b ∘ σ) A (AlgHom.id R A)
  obtain ⟨g, hg⟩ := (b.baseChange A).exists_grassmannianOrbitPoint_eq_of_mem_chart (S := S) σ
    (W := W.val) (by simpa only [Function.comp_def, Basis.baseChange_apply] using W.property)
  refine ⟨(Spec.mapMulEquiv ((pointsMulEquiv (R := R) N).symm g)).left, ?_⟩
  refine (mapMulEquiv_left_comp_representedQuotientProjection_left_eq_toSchemeHom R S w hw
    (A := .of R A) _).trans ?_
  rw [MulEquiv.apply_symm_apply, hg]
  exact toSchemeHom_chartHomEquiv_id _

/-- **The projection from `GL_N` to the Grassmannian splits Zariski-locally.** The projection to the
Grassmannian representing `GL_N / P_w` generates a covering sieve for the Zariski topology: the
charts at the coordinate vectors are an open cover, and the projection has a section over each. -/
theorem generate_singleton_representedQuotientProjection_left_mem_zariskiTopology :
    Sieve.generate (.singleton (representedQuotientProjection (coordinateHopfAlgebra R N)
      (weightParabolicDefiningHopfIdeal R w)
      (fppfHomogeneousQuotientIsoGrassmannian R S w hw)).left) ∈
        Scheme.zariskiTopology (scheme R (Fin N → R) Sᶜ.card) := by
  let b := Pi.basisFun R (Fin N)
  let 𝒰 : (scheme R (Fin N → R) Sᶜ.card).OpenCover :=
    Scheme.Cover.mkOfCovers (Fin Sᶜ.card → Fin N) _ (fun σ ↦ chartι R (b ∘ σ))
      (exists_mem_range_chartι_comp b b.span_eq)
  refine Scheme.zariskiTopology.superset_covering ?_ 𝒰.mem_grothendieckTopology
  refine Sieve.ofArrows_le_iff.mpr fun σ ↦ ?_
  obtain ⟨s, hs⟩ := exists_comp_representedQuotientProjection_left_eq_chartι R S w hw b σ
  exact ⟨_, s, _, .mk, hs⟩

end TauCeti.GeneralLinear
