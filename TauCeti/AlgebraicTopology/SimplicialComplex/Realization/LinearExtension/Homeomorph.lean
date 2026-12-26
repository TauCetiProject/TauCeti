/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PL.Coords
public import TauCeti.Topology.PL.Simplicial

/-!
# Realizations identified by linear embeddings with one image

Let `K` and `L` be abstract simplicial complexes on finite vertex types and let `p : ι → E` and
`q : κ → E` be vertex data in a finite-dimensional real normed space whose linear extensions
`K.linearExtension p : |K| → E` and `L.linearExtension q : |L| → E` are injective with the same
image. Both are closed embeddings of compact realizations, so `(L.linearExtension q)⁻¹ ∘
K.linearExtension p` is a homeomorphism `|K| ≃ₜ |L|`
(`AbstractSimplicialComplex.linearExtensionHomeomorph`). It is piecewise linear in both directions
when read in the barycentric coordinate spaces `ι → ℝ` and `κ → ℝ`
(`AbstractSimplicialComplex.exists_isPLOn_linearExtensionHomeomorph`): the forward formula is a
linear map followed by a left inverse of the injective linear map of the coordinate complex of
`L`, which is piecewise affine on its image
(`Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn`). So it is a bi-PL
homeomorphism (`AbstractSimplicialComplex.isPLHomeomorph_linearExtensionHomeomorph`).

Simplicial isomorphisms are the case `E = κ → ℝ`, with `q` the standard basis and `p` the basis
vectors of the vertex images. In general the two complexes need not be isomorphic: the vertex
data may triangulate one polyhedron of `E` in two different ways.

## Main declarations

* `AbstractSimplicialComplex.linearExtensionHomeomorph hp hq h : Realization K ≃ₜ Realization L`,
  characterized by `linearExtension_linearExtensionHomeomorph`.
* `AbstractSimplicialComplex.linearExtensionHomeomorph_symm`: the inverse is the same
  construction with the roles exchanged.
* `AbstractSimplicialComplex.exists_isPLOn_linearExtensionHomeomorph`: the homeomorphism and its
  inverse have coordinate formulas that are piecewise linear on the realized polyhedra.
* `AbstractSimplicialComplex.isPLHomeomorph_linearExtensionHomeomorph`: the homeomorphism is
  bi-PL.
* `AbstractSimplicialComplex.plHomeomorphic_of_linearExtension`: the two complexes are
  `PLHomeomorphic`.

## References

* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapters 1–2.
-/

public section

noncomputable section

open Set Function TauCeti

namespace AbstractSimplicialComplex

variable {ι κ E : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
  {p : ι → E} {q : κ → E}

section Formula

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι] [Finite κ] [FiniteDimensional ℝ E]

/-- A map of realizations that lies over a linear embedding of the target is piecewise linear in
barycentric coordinates: if `L.linearExtension q` is injective and `f` satisfies
`L.linearExtension q ∘ f = K.linearExtension p`, then the coordinates of `f x` are given by a
formula that is piecewise linear on the coordinate polyhedron of `K`. Neither `f` nor `p` needs
to be injective. -/
theorem exists_isPLOn_of_linearExtension_comp_eq (hq : Injective (L.linearExtension q))
    {f : Realization K → Realization L}
    (hf : ∀ x, L.linearExtension q (f x) = K.linearExtension p x) :
    ∃ F : (ι → ℝ) → (κ → ℝ), IsPLOn F (range fun x : Realization K => (x.val : ι → ℝ)) ∧
      ∀ x, F (x.val : ι → ℝ) = (f x).val := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  -- The ambient linear maps of the two linear extensions.
  let Φ : (ι → ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ p)
  let Ψ : (κ → ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ q)
  have hΦ (x : Realization K) : Φ (x.val : ι → ℝ) = K.linearExtension p x := by
    simp [Φ, linearExtension_apply, Fintype.linearCombination_apply,
      Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hΨ (y : Realization L) : Ψ (y.val : κ → ℝ) = L.linearExtension q y := by
    simp [Ψ, linearExtension_apply, Fintype.linearCombination_apply,
      Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  -- A left inverse of `Ψ` on the coordinate polyhedron of `L`.
  let g : E → κ → ℝ := extend (L.linearExtension q) (fun y => (y.val : κ → ℝ)) 0
  have hg (y : Realization L) : g (L.linearExtension q y) = y.val := hq.extend_apply _ _ y
  obtain ⟨J, hJfin, hJ⟩ := L.exists_space_eq_range_coe
  have hleft : LeftInvOn g Ψ J.space := by
    rw [hJ]
    rintro _ ⟨y, rfl⟩
    rw [hΨ, hg]
  have hpa := Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn hJfin
    (isPLOn_continuousAffineMap Ψ.toContinuousAffineMap _) hleft
  refine ⟨g ∘ Φ, hpa.isPLOn.comp (isPLOn_continuousAffineMap Φ.toContinuousAffineMap _) ?_,
    fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨((f x).val : κ → ℝ), hJ ▸ mem_range_self (f x), ?_⟩
    simp only [ContinuousLinearMap.coe_toContinuousAffineMap, hΨ, hΦ, hf]
  · simp only [comp_apply, hΦ, ← hf, hg]

end Formula

section Homeomorph

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- An injective linear extension of vertex data is a closed embedding of the compact realization
of a complex on a finite vertex type. -/
theorem isClosedEmbedding_linearExtension [Finite ι] (hp : Injective (K.linearExtension p)) :
    Topology.IsClosedEmbedding (K.linearExtension p) :=
  (continuous_linearExtension p).isClosedEmbedding hp

variable [Finite ι] [Finite κ] (hp : Injective (K.linearExtension p))
  (hq : Injective (L.linearExtension q))
  (h : range (K.linearExtension p) = range (L.linearExtension q))

/-- **The homeomorphism of realizations given by linear embeddings with one image.** For
injective linear extensions `K.linearExtension p` and `L.linearExtension q` with the same image,
this is `(L.linearExtension q)⁻¹ ∘ K.linearExtension p`. It is a homeomorphism because both are
closed embeddings of compact realizations. -/
def linearExtensionHomeomorph : Realization K ≃ₜ Realization L :=
  ((isClosedEmbedding_linearExtension hp).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr h)).trans
      (isClosedEmbedding_linearExtension hq).isEmbedding.toHomeomorph.symm

/-- The homeomorphism lies over the two linear embeddings. -/
@[simp]
theorem linearExtension_linearExtensionHomeomorph (x : Realization K) :
    L.linearExtension q (linearExtensionHomeomorph hp hq h x) = K.linearExtension p x := by
  rw [linearExtensionHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply,
    ← (isClosedEmbedding_linearExtension hq).isEmbedding.toHomeomorph_apply_coe,
    Homeomorph.apply_symm_apply, Homeomorph.setCongr_apply,
    Topology.IsEmbedding.toHomeomorph_apply_coe]

/-- The homeomorphism is characterized by lying over the two linear embeddings. -/
theorem linearExtensionHomeomorph_eq_iff {x : Realization K} {y : Realization L} :
    linearExtensionHomeomorph hp hq h x = y ↔ L.linearExtension q y = K.linearExtension p x :=
  ⟨fun hxy => hxy ▸ linearExtension_linearExtensionHomeomorph hp hq h x,
    fun hxy => hq ((linearExtension_linearExtensionHomeomorph hp hq h x).trans hxy.symm)⟩

/-- The inverse homeomorphism is the same construction with the roles of the complexes
exchanged. -/
@[simp]
theorem linearExtensionHomeomorph_symm :
    (linearExtensionHomeomorph hp hq h).symm = linearExtensionHomeomorph hq hp h.symm := by
  ext1 y
  rw [Homeomorph.symm_apply_eq, eq_comm, linearExtensionHomeomorph_eq_iff,
    linearExtension_linearExtensionHomeomorph]

end Homeomorph

section PL

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι] [Finite κ]
  (hp : Injective (K.linearExtension p)) (hq : Injective (L.linearExtension q))
  (h : range (K.linearExtension p) = range (L.linearExtension q))

/-- **Linear embeddings with one image give a PL homeomorphism.** Read in barycentric
coordinates, `linearExtensionHomeomorph` and its inverse have formulas that are piecewise linear
on the coordinate polyhedra of `K` and `L`. -/
theorem exists_isPLOn_linearExtensionHomeomorph :
    ∃ F : (ι → ℝ) → (κ → ℝ), ∃ G : (κ → ℝ) → (ι → ℝ),
      IsPLOn F (range fun x : Realization K => (x.val : ι → ℝ)) ∧
      IsPLOn G (range fun y : Realization L => (y.val : κ → ℝ)) ∧
      (∀ x, F (x.val : ι → ℝ) = (linearExtensionHomeomorph hp hq h x).val) ∧
      ∀ y, G (y.val : κ → ℝ) = ((linearExtensionHomeomorph hp hq h).symm y).val := by
  obtain ⟨F, hF, hFe⟩ := exists_isPLOn_of_linearExtension_comp_eq hq
    (linearExtension_linearExtensionHomeomorph hp hq h)
  obtain ⟨G, hG, hGe⟩ := exists_isPLOn_of_linearExtension_comp_eq hp
    (linearExtension_linearExtensionHomeomorph hq hp h.symm)
  exact ⟨F, G, hF, hG, hFe, fun y => by rw [linearExtensionHomeomorph_symm, hGe]⟩

/-- **Linear embeddings with one image give a bi-PL homeomorphism**: `linearExtensionHomeomorph`
and its inverse are PL in barycentric coordinates on the whole realization. -/
theorem isPLHomeomorph_linearExtensionHomeomorph :
    TauCeti.AbstractSimplicialComplex.IsPLHomeomorph (linearExtensionHomeomorph hp hq h) := by
  obtain ⟨F, G, hF, hG, hFe, hGe⟩ := exists_isPLOn_linearExtensionHomeomorph hp hq h
  rw [← image_univ] at hF hG
  exact TauCeti.AbstractSimplicialComplex.isPLHomeomorph_iff.mpr
    ⟨TauCeti.AbstractSimplicialComplex.isPLOnCoords_iff.mpr ⟨F, hF, fun x _ => hFe x⟩,
      TauCeti.AbstractSimplicialComplex.isPLOnCoords_iff.mpr ⟨G, hG, fun y _ => hGe y⟩⟩

include hp hq h in
/-- **Linear embeddings with one image give PL homeomorphic complexes.** Two complexes on finite
vertex types whose vertex data in a finite-dimensional real normed space have injective linear
extensions with the same image are `PLHomeomorphic`, by `linearExtensionHomeomorph`. -/
theorem plHomeomorphic_of_linearExtension :
    PreAbstractSimplicialComplex.PLHomeomorphic K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex :=
  (isPLHomeomorph_linearExtensionHomeomorph hp hq h).plHomeomorphic

end PL

end AbstractSimplicialComplex
