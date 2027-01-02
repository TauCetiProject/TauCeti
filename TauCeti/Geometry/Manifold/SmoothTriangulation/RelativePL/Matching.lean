/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Hom.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.Polyhedra
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.GeometricMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Refinement
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PL.Coords

/-!
# Common ordered refinements of a PL matching
-/

section

public section

noncomputable section

open Set Function

namespace Function.Embedding

variable {α β : Type*}

/-- An enumeration of the source of an embedding into a finite type extends to an
enumeration by natural numbers of the target. The source may be empty. -/
theorem exists_extension_nat [Finite β] (i : α ↪ β) (v : α ↪ ℕ) :
    ∃ w : β ↪ ℕ, ∀ x, w (i x) = 2 * v x := by
  classical
  let := Fintype.ofFinite β
  let e := Fintype.equivFin β
  let f (y : β) : ℕ :=
    if h : y ∈ range i then 2 * v (Classical.choose h) else 2 * (e y).val + 1
  have hinj : Injective f := by
    intro y z hyz
    by_cases hy : y ∈ range i <;> by_cases hz : z ∈ range i
    · have hval : v (Classical.choose hy) = v (Classical.choose hz) := by
        simp only [f, dite_eq_left hy, dite_eq_left hz] at hyz
        omega
      exact (Classical.choose_spec hy).symm.trans
        ((congrArg i (v.injective hval)).trans (Classical.choose_spec hz))
    · simp only [f, dite_eq_left hy, dite_eq_right hz] at hyz
      omega
    · simp only [f, dite_eq_right hy, dite_eq_left hz] at hyz
      omega
    · apply e.injective
      apply Fin.ext
      simp only [f, dite_eq_right hy, dite_eq_right hz] at hyz
      omega
  refine ⟨⟨f, hinj⟩, fun x => ?_⟩
  have hx : i x ∈ range i := mem_range_self x
  change f (i x) = _
  rw [show f (i x) = 2 * v (Classical.choose hx) by simp only [f, dite_eq_left hx],
    i.injective (Classical.choose_spec hx)]

/-- Both inclusions of finite matched vertex sets can be made order embeddings from one
common source order. -/
theorem exists_compatible_linearOrders {γ : Type*} [Finite α] [Finite β] [Finite γ]
    (i : α ↪ β) (j : α ↪ γ) :
    ∃ (a : LinearOrder α) (b : LinearOrder β) (c : LinearOrder γ),
      letI := a
      letI := b
      letI := c
      (∀ x y, i x ≤ i y ↔ x ≤ y) ∧ (∀ x y, j x ≤ j y ↔ x ≤ y) := by
  classical
  let := Fintype.ofFinite α
  let e := Fintype.equivFin α
  let v : α ↪ ℕ := ⟨fun x => (e x).val, fun _ _ h => e.injective (Fin.ext h)⟩
  obtain ⟨w, hw⟩ := i.exists_extension_nat v
  obtain ⟨w', hw'⟩ := j.exists_extension_nat v
  refine ⟨LinearOrder.lift' v v.injective, LinearOrder.lift' w w.injective,
    LinearOrder.lift' w' w'.injective, ?_, ?_⟩
  · intro x y
    change w (i x) ≤ w (i y) ↔ v x ≤ v y
    rw [hw, hw]
    omega
  · intro x y
    change w' (j x) ≤ w' (j y) ↔ v x ≤ v y
    rw [hw', hw']
    omega

end Function.Embedding

end

end

end

section

public section

open AbstractSimplicialComplex
open PreAbstractSimplicialComplex (SimplicialMap)

namespace TauCeti

variable {α β γ : Type*} [Finite α] [Finite β] [Finite γ] [dβ : DecidableEq β] [dγ : DecidableEq γ]
  {D : AbstractSimplicialComplex α} {J : AbstractSimplicialComplex β}
    {K : AbstractSimplicialComplex γ}

/-- Compatible orders preserve the realized inclusions even when the new linear orders
supply different decidable equality instances. -/
theorem exists_ordered_simplicial_match
    (f : D.toPreAbstractSimplicialComplex.SimplicialMap J.toPreAbstractSimplicialComplex)
    (g : D.toPreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (a : LinearOrder α) (b : LinearOrder β) (c : LinearOrder γ),
      letI : LE α := a.toLE
      letI : LE β := b.toLE
      letI : LE γ := c.toLE
      letI : DecidableEq β := b.toDecidableEq
      letI : DecidableEq γ := c.toDecidableEq
      ∃ (i : α ↪o β) (j : α ↪o γ)
        (hi : D.toPreAbstractSimplicialComplex.map i ≤ J.toPreAbstractSimplicialComplex)
        (hj : D.toPreAbstractSimplicialComplex.map j ≤ K.toPreAbstractSimplicialComplex),
        (SimplicialMap.ofMapLE i hi).realizationMap.toFun =
          (@SimplicialMap.realizationMap _ _ dβ D J f).toFun ∧
        (SimplicialMap.ofMapLE j hj).realizationMap.toFun =
          (@SimplicialMap.realizationMap _ _ dγ D K g).toFun := by
  let e : α ↪ β := ⟨f, hf⟩
  let e' : α ↪ γ := ⟨g, hg⟩
  obtain ⟨a, b, c, hab, hac⟩ := e.exists_compatible_linearOrders e'
  let : LE α := a.toLE
  let : LE β := b.toLE
  let : LE γ := c.toLE
  let i : α ↪o β := ⟨e, fun {x y} => hab x y⟩
  let j : α ↪o γ := ⟨e', fun {x y} => hac x y⟩
  have hf₀ := f.map_le
  have hg₀ := g.map_le
  have hfval (x : Realization D) : (f.realizationMap x).val = Finsupp.mapDomain i x.val :=
    f.realizationMap_val x
  have hgval (x : Realization D) : (g.realizationMap x).val = Finsupp.mapDomain j x.val :=
    g.realizationMap_val x
  let : DecidableEq β := b.toDecidableEq
  let : DecidableEq γ := c.toDecidableEq
  have hi : D.toPreAbstractSimplicialComplex.map i ≤ J.toPreAbstractSimplicialComplex := by
    change @PreAbstractSimplicialComplex.map _ _ b.toDecidableEq _ _ ≤ _
    rw [Subsingleton.elim b.toDecidableEq dβ]
    exact hf₀
  have hj : D.toPreAbstractSimplicialComplex.map j ≤ K.toPreAbstractSimplicialComplex := by
    change @PreAbstractSimplicialComplex.map _ _ c.toDecidableEq _ _ ≤ _
    rw [Subsingleton.elim c.toDecidableEq dγ]
    exact hg₀
  refine ⟨a, b, c, i, j, hi, hj, ?_, ?_⟩
  · funext x
    apply Subtype.ext
    exact (show ((SimplicialMap.ofMapLE i hi).realizationMap x).val =
      Finsupp.mapDomain i x.val by
      simpa only [SimplicialMap.coe_ofMapLE] using
        (SimplicialMap.ofMapLE i hi).realizationMap_val x).trans (hfval x).symm
  · funext x
    apply Subtype.ext
    exact (show ((SimplicialMap.ofMapLE j hj).realizationMap x).val =
      Finsupp.mapDomain j x.val by
      simpa only [SimplicialMap.coe_ofMapLE] using
        (SimplicialMap.ofMapLE j hj).realizationMap_val x).trans (hgval x).symm

end TauCeti

end

end

section

public section

noncomputable section

open Set Function _root_.AbstractSimplicialComplex
open PreAbstractSimplicialComplex (SimplicialMap)

namespace TauCeti.AbstractSimplicialComplex

attribute [local instance] Classical.decEq

variable {ι κ : Type*} [Finite ι] [Finite κ]
  {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}

omit [Finite ι] [Finite κ] in
private theorem injOn_and_mapsTo_coordinate_image
    {p : Realization K ≃ₜ Realization L} {S : Set (Realization K)}
    {f : (ι → ℝ) → (κ → ℝ)} (hfp : ∀ x ∈ S, f x.val = (p x).val) :
    InjOn f ((fun x : Realization K => (x.val : ι → ℝ)) '' S) ∧
      MapsTo f ((fun x : Realization K => (x.val : ι → ℝ)) '' S)
        (range fun x : Realization L => (x.val : κ → ℝ)) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ heq
    exact congrArg (fun z : Realization K => (z.val : ι → ℝ))
      (p.injective (injective_realization_coe L (by rwa [hfp x hx, hfp y hy] at heq)))
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨p x, (hfp x hx).symm⟩

/-- If a homeomorphism is coordinate PL on a finite polyhedron, the matched domains
embed simplicially in compatible geometric refinements of the two original complexes.
The maps into the original realizations read the actual comparison on that polyhedron. -/
theorem IsPLOnCoords.exists_matched_coordinate_refinements
    {p : Realization K ≃ₜ Realization L} {S : Set (Realization K)}
    (hp : IsPLOnCoords p S)
    {P : Geometry.SimplicialComplex ℝ (ι → ℝ)} (hPf : P.faces.Finite)
    (hP : P.space = (fun x : Realization K => (x.val : ι → ℝ)) '' S) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (J' : Geometry.SimplicialComplex ℝ (κ → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJ' : J'.IsSubdivision (L.imageComplex _ (injective_linearExtension_single L)))
      (hJf : J.faces.Finite) (hJ'f : J'.faces.Finite)
      (D : Geometry.SimplicialComplex ℝ (ι → ℝ)),
      D.faces.Finite ∧
        ∃ (i : SimplicialMap D.vertexScheme.toPreAbstractSimplicialComplex
              J.vertexScheme.toPreAbstractSimplicialComplex)
          (j : SimplicialMap D.vertexScheme.toPreAbstractSimplicialComplex
              J'.vertexScheme.toPreAbstractSimplicialComplex),
          Injective i ∧ Injective j ∧
            range (hJ.coordinateRealizationHomeomorph hJf ∘ i.realizationMap) = S ∧
            ∀ x, hJ'.coordinateRealizationHomeomorph hJ'f (j.realizationMap x) =
              p (hJ.coordinateRealizationHomeomorph hJf (i.realizationMap x)) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let _ : DecidableEq (ι → ℝ) := Classical.decEq _
  let _ : DecidableEq (κ → ℝ) := Classical.decEq _
  let C := K.imageComplex _ (injective_linearExtension_single K)
  let C' := L.imageComplex _ (injective_linearExtension_single L)
  have hC : C.space = range (fun x : Realization K => (x.val : ι → ℝ)) :=
    K.space_imageComplex_single
  have hC' : C'.space = range (fun x : Realization L => (x.val : κ → ℝ)) :=
    L.space_imageComplex_single
  have hCf : C.faces.Finite := finite_faces_imageComplex_iff.2 (toFinite _)
  have hC'f : C'.faces.Finite := finite_faces_imageComplex_iff.2 (toFinite _)
  obtain ⟨f, hf, hfp⟩ := isPLOnCoords_iff.mp hp
  rw [← hP] at hf
  obtain ⟨hi, hmap⟩ := injOn_and_mapsTo_coordinate_image hfp
  rw [← hP] at hi
  rw [← hP, ← hC'] at hmap
  have hPC : P.space ⊆ C.space := by rw [hP, hC]; exact image_subset_range _ _
  obtain ⟨J, J', D, hJ, hJ', hJf, hJ'f, hDP, hDJ, hDi, hDa, hTD⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_matched_subcomplexes hCf hC'f hPf hPC hf hi hmap
  let T := D.map f hDi hDa
  let _ : DecidableEq D.vertices := Classical.decEq D.vertices
  let _ : DecidableEq T.vertices := Classical.decEq T.vertices
  obtain ⟨g, g', hgg', hg'g, hg⟩ := D.exists_simplicial_realizationHomeomorph_map hDi hDa
  let i := Geometry.SimplicialComplex.vertexSchemeInclusion hDJ
  let j' := Geometry.SimplicialComplex.vertexSchemeInclusion hTD
  let j := j'.comp g
  have hleft : LeftInverse g' g := fun v => by
    rw [← SimplicialMap.comp_apply, hgg', SimplicialMap.id_apply]
  have hii : Injective i := by
    rw [Geometry.SimplicialComplex.coe_vertexSchemeInclusion]
    exact Set.inclusion_injective _
  have hji : Injective j := by
    rw [SimplicialMap.coe_comp, Geometry.SimplicialComplex.coe_vertexSchemeInclusion]
    exact (Set.inclusion_injective _).comp hleft.injective
  have hcoords (x : Realization D.vertexScheme) :
      ((hJ.coordinateRealizationHomeomorph hJf (i.realizationMap x)).val : ι → ℝ) =
        D.realizationToAmbient x := by
    rw [hJ.coe_coordinateRealizationHomeomorph_apply,
      Geometry.SimplicialComplex.realizationToAmbient_realizationMap_vertexSchemeInclusion]
  have hrange : range (hJ.coordinateRealizationHomeomorph hJf ∘ i.realizationMap) = S := by
    let c := fun z : Realization K => (z.val : ι → ℝ)
    apply Set.image_injective.mpr (injective_realization_coe K)
    change c '' range (hJ.coordinateRealizationHomeomorph hJf ∘ i.realizationMap) = c '' S
    rw [← hP, ← hDP.space_eq, ← D.range_realizationToAmbient, ← range_comp]
    exact congrArg Set.range (funext hcoords)
  refine ⟨J, J', hJ, hJ', hJf, hJ'f, D, hJf.subset hDJ, i, j, hii, hji, hrange, fun x => ?_⟩
  have hx : hJ.coordinateRealizationHomeomorph hJf (i.realizationMap x) ∈ S :=
    hrange ▸ mem_range_self x
  apply injective_realization_coe L
  change ((hJ'.coordinateRealizationHomeomorph hJ'f ((j'.comp g).realizationMap x)).val : κ → ℝ) =
    (p (hJ.coordinateRealizationHomeomorph hJf (i.realizationMap x))).val
  rw [hJ'.coe_coordinateRealizationHomeomorph_apply, SimplicialMap.realizationMap_comp,
    ContinuousMap.comp_apply,
    Geometry.SimplicialComplex.realizationToAmbient_realizationMap_vertexSchemeInclusion]
  have hgx := hg x
  rw [SimplicialMap.realizationHomeomorph_apply] at hgx
  rw [hgx, ← hcoords x, hfp _ hx]

end TauCeti.AbstractSimplicialComplex

end

end

end

section

public section

noncomputable section

open Set Function _root_.AbstractSimplicialComplex
open PreAbstractSimplicialComplex (SimplicialMap)

namespace TauCeti.AbstractSimplicialComplex

attribute [local instance] Classical.decEq

variable {ι κ : Type*} [Finite ι] [Finite κ]
  {K : _root_.AbstractSimplicialComplex ι} {L : _root_.AbstractSimplicialComplex κ}

/-- The same finite matched refinements can be given compatible vertex orders. The
ordered simplicial maps have exactly the original matched range and comparison. -/
theorem IsPLOnCoords.exists_ordered_matched_coordinate_refinements
    {p : Realization K ≃ₜ Realization L} {S : Set (Realization K)}
    (hp : IsPLOnCoords p S)
    {P : Geometry.SimplicialComplex ℝ (ι → ℝ)} (hPf : P.faces.Finite)
    (hP : P.space = (fun x : Realization K => (x.val : ι → ℝ)) '' S) :
    ∃ (J : Geometry.SimplicialComplex ℝ (ι → ℝ))
      (J' : Geometry.SimplicialComplex ℝ (κ → ℝ))
      (hJ : J.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)))
      (hJ' : J'.IsSubdivision (L.imageComplex _ (injective_linearExtension_single L)))
      (hJf : J.faces.Finite) (hJ'f : J'.faces.Finite)
      (D : Geometry.SimplicialComplex ℝ (ι → ℝ)) (_ : D.faces.Finite)
      (a : LinearOrder D.vertices) (b : LinearOrder J.vertices) (c : LinearOrder J'.vertices),
      letI := a
      letI := b
      letI := c
      letI : LE D.vertices := a.toLE
      letI : LE J.vertices := b.toLE
      letI : LE J'.vertices := c.toLE
      letI : DecidableEq J.vertices := b.toDecidableEq
      letI : DecidableEq J'.vertices := c.toDecidableEq
      ∃ (i : D.vertices ↪o J.vertices) (j : D.vertices ↪o J'.vertices)
        (hi : D.vertexScheme.toPreAbstractSimplicialComplex.map i ≤
          J.vertexScheme.toPreAbstractSimplicialComplex)
        (hj : D.vertexScheme.toPreAbstractSimplicialComplex.map j ≤
          J'.vertexScheme.toPreAbstractSimplicialComplex),
        range (hJ.coordinateRealizationHomeomorph hJf ∘
          (SimplicialMap.ofMapLE i hi).realizationMap) = S ∧
          ∀ x, hJ'.coordinateRealizationHomeomorph hJ'f
            ((SimplicialMap.ofMapLE j hj).realizationMap x) =
            p (hJ.coordinateRealizationHomeomorph hJf
              ((SimplicialMap.ofMapLE i hi).realizationMap x)) := by
  obtain ⟨J, J', hJ, hJ', hJf, hJ'f, D, hDf, i, j, hii, hji, hS, hp⟩ :=
    hp.exists_matched_coordinate_refinements hPf hP
  let : Finite D.vertices := (Geometry.SimplicialComplex.finite_vertices hDf).to_subtype
  let : Finite J.vertices := (Geometry.SimplicialComplex.finite_vertices hJf).to_subtype
  let : Finite J'.vertices := (Geometry.SimplicialComplex.finite_vertices hJ'f).to_subtype
  obtain ⟨a, b, c, I, I', hi, hj, hl, hr⟩ :=
    exists_ordered_simplicial_match i j hii hji
  let : LE D.vertices := a.toLE
  let : LE J.vertices := b.toLE
  let : LE J'.vertices := c.toLE
  let : DecidableEq J.vertices := b.toDecidableEq
  let : DecidableEq J'.vertices := c.toDecidableEq
  refine ⟨J, J', hJ, hJ', hJf, hJ'f, D, hDf, a, b, c, I, I', hi, hj, ?_⟩
  change range (hJ.coordinateRealizationHomeomorph hJf ∘
    (SimplicialMap.ofMapLE I hi).realizationMap.toFun) = S ∧ _
  refine ⟨?_, ?_⟩
  · rw [hl]
    exact hS
  · intro x
    change hJ'.coordinateRealizationHomeomorph hJ'f
      ((SimplicialMap.ofMapLE I' hj).realizationMap.toFun x) =
        p (hJ.coordinateRealizationHomeomorph hJf
          ((SimplicialMap.ofMapLE I hi).realizationMap.toFun x))
    rw [hl, hr]
    exact hp x

end TauCeti.AbstractSimplicialComplex

end

end

end
