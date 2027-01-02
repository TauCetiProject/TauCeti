/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Topology.PL.Simplicial
public import TauCeti.Analysis.Convex.SimplicialComplex.Union
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.SimplicialComplex.Arrangement
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PL.Coords
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
import TauCeti.LinearAlgebra.ExtendByZero
public import TauCeti.Analysis.Convex.SimplicialComplex.Relative
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision.Map
import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction

/-!
# Finite polyhedra for relative PL comparison
-/

section

public section

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  {K L : SimplicialComplex ℝ E} {f : E → F}

/-- A map PL on two finite polyhedra is PL on their union. A compatible triangulation of the
union retains the affine formula on each simplex of both parts. -/
theorem isPLOn_space_union (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hfK : TauCeti.IsPLOn f K.space) (hfL : TauCeti.IsPLOn f L.space) :
    TauCeti.IsPLOn f (K.space ∪ L.space) := by
  obtain ⟨S, hS, hSf, hSa⟩ := hfK.exists_isSubdivision_eqOn hK
  obtain ⟨T, hT, hTf, hTa⟩ := hfL.exists_isSubdivision_eqOn hL
  obtain ⟨S', T', J, hS', hT', hJ, hJS, _, hJf⟩ := exists_space_eq_union hSf hTf
  have hspace : J.space = K.space ∪ L.space := by rw [hJS, hS.space_eq, hT.space_eq]
  rw [← hspace]
  refine (isPLOn_space_iff_exists_isSubdivision hJf).2 ⟨J, .refl J, hJf, fun s hs => ?_⟩
  rw [hJ] at hs
  obtain hl | hr := hs
  · obtain ⟨t, ht, hsub⟩ := hS'.exists_convexHull_subset hl
    obtain ⟨a, ha⟩ := hSa t ht
    exact ⟨a, ha.mono hsub⟩
  · obtain ⟨t, ht, hsub⟩ := hT'.exists_convexHull_subset hr
    obtain ⟨a, ha⟩ := hTa t ht
    exact ⟨a, ha.mono hsub⟩

/-- A finite polyhedron contained in the underlying space of a finite complex can be included
as a subcomplex by subdividing both. -/
theorem exists_isSubdivision_contains_finite_polyhedron
    (hK : K.faces.Finite) (hL : L.faces.Finite) (hLK : L.space ⊆ K.space) :
    ∃ K' L' : SimplicialComplex ℝ E,
      K'.IsSubdivision K ∧ L'.IsSubdivision L ∧ L' ≤ K' ∧ K'.faces.Finite := by
  obtain ⟨K', L', J, hK', hL', hJ, _, _, hJf⟩ := exists_space_eq_union hK hL
  have hK'J : K' ≤ J := fun s hs => by
    change s ∈ J.faces
    rw [hJ]
    exact Or.inl hs
  have hL'J : L' ≤ J := fun s hs => by
    change s ∈ J.faces
    rw [hJ]
    exact Or.inr hs
  refine ⟨K', L', hK', hL', ?_, hJf.subset hK'J⟩
  intro s hs
  obtain ⟨x, hx⟩ := (convexHull_nonempty_iff.2 (L'.nonempty_of_mem_faces hs)).intrinsicInterior
    (convex_convexHull ℝ _)
  have hxL' : x ∈ L'.space := convexHull_subset_space hs (intrinsicInterior_subset hx)
  have hxK' : x ∈ K'.space := hK'.space_eq.symm ▸ hLK (hL'.space_eq ▸ hxL')
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hxK'
  have hst := J.subset_of_mem_intrinsicInterior_of_mem_convexHull (hL'J hs) (hK'J ht) hx hxt
  exact K'.down_closed ht hst (L'.nonempty_of_mem_faces hs)

end Geometry.SimplicialComplex

end

end

section

public section

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {f : E → F} {P : Set F}

/-- The inverse image of a convex polyhedron under a PL map of a finite complex is a subcomplex
of a finite geometric subdivision. Its underlying space is the actual preimage in the original
geometric realization. -/
theorem exists_isSubdivision_space_restrictConvexHull_preimage
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (hK : K.faces.Finite) (hf : TauCeti.IsPLOn f K.space) (hP : TauCeti.IsConvexPolyhedron P) :
    ∃ J : SimplicialComplex ℝ E, J.IsSubdivision K ∧ J.faces.Finite ∧
      (J.restrictConvexHull (f ⁻¹' P)).space = K.space ∩ f ⁻¹' P := by
  obtain ⟨S, hS, hSf, hSA⟩ := hf.exists_isSubdivision_eqOn hK
  choose a ha using fun s : S.faces => hSA s.val s.property
  let _ := hSf.to_subtype
  let C (s : S.faces) := convexHull ℝ (s.val : Set E) ∩ a s ⁻¹' P
  have hC (s : S.faces) : TauCeti.IsConvexPolyhedron (C s) :=
    ((S.indep s.property).isConvexPolyhedron_convexHull).inter (hP.preimage (a s))
  obtain ⟨J, hJS, hJf, hJ⟩ := exists_isSubdivision_convexHull_subset_of_inter_nonempty hSf hC
  refine ⟨J, hJS.trans hS, hJf, ?_⟩
  rw [← hS.space_eq, ← hJS.space_eq]
  refine space_restrictConvexHull fun t ht ⟨x, hxint, hxP⟩ => ?_
  have hxS : x ∈ S.space :=
    hJS.space_eq ▸ convexHull_subset_space ht (intrinsicInterior_subset hxint)
  obtain ⟨s, hs, hx⟩ := mem_space_iff.mp hxS
  have hxC : x ∈ C ⟨s, hs⟩ := ⟨hx, by simpa only [mem_preimage, ← ha ⟨s, hs⟩ hx] using hxP⟩
  have htC := hJ t ht ⟨s, hs⟩ ⟨x, hxint, hxC⟩
  intro y hy
  obtain ⟨hys, hyP⟩ := htC hy
  simpa only [mem_preimage, ← ha ⟨s, hs⟩ hys] using hyP

/-- Over a chart core covered by the second chart parametrization, the comparison is PL on
the source subcomplex cut out by that core. -/
theorem exists_isSubdivision_space_restrictConvexHull_preimage_and_isPLOn_comp
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {L : SimplicialComplex ℝ G} {g : G → F} {r : F → G}
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hf : TauCeti.IsPLOn f K.space) (hg : TauCeti.IsPLOn g L.space)
    (hP : TauCeti.IsConvexPolyhedron P) (hPg : P ⊆ g '' L.space) (hr : LeftInvOn r g L.space) :
    ∃ J : SimplicialComplex ℝ E, J.IsSubdivision K ∧ J.faces.Finite ∧
      (J.restrictConvexHull (f ⁻¹' P)).space = K.space ∩ f ⁻¹' P ∧
      TauCeti.IsPLOn (r ∘ f) (J.restrictConvexHull (f ⁻¹' P)).space := by
  obtain ⟨J, hJ, hJf, hJP⟩ :=
    exists_isSubdivision_space_restrictConvexHull_preimage hK hf hP
  have hrPL := (isPiecewiseAffineOn_image_of_leftInvOn hL hg hr).isPLOn
  refine ⟨J, hJ, hJf, hJP, ?_⟩
  rw [hJP]
  exact hrPL.comp (hf.mono inter_subset_left) (fun _ hx => hPg hx.2)

end Geometry.SimplicialComplex

end

end

section

public section

noncomputable section

open Set Function _root_.AbstractSimplicialComplex _root_.PreAbstractSimplicialComplex

namespace TauCeti.AbstractSimplicialComplex

variable {α ι κ : Type*} [Finite α] [Finite ι] [Finite κ]
  {B : _root_.AbstractSimplicialComplex α} {K : _root_.AbstractSimplicialComplex ι}
  {L : _root_.AbstractSimplicialComplex κ}

attribute [local instance] Classical.decEq

open TauCeti.PreAbstractSimplicialComplex.SimplicialMap
  (realizationMap_ofMapLE_coe_eq_extendByZero)

/-- In the ambient coordinates, the image of an injective simplicial inclusion is a
finite geometric polyhedron. A comparison agreeing with the simplicial matching of
two such inclusions is PL on the whole image. -/
theorem exists_isPLOnCoords_range_ofMapLE
    [DecidableEq ι] [DecidableEq κ] {i : α ↪ ι} {j : α ↪ κ}
    (hi : B.toPreAbstractSimplicialComplex.map i ≤ K.toPreAbstractSimplicialComplex)
    (hj : B.toPreAbstractSimplicialComplex.map j ≤ L.toPreAbstractSimplicialComplex)
    {p : Realization K → Realization L}
    (hp : ∀ z, p ((SimplicialMap.ofMapLE i hi).realizationMap z) =
      (SimplicialMap.ofMapLE j hj).realizationMap z) :
    let S := range (SimplicialMap.ofMapLE i hi).realizationMap
    ∃ P : Geometry.SimplicialComplex ℝ (ι → ℝ), P.faces.Finite ∧
      P.space = (fun x : Realization K => (x.val : ι → ℝ)) '' S ∧ IsPLOnCoords p S := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let q (a : α) : ι → ℝ := Pi.single (i a) 1
  have hq (z : Realization B) : B.linearExtension q z =
      (((SimplicialMap.ofMapLE i hi).realizationMap z).val : ι → ℝ) := by
    rw [← linearExtension_single_apply (K := K), linearExtension_realizationMap,
      SimplicialMap.coe_ofMapLE]
    rfl
  have hqi : Injective (B.linearExtension q) := by
    intro z w heq
    rw [hq, hq, realizationMap_ofMapLE_coe_eq_extendByZero,
      realizationMap_ofMapLE_coe_eq_extendByZero] at heq
    exact injective_realization_coe B (Function.ExtendByZero.linearMap_injective ℝ i.injective heq)
  let P := B.imageComplex q hqi
  refine ⟨P, finite_faces_imageComplex_iff.2 (toFinite _), ?_, ?_⟩
  · rw [show P.space = _ from space_imageComplex]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, mem_range_self z, (hq z).symm⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, hq z⟩
  · let T := Function.ExtendByZero.linearMap ℝ ℝ j ∘ₗ LinearMap.funLeft ℝ ℝ i
    refine isPLOnCoords_iff.2 ⟨T,
      TauCeti.isPLOn_continuousAffineMap T.toContinuousLinearMap.toContinuousAffineMap _, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [hp, realizationMap_ofMapLE_coe_eq_extendByZero, realizationMap_ofMapLE_coe_eq_extendByZero]
    change Function.ExtendByZero.linearMap ℝ ℝ j
      (LinearMap.funLeft ℝ ℝ i (Function.ExtendByZero.linearMap ℝ ℝ i (z.val : α → ℝ))) = _
    rw [Function.ExtendByZero.funLeft_linearMap ℝ i.injective]

/-- A coordinate comparison that is PL on two finite polyhedra is PL on their union,
which has its own finite geometric triangulation. -/
theorem IsPLOnCoords.exists_union_finite_polyhedra
    {p : Realization K → Realization L} {S T : Set (Realization K)}
    (hS : IsPLOnCoords p S) (hT : IsPLOnCoords p T)
    {P Q : Geometry.SimplicialComplex ℝ (ι → ℝ)} (hPf : P.faces.Finite) (hQf : Q.faces.Finite)
    (hP : P.space = (fun x : Realization K => (x.val : ι → ℝ)) '' S)
    (hQ : Q.space = (fun x : Realization K => (x.val : ι → ℝ)) '' T) :
    ∃ D : Geometry.SimplicialComplex ℝ (ι → ℝ), D.faces.Finite ∧
      D.space = (fun x : Realization K => (x.val : ι → ℝ)) '' (S ∪ T) ∧ IsPLOnCoords p (S ∪ T) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨_, _, D, _, _, _, hD, _, hDf⟩ := Geometry.SimplicialComplex.exists_space_eq_union hPf hQf
  have hDE : D.space = (fun x : Realization K => (x.val : ι → ℝ)) '' (S ∪ T) := by
    rw [hD, hP, hQ, image_union]
  obtain ⟨s, hs, hsp⟩ := isPLOnCoords_iff.1 hS
  obtain ⟨t, ht, htp⟩ := isPLOnCoords_iff.1 hT
  let c (x : Realization K) := (x.val : ι → ℝ)
  let : DecidablePred (· ∈ P.space) := Classical.decPred _
  let u := P.space.piecewise s t
  have hsu : EqOn u s P.space := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have htu : EqOn u t Q.space := by
    intro a ha
    by_cases hb : a ∈ P.space
    · obtain ⟨x, hx, rfl⟩ := hP ▸ hb
      obtain ⟨y, hy, heq⟩ := hQ ▸ ha
      have hyx : y = x := injective_realization_coe K heq
      rw [hsu hb, hsp x hx, ← htp x (hyx ▸ hy)]
    · exact piecewise_eq_of_notMem _ _ _ hb
  refine ⟨D, hDf, hDE, isPLOnCoords_iff.2 ⟨u, ?_, ?_⟩⟩
  · rw [image_union, ← hP, ← hQ]
    exact Geometry.SimplicialComplex.isPLOn_space_union hPf hQf
      ((hP.symm ▸ hs).congr hsu) ((hQ.symm ▸ ht).congr htu)
  · rintro x (hx | hx)
    · exact (hsu (hP.symm ▸ mem_image_of_mem c hx)).trans (hsp x hx)
    · exact (htu (hQ.symm ▸ mem_image_of_mem c hx)).trans (htp x hx)

end TauCeti.AbstractSimplicialComplex

end

end

end

section

public section

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K B : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {f : E → F}

/-- The finite polyhedron on which a comparison is already PL can be represented by
subcomplexes of finite refinements of both total complexes, with one subcomplex the
simplexwise affine image of the other. -/
theorem exists_isSubdivision_matched_subcomplexes
    (hK : K.faces.Finite) (hL : L.faces.Finite) (hB : B.faces.Finite)
    (hBK : B.space ⊆ K.space) (hf : TauCeti.IsPLOn f B.space)
    (hi : InjOn f B.space) (hmap : MapsTo f B.space L.space) :
    ∃ (J : SimplicialComplex ℝ E) (J' : SimplicialComplex ℝ F)
      (D : SimplicialComplex ℝ E),
      J.IsSubdivision K ∧ J'.IsSubdivision L ∧ J.faces.Finite ∧ J'.faces.Finite ∧
      D.IsSubdivision B ∧ D ≤ J ∧
      ∃ (hDi : InjOn f D.space)
        (hDa : ∀ s ∈ D.faces, ∃ a : E →ᵃ[ℝ] F, EqOn f a (convexHull ℝ (s : Set E))),
        D.map f hDi hDa ≤ J' := by
  obtain ⟨K₀, B₀, hK₀, hB₀, hB₀K₀, hK₀f⟩ :=
    exists_isSubdivision_contains_finite_polyhedron hK hB hBK
  have hB₀f := hK₀f.subset hB₀K₀
  have hf₀ : TauCeti.IsPLOn f B₀.space := hB₀.space_eq.symm ▸ hf
  obtain ⟨S, hS, hSf, hSa⟩ := hf₀.exists_isSubdivision_eqOn hB₀f
  have hSB := hS.trans hB₀
  have hSi := hi.mono hSB.space_eq.le
  have hSa' (s) (hs : s ∈ S.faces) :
      ∃ a : E →ᵃ[ℝ] F, EqOn f a (convexHull ℝ (s : Set E)) := by
    obtain ⟨a, ha⟩ := hSa s hs
    exact ⟨a.toAffineMap, ha⟩
  let T := S.map f hSi hSa'
  have hTf : T.faces.Finite := finite_faces_map_iff.mpr hSf
  have hTL : T.space ⊆ L.space := by
    change (S.map f hSi hSa').space ⊆ L.space
    rw [space_map, hSB.space_eq]
    exact hmap.image_subset
  obtain ⟨J', T', hJ', hT', hT'J', hJ'f⟩ :=
    exists_isSubdivision_contains_finite_polyhedron hL hTf hTL
  obtain ⟨D, ⟨hD, hDT'⟩, _⟩ := hT'.existsUnique_isSubdivision_map_eq
  have hDf : D.faces.Finite := finite_faces_map_iff.mp (hDT' ▸ hJ'f.subset hT'J')
  obtain ⟨J, hJ, hJD, hJf⟩ := (hD.trans hS).exists_finite_extension hB₀K₀ hK₀f hDf
  have hDJ : D ≤ J := hJD ▸ restrict_le
  exact ⟨J, J', D, hJ.trans hK₀, hJ', hJf, hJ'f, hD.trans hSB, hDJ,
    _, _, hDT' ▸ hT'J'⟩

end Geometry.SimplicialComplex

end

end

section

public section

open Set Function _root_.AbstractSimplicialComplex _root_.PreAbstractSimplicialComplex

namespace TauCeti.AbstractSimplicialComplex

variable {ι : Type*} [Finite ι] {K : _root_.AbstractSimplicialComplex ι}

attribute [local instance] Classical.decEq

open TauCeti.PreAbstractSimplicialComplex.SimplicialMap (mem_range_realizationMap_ofMapLE_iff)

/-- The support condition for any subcomplex, including the void precomplex and a
non-full subcomplex, cuts out an actual finite polyhedron in the ambient coordinates. -/
theorem exists_finite_polyhedron_setOf_support_mem (A : PreAbstractSimplicialComplex ι)
    (hA : A ≤ K.toPreAbstractSimplicialComplex) :
    ∃ P : Geometry.SimplicialComplex ℝ (ι → ℝ), P.faces.Finite ∧
      P.space = (fun x : Realization K => (x.val : ι → ℝ)) '' {x | x.val.support ∈ A} := by
  let v : Set ι := {i | ({i} : Finset ι) ∈ A}
  let B := PreAbstractSimplicialComplex.toAbstractSimplicialComplex v (A.restrict v) fun i => by
    rw [PreAbstractSimplicialComplex.mem_faces, PreAbstractSimplicialComplex.mem_restrict_iff_map,
      Finset.map_singleton]
    exact i.property
  let j : v ↪ ι := Function.Embedding.subtype (· ∈ v)
  have hmap : B.toPreAbstractSimplicialComplex.map j = A := by
    change (A.restrict v).map Subtype.val = A
    apply PreAbstractSimplicialComplex.map_val_restrict
    intro s hs i hi
    exact (A.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.mpr hi)
      (Finset.singleton_nonempty _)
  have hj : B.toPreAbstractSimplicialComplex.map j ≤ K.toPreAbstractSimplicialComplex :=
    hmap.symm ▸ hA
  obtain ⟨P, hPf, hP, _⟩ := exists_isPLOnCoords_range_ofMapLE hj hj (p := id) fun _ => rfl
  have hrange : range (SimplicialMap.ofMapLE j hj).realizationMap = {x | x.val.support ∈ A} := by
    ext x
    rw [mem_range_realizationMap_ofMapLE_iff, hmap]
    rfl
  exact ⟨P, hPf, hP.trans (congrArg (Set.image _) hrange)⟩

end TauCeti.AbstractSimplicialComplex

end

end
