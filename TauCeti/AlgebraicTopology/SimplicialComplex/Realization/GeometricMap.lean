/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.Analysis.Convex.SimplicialComplex.Map

/-!
# Affine maps of geometric realizations
-/

section

public section

noncomputable section

open Set AbstractSimplicialComplex
open PreAbstractSimplicialComplex (SimplicialMap)

namespace Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}

/-- If a map is affine on each geometric simplex, any simplicial map which agrees with it
on the vertices has the same values in ambient coordinates throughout the realization. -/
theorem realizationToAmbient_realizationMap_eq
    [DecidableEq L.vertices]
    (g : SimplicialMap K.vertexScheme.toPreAbstractSimplicialComplex
      L.vertexScheme.toPreAbstractSimplicialComplex)
    {f : E → F} (hgf : ∀ v : K.vertices, (g v : F) = f v)
    (hf : ∀ s ∈ K.faces, ∃ a : E →ᵃ[ℝ] F, EqOn f a (convexHull ℝ (s : Set E)))
    (x : Realization K.vertexScheme) :
    L.realizationToAmbient (g.realizationMap x) = f (K.realizationToAmbient x) := by
  classical
  let σ := carrier K.vertexScheme x
  let s := σ.val.map (Function.Embedding.subtype (· ∈ K.vertices))
  have hs : s ∈ K.faces := mem_vertexScheme_iff.mp σ.property
  obtain ⟨a, ha⟩ := hf s hs
  have hσ : σ.val = x.val.support := carrier_val K.vertexScheme x
  have hx : K.realizationToAmbient x ∈ convexHull ℝ (s : Set E) :=
    (K.realizationToAmbient_mem_convexHull_map_iff σ x).2 (hσ.symm ▸ subset_rfl)
  have hv (v : K.vertices) (h : v ∈ x.val.support) : f v = a v :=
    ha (subset_convexHull ℝ _ (Finset.mem_map_of_mem _ (hσ.symm ▸ h)))
  have hw := Realization.sum_eq_one_of_support_subset K.vertexScheme x subset_rfl
  rw [ha hx, L.realizationToAmbient_apply, SimplicialMap.realizationMap_val,
    Finsupp.linearCombination_mapDomain, K.realizationToAmbient_apply]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply, hgf]
  calc
    _ = ∑ v ∈ x.val.support, x.val v • a ↑v :=
      Finset.sum_congr rfl fun v h => congrArg (x.val v • ·) (hv v h)
    _ = _ := by
      simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hw, Function.comp_apply]
        using (x.val.support.map_affineCombination
          (Subtype.val : K.vertices → E) x.val hw a).symm

private theorem exists_vertexEquiv_map {f : E → F} (hi : InjOn f K.space)
    (hf : ∀ s ∈ K.faces, ∃ a : E →ᵃ[ℝ] F, EqOn f a (convexHull ℝ (s : Set E))) :
    ∃ e : K.vertices ≃ (K.map f hi hf).vertices, ∀ p : K.vertices, (e p : F) = f p := by
  let L := K.map f hi hf
  let v : K.vertices → L.vertices :=
    fun p => ⟨f p, by
      change f p ∈ (K.map f hi hf).vertices
      rw [vertices_map]
      exact mem_image_of_mem f p.property⟩
  have hvi : Function.Injective v := fun p q h => Subtype.ext
    (hi (K.vertices_subset_space p.property) (K.vertices_subset_space q.property)
      (congrArg Subtype.val h))
  have hvs : Function.Surjective v := by
    intro q
    have hq : (q : F) ∈ f '' K.vertices := by
      rw [← vertices_map (hf := hi) (haff := hf)]
      exact q.property
    obtain ⟨p, hp, heq⟩ := hq
    exact ⟨⟨p, hp⟩, Subtype.ext heq⟩
  exact ⟨Equiv.ofBijective v ⟨hvi, hvs⟩, fun _ => rfl⟩

/-- An injective simplexwise affine image induces a simplicial homeomorphism which evaluates to
the given map in ambient coordinates. -/
theorem exists_simplicial_realizationHomeomorph_map
    {f : E → F} (hi : InjOn f K.space)
    (hf : ∀ s ∈ K.faces, ∃ a : E →ᵃ[ℝ] F, EqOn f a (convexHull ℝ (s : Set E))) :
    letI := Classical.decEq K.vertices
    letI := Classical.decEq (K.map f hi hf).vertices
    ∃ (g : SimplicialMap K.vertexScheme.toPreAbstractSimplicialComplex
          (K.map f hi hf).vertexScheme.toPreAbstractSimplicialComplex)
      (g' : SimplicialMap (K.map f hi hf).vertexScheme.toPreAbstractSimplicialComplex
          K.vertexScheme.toPreAbstractSimplicialComplex)
      (hgg' : g'.comp g = SimplicialMap.id K.vertexScheme.toPreAbstractSimplicialComplex)
      (hg'g : g.comp g' = SimplicialMap.id
          (K.map f hi hf).vertexScheme.toPreAbstractSimplicialComplex),
      ∀ x, (K.map f hi hf).realizationToAmbient (g.realizationHomeomorph g' hgg' hg'g x) =
        f (K.realizationToAmbient x) := by
  classical
  let L := K.map f hi hf
  let _ : DecidableEq K.vertices := Classical.decEq K.vertices
  let _ : DecidableEq L.vertices := Classical.decEq L.vertices
  obtain ⟨e, he⟩ := exists_vertexEquiv_map hi hf
  have hcoord (s : Finset K.vertices) :
      ((s.image e).map (Function.Embedding.subtype (· ∈ L.vertices)) : Set F) =
        f '' (s.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) := by
    simp only [Finset.coe_map, Finset.coe_image, ← image_comp]
    exact congrArg (fun a : K.vertices → F => a '' (s : Set K.vertices)) (funext he)
  have hsend (s : Finset K.vertices) (hs : s ∈ K.vertexScheme) :
      s.image e ∈ L.vertexScheme := mem_vertexScheme_iff.mpr <|
    mem_map_faces.mpr ⟨_, mem_vertexScheme_iff.mp hs, (hcoord s).symm⟩
  have hreceive (t : Finset L.vertices) (ht : t ∈ L.vertexScheme) :
      t.image e.symm ∈ K.vertexScheme := by
    obtain ⟨u, hu, hut⟩ := mem_map_faces.mp (mem_vertexScheme_iff.mp ht)
    obtain ⟨s, hs, hsu⟩ := mem_faces_iff_exists_mem_vertexScheme.mp hu
    have hst : s.image e = t := by
      apply Finset.coe_injective
      apply (Set.image_injective.mpr Subtype.val_injective)
      have htarget : f '' (u : Set E) = Subtype.val '' (t : Set L.vertices) := by
        simpa only [Finset.coe_map, Function.Embedding.coe_subtype] using hut
      have hsource := hcoord s
      rw [hsu] at hsource
      simpa only [Finset.coe_map, Function.Embedding.coe_subtype] using hsource.trans htarget
    rw [← hst, Finset.image_image, show e.symm ∘ e = id from funext e.symm_apply_apply,
      Finset.image_id]
    exact hs
  let g : SimplicialMap K.vertexScheme.toPreAbstractSimplicialComplex
      L.vertexScheme.toPreAbstractSimplicialComplex := ⟨e, fun {s} => hsend s⟩
  let g' : SimplicialMap L.vertexScheme.toPreAbstractSimplicialComplex
      K.vertexScheme.toPreAbstractSimplicialComplex := ⟨e.symm, fun {t} => hreceive t⟩
  have hgg' : g'.comp g = SimplicialMap.id K.vertexScheme.toPreAbstractSimplicialComplex := by
    apply DFunLike.ext
    intro p
    simp only [SimplicialMap.coe_comp, SimplicialMap.coe_id, g, g', SimplicialMap.coe_mk,
      Function.comp_apply, Equiv.symm_apply_apply, id_eq]
  have hg'g : g.comp g' = SimplicialMap.id L.vertexScheme.toPreAbstractSimplicialComplex := by
    apply DFunLike.ext
    intro p
    simp only [SimplicialMap.coe_comp, SimplicialMap.coe_id, g, g', SimplicialMap.coe_mk,
      Function.comp_apply, Equiv.apply_symm_apply, id_eq]
  refine ⟨g, g', hgg', hg'g, fun x => ?_⟩
  rw [SimplicialMap.realizationHomeomorph_apply]
  exact realizationToAmbient_realizationMap_eq g (fun p => by
    simpa only [g, SimplicialMap.coe_mk] using he p) hf x

end Geometry.SimplicialComplex

end

end

end
