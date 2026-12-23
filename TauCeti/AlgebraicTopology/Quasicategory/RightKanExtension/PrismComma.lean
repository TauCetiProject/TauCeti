/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.IdVertex
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.PrismCone
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.Quasicategory.Product
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Strict
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Extending families of right Kan extensions over a prism

Let `S` be a subcomplex of a quasicategory `X`, and let `F` be a map to a quasicategory defined on
the union of `S ⊗ Δ[n + 1]` and `X ⊗ ∂Δ[n + 1]`. If the restriction of `F` to the last end
`X ⊗ {n + 1}` is a right Kan extension of its restriction to `S`, then `F` extends to
`X ⊗ Δ[n + 1]`.

The union contains all vertices of the prism, so the extension is obtained from
`SSet.exists_forall_isLimit_pointwiseCone` as soon as, for each vertex `(x, j)`, the restriction of
cones over the comma diagram to the identity vertex is a trivial fibration. For `j ≠ 0` every
simplex under `(x, j)` lies in the union, and the identity vertex is initial. For `j = 0` the
coslice under `(x, 0)` is a trivial fibration over `X_{x/} ⊗ Δ[n + 1]`, and the statement is
`SSet.slice.rlp_map_const_unionProd_boundary`.

## Main results

* `SSet.coslice.isPullback_prod`: the coslice of a product under `(x, y)` is the product of the
  coslices under `x` and `y`.
* `SSet.comma.isIso_toCoslice`: the comma simplicial set of a subcomplex containing all simplices
  under a vertex is the coslice.
* `SSet.comma.exists_extension_unionProd_boundary`: the extension over the prism.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 4.3.2.12.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Opposite
  Simplicial SSet.Subcomplex

namespace SSet

variable {A B X Y D : SSet.{u}}

namespace coslice

/-- Postcomposing a family of cocones with `g` postcomposes the corresponding map with `g`. -/
private lemma homEquiv_comp_map_id_coe {K Z C C' : SSet.{u}} {p : K ⟶ C} {q : K ⟶ C'}
    (F : Z ⟶ coslice p) (g : C ⟶ C') (h : 𝟙 K ≫ p ≫ g = q) :
    (homEquiv (F ≫ map (𝟙 K) g h)).val = (homEquiv F).val ≫ g := by
  rw [homEquiv_comp_map_coe, join.map_id, Category.id_comp]

/-- The coslice of a product under a vertex `(x, y)` is the product of the coslices: it is the base
change of `Y_{y/} ⟶ Y` along `X_{x/} ⊗ Y ⟶ Y`. -/
lemma isPullback_prod (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    IsPullback
      (map (𝟙 _) (snd X Y) (by rw [Category.id_comp, const_comp]; rfl) :
        coslice (const ((x, y) : (X ⊗ Y : SSet.{u}) _⦋0⦌) : Δ[0] ⟶ X ⊗ Y) ⟶
          coslice (const y : Δ[0] ⟶ Y))
      (lift (map (𝟙 _) (fst X Y) (by rw [Category.id_comp, const_comp]; rfl) :
        _ ⟶ coslice (const x : Δ[0] ⟶ X)) (π _ ≫ snd X Y))
      (π _) (snd _ Y) := by
  refine ⟨⟨by rw [map_π, lift_snd]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ homEquiv.symm
    ⟨lift (homEquiv (s.snd ≫ fst _ _)).val (homEquiv s.fst).val, ?_⟩) ?_ ?_ ?_⟩⟩
  · rw [comp_lift, (homEquiv (s.snd ≫ fst _ _)).property, (homEquiv s.fst).property]
    rfl
  · intro s
    refine hom_ext ?_
    rw [homEquiv_comp_map_id_coe, Equiv.apply_symm_apply, lift_snd]
  · intro s
    refine CartesianMonoidalCategory.hom_ext _ _ (hom_ext ?_) ?_
    · rw [Category.assoc, lift_fst, homEquiv_comp_map_id_coe, Equiv.apply_symm_apply, lift_fst]
    · rw [Category.assoc, lift_snd, comp_π_assoc, Equiv.apply_symm_apply, lift_snd, ← comp_π,
        s.condition]
  · intro s m h₁ h₂
    have h₁' : (homEquiv s.fst).val = (homEquiv m).val ≫ snd X Y := by
      rw [← h₁, homEquiv_comp_map_id_coe]
    have h₂' : (homEquiv (s.snd ≫ fst _ _)).val = (homEquiv m).val ≫ fst X Y := by
      rw [← h₂, Category.assoc, lift_fst, homEquiv_comp_map_id_coe]
    refine hom_ext ?_
    rw [Equiv.apply_symm_apply]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, h₂']
    · rw [lift_snd, h₁']

end coslice

namespace comma

/-- If all simplices of `B` under `b` lie in the subcomplex `S`, then the comma simplicial set of
`S` at `b` is the whole coslice. -/
lemma isIso_toCoslice {S : B.Subcomplex} {b : B _⦋0⦌}
    (h : Subcomplex.range (coslice.π (const b : Δ[0] ⟶ B)) ≤ S) : IsIso (toCoslice S.ι b) := by
  have : Mono (toCoslice S.ι b) :=
    (monomorphisms SSet.{u}).of_isPullback (isPullback S.ι b) (monomorphisms.infer_property _)
  have : IsSplitEpi (toCoslice S.ι b) :=
    ⟨⟨(isPullback S.ι b).lift (Subcomplex.lift _ h) (𝟙 _)
      (by rw [Subcomplex.lift_ι, Category.id_comp]),
      (isPullback S.ι b).lift_snd _ _ _⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

variable [Quasicategory D]

/-- Let `j : U ⟶ V` be the base change of `i : A ⟶ B` along `r : V ⟶ B`, and let `t` be a trivial
fibration from the coslice of `B` under `i a` to `V` over `B`. To restrict cones over the comma
diagram at `i a` to the identity vertex is a trivial fibration as soon as the restriction of cones
over the diagram on `U` to the vertex `u` below the identity vertex is one. -/
private lemma rlp_restrictIdVertex_of_isPullback {A B U V : SSet.{u}} {i : A ⟶ B} {a : A _⦋0⦌}
    {j : U ⟶ V} {q : U ⟶ A} {r : V ⟶ B} (sq : IsPullback j q r i)
    {t : coslice (const (i.app _ a) : Δ[0] ⟶ B) ⟶ V} (ht : (monomorphisms SSet.{u}).rlp t)
    (htr : t ≫ r = coslice.π _) {u : U _⦋0⦌} (hu : q.app _ u = a)
    (hu' : j.app _ u = t.app _ (coslice.idVertex _)) (F : A ⟶ D)
    (h : (monomorphisms SSet.{u}).rlp (slice.map (const u) (𝟙 D) (by simp [hu]) :
      slice (q ≫ F) ⟶ slice (const (F.app _ a) : Δ[0] ⟶ D))) :
    (monomorphisms SSet.{u}).rlp (restrictIdVertex i a F) := by
  -- The base change `t'` of `t` is a trivial fibration, so it has a section which sends `u`
  -- to the identity vertex, and restricting cones along this section is a trivial fibration.
  have w : (toCoslice i (i.app _ a) ≫ t) ≫ r = π i _ ≫ i := by
    rw [Category.assoc, htr, (isPullback i _).w]
  let t' : comma i (i.app _ a) ⟶ U := sq.lift _ _ w
  have ht' : (monomorphisms SSet.{u}).rlp t' :=
    (monomorphisms SSet.{u}).rlp.of_isPullback
      (IsPullback.of_bot (h₁₁ := toCoslice i _) (by
        rw [sq.lift_snd, htr]
        exact (isPullback i _).flip) (sq.lift_fst _ _ w).symm sq) ht
  have hv : (const (idVertex i a) : Δ[0] ⟶ _) ≫ t' = const u := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, const_comp, const_comp, NatTrans.comp_app,
        ConcreteCategory.comp_apply, toCoslice_app_idVertex, hu']
    · rw [Category.assoc, sq.lift_snd, const_comp, const_comp, π_app_idVertex, hu]
  have hs : CommSq (const (idVertex i a)) (const u : Δ[0] ⟶ U) t' (𝟙 U) :=
    ⟨by rw [hv, Category.comp_id]⟩
  have : Mono (const u : Δ[0] ⟶ U) := stdSimplex.isTerminalObj₀.mono_from _
  have := ht' _ (monomorphisms.infer_property (const u : Δ[0] ⟶ U))
  have hq : hs.lift ≫ π i _ ≫ F = q ≫ F := by
    rw [← sq.lift_snd _ _ w, Category.assoc, hs.fac_right_assoc, Category.id_comp]
  have := slice.rlp_map_comp (by rw [Category.comp_id, hq]) (by simp [hu]) (by simp)
    (slice.rlp_map_of_retraction_over ht' hs.fac_right (by simp) (by rw [Category.comp_id, hq])) h
  simpa only [hs.fac_left] using this

variable [Quasicategory X] (S : X.Subcomplex) {n : ℕ}

/-- If the pointwise cone of `G : X ⟶ D` at `x` along the inclusion of a subcomplex `S` is a limit
cone, then restricting cones from the coslice `X_{x/}` to the preimage of `S` is a trivial
fibration. -/
private lemma rlp_map_preimage_ι {x : X _⦋0⦌} {G : X ⟶ D}
    (h : slice.IsLimit _ (pointwiseCone S.ι x G rfl)) :
    (monomorphisms SSet.{u}).rlp (slice.map (S.preimage (coslice.π (const x))).ι (𝟙 D) (by simp) :
      slice (coslice.π (const x : Δ[0] ⟶ X) ≫ G) ⟶
        slice ((S.preimage (coslice.π (const x))).ι ≫ coslice.π _ ≫ G)) := by
  -- The comma simplicial set of `S.ι` at `x` is this preimage.
  let k : comma S.ι x ≅ (S.preimage (coslice.π (const x : Δ[0] ⟶ X)) : SSet) :=
    (isPullback S.ι x).flip.isoIsPullback _ _ (Subfunctor.isPullback_fromPreimage S (coslice.π _))
  have hk : k.hom ≫ (S.preimage (coslice.π (const x : Δ[0] ⟶ X))).ι = toCoslice S.ι x :=
    IsPullback.isoIsPullback_hom_fst ..
  have hk' : k.hom ≫ (S.preimage (coslice.π (const x : Δ[0] ⟶ X))).ι ≫ coslice.π _ ≫ G =
      π S.ι x ≫ S.ι ≫ G := by
    rw [reassoc_of% hk, (isPullback S.ι x).w_assoc]
  refine slice.rlp_map_of_comp_right (r := π S.ι x ≫ S.ι ≫ G) (i := k.hom) _
    (by rw [Category.comp_id, hk']) (by rw [Category.comp_id, Category.assoc, hk'])
    (rlp_of_isIso _ _) ?_
  simpa only [hk] using rlp_map_toCoslice h

/-- Let `F` be a map on `(S ⊗ Δ[n + 1]) ∪ (X ⊗ ∂Δ[n + 1])` whose restriction `e ≫ F` to the last end
`X ⊗ {n + 1}` has a limit cone as pointwise cone at `x` along `S`. Then, at the vertex `(x, 0)`, the
restriction of cones to the identity vertex is a trivial fibration. -/
private lemma rlp_restrictIdVertex_prism_zero (F : (unionProd S ∂Δ[n + 1] : SSet) ⟶ D)
    (e : X ⟶ (unionProd S ∂Δ[n + 1] : SSet)) (he : e ≫ (unionProd S ∂Δ[n + 1]).ι = prismLast X _)
    (x : X _⦋0⦌) (h : slice.IsLimit _ (pointwiseCone S.ι x (e ≫ F) rfl))
    (a : (unionProd S ∂Δ[n + 1] : SSet) _⦋0⦌) (ha : a.val = (x, stdSimplex.obj₀Equiv.symm 0)) :
    (monomorphisms SSet.{u}).rlp (restrictIdVertex (unionProd S ∂Δ[n + 1]).ι a F) := by
  let S' := S.preimage (coslice.π (const x : Δ[0] ⟶ X))
  let q : (unionProd S' ∂Δ[n + 1] : SSet) ⟶ (unionProd S ∂Δ[n + 1] : SSet) :=
    (unionProd S ∂Δ[n + 1]).fromPreimage (coslice.π _ ▷ Δ[n + 1])
  have hq : IsPullback (unionProd S' ∂Δ[n + 1]).ι q (coslice.π _ ▷ Δ[n + 1])
      (unionProd S ∂Δ[n + 1]).ι :=
    Subfunctor.isPullback_fromPreimage (unionProd S ∂Δ[n + 1]) (coslice.π _ ▷ Δ[n + 1])
  obtain ⟨a, ha'⟩ := a
  obtain rfl : a = (x, stdSimplex.obj₀Equiv.symm 0) := ha
  -- The comparison of the coslice of the prism with the prism on the coslice.
  let t : coslice (const ((x, stdSimplex.obj₀Equiv.symm 0) : (X ⊗ Δ[n + 1] : SSet) _⦋0⦌) :
      Δ[0] ⟶ _) ⟶ coslice (const x : Δ[0] ⟶ X) ⊗ Δ[n + 1] :=
    CartesianMonoidalCategory.lift
      (coslice.map (𝟙 _) (fst X Δ[n + 1]) (by rw [Category.id_comp, const_comp]; rfl))
      (coslice.π _ ≫ snd _ _)
  have ht : (monomorphisms SSet.{u}).rlp t := by
    refine (monomorphisms SSet.{u}).rlp.of_isPullback (coslice.isPullback_prod x _) ?_
    have := (isInitialVertex_iff_rlp_monomorphisms_π _).1 (stdSimplex.isInitialVertex_zero (n + 1))
    rwa [yonedaEquiv_symm_zero] at this
  have htπ : t ≫ coslice.π _ ▷ Δ[n + 1] = coslice.π _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, coslice.map_π]
    · rw [Category.assoc, whiskerRight_snd, lift_snd]
  have hu : ((coslice.idVertex x, stdSimplex.obj₀Equiv.symm 0) :
      (coslice (const x : Δ[0] ⟶ X) ⊗ Δ[n + 1] : SSet) _⦋0⦌) ∈ (unionProd S' ∂Δ[n + 1]).obj _ := by
    refine (mem_unionProd_iff _ _ _).2 (((mem_unionProd_iff _ _ _).1 ha').imp_right fun h ↦ ?_)
    rw [Subcomplex.preimage_obj, Set.mem_preimage]
    exact Set.mem_of_eq_of_mem (coslice.π_app_idVertex x) h
  refine rlp_restrictIdVertex_of_isPullback hq ht htπ (u := ⟨_, hu⟩) ?_ ?_ F ?_
  · exact Subtype.ext (Prod.ext (coslice.π_app_idVertex x) rfl)
  · refine Prod.ext ?_ ?_
    · exact (coslice.map_app_idVertex (b := ((x, stdSimplex.obj₀Equiv.symm 0) :
        (X ⊗ Δ[n + 1] : SSet) _⦋0⦌)) (fst X Δ[n + 1]) rfl).symm
    · exact congrArg (fun z : (X ⊗ Δ[n + 1] : SSet) _⦋0⦌ ↦ z.2)
        (coslice.π_app_idVertex ((x, stdSimplex.obj₀Equiv.symm 0) :
          (X ⊗ Δ[n + 1] : SSet) _⦋0⦌)).symm
  · have hw : (coslice.π (const x : Δ[0] ⟶ X) ≫ e) ≫ (unionProd S ∂Δ[n + 1]).ι =
        prismLast _ _ ≫ coslice.π (const x : Δ[0] ⟶ X) ▷ Δ[n + 1] := by
      rw [Category.assoc, he, prismLast_whiskerRight]
    have hw' : hq.lift _ _ hw.symm ≫ q ≫ F = coslice.π _ ≫ e ≫ F := by
      rw [hq.lift_snd_assoc, Category.assoc]
    refine (slice.rlp_map_iff_of_eq _ _ rfl _ _).1
      (slice.rlp_map_const_unionProd_boundary (S := S') (q ≫ F)
      (hq.lift _ _ hw.symm) (hq.lift_fst _ _ _) ?_
      (coslice.isInitialVertex_idVertex x).leftAnodyneExtensions_const ⟨_, hu⟩ rfl)
    exact (slice.rlp_map_iff_of_eq _ _ hw'.symm _ _).1 (rlp_map_preimage_ι S h)

omit [Quasicategory X] in
/-- For `j ≠ 0`, the simplices of `X ⊗ Δ[n + 1]` under `(x, j)` miss the vertex `0` of `Δ[n + 1]`,
so they lie over the boundary. -/
private lemma range_π_le_unionProd {x : X _⦋0⦌} {j : Fin (n + 2)} (hj : j ≠ 0) :
    Subcomplex.range (coslice.π (const ((x, stdSimplex.obj₀Equiv.symm j) :
      (X ⊗ Δ[n + 1] : SSet) _⦋0⦌) : Δ[0] ⟶ _)) ≤ unionProd S ∂Δ[n + 1] := by
  rintro ⟨d⟩ _ ⟨s, rfl⟩
  induction d with | _ d
  refine (mem_unionProd_iff _ _ _).2 (Or.inl ((mem_boundary_iff_notMem_range _).2 ⟨0, ?_⟩))
  rintro ⟨k, hk⟩
  let c := (coslice _).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op s
  have e := (coslice.edge c (stdSimplex.obj₀Equiv.symm 0)).map (snd X Δ[n + 1])
  have he : (snd X Δ[n + 1]).app _ ((coslice.π _).app _ c) = stdSimplex.obj₀Equiv.symm 0 := by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    ext l
    exact congrArg Fin.val hk
  rw [he] at e
  exact hj (Fin.le_zero_iff.1 ((stdSimplex.nonempty_edge_iff _ _).1 ⟨e⟩))

/-- For `j ≠ 0`, the restriction of cones to the identity vertex at a vertex `(x, j)` is a trivial
fibration. -/
private lemma rlp_restrictIdVertex_prism_of_ne_zero (F : (unionProd S ∂Δ[n + 1] : SSet) ⟶ D)
    {x : X _⦋0⦌} {j : Fin (n + 2)} (hj : j ≠ 0) (a : (unionProd S ∂Δ[n + 1] : SSet) _⦋0⦌)
    (ha : a.val = (x, stdSimplex.obj₀Equiv.symm j)) :
    (monomorphisms SSet.{u}).rlp (restrictIdVertex (unionProd S ∂Δ[n + 1]).ι a F) := by
  obtain ⟨a, ha'⟩ := a
  obtain rfl : a = (x, stdSimplex.obj₀Equiv.symm j) := ha
  have : IsIso (toCoslice (unionProd S ∂Δ[n + 1]).ι
      ((unionProd S ∂Δ[n + 1]).ι.app _ ⟨_, ha'⟩)) :=
    isIso_toCoslice (range_π_le_unionProd S hj)
  exact rlp_restrictIdVertex _ _ (fun _ ↦ inferInstance) F

/-- **Extending a family of right Kan extensions.** Let `S` be a subcomplex of a quasicategory `X`
and `F` a map from `(S ⊗ Δ[n + 1]) ∪ (X ⊗ ∂Δ[n + 1])` to a quasicategory. If all pointwise cones
along `S` of the restriction of `F` to `X ⊗ {n + 1}` are limit cones, then `F` extends to
`X ⊗ Δ[n + 1]`. This is the dual of HTT Lemma 4.3.2.12 for a base that is a point. -/
theorem exists_extension_unionProd_boundary (F : (unionProd S ∂Δ[n + 1] : SSet) ⟶ D)
    (h : ∀ x : X _⦋0⦌, slice.IsLimit _ (pointwiseCone S.ι x
      (CartesianMonoidalCategory.lift (𝟙 X) (const (boundary.vertex n (Fin.last (n + 1)))) ≫
        unionProd.ι₁ S _ ≫ F) rfl)) :
    ∃ G : X ⊗ Δ[n + 1] ⟶ D, (unionProd S ∂Δ[n + 1]).ι ≫ G = F := by
  let e : X ⟶ (unionProd S ∂Δ[n + 1] : SSet) :=
    CartesianMonoidalCategory.lift (𝟙 X)
      (const (boundary.vertex n (Fin.last (n + 1)))) ≫ unionProd.ι₁ S _
  have he : e ≫ (unionProd S ∂Δ[n + 1]).ι = prismLast X (n + 1) := by
    rw [Category.assoc, unionProd.ι₁_ι, lift_whiskerLeft, const_comp, prismLast_def]
    exact congrArg (fun v ↦ CartesianMonoidalCategory.lift (𝟙 X) (const v))
      (boundary.vertex_val _ _)
  have hi (a : (unionProd S ∂Δ[n + 1] : SSet) _⦋0⦌) :
      (monomorphisms SSet.{u}).rlp (restrictIdVertex (unionProd S ∂Δ[n + 1]).ι a F) := by
    obtain ⟨⟨x, v⟩, hv⟩ := a
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    obtain rfl | hj := eq_or_ne j 0
    · exact rlp_restrictIdVertex_prism_zero S F e he x (h x) _ rfl
    · exact rlp_restrictIdVertex_prism_of_ne_zero S F hj _ rfl
  obtain ⟨G, hG, -⟩ := exists_forall_isLimit_pointwiseCone (unionProd S ∂Δ[n + 1]).ι F hi
    fun ⟨x, v⟩ hv ↦ (hv ⟨⟨(x, v), (mem_unionProd_iff _ _ _).2 (Or.inl
      (by rw [boundary_obj_eq_univ 0 (n + 1)]; trivial))⟩, rfl⟩).elim
  exact ⟨G, hG⟩

end comma

end SSet
