/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Op
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension

/-!
# Objectwise limits and colimits in functor quasicategories

Let `C` be a quasicategory and `p : K ⟶ Fun(S, C)` a diagram in a functor quasicategory. This file
proves that limits and colimits of `p` are computed at the vertices of `S`.

A cone over `p` whose value at every vertex of `S` is a limit cone in `C` is a limit cone. When the
diagram `p ≫ SSet.evalAt s C` has a limit cone for every vertex `s` of `S`, there is a cone over `p`
with these values, so `p` has a limit cone, and by uniqueness up to equivalence a cone over `p` is a
limit cone exactly when all its values are. The hypothesis cannot be dropped from this converse: if
`C` lacks limits, then `p` can have a limit cone whose values are not limit cones. The same holds
for colimits. Consequently `Fun(S, C)` has the limits and colimits of every size that `C` has, and
the evaluations and the restrictions along maps `S' ⟶ S` preserve them.

Both results on limits follow from the extension lemma for prisms on joins
`SSet.slice.IsLimit.exists_extension_unionProd`: for natural numbers `n` and `m` that are not both
zero, a map to a quasicategory `C` from the union of `(∂Δ[n] ⋆ K) × Δ[m]` and `(Δ[n] ⋆ K) × ∂Δ[m]`
extends to `(Δ[n] ⋆ K) × Δ[m]` as soon as its restriction to the corner `({n} ⋆ K) × {m}` is a
limit cone.

For `n ≥ 1` the lemma fills, simplex by simplex of `S`, the boundaries of the slice over a
diagram in `Fun(S, C)` that end at the given cone. This is the terminal vertex criterion
`SSet.isTerminalVertex_iff_last_vertex`. The cellwise lifting argument adapts the proofs of
`SSet.isTerminalVertex_of_forall_evalAt`, the analogous result for terminal vertices, and of
`SSet.exists_lift_pre_boundary_of_isTerminalVertex`.

For `n = 0` it extends, simplex by simplex of `S`, limit cones chosen at the vertices of `S` to a
family of cones parametrized by `S`: the restriction `Fun(Δ[0] ⋆ K, C) ⟶ Fun(K, C)` is a trivial
fibration from the limit cones onto the diagrams that have a limit
(`SSet.exists_lift_of_forall_boundary_succ`).

The results on colimits are dual, through the isomorphism `Fun(S, C)ᵒᵖ ≅ Fun(Sᵒᵖ, Cᵒᵖ)`
(`SSet.ihomOpIso`).

## Main results

* `SSet.slice.isLimit_of_forall_evalAt`, `SSet.coslice.isColimit_of_forall_evalAt`: limit cones and
  colimit cocones are detected objectwise.
* `SSet.slice.exists_forall_isLimit_evalAt`, `SSet.coslice.exists_forall_isColimit_evalAt`:
  objectwise limits and colimits assemble to a cone, respectively a cocone.
* `SSet.slice.exists_isLimit_of_forall_evalAt`, `SSet.coslice.exists_isColimit_of_forall_evalAt`:
  existence of limits and colimits.
* `SSet.slice.isLimit_iff_forall_evalAt`, `SSet.coslice.isColimit_iff_forall_evalAt`: limits and
  colimits are computed objectwise.
* `SSet.hasLimitsOfSize_ihom`, `SSet.preservesLimitsOfSize_evalAt`,
  `SSet.preservesLimitsOfSize_pre_app`, and their duals: limits and colimits of a given size in
  `Fun(S, C)`, and their preservation by evaluations and restrictions.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.3.2.15, Proposition 5.1.2.2 and Corollary 5.1.2.3.
-/

public section

universe w u

open CategoryTheory Limits Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory

namespace SSet

open Subcomplex join join.prism

variable {C K S : SSet.{u}}

/-- A boundary lifting problem against the restriction
`Fun(Δ[n + 1] ⋆ K, C) ⟶ Fun(∂Δ[n + 1] ⋆ K, C)` is an extension problem for a prism. It has a
solution when the cone of the last vertex of `Δ[n + 1]` at the last vertex of `Δ[m]` is a limit
cone. -/
private lemma exists_lift_pre_join_boundary [C.Quasicategory] {n m : ℕ}
    (t : (∂Δ[m] : SSet) ⟶ (ihom (join Δ[n + 1] K)).obj C)
    (b : Δ[m] ⟶ (ihom (join ∂Δ[n + 1] K)).obj C)
    (w : t ≫ (pre (join.map ∂Δ[n + 1].ι (𝟙 K))).app C = ∂Δ[m].ι ≫ b)
    {q : K ⟶ C} {d : (slice q) _⦋0⦌} (hd : slice.IsLimit q d)
    (hdv : (slice.objEquiv d).val =
      join.map (yonedaEquiv.symm (boundary.vertex n (Fin.last (n + 1)))) (𝟙 K) ≫
        ihomObj₀Equiv _ C (b.app _ (stdSimplex.obj₀Equiv.symm (Fin.last m)))) :
    ∃ l, ∂Δ[m].ι ≫ l = t ∧ l ≫ (pre (join.map ∂Δ[n + 1].ι (𝟙 K))).app C = b := by
  refine exists_lift_pre_of_exists_extension_unionProd_range _ ∂Δ[m] t b w fun f _ hf ↦
    hd.exists_extension_unionProd (Or.inl n.succ_ne_zero) f ?_
  rw [hdv, ihomObj₀Equiv_app, ← hf, corner_succ_left, yonedaEquiv_symm_zero]
  simp [lift_whiskerRight_assoc, comp_lift_assoc]

/-- A boundary lifting problem of positive dimension against the restriction
`Fun(Δ[0] ⋆ K, C) ⟶ Fun(∂Δ[0] ⋆ K, C)`, that is against `Fun(Δ[0] ⋆ K, C) ⟶ Fun(K, C)`, is an
extension problem for a prism. It has a solution when the cone at the last vertex of `∂Δ[m + 1]` is
a limit cone. -/
private lemma exists_lift_pre_join_boundary_zero [C.Quasicategory] {m : ℕ}
    (t : (∂Δ[m + 1] : SSet) ⟶ (ihom (join Δ[0] K)).obj C)
    (b : Δ[m + 1] ⟶ (ihom (join ∂Δ[0] K)).obj C)
    (w : t ≫ (pre (join.map ∂Δ[0].ι (𝟙 K))).app C = ∂Δ[m + 1].ι ≫ b)
    {q : K ⟶ C} {d : (slice q) _⦋0⦌} (hd : slice.IsLimit q d)
    (hdv : (slice.objEquiv d).val =
      ihomObj₀Equiv _ C (t.app _ (boundary.vertex m (Fin.last (m + 1))))) :
    ∃ l, ∂Δ[m + 1].ι ≫ l = t ∧ l ≫ (pre (join.map ∂Δ[0].ι (𝟙 K))).app C = b := by
  refine exists_lift_pre_of_exists_extension_unionProd_range _ ∂Δ[m + 1] t b w fun f hf _ ↦
    hd.exists_extension_unionProd (Or.inr m.succ_ne_zero) f ?_
  have h : (const (stdSimplex.obj₀Equiv.symm (Fin.last 0)) : Δ[0] ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hdv, ihomObj₀Equiv_app, ← hf, corner_succ_right, h, join.map_id, Category.assoc]

/-- **Limits in functor quasicategories are detected objectwise.** Let `C` be a quasicategory and
`p : K ⟶ Fun(S, C)` a diagram. A cone over `p` whose image under evaluation at every vertex `s`
of `S` is a limit cone over `p ≫ evalAt s C` is a limit cone. -/
theorem slice.isLimit_of_forall_evalAt [C.Quasicategory] {p : K ⟶ (ihom S).obj C}
    (c : (slice p) _⦋0⦌)
    (h : ∀ s : S _⦋0⦌, IsLimit (p ≫ evalAt s C)
      ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c)) :
    IsLimit p c := by
  rw [isLimit_iff, isTerminalVertex_iff_last_vertex]
  intro n σ₀ hlast
  let τ₀ := (homEquiv σ₀).val
  let v : Δ[0] ⟶ (∂Δ[n + 1] : SSet) := yonedaEquiv.symm (boundary.vertex n (Fin.last (n + 1)))
  let ρ := (pre (join.map ∂Δ[n + 1].ι (𝟙 K))).app C
  -- The vertices of `Fun(∂Δ[n + 1] ⋆ K, C)` whose restriction to the last cone is a limit cone.
  let P : ((ihom (join ∂Δ[n + 1] K)).obj C) _⦋0⦌ → Prop := fun z ↦
    ∃ (q : K ⟶ C) (d : (slice q) _⦋0⦌), IsLimit q d ∧
      (objEquiv d).val = join.map v (𝟙 K) ≫ ihomObj₀Equiv _ C z
  have hρ (m : ℕ) (t : (∂Δ[m] : SSet) ⟶ (ihom (join Δ[n + 1] K)).obj C)
      (b : Δ[m] ⟶ (ihom (join ∂Δ[n + 1] K)).obj C) (w : t ≫ ρ = ∂Δ[m].ι ≫ b)
      (hb : ∀ z, P (b.app _ z)) : ∃ l, ∂Δ[m].ι ≫ l = t ∧ l ≫ ρ = b := by
    obtain ⟨q, d, hd, hdv⟩ := hb (stdSimplex.obj₀Equiv.symm (Fin.last m))
    exact exists_lift_pre_join_boundary t b w hd hdv
  -- At every vertex of `S`, the last cone of the boundary is a limit cone.
  have hb (s : S _⦋0⦌) : P ((ihomSwapEquiv _ _ _ τ₀).app _ s) := by
    refine ⟨_, _, h s, ?_⟩
    rw [ihomObj₀Equiv_ihomSwapEquiv_app, objEquiv_map_app_coe, join.map_id, Category.id_comp,
      ← hlast, objEquiv_app_coe, Category.assoc]
  obtain ⟨l, -, hl⟩ := exists_lift_of_forall_boundary ρ P hρ (initial.to S) (initial.to _)
    (ihomSwapEquiv _ _ _ τ₀) (initial.hom_ext _ _) hb
  have hτ := comp_ihomSwapEquiv_eq_of_comp_pre (join.map ∂Δ[n + 1].ι (𝟙 K)) (g := τ₀) hl
  have hinr : join.inr _ _ ≫ ihomSwapEquiv _ _ _ l = p := by
    -- The cone map τ₀ abbreviates the underlying join map of homEquiv σ₀.
    have : join.inr _ _ ≫ τ₀ = p := (homEquiv σ₀).property
    rwa [← hτ, ← Category.assoc, join.inr_map, Category.id_comp] at this
  refine ⟨homEquiv.symm ⟨ihomSwapEquiv _ _ _ l, hinr⟩, hom_ext ?_⟩
  rw [homEquiv_comp_coe, Equiv.apply_symm_apply]
  exact hτ.symm

/-- Being a limit cone only depends on the underlying map `Δ[0] ⋆ K ⟶ C` of a cone. -/
private lemma slice.IsLimit.of_val_eq {q q' : K ⟶ C} {d : (slice q) _⦋0⦌} {d' : (slice q') _⦋0⦌}
    (hd : IsLimit q d) (h : (objEquiv d).val = (objEquiv d').val) : IsLimit q' d' := by
  obtain rfl : q = q' := by rw [← (objEquiv d).property, h, (objEquiv d').property]
  rwa [← objEquiv.injective (Subtype.ext h)]

namespace slice

variable [C.Quasicategory] {p : K ⟶ (ihom S).obj C}

/-- **Objectwise limits assemble to a cone.** Let `C` be a quasicategory and `p : K ⟶ Fun(S, C)` a
diagram such that `p ≫ evalAt s C` has a limit cone for every vertex `s` of `S`. Then there is a
cone over `p` whose image under evaluation at every vertex `s` of `S` is a limit cone. -/
theorem exists_forall_isLimit_evalAt (h : ∀ s : S _⦋0⦌, ∃ c, IsLimit (p ≫ evalAt s C) c) :
    ∃ c : (slice p) _⦋0⦌, ∀ s : S _⦋0⦌, IsLimit (p ≫ evalAt s C)
      ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c) := by
  let i : join ∂Δ[0] K ⟶ join Δ[0] K := join.map ∂Δ[0].ι (𝟙 K)
  -- The diagram `p`, indexed by `∂Δ[0] ⋆ K ≅ K`.
  let j : K ⟶ join (∂Δ[0] : SSet) K := join.inr _ _
  have : IsIso j := join.isIso_inr (by simp [boundary_zero])
  have hi : j ≫ i = join.inr _ _ := by simp [i, j]
  let p' : join ∂Δ[0] K ⟶ (ihom S).obj C := inv j ≫ p
  -- The vertices of `Fun(Δ[0] ⋆ K, C)` that are limit cones.
  let Q : ((ihom (join Δ[0] K)).obj C) _⦋0⦌ → Prop := fun z ↦
    ∃ (q : K ⟶ C) (d : (slice q) _⦋0⦌), IsLimit q d ∧ (objEquiv d).val = ihomObj₀Equiv _ C z
  obtain ⟨l, -, hl, hQ⟩ := exists_lift_of_forall_boundary_succ ((pre i).app C) Q
    (fun m t b w ht ↦ by
      obtain ⟨q, d, hd, hdv⟩ := ht (boundary.vertex m (Fin.last (m + 1)))
      exact exists_lift_pre_join_boundary_zero t b w hd hdv)
    (initial.to S) (initial.to _) (ihomSwapEquiv _ _ _ p') (initial.hom_ext _ _)
    (fun y ↦ (Subcomplex.not_nonempty_bot (X := S)
      ⟨(initial.to ((⊥ : S.Subcomplex) : SSet)).app _ y⟩).elim) fun s ↦ by
      obtain ⟨c, hc⟩ := h s
      refine ⟨(ihomObj₀Equiv _ C).symm (objEquiv c).val, ⟨_, c, hc, by simp⟩,
        (ihomObj₀Equiv _ C).injective ?_⟩
      rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, ihomObj₀Equiv_ihomSwapEquiv_app,
        ← cancel_epi j, reassoc_of% hi, (objEquiv c).property]
      simp [p']
  have hg : i ≫ ihomSwapEquiv _ _ _ l = p' := comp_ihomSwapEquiv_eq_of_comp_pre i hl
  refine ⟨objEquiv.symm ⟨ihomSwapEquiv _ _ _ l, by
    rw [← hi, Category.assoc, hg, IsIso.hom_inv_id_assoc]⟩, fun s ↦ ?_⟩
  obtain ⟨q, d, hd, hdv⟩ := hQ s
  refine hd.of_val_eq ?_
  have hs := ihomObj₀Equiv_ihomSwapEquiv_app (ihomSwapEquiv _ _ _ l) s
  rw [← ihomSwapEquiv_symm, Equiv.symm_apply_apply] at hs
  rw [hdv, objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp, hs]

/-- **Existence of limits in functor quasicategories.** Let `C` be a quasicategory. A diagram `p` in
`Fun(S, C)` has a limit cone when `p ≫ evalAt s C` has a limit cone for every vertex `s` of `S`. -/
theorem exists_isLimit_of_forall_evalAt
    (h : ∀ s : S _⦋0⦌, ∃ c, IsLimit (p ≫ evalAt s C) c) : ∃ c, IsLimit p c :=
  have ⟨c, hc⟩ := exists_forall_isLimit_evalAt h
  ⟨c, isLimit_of_forall_evalAt c hc⟩

/-- **Limits in functor quasicategories are computed objectwise.** Let `C` be a quasicategory and
`p : K ⟶ Fun(S, C)` a diagram such that `p ≫ evalAt s C` has a limit cone for every vertex `s` of
`S`. A cone over `p` is a limit cone exactly when its image under evaluation at every vertex `s` of
`S` is a limit cone. -/
theorem isLimit_iff_forall_evalAt (h : ∀ s : S _⦋0⦌, ∃ c, IsLimit (p ≫ evalAt s C) c)
    (c : (slice p) _⦋0⦌) : IsLimit p c ↔ ∀ s : S _⦋0⦌, IsLimit (p ≫ evalAt s C)
      ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c) := by
  refine ⟨fun hc s ↦ ?_, isLimit_of_forall_evalAt c⟩
  -- Compare `c` with a cone that is a limit cone at every vertex, by an equivalence.
  obtain ⟨c', hc'⟩ := exists_forall_isLimit_evalAt h
  obtain ⟨e⟩ := hc.nonempty_edge c'
  exact (isLimit_iff _).2 ((isTerminalVertex_iff_of_isEquivalence _
    (((isLimit_of_forall_evalAt c' hc').isEquivalence hc e).map
      (map (𝟙 K) (evalAt s C) (Category.id_comp _)))).1 ((isLimit_iff _).1 (hc' s)))

end slice

namespace coslice

variable (p : K ⟶ (ihom S).obj C)

/-- The diagram `Kᵒᵖ ⟶ Fun(Sᵒᵖ, Cᵒᵖ)` opposite to a diagram `p : K ⟶ Fun(S, C)`. -/
private noncomputable def opDiagram : K.op ⟶ (ihom S.op).obj C.op :=
  opFunctor.map p ≫ (ihomOpIso S C).hom

private lemma id_comp_opFunctor_map_comp_ihomOpIso_hom :
    𝟙 _ ≫ opFunctor.map p ≫ (ihomOpIso S C).hom = opDiagram p :=
  Category.id_comp _

private lemma opDiagram_comp_evalAt (s : S _⦋0⦌) :
    opDiagram p ≫ evalAt (S.opObjEquiv.symm s) C.op = opFunctor.map (p ≫ evalAt s C) := by
  rw [opDiagram, Category.assoc, ihomOpIso_hom_comp_evalAt, Functor.map_comp]

variable {p}

/-- The cone over `opDiagram p` opposite to a cocone under `p`. -/
private noncomputable def opCone (c : (coslice p) _⦋0⦌) : (slice (opDiagram p)) _⦋0⦌ :=
  (slice.map (𝟙 _) (ihomOpIso S C).hom (id_comp_opFunctor_map_comp_ihomOpIso_hom p)).app _
    ((slice (opFunctor.map p)).opObjEquiv ((opSliceIso p).hom.app _ c))

private lemma isColimit_iff_isLimit_opCone (c : (coslice p) _⦋0⦌) :
    IsColimit p c ↔ slice.IsLimit (opDiagram p) (opCone c) := by
  rw [isColimit_iff_isLimit_op]
  exact (slice.isLimit_map_iff_of_isIso _ _ _ _).symm

private lemma isColimit_evalAt_iff_isLimit_opCone (c : (coslice p) _⦋0⦌) (s : S _⦋0⦌) :
    IsColimit (p ≫ evalAt s C) ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c) ↔
      slice.IsLimit (opDiagram p ≫ evalAt (S.opObjEquiv.symm s) C.op)
        ((slice.map (𝟙 _) (evalAt (S.opObjEquiv.symm s) C.op) (Category.id_comp _)).app _
          (opCone c)) := by
  rw [isColimit_map_iff_isLimit_op (𝟙 K) (evalAt s C) _ (CategoryTheory.Functor.map_id _ _) rfl]
  have h : ∀ x : (slice (opFunctor.map p)) _⦋0⦌,
      (slice.objEquiv ((slice.map (𝟙 _) (opFunctor.map (evalAt s C)) (by simp) :
        slice (opFunctor.map p) ⟶ slice (opFunctor.map (p ≫ evalAt s C))).app _ x)).val =
      (slice.objEquiv ((slice.map (𝟙 _) (evalAt (S.opObjEquiv.symm s) C.op)
        (Category.id_comp _)).app _ ((slice.map (𝟙 _) (ihomOpIso S C).hom
          (id_comp_opFunctor_map_comp_ihomOpIso_hom p)).app _ x))).val := fun x ↦ by
    rw [slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe]
    simp only [join.map_id, Category.id_comp, Category.assoc, ihomOpIso_hom_comp_evalAt]
  exact ⟨fun hc ↦ hc.of_val_eq (h _), fun hc ↦ hc.of_val_eq (h _).symm⟩

private lemma exists_isLimit_opDiagram_evalAt
    (h : ∀ s : S _⦋0⦌, ∃ c, IsColimit (p ≫ evalAt s C) c) (s : S.op _⦋0⦌) :
    ∃ c, slice.IsLimit (opDiagram p ≫ evalAt s C.op) c := by
  obtain ⟨s, rfl⟩ := S.opObjEquiv.symm.surjective s
  rw [opDiagram_comp_evalAt]
  exact (exists_isColimit_iff_exists_isLimit_op _).1 (h s)

variable [C.Quasicategory]

/-- **Colimits in functor quasicategories are detected objectwise.** Let `C` be a quasicategory and
`p : K ⟶ Fun(S, C)` a diagram. A cocone under `p` whose image under evaluation at every vertex `s`
of `S` is a colimit cocone under `p ≫ evalAt s C` is a colimit cocone. -/
theorem isColimit_of_forall_evalAt (c : (coslice p) _⦋0⦌)
    (h : ∀ s : S _⦋0⦌, IsColimit (p ≫ evalAt s C)
      ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c)) :
    IsColimit p c := by
  rw [isColimit_iff_isLimit_opCone]
  refine slice.isLimit_of_forall_evalAt _ fun s ↦ ?_
  obtain ⟨s, rfl⟩ := S.opObjEquiv.symm.surjective s
  exact (isColimit_evalAt_iff_isLimit_opCone c s).1 (h s)

/-- **Colimits in functor quasicategories are computed objectwise.** Let `C` be a quasicategory and
`p : K ⟶ Fun(S, C)` a diagram such that `p ≫ evalAt s C` has a colimit cocone for every vertex `s`
of `S`. A cocone under `p` is a colimit cocone exactly when its image under evaluation at every
vertex `s` of `S` is a colimit cocone. -/
theorem isColimit_iff_forall_evalAt (h : ∀ s : S _⦋0⦌, ∃ c, IsColimit (p ≫ evalAt s C) c)
    (c : (coslice p) _⦋0⦌) : IsColimit p c ↔ ∀ s : S _⦋0⦌, IsColimit (p ≫ evalAt s C)
      ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c) := by
  refine ⟨fun hc s ↦ ?_, isColimit_of_forall_evalAt c⟩
  rw [isColimit_iff_isLimit_opCone,
    slice.isLimit_iff_forall_evalAt (exists_isLimit_opDiagram_evalAt h)] at hc
  exact (isColimit_evalAt_iff_isLimit_opCone c s).2 (hc _)

/-- **Existence of colimits in functor quasicategories.** Let `C` be a quasicategory. A diagram `p`
in `Fun(S, C)` has a colimit cocone when `p ≫ evalAt s C` has a colimit cocone for every vertex `s`
of `S`. -/
theorem exists_isColimit_of_forall_evalAt
    (h : ∀ s : S _⦋0⦌, ∃ c, IsColimit (p ≫ evalAt s C) c) : ∃ c, IsColimit p c := by
  rw [exists_isColimit_iff_exists_isLimit_op]
  exact (slice.exists_isLimit_iff_of_isIso (𝟙 _) (ihomOpIso S C).hom (Category.id_comp _)).1
    (slice.exists_isLimit_of_forall_evalAt (exists_isLimit_opDiagram_evalAt h))

/-- **Objectwise colimits assemble to a cocone.** Let `C` be a quasicategory and
`p : K ⟶ Fun(S, C)` a diagram such that `p ≫ evalAt s C` has a colimit cocone for every vertex `s`
of `S`. Then there is a cocone under `p` whose image under evaluation at every vertex `s` of `S` is
a colimit cocone. -/
theorem exists_forall_isColimit_evalAt
    (h : ∀ s : S _⦋0⦌, ∃ c, IsColimit (p ≫ evalAt s C) c) :
    ∃ c : (coslice p) _⦋0⦌, ∀ s : S _⦋0⦌, IsColimit (p ≫ evalAt s C)
      ((map (𝟙 K) (evalAt s C) (Category.id_comp _)).app _ c) :=
  have ⟨c, hc⟩ := exists_isColimit_of_forall_evalAt h
  ⟨c, (isColimit_iff_forall_evalAt h c).1 hc⟩

end coslice

/-! ### Limits and colimits of a given size -/

section Size

variable {C D S S' : SSet.{max w u}} [C.Quasicategory]

/-- The functor quasicategory `Fun(S, C)` has the limits of size `w` that `C` has. -/
instance hasLimitsOfSize_ihom [C.HasLimitsOfSize.{w}] :
    ((ihom S).obj C).HasLimitsOfSize.{w} where
  exists_isLimit _ _ :=
    slice.exists_isLimit_of_forall_evalAt fun _ ↦ HasLimitsOfSize.exists_isLimit _

/-- The functor quasicategory `Fun(S, C)` has the colimits of size `w` that `C` has. -/
instance hasColimitsOfSize_ihom [C.HasColimitsOfSize.{w}] :
    ((ihom S).obj C).HasColimitsOfSize.{w} where
  exists_isColimit _ _ :=
    coslice.exists_isColimit_of_forall_evalAt fun _ ↦ HasColimitsOfSize.exists_isColimit _

/-- If `C` has limits of size `w`, then evaluation `Fun(S, C) ⟶ C` at a vertex of `S` preserves
them. -/
instance preservesLimitsOfSize_evalAt [C.HasLimitsOfSize.{w}] (s : S _⦋0⦌) :
    PreservesLimitsOfSize.{w} (evalAt s C) where
  isLimit_map _ p q h c hc := by
    obtain rfl : p ≫ evalAt s C = q := by simpa using h
    exact (slice.isLimit_iff_forall_evalAt
      (fun _ ↦ HasLimitsOfSize.exists_isLimit _) c).1 hc s

/-- If `C` has colimits of size `w`, then evaluation `Fun(S, C) ⟶ C` at a vertex of `S` preserves
them. -/
instance preservesColimitsOfSize_evalAt [C.HasColimitsOfSize.{w}] (s : S _⦋0⦌) :
    PreservesColimitsOfSize.{w} (evalAt s C) where
  isColimit_map _ p q h c hc := by
    obtain rfl : p ≫ evalAt s C = q := by simpa using h
    exact (coslice.isColimit_iff_forall_evalAt
      (fun _ ↦ HasColimitsOfSize.exists_isColimit _) c).1 hc s

/-- A map `F : D ⟶ Fun(S, C)` preserves limits of size `w` when its composites with the evaluations
at the vertices of `S` do. -/
lemma preservesLimitsOfSize_of_forall_evalAt (F : D ⟶ (ihom S).obj C)
    (h : ∀ s : S _⦋0⦌, PreservesLimitsOfSize.{w} (F ≫ evalAt s C)) :
    PreservesLimitsOfSize.{w} F where
  isLimit_map _ p q hq c hc := by
    refine slice.isLimit_of_forall_evalAt _ fun s ↦ ?_
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
    simp only [slice.map_comp, Category.id_comp]
    exact (h s).isLimit_map (by simp [← hq]) hc

/-- A map `F : D ⟶ Fun(S, C)` preserves colimits of size `w` when its composites with the
evaluations at the vertices of `S` do. -/
lemma preservesColimitsOfSize_of_forall_evalAt (F : D ⟶ (ihom S).obj C)
    (h : ∀ s : S _⦋0⦌, PreservesColimitsOfSize.{w} (F ≫ evalAt s C)) :
    PreservesColimitsOfSize.{w} F where
  isColimit_map _ p q hq c hc := by
    refine coslice.isColimit_of_forall_evalAt _ fun s ↦ ?_
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
    simp only [coslice.map_comp, Category.id_comp]
    exact (h s).isColimit_map (by simp [← hq]) hc

/-- If `C` has limits of size `w`, then restriction `Fun(S, C) ⟶ Fun(S', C)` along a map
`f : S' ⟶ S` preserves them. -/
instance preservesLimitsOfSize_pre_app [C.HasLimitsOfSize.{w}] (f : S' ⟶ S) :
    PreservesLimitsOfSize.{w} ((pre f).app C) :=
  preservesLimitsOfSize_of_forall_evalAt _ fun s ↦ by
    rw [pre_app_comp_evalAt]
    infer_instance

/-- If `C` has colimits of size `w`, then restriction `Fun(S, C) ⟶ Fun(S', C)` along a map
`f : S' ⟶ S` preserves them. -/
instance preservesColimitsOfSize_pre_app [C.HasColimitsOfSize.{w}] (f : S' ⟶ S) :
    PreservesColimitsOfSize.{w} ((pre f).app C) :=
  preservesColimitsOfSize_of_forall_evalAt _ fun s ↦ by
    rw [pre_app_comp_evalAt]
    infer_instance

end Size

/-! ### Checks -/

/-- Over an empty simplicial set `S`, every cone in `Fun(S, C)` is a limit cone: `Fun(S, C)` is a
point. -/
example (hS : ¬ S.Nonempty) {p : K ⟶ (ihom S).obj C} (c : (slice p) _⦋0⦌) : slice.IsLimit p c :=
  slice.isLimit_of_isTerminal p
    (isTerminalTensorUnit.ofIso (powZero (isInitialOfNotNonempty hS)).symm) c

/-- For a terminal simplicial set `S`, such as `Δ[0]`, a cone in `Fun(S, C)` is a limit cone
exactly when its value is a limit cone in `C`: evaluation at the vertex is an isomorphism. -/
example (hS : IsTerminal S) {p : K ⟶ (ihom S).obj C} (x : S _⦋0⦌) (c : (slice p) _⦋0⦌) :
    slice.IsLimit (p ≫ evalAt x C)
      ((slice.map (𝟙 K) (evalAt x C) (Category.id_comp _)).app _ c) ↔ slice.IsLimit p c :=
  have := isIso_evalAt_of_isTerminal hS x C
  slice.isLimit_map_iff_of_isIso _ _ _ c

/-- For a terminal simplicial set `S`, such as `Δ[0]`, a cocone in `Fun(S, C)` is a colimit cocone
exactly when its value is a colimit cocone in `C`. -/
example (hS : IsTerminal S) {p : K ⟶ (ihom S).obj C} (x : S _⦋0⦌) (c : (coslice p) _⦋0⦌) :
    coslice.IsColimit (p ≫ evalAt x C)
      ((coslice.map (𝟙 K) (evalAt x C) (Category.id_comp _)).app _ c) ↔ coslice.IsColimit p c :=
  have := isIso_evalAt_of_isTerminal hS x C
  coslice.isColimit_map_iff_of_isIso _ _ _ c

section Preorder

variable {P : Type u} [Preorder P] {p : K ⟶ (ihom S).obj (nerve P)} (c : (coslice p) _⦋0⦌)

/-- In the nerve of a preorder, the value at a vertex `s` of a cocone in `Fun(S, C)` is a colimit
cocone exactly when its cone point is a least upper bound of the values at `s` of the diagram. -/
private lemma isColimit_evalAt_nerve_iff_isLUB (s : S _⦋0⦌) :
    coslice.IsColimit (p ≫ evalAt s (nerve P))
        ((coslice.map (𝟙 K) (evalAt s (nerve P)) (Category.id_comp _)).app _ c) ↔
      IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv ((evalAt s (nerve P)).app _ (p.app _ k)))
        (nerveEquiv ((evalAt s (nerve P)).app _ ((coslice.π p).app _ c))) := by
  rw [coslice.isColimit_iff_isLUB, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    coslice.map_π]
  simp

/-- For the nerve of a preorder, a cocone whose value at every vertex of `S` is a least upper bound
is a colimit cocone. -/
example (h : ∀ s : S _⦋0⦌,
    IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv ((evalAt s (nerve P)).app _ (p.app _ k)))
      (nerveEquiv ((evalAt s (nerve P)).app _ ((coslice.π p).app _ c)))) :
    coslice.IsColimit p c :=
  coslice.isColimit_of_forall_evalAt c fun s ↦ (isColimit_evalAt_nerve_iff_isLUB c s).2 (h s)

/-- For the nerve of a preorder, when the values of a diagram have a least upper bound at every
vertex of `S`, a cocone is a colimit cocone exactly when all its values are least upper bounds. -/
example (h : ∀ s : S _⦋0⦌, ∃ b, IsLUB
    (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv ((evalAt s (nerve P)).app _ (p.app _ k))) b) :
    coslice.IsColimit p c ↔ ∀ s : S _⦋0⦌,
      IsLUB (Set.range fun k : K _⦋0⦌ ↦ nerveEquiv ((evalAt s (nerve P)).app _ (p.app _ k)))
        (nerveEquiv ((evalAt s (nerve P)).app _ ((coslice.π p).app _ c))) := by
  rw [coslice.isColimit_iff_forall_evalAt fun s ↦
    (coslice.exists_isColimit_iff_exists_isLUB _).2 (by simpa using h s)]
  exact forall_congr' (isColimit_evalAt_nerve_iff_isLUB c)

end Preorder

end SSet
