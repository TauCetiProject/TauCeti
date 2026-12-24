/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.JoinVertex

/-!
# The comparison of cylinders on cones with joins

For simplicial sets `K` and `L`, there is a natural map `(Δ[0] ⋆ L) ⊗ K ⟶ K ⋆ L` which collapses
`L ⊗ K` onto `L` and is the projection to `K` over the cone point. Through `Δ[0] ⋆ Δ[n] ≅ Δ[n + 1]`
it gives maps `Δ[n + 1] ⊗ K ⟶ K ⋆ Δ[n]`, by which a map from a join with `Δ[n]`, such as a simplex
of a slice, becomes an `(n + 1)`-simplex of `Fun(K, X)`.

## Main definitions and results

* `SSet.join.coneTensor K L`: the comparison `(Δ[0] ⋆ L) ⊗ K ⟶ K ⋆ L`, with its restrictions to the
  cone point and to the base and its naturality in `K` and `L`.
* `SSet.join.coneTensor_π`: the comparison is compatible with the projections of the joins to
  `Δ[1]`.
* `SSet.join.coneIso_inv_whiskerRight_coneTensor_joinVertexIso_hom`: for `K = Δ[n]` and `L = Δ[0]`
  it is the collapse
  `Δ[1] ⊗ Δ[n] ⟶ Δ[n + 1]` of `SSet.prodStdSimplex.toJoinVertex`.

## References

* J. Lurie, *Higher Topos Theory*, §4.2.1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace SSet.join

variable (K L : SSet.{u}) {K' L' : SSet.{u}}

/-- The natural map `(Δ[0] ⋆ L) ⊗ K ⟶ K ⋆ L` which is the projection to `K` over the cone point and
the projection to `L` over `L`. -/
noncomputable def coneTensor : join Δ[0] L ⊗ K ⟶ join K L :=
  homEquiv.symm
    { p := (homEquiv (fst _ K)).p
      left := (joinFiber _ 0).ι ≫ snd _ _
      right := (homEquiv (fst (join Δ[0] L) K)).right }

/-- The comparison `(Δ[0] ⋆ L) ⊗ K ⟶ K ⋆ L` lies over the same map to `Δ[1]` as the projection to
`Δ[0] ⋆ L`. -/
@[reassoc (attr := simp)]
lemma coneTensor_π : coneTensor K L ≫ π K L = fst _ _ ≫ π Δ[0] L := by
  rw [coneTensor, homEquiv_symm_comp_π, homEquiv_p]

/-- The form of `coneTensor_π` for the join data of the two maps. -/
private lemma homEquiv_coneTensor_p :
    (homEquiv (coneTensor K L)).p = (homEquiv (fst (join Δ[0] L) K)).p := by
  rw [homEquiv_p, coneTensor_π, homEquiv_p]

variable {K L} in
/-- The map to `K` in the join data of the comparison is the projection to `K`. -/
private lemma homEquiv_coneTensor_left_app {n : SimplexCategoryᵒᵖ}
    (x : (join Δ[0] L ⊗ K : SSet.{u}).obj n)
    (hx : x ∈ (joinFiber (homEquiv (coneTensor K L)).p 0).obj n) :
    (homEquiv (coneTensor K L)).left.app n ⟨x, hx⟩ = (snd _ K).app n x :=
  -- The join data defining `coneTensor K L` has the restriction of `snd` as its map to `K`, whose
  -- value at `⟨x, _⟩` is `snd` at `x`, by definition of the inclusion of a subcomplex.
  JoinData.congr_left_app (homEquiv.apply_symm_apply _) x hx (by rwa [homEquiv_coneTensor_p] at hx)

variable {K L} in
/-- The map to `L` in the join data of the comparison is that of the projection to `Δ[0] ⋆ L`. -/
private lemma homEquiv_coneTensor_right_app {n : SimplexCategoryᵒᵖ}
    (x : (join Δ[0] L ⊗ K : SSet.{u}).obj n)
    (hx : x ∈ (joinFiber (homEquiv (coneTensor K L)).p 1).obj n) :
    (homEquiv (coneTensor K L)).right.app n ⟨x, hx⟩ =
      (homEquiv (fst (join Δ[0] L) K)).right.app n
        ⟨x, by rwa [homEquiv_coneTensor_p] at hx⟩ :=
  -- The join data defining `coneTensor K L` has this map as its field `right`.
  JoinData.congr_right_app (homEquiv.apply_symm_apply _) x hx (by rwa [homEquiv_coneTensor_p] at hx)

section precomp

variable {K L} {Z : SSet.{u}} (F : Z ⟶ join Δ[0] L ⊗ K)

private lemma precomp_coneTensor_p :
    ((homEquiv (coneTensor K L)).precomp F).p = ((homEquiv (fst (join Δ[0] L) K)).precomp F).p := by
  rw [JoinData.precomp_p, JoinData.precomp_p, homEquiv_coneTensor_p]

-- In the next two lemmas the pairs `⟨F z, _⟩` produced by `JoinData.precomp_left_app` and
-- `JoinData.precomp_right_app` carry the proof that `z` lies over a vertex along `F ≫ p`. This is
-- the statement about `F z` along `p` only by definition, so the lemmas are chained, not rewritten.
private lemma precomp_coneTensor_left_app {n : SimplexCategoryᵒᵖ} (z : Z.obj n)
    (hz : z ∈ (joinFiber ((homEquiv (coneTensor K L)).precomp F).p 0).obj n) :
    ((homEquiv (coneTensor K L)).precomp F).left.app n ⟨z, hz⟩ = (F ≫ snd _ K).app n z :=
  (JoinData.precomp_left_app _ F z hz).trans
    ((homEquiv_coneTensor_left_app (F.app n z) hz).trans (NatTrans.comp_app_apply F _ n z).symm)

private lemma precomp_coneTensor_right_app {n : SimplexCategoryᵒᵖ} (z : Z.obj n)
    (hz : z ∈ (joinFiber ((homEquiv (coneTensor K L)).precomp F).p 1).obj n) :
    ((homEquiv (coneTensor K L)).precomp F).right.app n ⟨z, hz⟩ =
      ((homEquiv (fst (join Δ[0] L) K)).precomp F).right.app n
        ⟨z, by rwa [precomp_coneTensor_p] at hz⟩ :=
  (JoinData.precomp_right_app _ F z hz).trans
    ((homEquiv_coneTensor_right_app (F.app n z) hz).trans
      (JoinData.precomp_right_app _ F z (by rwa [precomp_coneTensor_p] at hz)).symm)

end precomp

/-- Over the cone point, the comparison `(Δ[0] ⋆ L) ⊗ K ⟶ K ⋆ L` is the inclusion of `K`. -/
@[reassoc (attr := simp)]
lemma inl_whiskerRight_coneTensor :
    inl Δ[0] L ▷ K ≫ coneTensor K L = snd _ _ ≫ inl K L := by
  apply homEquiv.injective
  rw [homEquiv_comp, homEquiv_comp]
  refine JoinData.ext ?_ (fun n x _ hx' ↦ ?_) (fun n x _ hx' ↦ ?_)
  · rw [precomp_coneTensor_p, JoinData.precomp_p, JoinData.precomp_p, homEquiv_p, homEquiv_p,
      whiskerRight_fst_assoc, inl_π, inl_π, comp_const, comp_const]
  · rw [precomp_coneTensor_left_app, whiskerRight_snd]
    exact ((JoinData.precomp_left_app _ _ x hx').trans
      (homEquiv_inl_left_app ((snd Δ[0] K).app n x) hx')).symm
  · rw [JoinData.precomp_p, homEquiv_p, inl_π, comp_const] at hx'
    simp at hx'

/-- Over the base `L`, the comparison `(Δ[0] ⋆ L) ⊗ K ⟶ K ⋆ L` is the projection to `L`. -/
@[reassoc (attr := simp)]
lemma inr_whiskerRight_coneTensor :
    inr Δ[0] L ▷ K ≫ coneTensor K L = fst _ _ ≫ inr K L := by
  have h : (homEquiv (fst (join Δ[0] L) K)).precomp (inr Δ[0] L ▷ K) =
      (homEquiv (inr Δ[0] L)).precomp (fst _ K) := by
    rw [← homEquiv_comp, ← homEquiv_comp, whiskerRight_fst]
  apply homEquiv.injective
  rw [homEquiv_comp, homEquiv_comp]
  refine JoinData.ext ?_ (fun n x hx hx' ↦ ?_) (fun n x hx hx' ↦ ?_)
  · rw [precomp_coneTensor_p, JoinData.precomp_p, JoinData.precomp_p, homEquiv_p, homEquiv_p,
      whiskerRight_fst_assoc, inr_π, inr_π]
  · rw [JoinData.precomp_p, homEquiv_p, inr_π, comp_const] at hx'
    simp at hx'
  · have hx₁ : x ∈ (joinFiber ((homEquiv (inr Δ[0] L)).precomp (fst L K)).p 1).obj n := by simp
    rw [precomp_coneTensor_right_app, JoinData.congr_right_app h x _ hx₁]
    -- Both sides are the projection of `x` to `L`.
    exact ((JoinData.precomp_right_app _ _ x hx₁).trans (homEquiv_inr_right_app _ _)).trans
      ((JoinData.precomp_right_app _ _ x hx').trans (homEquiv_inr_right_app _ _)).symm

/-- The comparison `(Δ[0] ⋆ L) ⊗ K ⟶ K ⋆ L` is natural in `L`. -/
@[reassoc]
lemma map_whiskerRight_coneTensor (g : L ⟶ L') :
    map (𝟙 Δ[0]) g ▷ K ≫ coneTensor K L' = coneTensor K L ≫ map (𝟙 K) g := by
  have h : (homEquiv (fst (join Δ[0] L') K)).precomp (map (𝟙 Δ[0]) g ▷ K) =
      (homEquiv (fst _ K)).postcomp (𝟙 Δ[0]) g := by
    rw [← homEquiv_comp, ← homEquiv_comp_map, whiskerRight_fst]
  apply homEquiv.injective
  rw [homEquiv_comp, homEquiv_comp_map]
  refine JoinData.ext ?_ (fun _ x _ _ ↦ ?_) (fun _ x hx hx' ↦ ?_)
  · rw [precomp_coneTensor_p, h, JoinData.postcomp_p, JoinData.postcomp_p, homEquiv_coneTensor_p]
  · rw [precomp_coneTensor_left_app, JoinData.postcomp_left_app, homEquiv_coneTensor_left_app,
      whiskerRight_snd, NatTrans.id_app, ConcreteCategory.id_apply]
  · have hx₁ : x ∈ (joinFiber ((homEquiv (fst _ K)).postcomp (𝟙 Δ[0]) g).p 1).obj _ := by
      rw [JoinData.postcomp_p, homEquiv_coneTensor_p] at hx'
      rwa [JoinData.postcomp_p]
    rw [precomp_coneTensor_right_app, JoinData.postcomp_right_app, homEquiv_coneTensor_right_app,
      JoinData.congr_right_app h x _ hx₁, JoinData.postcomp_right_app]

/-- The comparison `(Δ[0] ⋆ L) ⊗ K ⟶ K ⋆ L` is natural in `K`. -/
@[reassoc]
lemma whiskerLeft_coneTensor (f : K ⟶ K') :
    join Δ[0] L ◁ f ≫ coneTensor K' L = coneTensor K L ≫ map f (𝟙 L) := by
  have h : (homEquiv (fst (join Δ[0] L) K')).precomp (join Δ[0] L ◁ f) = homEquiv (fst _ K) := by
    rw [← homEquiv_comp, whiskerLeft_fst]
  apply homEquiv.injective
  rw [homEquiv_comp, homEquiv_comp_map]
  refine JoinData.ext ?_ (fun _ x _ _ ↦ ?_) (fun _ x hx hx' ↦ ?_)
  · rw [precomp_coneTensor_p, h, JoinData.postcomp_p, homEquiv_coneTensor_p]
  · rw [precomp_coneTensor_left_app, JoinData.postcomp_left_app, homEquiv_coneTensor_left_app,
      whiskerLeft_snd, NatTrans.comp_app_apply]
  · rw [precomp_coneTensor_right_app, JoinData.postcomp_right_app, homEquiv_coneTensor_right_app,
      JoinData.congr_right_app h x _ (by rwa [JoinData.postcomp_p, homEquiv_coneTensor_p] at hx'),
      NatTrans.id_app, ConcreteCategory.id_apply]

/-- For `K = Δ[n]` and `L = Δ[0]`, the comparison `(Δ[0] ⋆ L) ⊗ K ⟶ K ⋆ L` is the collapse
`Δ[1] ⊗ Δ[n] ⟶ Δ[n + 1]` of `{1} × Δ[n]` to the last vertex. -/
theorem coneIso_inv_whiskerRight_coneTensor_joinVertexIso_hom (n : ℕ) :
    (coneIso 0).inv ▷ Δ[n] ≫ coneTensor Δ[n] Δ[0] ≫ (joinVertexIso ⦋n⦌).hom =
      prodStdSimplex.toJoinVertex.{u} n := by
  have h₁ : stdSimplex.δ.{u} 1 ≫ (coneIso 0).inv = inl Δ[0] Δ[0] := by
    rw [← const_zero_comp_coneIso_inv, ← SimplexCategory.δ_one_eq_const]
    -- The coface `stdSimplex.δ 1` is `stdSimplex.map (SimplexCategory.δ 1)`, by definition.
    rfl
  -- The target `stdSimplex.obj (joinVertex.obj ⦋n⦌)` of `(joinVertexIso ⦋n⦌).hom` is `Δ[n + 1]`
  -- only by definition, so both restrictions are computed before comparing them.
  have e₁ : stdSimplex.δ 1 ▷ Δ[n] ≫ (coneIso 0).inv ▷ Δ[n] ≫ coneTensor Δ[n] Δ[0] ≫
      (joinVertexIso ⦋n⦌).hom =
        snd _ _ ≫ stdSimplex.map (SimplexCategory.joinVertexInl ⦋n⦌) := by
    rw [← comp_whiskerRight_assoc, h₁, inl_whiskerRight_coneTensor_assoc,
      inl_comp_joinVertexIso_hom]
  have e₀ : stdSimplex.δ 0 ▷ Δ[n] ≫ (coneIso 0).inv ▷ Δ[n] ≫ coneTensor Δ[n] Δ[0] ≫
      (joinVertexIso ⦋n⦌).hom =
        fst _ _ ≫ stdSimplex.map (SimplexCategory.joinVertexInr ⦋n⦌) := by
    rw [← comp_whiskerRight_assoc, δ_zero_comp_coneIso_inv, inr_whiskerRight_coneTensor_assoc,
      inr_comp_joinVertexIso_hom]
  refine stdSimplex.hom_ext_cylinder ?_ ?_
  · rw [prodStdSimplex.whiskerRight_δ_one_toJoinVertex]
    refine e₁.trans ?_
    rw [SimplexCategory.joinVertexInl_mk]
    -- The coface `stdSimplex.δ i` is `stdSimplex.map (SimplexCategory.δ i)`, by definition.
    rfl
  · rw [prodStdSimplex.whiskerRight_δ_zero_toJoinVertex]
    refine e₀.trans ?_
    rw [SimplexCategory.joinVertexInr_mk]
    refine stdSimplex.hom_ext fun y ↦ stdSimplex.ext _ _ fun i ↦ ?_
    -- Both maps send every simplex to the constant simplex at the last vertex, by definition.
    rfl

end SSet.join
