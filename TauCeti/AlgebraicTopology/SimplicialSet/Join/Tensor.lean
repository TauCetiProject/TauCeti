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

/-- Over the cone point, the comparison `(Δ[0] ⋆ L) ⊗ K ⟶ K ⋆ L` is the inclusion of `K`. -/
@[reassoc (attr := simp)]
lemma inl_whiskerRight_coneTensor :
    inl Δ[0] L ▷ K ≫ coneTensor K L = snd _ _ ≫ inl K L := by
  apply homEquiv.injective
  rw [homEquiv_comp, homEquiv_comp, coneTensor, Equiv.apply_symm_apply]
  refine JoinData.ext ?_ (fun n x _ hx' ↦ ?_) (fun n x _ hx' ↦ ?_)
  · rw [JoinData.precomp_p, JoinData.precomp_p, homEquiv_p, homEquiv_p, whiskerRight_fst_assoc,
      inl_π, inl_π, comp_const, comp_const]
  · -- The join data of `coneTensor K L` sends a pair over the cone point to its second component.
    exact (homEquiv_inl_left_app ((snd Δ[0] K).app n x) hx').symm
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
  rw [homEquiv_comp, homEquiv_comp, coneTensor, Equiv.apply_symm_apply]
  refine JoinData.ext ?_ (fun n x hx hx' ↦ ?_) (fun n x hx hx' ↦ ?_)
  · rw [JoinData.precomp_p, JoinData.precomp_p, homEquiv_p, homEquiv_p, whiskerRight_fst_assoc,
      inr_π, inr_π]
  · rw [JoinData.precomp_p, homEquiv_p, inr_π, comp_const] at hx'
    simp at hx'
  · refine (JoinData.congr_right_app h x hx (by simp)).trans ?_
    exact (homEquiv_inr_right_app (K := Δ[0]) ((fst L K).app n x) _).trans
      (homEquiv_inr_right_app (K := K) ((fst L K).app n x) hx').symm

/-- The comparison `(Δ[0] ⋆ L) ⊗ K ⟶ K ⋆ L` is natural in `L`. -/
@[reassoc]
lemma map_whiskerRight_coneTensor (g : L ⟶ L') :
    map (𝟙 Δ[0]) g ▷ K ≫ coneTensor K L' = coneTensor K L ≫ map (𝟙 K) g := by
  have h : (homEquiv (fst (join Δ[0] L') K)).precomp (map (𝟙 Δ[0]) g ▷ K) =
      (homEquiv (fst _ K)).postcomp (𝟙 Δ[0]) g := by
    rw [← homEquiv_comp, ← homEquiv_comp_map, whiskerRight_fst]
  apply homEquiv.injective
  rw [homEquiv_comp, homEquiv_comp_map, coneTensor, coneTensor, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, JoinData.postcomp_mk]
  have hp := (congrArg JoinData.p h).trans (JoinData.postcomp_p _ _ _)
  refine JoinData.ext hp (fun _ _ _ _ ↦ rfl) (fun _ x hx hx' ↦ ?_)
  exact (JoinData.congr_right_app h x hx (by rwa [JoinData.postcomp_p])).trans
    (JoinData.postcomp_right_app _ _ _ _ _)

/-- The comparison `(Δ[0] ⋆ L) ⊗ K ⟶ K ⋆ L` is natural in `K`. -/
@[reassoc]
lemma whiskerLeft_coneTensor (f : K ⟶ K') :
    join Δ[0] L ◁ f ≫ coneTensor K' L = coneTensor K L ≫ map f (𝟙 L) := by
  apply homEquiv.injective
  have h : (homEquiv (fst (join Δ[0] L) K')).precomp (join Δ[0] L ◁ f) = homEquiv (fst _ K) := by
    rw [← homEquiv_comp, whiskerLeft_fst]
  rw [homEquiv_comp, homEquiv_comp_map, coneTensor, coneTensor, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, JoinData.postcomp_mk]
  have hp := congrArg JoinData.p h
  refine JoinData.ext hp (fun _ _ _ _ ↦ rfl) (fun _ x hx hx' ↦ ?_)
  exact JoinData.congr_right_app h x hx hx'

/-- Two maps from a cylinder to a standard simplex agree when they agree on both ends. -/
private lemma hom_ext_cylinder {m : ℕ} {f g : Δ[1] ⊗ K ⟶ Δ[m]}
    (h₁ : stdSimplex.δ 1 ▷ K ≫ f = stdSimplex.δ 1 ▷ K ≫ g)
    (h₀ : stdSimplex.δ 0 ▷ K ≫ f = stdSimplex.δ 0 ▷ K ≫ g) : f = g := by
  have key (i : Fin 2) (v : Δ[0] _⦋0⦌) (k : K _⦋0⦌)
      (h : stdSimplex.δ i ▷ K ≫ f = stdSimplex.δ i ▷ K ≫ g) :
      f.app _ ((stdSimplex.δ i).app _ v, k) = g.app _ ((stdSimplex.δ i).app _ v, k) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) ((v, k) : (Δ[0] ⊗ K) _⦋0⦌) :)
  refine stdSimplex.hom_ext fun ⟨a, k⟩ ↦ ?_
  obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  have ha (i : Fin 2) : (stdSimplex.δ i).app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) =
      stdSimplex.obj₀Equiv.{u}.symm (i.succAbove 0) := by
    rw [stdSimplex.hom_app_obj₀Equiv_symm]
    rfl
  fin_cases a
  · exact ha 1 ▸ key 1 _ k h₁
  · exact ha 0 ▸ key 0 _ k h₀

/-- For `K = Δ[n]` and `L = Δ[0]`, the comparison `(Δ[0] ⋆ L) ⊗ K ⟶ K ⋆ L` is the collapse
`Δ[1] ⊗ Δ[n] ⟶ Δ[n + 1]` of `{1} × Δ[n]` to the last vertex. -/
theorem coneIso_inv_whiskerRight_coneTensor_joinVertexIso_hom (n : ℕ) :
    (coneIso 0).inv ▷ Δ[n] ≫ coneTensor Δ[n] Δ[0] ≫ (joinVertexIso ⦋n⦌).hom =
      prodStdSimplex.toJoinVertex.{u} n := by
  have h₁ : stdSimplex.δ.{u} 1 ≫ (coneIso 0).inv = inl Δ[0] Δ[0] := by
    rw [← const_zero_comp_coneIso_inv, ← SimplexCategory.δ_one_eq_const]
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
  refine hom_ext_cylinder _ ?_ ?_
  · rw [prodStdSimplex.whiskerRight_δ_one_toJoinVertex]
    exact e₁.trans (by rw [SimplexCategory.joinVertexInl_mk]; rfl)
  · rw [prodStdSimplex.whiskerRight_δ_zero_toJoinVertex]
    refine e₀.trans ?_
    rw [SimplexCategory.joinVertexInr_mk]
    refine stdSimplex.hom_ext fun y ↦ stdSimplex.ext _ _ fun i ↦ ?_
    rfl

end SSet.join
