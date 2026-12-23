/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension
import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension

/-!
# Objectwise limits in functor quasicategories

A cone in a functor quasicategory `Fun(S, C)` whose value at every vertex of `S` is a limit cone
in `C` is a limit cone (`SSet.slice.isLimit_of_forall_evalAt`).

It follows from the extension lemma for prisms on joins
`SSet.slice.IsLimit.exists_extension_unionProd`: for natural numbers `n` and `m` that are not both
zero, a map to a quasicategory `C` from the union of `(∂Δ[n] ⋆ K) × Δ[m]` and `(Δ[n] ⋆ K) × ∂Δ[m]`
extends to `(Δ[n] ⋆ K) × Δ[m]` as soon as its restriction to the corner `({n} ⋆ K) × {m}` is a
limit cone.

For `n ≥ 1` the lemma fills, simplex by simplex of `S`, the boundaries of the slice over a
diagram in `Fun(S, C)` that end at the given cone. This is the terminal vertex criterion
`SSet.isTerminalVertex_iff_last_vertex`. The cellwise lifting argument adapts the proofs of
`SSet.isTerminalVertex_of_forall_evalAt`, the analogous result for terminal vertices, and of
`SSet.exists_lift_pre_boundary_of_isTerminalVertex`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.1.2.2 and Corollary 5.1.2.3.
-/

public section

universe u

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
  let R := range (join.map ∂Δ[n + 1].ι (𝟙 K))
  let e := toRange (join.map ∂Δ[n + 1].ι (𝟙 K))
  have hpre : (pre (join.map ∂Δ[n + 1].ι (𝟙 K))).app C = (pre R.ι).app C ≫ (pre e).app C := by
    rw [← NatTrans.comp_app, ← pre_map, toRange_ι]
  -- Restrict `b` along the isomorphism `e` from `∂Δ[n + 1] ⋆ K` to its image `R`.
  obtain ⟨l, h₁, h₂⟩ := exists_lift_pre_of_exists_extension_unionProd R ∂Δ[m] t
    (b ≫ (pre (inv e)).app C)
    (by
      rw [← reassoc_of% w, hpre, Category.assoc, ← NatTrans.comp_app, ← pre_map,
        IsIso.inv_hom_id, pre_id, NatTrans.id_app, Category.comp_id])
    fun f _ hf ↦ hd.exists_extension_unionProd (Or.inl n.succ_ne_zero) f (by
      rw [hdv, ihomObj₀Equiv_app, corner_succ_left, yonedaEquiv_symm_zero, Category.assoc, hf,
        uncurry_pre_app]
      simp [e, lift_whiskerRight_assoc, comp_lift_assoc])
  refine ⟨l, h₁, ?_⟩
  rw [hpre, reassoc_of% h₂, ← NatTrans.comp_app, ← pre_map, IsIso.hom_inv_id, pre_id,
    NatTrans.id_app, Category.comp_id]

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

end SSet
