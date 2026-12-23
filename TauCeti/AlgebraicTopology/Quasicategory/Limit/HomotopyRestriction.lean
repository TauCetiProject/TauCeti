/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension
public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.RelativeExtension
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component

/-!
# Natural transformations determined by their restriction

Let `C` be a quasicategory. A natural transformation between maps `K ⟶ C` is a homotopy, and two of
them have the same class when they define the same morphism in the homotopy category of
`Fun(K, C)`. This file shows that the class is determined by a restriction in two situations:

* a natural transformation whose target is a limit cone is determined by its restriction to the
  diagram;
* a natural transformation is determined by its restriction to a subcomplex if its source sends the
  first vertex of every other simplex to an initial vertex.

In both cases the restriction map has the right lifting property against `∂Δ[2] ⟶ Δ[2]`, for
triangles with the given endpoints, and so an equality of classes lifts.

## Main results

* `SSet.slice.IsLimit.toHom_eq_of_precomp_inr`: transformations to a limit cone.
* `SSet.Homotopy.toHom_eq_of_precomp_ι`: restriction to a subcomplex.
* `SSet.Homotopy.toHom_eq_of_homMk_component_eq`: restriction to a vertex.

## References

* J. Lurie, *Higher Topos Theory*, Definition 1.2.13.4 (limits) and Proposition 4.3.2.15
  (restriction of functors which are Kan extended).
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

namespace SSet

open HomotopyCategory Subcomplex

variable {X Y K C : SSet.{u}}

/-- Two edges `α` and `β` of `X` with the same class in the homotopy category of `Y` have the same
class in the homotopy category of `X`, as soon as every triangle of `X` with their endpoints lifts
along `q : X ⟶ Y`. -/
lemma HomotopyCategory.homMk_eq_of_lift [Quasicategory Y] (q : X ⟶ Y) {a b : X _⦋0⦌}
    (hq : ∀ (t : (∂Δ[2] : SSet) ⟶ X) (s : Δ[2] ⟶ Y), t ≫ q = ∂Δ[2].ι ≫ s →
      t.app _ (boundary.vertex 1 0) = a → t.app _ (boundary.vertex 1 2) = b →
        ∃ l : Δ[2] ⟶ X, ∂Δ[2].ι ≫ l = t ∧ l ≫ q = s)
    {α β : X.Edge a b} (h : homMk (α.map q) = homMk (β.map q)) : homMk α = homMk β := by
  obtain ⟨c⟩ := (homMk_eq_homMk_iff _ _).1 h
  let v : Fin 3 → X _⦋1⦌ := ![α.edge, β.edge, (Edge.id a).edge]
  have hf : boundary.IsCompatible (fun j ↦ yonedaEquiv.symm (v j)) := by
    rw [boundary.isCompatible_iff]
    intro j k hjk
    apply yonedaEquiv.injective
    simp only [stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    fin_cases j <;> fin_cases k <;> simp at hjk
    · exact α.tgt_eq.trans β.tgt_eq.symm
    · exact α.src_eq.trans (Edge.id a).tgt_eq.symm
    · exact β.src_eq.trans (Edge.id a).src_eq.symm
  have hv (l : Fin 3) (p : Fin 2) : hf.desc.app _ (boundary.vertex 1 (l.succAbove p)) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ p).op (v l) := by
    rw [← boundary.map_const_yonedaEquiv_ι, NatTrans.naturality_apply, ← yonedaEquiv_comp,
      hf.ι_desc, Equiv.apply_symm_apply]
  have hs : hf.desc ≫ q = ∂Δ[2].ι ≫ yonedaEquiv.symm c.simplex := by
    refine (boundary.eq_ι_comp_iff _ _).2 fun j ↦ ?_
    rw [hf.ι_desc_assoc, yonedaEquiv_symm_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    fin_cases j
    · exact c.d₀.symm
    · exact c.d₁.symm
    · exact (Edge.map_edge (.id a) q).symm.trans ((congrArg _ (Edge.map_id a q)).trans c.d₂.symm)
  obtain ⟨l, hl, -⟩ := hq hf.desc _ hs
    ((hv 1 0).trans (by rw [← SimplexCategory.δ_one_eq_const]; exact β.src_eq))
    ((hv 1 1).trans (by rw [← SimplexCategory.δ_zero_eq_const]; exact β.tgt_eq))
  have h (j : Fin 3) : X.δ j (yonedaEquiv l) = v j := by
    rw [← (boundary.eq_ι_comp_iff _ _).1 hl.symm, hf.ι_desc, Equiv.apply_symm_apply]
  simpa using homMk_comp_homMk
    (Edge.CompStruct.mk (yonedaEquiv l) (h 2) (h 0) (h 1) : Edge.CompStruct (.id a) α β)

/-- **A natural transformation to a limit cone is determined by its restriction to the diagram.**
-/
theorem slice.IsLimit.toHom_eq_of_precomp_inr [Quasicategory C] {q : K ⟶ C} {d : (slice q) _⦋0⦌}
    (hd : slice.IsLimit q d) {f g : join Δ[0] K ⟶ C} (hg : (slice.objEquiv d).val = g)
    {H H' : Homotopy f g}
    (h : (H.precomp (join.inr _ _)).toHom = (H'.precomp (join.inr _ _)).toHom) :
    H.toHom = H'.toHom := by
  subst hg
  let R := range (join.map ∂Δ[0].ι (𝟙 K))
  have := join.isIso_inr (L := K) (not_nonempty_boundary_zero.{u})
  let e : K ⟶ R := join.inr ∂Δ[0] K ≫ toRange (join.map ∂Δ[0].ι (𝟙 K))
  have he : e ≫ R.ι = join.inr _ _ := by simp [e, R]
  have hR : (pre (join.inr Δ[0] K)).app C ≫ (pre (inv e)).app C = (pre R.ι).app C := by
    rw [← NatTrans.comp_app, ← pre_map, ← he, IsIso.inv_hom_id_assoc]
  rw [Homotopy.toHom_eq_homMk, Homotopy.toHom_eq_homMk]
  refine homMk_eq_of_lift ((pre R.ι).app C) (fun t s hts _ hb ↦ ?_) ?_
  · refine exists_lift_pre_of_exists_extension_unionProd R ∂Δ[2] t s hts fun g hg _ ↦
      hd.exists_extension_unionProd (Or.inr two_ne_zero) g ?_
    have h0 : const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm (Fin.last 0)) = 𝟙 (Δ[0] : SSet.{u}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [join.prism.corner_succ_right, Category.assoc, hg, h0, join.map_id, ← ihomObj₀Equiv_app]
    exact ((Equiv.eq_symm_apply _).1 hb).symm
  · rw [← hR, Edge.map_comp, Edge.map_comp]
    rw [Homotopy.toHom_precomp_eq_iff, Homotopy.toHom_eq_homMk, Homotopy.toHom_eq_homMk] at h
    exact congrArg (mapHomotopyCategory ((pre (inv e)).app C)).map h

/-- A natural transformation `f ⟶ g` of maps `K ⟶ C` is determined by its restriction to a
subcomplex `S` of `K` when `f` sends the first vertex of every simplex outside `S` to an initial
vertex. -/
theorem Homotopy.toHom_eq_of_precomp_ι [Quasicategory C] (S : K.Subcomplex)
    {f g : K ⟶ C}
    (hS : ∀ ⦃n : ℕ⦄ (σ : K _⦋n⦌), σ ∉ S.obj _ →
      C.IsInitialVertex (f.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ)))
    {H H' : Homotopy f g}
    (h : (H.precomp S.ι).toHom = (H'.precomp S.ι).toHom) : H.toHom = H'.toHom := by
  rw [toHom_precomp_eq_iff] at h
  rw [toHom_eq_homMk, toHom_eq_homMk] at h ⊢
  refine homMk_eq_of_lift ((pre S.ι).app C) (fun t s hts ha _ ↦ ?_) h
  refine exists_lift_pre_of_exists_extension_unionProd S ∂Δ[2] t s hts fun g hg _ ↦
    exists_extension_of_boundary_at_vertex _ g (fun _ ↦ 0) C.IsInitialVertex
      (fun n σ₀ hσ₀ ↦ (isInitialVertex_iff _).1 hσ₀ σ₀ rfl) fun d c ↦ ?_
  have hc : c.simplex ∉ (unionProd S ∂Δ[2]).obj _ := fun h ↦ c.notMem ⟨⟨_, h⟩, rfl⟩
  rw [mem_unionProd_iff, not_or] at hc
  -- A simplex outside the boundary meets every vertex, so its first vertex is `0`.
  have hsurj : Function.Surjective c.simplex.2 := not_not.1 hc.1
  have h0 : c.simplex.2 0 = (0 : Fin 3) := by
    obtain ⟨i, hi⟩ := hsurj 0
    exact le_antisymm ((stdSimplex.monotone_apply c.simplex.2 (Fin.zero_le i)).trans hi.le)
      (Fin.zero_le _)
  refine ⟨(unionProd.ι₁ S ∂Δ[2]).app _
    (K.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op c.simplex.1, boundary.vertex 1 0), ?_, ?_⟩
  · refine Prod.ext rfl ?_
    refine (boundary.vertex_val 1 0).trans (stdSimplex.ext _ _ fun _ ↦ ?_)
    exact h0.symm
  · rw [← NatTrans.comp_app_apply, hg, ← ihomObj₀Equiv_app_vertex, ha, Equiv.apply_symm_apply]
    exact hS _ hc.2

/-- A natural transformation between maps out of a point is determined by its component. -/
private lemma Homotopy.toHom_eq_of_isTerminal [Quasicategory C] (hK : Limits.IsTerminal K)
    (v : K _⦋0⦌) {f g : K ⟶ C} {H H' : Homotopy f g}
    (h : homMk (H.component v) = homMk (H'.component v)) : H.toHom = H'.toHom := by
  have := isIso_evalAt_of_isTerminal hK v C
  rw [homMk_component_eq_iff] at h
  rw [toHom_eq_homMk, toHom_eq_homMk] at h ⊢
  exact homMk_eq_of_lift (evalAt v C) (fun t s hts _ _ ↦
    ⟨s ≫ inv (evalAt v C), by rw [← reassoc_of% hts, IsIso.hom_inv_id, Category.comp_id],
      by simp⟩) h

/-- A natural transformation `f ⟶ g` of maps `K ⟶ C` is determined by its component at a vertex `v`
when `f` sends the first vertex of every simplex, other than the degenerate simplices at `v`, to an
initial vertex. -/
theorem Homotopy.toHom_eq_of_homMk_component_eq [Quasicategory C] (v : K _⦋0⦌) {f g : K ⟶ C}
    (hv : ∀ ⦃n : ℕ⦄ (σ : K _⦋n⦌), σ ≠ K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v →
      C.IsInitialVertex (f.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ)))
    {H H' : Homotopy f g} (h : homMk (H.component v) = homMk (H'.component v)) :
    H.toHom = H'.toHom := by
  let i : Δ[0] ⟶ K := yonedaEquiv.symm v
  refine Homotopy.toHom_eq_of_precomp_ι (range i) (fun n σ hσ ↦ hv σ fun e ↦ hσ ?_) ?_
  · exact ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0), e.symm⟩
  · have : Mono i := stdSimplex.isTerminalObj₀.mono_from i
    refine Homotopy.toHom_eq_of_isTerminal (stdSimplex.isTerminalObj₀.ofIso (asIso (toRange i)))
      ⟨v, ⟨stdSimplex.obj₀Equiv.symm 0, ?_⟩⟩ ?_
    · rw [← yonedaEquiv_const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)), ← yonedaEquiv_comp,
        stdSimplex.isTerminalObj₀.hom_ext (const _) (𝟙 _), Category.id_comp,
        Equiv.apply_symm_apply]
    · rw [component_precomp, component_precomp]
      exact h

end SSet
