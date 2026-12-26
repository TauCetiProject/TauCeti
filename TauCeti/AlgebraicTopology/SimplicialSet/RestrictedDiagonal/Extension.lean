/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Basic

/-!
# Extending maps of compactification bisimplices

A map `Cpt_m ⟶ Cpt_n` acts separately on the two coordinates, so it extends uniquely to
`Δ^{m,m} ⟶ Δ^{n,n}`. Consequently each diagonal bisimplex `σ : Δ^{n,n} ⟶ X` gives a simplicial
map `diagonalExtension σ` from the restricted diagonal of `Cpt_n` to the diagonal of `X`.
These maps are compatible with all simplicial operators and recover `σ` at the identity of
`Cpt_n`. They provide the canonical extensions over simplices of the ordinary diagonal in
the proof of Liu and Zheng's restricted-diagonal theorem.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  proof of Theorem 4.27.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace TauCeti.compactificationBisimplex

variable {m n : SimplexCategory}

/-- A map between bisimplices is determined on the compactification bisimplex. Its two
coordinates can be read off on the top row and left column. -/
lemma bisimplex_hom_ext {f g : bisimplex.{u}.obj m ⟶ bisimplex.obj n}
    (h : compactificationBisimplexToBisimplex.app m ≫ f =
      compactificationBisimplexToBisimplex.app m ≫ g) : f = g := by
  obtain ⟨x, rfl⟩ := (bisimplexHomEquiv _ m).symm.surjective f
  obtain ⟨y, rfl⟩ := (bisimplexHomEquiv _ m).symm.surjective g
  congr 1
  apply bisimplex.objEquiv.injective
  have he (v : (compactificationBisimplex.{u}.obj m).obj (op m, op m)) :
      ((objEquiv v).val.1 ≫ (bisimplex.objEquiv x).1,
       (objEquiv v).val.2 ≫ (bisimplex.objEquiv x).2) =
      ((objEquiv v).val.1 ≫ (bisimplex.objEquiv y).1,
       (objEquiv v).val.2 ≫ (bisimplex.objEquiv y).2) := by
    have hv := congrArg (fun a => bisimplex.objEquiv (a.app (op m, op m) v)) h
    dsimp only at hv
    rw [NatTrans.comp_app, types_comp_apply, bisimplexHomEquiv_symm_apply_app,
      bisimplex.objEquiv_map, NatTrans.comp_app, types_comp_apply,
      bisimplexHomEquiv_symm_apply_app, bisimplex.objEquiv_map,
      bisimplex.objEquiv_compactificationBisimplexToBisimplex_app_app] at hv
    exact hv
  refine Prod.ext ?_ ?_
  · simpa using congrArg Prod.fst (he (objEquiv.symm
      ⟨(𝟙 m, SimplexCategory.const m m (Fin.last _)), fun a _ => Fin.le_last a⟩))
  · simpa using congrArg Prod.snd (he (objEquiv.symm
      ⟨(SimplexCategory.const m m 0, 𝟙 m), fun _ b => Fin.zero_le b⟩))

/-- Extend a map of compactification bisimplices to the ambient bisimplices using the two
coordinates of the corresponding chain of intervals. -/
def extend (φ : compactificationBisimplex.{u}.obj m ⟶ compactificationBisimplex.obj n) :
    bisimplex.{u}.obj m ⟶ bisimplex.obj n :=
  let c := (OrderHom.Subtype.val _).comp (homEquiv m.len n.len φ)
  (bisimplexHomEquiv _ m).symm (bisimplex.objEquiv.symm
    (SimplexCategory.mkHom (OrderHom.fst.comp c), SimplexCategory.mkHom (OrderHom.snd.comp c)))

/-- The extension agrees with the original map on the compactification bisimplex. -/
@[reassoc]
lemma inclusion_extend
    (φ : compactificationBisimplex.{u}.obj m ⟶ compactificationBisimplex.obj n) :
    compactificationBisimplexToBisimplex.app m ≫ extend φ =
      φ ≫ compactificationBisimplexToBisimplex.app n := by
  obtain ⟨c, rfl⟩ := (homEquiv m.len n.len).symm.surjective φ
  ext pq x
  apply bisimplex.objEquiv.injective
  simp only [extend, NatTrans.comp_app, TypeCat.Fun.toFun_apply, comp_apply,
    bisimplexHomEquiv_symm_apply_app,
    bisimplex.objEquiv_map, bisimplex.objEquiv_compactificationBisimplexToBisimplex_app_app,
    Equiv.apply_symm_apply]
  exact (objEquiv_homEquiv_symm_app_coe c x).symm

@[simp]
lemma extend_id (n : SimplexCategory) :
    extend (𝟙 (compactificationBisimplex.{u}.obj n)) = 𝟙 _ := by
  apply bisimplex_hom_ext
  rw [inclusion_extend, Category.id_comp, Category.comp_id]

@[simp]
lemma extend_comp {k : SimplexCategory}
    (φ : compactificationBisimplex.{u}.obj m ⟶ compactificationBisimplex.obj n)
    (ψ : compactificationBisimplex.{u}.obj n ⟶ compactificationBisimplex.obj k) :
    extend (φ ≫ ψ) = extend φ ≫ extend ψ := by
  apply bisimplex_hom_ext
  rw [inclusion_extend, inclusion_extend_assoc, Category.assoc, inclusion_extend]

@[simp]
lemma extend_map (θ : m ⟶ n) :
    extend (compactificationBisimplex.{u}.map θ) = bisimplex.map θ := by
  apply bisimplex_hom_ext
  rw [inclusion_extend, compactificationBisimplexToBisimplex.naturality]

variable {X : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u}

/-- A diagonal bisimplex of `X` defines a map to the diagonal of `X` from the restricted
diagonal of its compactification bisimplex. -/
def diagonalExtension (σ : bisimplex.obj n ⟶ X) :
    restrictedDiagonal (compactificationBisimplex.obj n) ⟶ bisimplex.op ⋙ yoneda.obj X where
  app _ := TypeCat.ofHom fun φ => extend φ ≫ σ
  naturality p _ θ := by
    ext φ : 3
    change compactificationBisimplex.obj p.unop ⟶ compactificationBisimplex.obj n at φ
    change extend (compactificationBisimplex.map θ.unop ≫ φ) ≫ σ =
      bisimplex.map θ.unop ≫ extend φ ≫ σ
    rw [extend_comp, extend_map, Category.assoc]

lemma diagonalExtension_app_apply (σ : bisimplex.obj n ⟶ X) {p : SimplexCategoryᵒᵖ}
    (φ : compactificationBisimplex.obj p.unop ⟶ compactificationBisimplex.obj n) :
    (diagonalExtension σ).app p φ = extend φ ≫ σ :=
  (rfl)

/-- The extension is compatible with restriction of the given bisimplex. -/
@[reassoc]
lemma diagonalExtension_naturality (θ : m ⟶ n) (σ : bisimplex.obj n ⟶ X) :
    restrictedDiagonalFunctor.map (compactificationBisimplex.map θ) ≫ diagonalExtension σ =
      diagonalExtension (bisimplex.map θ ≫ σ) := by
  ext p φ : 4
  change compactificationBisimplex.obj p.unop ⟶ compactificationBisimplex.obj m at φ
  change extend (φ ≫ compactificationBisimplex.map θ) ≫ σ = extend φ ≫ bisimplex.map θ ≫ σ
  rw [extend_comp, extend_map, Category.assoc]

/-- On the ordinary diagonal of `Cpt_n`, the extension is postcomposition with the
restriction of the given bisimplex. -/
@[reassoc]
lemma restrictedDiagonalMap_diagonalExtension (σ : bisimplex.obj n ⟶ X) :
    restrictedDiagonalMap _ ≫ diagonalExtension σ =
      Functor.whiskerLeft bisimplex.op
        (yoneda.map (compactificationBisimplexToBisimplex.app n ≫ σ)) := by
  ext p τ : 4
  change bisimplex.obj p.unop ⟶ compactificationBisimplex.obj n at τ
  change extend ((restrictedDiagonalMap _).app p τ) ≫ σ =
    τ ≫ compactificationBisimplexToBisimplex.app n ≫ σ
  rw [restrictedDiagonalMap_app_apply, ← Category.assoc]
  apply congrArg (· ≫ σ)
  apply bisimplex_hom_ext
  rw [inclusion_extend, Category.assoc]

/-- Evaluating the extension at the identity recovers the given bisimplex. -/
lemma diagonalExtension_app_id (σ : bisimplex.obj n ⟶ X) :
    (diagonalExtension σ).app (op n) (𝟙 _) = σ := by
  change extend (𝟙 (compactificationBisimplex.obj n)) ≫ σ = σ
  rw [extend_id, Category.id_comp]

end TauCeti.compactificationBisimplex
