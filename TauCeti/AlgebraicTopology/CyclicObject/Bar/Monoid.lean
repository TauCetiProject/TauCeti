/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Tuple

/-!
# The cyclic bar construction of a monoid

The cyclic bar construction `B^cy(M)` of a monoid `M` is the cyclic set with `n`-simplices the
tuples `(x₀, …, xₙ)` of elements of `M`, with the Hochschild faces

```text
dᵢ(x₀, …, xₙ₊₁) = (x₀, …, xᵢ xᵢ₊₁, …, xₙ₊₁)   (i ≤ n),
dₙ₊₁(x₀, …, xₙ₊₁) = (xₙ₊₁ x₀, x₁, …, xₙ),
```

the degeneracies inserting `1` and the cyclic operator `t(x₀, …, xₙ) = (xₙ, x₀, …, xₙ₋₁)`. It is
constructed as a functor on `Λᵒᵖ`, for Connes' cyclic category `Λ`, from the action of morphisms of
`Λ` on tuples in `TauCeti.AlgebraicTopology.CyclicObject.Bar.Tuple`.

The version for a monoid with zero, in pointed sets, is `TauCeti.reducedCyclicBar`. The
precyclic analogue for an algebra, with tensor powers in place of sets of tuples, is
`TauCeti.precyclicBar`.

## Main definitions

* `TauCeti.cyclicBar M`: the cyclic bar construction.
* `TauCeti.cyclicBarMap φ`: the morphism induced by a homomorphism of monoids.
* `TauCeti.cyclicBarIsoOfSubsingleton M`: for the trivial monoid it is a point.

## Main results

* `TauCeti.cyclicBar.map_τ`, `TauCeti.cyclicBar.map_δ`, `TauCeti.cyclicBar.map_σ`: the cyclic
  operator, the faces and the degeneracies.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3.
* L. Hesselholt, T. Nikolaus, *Algebraic K-theory of planar cuspidal curves*,
  [arXiv:1903.08295](https://arxiv.org/abs/1903.08295), §1.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti

open ParacyclicCategory

variable (M : Type u) [Monoid M]

/-- The cyclic bar construction `B^cy(M)` of a monoid `M`: the cyclic set with `n`-simplices the
tuples `(x₀, …, xₙ)` of elements of `M`, on which the morphisms of Connes' cyclic category act
through `TauCeti.ParacyclicCategory.barMap`. -/
-- The body is exposed so that the simplices are the tuples.
@[expose]
def cyclicBar : ConnesCyclicObject (Type u) :=
  .ofParacyclic
    { obj a := Fin (a.unop.len + 1) → M
      map f := TypeCat.ofHom (barMap f.unop)
      map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦ by
        rw [TypeCat.ofHom_apply, types_id_apply, unop_id, barMap_id]
      map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦ by
        rw [types_comp_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply, TypeCat.ofHom_apply,
          unop_comp, barMap_comp] }
    fun _ _ _ _ h ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      rw [TypeCat.ofHom_apply, TypeCat.ofHom_apply]
      exact barMap_eq_of_homRel h x

namespace cyclicBar

variable {M} {n : ℕ}

/-- A morphism of `Λ` acts through any morphism of `Λ_∞` representing it. -/
@[simp]
lemma map_toCyclic_map {a b : ParacyclicCategory} (f : a ⟶ b) (x : Fin (b.len + 1) → M) :
    (cyclicBar M).map (toCyclic.map f).op x = barMap f x :=
  rfl

/-- The cyclic operator is `t(x₀, …, xₙ) = (xₙ, x₀, …, xₙ₋₁)`. -/
@[simp]
lemma map_τ (x : Fin (n + 1) → M) :
    (cyclicBar M).map (CyclicCategory.τ n).op x = x ∘ (finRotate (n + 1)).symm :=
  -- `CyclicCategory.τ n` is `toCyclic.map (ParacyclicCategory.τ n)` by definition. The lemma
  -- `toCyclic_map_τ` cannot be used to rewrite, as the objects agree only up to unfolding.
  (map_toCyclic_map (ParacyclicCategory.τ n) x).trans (barMap_τ x)

/-- The faces are the Hochschild faces. -/
@[simp]
lemma map_δ (i : Fin (n + 2)) (x : Fin (n + 2) → M) :
    (cyclicBar M).map (CyclicCategory.fromSimplex.map (SimplexCategory.δ i)).op x =
      hochschildFace i x :=
  -- `CyclicCategory.fromSimplex` is `ParacyclicCategory.fromSimplex ⋙ toCyclic` by definition; see
  -- `map_τ` for why this is not a rewrite.
  (map_toCyclic_map (ParacyclicCategory.fromSimplex.map (SimplexCategory.δ i)) x).trans
    (barMap_fromSimplex_map_δ i x)

/-- The degeneracy `sᵢ` inserts `1` after the `i`-th entry. -/
@[simp]
lemma map_σ (i : Fin (n + 1)) (x : Fin (n + 1) → M) :
    (cyclicBar M).map (CyclicCategory.fromSimplex.map (SimplexCategory.σ i)).op x =
      i.succ.insertNth 1 x :=
  -- `CyclicCategory.fromSimplex` is `ParacyclicCategory.fromSimplex ⋙ toCyclic` by definition; see
  -- `map_τ` for why this is not a rewrite.
  (map_toCyclic_map (ParacyclicCategory.fromSimplex.map (SimplexCategory.σ i)) x).trans
    (barMap_fromSimplex_map_σ i x)

end cyclicBar

variable {M} {N O : Type u} [Monoid N] [Monoid O]

/-- The morphism of cyclic sets induced by a homomorphism of monoids, applying it to every entry
of a tuple. -/
def cyclicBarMap (φ : M →* N) : cyclicBar M ⟶ cyclicBar N :=
  ConnesCyclicObject.homMk (fun a ↦ TypeCat.ofHom fun x : Fin (a.unop.len + 1) → M ↦ φ ∘ x)
    fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      rw [types_comp_apply, types_comp_apply]
      -- It remains to evaluate `TypeCat.ofHom` and the structure maps, which is by definition. The
      -- lemmas `TypeCat.ofHom_apply` and `cyclicBar.map_toCyclic_map` cannot be used to rewrite, as
      -- the lengths of `a` and `toCyclic.obj a` agree only up to unfolding.
      exact comp_barMap φ f x

@[simp]
lemma cyclicBarMap_app_apply (φ : M →* N) (a : CyclicCategoryᵒᵖ) (x : Fin (a.unop.len + 1) → M) :
    (cyclicBarMap φ).app a x = φ ∘ x := by
  rw [cyclicBarMap, ConnesCyclicObject.homMk_app]
  exact TypeCat.ofHom_apply _ x

@[simp]
lemma cyclicBarMap_id : cyclicBarMap (.id M) = 𝟙 (cyclicBar M) :=
  -- In every degree, both sides are the identity function of tuples by definition.
  (rfl)

@[simp, reassoc]
lemma cyclicBarMap_comp (φ : M →* N) (ψ : N →* O) :
    cyclicBarMap (ψ.comp φ) = cyclicBarMap φ ≫ cyclicBarMap ψ :=
  -- In every degree, both sides are the function `x ↦ ψ ∘ φ ∘ x` of tuples by definition.
  (rfl)

variable (M) in
/-- The cyclic bar construction of the trivial monoid is the constant cyclic set on a point. -/
noncomputable def cyclicBarIsoOfSubsingleton [Subsingleton M] :
    cyclicBar M ≅ (Functor.const _).obj PUnit :=
  ConnesCyclicObject.isoMk
    (fun a ↦ (Equiv.punitOfNonemptyOfSubsingleton (α := Fin (a.unop.len + 1) → M)).toIso)
    fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim (α := PUnit) _ _

end TauCeti
