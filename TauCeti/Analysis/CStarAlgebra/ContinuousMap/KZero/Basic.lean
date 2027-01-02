/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.ExternalProduct.Basic
public import TauCeti.Analysis.CStarAlgebra.Projection.ProjectiveModule
public import TauCeti.Analysis.Matrix.ProjectionKZero.Basic
public import TauCeti.Topology.KTheory.Idempotent

/-!
# Operator `K₀` of `C(X)` and topological `K⁰` of `X`

Let `X` be a compact normal space, for instance a compact Hausdorff space. The operator `K₀` group
of the commutative C⋆-algebra `C(X, ℂ)`, built from matrix projections, is the topological `K⁰`
group of `X`, built from complex vector bundles:

`TauCeti.ProjectionKZero.topologicalKZeroEquiv X : K₀(C(X, ℂ)) ≃+ K⁰(X)`.

A projection `p` of size `n` over `C(X, ℂ)` is a continuous family of projections `p(x)` of `ℂⁿ`,
and its class goes to the class of the bundle with fibre `p(x) ℂⁿ` over `x`. The isomorphism is the
composite of two identifications with the algebraic `K₀` of the ring `C(X, ℂ)`: matrix projections
up to Murray–von Neumann equivalence are finitely generated projective modules up to isomorphism
(`TauCeti.ProjectionKZero.kZeroEquiv`), and these are modules of sections of vector bundles by
Swan's theorem (`TauCeti.TopologicalKZero.kZeroEquiv`).

It is natural in `X`, sends the order unit `[1]` to the unit of the ring `K⁰(X)`, and turns
evaluation at a point into the rank of a bundle at that point. For compact Hausdorff spaces it sends
the external product of operator `K₀` to the external product of bundles.

## Main definitions

* `TauCeti.ProjectionKZero.topologicalKZeroEquiv`: the isomorphism `K₀(C(X, ℂ)) ≃+ K⁰(X)`.

## Main results

* `TauCeti.ProjectionKZero.topologicalKZeroEquiv_of_mk_of_split`: the class of a projection `p` goes
  to the class of the direct summand of a trivial bundle with projection `p`.
* `TauCeti.ProjectionKZero.topologicalKZeroEquiv_map`: naturality in `X`.
* `TauCeti.ProjectionKZero.topologicalKZeroEquiv_externalProduct`: for compact Hausdorff spaces,
  compatibility with external products, under `C(X, ℂ) ⊗min C(Y, ℂ) ≃ C(X × Y, ℂ)`.
* `TauCeti.ProjectionKZero.topologicalKZeroEquiv_mul_topologicalKZeroEquiv`: for a compact
  Hausdorff space, the product of `K⁰(X)` in terms of the external product.
* `TauCeti.ProjectionKZero.rankHom_topologicalKZeroEquiv`: compatibility with ranks.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  §1.7.
* J. Roe, *Lectures on K-theory and operator algebras*, Proposition 1.12.
* R. G. Swan, *Vector bundles and projective modules*, Trans. Amer. Math. Soc. 105 (1962), 264–277.
-/

public section

noncomputable section

open CategoryTheory Matrix
open scoped Kronecker

namespace TauCeti.ProjectionKZero

open _root_.Algebra (GrothendieckAddGroup)
open FiniteRankAtlas TopologicalKZero

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [CompactSpace X] [NormalSpace X]
  [TopologicalSpace Y] [CompactSpace Y] [NormalSpace Y]

variable (X) in
/-- **Operator `K₀` of `C(X)` is topological `K⁰` of `X`.** For a compact normal space `X`, the
Grothendieck group of matrix projections over `C(X, ℂ)` is the Grothendieck group of complex vector
bundles over `X`. The class of a projection `p` goes to the class of the bundle with fibre the range
of `p(x)` over `x` (`TauCeti.ProjectionKZero.topologicalKZeroEquiv_of_mk_of_split`). -/
def topologicalKZeroEquiv : ProjectionKZero C(X, ℂ) ≃+ TopologicalKZero ℂ X :=
  (kZeroEquiv C(X, ℂ)).trans (TopologicalKZero.kZeroEquiv ℂ X).symm

/-- The class in `K⁰(X)` corresponding to `a ∈ K₀(C(X, ℂ))` and the class `a` itself have the same
image in the algebraic `K₀` of `C(X, ℂ)`. -/
@[simp]
theorem kZeroEquiv_topologicalKZeroEquiv (a : ProjectionKZero C(X, ℂ)) :
    TopologicalKZero.kZeroEquiv ℂ X (topologicalKZeroEquiv X a) = kZeroEquiv C(X, ℂ) a := by
  rw [topologicalKZeroEquiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

/-- The inverse of `TauCeti.ProjectionKZero.topologicalKZeroEquiv`, through the algebraic `K₀` of
`C(X, ℂ)`. -/
theorem topologicalKZeroEquiv_symm_apply (b : TopologicalKZero ℂ X) :
    (topologicalKZeroEquiv X).symm b =
      (kZeroEquiv C(X, ℂ)).symm (TopologicalKZero.kZeroEquiv ℂ X b) := by
  rw [topologicalKZeroEquiv, AddEquiv.symm_trans_apply, AddEquiv.symm_symm]

variable {ι : Type*} [Fintype ι]

/-- The class of a matrix projection `p` goes to the class in `K⁰(X)` of `p` as an idempotent
matrix. -/
theorem topologicalKZeroEquiv_of_mk {p : Matrix ι ι C(X, ℂ)} (hp : IsStarProjection p) :
    topologicalKZeroEquiv X (GrothendieckAddGroup.of (.mk p hp)) =
      (TopologicalKZero.kZeroEquiv ℂ X).symm
        (IdempotentMonoid.toKZero _ (.mk p hp.isIdempotentElem)) := by
  rw [topologicalKZeroEquiv, AddEquiv.trans_apply, kZeroEquiv_of,
    ProjectionMonoid.toIdempotentMonoid_mk]

/-- If a bundle `B` is a direct summand of the trivial bundle of rank `n`, with projection `r ≫ i`
given by the matrix projection `p`, then the class of `p` goes to the class of `B`. -/
theorem topologicalKZeroEquiv_of_mk_of_split {n : ℕ} {p : Matrix (Fin n) (Fin n) C(X, ℂ)}
    (hp : IsStarProjection p) {B : FiniteRankAtlas ℂ X} {i : B ⟶ trivial ℂ X (.const X n)}
    {r : trivial ℂ X (.const X n) ⟶ B} (hir : i ≫ r = 𝟙 B) (hri : r ≫ i = trivialMatrixHom p) :
    topologicalKZeroEquiv X (GrothendieckAddGroup.of (.mk p hp)) = SplitK0.of B := by
  rw [topologicalKZeroEquiv_of_mk, AddEquiv.symm_apply_eq,
    kZeroEquiv_of_split hp.isIdempotentElem hir hri]

/-- **Naturality in `X`.** For a continuous map `f : X → Y`, the homomorphism of operator `K₀`
groups induced by `C(Y, ℂ) → C(X, ℂ)`, `g ↦ g ∘ f`, corresponds to pullback of bundles
along `f`. -/
@[simp]
theorem topologicalKZeroEquiv_map (f : C(X, Y)) (a : ProjectionKZero C(Y, ℂ)) :
    topologicalKZeroEquiv X (map (.ofClass (ContinuousMap.compStarAlgHom' ℂ ℂ f)) a) =
      pullback ℂ f (topologicalKZeroEquiv Y a) := by
  have h {n : ℕ} {p : Matrix (Fin n) (Fin n) C(Y, ℂ)} (hp : IsStarProjection p) :
      topologicalKZeroEquiv X (map (.ofClass (ContinuousMap.compStarAlgHom' ℂ ℂ f))
        (GrothendieckAddGroup.of (.mk p hp))) =
      pullback ℂ f (topologicalKZeroEquiv Y (GrothendieckAddGroup.of (.mk p hp))) := by
    obtain ⟨B, i, r, hir, hri, -⟩ :=
      exists_split_kZeroEquiv_symm_toKZero_mk hp.isIdempotentElem
    have hir' : pullbackMap f i ≫ pullbackMap f r = 𝟙 (B.pullback f) := by
      rw [← pullbackMap_comp, hir, pullbackMap_id]
    have hri' : pullbackMap f r ≫ pullbackMap f i = pullbackMap f (trivialMatrixHom p) := by
      rw [← pullbackMap_comp, hri]
    have hp' : p.map (NonUnitalStarRingHom.ofClass (ContinuousMap.compStarAlgHom' ℂ ℂ f)) =
        p.map (·.comp f) := by
      ext
      simp
    rw [map_of_mk, topologicalKZeroEquiv_of_mk_of_split hp hir hri, pullback_of]
    -- The pullback of a trivial bundle is a trivial bundle by unfolding, see `trivialMatrixHom`.
    exact topologicalKZeroEquiv_of_mk_of_split _ hir' <| hri'.trans <|
      (pullbackMap_trivialMatrixHom f p).trans (congrArg trivialMatrixHom hp').symm
  obtain ⟨_, _, p, hp, q, hq, rfl⟩ := exists_eq_sub a
  simp only [map_sub, h]

/-- The order unit `[1]` of `K₀(C(X, ℂ))` goes to the unit of the ring `K⁰(X)`, the class of the
trivial line bundle. -/
@[simp]
theorem topologicalKZeroEquiv_orderUnit :
    topologicalKZeroEquiv X (orderUnit C(X, ℂ)) = 1 := by
  rw [orderUnit_def, topologicalKZeroEquiv_of_mk_of_split _ (Category.id_comp (𝟙 _))
    ((Category.id_comp _).trans trivialMatrixHom_one.symm), of_trivial_const, Nat.cast_one]

/-- The rank at `x` of the class of a matrix projection `p` is the rank of `p(x)`. -/
theorem rankHom_topologicalKZeroEquiv_of_mk {p : Matrix ι ι C(X, ℂ)} (hp : IsStarProjection p)
    (x : X) : rankHom ℂ X (topologicalKZeroEquiv X (GrothendieckAddGroup.of (.mk p hp))) x =
      Matrix.rank (p.map (· x)) := by
  rw [topologicalKZeroEquiv_of_mk, rankHom_kZeroEquiv_symm_toKZero_mk]

/-- **Ranks.** The rank at `x` of the class in `K⁰(X)` corresponding to `a` is the image of `a`
under evaluation at `x`, `K₀(C(X, ℂ)) → K₀(ℂ) ≃ ℤ`. -/
@[simp]
theorem rankHom_topologicalKZeroEquiv (a : ProjectionKZero C(X, ℂ)) (x : X) :
    rankHom ℂ X (topologicalKZeroEquiv X a) x =
      rankAddEquiv ℂ (map (.ofClass (ContinuousMap.evalStarAlgHom ℂ ℂ x)) a) := by
  have hx : ⇑(ContinuousMap.evalStarAlgHom ℂ ℂ x) = fun f : C(X, ℂ) ↦ f x :=
    funext (ContinuousMap.evalStarAlgHom_apply ℂ ℂ x)
  obtain ⟨k, l, p, hp, q, hq, rfl⟩ := exists_eq_sub a
  simp only [map_sub, map_of_mk, rankAddEquiv_of_mk, sub_apply,
    rankHom_topologicalKZeroEquiv_of_mk, NonUnitalStarRingHom.coe_ofClass, hx]

/-- **External products.** Under `C(X, ℂ) ⊗min C(Y, ℂ) ≃ C(X × Y, ℂ)`, the external product of
operator `K₀` groups corresponds to the external product of bundles, the product in `K⁰(X × Y)` of
the pullbacks along the two projections. -/
theorem topologicalKZeroEquiv_externalProduct {X : Type u} {Y : Type v} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (a : ProjectionKZero C(X, ℂ)) (b : ProjectionKZero C(Y, ℂ)) :
    topologicalKZeroEquiv (X × Y) (map (.ofClass (MinTensorProduct.continuousMapProdEquiv X Y))
        (externalProduct C(X, ℂ) C(Y, ℂ) a b)) =
      pullback ℂ .fst (topologicalKZeroEquiv X a) *
        pullback ℂ .snd (topologicalKZeroEquiv Y b) := by
  have h {k l : ℕ} {p : Matrix (Fin k) (Fin k) C(X, ℂ)} {q : Matrix (Fin l) (Fin l) C(Y, ℂ)}
      (hp : IsStarProjection p) (hq : IsStarProjection q) :
      topologicalKZeroEquiv (X × Y) (map (.ofClass (MinTensorProduct.continuousMapProdEquiv X Y))
        (externalProduct C(X, ℂ) C(Y, ℂ) (GrothendieckAddGroup.of (.mk p hp))
          (GrothendieckAddGroup.of (.mk q hq)))) =
      pullback ℂ .fst (topologicalKZeroEquiv X (GrothendieckAddGroup.of (.mk p hp))) *
        pullback ℂ .snd (topologicalKZeroEquiv Y (GrothendieckAddGroup.of (.mk q hq))) := by
    rw [← topologicalKZeroEquiv_map, ← topologicalKZeroEquiv_map]
    simp only [externalProduct_of_mk, map_of_mk, topologicalKZeroEquiv_of_mk]
    rw [kZeroEquiv_symm_toKZero_mk_mul_kZeroEquiv_symm_toKZero_mk]
    congr 3
    ext ⟨i, i'⟩ ⟨j, j'⟩ z
    simp
  obtain ⟨_, _, p, hp, p', hp', rfl⟩ := exists_eq_sub a
  obtain ⟨_, _, q, hq, q', hq', rfl⟩ := exists_eq_sub b
  simp only [map_sub, sub_apply, h, sub_mul, mul_sub]

/-- **Products.** The product of two classes in the ring `K⁰(X)` corresponds to the external product
of operator `K₀` classes, restricted along the diagonal of `X`. -/
theorem topologicalKZeroEquiv_mul_topologicalKZeroEquiv {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (a b : ProjectionKZero C(X, ℂ)) :
    topologicalKZeroEquiv X a * topologicalKZeroEquiv X b =
      topologicalKZeroEquiv X (map (.ofClass (ContinuousMap.compStarAlgHom' ℂ ℂ
          ((ContinuousMap.id X).prodMk (.id X))))
        (map (.ofClass (MinTensorProduct.continuousMapProdEquiv X X))
          (externalProduct C(X, ℂ) C(X, ℂ) a b))) := by
  -- Both projections restrict to the identity on the diagonal.
  have h₁ : ContinuousMap.fst.comp ((ContinuousMap.id X).prodMk (.id X)) = .id X := by
    ext
    simp
  have h₂ : ContinuousMap.snd.comp ((ContinuousMap.id X).prodMk (.id X)) = .id X := by
    ext
    simp
  rw [topologicalKZeroEquiv_map, topologicalKZeroEquiv_externalProduct, pullback_mul,
    pullback_pullback, pullback_pullback, h₁, h₂, pullback_id, AddMonoidHom.id_apply,
    AddMonoidHom.id_apply]

end TauCeti.ProjectionKZero
