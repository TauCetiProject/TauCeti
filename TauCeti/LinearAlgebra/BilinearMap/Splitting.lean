/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Maps compatible with a perfect pairing are split injections

Let `p : U →ₗ U' →ₗ W` and `q : V →ₗ V' →ₗ W'` be bilinear maps, `φ : W →ₗ W'` a linear map and
`a : U →ₗ V`, `b : U' →ₗ V'` linear maps compatible with the pairings, in the sense that
`q (a x) (b y) = φ (p x y)`, i.e. `q.compl₁₂ a b = p.compr₂ φ`. If `p` is perfect (`p` is
bijective onto `U' →ₗ W` and `p.flip` is injective) and `φ` is an isomorphism, then `a` and `b`
are injective and the range of `a` has the complement

  `{v | ∀ y, q v (b y) = 0} = ker (q.compl₂ b)`,

the annihilator of the range of `b` in the first argument of `q`. No hypothesis on `q` is needed.

This is the linear algebra behind the classical argument that a multiplicative map
`f : A → B` of graded algebras satisfying Poincaré duality, which is an isomorphism in the top
degree `n`, is a split injection in every degree: take `U = Aⁱ`, `U' = Aⁿ⁻ⁱ`, `V = Bⁱ`, `V' = Bⁿ⁻ⁱ`,
let `p` and `q` be the products into the top degree, `a` and `b` the components of `f`, and `φ`
the component of `f` in degree `n`. Then `Bⁱ = f(Aⁱ) ⊕ f(Aⁿ⁻ⁱ)^⊥`. For scalar pairings
(`W = W'` the base ring) and `φ = c • id` with `c` a unit, this is the familiar form
`q (a x) (b y) = c * p x y`. The equivariant version, where the decomposition is one of
subrepresentations, is `Representation.IntertwiningMap.isCompl_range_ker_lcomp_comp`.

## Main results

* `LinearMap.compl₂_comp_eq_compl₁₂`: `q.compl₂ b ∘ₗ a = q.compl₁₂ a b`.
* `LinearMap.injective_left_of_compl₁₂_eq_compr₂`,
  `LinearMap.injective_right_of_compl₁₂_eq_compr₂`: the maps `a` and `b` are injective.
* `LinearMap.isCompl_range_ker_compl₂_of_compl₁₂_eq_compr₂`: the range of `a` and the
  annihilator `ker (q.compl₂ b)` are complementary.
* `LinearMap.compl₁₂_symm_eq_iff`: if `a` and `b` are isomorphisms and `W = W'`, then `q` pulls back
  to `p` along `a` and `b` exactly when `p` pulls back to `q` along `a⁻¹` and `b⁻¹`.
* `LinearMap.flip_compl₁₂_eq_smul`: swapping the two sides of a pairing scaled by `c`, as in
  `B (F x) (F' y) = c • B x y`, gives a pairing scaled by `c`.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), conclusion of the proof of
  Theorem 9.6.
-/

public section

namespace LinearMap

open Function

/-- Precomposing `q.compl₂ b` with `a` is `q.compl₁₂ a b`. -/
theorem compl₂_comp_eq_compl₁₂ {R₁ R₂ M N P Q Q' : Type*} [Semiring R₁] [Semiring R₂]
    [AddCommMonoid M] [Module R₁ M] [AddCommMonoid N] [Module R₂ N]
    [AddCommMonoid P] [Module R₁ P] [Module R₂ P] [SMulCommClass R₂ R₁ P]
    [AddCommMonoid Q] [Module R₁ Q] [AddCommMonoid Q'] [Module R₂ Q']
    (q : M →ₗ[R₁] N →ₗ[R₂] P) (a : Q →ₗ[R₁] M) (b : Q' →ₗ[R₂] N) :
    q.compl₂ b ∘ₗ a = q.compl₁₂ a b :=
  rfl

/-- A bilinear map `p` pulls back to `q` along the inverses of two linear equivalences exactly when
`q` pulls back to `p` along the equivalences. -/
theorem compl₁₂_symm_eq_iff {R₁ R₂ M M' N N' P : Type*} [Semiring R₁] [Semiring R₂]
    [AddCommMonoid M] [Module R₁ M] [AddCommMonoid M'] [Module R₁ M']
    [AddCommMonoid N] [Module R₂ N] [AddCommMonoid N'] [Module R₂ N']
    [AddCommMonoid P] [Module R₁ P] [Module R₂ P] [SMulCommClass R₂ R₁ P]
    (e₁ : M ≃ₗ[R₁] M') (e₂ : N ≃ₗ[R₂] N')
    {p : M →ₗ[R₁] N →ₗ[R₂] P} {q : M' →ₗ[R₁] N' →ₗ[R₂] P} :
    p.compl₁₂ (e₁.symm : M' →ₗ[R₁] M) (e₂.symm : N' →ₗ[R₂] N) = q ↔
      q.compl₁₂ (e₁ : M →ₗ[R₁] M') (e₂ : N →ₗ[R₂] N') = p := by
  constructor <;> rintro rfl <;> ext <;> simp

section CommSemiring

variable {R U U' V V' W W' : Type*} [CommSemiring R]
  [AddCommMonoid U] [Module R U] [AddCommMonoid U'] [Module R U']
  [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R V']
  [AddCommMonoid W] [Module R W] [AddCommMonoid W'] [Module R W']
  {p : U →ₗ[R] U' →ₗ[R] W} {q : V →ₗ[R] V' →ₗ[R] W'} {a : U →ₗ[R] V} {b : U' →ₗ[R] V'}

/-- If `q (a x) (b y) = φ (p x y)` with `p` and `φ` injective, then `a` is injective. -/
theorem injective_left_of_compl₁₂_eq_compr₂ {φ : W →ₗ[R] W'} (h : q.compl₁₂ a b = p.compr₂ φ)
    (hp : Injective p) (hφ : Injective φ) : Injective a := by
  refine Injective.of_comp (f := q.compl₂ b) ?_
  rw [← coe_comp, compl₂_comp_eq_compl₁₂, h]
  exact injective_compr₂_of_injective p φ hp hφ

/-- If `q (a x) (b y) = φ (p x y)` with `p.flip` and `φ` injective, then `b` is injective. -/
theorem injective_right_of_compl₁₂_eq_compr₂ {φ : W →ₗ[R] W'} (h : q.compl₁₂ a b = p.compr₂ φ)
    (hp : Injective p.flip) (hφ : Injective φ) : Injective b :=
  injective_left_of_compl₁₂_eq_compr₂ (q := q.flip) (a := b) (b := a)
    (ext₂ fun y x ↦ by simpa using congr_fun₂ h x y) hp hφ

/-- Swapping the two sides of a pairing scaled by `c` gives a pairing scaled by `c`: if
`B (F x) (F' y) = c • B x y`, then `B.flip (F' y) (F x) = c • B.flip y x`. -/
theorem flip_compl₁₂_eq_smul {B : U →ₗ[R] U' →ₗ[R] W} {F : Module.End R U} {F' : Module.End R U'}
    {c : R} (h : B.compl₁₂ F F' = c • B) : B.flip.compl₁₂ F' F = c • B.flip := by
  ext y x
  simpa using congr($h x y)

end CommSemiring

section CommRing

variable {R U U' V V' W W' : Type*} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U']
  [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
  {p : U →ₗ[R] U' →ₗ[R] W} {q : V →ₗ[R] V' →ₗ[R] W'} {a : U →ₗ[R] V} {b : U' →ₗ[R] V'}

/-- **Splitting along a perfect pairing.** If `q (a x) (b y) = φ (p x y)`, where `p` is bijective
onto `U' →ₗ W` and `φ` is a linear isomorphism, then the range of `a` is complementary to the
annihilator `{v | ∀ y, q v (b y) = 0}` of the range of `b`. -/
theorem isCompl_range_ker_compl₂_of_compl₁₂_eq_compr₂ {φ : W ≃ₗ[R] W'}
    (h : q.compl₁₂ a b = p.compr₂ φ.toLinearMap) (hp : Bijective p) :
    IsCompl (range a) (ker (q.compl₂ b)) := by
  -- `y ↦ q · (b y)` after `a` is `p` followed by `φ`, which is bijective.
  refine (bijective_comp_iff.1 ?_).2.1
  rw [compl₂_comp_eq_compl₁₂, h]
  exact bijective_compr₂_of_equiv p φ hp

end CommRing

end LinearMap
