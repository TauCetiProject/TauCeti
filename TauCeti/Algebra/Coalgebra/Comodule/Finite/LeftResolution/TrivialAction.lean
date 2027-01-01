/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.EquivariantlyExact.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Basic
public import TauCeti.CategoryTheory.Action.TrivialOn.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.LeftResolution.Syzygy
import TauCeti.CategoryTheory.Action.TrivialOn.Resolution

/-!
# Trivial actions and left resolutions of comodules

Let `F` be an equivariantly exact functor from the finite projective comodules over a coalgebra to
the objects of a triangulated category with an action of a monoid `G`. Let `V` be a finite
projective comodule, and let `S` be a subset of `G` whose elements act on `F V` with finite orders
which are invertible in the endomorphisms. Let `K` be a left resolution of `V` whose terms `K j` are
finite projective for `j ≤ n`, and let `Z` be its `n`-th syzygy: the image of the term `K (n + 1)`
in `K n`. If `S` acts trivially on `F (K j)` for all `j ≤ n`, and there are no nonzero morphisms
from `F V` to `(F Z)⟦n + 1⟧`, then `S` acts trivially on `F V`. The resolution can be infinite, and
it is not assumed that `F` commutes with a colimit of its truncations.

## Main results

* `CategoryTheory.Functor.IsEquivariantlyExact.trivialOnSet_of_isLeftResolution`: the criterion for
  left resolutions.
* `CategoryTheory.Functor.IsEquivariantlyExact.trivialOnSet_of_isLeftResolution_of_isLE`: the same,
  where `S` acts trivially on the values of `F` on all terms, and the condition on morphisms is
  replaced by a uniform upper bound for a t-structure on the values of `F` on the syzygies, and the
  vanishing of the morphisms from `F V` to sufficiently negative objects.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section IX.5](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits Pretriangulated TauCeti TauCeti.FGComoduleCat

namespace CategoryTheory.Functor

universe u v w

variable {R : Type u} [CommRing R] {D : Type v} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {G : Type*} [Monoid G]
  {F : (FGComoduleCat.isProjective.{u, v, w} R D).FullSubcategory ⥤ Action C G} {S : Set G}

/-- **Left resolutions.** Let `F` be equivariantly exact, and let `K` be a left resolution of a
finite projective comodule `V`. Let `n` be such that the terms `K.X j` for `j ≤ n` are finite
projective, and `S` acts trivially on `F (K.X j)` for all `j ≤ n`. Suppose that each element of `S`
acts on `F V` with a finite order dividing an integer which is invertible in the endomorphisms.
Suppose also that there are no nonzero morphisms from `F V` to `(F Z)⟦n + 1⟧`, for each
factorization of `K.X (n + 1) ⟶ K.X n` as a surjection onto a finite projective comodule `Z`
followed by an injection. Then `S` acts trivially on `F V`. -/
theorem IsEquivariantlyExact.trivialOnSet_of_isLeftResolution (hF : F.IsEquivariantlyExact)
    {V : (FGComoduleCat.isProjective.{u, v, w} R D).FullSubcategory}
    {K : ChainComplex (FGComoduleCat.{u, v, w} R D) ℕ} {ε : K.X 0 ⟶ V.obj}
    (h : IsLeftResolution ε) (n : ℕ) (hKp : ∀ j ≤ n, FGComoduleCat.isProjective R D (K.X j))
    (hK : ∀ j (hj : j ≤ n), Action.trivialOnSet C S (F.obj ⟨K.X j, hKp j hj⟩))
    (hfin : ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End (F.obj V).V) ∧ (F.obj V).ρ g ^ n = 1)
    (hconv : ∀ (Z : (FGComoduleCat.isProjective.{u, v, w} R D).FullSubcategory)
      (p : K.X (n + 1) ⟶ Z.obj) (i : Z.obj ⟶ K.X n), Function.Surjective p → Function.Injective i →
        p ≫ i = K.d (n + 1) n → ∀ f : (F.obj V).V ⟶ (F.obj Z).V⟦((n + 1 : ℕ) : ℤ)⟧, f = 0) :
    Action.trivialOnSet C S (F.obj V) := by
  obtain ⟨Z, i, p, hZ, h₀, h₁⟩ :=
    h.exists_syzygies (n := n) (fun j hj ↦ hKp j (mod_cast hj)) V.property
  obtain ⟨hi, hp, hpi⟩ := hZ n le_rfl
  -- The objects `V`, `Z 0`, `Z 1`, ..., with the triangles of the sequences `Z 0 → K₀ → V` and
  -- `Z (j + 1) → K (j + 1) → Z j` up to the stage `n`. After this stage the morphisms are zero.
  let M : ℕ → Action C G := fun
    | 0 => F.obj V
    | j + 1 => F.obj (Z j)
  have hT (j : ℕ) : ∃ (X : Action C G) (k : (M (j + 1)).V ⟶ X.V) (q : X ⟶ M j)
      (δ : M j ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj (M (j + 1))),
        j < n + 1 → Triangle.mk k q.hom δ.hom ∈ distTriang C ∧ Action.trivialOnSet C S X := by
    by_cases hj : j ≤ n
    · refine ⟨F.obj ⟨K.X j, hKp j hj⟩, ?_⟩
      match j with
      | 0 =>
        obtain ⟨δ, hT⟩ := hF.exists_distTriang (Z 0).property (hKp 0 hj) V.property h₀
        exact ⟨_, _, δ, fun _ ↦ ⟨hT, hK 0 hj⟩⟩
      | j + 1 =>
        obtain ⟨δ, hT⟩ := hF.exists_distTriang (Z (j + 1)).property (hKp (j + 1) hj) (Z j).property
          (h₁ j (mod_cast hj))
        exact ⟨_, _, δ, fun _ ↦ ⟨hT, hK (j + 1) hj⟩⟩
    · exact ⟨M j, 0, 𝟙 _, 0, fun h ↦ absurd (Nat.lt_succ_iff.mp h) hj⟩
  choose X k q δ hT using hT
  exact Action.trivialOnSet_of_resolution (M := M) q δ (n + 1) (fun j hj ↦ (hT j hj).1)
    (fun j hj ↦ (hT j hj).2) hfin (hconv (Z n) (p n) (i n) hp hi hpi)

/-- **Left resolutions with bounded values.** Let `F` be equivariantly exact, and let `K` be a left
resolution of a finite projective comodule `V` by finite projective comodules, such that `S` acts
trivially on `F (K.X j)` for all `j`. Suppose that each element of `S` acts on `F V` with a finite
order dividing an integer which is invertible in the endomorphisms. Suppose also that, for a
t-structure and some integers `a` and `b`, the values of `F` on the syzygies of `K` are in degrees
at most `a`, and there are no nonzero morphisms from `F V` to objects in degrees at most `b`. Then
`S` acts trivially on `F V`. -/
theorem IsEquivariantlyExact.trivialOnSet_of_isLeftResolution_of_isLE (hF : F.IsEquivariantlyExact)
    {V : (FGComoduleCat.isProjective.{u, v, w} R D).FullSubcategory}
    {K : ChainComplex (FGComoduleCat.{u, v, w} R D) ℕ} {ε : K.X 0 ⟶ V.obj}
    (h : IsLeftResolution ε) (hKp : ∀ j, FGComoduleCat.isProjective R D (K.X j))
    (hK : ∀ j, Action.trivialOnSet C S (F.obj ⟨K.X j, hKp j⟩))
    (hfin : ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End (F.obj V).V) ∧ (F.obj V).ρ g ^ n = 1)
    (t : Triangulated.TStructure C) (a b : ℤ)
    (ha : ∀ (n : ℕ) (Z : (FGComoduleCat.isProjective.{u, v, w} R D).FullSubcategory)
      (p : K.X (n + 1) ⟶ Z.obj) (i : Z.obj ⟶ K.X n), Function.Surjective p →
        Function.Injective i → p ≫ i = K.d (n + 1) n → t.IsLE (F.obj Z).V a)
    (hb : ∀ Y, t.IsLE Y b → ∀ f : (F.obj V).V ⟶ Y, f = 0) :
    Action.trivialOnSet C S (F.obj V) := by
  refine hF.trivialOnSet_of_isLeftResolution h (a - b).toNat (fun j _ ↦ hKp j) (fun j _ ↦ hK j) hfin
    fun Z p i hp hi hpi ↦ hb _ ?_
  have := ha _ Z p i hp hi hpi
  have := t.isLE_shift (F.obj Z).V a ((a - b).toNat + 1 : ℕ) (a - ((a - b).toNat + 1 : ℕ))
  exact t.isLE_of_le _ (a - ((a - b).toNat + 1 : ℕ)) b

end CategoryTheory.Functor
