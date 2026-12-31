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
import TauCeti.CategoryTheory.ObjectProperty.Map

/-!
# Trivial actions and left resolutions of comodules

Let `F` be an equivariantly exact functor from the finite projective comodules over a coalgebra to
the objects of a triangulated category with an action of a monoid `G`. Let `V` be a finite
projective comodule, and let `S` be a subset of `G` whose elements act on `F V` with finite orders
which are invertible in the endomorphisms. If `S` acts trivially on the values of `F` on the terms
of a left resolution of `V`, then it acts trivially on `F V`, provided that for some `n` there are
no nonzero morphisms from `F V` to `(F Z)⟦n + 1⟧`, where `Z` is the `n`-th syzygy: the image in the
`n`-th term of the resolution of the next term. The resolution can be infinite, and it is not
assumed that `F` commutes with a colimit of its truncations.

## Main results

* `TauCeti.FGComoduleCat.IsEquivariantlyExact.trivialOnSet_of_isLeftResolution`: the criterion for
  left resolutions.
* `TauCeti.FGComoduleCat.IsEquivariantlyExact.trivialOnSet_of_isLeftResolution_of_isLE`: the same,
  where the condition on morphisms is replaced by a uniform upper bound for a t-structure on the
  values of `F` on the syzygies, and the vanishing of the morphisms from `F V` to sufficiently
  negative objects.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section IX.5](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory Limits Pretriangulated

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommRing R] {D : Type v} [AddCommMonoid D] [Module R D] [Coalgebra R D]
  {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {G : Type*} [Monoid G]
  {F : (isProjective.{u, v, w} R D).FullSubcategory ⥤ Action C G} {S : Set G}

/-- **Left resolutions.** Let `F` be equivariantly exact, and let `K` be a left resolution of a
finite projective comodule `V`, such that `S` acts trivially on the values of `F` on the terms of
`K`. Suppose that each element of `S` acts on `F V` with a finite order dividing an integer which is
invertible in the endomorphisms. Suppose also that for some `n` there are no nonzero morphisms from
`F V` to `(F Z)⟦n + 1⟧`, for each factorization of `K.X (n + 1) ⟶ K.X n` as a surjection onto a
finite projective comodule `Z` followed by an injection. Then `S` acts trivially on `F V`. -/
theorem IsEquivariantlyExact.trivialOnSet_of_isLeftResolution (hF : IsEquivariantlyExact F)
    {V : (isProjective.{u, v, w} R D).FullSubcategory}
    {K : ChainComplex (FGComoduleCat.{u, v, w} R D) ℕ} {ε : K.X 0 ⟶ V.obj}
    (h : IsLeftResolution ε)
    (hK : ∀ n, ((Action.trivialOnSet C S).inverseImage F).map (isProjective R D).ι (K.X n))
    (hfin : ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End (F.obj V).V) ∧ (F.obj V).ρ g ^ n = 1)
    (hconv : ∃ n : ℕ, ∀ (Z : (isProjective.{u, v, w} R D).FullSubcategory)
      (p : K.X (n + 1) ⟶ Z.obj) (i : Z.obj ⟶ K.X n), Function.Surjective p → Function.Injective i →
        p ≫ i = K.d (n + 1) n → ∀ f : (F.obj V).V ⟶ (F.obj Z).V⟦((n + 1 : ℕ) : ℤ)⟧, f = 0) :
    Action.trivialOnSet C S (F.obj V) := by
  choose hKp hKt using fun n ↦ ObjectProperty.prop_map_ι_iff.mp (hK n)
  obtain ⟨Z, i, p, hZ, hpi, h₀, h₁⟩ := h.exists_syzygies hKp V.property
  obtain ⟨n, hn⟩ := hconv
  have hi : Function.Injective (i n) := match n with
    | 0 => h₀.injective
    | n + 1 => (h₁ n).injective
  -- The objects `V`, `Z 0`, `Z 1`, ..., with the triangles of the sequences `Z 0 → K₀ → V` and
  -- `Z (n + 1) → K (n + 1) → Z n`.
  let M : ℕ → Action C G := fun
    | 0 => F.obj V
    | n + 1 => F.obj ⟨Z n, hZ n⟩
  have hT (n : ℕ) : ∃ (j : (M (n + 1)).V ⟶ (F.obj ⟨K.X n, hKp n⟩).V)
      (q : F.obj ⟨K.X n, hKp n⟩ ⟶ M n)
      (δ : M n ⟶ ((shiftFunctor C (1 : ℤ)).mapAction G).obj (M (n + 1))),
        Triangle.mk j q.hom δ.hom ∈ distTriang C := match n with
    | 0 => ⟨_, _, hF.exists_distTriang (hZ 0) (hKp 0) V.property h₀⟩
    | n + 1 => ⟨_, _, hF.exists_distTriang (hZ (n + 1)) (hKp (n + 1)) (hZ n) (h₁ n)⟩
  choose j q δ hT using hT
  exact Action.trivialOnSet_of_resolution (M := M) q δ hT hKt hfin
    ⟨n + 1, hn ⟨Z n, hZ n⟩ (p n) (i n) (h₁ n).surjective hi (hpi n)⟩

/-- **Left resolutions with bounded values.** In `trivialOnSet_of_isLeftResolution`, the condition
on morphisms holds if, for a t-structure and some integers `a` and `b`, the values of `F` on the
syzygies of `K` are in degrees at most `a`, and there are no nonzero morphisms from `F V` to objects
in degrees at most `b`. -/
theorem IsEquivariantlyExact.trivialOnSet_of_isLeftResolution_of_isLE (hF : IsEquivariantlyExact F)
    {V : (isProjective.{u, v, w} R D).FullSubcategory}
    {K : ChainComplex (FGComoduleCat.{u, v, w} R D) ℕ} {ε : K.X 0 ⟶ V.obj}
    (h : IsLeftResolution ε)
    (hK : ∀ n, ((Action.trivialOnSet C S).inverseImage F).map (isProjective R D).ι (K.X n))
    (hfin : ∀ g ∈ S, ∃ n : ℕ, IsUnit (n : End (F.obj V).V) ∧ (F.obj V).ρ g ^ n = 1)
    (t : Triangulated.TStructure C) (a b : ℤ)
    (ha : ∀ (n : ℕ) (Z : (isProjective.{u, v, w} R D).FullSubcategory) (p : K.X (n + 1) ⟶ Z.obj)
      (i : Z.obj ⟶ K.X n), Function.Surjective p → Function.Injective i → p ≫ i = K.d (n + 1) n →
        t.IsLE (F.obj Z).V a)
    (hb : ∀ Y, t.IsLE Y b → ∀ f : (F.obj V).V ⟶ Y, f = 0) :
    Action.trivialOnSet C S (F.obj V) := by
  refine hF.trivialOnSet_of_isLeftResolution h hK hfin
    ⟨(a - b).toNat, fun Z p i hp hi hpi ↦ hb _ ?_⟩
  have := ha _ Z p i hp hi hpi
  have := t.isLE_shift (F.obj Z).V a ((a - b).toNat + 1 : ℕ) (a - ((a - b).toNat + 1 : ℕ))
  exact t.isLE_of_le _ (a - ((a - b).toNat + 1 : ℕ)) b

end TauCeti.FGComoduleCat
