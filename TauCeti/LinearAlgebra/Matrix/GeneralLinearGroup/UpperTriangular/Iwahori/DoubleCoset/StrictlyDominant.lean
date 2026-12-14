/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TwistedConjugacy

/-!
# Strictly dominant pro-`p` Iwahori double cosets of `GL_m`

Let `K` be a field with a valuation subring `A`, and let `I₁ ⊆ GL_m(K)` be the image of the
pro-`p` Iwahori subgroup `TauCeti.iwahoriOne m A` of `GL_m(A)`. Double cosets `I₁ · diag(t) · I₁`
of dominant diagonal elements multiply like the diagonal elements themselves.

Now let `K` carry `[Valued K Γ₀]`, take `A = Valued.v.valuationSubring`, and assume
`[CompactSpace A]` and `[MulArchimedean Γ₀ˣ]`. Then an element of a double coset
`I₁ · diag(s) · I₁` with strictly increasing entry valuations is regular: its characteristic
polynomial is separable. The case of a general valuation subring is not treated here.

## Main results

* `TauCeti.mul_mem_doubleCoset_diagGL_mul`: for `t, s` in the dominant torus,
  `(I₁ · diag(t) · I₁) · (I₁ · diag(s) · I₁) ⊆ I₁ · diag(t * s) · I₁`.
* `TauCeti.strictlyDominant`: the subsemigroup of `GL_m(K)` of the elements lying in some
  `I₁ · diag(s) · I₁` with `i ↦ A.valuation (s i)` strictly increasing.
* `TauCeti.separable_charpoly_of_mem_strictlyDominant`: for `[Valued K Γ₀]` with
  `A = Valued.v.valuationSubring`, `[CompactSpace A]` and `[MulArchimedean Γ₀ˣ]`, every element of
  `TauCeti.strictlyDominant m A` has separable characteristic polynomial.

## References

* Adapted from `src/Lib/Shimura/TraceFormula/TestFunction.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.Variety.dominant_doubleCoset_mul`, `New.Variety.strictlyDominantAt`,
  `New.Variety.mul_mem_strictlyDominantAt` and the local step of
  `New.Variety.isRegularHecke_of_strictlyDominantAt`. The local statements here drop the inverse
  transpose `dualComponent` of grh-lean and work at a single place.
-/

public section

namespace TauCeti

open Matrix DoubleCoset Polynomial

section ValuationSubring

variable {K : Type*} [Field K] {m : Type*} [Fintype m] [LinearOrder m]

/-- **Products of dominant pro-`p` Iwahori double cosets.** If `t, s : m → Kˣ` are dominant
(weakly increasing entry valuations), the product of an element of `I₁ · diag(t) · I₁` and an
element of `I₁ · diag(s) · I₁` lies in `I₁ · diag(t * s) · I₁`. -/
theorem mul_mem_doubleCoset_diagGL_mul {A : ValuationSubring K} {t s : m → Kˣ}
    (ht : t ∈ dominantTorus m A.valuation) (hs : s ∈ dominantTorus m A.valuation)
    {g g' : GL m K}
    (hg : g ∈ doubleCoset (GeneralLinearGroup.diagonal t)
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))))
    (hg' : g' ∈ doubleCoset (GeneralLinearGroup.diagonal s)
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))) :
    g * g' ∈ doubleCoset (GeneralLinearGroup.diagonal (t * s))
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) := by
  obtain ⟨k, hk, l, hl, rfl⟩ := mem_doubleCoset.mp hg
  obtain ⟨k', hk', l', hl', rfl⟩ := mem_doubleCoset.mp hg'
  obtain ⟨a, b, hab, ha, hb⟩ := A.exists_map_iwahoriOne_split (mul_mem hl hk')
  refine mem_doubleCoset.mpr
    ⟨k * (GeneralLinearGroup.diagonal t * a * (GeneralLinearGroup.diagonal t)⁻¹),
    mul_mem hk (ha t ((mem_dominantTorus_iff m A.valuation).mp ht)),
    (GeneralLinearGroup.diagonal s)⁻¹ * b * GeneralLinearGroup.diagonal s * l',
    mul_mem (hb s ((mem_dominantTorus_iff m A.valuation).mp hs)) hl', ?_⟩
  calc k * GeneralLinearGroup.diagonal t * l * (k' * GeneralLinearGroup.diagonal s * l')
      = k * GeneralLinearGroup.diagonal t * (l * k') * GeneralLinearGroup.diagonal s * l' := by
        group
    _ = _ := by rw [hab, map_mul]; group

variable (m) (A : ValuationSubring K) in
/-- The *strictly dominant* elements of `GL_m(K)`: those lying in a pro-`p` Iwahori double coset
`I₁ · diag(s) · I₁` whose diagonal entries have strictly increasing valuations. They form a
subsemigroup by `TauCeti.mul_mem_doubleCoset_diagGL_mul`. -/
def strictlyDominant : Subsemigroup (GL m K) where
  carrier := {g | ∃ s : m → Kˣ, StrictMono (fun i ↦ A.valuation (s i : K)) ∧
    g ∈ doubleCoset (GeneralLinearGroup.diagonal s)
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))}
  mul_mem' := by
    rintro g g' ⟨s, hs, hg⟩ ⟨s', hs', hg'⟩
    refine ⟨s * s', fun i j hij ↦ ?_, mul_mem_doubleCoset_diagGL_mul
      ((mem_dominantTorus_iff m _).mpr hs.monotone) ((mem_dominantTorus_iff m _).mpr hs'.monotone)
      hg hg'⟩
    simp only [Pi.mul_apply, Units.val_mul, map_mul]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hs hij) (hs'.monotone hij.le) zero_le
      (pos_iff_ne_zero.mpr (by simp))

/-- Membership in the subsemigroup `TauCeti.strictlyDominant m A`. -/
@[simp]
theorem mem_strictlyDominant_iff {A : ValuationSubring K} {g : GL m K} :
    g ∈ strictlyDominant m A ↔ ∃ s : m → Kˣ, StrictMono (fun i ↦ A.valuation (s i : K)) ∧
      g ∈ doubleCoset (GeneralLinearGroup.diagonal s)
        ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
        ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) :=
  Iff.rfl

end ValuationSubring

section Valued

variable {K Γ₀ m : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  [Fintype m] [LinearOrder m]

/-- **Strictly dominant elements are regular.** Let `[Valued K Γ₀]` with `[MulArchimedean Γ₀ˣ]`,
and let `A = Valued.v.valuationSubring` with `[CompactSpace A]`. Every element `g` of
`TauCeti.strictlyDominant m A` has separable characteristic polynomial. -/
theorem separable_charpoly_of_mem_strictlyDominant [MulArchimedean Γ₀ˣ]
    [CompactSpace (Valued.v (R := K)).valuationSubring] {g : GL m K}
    (hg : g ∈ strictlyDominant m (Valued.v (R := K)).valuationSubring) :
    (g : Matrix m m K).charpoly.Separable := by
  -- `g` is `I₁`-conjugate to `diag(s * d)` with `v (d i) = 1`, whose entries have pairwise
  -- distinct valuations.
  obtain ⟨s, hs, hg⟩ := mem_strictlyDominant_iff.mp hg
  have hequiv := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hs' : StrictMono fun i : m ↦ Valued.v (s i : K) :=
    fun i j hij ↦ hequiv.lt_iff_lt.mpr (hs hij)
  obtain ⟨k, -, d, hd, hk⟩ := exists_inv_mul_mul_map_eq_diagGL_mul hs' (RingHom.id K)
    (fun _ ↦ rfl) Function.surjective_id hg
  rw [GeneralLinearGroup.map_id, MonoidHom.id_apply] at hk
  have hk' : g * k = k * GeneralLinearGroup.diagonal (s * d) := by rw [← hk]; group
  have hconj : (g : Matrix m m K) * (k : Matrix m m K) =
      k * diagonal fun i ↦ ((s * d) i : K) := by
    simpa [GeneralLinearGroup.coe_diagonal_apply] using congrArg Units.val hk'
  rw [charpoly_eq_prod_of_mul_eq_mul_diagonal hconj, separable_prod_X_sub_C_iff]
  have hv (i : m) : Valued.v ((s * d) i : K) = Valued.v (s i : K) := by
    have hdi : Valued.v (d i : K) = 1 :=
      hequiv.eq_one_iff_eq_one.mpr (valuation_eq_one_of_diagGL_mem_map_iwahoriOne hd i)
    simp [hdi]
  have hcomp : (Valued.v ∘ fun i ↦ ((s * d) i : K)) = fun i ↦ Valued.v (s i : K) := funext hv
  exact .of_comp (f := Valued.v) (hcomp ▸ hs'.injective)

end Valued

end TauCeti
