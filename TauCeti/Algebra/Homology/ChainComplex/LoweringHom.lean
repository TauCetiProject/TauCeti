/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Chain maps of degree `-1`

Let `K` and `L` be chain complexes indexed by `ℕ`. A family of maps `hₙ : Kₙ₊₁ ⟶ Lₙ` with
`h d = -d h` is a chain map of degree `-1` from `K` to `L`, and induces maps
`Hₙ₊₁(K) ⟶ Hₙ(L)`. On the component of degree `0` of `K` it is zero.

## Main definitions

* `ChainComplex.LoweringHom K L`: the chain maps of degree `-1`.
* `ChainComplex.LoweringHom.homologyMap`: the induced maps on homology.

## Main results

* `ChainComplex.LoweringHom.homologyMap_naturality`: naturality of the maps on homology.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §1.2.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace ChainComplex

variable {C : Type*} [Category* C] [Preadditive C]

/-- A chain map of degree `-1` between chain complexes: a family of maps `Kₙ₊₁ ⟶ Lₙ` which
anticommutes with the differentials. -/
@[ext]
structure LoweringHom (K L : ChainComplex C ℕ) where
  /-- The component `Kₙ₊₁ ⟶ Lₙ`. -/
  f (n : ℕ) : K.X (n + 1) ⟶ L.X n
  /-- The components anticommute with the differentials. -/
  d_comp_f (n : ℕ) : K.d (n + 2) (n + 1) ≫ f n = -(f (n + 1) ≫ L.d (n + 1) n)

namespace LoweringHom

attribute [reassoc] d_comp_f

section Homology

variable {K L : ChainComplex C ℕ} (h : LoweringHom K L) (n : ℕ)

private lemma iCycles_f_d [K.HasHomology (n + 1)] :
    (K.iCycles (n + 1) ≫ h.f n) ≫ L.d n ((ComplexShape.down ℕ).next n) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have hd : h.f (n + 1) ≫ L.d (n + 1) n = -(K.d (n + 2) (n + 1) ≫ h.f n) := by
      rw [h.d_comp_f, neg_neg]
    rw [ChainComplex.next_nat_succ, Category.assoc, hd, Preadditive.comp_neg, iCycles_d_assoc,
      zero_comp, neg_zero]

variable [K.HasHomology (n + 1)] [L.HasHomology n]

/-- The map on cycles induced by a chain map of degree `-1`. -/
def cyclesMap : K.cycles (n + 1) ⟶ L.cycles n :=
  L.liftCycles (K.iCycles (n + 1) ≫ h.f n) _ rfl (h.iCycles_f_d n)

/-- The map on cycles is the restriction of the map on chains. -/
@[reassoc (attr := simp)]
lemma cyclesMap_iCycles : h.cyclesMap n ≫ L.iCycles n = K.iCycles (n + 1) ≫ h.f n :=
  L.liftCycles_i _ _ _ _

@[reassoc]
private lemma toCycles_cyclesMap :
    K.toCycles (n + 2) (n + 1) ≫ h.cyclesMap n = -(h.f (n + 1) ≫ L.toCycles (n + 1) n) := by
  rw [← cancel_mono (L.iCycles n), Category.assoc, cyclesMap_iCycles, toCycles_i_assoc,
    h.d_comp_f, Preadditive.neg_comp, Category.assoc, toCycles_i]

/-- The map `Hₙ₊₁(K) ⟶ Hₙ(L)` induced by a chain map of degree `-1`. -/
def homologyMap : K.homology (n + 1) ⟶ L.homology n :=
  (K.homologyIsCokernel (n + 2) (n + 1) (by simp)).desc
    (CokernelCofork.ofπ (h.cyclesMap n ≫ L.homologyπ n) (by
      rw [toCycles_cyclesMap_assoc, Preadditive.neg_comp, Category.assoc,
        toCycles_comp_homologyπ, comp_zero, neg_zero]))

/-- The map on homology is induced by the map on cycles. -/
@[reassoc (attr := simp)]
lemma homologyπ_homologyMap :
    K.homologyπ (n + 1) ≫ h.homologyMap n = h.cyclesMap n ≫ L.homologyπ n :=
  (K.homologyIsCokernel (n + 2) (n + 1) (by simp)).fac _ WalkingParallelPair.one

/-- If `h` and `h'` commute with chain maps `φ` and `ψ` in degree `n`, then so do the maps which
they induce on homology. -/
@[reassoc]
lemma homologyMap_naturality {K' L' : ChainComplex C ℕ} [K'.HasHomology (n + 1)]
    [L'.HasHomology n] {h' : LoweringHom K' L'} {φ : K ⟶ K'} {ψ : L ⟶ L'}
    (H : φ.f (n + 1) ≫ h'.f n = h.f n ≫ ψ.f n) :
    HomologicalComplex.homologyMap φ (n + 1) ≫ h'.homologyMap n =
      h.homologyMap n ≫ HomologicalComplex.homologyMap ψ n := by
  have hc : HomologicalComplex.cyclesMap φ (n + 1) ≫ h'.cyclesMap n =
      h.cyclesMap n ≫ HomologicalComplex.cyclesMap ψ n := by
    simp [← cancel_mono (L'.iCycles n), H]
  rw [← cancel_epi (K.homologyπ (n + 1)), homologyπ_naturality_assoc, homologyπ_homologyMap,
    homologyπ_homologyMap_assoc, homologyπ_naturality, reassoc_of% hc]

end Homology

end LoweringHom

end ChainComplex
