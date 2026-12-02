/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.IntegralNullVector
public import TauCeti.Combinatorics.SimpleGraph.Finite
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic

/-!
# Integral null vectors and affine marks

The native affine marks have coordinate gcd one, fixed by their value one at the affine node.
Under any actual isomorphism to a graphical affine diagram, every natural-valued additive
function is its coordinate gcd times the transported marks. In particular, the unique positive
primitive integral null vector is the transported native marks. This comparison does not
assume that a chosen vertex of the original graph has mark one. As a consequence, every graph
automorphism of an affine diagram preserves its marks.

See Kac, *Infinite dimensional Lie algebras*, 3rd edition, Chapter 4, for affine marks and
positive additive functions.
-/

public section

open Finset

namespace TauCeti.AffineDynkinType

/-- The affine-node normalization makes the native marks primitive. -/
-- Apply before the concrete mark vectors are expanded.
@[simp↓]
theorem gcd_marks (t : AffineDynkinType) : univ.gcd t.marks = 1 := by
  rw [← Finset.normalize_gcd, normalize_eq_one, isUnit_iff_dvd_one]
  simpa using (univ.gcd_dvd (f := t.marks) (mem_univ t.affineNode))

/-- The natural-number marks are primitive, fixed by their value one at the affine node. -/
theorem gcd_toNat_marks (t : AffineDynkinType) : univ.gcd (fun i ↦ (t.marks i).toNat) = 1 :=
  Nat.dvd_one.mp <| by
    simpa using univ.gcd_dvd (f := fun i ↦ (t.marks i).toNat) (mem_univ t.affineNode)

/-- The natural-number marks of a valid graphical diagram are a null vector: each is half the sum
over its neighbours. -/
theorem sum_toNat_marks_neighborFinset_eq_two_mul {t : AffineDynkinType} (ht : t.Valid)
    (hg : t.IsGraphical) (i : Fin t.nodes) :
    ∑ j ∈ t.graph.neighborFinset i, (t.marks j).toNat = 2 * (t.marks i).toNat := by
  zify
  simpa only [natCast_toNat_marks] using sum_marks_neighborFinset_eq_two_mul ht hg i

end TauCeti.AffineDynkinType

namespace SimpleGraph

variable {V : Type*} [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {t : TauCeti.AffineDynkinType}

/-- An isomorphism with a graphical affine diagram identifies every natural-valued null vector
with its coordinate gcd times the native marks. Thus gcd one fixes the primitive normalization. -/
theorem Iso.eq_gcd_smul_marks_comp (e : G ≃g t.graph) (ht : t.Valid) (hg : t.IsGraphical)
    {a : V → ℕ} (ha : ∀ i, ∑ j ∈ G.neighborFinset i, a j = 2 * a i) :
    (fun i ↦ (a i : ℤ)) = ((univ.gcd a : ℕ) : ℤ) • (t.marks ∘ e) := by
  let δ : V → ℕ := fun i ↦ (t.marks (e i)).toNat
  have hcast (i : V) : (δ i : ℤ) = t.marks (e i) := t.natCast_toNat_marks (e i)
  have hmarks (i : V) : ∑ j ∈ G.neighborFinset i, δ j = 2 * δ i :=
    (e.sum_neighborFinset_comp i fun j ↦ (t.marks j).toNat).trans
      (TauCeti.AffineDynkinType.sum_toNat_marks_neighborFinset_eq_two_mul ht hg (e i))
  have hprim : univ.gcd δ = 1 := by
    rw [← t.gcd_toNat_marks, ← image_univ_of_surjective e.surjective, gcd_image]
    simp only [δ, Function.comp_def]
  have hG := e.preconnected_iff.mpr
    (TauCeti.AffineDynkinType.graph_connected ht).preconnected
  have heq := hG.eq_gcd_smul_of_sum_eq_two_mul hmarks hprim ha
  ext i
  have hi := congrFun heq i
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hi ⊢
  rw [hi, Nat.cast_mul, hcast]

open TauCeti.AffineDynkinType in
/-- **Graph automorphisms of an affine diagram preserve its marks.** For a valid graphical diagram
the marks are the unique primitive positive null vector, and away from that range they are
constant. -/
theorem Iso.marks_comp (σ : t.graph ≃g t.graph) : t.marks ∘ σ = t.marks := by
  by_cases h : t.Valid ∧ t.IsGraphical
  · obtain ⟨ht, hg⟩ := h
    have key := σ.eq_gcd_smul_marks_comp ht hg (sum_toNat_marks_neighborFinset_eq_two_mul ht hg)
    rw [gcd_toNat_marks, Nat.cast_one, one_smul] at key
    funext i
    simpa only [natCast_toNat_marks] using (congrFun key i).symm
  · funext i
    cases t with
    | A n => simp only [Function.comp_apply, marks_A_apply]
    | D n =>
      have hn : n < 4 := by simpa [isGraphical_D] using h
      simp only [Function.comp_apply, marks_D_apply]
      split_ifs <;> omega
    | E6 => simp [isGraphical_E6] at h
    | E7 => simp [isGraphical_E7] at h
    | E8 => simp [isGraphical_E8] at h

/-- Graph automorphisms of an affine diagram preserve its marks, pointwise. -/
@[simp]
theorem Iso.marks_apply (σ : t.graph ≃g t.graph) (i : Fin t.nodes) : t.marks (σ i) = t.marks i :=
  congrFun σ.marks_comp i

end SimpleGraph
