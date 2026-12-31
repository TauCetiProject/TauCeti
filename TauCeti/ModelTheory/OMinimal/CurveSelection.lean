/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Basic
public import TauCeti.ModelTheory.OMinimal.Basic
import Mathlib.Topology.Algebra.Order.Group
import TauCeti.ModelTheory.OMinimal.DefinableChoice
import TauCeti.ModelTheory.OMinimal.Monotonicity
import TauCeti.ModelTheory.OMinimal.OrderedGroup

/-!
# Curve selection

Let `R` be a nontrivial linearly ordered abelian group with an o-minimal structure in which addition
is definable. The curve selection lemma `TauCeti.OMinimalStructure.exists_tendsto_of_mem_closure`
says that each point `a` in the closure of a definable set `A ⊆ Rⁿ` is the limit of a continuous
definable curve in `A`. It replaces sequences in arguments about closures of definable sets: the
curve lies in the definable category, whereas a sequence does not.

Definable choice picks a point `γ t` of `A` in the open box of radius `t` around `a`, and by the
monotonicity theorem `γ` is continuous on some interval `(0, ε)`.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 6, §1.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.OMinimalStructure

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
  {S : OMinimalStructure R} {n : ℕ}

/-- **Curve selection** (van den Dries, Chapter 6, (1.5)). In a nontrivial ordered abelian group
with an o-minimal structure in which addition is definable, a point in the closure of a definable
set `A` is the limit at `0⁺` of a continuous definable curve `γ : (0, ε) → A`. -/
theorem exists_tendsto_of_mem_closure [Nontrivial R] [TopologicalSpace R] [OrderTopology R]
    (hadd : S.Definable 3 {x | x 2 = x 0 + x 1}) {A : Set (Fin n → R)} (hA : S.Definable n A)
    {a : Fin n → R} (ha : a ∈ closure A) :
    ∃ ε > 0, ∃ γ : R → Fin n → R,
      S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) {t | t 0 ∈ Ioo 0 ε} ∧
        ContinuousOn γ (Ioo 0 ε) ∧ MapsTo γ (Ioo 0 ε) A ∧ Tendsto γ (𝓝[>] 0) (𝓝 a) := by
  have := denselyOrdered_of_definable_add hadd
  -- The points of `A` in the open box of radius `t` around `a`, in coordinates `(t, y)`.
  let B : Set (Fin (1 + n) → R) := {z | (z ∘ Fin.natAdd 1) ∈ A ∧
    ∀ i, a i < z (Fin.natAdd 1 i) + z (Fin.castAdd n 0) ∧
      z (Fin.natAdd 1 i) < a i + z (Fin.castAdd n 0)}
  have hB : S.Definable (1 + n) B := by
    have hcoord (i : Fin (1 + n)) := definableFunOn_apply (S.definable_univ _) i
    have hconst (i : Fin n) := definableFunOn_const (S.definable_univ (1 + n)) (a i)
    simp only [B, ofPred_and, ofPred_forall]
    refine (hA.preimage_comp (Fin.natAdd 1)).inter (Definable.iInter fun i => ?_)
    simpa using ((hconst i).definable_inter_setOf_lt ((hcoord _).add hadd (hcoord _))).inter
      ((hcoord (Fin.natAdd 1 i)).definable_inter_setOf_lt ((hconst i).add hadd (hcoord _)))
  have hBmem {t : R} {y : Fin n → R} : Fin.append (fun _ => t) y ∈ B ↔
      y ∈ A ∧ ∀ i, a i < y i + t ∧ y i < a i + t := by
    have h : Fin.append (fun _ => t) y ∘ Fin.natAdd 1 = y := funext (Fin.append_right _ y)
    simp only [B, mem_ofPred_eq, h, Fin.append_left, Fin.append_right]
  obtain ⟨f, hf, hfB, -⟩ := exists_definableMapOn_section hadd hB
  let γ (t : R) : Fin n → R := f fun _ => t
  have hγ : S.DefinableMapOn (fun t : Fin 1 → R => γ (t 0)) univ :=
    hf.congr fun t _ => congrArg f (funext fun i => by rw [Subsingleton.elim i 0])
  have hγB {t : R} (ht : 0 < t) : γ t ∈ A ∧ ∀ i, a i < γ t i + t ∧ γ t i < a i + t := by
    have hU : {y | ∀ i, a i < y i + t ∧ y i < a i + t} ∈ 𝓝 a := by
      refine eventually_all.2 fun i => ?_
      have h := (continuous_apply i).tendsto a
      filter_upwards [h.eventually_const_lt (sub_lt_self (a i) ht),
        h.eventually_lt_const (lt_add_of_pos_right (a i) ht)] with y hy hy'
      exact ⟨sub_lt_iff_lt_add.1 hy, hy'⟩
    obtain ⟨y, hyU, hyA⟩ := mem_closure_iff_nhds.1 ha _ hU
    exact hBmem.1 (hfB _ ⟨y, hBmem.2 ⟨hyA, hyU⟩⟩)
  -- Each coordinate of `γ` has finitely many discontinuities, so `γ` is continuous near `0⁺`.
  have hfin : {t | ¬ ContinuousAt γ t}.Finite := by
    have h := finite_iUnion fun i => (hγ.definableFunOn_apply i).finite_setOf_not_continuousAt
      (A := univ) (f := fun t => γ t i)
    exact h.subset fun t ht => by simpa [continuousAt_pi] using ht
  have hev : ∀ᶠ t in 𝓝[>] (0 : R), ContinuousAt γ t :=
    (eventually_cofinite.2 hfin).filter_mono ((nhdsGT_le_nhdsNE 0).trans (nhdsNE_le_cofinite 0))
  obtain ⟨ε, hε, hcont⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hIoo : S.Definable 1 {t | t 0 ∈ Ioo 0 ε} :=
    (S.definable_setOf_const_lt 0 0).inter (S.definable_setOf_lt_const 0 ε)
  refine ⟨ε, hε, γ, hγ.mono hIoo (subset_univ _), fun t ht => (hcont ht).continuousWithinAt,
    fun t ht => (hγB ht.1).1, tendsto_pi_nhds.2 fun i => ?_⟩
  have hid : Tendsto id (𝓝[>] (0 : R)) (𝓝 0) := nhdsWithin_le_nhds
  have hsub : Tendsto (fun t => a i - t) (𝓝[>] 0) (𝓝 (a i)) := by
    simpa using tendsto_const_nhds.sub hid
  have hadd' : Tendsto (fun t => a i + t) (𝓝[>] 0) (𝓝 (a i)) := by
    simpa using tendsto_const_nhds.add hid
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub hadd' ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with t ht
  · exact (sub_lt_iff_lt_add.2 ((hγB ht).2 i).1).le
  · exact ((hγB ht).2 i).2.le

end TauCeti.OMinimalStructure
