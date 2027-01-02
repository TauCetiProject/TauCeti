/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.Combinatorics.SimpleGraph.Dart.Component
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.SecondOrder
import TauCeti.LinearAlgebra.Dimension.Pi

/-!
# The standard Laplacian on a metric graph

When all edge lengths are positive, each oriented edge `e` of the metric graph has a
coordinate increasing from `0` at its tail to its length `ℓ e` at its head.
The standard Laplacian acts by the negative second derivative on each interval, with
continuity and Kirchhoff conditions at the vertices. We describe its eigenspaces directly
in terms of real edge functions. Extending each function by zero outside its interval
keeps the ambient space independent of the lengths without introducing extra degrees
of freedom. All derivatives, including those at the endpoints, are within the interval.

The definitions extend formally to arbitrary real lengths. If `ℓ e < 0`, the interval is
empty, so both endpoint values vanish for every parameter `μ`. If `ℓ e = 0`, the interval
is a singleton and the second derivative within it is zero, so both endpoint values
vanish when `μ ≠ 0`.

Each eigenspace has dimension at most twice the number of edges. There are no negative
eigenvalues. For nonnegative lengths the zero modes are the functions constant on each
component. An isolated vertex carries no edge function.

See P. Kurasov, *Spectral Geometry of Graphs* (2024), Chapters 3–4 and Lemma 24.2.
-/

public section

noncomputable section

open Set TauCeti

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (O : DoubledQuiver.Orientation G)
  [Fintype O.carrier] (ℓ : O.carrier → ℝ) (μ : ℝ)

/-- When every edge `e` has positive length `ℓ e`, this describes solutions of the standard
Laplacian eigenvalue equation on the metric graph, including the zero solution.
The outgoing derivative at the head of a dart has the opposite sign to its coordinate
derivative. The vertex values witness agreement of all incident endpoints.

The formal extension to nonpositive lengths forces both endpoint values to vanish
for every `μ` if `ℓ e < 0`, and for `μ ≠ 0` if `ℓ e = 0`. -/
structure IsStandardEigenfunction (u : O.carrier → ℝ → ℝ) : Prop where
  contDiffOn : ∀ e, ContDiffOn ℝ 2 (u e) (Icc 0 (ℓ e))
  eigen : ∀ e, ∀ t ∈ Icc 0 (ℓ e),
    -derivWithin (derivWithin (u e) (Icc 0 (ℓ e))) (Icc 0 (ℓ e)) t = μ * u e t
  eq_zero : ∀ e, ∀ t ∉ Icc 0 (ℓ e), u e t = 0
  continuous_vertex : ∃ c : V → ℝ, ∀ e, u e 0 = c e.val.fst ∧ u e (ℓ e) = c e.val.snd
  kirchhoff : ∀ v,
    ∑ e : O.carrier with e.val.fst = v, derivWithin (u e) (Icc 0 (ℓ e)) 0 -
      ∑ e : O.carrier with e.val.snd = v, derivWithin (u e) (Icc 0 (ℓ e)) (ℓ e) = 0

namespace IsStandardEigenfunction

/-- The zero edge function solves the equation at every parameter. -/
@[simp]
theorem zero : G.IsStandardEigenfunction O ℓ μ 0 where
  contDiffOn _ := contDiffOn_const
  eigen := by simp
  eq_zero := by simp
  continuous_vertex := ⟨0, by simp⟩
  kirchhoff := by simp

variable {G O ℓ μ} {u w : O.carrier → ℝ → ℝ}

/-- The edge derivative is differentiable up to and including both endpoints. -/
theorem differentiableOn_derivWithin (hu : G.IsStandardEigenfunction O ℓ μ u)
    (e : O.carrier) :
    DifferentiableOn ℝ (derivWithin (u e) (Icc 0 (ℓ e))) (Icc 0 (ℓ e)) := by
  rcases lt_or_ge 0 (ℓ e) with h | h
  · exact ((hu.contDiffOn e).derivWithin (uniqueDiffOn_Icc h) (m := 1)
      (by norm_num)).differentiableOn one_ne_zero
  · exact (subsingleton_Icc_of_ge h).differentiableOn

private theorem derivWithin_add_edge (hu : G.IsStandardEigenfunction O ℓ μ u)
    (hw : G.IsStandardEigenfunction O ℓ μ w) (e : O.carrier) :
    derivWithin (u e + w e) (Icc 0 (ℓ e)) =
      derivWithin (u e) (Icc 0 (ℓ e)) + derivWithin (w e) (Icc 0 (ℓ e)) := by
  funext t
  by_cases ht : t ∈ Icc 0 (ℓ e)
  · exact derivWithin_add ((hu.contDiffOn e).differentiableOn (by norm_num) t ht)
      ((hw.contDiffOn e).differentiableOn (by norm_num) t ht)
  · rw [← isClosed_Icc.closure_eq] at ht
    simp [derivWithin_zero_of_notMem_closure ht]

/-- Solutions with the same spectral parameter are closed under addition. -/
theorem add (hu : G.IsStandardEigenfunction O ℓ μ u) (hw : G.IsStandardEigenfunction O ℓ μ w) :
    G.IsStandardEigenfunction O ℓ μ (u + w) where
  contDiffOn e := (hu.contDiffOn e).add (hw.contDiffOn e)
  eigen e t ht := by
    simp only [Pi.add_apply, hu.derivWithin_add_edge hw, derivWithin_add
      (hu.differentiableOn_derivWithin e t ht) (hw.differentiableOn_derivWithin e t ht),
      neg_add, hu.eigen e t ht, hw.eigen e t ht, mul_add]
  eq_zero e t ht := by simp [hu.eq_zero e t ht, hw.eq_zero e t ht]
  continuous_vertex := by
    obtain ⟨a, ha⟩ := hu.continuous_vertex
    obtain ⟨b, hb⟩ := hw.continuous_vertex
    exact ⟨a + b, fun e ↦ by simp [(ha e).1, (ha e).2, (hb e).1, (hb e).2]⟩
  kirchhoff v := by
    simp only [Pi.add_apply, hu.derivWithin_add_edge hw, Finset.sum_add_distrib]
    linear_combination hu.kirchhoff v + hw.kirchhoff v

/-- Solutions are closed under real scalar multiplication. -/
theorem smul (hu : G.IsStandardEigenfunction O ℓ μ u) (a : ℝ) :
    G.IsStandardEigenfunction O ℓ μ (a • u) where
  contDiffOn e := (hu.contDiffOn e).const_smul a
  eigen e t ht := by
    have hd : derivWithin (a • u e) (Icc 0 (ℓ e)) =
        a • derivWithin (u e) (Icc 0 (ℓ e)) := funext fun _ ↦ derivWithin_const_smul_field _ _
    simp only [Pi.smul_apply, hd, derivWithin_const_smul_field, smul_eq_mul, ← mul_neg,
      hu.eigen e t ht, mul_left_comm]
  eq_zero e t ht := by simp [hu.eq_zero e t ht]
  continuous_vertex := by
    obtain ⟨c, hc⟩ := hu.continuous_vertex
    exact ⟨a • c, fun e ↦ by simp [(hc e).1, (hc e).2]⟩
  kirchhoff v := by
    simp only [Pi.smul_apply, derivWithin_const_smul_field, ← Finset.smul_sum,
      ← smul_sub, hu.kirchhoff, smul_zero]

end IsStandardEigenfunction

/-- The real space of solutions of `IsStandardEigenfunction` at parameter `μ`.
For positive edge lengths this is the eigenspace of the standard Laplacian. -/
def standardEigenspace : Submodule ℝ (O.carrier → ℝ → ℝ) where
  carrier := {u | G.IsStandardEigenfunction O ℓ μ u}
  zero_mem' := IsStandardEigenfunction.zero G O ℓ μ
  add_mem' hu hw := IsStandardEigenfunction.add hu hw
  smul_mem' a _ hu := IsStandardEigenfunction.smul hu a

@[simp]
theorem mem_standardEigenspace_iff {u : O.carrier → ℝ → ℝ} :
    u ∈ G.standardEigenspace O ℓ μ ↔ G.IsStandardEigenfunction O ℓ μ u := Iff.rfl

/-- The dimension of `standardEigenspace` at `μ`. For positive edge lengths this is the
multiplicity of `μ` for the standard Laplacian. -/
def standardMultiplicity : ℕ := Module.finrank ℝ (G.standardEigenspace O ℓ μ)

/-- Multiplicity is the dimension of the corresponding real eigenspace. -/
theorem standardMultiplicity_def :
    G.standardMultiplicity O ℓ μ = Module.finrank ℝ (G.standardEigenspace O ℓ μ) := (rfl)

variable {G O ℓ μ} {u : O.carrier → ℝ → ℝ}

namespace IsStandardEigenfunction

/-- The derivative of the edge derivative is prescribed by the eigenvalue equation. -/
theorem hasDerivWithinAt_derivWithin (hu : G.IsStandardEigenfunction O ℓ μ u)
    (e : O.carrier) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e)) :
    HasDerivWithinAt (derivWithin (u e) (Icc 0 (ℓ e))) (-(μ * u e t)) (Icc 0 (ℓ e)) t := by
  rw [← hu.eigen e t ht, neg_neg]
  exact (hu.differentiableOn_derivWithin e t ht).hasDerivWithinAt

/-- The sum over all edges of the change in `u u'` from tail to head is zero. -/
theorem sum_boundary_eq_zero (hu : G.IsStandardEigenfunction O ℓ μ u) :
    ∑ e : O.carrier, (u e (ℓ e) * derivWithin (u e) (Icc 0 (ℓ e)) (ℓ e) -
      u e 0 * derivWithin (u e) (Icc 0 (ℓ e)) 0) = 0 := by
  let S := Finset.univ.image (fun e : O.carrier ↦ e.val.fst) ∪
    Finset.univ.image (fun e : O.carrier ↦ e.val.snd)
  obtain ⟨c, hc⟩ := hu.continuous_vertex
  have h (f : O.carrier → V) (hf : ∀ e, f e ∈ S) (g : O.carrier → ℝ) :
      ∑ e, c (f e) * g e = ∑ v ∈ S, c v * ∑ e with f e = v, g e := by
    simpa only [mul_comm] using
      (sum_sum_filter_mul_eq_sum_mul_comp (s := Finset.univ) (g := f) (fun e _ ↦ hf e) g c).symm
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  simp only [fun e ↦ (hc e).1, fun e ↦ (hc e).2]
  have hfst (e : O.carrier) : e.val.fst ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have hsnd (e : O.carrier) : e.val.snd ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  rw [h _ hsnd, h _ hfst]
  exact Finset.sum_congr rfl fun v _ ↦ congrArg (c v * ·) (sub_eq_zero.mp (hu.kirchhoff v)).symm

private theorem hasDerivWithinAt_boundary (hu : G.IsStandardEigenfunction O ℓ μ u)
    (e : O.carrier) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e)) :
    HasDerivWithinAt (fun s ↦ u e s * derivWithin (u e) (Icc 0 (ℓ e)) s)
      (derivWithin (u e) (Icc 0 (ℓ e)) t ^ 2 - μ * u e t ^ 2) (Icc 0 (ℓ e)) t := by
  have hd := ((hu.contDiffOn e).differentiableOn (by norm_num) t ht).hasDerivWithinAt
  convert hd.mul (hu.hasDerivWithinAt_derivWithin e ht) using 1
  ring

/-- At a nonpositive spectral parameter, the derivative vanishes on each edge interval. -/
theorem derivWithin_eq_zero_of_nonpos (hu : G.IsStandardEigenfunction O ℓ μ u)
    (hμ : μ ≤ 0) (e : O.carrier) {t : ℝ} (ht : t ∈ Icc 0 (ℓ e)) :
    derivWithin (u e) (Icc 0 (ℓ e)) t = 0 := by
  -- On each edge, u u' is nondecreasing, and its total increase over all edges is zero.
  let b (d : O.carrier) (s : ℝ) := u d s * derivWithin (u d) (Icc 0 (ℓ d)) s
  have mono (d : O.carrier) : MonotoneOn (b d) (Icc 0 (ℓ d)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx ↦ (hu.hasDerivWithinAt_boundary d hx).continuousWithinAt)
      (f' := fun s ↦ derivWithin (u d) (Icc 0 (ℓ d)) s ^ 2 - μ * u d s ^ 2)
      (fun x hx ↦ (hu.hasDerivWithinAt_boundary d (interior_subset hx)).mono interior_subset)
      (fun x _ ↦ sub_nonneg.mpr ?_)
    exact (mul_nonpos_of_nonpos_of_nonneg hμ (sq_nonneg _)).trans (sq_nonneg _)
  have hnonneg (d : O.carrier) (_ : d ∈ Finset.univ) : 0 ≤ b d (ℓ d) - b d 0 := by
    by_cases h : 0 ≤ ℓ d
    · exact sub_nonneg.mpr (mono d (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h)
    · simp [b, hu.eq_zero d 0 (by simp [h]), hu.eq_zero d (ℓ d) (by simp [h])]
  have he := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hu.sum_boundary_eq_zero e
    (Finset.mem_univ e)
  have he₀ : 0 ≤ ℓ e := ht.1.trans ht.2
  have hc : EqOn (b e) (Function.const ℝ (b e 0)) (Icc 0 (ℓ e)) := by
    intro x hx
    exact le_antisymm ((mono e hx (right_mem_Icc.mpr he₀) hx.2).trans
      (sub_eq_zero.mp he).le) (mono e (left_mem_Icc.mpr he₀) hx hx.1)
  by_cases h : UniqueDiffWithinAt ℝ (Icc 0 (ℓ e)) t
  · have hz := (hu.hasDerivWithinAt_boundary e ht).derivWithin h
    rw [derivWithin_congr hc (hc ht), derivWithin_const, Pi.zero_apply] at hz
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hμ (sq_nonneg (u e t))]
  · exact derivWithin_zero_of_not_uniqueDiffWithinAt h

/-- A negative parameter admits only the zero solution. -/
theorem eq_zero_of_neg (hu : G.IsStandardEigenfunction O ℓ μ u)
    (hμ : μ < 0) : u = 0 := by
  funext e t
  by_cases ht : t ∈ Icc 0 (ℓ e)
  · have hd : EqOn (derivWithin (u e) (Icc 0 (ℓ e))) 0 (Icc 0 (ℓ e)) :=
      fun _ hx ↦ hu.derivWithin_eq_zero_of_nonpos hμ.le e hx
    have h := hu.eigen e t ht
    rw [derivWithin_congr hd (hd ht), derivWithin_zero, Pi.zero_apply, neg_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hμ.ne
  · exact hu.eq_zero e t ht

/-- Each edge conserves the quantity `(u')² + μ u²` along its interval. -/
theorem energy_eq (hu : G.IsStandardEigenfunction O ℓ μ u) (e : O.carrier)
    {t : ℝ} (ht : t ∈ Icc 0 (ℓ e)) :
    derivWithin (u e) (Icc 0 (ℓ e)) t ^ 2 + μ * u e t ^ 2 =
      derivWithin (u e) (Icc 0 (ℓ e)) 0 ^ 2 + μ * u e 0 ^ 2 := by
  let E (s : ℝ) := derivWithin (u e) (Icc 0 (ℓ e)) s ^ 2 + μ * u e s ^ 2
  have hE (s : ℝ) (hs : s ∈ Icc 0 (ℓ e)) : HasDerivWithinAt E 0 (Icc 0 (ℓ e)) s := by
    have h := ((hu.contDiffOn e).differentiableOn (by norm_num) s hs).hasDerivWithinAt
    convert ((hu.hasDerivWithinAt_derivWithin e hs).pow 2).add ((h.pow 2).const_mul μ) using 1
    ring
  exact isPreconnected_Icc.eq_of_hasDerivWithinAt_zero hE ht (left_mem_Icc.mpr (ht.1.trans ht.2))

/-- On an edge with zero initial value and derivative, the solution vanishes. -/
theorem eq_zero_of_initial_eq_zero (hu : G.IsStandardEigenfunction O ℓ μ u)
    (e : O.carrier) (h₀ : u e 0 = 0)
    (h₁ : derivWithin (u e) (Icc 0 (ℓ e)) 0 = 0) : u e = 0 := by
  funext t
  by_cases ht : t ∈ Icc 0 (ℓ e)
  · simpa [h₁] using norm_position_le_mul_exp_of_second_order (C := ‖μ‖)
      (fun s hs ↦ ((hu.contDiffOn e).differentiableOn (by norm_num) s hs).hasDerivWithinAt)
      (fun _ hs ↦ hu.hasDerivWithinAt_derivWithin e hs) (by simp [norm_mul]) h₀ ht
  · exact hu.eq_zero e t ht

end IsStandardEigenfunction

/-- At a negative parameter the eigenspace is trivial. -/
theorem standardEigenspace_eq_bot_of_neg (hμ : μ < 0) :
    G.standardEigenspace O ℓ μ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  exact fun _ hu ↦ ((mem_standardEigenspace_iff ..).mp hu).eq_zero_of_neg hμ

/-- Negative parameters have multiplicity zero. -/
theorem standardMultiplicity_eq_zero_of_neg (hμ : μ < 0) :
    G.standardMultiplicity O ℓ μ = 0 := by
  rw [standardMultiplicity_def, standardEigenspace_eq_bot_of_neg hμ, finrank_bot]

namespace standardEigenspace

variable (G O ℓ μ)

/-- Initial value and initial derivative on each oriented edge. -/
def initialData : G.standardEigenspace O ℓ μ →ₗ[ℝ] O.carrier → ℝ × ℝ where
  toFun u e := (u.val e 0, derivWithin (u.val e) (Icc 0 (ℓ e)) 0)
  map_add' u w := by
    have hu := (mem_standardEigenspace_iff ..).mp u.property
    have hw := (mem_standardEigenspace_iff ..).mp w.property
    funext e
    simp [hu.derivWithin_add_edge hw]
  map_smul' a u := by
    funext e
    simp [derivWithin_const_smul_field]

@[simp]
theorem initialData_apply (u : G.standardEigenspace O ℓ μ) (e : O.carrier) :
    initialData G O ℓ μ u e = (u.val e 0, derivWithin (u.val e) (Icc 0 (ℓ e)) 0) := (rfl)

/-- The initial data on the edges determine a standard eigenfunction uniquely. -/
theorem initialData_injective :
    Function.Injective (initialData G O ℓ μ) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu ↦ ?_
  apply Subtype.ext
  funext e
  have he := congrFun hu e
  rw [initialData_apply] at he
  exact ((mem_standardEigenspace_iff ..).mp u.property).eq_zero_of_initial_eq_zero e
    (congrArg Prod.fst he) (congrArg Prod.snd he)

end standardEigenspace

/-- Every standard eigenspace on a finite collection of edges is finite dimensional. -/
instance : FiniteDimensional ℝ (G.standardEigenspace O ℓ μ) :=
  FiniteDimensional.of_injective _ (standardEigenspace.initialData_injective G O ℓ μ)

variable (G O ℓ μ)

/-- The multiplicity of any eigenvalue is bounded by twice the edge count. -/
theorem standardMultiplicity_le [Fintype G.edgeSet] :
    G.standardMultiplicity O ℓ μ ≤ 2 * G.edgeFinset.card := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (standardEigenspace.initialData_injective G O ℓ μ)
  simpa [standardMultiplicity_def, Module.finrank_pi_fintype, Module.finrank_prod,
    O.card_carrier, mul_comm] using h

/-! ### Zero modes -/

variable {G O ℓ}

namespace standardEigenspace

section

omit [DecidableEq V] [Fintype O.carrier]
variable (G O ℓ)

/-- Extend a function on nontrivial components constantly along their edges, setting
the edge functions to zero outside their respective intervals. -/
def componentExtension :
    ({C : G.ConnectedComponent // C.supp.Nontrivial} → ℝ) →ₗ[ℝ] O.carrier → ℝ → ℝ where
  toFun c e := (Icc 0 (ℓ e)).indicator (fun _ ↦ c e.val.nontrivialComponent)
  map_add' c d := by
    funext e
    exact Set.indicator_add _ (fun _ ↦ c e.val.nontrivialComponent)
      (fun _ ↦ d e.val.nontrivialComponent)
  map_smul' a c := by
    funext e
    exact Set.indicator_const_smul _ a (fun _ ↦ c e.val.nontrivialComponent)

@[simp]
theorem componentExtension_apply (c : {C : G.ConnectedComponent // C.supp.Nontrivial} → ℝ)
    (e : O.carrier) (t : ℝ) :
    componentExtension G O ℓ c e t =
      (Icc 0 (ℓ e)).indicator (fun _ ↦ c e.val.nontrivialComponent) t := (rfl)

variable {G O ℓ}

/-- For nonnegative lengths, the constant extension to the edges determines the function
on nontrivial components uniquely. -/
theorem componentExtension_injective (hℓ : ∀ e, 0 ≤ ℓ e) :
    Function.Injective (componentExtension G O ℓ) := by
  intro c d h
  funext C
  obtain ⟨e, rfl⟩ := O.nontrivialComponent_surjective C
  simpa [hℓ] using congrFun (congrFun h e) 0

end

/-- Componentwise constants satisfy the vertex conditions and belong to the eigenspace
at parameter zero. -/
theorem componentExtension_mem (hℓ : ∀ e, 0 ≤ ℓ e)
    (c : {C : G.ConnectedComponent // C.supp.Nontrivial} → ℝ) :
    componentExtension G O ℓ c ∈ G.standardEigenspace O ℓ 0 := by
  have hc (e : O.carrier) : EqOn (componentExtension G O ℓ c e)
      (fun _ ↦ c e.val.nontrivialComponent) (Icc 0 (ℓ e)) := by
    intro t ht
    rw [componentExtension_apply, indicator_of_mem ht]
  have hd (e : O.carrier) :
      EqOn (derivWithin (componentExtension G O ℓ c e) (Icc 0 (ℓ e))) 0 (Icc 0 (ℓ e)) := by
    intro t ht
    simp [derivWithin_congr (hc e) (hc e ht)]
  rw [mem_standardEigenspace_iff]
  refine ⟨fun e ↦ contDiffOn_const.congr (hc e), ?_, ?_, ?_, ?_⟩
  · intro e t ht
    simp [derivWithin_congr (hd e) (hd e ht)]
  · intro e t ht
    rw [componentExtension_apply, indicator_of_notMem ht]
  · let f := Function.extend Subtype.val c 0
    refine ⟨fun x ↦ f (G.connectedComponentMk x), fun e ↦ ?_⟩
    have hf : f (G.connectedComponentMk e.val.fst) = c e.val.nontrivialComponent := by
      simpa only [Dart.nontrivialComponent_val] using
        Subtype.val_injective.extend_apply c 0 e.val.nontrivialComponent
    dsimp only
    rw [← ConnectedComponent.connectedComponentMk_eq_of_adj e.val.adj, hf]
    exact ⟨hc e (left_mem_Icc.mpr (hℓ e)), hc e (right_mem_Icc.mpr (hℓ e))⟩
  · intro v
    simp [fun e ↦ hd e (left_mem_Icc.mpr (hℓ e)), fun e ↦ hd e (right_mem_Icc.mpr (hℓ e))]

/-- Zero modes are precisely the componentwise constant edge functions. -/
theorem range_componentExtension (hℓ : ∀ e, 0 ≤ ℓ e) :
    LinearMap.range (componentExtension G O ℓ) = G.standardEigenspace O ℓ 0 := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact componentExtension_mem hℓ c
  intro u hu
  rw [mem_standardEigenspace_iff] at hu
  obtain ⟨f, hf⟩ := hu.continuous_vertex
  have hc (e : O.carrier) (t : ℝ) (ht : t ∈ Icc 0 (ℓ e)) : u e t = f e.val.fst :=
    (constant_of_derivWithin_zero ((hu.contDiffOn e).differentiableOn (by norm_num))
      (fun _ hs ↦ hu.derivWithin_eq_zero_of_nonpos le_rfl e (Ico_subset_Icc_self hs))
      t ht).trans (hf e).1
  have he (e : O.carrier) : f e.val.fst = f e.val.snd :=
    (hc e _ (right_mem_Icc.mpr (hℓ e))).symm.trans (hf e).2
  have ha : ∀ ⦃x y⦄, G.Adj x y → f x = f y := by
    intro x y h
    let d : G.Dart := ⟨(x, y), h⟩
    by_cases hd : d ∈ O
    · exact he ⟨d, hd⟩
    · exact (he ⟨d.symm, (O.symm_mem_iff_notMem d).mpr hd⟩).symm
  refine ⟨fun C ↦ (ConnectedComponent.funEquiv G ℝ).symm ⟨f, ha⟩ C.val, ?_⟩
  funext e t
  rw [componentExtension_apply]
  by_cases ht : t ∈ Icc 0 (ℓ e)
  · rw [indicator_of_mem ht, Dart.nontrivialComponent_val,
      ConnectedComponent.funEquiv_symm_apply_mk, hc e t ht]
  · rw [indicator_of_notMem ht, hu.eq_zero e t ht]

end standardEigenspace

/-- Zero has one independent eigenfunction per component containing an edge. -/
theorem standardMultiplicity_zero (hℓ : ∀ e, 0 ≤ ℓ e) :
    G.standardMultiplicity O ℓ 0 = Nat.card {C : G.ConnectedComponent // C.supp.Nontrivial} := by
  rw [standardMultiplicity_def, ← standardEigenspace.range_componentExtension hℓ,
    LinearMap.finrank_range_of_inj (standardEigenspace.componentExtension_injective hℓ),
    Module.finrank_fun_eq_nat_card]

/-- Without isolated vertices the multiplicity of zero is the number of components. -/
theorem standardMultiplicity_zero_of_degree_pos [G.LocallyFinite] [Fintype G.ConnectedComponent]
    (hℓ : ∀ e, 0 ≤ ℓ e) (hdeg : ∀ v, 0 < G.degree v) :
    G.standardMultiplicity O ℓ 0 = Fintype.card G.ConnectedComponent := by
  rw [standardMultiplicity_zero hℓ, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.subtypeUnivEquiv fun C ↦ ?_
  obtain ⟨x, rfl⟩ := C.exists_rep
  exact nontrivial_supp_connectedComponentMk_iff.mpr (G.degree_pos_iff_mem_support x |>.mp (hdeg x))

end SimpleGraph
