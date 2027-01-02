/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Fin

/-!
# Balancing at a tropical face

At a codimension-one face, take one normal per adjacent cell and restrict each cell's
coefficient to the face. The coefficient space can for instance be a space of superforms.
Balancing tests the normals against linear functions constant along the face. Equivalently,
every scalar observation of the coefficients makes the weighted normal sum tangent to the face.
-/

public section

namespace TauCeti.Tropical

variable {K V E ι : Type*}

section

variable [CommSemiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid E] [Module K E]

/-- The local balancing condition with face tangent space `W`, normal representatives `n`
and restricted coefficients `a`. The index set `s` lists the incident cells. -/
def IsBalancedAt (W : Submodule K V) (s : Finset ι) (n : ι → V) (a : ι → E) : Prop :=
  ∀ φ : Module.Dual K V, φ ∈ W.dualAnnihilator → ∑ i ∈ s, φ (n i) • a i = 0

end

/-- Changing lifts of the normal classes modulo the tangent space preserves balancing. -/
theorem isBalancedAt_congr_normal [CommSemiring K] [AddCommGroup V] [Module K V]
    [AddCommMonoid E] [Module K E] {W : Submodule K V} {s : Finset ι} {n n' : ι → V}
    (a : ι → E) (h : ∀ i ∈ s, n i - n' i ∈ W) :
    IsBalancedAt W s n a ↔ IsBalancedAt W s n' a := by
  unfold IsBalancedAt
  refine forall_congr' fun φ ↦ forall_congr' fun hφ ↦ ?_
  refine iff_of_eq (congrArg (· = (0 : E)) (Finset.sum_congr rfl fun i hi ↦ ?_))
  have he := (Submodule.mem_dualAnnihilator φ).mp hφ _ (h i hi)
  have heq : φ (n i) = φ (n' i) := by
    calc
      _ = φ (n i - n' i + n' i) := by rw [sub_add_cancel]
      _ = _ := by rw [map_add, he, zero_add]
  rw [heq]

section

variable [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E]

/-- Scalar weights balance precisely when the weighted sum of normals is tangent. -/
theorem isBalancedAt_iff_sum_mem (W : Subspace K V) (s : Finset ι) (n : ι → V) (a : ι → K) :
    IsBalancedAt W s n a ↔ ∑ i ∈ s, a i • n i ∈ W := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  simp only [IsBalancedAt, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- For vector coefficients it suffices to check tangency after every scalar projection.
No finite-dimensionality assumption on either space is needed. -/
theorem isBalancedAt_iff_forall_sum_mem (W : Subspace K V) (s : Finset ι)
    (n : ι → V) (a : ι → E) :
    IsBalancedAt W s n a ↔ ∀ ψ : Module.Dual K E, ∑ i ∈ s, ψ (a i) • n i ∈ W := by
  simp_rw [← isBalancedAt_iff_sum_mem]
  constructor
  · intro h ψ φ hφ
    simpa only [map_sum, map_smul, map_zero] using congrArg ψ (h φ hφ)
  · intro h φ hφ
    rw [← Module.forall_dual_apply_eq_zero_iff K]
    intro ψ
    simpa only [map_sum, map_smul] using h ψ φ hφ

end

/-- The tropical line with diagonal normal scaled by `d`. For the primitive diagonal
(`d = 1`) all weights must agree. Setting `d = 0` omits the diagonal contribution. -/
theorem isBalancedAt_tropicalLine_iff [CommRing K] (d a b c : K) :
    IsBalancedAt (⊥ : Submodule K (K × K)) Finset.univ
      ![(-1, 0), (0, -1), (d, d)] ![a, b, c] ↔ a = c * d ∧ b = c * d := by
  have h (n : Fin 3 → K × K) (w : Fin 3 → K) :
      IsBalancedAt (⊥ : Submodule K (K × K)) Finset.univ n w ↔ ∑ i, w i • n i = 0 := by
    rw [← Module.forall_dual_apply_eq_zero_iff K]
    simp [IsBalancedAt, mul_comm]
  rw [h]
  simp [Fin.sum_univ_succ, Prod.mk_add_mk, Prod.ext_iff, neg_add_eq_zero]

end TauCeti.Tropical
