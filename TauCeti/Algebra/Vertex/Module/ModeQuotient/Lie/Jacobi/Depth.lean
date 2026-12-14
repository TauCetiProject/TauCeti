/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Lie.Commutator
public import TauCeti.RingTheory.Binomial.Convolution
import TauCeti.Algebra.BigOperators.Finprod

/-!
# The Leibniz identity at a fixed total depth

Grouping the vector commutator sum by total OPE depth gives the Leibniz
identity on one antidiagonal. Binomial convolution supplies the coefficients.

Popov formalized the source; Leonardo Rastelli supplied its informal mathematics.
-/

public section
noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The local ℚ≥0-action on the coefficient ring, inherited through ℚ. -/
local instance jacobiDepthModuleNNRat : Module ℚ≥0 𝕜 :=
  Module.compHom 𝕜 (algebraMap ℚ≥0 ℚ)

private theorem generator_commutator_depth (A : FormalVertexAxioms 𝕜 V)
    (a b c : V) (i j s : ℕ) (d : ℤ) (hij : i + j = s) :
    generator A (((A.field a)[[(i : ℤ)]]) (((A.field b)[[(j : ℤ)]]) c)) d -
      generator A (((A.field b)[[(j : ℤ)]]) (((A.field a)[[(i : ℤ)]]) c)) d =
        ∑ t ∈ Finset.range (s + 1), Ring.choose (i : 𝕜) t •
          generator A (((A.field (((A.field a)[[(t : ℤ)]]) b))[[s - (t : ℤ)]]) c) d := by
  obtain ⟨P, hP⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  have hN : ∀ t : ℕ, max P (s + 1) ≤ t → ((A.field a)[[(t : ℤ)]]) b = 0 :=
    fun t ht ↦ hP t (by exact_mod_cast le_trans (le_max_left P (s + 1)) ht)
  rw [generator_commutator A a b c i j d hN]
  have hs : (i : ℤ) + (j : ℤ) = s := by exact_mod_cast hij
  simp only [hs, Int.cast_natCast]
  symm
  apply Finset.sum_subset (Finset.range_mono (le_max_right P (s + 1)))
  intro t _ ht
  have hit : i < t := by
    have hst : s + 1 ≤ t := by simpa only [Finset.mem_range, not_lt] using ht
    omega
  rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hit, Nat.cast_zero, zero_smul]

/-- Every total OPE-depth slice satisfies the mode Jacobi identity, at a common mode degree. -/
theorem generator_leibniz_depth (A : FormalVertexAxioms 𝕜 V)
    (a b c : V) (m k l : ℤ) (s : ℕ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s,
      (Ring.choose (m : 𝕜) ij.1 * Ring.choose (k : 𝕜) ij.2) •
      generator A (((A.field a)[[(ij.1 : ℤ)]]) (((A.field b)[[(ij.2 : ℤ)]]) c))
        (m + k + l - s)) =
      (∑ tp ∈ Finset.HasAntidiagonal.antidiagonal s,
        (Ring.choose (m : 𝕜) tp.1 * Ring.choose ((m + k - tp.1 : ℤ) : 𝕜) tp.2) •
          generator A (((A.field (((A.field a)[[(tp.1 : ℤ)]]) b))[[tp.2]]) c)
            (m + k + l - s)) +
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s,
        (Ring.choose (m : 𝕜) ij.1 * Ring.choose (k : 𝕜) ij.2) •
        generator A (((A.field b)[[(ij.2 : ℤ)]]) (((A.field a)[[(ij.1 : ℤ)]]) c))
          (m + k + l - s) := by
  classical
  rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib]
  let G : ℕ → ModeQuotient A := fun t ↦
    generator A (((A.field (((A.field a)[[(t : ℤ)]]) b))[[s - (t : ℤ)]]) c)
      (m + k + l - s)
  have hc (ij : ℕ × ℕ) (hij : ij ∈ Finset.HasAntidiagonal.antidiagonal s) :
      (Ring.choose (m : 𝕜) ij.1 * Ring.choose (k : 𝕜) ij.2) •
        generator A (((A.field a)[[(ij.1 : ℤ)]]) (((A.field b)[[(ij.2 : ℤ)]]) c))
          (m + k + l - s) -
      (Ring.choose (m : 𝕜) ij.1 * Ring.choose (k : 𝕜) ij.2) •
        generator A (((A.field b)[[(ij.2 : ℤ)]]) (((A.field a)[[(ij.1 : ℤ)]]) c))
          (m + k + l - s) =
        ∑ t ∈ Finset.range (s + 1),
          (Ring.choose (m : 𝕜) ij.1 * Ring.choose (k : 𝕜) ij.2 *
            Ring.choose (ij.1 : 𝕜) t) • G t := by
    rw [← smul_sub, generator_commutator_depth A a b c ij.1 ij.2 s
      (m + k + l - s) (Finset.HasAntidiagonal.mem_antidiagonal.mp hij), Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_smul]
  rw [Finset.sum_congr rfl hc, Finset.sum_comm]
  conv_rhs =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun t p : ℕ ↦
        (Ring.choose (m : 𝕜) t * Ring.choose ((m + k - t : ℤ) : 𝕜) p) •
          generator A (((A.field (((A.field a)[[(t : ℤ)]]) b))[[(p : ℤ)]]) c)
            (m + k + l - s)) s]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  -- Normalize the integer upper argument after specializing the generic scalar identity.
  have hcoeff : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s,
      Ring.choose (m : 𝕜) ij.1 * Ring.choose (k : 𝕜) ij.2 * Ring.choose (ij.1 : 𝕜) t) =
      Ring.choose (m : 𝕜) t * Ring.choose ((m + k - t : ℤ) : 𝕜) (s - t) := by
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast] using
      TauCeti.Ring.sum_antidiagonal_choose_mul_choose_mul_choose (m : 𝕜) (k : 𝕜) s t
        (by have := Finset.mem_range.mp ht; omega)
  rw [← Finset.sum_smul, hcoeff]
  congr 1
  dsimp only [G]
  rw [Nat.cast_sub (by have := Finset.mem_range.mp ht; omega)]

end TauCeti.FormalVertexAxioms.ModeQuotient
