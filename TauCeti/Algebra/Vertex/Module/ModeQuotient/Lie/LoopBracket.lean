/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.Module.ModeQuotient.Basic
import Mathlib.RingTheory.Binomial
import TauCeti.RingTheory.Binomial
import TauCeti.Algebra.BigOperators.Finprod

/-!
# The finite Borcherds bracket on the mode space

The mode bracket is

[a_m, b_k] = Σ_{i ≥ 0} binom(m, i) (a_(i) b)_(m+k-i).

Each sum is finite by truncation of the state fields. This file constructs the
bilinear bracket on the raw mode space ℤ →₀ V and its generator formula.
`ModeQuotient.Lie.Bracket` proves descent through the derivative relation.

## References

* Fedor K. Popov, Lean_VOA, revision faedf8eb9e3fe275d3ac09e645aac694e496e965;
  Leonardo Rastelli supplied the informal mathematical development.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, §4.1.
* R. Borcherds, *Vertex algebras, Kac–Moody algebras, and the Monster* (1986).
-/

public section
noncomputable section

open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]

private def level (A : FormalVertexAxioms 𝕜 V) (m : ℤ) (i : ℕ) :
    V →ₗ[𝕜] (ℤ →₀ V) →ₗ[𝕜] (ℤ →₀ V) where
  toFun a := (Ring.choose (R := ℤ) m i : 𝕜) •
    ((Finsupp.lmapDomain V 𝕜 (· + (m - i))).comp
      (Finsupp.mapRange.linearMap ((A.field a)[[(i : ℤ)]])))
  map_add' a b := by
    have h : (Finsupp.mapRange.linearMap (((A.field (a + b)))[[(i : ℤ)]]) :
        (ℤ →₀ V) →ₗ[𝕜] (ℤ →₀ V)) =
        Finsupp.mapRange.linearMap ((A.field a)[[(i : ℤ)]]) +
          Finsupp.mapRange.linearMap ((A.field b)[[(i : ℤ)]]) := by
      apply LinearMap.ext
      intro g
      apply Finsupp.ext
      intro k
      simp [Finsupp.mapRange_apply]
    rw [h, LinearMap.comp_add, smul_add]
  map_smul' c a := by
    have h : (Finsupp.mapRange.linearMap (((A.field (c • a)))[[(i : ℤ)]]) :
        (ℤ →₀ V) →ₗ[𝕜] (ℤ →₀ V)) =
        c • Finsupp.mapRange.linearMap ((A.field a)[[(i : ℤ)]]) := by
      apply LinearMap.ext
      intro g
      apply Finsupp.ext
      intro k
      simp [Finsupp.mapRange_apply]
    rw [h, LinearMap.comp_smul, RingHom.id_apply, smul_comm]

private theorem level_single (A : FormalVertexAxioms 𝕜 V)
    (m : ℤ) (i : ℕ) (a : V) (k : ℤ) (b : V) :
    level A m i a (Finsupp.single k b) =
      (Ring.choose (R := ℤ) m i : 𝕜) • Finsupp.single (m + k - i) (((A.field a)[[(i : ℤ)]]) b) := by
  simp only [level, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  congr 2
  ring

private theorem level_support_finite (A : FormalVertexAxioms 𝕜 V)
    (m : ℤ) (a : V) (g : ℤ →₀ V) :
    (Function.support fun i : ℕ ↦ level A m i a g).Finite := by
  classical
  induction g using Finsupp.induction_linear with
  | zero =>
    refine Set.finite_empty.subset ?_
    intro i hi
    exact hi (map_zero _)
  | add g h hg hh =>
    exact (hg.union hh).subset (by
      simpa only [map_add] using
        Function.support_add (fun i ↦ level A m i a g) (fun i ↦ level A m i a h))
  | single k b =>
    obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
    refine (Set.finite_Iio N).subset (Function.support_subset_iff'.mpr ?_)
    intro i hi
    rw [Set.mem_Iio, not_lt] at hi
    rw [level_single, hN i (by exact_mod_cast hi), Finsupp.single_zero, smul_zero]

private def bracketLeftValue (A : FormalVertexAxioms 𝕜 V)
    (m : ℤ) (a : V) (g : ℤ →₀ V) : ℤ →₀ V :=
  ∑ᶠ i : ℕ, level A m i a g

private theorem bracketLeftValue_add_right (A : FormalVertexAxioms 𝕜 V)
    (m : ℤ) (a : V) (g h : ℤ →₀ V) :
    bracketLeftValue A m a (g + h) =
      bracketLeftValue A m a g + bracketLeftValue A m a h := by
  unfold bracketLeftValue
  rw [← finsum_add_distrib (level_support_finite A m a g) (level_support_finite A m a h)]
  exact finsum_congr fun i ↦ by rw [map_add]

private theorem bracketLeftValue_smul_right (A : FormalVertexAxioms 𝕜 V)
    (m : ℤ) (a : V) (c : 𝕜) (g : ℤ →₀ V) :
    bracketLeftValue A m a (c • g) = c • bracketLeftValue A m a g := by
  unfold bracketLeftValue
  rw [finsum_congr fun i ↦ by rw [map_smul],
    ← smul_finsum' c (level_support_finite A m a g)]

private theorem bracketLeftValue_add_left (A : FormalVertexAxioms 𝕜 V)
    (m : ℤ) (a b : V) (g : ℤ →₀ V) :
    bracketLeftValue A m (a + b) g =
      bracketLeftValue A m a g + bracketLeftValue A m b g := by
  unfold bracketLeftValue
  rw [← finsum_add_distrib (level_support_finite A m a g) (level_support_finite A m b g)]
  exact finsum_congr fun i ↦ by rw [map_add, LinearMap.add_apply]

private theorem bracketLeftValue_smul_left (A : FormalVertexAxioms 𝕜 V)
    (m : ℤ) (c : 𝕜) (a : V) (g : ℤ →₀ V) :
    bracketLeftValue A m (c • a) g = c • bracketLeftValue A m a g := by
  unfold bracketLeftValue
  rw [finsum_congr fun i ↦ by rw [map_smul, LinearMap.smul_apply],
    ← smul_finsum' c (level_support_finite A m a g)]

private def bracketLeft (A : FormalVertexAxioms 𝕜 V) (m : ℤ) :
    V →ₗ[𝕜] (ℤ →₀ V) →ₗ[𝕜] (ℤ →₀ V) :=
  LinearMap.mk₂ 𝕜 (bracketLeftValue A m) (bracketLeftValue_add_left A m)
    (bracketLeftValue_smul_left A m) (bracketLeftValue_add_right A m)
    (fun c a g ↦ bracketLeftValue_smul_right A m a c g)

@[simp]
private theorem bracketLeft_apply (A : FormalVertexAxioms 𝕜 V)
    (m : ℤ) (a : V) (g : ℤ →₀ V) :
    bracketLeft A m a g = ∑ᶠ i : ℕ, level A m i a g := (rfl)

/-- The finite Borcherds bracket on the canonical mode space, before derivative descent. -/
def rawBracket (A : FormalVertexAxioms 𝕜 V) :
    (ℤ →₀ V) →ₗ[𝕜] (ℤ →₀ V) →ₗ[𝕜] (ℤ →₀ V) :=
  Finsupp.lsum 𝕜 (bracketLeft A)

/-- On two modes, the bracket is the finite OPE sum with generalized binomial coefficients. -/
theorem rawBracket_single_intCast (A : FormalVertexAxioms 𝕜 V) (m k : ℤ) (a b : V) :
    rawBracket A (Finsupp.single m a) (Finsupp.single k b) =
      ∑ᶠ i : ℕ, (Ring.choose (R := ℤ) m i : 𝕜) •
        Finsupp.single (m + k - i) (((A.field a)[[(i : ℤ)]]) b) := by
  rw [rawBracket, Finsupp.lsum_single, bracketLeft_apply]
  exact finsum_congr fun i ↦ level_single A m i a k b

/-- Any actual state cutoff converts the bracket to an ordinary finite sum. -/
theorem rawBracket_single_eq_sum_intCast (A : FormalVertexAxioms 𝕜 V) (m k : ℤ) (a b : V)
    {N : ℕ} (hN : ∀ i : ℕ, N ≤ i → ((A.field a)[[(i : ℤ)]]) b = 0) :
    rawBracket A (Finsupp.single m a) (Finsupp.single k b) =
      ∑ i ∈ Finset.range N, (Ring.choose (R := ℤ) m i : 𝕜) •
        Finsupp.single (m + k - i) (((A.field a)[[(i : ℤ)]]) b) := by
  rw [rawBracket_single_intCast]
  exact TauCeti.finsum_eq_sum_range_of_forall_eq_zero fun i hi ↦ by
    simp only [hN i hi, Finsupp.single_zero, smul_zero]

/-- On two modes, integer binomial coefficients act by the canonical integer action. -/
theorem rawBracket_single_zsmul (A : FormalVertexAxioms 𝕜 V) (m k : ℤ) (a b : V) :
    rawBracket A (Finsupp.single m a) (Finsupp.single k b) =
      ∑ᶠ i : ℕ, Ring.choose (R := ℤ) m i •
        Finsupp.single (m + k - i) (((A.field a)[[(i : ℤ)]]) b) := by
  rw [rawBracket_single_intCast]
  exact finsum_congr fun i ↦ Int.cast_smul_eq_zsmul 𝕜 _ _

variable [BinomialRing 𝕜]

/-- Integer coefficients agree with generalized binomial coefficients in a binomial ring. -/
theorem rawBracket_single (A : FormalVertexAxioms 𝕜 V) (m k : ℤ) (a b : V) :
    rawBracket A (Finsupp.single m a) (Finsupp.single k b) =
      ∑ᶠ i : ℕ, Ring.choose (m : 𝕜) i •
        Finsupp.single (m + k - i) (((A.field a)[[(i : ℤ)]]) b) := by
  simpa only [TauCeti.Ring.choose_intCast] using rawBracket_single_intCast A m k a b

/-- Any actual state cutoff converts the bracket to the existing binomial finite sum. -/
theorem rawBracket_single_eq_sum (A : FormalVertexAxioms 𝕜 V) (m k : ℤ) (a b : V)
    {N : ℕ} (hN : ∀ i : ℕ, N ≤ i → ((A.field a)[[(i : ℤ)]]) b = 0) :
    rawBracket A (Finsupp.single m a) (Finsupp.single k b) =
      ∑ i ∈ Finset.range N, Ring.choose (m : 𝕜) i •
        Finsupp.single (m + k - i) (((A.field a)[[(i : ℤ)]]) b) := by
  simpa only [TauCeti.Ring.choose_intCast] using rawBracket_single_eq_sum_intCast A m k a b hN

end TauCeti.FormalVertexAxioms.ModeQuotient
