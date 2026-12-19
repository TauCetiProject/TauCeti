/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.Analysis.VectorCoefficients.VectorTailCertificate
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
/-!
# Exact integer-lift and component transport of a fixed full expansion

Every series is a full sum over integer indices of the SAME specified function.
The original actual coefficient identification remains a supplier hypothesis.
Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
-/
@[expose] public section
namespace TauCeti.VectorCoefficients

/-- Reordered components with exactly transported integer coefficient indices. -/
def liftedCoefficients {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) : κ → ℤ → ℂ := fun j n ↦ c (e j) (n + q j)

/-- An exponent shift and its coefficient-index shift leave every actual exponent unchanged. -/
theorem lifted_exponent_identity (alpha : ℂ) (q n : ℤ) :
    (alpha + (q : ℂ)) + (n : ℂ) = alpha + ((n + q : ℤ) : ℂ) := by
  push_cast
  ring

/-- Full expansion of one independently specified vector-valued function in a fixed wave
dictionary. -/
structure FixedVectorExpansion {X ι : Type*} (F : X → ι → ℂ) (wave : ℂ → X → ℂ) where
  /-- Chosen complex exponent lifts in the original component coordinates. -/
  exponent : ι → ℂ
  /-- Original coefficient dictionary at all integer indices. -/
  coeff : ι → ℤ → ℂ
  /-- Full sums identify the SAME specified function at every point and component. -/
  fullSum : ∀ x i, HasSum (fun n : ℤ ↦ coeff i n * wave (exponent i + (n : ℂ)) x) (F x i)

/-- Exact lift and component transport preserves the entire sum, without dropping any index. -/
def FixedVectorExpansion.transport {X ι κ : Type*} {F : X → ι → ℂ}
    {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave) (e : κ ≃ ι) (q : κ → ℤ) :
    FixedVectorExpansion (fun x j ↦ F x (e j)) wave where
  exponent j := s.exponent (e j) + (q j : ℂ)
  coeff := liftedCoefficients e q s.coeff
  fullSum := by
    intro x j
    have hf := (Equiv.addRight (q j)).hasSum_iff.mpr (s.fullSum x (e j))
    have he : (fun n : ℤ ↦ liftedCoefficients e q s.coeff j n *
        wave ((s.exponent (e j) + (q j : ℂ)) + (n : ℂ)) x) =
        (fun n : ℤ ↦ s.coeff (e j) n * wave (s.exponent (e j) + (n : ℂ)) x) ∘
          Equiv.addRight (q j) := by
      funext n
      simp only [liftedCoefficients, Function.comp_apply, Equiv.coe_addRight,
        lifted_exponent_identity]
    rw [he]
    exact hf

/-- The transported dictionary is literally the original dictionary at the translated index. -/
theorem FixedVectorExpansion.transport_coeff {X ι κ : Type*} {F : X → ι → ℂ}
    {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave) (e : κ ≃ ι) (q : κ → ℤ)
    (j : κ) (n : ℤ) : (s.transport e q).coeff j n = s.coeff (e j) (n + q j) := rfl

/-- Every predicate on ALL coefficients is invariant under exact lift/component transport. -/
theorem lifted_all_iff {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) (P : ℂ → Prop) :
    (∀ j n, P (liftedCoefficients e q c j n)) ↔ ∀ i n, P (c i n) := by
  constructor
  · intro h i n
    simpa [liftedCoefficients] using h (e.symm i) (n - q (e.symm i))
  · intro h j n
    exact h (e j) (n + q j)

/-- Full natural-coefficient witnesses specialize the common ALL-index predicate equivalence. -/
theorem lifted_all_natural_iff {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) :
    (∀ j n, ∃ a : ℕ, liftedCoefficients e q c j n = (a : ℂ)) ↔
      ∀ i n, ∃ a : ℕ, c i n = (a : ℂ) :=
  lifted_all_iff e q c (fun z ↦ ∃ a : ℕ, z = (a : ℂ))

/-- Full integer-coefficient witnesses specialize the common ALL-index predicate equivalence. -/
theorem lifted_all_integral_iff {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) :
    (∀ j n, ∃ z : ℤ, liftedCoefficients e q c j n = (z : ℂ)) ↔
      ∀ i n, ∃ z : ℤ, c i n = (z : ℂ) :=
  lifted_all_iff e q c (fun z ↦ ∃ a : ℤ, z = (a : ℂ))

/-- The exact componentwise lower support bound changes by the integer lift, in BOTH directions. -/
theorem lifted_pole_bound_iff {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c : ι → ℤ → ℂ) (L : ι → ℤ) :
    (∀ j n, n < L (e j) - q j → liftedCoefficients e q c j n = 0) ↔
      ∀ i n, n < L i → c i n = 0 := by
  constructor
  · intro h i n hn
    have hx : n - q (e.symm i) < L (e (e.symm i)) - q (e.symm i) := by
      simpa only [Equiv.apply_symm_apply] using sub_lt_sub_right hn (q (e.symm i))
    simpa [liftedCoefficients] using h (e.symm i) (n - q (e.symm i)) hx
  · intro h j n hn
    exact h (e j) (n + q j) (by omega)

/-- Exact finite interval matching transports BOTH endpoints without losing a boundary
coefficient. -/
theorem lifted_finite_match_iff {ι κ : Type*} (e : κ ≃ ι) (q : κ → ℤ)
    (c d : ι → ℤ → ℂ) (L B : ι → ℤ) :
    (∀ j n, L (e j) - q j ≤ n → n ≤ B (e j) - q j →
      liftedCoefficients e q c j n = liftedCoefficients e q d j n) ↔
      ∀ i n, L i ≤ n → n ≤ B i → c i n = d i n := by
  constructor
  · intro h i n hl hb
    have hl' : L (e (e.symm i)) - q (e.symm i) ≤ n - q (e.symm i) := by
      simpa only [Equiv.apply_symm_apply] using sub_le_sub_right hl (q (e.symm i))
    have hb' : n - q (e.symm i) ≤ B (e (e.symm i)) - q (e.symm i) := by
      simpa only [Equiv.apply_symm_apply] using sub_le_sub_right hb (q (e.symm i))
    simpa [liftedCoefficients] using h (e.symm i) (n - q (e.symm i)) hl' hb'
  · intro h j n hl hb
    exact h (e j) (n + q j) (by omega) (by omega)

/-- The whole-tail certificate transports its pole, cutoff, main and entire error exactly. -/
def VectorTailCertificate.liftTransport {ι κ : Type*} {c : ι → ℤ → ℂ}
    (s : VectorTailCertificate c) (e : κ ≃ ι) (q : κ → ℤ) :
    VectorTailCertificate (liftedCoefficients e q c) where
  lower j := s.lower (e j) - q j
  cutoff j := s.cutoff (e j) - q j
  main j n := s.main (e j) (n + q j)
  error j n := s.error (e j) (n + q j)
  below := by intro j n hn; exact s.below (e j) (n + q j) (by omega)
  finitePrefix := by intro j n hl hb; exact s.finitePrefix (e j) (n + q j) (by omega) (by omega)
  tailIntegral := by intro j n hn; exact s.tailIntegral (e j) (n + q j) (by omega)
  tailError := by intro j n hn; exact s.tailError (e j) (n + q j) (by omega)
  tailDominance := by intro j n hn; exact s.tailDominance (e j) (n + q j) (by omega)

/-- Transported expansion coefficients retain exact natural witnesses at EVERY integer index. -/
theorem FixedVectorExpansion.transport_all_natural {X ι κ : Type*} {F : X → ι → ℂ}
    {wave : ℂ → X → ℂ} (s : FixedVectorExpansion F wave) (e : κ ≃ ι) (q : κ → ℤ)
    (cert : VectorTailCertificate s.coeff) :
    ∀ j n, ∃ a : ℕ, (s.transport e q).coeff j n = (a : ℂ) :=
  (cert.liftTransport e q).all_natural

end TauCeti.VectorCoefficients
