/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.BoundedPoleFiniteDimensional.Embedding

/-!
# Finite dimensionality of uniformly bounded-pole vector-valued forms

Clearing the common pole bound with one power of the discriminant sends every basis coordinate
to a genuine scalar modular form on the finite-index representation kernel.  The resulting tuple
map is linear and injective, so scalar finite dimensionality gives the vector-valued result.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti.BoundedPoleFiniteDimensional

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [Finite ι]

/-- Uniformly bounded-pole vector-valued modular forms form a finite-dimensional complex vector
space for every finite-image representation. -/
instance boundedPoleSubmodule_moduleFinite (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range] (k : ℤ) (P : ℕ) :
    Module.Finite ℂ (boundedPoleSubmodule b ρ k P) :=
  Module.Finite.of_injective (clearingMapAt b ρ k P P le_rfl)
    (clearingMapAt_injective b ρ k P P le_rfl)

/-- The dimension is bounded by the sum of the scalar modular-form dimensions, one copy for each
basis coordinate. -/
theorem finrank_boundedPoleSubmodule_le (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range] (k : ℤ) (P m : ℕ) (hm : P ≤ m) :
    Module.finrank ℂ (boundedPoleSubmodule b ρ k P) ≤
      Module.finrank ℂ (ι → ModularForm (kernel ρ) (k + 12 * (m : ℤ))) :=
  LinearMap.finrank_le_finrank_of_injective (clearingMapAt_injective b ρ k P m hm)

/-- Explicitly, the dimension is at most the basis cardinality times the scalar modular-form
dimension at the cleared weight. -/
theorem finrank_boundedPoleSubmodule_le_card_mul (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range] (k : ℤ) (P m : ℕ) (hm : P ≤ m) :
    Module.finrank ℂ (boundedPoleSubmodule b ρ k P) ≤
      Nat.card ι * Module.finrank ℂ (ModularForm (kernel ρ) (k + 12 * (m : ℤ))) := by
  let _ := Fintype.ofFinite ι
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card] using finrank_boundedPoleSubmodule_le b ρ k P m hm

/-- The canonical carrier is determined by `dim(V)` tuples of coefficients, each truncated at
the scalar Sturm length of the cleared weight. -/
theorem finrank_canonical_boundedPoleSubmodule_le_sturm (ρ : Representation V)
    [Finite ρ.range] (k : ℤ) (P m : ℕ) (hm : P ≤ m) :
    Module.finrank ℂ (boundedPoleSubmodule (Module.finBasis ℂ V) ρ k P) ≤
      Module.finrank ℂ V *
        ModularForm.sturmLength (kernel ρ) (k + 12 * (m : ℤ)) := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (sturmEmbeddingAt_injective (V := V) ρ k P m hm)
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Module.finrank_fin_fun, Module.finrank_self, mul_one] using h

/-- Explicit Sturm bound in terms of `d = dim(V)`, `I = [SL₂(ℤ) : ker ρ]`, and the
cleared weight `K = k + 12m`.  The integer `toNat` is the native `max 0` floor convention. -/
theorem finrank_canonical_boundedPoleSubmodule_le_explicit (ρ : Representation V)
    [Finite ρ.range] (k : ℤ) (P m : ℕ) (hm : P ≤ m) :
    Module.finrank ℂ (boundedPoleSubmodule (Module.finBasis ℂ V) ρ k P) ≤
      Module.finrank ℂ V *
        (((k + 12 * (m : ℤ)) * (kernel ρ).index).toNat / 12 + 1) := by
  have h := finrank_canonical_boundedPoleSubmodule_le_sturm ρ k P m hm
  rw [ModularForm.sturmLength_def,
    Subgroup.card_quotient_mapGL_eq_index] at h
  exact h

omit [Finite ι] in
/-- A negative cleared weight for any chosen common exponent forces the whole carrier to vanish. -/
theorem boundedPoleSubmodule_subsingleton_of_clearedWeight_neg
    (b : Module.Basis ι ℂ V) (ρ : Representation V) [Finite ρ.range]
    (k : ℤ) (P m : ℕ) (hm : P ≤ m) (hk : k + 12 * (m : ℤ) < 0) :
    Subsingleton (boundedPoleSubmodule b ρ k P) := by
  let _ : Subsingleton (ModularForm (kernel ρ) (k + 12 * (m : ℤ))) :=
    ⟨fun f g ↦ (ModularForm.isZero_of_neg_weight hk f).trans
      (ModularForm.isZero_of_neg_weight hk g).symm⟩
  exact ⟨fun F G ↦ clearingMapAt_injective b ρ k P m hm (Subsingleton.elim _ _)⟩

omit [Finite ι] in
/-- With no allowed cusp poles, every negative-weight carrier is zero. -/
theorem boundedPoleSubmodule_subsingleton_of_neg_weight_cutoff_zero
    (b : Module.Basis ι ℂ V) (ρ : Representation V) [Finite ρ.range]
    (k : ℤ) (hk : k < 0) : Subsingleton (boundedPoleSubmodule b ρ k 0) := by
  apply boundedPoleSubmodule_subsingleton_of_clearedWeight_neg b ρ k 0 0 le_rfl
  simpa using hk

omit [Finite ι] in
/-- The dimension bound vanishes when the cleared weight is negative. -/
theorem finrank_boundedPoleSubmodule_eq_zero_of_clearedWeight_neg (b : Module.Basis ι ℂ V)
    (ρ : Representation V) [Finite ρ.range] (k : ℤ) (P m : ℕ) (hm : P ≤ m)
    (hk : k + 12 * (m : ℤ) < 0) :
    Module.finrank ℂ (boundedPoleSubmodule b ρ k P) = 0 := by
  have := boundedPoleSubmodule_subsingleton_of_clearedWeight_neg b ρ k P m hm hk
  exact Module.finrank_zero_of_subsingleton

omit [FiniteDimensional ℂ V] [Finite ι] in
/-- The bounded-pole carrier over a zero representation space has dimension zero. -/
theorem finrank_boundedPoleSubmodule_eq_zero_of_subsingleton [Subsingleton V]
    (b : Module.Basis ι ℂ V) (ρ : Representation V) (k : ℤ) (P : ℕ) :
    Module.finrank ℂ (boundedPoleSubmodule b ρ k P) = 0 := by
  let _ := boundedPoleSubmodule_subsingleton_of_subsingleton b ρ k P
  exact Module.finrank_zero_of_subsingleton

end TauCeti.BoundedPoleFiniteDimensional
