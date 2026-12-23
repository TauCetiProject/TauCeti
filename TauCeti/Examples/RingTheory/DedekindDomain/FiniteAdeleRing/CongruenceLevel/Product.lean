/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Product
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Checks for the product levels of `GL₂` over the finite adeles

Let `R` be a Dedekind domain with fraction field `K`. This file checks the product levels
`IsDedekindDomain.FiniteAdeleRing.productLevel K n T` of `GL₂(𝔸_f)` on matrices placed at a single
finite place `v` (`IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL`).

* The upper unipotent `[[1, 1], [0, 1]]` at `v` lies in every product level, whatever the depths
  and whichever of `K₀` or `K₁` is chosen at each place.
* The lower unipotent `[[1, 0], [1, 1]]` at `v` lies in no product level of positive depth at
  `v`: its lower left entry is a unit of `𝒪_v`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix.GeneralLinearGroup

namespace TauCeti.Examples.ProductLevel

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The upper unipotent `[[1, 1], [0, 1]]` at a single place `v` lies in every product level. -/
theorem ofAdicCompletionGL_upperRightHom_one_mem_productLevel (v : HeightOneSpectrum R)
    (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R)) :
    ofAdicCompletionGL K v (upperRightHom (1 : v.adicCompletion K)) ∈ productLevel K n T := by
  have h : upperRightHom (1 : v.adicCompletion K) ∈ localLevel1 K v (n v) := by
    rw [mem_localLevel1_iff]
    refine ⟨⟨upperRightHom 1, by rw [map_upperRightHom, map_one]⟩, ?_, ?_⟩ <;> simp
  exact ofAdicCompletionGL_mem_productLevel_iff.2 ⟨localLevel1_le_localLevel0 K v _ h, fun _ ↦ h⟩

/-- The lower unipotent `[[1, 0], [1, 1]]` at a single place `v` lies in no product level of
positive depth at `v`, whichever of `K₀` or `K₁` is chosen there. -/
theorem ofAdicCompletionGL_lowerUnipotent_notMem_productLevel (v : HeightOneSpectrum R)
    {n : HeightOneSpectrum R →₀ ℕ} (hn : n v ≠ 0) (T : Set (HeightOneSpectrum R)) :
    ofAdicCompletionGL K v
        (mkOfDetNeZero !![(1 : v.adicCompletion K), 0; 1, 1] (by simp)) ∉
      productLevel K n T := by
  rw [ofAdicCompletionGL_mem_productLevel_iff, mem_localLevel0_iff]
  rintro ⟨⟨-, h⟩, -⟩
  rw [val_mkOfDetNeZero] at h
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, map_one] at h
  rw [← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

end TauCeti.Examples.ProductLevel
