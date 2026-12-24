/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.RingTheory.AdicCompletion.Exactness

/-!
# The Artin–Rees lemma for homology classes

Let `I` be an ideal of a noetherian commutative ring `R` and `C` a complex of `R`-modules whose
degree-`i` term is a finite module. The Artin–Rees lemma for the cycles `Z_i ⊆ C_i` gives a shift
`k` such that a cycle lying in `I ^ (n + k) • C_i` lies in `I ^ n • Z_i`, so its homology class lies
in `I ^ n • H_i(C)` (`HomologicalComplex.exists_homologyπ_mem_pow_smul_top`). This passes
`I`-adic convergence of cycles in `C_i` to `I`-adic convergence of their classes in `H_i(C)`.
-/

public section

open CategoryTheory

namespace HomologicalComplex

variable {R : Type*} [CommRing R] {ι : Type*} {c : ComplexShape ι}

/-- **Artin–Rees for homology classes.** Over a noetherian ring, if the degree-`i` term of a
complex of modules is finite, there is a shift `k` such that a cycle lying in `I ^ (n + k) • C_i`
has its homology class in `I ^ n • H_i(C)`, for every `n`. -/
theorem exists_homologyπ_mem_pow_smul_top [IsNoetherianRing R] (I : Ideal R)
    (C : HomologicalComplex (ModuleCat R) c) (i : ι) [Module.Finite R (C.X i)] :
    ∃ k : ℕ, ∀ (n : ℕ) (z : C.cycles i), C.iCycles i z ∈ I ^ (n + k) • (⊤ : Submodule R (C.X i)) →
      C.homologyπ i z ∈ I ^ n • (⊤ : Submodule R (C.homology i)) := by
  obtain ⟨k, hk⟩ :=
    AdicCompletion.exists_comap_pow_add_smul_top_le I (C.moduleCat_iCycles_injective i)
  exact ⟨k, fun n z hz ↦ Submodule.smul_top_le_comap_smul_top _ (C.homologyπ i).hom (hk n hz)⟩

end HomologicalComplex
