/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.GRH
public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Cyclotomic

/-!
# Dirichlet GRH detected by cyclotomic fields

The characters at a fixed level account for exactly the factors of the Dedekind
zeta function of the full cyclotomic field. To test Dirichlet GRH it suffices to
test an unbounded selection of factorial levels. More generally any family of
levels eventually divisible by each positive integer works.
-/

public section

open Complex DirichletCharacter Filter Set

namespace TauCeti

open LFunctions

/-- The extended Riemann hypothesis for a cyclotomic field is equivalent to GRH for
all characters at its level, including the principal character. -/
theorem dedekindERH_iff_forall_dirichletGRH_of_isCyclotomicExtension
    {K : Type*} [Field K] [NumberField K] (n : ℕ) [NeZero n]
    [IsCyclotomicExtension {n} ℚ K] :
    DedekindERH K ↔ ∀ χ : DirichletCharacter ℂ n, DirichletGRH χ := by
  have hz {s : ℂ} (hs : s.re ∈ Ioo 0 1) :
      0 < MeromorphicOn.divisor (dedekindZetaC K) univ s ↔
        ∃ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction s = 0 := by
    have h1 : s ≠ 1 := fun e ↦ hs.2.ne (e ▸ one_re)
    rw [(meromorphic_dedekindZetaC K).meromorphicOn.zero_lt_divisor_iff_of_analyticAt
      (analyticAt_dedekindZetaC K h1) (mem_univ s) (meromorphicOrderAt_dedekindZetaC_ne_top K s),
      dedekindZetaC_eq_prod_LFunction_primitiveCharacter (n := n) h1, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and]
  rw [dedekindERH_def]
  simp only [mem_reProdIm, mem_univ, and_true]
  constructor
  · intro h χ
    rw [← χ.dirichletGRH_primitiveCharacter_iff, dirichletGRH_iff_mem_Ioo]
    exact fun s hχ hs ↦ h s hs ((hz hs).mpr ⟨χ, hχ⟩)
  · intro h s hs hzero
    obtain ⟨χ, hχ⟩ := (hz hs).mp hzero
    exact χ.primitiveCharacter.dirichletGRH_iff_mem_Ioo.mp
      (χ.dirichletGRH_primitiveCharacter_iff.mpr (h χ)) s hχ hs

/-- It suffices that ERH holds frequently in a family of cyclotomic fields whose
levels are eventually divisible by every positive integer. No nesting is needed. -/
theorem grh_iff_frequently_dedekindERH_cyclotomicField
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℕ} [∀ i, NeZero (u i)]
    (hu : ∀ m : ℕ, 0 < m → ∀ᶠ i in l, m ∣ u i) :
    GRH ↔ ∃ᶠ i in l, DedekindERH (CyclotomicField (u i) ℚ) := by
  have h (i : ι) : DedekindERH (CyclotomicField (u i) ℚ) ↔
      ∀ χ : DirichletCharacter ℂ (u i), DirichletGRH χ := by
    have : IsCyclotomicExtension {u i} ℚ (CyclotomicField (u i) ℚ) :=
      CyclotomicField.isCyclotomicExtension (u i) ℚ
    exact dedekindERH_iff_forall_dirichletGRH_of_isCyclotomicExtension (u i)
  constructor
  · intro hg
    exact (Eventually.of_forall fun i ↦ (h i).mpr fun χ ↦ hg.dirichletGRH χ).frequently
  · intro hf
    rw [grh_def]
    intro m hm χ
    obtain ⟨i, hi, hd⟩ := (hf.and_eventually (hu m (NeZero.pos m))).exists
    exact (χ.dirichletGRH_changeLevel_iff hd).mp ((h i).mp hi _)

/-- The factorial tower gives one sequence testing GRH, even after passing to an
arbitrary unbounded set of levels. -/
theorem grh_iff_frequently_dedekindERH_factorial :
    GRH ↔ ∃ᶠ k : ℕ in atTop, DedekindERH (CyclotomicField k.factorial ℚ) := by
  have : ∀ k : ℕ, NeZero k.factorial := fun k ↦ ⟨(Nat.factorial_pos k).ne'⟩
  exact grh_iff_frequently_dedekindERH_cyclotomicField (u := Nat.factorial) fun m hm ↦
    (eventually_ge_atTop m).mono fun _ hk ↦ Nat.dvd_factorial hm hk

end TauCeti
