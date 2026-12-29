/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannHypotheses
import TauCeti.Data.Nat.Factorial.Basic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import TauCeti.NumberTheory.LFunctions.DedekindZeta.ZeroFree

/-!
# Dirichlet GRH detected by cyclotomic fields

The characters at a fixed level account for exactly the factors of the Dedekind
zeta function of the full cyclotomic field. To test Dirichlet GRH it suffices to
test an unbounded selection of factorial levels. More generally, the levels need
only be eventually nonzero and eventually divisible by each positive integer.
There is also a pointwise criterion in which the successful levels may depend on the point.
-/

public section

open Complex DirichletCharacter Filter Set

namespace TauCeti

open LFunctions

/-- The extended Riemann hypothesis for a cyclotomic field is equivalent to GRH for
all characters at its level, including the principal character. -/
theorem _root_.Nat.dedekindERH_iff_forall_dirichletGRH_of_isCyclotomicExtension
    {K : Type*} [Field K] [NumberField K] (n : ℕ) [NeZero n]
    [IsCyclotomicExtension {n} ℚ K] :
    DedekindERH K ↔ ∀ χ : DirichletCharacter ℂ n, DirichletGRH χ := by
  have hz {s : ℂ} (hs : s.re ∈ Ioo 0 1) :
      0 < MeromorphicOn.divisor (dedekindZetaC K) univ s ↔
        ∃ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction s = 0 := by
    have h1 : s ≠ 1 := fun e ↦ hs.2.ne (e ▸ one_re)
    rw [← WithTop.coe_pos,
      (meromorphic_dedekindZetaC K).meromorphicOn.coe_divisor_eq_meromorphicOrderAt
        (mem_univ s) (meromorphicOrderAt_dedekindZetaC_ne_top K s),
      meromorphicOrderAt_dedekindZetaC_pos_iff_exists_primitiveCharacter n]
    refine exists_congr fun χ ↦ ?_
    rw [meromorphicOrderAt_LFunction_pos_iff, and_iff_left (.inl h1)]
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

variable {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℕ}

/-- Dirichlet GRH holds if and only if, for each `s` with `1 / 2 < s.re`, the Dedekind
zeta function of the `u i`-th cyclotomic field has nonpositive order at `s` frequently in `i`.
The levels must eventually be nonzero and eventually be divisible by every fixed positive
integer. The indices witnessing nonpositive order may depend on `s`. -/
theorem grh_iff_forall_frequently_meromorphicOrderAt_dedekindZetaC_nonpos
    (hne : ∀ᶠ i in l, u i ≠ 0) (hu : ∀ m : ℕ, 0 < m → ∀ᶠ i in l, m ∣ u i) :
    GRH ↔ ∀ s : ℂ, 1 / 2 < s.re → ∃ᶠ i in l,
      meromorphicOrderAt (dedekindZetaC (CyclotomicField (u i) ℚ)) s ≤ 0 := by
  simp only [← not_lt, ← not_eventually,
    eventually_meromorphicOrderAt_dedekindZetaC_pos_iff hne hu]
  rw [grh_iff_isPrimitive]
  simp only [dirichletGRH_iff_zeroFreeRightOf, zeroFreeRightOf_iff]
  constructor
  · rintro h s hs ⟨m, hm, χ, hp, hχ⟩
    exact hχ.not_ge (h m χ hp s hs)
  · intro h m hm χ hp s hs
    exact not_lt.mp fun hχ ↦ h s hs ⟨m, hm, χ, hp, hχ⟩

/-- Dirichlet GRH is equivalent to ERH holding frequently for the `u i`-th cyclotomic fields,
provided the levels are eventually nonzero and eventually divisible by every fixed positive
integer. The fields need not be nested. -/
theorem grh_iff_frequently_dedekindERH_cyclotomicField
    (hne : ∀ᶠ i in l, u i ≠ 0) (hu : ∀ m : ℕ, 0 < m → ∀ᶠ i in l, m ∣ u i) :
    GRH ↔ ∃ᶠ i in l, DedekindERH (CyclotomicField (u i) ℚ) := by
  have h (i : ι) [NeZero (u i)] : DedekindERH (CyclotomicField (u i) ℚ) ↔
      ∀ χ : DirichletCharacter ℂ (u i), DirichletGRH χ := by
    have : IsCyclotomicExtension {u i} ℚ (CyclotomicField (u i) ℚ) :=
      CyclotomicField.isCyclotomicExtension (u i) ℚ
    exact Nat.dedekindERH_iff_forall_dirichletGRH_of_isCyclotomicExtension (u i)
  constructor
  · intro hg
    refine (hne.mono fun i hi ↦ ?_).frequently
    have : NeZero (u i) := ⟨hi⟩
    exact (h i).mpr fun χ ↦ hg.dirichletGRH χ
  · intro hf
    rw [grh_def]
    intro m hm χ
    obtain ⟨i, hi, hd, hn⟩ := (hf.and_eventually ((hu m (NeZero.pos m)).and hne)).exists
    have : NeZero (u i) := ⟨hn⟩
    exact (χ.dirichletGRH_changeLevel_iff hd).mp ((h i).mp hi _)

/-- Dirichlet GRH holds if and only if ERH holds for the `k!`-th cyclotomic field for
infinitely many natural numbers `k`. -/
theorem grh_iff_frequently_dedekindERH_factorial :
    GRH ↔ ∃ᶠ k : ℕ in atTop, DedekindERH (CyclotomicField k.factorial ℚ) := by
  exact grh_iff_frequently_dedekindERH_cyclotomicField (u := Nat.factorial)
    (Eventually.of_forall fun k ↦ NeZero.ne k.factorial) fun m hm ↦
    (eventually_ge_atTop m).mono fun _ hk ↦ Nat.dvd_factorial hm hk

end TauCeti
