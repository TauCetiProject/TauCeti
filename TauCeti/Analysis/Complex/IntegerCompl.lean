/-
Copyright (c) 2026 Bastiaan J Braams and Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, Tau Ceti
-/
module

public import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The complement of the integers in `ℂ`

The set `Complex.integerComplement` of complex numbers that are not integers is dense in `ℂ`
(`Complex.dense_integerComplement`), since the integers form a countable set. Two continuous
functions on `ℂ` with values in a Hausdorff space that agree off the integers therefore agree
everywhere (`Complex.eq_of_forall_ne_intCast`).
The complement contains every nonzero real number of absolute value below one, and each of its
points differs from every integer (`Complex.integerComplement.ne_intCast`); conversely, a point
that differs from every integer lies in it (`Complex.mem_integerComplement_of_forall_ne_intCast`).
-/

public section

namespace Complex

/-- The complement of the integers is dense in `ℂ`. -/
theorem dense_integerComplement : Dense integerComplement :=
  (Set.countable_range ((↑) : ℤ → ℂ)).dense_compl ℂ

/-- A point of the complement of the integers differs from every integer. -/
theorem integerComplement.ne_intCast {x : ℂ} (hx : x ∈ integerComplement) (n : ℤ) : x ≠ n :=
  fun h => hx ⟨n, h.symm⟩

/-- A point that differs from every integer lies in the complement of the integers. -/
theorem mem_integerComplement_of_forall_ne_intCast {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) :
    x ∈ integerComplement :=
  fun ⟨n, hn⟩ => hx n hn.symm

/-- Two continuous functions from `ℂ` to a Hausdorff space that agree off the integers agree
everywhere. -/
theorem eq_of_forall_ne_intCast {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : ℂ → X} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ b : ℂ, (∀ n : ℤ, b ≠ n) → f b = g b) : f = g :=
  hf.ext_on dense_integerComplement hg fun c hc => h c fun n hn => hc ⟨n, hn.symm⟩

/-- A nonzero real number of absolute value below one is in the complex integer complement. -/
theorem ofReal_mem_integerComplement_of_abs_lt_one {t : ℝ} (ht : |t| < 1)
    (ht0 : t ≠ 0) : (t : ℂ) ∈ integerComplement := by
  rintro ⟨k, hk⟩
  have he : (k : ℝ) = t := by exact_mod_cast hk
  have hReal : |(k : ℝ)| < 1 := he ▸ ht
  have hklt : |k| < 1 := by exact_mod_cast hReal
  rw [abs_lt] at hklt
  have hk0 : k = 0 := by omega
  exact ht0 (by simpa [hk0] using he.symm)

end Complex
