/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Append

/-!
# The measure space of kernels of multiple Wiener–Itô integrals

For a σ-finite measure space `(T, μ)`, the kernels of order `q` of multiple Wiener–Itô integrals
on `H = L²(T, μ)` are the elements of `L²(μ^q)`, where `μ^q = TauCeti.kernelMeasure μ q` is the
product measure on `Fin q → T`.

Concatenation of tuples `(s, u) ↦ Fin.append s u` identifies `μ^m ⊗ μ^k` with `μ^N` for
`N = m + k` (`TauCeti.measurePreserving_append_kernelMeasure`), so that integrals over `T^N` can be
computed by Fubini's theorem over the first `m` and the last `k` variables.

## Main definitions

* `TauCeti.kernelMeasure μ q`: the product measure `μ^q` on `Fin q → T`.

## Main results

* `TauCeti.measurePreserving_append_kernelMeasure`: concatenation of tuples carries
  `μ^m ⊗ μ^k` to `μ^N` for `N = m + k`.
-/

public section

open MeasureTheory

namespace TauCeti

variable {T : Type*} [MeasurableSpace T]

variable (μ : Measure T)

/-- The product measure `μ^q` on `Fin q → T`, on which the kernels of order `q` live. Its body
is exposed, so that `L²(μ^q)` is definitionally `L²` of `Measure.pi fun _ ↦ μ` and the `L²` API
of product measures applies to it. -/
@[expose] noncomputable def kernelMeasure (q : ℕ) : Measure (Fin q → T) :=
  Measure.pi fun _ ↦ μ

theorem kernelMeasure_def (q : ℕ) : kernelMeasure μ q = Measure.pi fun _ ↦ μ := (rfl)

instance [SigmaFinite μ] (q : ℕ) : SigmaFinite (kernelMeasure μ q) := by
  rw [kernelMeasure_def]
  infer_instance

/-- For `N = m + k`, concatenation of tuples `(s, u) ↦ Fin.append s u` carries `μ^m ⊗ μ^k` to
`μ^N`. -/
theorem measurePreserving_append_kernelMeasure [SigmaFinite μ] {m k N : ℕ} (h : N = m + k) :
    MeasurePreserving (fun z : (Fin m → T) × (Fin k → T) ↦ Fin.append z.1 z.2 ∘ Fin.cast h)
      ((kernelMeasure μ m).prod (kernelMeasure μ k)) (kernelMeasure μ N) := by
  subst h
  simpa [kernelMeasure_def] using measurePreserving_finAppend fun _ : Fin (m + k) ↦ μ

end TauCeti
