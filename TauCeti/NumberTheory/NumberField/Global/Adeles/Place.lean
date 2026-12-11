/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# The projection of the adele ring onto a completion at a finite place

Let `K` be a number field with adele ring `𝔸_K = K_∞ × 𝔸_{K,f}`. For a finite place `v` of `K`,
the projection `𝔸_K → K_v`, `a ↦ a_v`, reading off the `v`-component of the finite part of an
adele, is a continuous `K`-algebra homomorphism (`NumberField.AdeleRing.proj`). It is the
projection `FiniteAdeleRing.proj` of the finite adele ring composed with the projection onto the
finite part.

## Main definitions and results

* `NumberField.AdeleRing.proj`: the projection `𝔸_K → K_v` as a continuous `K`-algebra
  homomorphism.
* `NumberField.AdeleRing.proj_apply`: it reads off the `v`-component of the finite part.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace NumberField.AdeleRing

variable (K : Type*) [Field K] [NumberField K]

/-- **The projection onto the completion at a finite place**: the continuous `K`-algebra
homomorphism `𝔸_K → K_v`, `a ↦ a_v`, reading off the `v`-component of the finite part of an
adele. -/
def proj (v : HeightOneSpectrum (𝓞 K)) : 𝔸[K] →A[K] v.adicCompletion K :=
  (FiniteAdeleRing.proj K v).comp
    (ContinuousAlgHom.snd K (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

variable {K}

/-- The projection onto the completion at `v` reads off the `v`-component of the finite part. -/
@[simp]
theorem proj_apply (v : HeightOneSpectrum (𝓞 K)) (a : 𝔸[K]) : proj K v a = a.2 v := by
  rw [proj, ContinuousAlgHom.comp_apply, FiniteAdeleRing.proj_apply, ContinuousAlgHom.coe_snd']

end NumberField.AdeleRing
