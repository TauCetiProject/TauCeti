/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# The projections of the adele ring onto the completions

Let `K` be a number field with adele ring `𝔸_K = K_∞ × 𝔸_{K,f}`. For a finite place `v` of `K`,
the projection `𝔸_K → K_v`, `a ↦ a_v`, reading off the `v`-component of the finite part of an
adele, is a continuous `K`-algebra homomorphism (`NumberField.AdeleRing.proj`). It is the
projection `FiniteAdeleRing.proj` of the finite adele ring composed with the projection onto the
finite part. For an infinite place `w`, the projection `𝔸_K → K_w` reading off the `w`-component of
the infinite part is `NumberField.AdeleRing.infiniteProj`.

## Main definitions and results

* `NumberField.AdeleRing.proj`: the projection `𝔸_K → K_v` as a continuous `K`-algebra
  homomorphism.
* `NumberField.AdeleRing.proj_apply`: it reads off the `v`-component of the finite part.
* `NumberField.AdeleRing.infiniteProj`: the projection `𝔸_K → K_w` at an infinite place `w` as a
  continuous `K`-algebra homomorphism.
* `NumberField.AdeleRing.infiniteProj_apply`: it reads off the `w`-component of the infinite part.
* `NumberField.AdeleRing.proj_surjective`, `NumberField.AdeleRing.infiniteProj_surjective`: both
  projections are surjective.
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

/-- **The projection onto the completion at an infinite place**: the continuous `K`-algebra
homomorphism `𝔸_K → K_w`, `a ↦ a_w`, reading off the `w`-component of the infinite part of an
adele. -/
def infiniteProj (w : InfinitePlace K) : 𝔸[K] →A[K] w.Completion :=
  (⟨Pi.evalAlgHom K (fun w : InfinitePlace K ↦ w.Completion) w, continuous_apply w⟩ :
    InfiniteAdeleRing K →A[K] w.Completion).comp
    (ContinuousAlgHom.fst K (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

variable {K}

/-- The projection onto the completion at `v` reads off the `v`-component of the finite part. -/
@[simp]
theorem proj_apply (v : HeightOneSpectrum (𝓞 K)) (a : 𝔸[K]) : proj K v a = a.2 v := by
  rw [proj, ContinuousAlgHom.comp_apply, FiniteAdeleRing.proj_apply, ContinuousAlgHom.coe_snd']

/-- The projection onto the completion at `w` reads off the `w`-component of the infinite part. -/
@[simp]
theorem infiniteProj_apply (w : InfinitePlace K) (a : 𝔸[K]) : infiniteProj K w a = a.1 w := (rfl)

/-- The projection of the adele ring onto the completion at a finite place is surjective. -/
theorem proj_surjective (v : HeightOneSpectrum (𝓞 K)) : Function.Surjective (proj K v) :=
  -- The adele ring is by definition the product of the infinite and the finite adele rings.
  (FiniteAdeleRing.proj_surjective v).comp Prod.snd_surjective

/-- The projection of the adele ring onto the completion at an infinite place is surjective. -/
theorem infiniteProj_surjective (w : InfinitePlace K) : Function.Surjective (infiniteProj K w) :=
  -- The adele ring is by definition the product of the infinite and the finite adele rings, and the
  -- infinite adele ring is the product of the completions.
  (Function.surjective_eval w).comp Prod.fst_surjective

end NumberField.AdeleRing
