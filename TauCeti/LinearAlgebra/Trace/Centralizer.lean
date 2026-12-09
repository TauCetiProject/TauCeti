/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Trace.Nondegenerate
public import Mathlib.Algebra.Group.Center
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Centralizers and commutators under the trace pairing

Let `V` be a finite-dimensional vector space over a field `K` and let `S` be a set of
endomorphisms of `V`. Under the trace pairing `(f, g) ↦ trace (f * g)` on `Module.End K V`, the
centralizer of `S` and the span of the commutators `d * g - g * d`, for `d ∈ S` and `g` any
endomorphism, are orthogonal complements of each other. The identity
`trace ((d * g - g * d) * h) = trace ((h * d - d * h) * g)` shows that the centralizer is the
orthogonal complement of the commutators, and the trace pairing is nondegenerate
(`LinearMap.nondegenerate_mul_compr₂_trace`), so the double orthogonal complement of a subspace is
the subspace itself.

For `S` the commutant of a simple module this describes the relations among matrix coefficients:
the endomorphisms orthogonal to the image of the acting algebra are the sums of commutators with
the commutant.

## Main results

* `LinearMap.forall_mem_span_trace_mul_eq_zero_iff_mem_centralizer`: an endomorphism is
  trace-orthogonal to all commutators with `S` exactly when it centralizes `S`.
* `LinearMap.mem_span_mul_sub_mul_iff_forall_trace_mul_eq_zero`: an endomorphism is a sum of
  commutators with `S` exactly when it is trace-orthogonal to the centralizer of `S`.
-/

public section

namespace LinearMap

section CommRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The trace pairing moves a commutator from one factor to the other. -/
theorem trace_mul_sub_mul_mul (d g h : Module.End K V) :
    trace K V ((d * g - g * d) * h) = trace K V ((h * d - d * h) * g) := by
  rw [sub_mul, sub_mul, map_sub, map_sub, trace_mul_cycle K d g h, mul_assoc g d h,
    trace_mul_comm K g (d * h)]

/-- An endomorphism of a finite free module is orthogonal, for the trace pairing, to every
commutator `d * g - g * d` with `d` in a set `S` exactly when it commutes with `S`. -/
theorem forall_mem_span_trace_mul_eq_zero_iff_mem_centralizer [Module.Free K V] [Module.Finite K V]
    (S : Set (Module.End K V))
    {h : Module.End K V} :
    (∀ f ∈ Submodule.span K (Set.image2 (fun d g ↦ d * g - g * d) S Set.univ),
      trace K V (f * h) = 0) ↔ h ∈ Set.centralizer S := by
  refine ⟨fun hh d hd ↦ ?_, fun hh f hf ↦ ?_⟩
  · refine (sub_eq_zero.mp (forall_trace_mul_eq_zero_iff.mp fun g ↦ ?_)).symm
    rw [← trace_mul_sub_mul_mul]
    exact hh _ (Submodule.subset_span (Set.mem_image2_of_mem hd (Set.mem_univ g)))
  · induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨d, hd, g, -, rfl⟩ := hf
      rw [trace_mul_sub_mul_mul, hh d hd, sub_self, zero_mul, map_zero]
    | zero => rw [zero_mul, map_zero]
    | add f g _ _ hf hg => rw [add_mul, map_add, hf, hg, add_zero]
    | smul a f _ hf => rw [smul_mul_assoc, map_smul, hf, smul_zero]

end CommRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- **The commutators with a set of endomorphisms are the trace-orthogonal complement of its
centralizer.** An endomorphism `f` of a finite-dimensional vector space is a linear combination of
commutators `d * g - g * d` with `d ∈ S` exactly when `trace (h * f) = 0` for every `h` commuting
with `S`. -/
theorem mem_span_mul_sub_mul_iff_forall_trace_mul_eq_zero (S : Set (Module.End K V))
    {f : Module.End K V} :
    f ∈ Submodule.span K (Set.image2 (fun d g ↦ d * g - g * d) S Set.univ) ↔
      ∀ h ∈ Set.centralizer S, trace K V (h * f) = 0 := by
  let B : LinearMap.BilinForm K (Module.End K V) := (mul K (Module.End K V)).compr₂ (trace K V)
  have hB : B.Nondegenerate := nondegenerate_mul_compr₂_trace
  have hrefl : B.IsRefl := fun f g hfg ↦ by
    simpa only [B, compr₂_apply, mul_apply', trace_mul_comm K g f] using hfg
  set W := Submodule.span K (Set.image2 (fun d g ↦ d * g - g * d) S Set.univ)
  have horth (h : Module.End K V) : h ∈ B.orthogonal W ↔ h ∈ Set.centralizer S :=
    forall_mem_span_trace_mul_eq_zero_iff_mem_centralizer S
  rw [← B.orthogonal_orthogonal hB hrefl W, BilinForm.mem_orthogonal_iff]
  exact ⟨fun hf h hh ↦ hf h ((horth h).mpr hh), fun hf h hh ↦ hf h ((horth h).mp hh)⟩

end LinearMap
