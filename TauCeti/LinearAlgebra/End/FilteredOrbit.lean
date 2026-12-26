/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.OrbitSpan
public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Module.Submodule.FilteredIntersection

/-!
# Polynomial torsion for endomorphisms raising a filtration

If a forward orbit meets every member of a separated downward-directed family
of subspaces, it spans a finite-dimensional space exactly when it reaches zero.
Indeed the family cuts out zero on any finite-dimensional space at a single stage.

If every orbit meets the family, then for every nonzero polynomial `p` the kernel of
`p(T)` is the kernel of `T ^ m`, where `m` is the multiplicity of zero as a root of `p`.

For an exhaustive separated integer filtration, an endomorphism raising the
filtration by at least one therefore defines a torsion-free polynomial module
precisely when it is injective. This allows passage to the generic fibre before
choosing generators of a lattice. No completeness or finite generation is needed.
-/

public section

open Polynomial

namespace Module.End

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {T : Module.End K V} {v : V}

/-- An orbit meeting every member of a separated filter basis of subspaces is
locally finite if and only if some iterate vanishes. -/
theorem mem_locallyFiniteSubmodule_iff_exists_iterate_eq_zero [Nonempty ι]
    (F : ι → Submodule K V) (hd : Directed (· ≥ ·) F) (hs : ⨅ i, F i = ⊥)
    (hv : ∀ i, ∃ n : ℕ, T^[n] v ∈ F i) :
    v ∈ T.locallyFiniteSubmodule ↔ ∃ n : ℕ, T^[n] v = 0 := by
  rw [mem_locallyFiniteSubmodule]
  constructor
  · intro h
    let W := Submodule.span K (Set.range fun n : ℕ ↦ T^[n] v)
    have : Module.Finite K W := h
    obtain ⟨i, hi⟩ := W.exists_disjoint_of_directed F hd (by rw [hs]; exact disjoint_bot_right)
    obtain ⟨n, hn⟩ := hv i
    have hw : T^[n] v ∈ W := Submodule.subset_span ⟨n, rfl⟩
    exact ⟨n, Submodule.disjoint_def.mp hi _ hw hn⟩
  · rintro ⟨n, hn⟩
    rw [finite_span_range_iterate_iff_exists_aeval_apply_eq_zero]
    exact ⟨X ^ n, pow_ne_zero _ X_ne_zero, by rw [map_pow, aeval_X, pow_apply_eq_iterate, hn]⟩

/-- An orbit meeting every member of a separated filter basis is linearly independent
if and only if it never vanishes. -/
theorem linearIndependent_iterate_iff_of_directed [Nonempty ι]
    (F : ι → Submodule K V) (hd : Directed (· ≥ ·) F) (hs : ⨅ i, F i = ⊥)
    (hv : ∀ i, ∃ n : ℕ, T^[n] v ∈ F i) :
    (LinearIndependent K fun n : ℕ ↦ T^[n] v) ↔ ∀ n : ℕ, T^[n] v ≠ 0 := by
  have he := mem_locallyFiniteSubmodule_iff_exists_iterate_eq_zero F hd hs hv
  rw [mem_locallyFiniteSubmodule, finite_span_range_iterate_iff_exists_aeval_apply_eq_zero] at he
  rw [← not_exists, ← he]
  simp only [← pow_apply_eq_iterate, linearIndependent_powers_iff_aeval, not_exists]
  exact forall_congr' fun p ↦ by rw [and_comm, not_and, not_not]

/-- On an orbit meeting every member of a separated filter basis, a nonzero polynomial
annihilates the initial vector exactly when the corresponding power of `X` does. -/
theorem aeval_apply_eq_zero_iff_of_directed [Nonempty ι]
    (F : ι → Submodule K V) (hd : Directed (· ≥ ·) F) (hs : ⨅ i, F i = ⊥)
    (hv : ∀ i, ∃ n : ℕ, T^[n] v ∈ F i) {p : K[X]} (hp : p ≠ 0) :
    aeval T p v = 0 ↔ (T ^ p.rootMultiplicity 0) v = 0 := by
  obtain ⟨q, hq, hn⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [map_zero, sub_zero, mul_comm] at hq
  rw [map_zero, sub_zero] at hn
  have he := mem_locallyFiniteSubmodule_iff_exists_iterate_eq_zero F hd hs hv
  rw [mem_locallyFiniteSubmodule, finite_span_range_iterate_iff_exists_aeval_apply_eq_zero] at he
  constructor
  · intro h
    obtain ⟨n, hzero⟩ := he.mp ⟨p, hp, h⟩
    rw [hq, map_mul, map_pow, aeval_X, mul_apply_eq_comp] at h
    refine Submodule.disjoint_def.mp (disjoint_ker_aeval_of_isCoprime T
      (irreducible_X.coprime_pow_of_not_dvd n hn)) _ h ?_
    rw [LinearMap.mem_ker, map_pow, aeval_X, ← mul_apply_eq_comp, ← pow_add, add_comm, pow_add,
      mul_apply_eq_comp, pow_apply_eq_iterate T n, hzero, map_zero]
  · intro h
    rw [hq, map_mul, map_pow, aeval_X, mul_apply_eq_comp, h, map_zero]

/-- If every orbit meets the family, the kernel of a nonzero polynomial in `T`
depends only on the multiplicity of zero as a root. -/
theorem ker_aeval_eq_ker_pow_of_directed [Nonempty ι]
    (F : ι → Submodule K V) (hd : Directed (· ≥ ·) F) (hs : ⨅ i, F i = ⊥)
    (ht : ∀ v : V, ∀ i, ∃ n : ℕ, T^[n] v ∈ F i) {p : K[X]} (hp : p ≠ 0) :
    LinearMap.ker (aeval T p) = LinearMap.ker (T ^ p.rootMultiplicity 0) :=
  Submodule.ext fun v ↦ aeval_apply_eq_zero_iff_of_directed F hd hs (ht v) hp

variable (F : ℤ → Submodule K V) (hF : Antitone F) (hs : ⨅ i, F i = ⊥)
  (ht : ∀ i, Set.MapsTo T (F i) (F (i + 1)))

include hF hs ht in
/-- On vectors in the filtration, polynomial torsion for a filtration-raising
endomorphism equals torsion killed by a power of the variable. -/
theorem mem_torsion_iff_exists_iterate_eq_zero (hv : ∃ i, v ∈ F i) :
    AEval'.of T v ∈ Submodule.torsion K[X] (AEval' T) ↔ ∃ n : ℕ, T^[n] v = 0 := by
  rw [← finite_span_range_iterate_iff_mem_torsion, ← mem_locallyFiniteSubmodule]
  apply mem_locallyFiniteSubmodule_iff_exists_iterate_eq_zero F hF.directed_ge hs
  obtain ⟨i, hi⟩ := hv
  have h (n : ℕ) : T^[n] v ∈ F (i + n) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, ← add_assoc]
      exact ht _ ih
  exact fun j ↦ ⟨(j - i).toNat, hF (by omega) (h _)⟩

include hF hs ht in
/-- An endomorphism raising an exhaustive separated filtration gives a torsion-free
polynomial module if and only if it is injective. -/
theorem isTorsionFree_aeval_iff_injective (hex : ∀ v, ∃ i, v ∈ F i) :
    IsTorsionFree K[X] (AEval' T) ↔ Function.Injective T := by
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot]
  constructor
  · intro h
    apply (injective_iff_map_eq_zero T).mpr
    intro v hv
    have := (mem_torsion_iff_exists_iterate_eq_zero F hF hs ht (hex v)).mpr ⟨1, hv⟩
    simpa [h] using this
  · intro hi
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨v, rfl⟩ := (AEval'.of T).surjective x
    obtain ⟨n, hn⟩ := (mem_torsion_iff_exists_iterate_eq_zero F hF hs ht (hex v)).mp hx
    have hv : v = 0 := hi.iterate n (hn.trans (iterate_map_zero T n).symm)
    simp [hv]

end Module.End
