/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.Algebra.Quaternion.ReducedTrace
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.FieldTheory.Separable
import TauCeti.Algebra.Quaternion.Integral
import TauCeti.RingTheory.Polynomial.SmallDegreeVieta

/-!
# Characteristic roots of quaternions of finite projective order

If a nonscalar quaternion has a nonzero scalar `n`-th power with `n` nonzero in the base
field, its reduced characteristic polynomial divides a separable binomial. The ratio
of its two distinct roots gives the root of unity used in the auxiliary level argument
of Emerton, Gee and Savitt, *Lattices in the cohomology of Shimura curves*, §6.2.
-/

public section

open Polynomial
open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

open _root_.QuaternionAlgebra

variable {K : Type*} [Field K] {a b c : K}

/-- The ratio of the characteristic roots of a nonscalar quaternion with a nonzero
scalar power of exponent `n` nonzero in `K` is a nontrivial `n`-th root of unity. Its trace
is determined by the reduced trace and norm. -/
theorem exists_pow_eq_one_of_pow_eq_algebraMap {x : ℍ[K,a,b,c]} {n : ℕ} {s : K}
    (hx : x ∉ (algebraMap K ℍ[K,a,b,c]).range) (hn : (n : K) ≠ 0) (hs : s ≠ 0)
    (hpow : x ^ n = algebraMap K _ s) :
    ∃ ζ : AlgebraicClosure K, ζ ^ n = 1 ∧ ζ ≠ 1 ∧
      algebraMap K (AlgebraicClosure K)
        (reducedTrace a b c x ^ 2 / normForm a b c x - 2) = ζ + ζ⁻¹ := by
  let f := algebraMap K (AlgebraicClosure K)
  let q := X ^ 2 - C (f (reducedTrace a b c x)) * X + C (f (normForm a b c x))
  have hd : q ∣ X ^ n - C (f s) := by
    have h : minpoly K x ∣ X ^ n - C s :=
      minpoly.dvd K x (by rw [map_sub, aeval_X_pow, aeval_C, hpow, sub_self])
    rw [TauCeti.QuaternionAlgebra.minpoly_eq_of_notMem_range hx, ← reducedTrace_apply] at h
    simpa [q] using Polynomial.map_dvd f h
  have hsep := (separable_X_pow_sub_C (f s) (n := n)
    (by simpa using (map_ne_zero f).mpr hn) ((map_ne_zero f).mpr hs)).of_dvd hd
  have hcard : q.roots.card = 2 := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
    exact (isMonicOfDegree_sub_add_two _ _).natDegree_eq
  obtain ⟨α, β, hr⟩ := Multiset.card_eq_two.mp hcard
  have hne : α ≠ β := by simpa [hr] using nodup_roots hsep
  have hroot (z) (hz : z ∈ q.roots) : z ^ n = f s := by
    simpa [IsRoot.def, sub_eq_zero] using (isRoot_of_mem_roots hz).dvd hd
  have hα := hroot α (by simp [hr])
  have hβ := hroot β (by simp [hr])
  have hn' : n ≠ 0 := fun h ↦ hn (by simp [h])
  have hα0 : α ≠ 0 := fun h ↦ (map_ne_zero f).mpr hs (by rw [← hα, h, zero_pow hn'])
  have hβ0 : β ≠ 0 := fun h ↦ (map_ne_zero f).mpr hs (by rw [← hβ, h, zero_pow hn'])
  refine ⟨α / β, by rw [div_pow, hα, hβ, div_self ((map_ne_zero f).mpr hs)],
    (div_eq_one_iff_eq hβ0).not.mpr hne, ?_⟩
  obtain ⟨ht, hd⟩ := roots_X_sq_sub_C_mul_X_add_C_eq_pair_iff.mp hr
  rw [map_sub, map_div₀, map_pow, map_ofNat, ht, hd]
  field_simp
  ring

end TauCeti.QuaternionAlgebra
