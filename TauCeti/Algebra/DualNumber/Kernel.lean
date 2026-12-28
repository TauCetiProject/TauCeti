/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Ideal.Maps
import TauCeti.Algebra.DualNumber.Basic

/-!
# Principal kernels of homomorphisms of dual numbers

If a homomorphism of dual numbers fixes `ε` and its scalar reduction has a
principal kernel, a generator lifts to a generator of the full kernel once
its infinitesimal coefficient is cancelled. This computes the affine
equation of the graph of a first-order deformation of a section.
-/

public section

open TrivSqZeroExt

open DualNumber

namespace RingHom

/-- Let `f : A[ε] →+* B[ε]` fix `ε` and reduce to `α : A →+* B`. If `t` generates the kernel of
`α` and `u` lifts the infinitesimal coefficient of `f(t)`, then `t - ε u` generates the kernel
of `f`. -/
theorem ker_eq_span_singleton_of_ker_scalar_eq_span_singleton
    {A B : Type*} [Ring A] [Ring B] (f : A[ε] →+* B[ε]) (hε : f ε = ε)
    {α : A →+* B} (hα : ∀ a, (f (inl a)).fst = α a)
    {t u : A} (ht : RingHom.ker α = Ideal.span {t}) (hu : α u = (f (inl t)).snd) :
    RingHom.ker f = Ideal.span {inl t - inr u} := by
  have ht₀ : α t = 0 :=
    RingHom.mem_ker.mp (ht.symm ▸ Ideal.mem_span_singleton_self t)
  have hsplit (z : A[ε]) : f z = f (inl z.fst) + f (inl z.snd) * ε := by
    have h : f z = f (inl z.fst) + f (inl z.snd) * f ε := f.toIntAlgHom.apply_dualNumber z
    simpa only [hε] using h
  have hfst (z : A[ε]) : (f z).fst = α z.fst := by
    simpa only [fst_add, fst_mul, fst_eps, mul_zero, add_zero, hα] using
      congrArg TrivSqZeroExt.fst (hsplit z)
  have hsnd (z : A[ε]) : (f z).snd = (f (inl z.fst)).snd + α z.snd := by
    simpa only [snd_add, DualNumber.snd_mul, snd_eps, fst_eps, mul_one, mul_zero, add_zero, hα]
      using congrArg TrivSqZeroExt.snd (hsplit z)
  apply le_antisymm
  · intro z hz
    have hz₀ := congrArg TrivSqZeroExt.fst (RingHom.mem_ker.mp hz)
    rw [hfst, fst_zero] at hz₀
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
      (ht ▸ RingHom.mem_ker.mpr hz₀ : z.fst ∈ Ideal.span {t})
    have hct : (f (inl (c * t))).snd = α c * α u := by
      rw [← inl_mul_inl]
      simp [hα, ht₀, ← hu]
    have hz₁ := congrArg TrivSqZeroExt.snd (RingHom.mem_ker.mp hz)
    rw [hsnd, ← hc, hct, snd_zero] at hz₁
    have hb : z.snd + c * u ∈ RingHom.ker α := by
      rw [RingHom.mem_ker, map_add, map_mul, add_comm]
      exact hz₁
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (ht ▸ hb : z.snd + c * u ∈ Ideal.span {t})
    refine Ideal.mem_span_singleton'.mpr ⟨inl c + inr q, TrivSqZeroExt.ext ?_ ?_⟩
    · simpa using hc
    · have hz : z.snd = q * t - c * u := eq_sub_of_add_eq hq.symm
      simp [hz, sub_eq_add_neg, add_comm]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, sub_eq_zero]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [hfst, fst_inl, fst_inr, ht₀, map_zero]
    · calc
        (f (inl t)).snd = α u := hu.symm
        _ = (f (inr u)).snd := by
          simp only [hsnd (inr u), fst_inr, snd_inr, inl_zero, map_zero, snd_zero, zero_add]

end RingHom
