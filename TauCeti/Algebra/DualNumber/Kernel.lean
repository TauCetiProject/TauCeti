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

namespace DualNumber

/-- Let `f : A[ε] →+* B[ε]` fix `ε` and reduce to `α : A →+* B`. If `t` generates the kernel of
`α` and `u` lifts the infinitesimal coefficient of `f(t)`, then `t - ε u` generates the kernel
of `f`. -/
theorem ker_eq_span_singleton_of_ker_scalar_eq_span_singleton
    {A B : Type*} [CommRing A] [CommRing B] (f : A[ε] →+* B[ε]) (hε : f ε = ε)
    {α : A →+* B} (hα : ∀ a, (f (inl a)).fst = α a)
    {t u : A} (ht : RingHom.ker α = Ideal.span {t}) (hu : α u = (f (inl t)).snd) :
    RingHom.ker f = Ideal.span {inl t - inr u} := by
  have ht₀ : α t = 0 :=
    RingHom.mem_ker.mp (ht.symm ▸ Ideal.mem_span_singleton_self t)
  have hinr (a : A) : f (inr a) = (inr (α a) : B[ε]) := by
    rw [inr_eq_smul_eps, ← inl_mul_eq_smul, map_mul, hε]
    apply TrivSqZeroExt.ext
    · simp
    · simp [hα]
  have hfst (z : A[ε]) : (f z).fst = α z.fst := by
    conv_lhs => rw [← inl_fst_add_inr_snd_eq z]
    rw [map_add, hinr, fst_add, hα, fst_inr, add_zero]
  have hsnd (z : A[ε]) : (f z).snd = (f (inl z.fst)).snd + α z.snd := by
    conv_lhs => rw [← inl_fst_add_inr_snd_eq z]
    rw [map_add, hinr, snd_add, snd_inr]
  apply le_antisymm
  · intro z hz
    have hz₀ := congrArg fst (RingHom.mem_ker.mp hz)
    rw [hfst, fst_zero] at hz₀
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
      (ht ▸ RingHom.mem_ker.mpr hz₀ : z.fst ∈ Ideal.span {t})
    have hct : (f (inl (c * t))).snd = α c * α u := by
      rw [← inl_mul_inl]
      simp [hα, ht₀, ← hu]
    have hz₁ := congrArg snd (RingHom.mem_ker.mp hz)
    rw [hsnd, ← hc, hct, snd_zero] at hz₁
    have hb : z.snd + c * u ∈ RingHom.ker α := by
      rw [RingHom.mem_ker, map_add, map_mul, add_comm]
      exact hz₁
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (ht ▸ hb : z.snd + c * u ∈ Ideal.span {t})
    refine Ideal.mem_span_singleton'.mpr ⟨inl c + inr q, TrivSqZeroExt.ext ?_ ?_⟩
    · simpa using hc
    · have hz : z.snd = q * t - c * u := eq_sub_of_add_eq hq.symm
      rw [hz, mul_sub, snd_sub]
      simp only [DualNumber.snd_mul, fst_add, snd_add, fst_inl, fst_inr, snd_inl, snd_inr,
        add_zero, zero_add, mul_zero]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, hinr, sub_eq_zero]
    exact TrivSqZeroExt.ext (by simp [hα, ht₀]) (by simp [hu])

end DualNumber
