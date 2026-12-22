/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleRing.Defs
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.Azumaya.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.LocallyFree
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Homomorphisms out of an Azumaya algebra

An Azumaya algebra over a field is a simple ring: every linear endomorphism of `A` is a sum of maps
`x ↦ a * x * b`, so a nonzero two-sided ideal contains `1`. Over a general commutative ring the
residue fibres are therefore simple, and an algebra homomorphism from an Azumaya algebra to a
finite flat algebra of the same rank is an isomorphism, because it is one on every residue fibre.

## Main results

* `IsAzumaya.isSimpleRing`: an Azumaya algebra over a field is a simple ring.
* `IsAzumaya.bijective_of_rankAtStalk_eq`: an algebra homomorphism from an Azumaya algebra to a
  finite flat algebra of the same rank is bijective.
-/

public section

open scoped TensorProduct

namespace IsAzumaya

/-- An Azumaya algebra over a field is a simple ring. It is also central, by
`Algebra.IsCentral.instIsAzumaya`. -/
theorem isSimpleRing (K A : Type*) [Field K] [Ring A] [Algebra K A] [IsAzumaya K A] :
    IsSimpleRing A := by
  have : Nontrivial A := (FaithfulSMul.algebraMap_injective K A).nontrivial
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨this, fun I hI ↦ or_iff_not_imp_left.mpr fun h ↦ ?_⟩
  obtain ⟨x, hxI, hx⟩ := I.ne_bot_iff.mp h
  -- Some `K`-linear endomorphism sends `x` to `1`, and it is a sum of maps `y ↦ a * y * b`.
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_eq_one
    (LinearIndepOn.singleton (R := K) (v := id) (i := x) hx)
  obtain ⟨t, ht⟩ := (IsAzumaya.bij (R := K) (A := A)).2 (φ.smulRight 1)
  have hmem (t : A ⊗[K] Aᵐᵒᵖ) : AlgHom.mulLeftRight K A t x ∈ I := by
    induction t with
    | tmul a b =>
      rw [AlgHom.mulLeftRight_apply]
      exact I.mul_mem_right _ (I.mul_mem_left a hxI)
    | add t u ht hu => simpa using I.add_mem ht hu
  rw [Ideal.eq_top_iff_one]
  have hx1 : φ x = 1 := hφ x rfl
  simpa [ht, hx1] using hmem t

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- An algebra homomorphism from an Azumaya algebra to a finite flat algebra of the same rank is
bijective. -/
theorem bijective_of_rankAtStalk_eq [IsAzumaya R A] [Module.Finite R B] [Module.Flat R B]
    (f : A →ₐ[R] B) (h : Module.rankAtStalk (R := R) A = Module.rankAtStalk B) :
    Function.Bijective f := by
  refine Module.bijective_of_surjective_of_rankAtStalk_eq (φ := f.toLinearMap)
    ((LinearMap.surjective_iff_forall_surjective_lTensor_residueField _).mpr fun p ↦ ?_)
    fun m _ ↦ congrFun h _
  -- The fibre of `A` at `p` is simple, so `f` is injective there, between spaces of equal dimension.
  let K := p.asIdeal.ResidueField
  have := isSimpleRing K (K ⊗[R] A)
  let g : K ⊗[R] A →ₐ[K] K ⊗[R] B := Algebra.TensorProduct.map (.id K K) f
  have hrank : Module.finrank K (K ⊗[R] A) = Module.finrank K (K ⊗[R] B) := by
    have := congrFun h (PrimeSpectrum.comap (algebraMap R K) ⊥)
    simpa [← Module.rankAtStalk_baseChange] using this
  have := Module.nontrivial_of_finrank_pos (hrank ▸ Module.finrank_pos)
  have hg : ⇑(f.toLinearMap.lTensor K) = g := by
    ext z
    induction z with
    | tmul c a => simp [g]
    | add t u ht hu => simp only [map_add, ht, hu]
  rw [hg]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g.toLinearMap) hrank).mp
    g.toRingHom.injective

end IsAzumaya
