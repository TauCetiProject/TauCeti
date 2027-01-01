/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Integrality
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
import TauCeti.RingTheory.Henselian.IntegrallyClosed
import TauCeti.RingTheory.Valuation.Dominates

/-!
# Semi-invariant functions over a local ring

Let `λ` be a cocharacter of a smooth affine group `G` over a local ring `R`, and let `f` be a
parabolic semi-invariant function for `λ`. If `f` is separating over the algebraically closed
extensions of the residue field of `R`, then it is separating over all algebraically closed fields
over `R`
(`TauCeti.Cocharacter.IsParabolicSemiInvariant.isSeparatingParabolicSemiInvariant_of_isLocalRing`).

Let `L` be an algebraically closed field over `R`, and suppose that `u ∈ U(-λ)(L)` fixes `f` and is
not `1`. There is a valuation ring `V` of `L` that dominates `R`. If `V = L`, then `L` is an
extension of the residue field. Otherwise consider the conjugates `λ(a) u λ(a)⁻¹`. They fix `f`,
so they are in `G(V)` by the integrality criterion
(`TauCeti.Cocharacter.IsParabolicSemiInvariant.exists_mapValue_eq`), which uses only that `f` is
separating over the residue field of `V`. But the coordinates of `λ(a) u λ(a)⁻¹` are polynomials in
`a⁻¹`, and one of them is not constant, so it takes values outside `V`.
-/

public section

open Polynomial WithConv TauCeti TauCeti.Cocharacter IsLocalRing

universe u

namespace TauCeti.Cocharacter

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H]
  {l : H →ₐc[R] LaurentPolynomial R}

/-- **Conjugates of a unipotent point are not all integral.** Let `V` be a proper valuation subring
of an algebraically closed field `L`. If `u ∈ U(λ)(L)` is not `1`, then
for some `a ∈ Lˣ` the point `λ(a) u λ(a)⁻¹` has a coordinate outside `V`. -/
private theorem exists_conj_pointsHom_apply_notMem {L : Type*} [Field L] [IsAlgClosed L]
    [Algebra R L] {V : ValuationSubring L} (hV : V ≠ ⊤)
    {u : WithConv (H →ₐ[R] L)} (hu : u ∈ unipotent L l) (hu1 : u ≠ 1) :
    ∃ a : Lˣ, ∃ h : H, (pointsHom L l a * u * (pointsHom L l a)⁻¹).ofConv h ∉ V := by
  by_cases hRV : ∀ r, algebraMap R L r ∈ V
  swap
  · obtain ⟨r, hr⟩ := not_forall.mp hRV
    exact ⟨1, algebraMap R H r, by simpa using hr⟩
  let P : parabolic L l := ⟨u, unipotent_le_parabolic hu⟩
  have h0 (h : H) : ((extend L l P).ofConv h).coeff 0 = algebraMap R L (Coalgebra.counit h) :=
    coeff_zero_extend_of_mem_unipotent hu h
  obtain ⟨h, hh⟩ : ∃ h, u.ofConv h ≠ algebraMap R L (Coalgebra.counit h) := by
    by_contra! hc
    exact hu1 (by ext h; simpa using hc h)
  have hE1 : ((extend L l P).ofConv h).eval 1 = u.ofConv h := by
    simpa using congrArg (fun x : WithConv (H →ₐ[R] L) ↦ x.ofConv h)
      (toConv_aeval_one_comp_extend P)
  obtain ⟨b, hb⟩ : ∃ b, b ∉ V := by
    by_contra! hc
    exact hV (top_unique fun x _ ↦ hc x)
  -- The polynomial `a ↦ h(λ(a) u λ(a)⁻¹)` is not constant, so it takes the value `b`.
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root ((extend L l P).ofConv h - C b) fun hd ↦ hh <| by
    rw [← hE1, ← h0, sub_eq_iff_eq_add.mp (eq_C_of_degree_eq_zero hd)]
    simp
  replace ha : ((extend L l P).ofConv h).eval a = b := by simpa [sub_eq_zero] using ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hb (by rw [← ha, ← coeff_zero_eq_eval_zero, h0]; exact hRV _)
  refine ⟨Units.mk0 a ha0, h, ?_⟩
  rw [← toConv_aeval_unit_comp_extend P]
  simpa [ha] using hb

/-- **Separation spreads from the closed fibre.** Let `f` be a parabolic semi-invariant function for
the cocharacter `λ` of a smooth affine group over a local ring `R`. If `f` is separating over the
algebraically closed extensions of the residue field of `R`, that is, over the algebraically closed
fields `k` with a local homomorphism `R → k`, then it is separating. -/
theorem IsParabolicSemiInvariant.isSeparatingParabolicSemiInvariant_of_isLocalRing
    [IsLocalRing R] [Algebra.Smooth R H] {f : H} (hf : IsParabolicSemiInvariant l f)
    (hsep : ∀ {k : Type u} [Field k] [Algebra R k] [IsAlgClosed k] [IsLocalHom (algebraMap R k)]
      {u : WithConv (H →ₐ[R] k)}, u ∈ unipotent k l.oppositeCocharacter →
        (∀ x : WithConv (H →ₐ[R] k), (x * u).ofConv f = x.ofConv f) → u = 1) :
    IsSeparatingParabolicSemiInvariant l f := by
  refine ⟨hf, fun {L} _ _ _ u hu h ↦ ?_⟩
  obtain ⟨V, hV⟩ := ValuationSubring.exists_dominates L R
  by_contra hu1
  by_cases hVtop : V = ⊤
  · have : IsLocalHom (algebraMap R L) := ((local_hom_tfae _).out 1 5).mpr <| by
      rw [maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot,
        ValuationSubring.top_dominates_iff.mp (hVtop ▸ hV)]
    exact hu1 (hsep hu h)
  let _ : Algebra R V :=
    ((algebraMap R L).codRestrict V hV.isCenteredAt.algebraMap_mem).toAlgebra
  have : IsScalarTower R V L := .of_algebraMap_eq fun r ↦ by
    rw [RingHom.algebraMap_toAlgebra, ValuationSubring.algebraMap_apply,
      RingHom.codRestrict_apply]
  have : IsLocalHom (algebraMap R V) := ValuationSubring.dominates_iff_isLocalHom.mp hV
  have : IsLocalHom (algebraMap R (ResidueField V)) := by
    rw [IsScalarTower.algebraMap_eq R V (ResidueField V), ResidueField.algebraMap_eq]
    infer_instance
  have : IsAbsolutelyIntegrallyClosed V := .of_isIntegrallyClosed_of_isAlgClosed (K := L)
  obtain ⟨a, h₀, ha⟩ := exists_conj_pointsHom_apply_notMem hVtop hu hu1
  have hP : (pointsHom L l.oppositeCocharacter a)⁻¹ ∈ parabolic L l := by
    rw [pointsHom_oppositeCocharacter, map_inv, inv_inv]
    exact levi_le_parabolic (pointsHom_mem_levi a)
  -- The conjugates of `u` fix `f`, so the integrality criterion applies.
  obtain ⟨v, hv⟩ := hf.exists_mapValue_eq (V := V) hsep
    (conj_mem_unipotent (levi_le_parabolic (pointsHom_mem_levi a)) hu) fun x ↦ ⟨x.ofConv f, by
      rw [← mul_assoc, ← mul_assoc, hf.apply_mul_of_mem_parabolic _ hP, h,
        ← hf.apply_mul_of_mem_parabolic _ hP, mul_inv_cancel_right]
      simp⟩
  refine ha ?_
  rw [← hv]
  simp

end TauCeti.Cocharacter
