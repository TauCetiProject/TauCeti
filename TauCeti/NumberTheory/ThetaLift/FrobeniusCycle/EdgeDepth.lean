/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Residue depth of Frobenius-cycle edge restrictions

Suppose `w^j` is nonzero and the edges at each origin cover the left parahoric cosets via
inverse representatives. If the depth-scaled edge coordinates all lie in `w^j 𝔪`, the
reductions of the origin forms have depth at least `j + 1`. This bounds the possible reductions
by the deep-forms space at each origin, which is used to count elementary divisors of edge
restrictions.

The depth test follows `New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd`,
and the inverse-coset reduction follows
`New.FrobeniusCycle.dvd_depthScaling_mulVec_of_dvd_edgeRestriction`, both in
`New/UpperBound/ElementaryDivisors/Edges.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`).
-/

public section

open IsLocalRing Matrix TauCeti.GeneralLinear
open scoped Pointwise

namespace TauCeti.FrobeniusCycle

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N k n r : ℕ}
  (T : FrobeniusCycle W R N)

/-- If `w^j ≠ 0` and the weighted edge coordinates lie in `w^j 𝔪`, the reduction at each
origin is a deep form of depth at least `j + 1`. The edge inverses must cover every left
parahoric coset at every origin; representatives need not be distinct. -/
theorem residue_mem_pi_deepForms_of_edge_restrictions [IsLocalRing R]
    {E X : Type*} {src : E → X} {g : E → GL (Fin k) W}
    (hcover : Function.Surjective (fun e ↦ (src e, QuotientGroup.mk (g e)⁻¹) : E →
      X × (GL (Fin k) W ⧸ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W))))
    {F : X → Exponent N k n → R} {j : ℕ} (hw : T.w ^ j ≠ 0)
    (hF : ∀ e β, T.w ^ T.depth r β.val * (T.letterRep n (g e) *ᵥ F (src e)) β ∈
      T.w ^ j • maximalIdeal R) :
    (fun x β ↦ residue R (F x β)) ∈ Submodule.pi Set.univ
      (fun _ : X ↦ (T.map (residue R)).deepForms k n r (j + 1)) := by
  rw [Submodule.mem_pi]
  intro x _
  let Eₓ := {e : E // src e = x}
  let gₓ (e : Eₓ) := g e.val
  have hs : Function.Surjective (fun e ↦ QuotientGroup.mk (gₓ e)⁻¹ : Eₓ →
      GL (Fin k) W ⧸ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W)) := by
    intro c
    obtain ⟨e, he⟩ := hcover (x, c)
    exact ⟨⟨e, congrArg Prod.fst he⟩, congrArg Prod.snd he⟩
  let S := T.map (residue R)
  have hzero (e : Eₓ) (β : Exponent N k n) (hdvd : T.w ^ T.depth r β.val ∣ T.w ^ j) :
      (S.letterRep n (gₓ e) *ᵥ (residue R ∘ F x)) β = 0 := by
    rw [map_letterRep, ← RingHom.map_mulVec]
    let a := (T.letterRep n (gₓ e) *ᵥ F x) β
    change residue R a = 0
    have h := hF e.val β
    rw [e.property] at h
    have hle : T.w ^ j • maximalIdeal R ≤ T.w ^ T.depth r β.val • maximalIdeal R := by
      obtain ⟨z, hz⟩ := hdvd
      rw [hz, mul_comm, ← smul_smul]
      exact Submodule.smul_le_self_of_tower _ _
    obtain ⟨y, hy, hy'⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp (hle h)
    -- If the coefficient has nonzero residue, its difference from `y` is a unit.
    by_contra ha
    have hu : IsUnit (a - y) := (residue_ne_zero_iff_isUnit _).mp (by
      rwa [map_sub, (residue_eq_zero_iff _).mpr hy, sub_zero])
    apply ne_zero_of_dvd_ne_zero hw hdvd
    apply hu.mul_left_injective
    simpa only [mul_sub, zero_mul, sub_zero, sub_eq_zero, smul_eq_mul] using hy'.symm
  by_cases hp : (S.p : ResidueField R) = 0
  · apply (S.mem_deepForms_iff_of_coset_surjective hp gₓ hs).mpr
    intro e β hβ
    rw [map_depth] at hβ
    exact hzero e β (pow_dvd_pow T.w (Nat.le_of_lt_succ hβ))
  · -- If the scale is a unit, the edge test forces every coordinate to reduce to zero.
    have hp' : residue R (T.p : R) ≠ 0 := by
      simpa only [S, map_p, map_natCast] using hp
    have huw : IsUnit T.w := (isUnit_pow_iff two_ne_zero).mp
      (T.w_sq ▸ (residue_ne_zero_iff_isUnit _).mp hp')
    obtain ⟨e, _⟩ := hs (QuotientGroup.mk 1)
    have hred : (residue R ∘ F x) = 0 :=
      Matrix.mulVec_injective_of_isUnit ((Group.isUnit (gₓ e)).map (S.letterRep n)) (by
        rw [mulVec_zero]
        exact funext fun β ↦ hzero e β (huw.pow _).dvd)
    change (residue R ∘ F x) ∈ _
    rw [hred]
    exact (S.deepForms k n r (j + 1)).zero_mem

end TauCeti.FrobeniusCycle
