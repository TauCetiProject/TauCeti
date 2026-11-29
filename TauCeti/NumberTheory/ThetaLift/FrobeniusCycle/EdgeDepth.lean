/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Parahoric
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Module.Submodule.Pointwise
import TauCeti.RingTheory.MvPolynomial.GaussFiltration

/-!
# Residue depth of Frobenius-cycle edge restrictions

In characteristic `p`, the parahoric action preserves the minimum depth of a form. Thus to
check a minimum depth for all translates, it suffices to check inverse coset representatives.
If the depth-scaled edge coordinates are all in `w^j 𝔪`, the unscaled shallow coordinates
vanish in the residue field. This bounds the possible reductions by the deep-forms space
at each origin, which is used to count elementary divisors of edge restrictions.

The edge restriction and its depth test follow
`New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd` in
`New/UpperBound/ElementaryDivisors/Edges.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead1`).
-/

public section

open IsLocalRing Matrix MvPolynomial TauCeti.GeneralLinear
open scoped Pointwise

namespace TauCeti.FrobeniusCycle

variable {W R : Type*} [CommRing W] [IsLocalRing W] [CommRing R] {N k n r : ℕ}
  (T : FrobeniusCycle W R N)

/-- When `p` vanishes, parahoric substitution preserves the condition that a polynomial
has no terms of depth below `d`. -/
theorem coeff_twistedAction_eq_zero_of_depth_lt_of_mem_parahoric
    (hp : (T.p : R) = 0) {g : GL (Fin k) W}
    (hg : g ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W))
    {f : MvPolynomial (Fin k × ZMod N) R} {d : ℕ}
    (hf : ∀ β, T.depth r β < d → f.coeff β = 0) {β : Fin k × ZMod N →₀ ℕ}
    (hβ : T.depth r β < d) : (T.twistedAction g f).coeff β = 0 := by
  -- The filtration for the scalar 0 expresses exact vanishing in positive filtration levels.
  let c : Fin k × ZMod N → ℝ := fun x ↦ if T.IsDeep r x then 1 else 0
  let G := gaussFiltration (adicFiltration (0 : R)) c
  have hweight (α : Fin k × ZMod N →₀ ℕ) : α.weight c = (T.depth r α : ℝ) := by
    simp only [Finsupp.weight_apply, depth_apply, c, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  have hfil : ∀ (a : ℝ) (z : R), z ∈ adicFiltration 0 a ↔ (0 < a → z = 0) := by
    intro a z
    by_cases ha : 0 < a
    · simp [ha, zero_pow (Nat.ceil_pos.mpr ha).ne']
    · simp [ha, Nat.ceil_eq_zero.mpr (le_of_not_gt ha)]
  have hfg : f ∈ G d := by
    rw [mem_gaussFiltration_iff]
    intro α
    rw [hfil, hweight]
    exact fun ha ↦ hf α (by exact_mod_cast (sub_pos.mp ha))
  have hX (x : Fin k × ZMod N) : T.twistedAction g (X x) ∈ G (c x) := by
    obtain ⟨j, s⟩ := x
    rw [twistedAction_X]
    refine sum_mem fun i _ ↦ ?_
    rw [smul_eq_C_mul, C_mul_X_eq_monomial]
    apply monomial_mem_gaussFiltration
    rw [hfil, Finsupp.weight_single, one_nsmul]
    intro hlt
    have hi : ¬ T.IsDeep r (i, s) := by
      intro hi
      simp only [c, ite_eq_left hi] at hlt
      split_ifs at hlt <;> norm_num at hlt
    have hj : T.IsDeep r (j, s) := by
      by_contra hj
      simp only [c, ite_eq_right hj, ite_eq_right hi] at hlt
      simp at hlt
    have hd := T.p_dvd_letterMatrix_of_mem_parahoricSubgroup hg
      (i := i) (j := j) (s := s) (by
        simp only [isDeep_iff] at hi hj
        rw [twoBlockLabel_lt_iff, twoBlockLabel_lt_iff]
        grind)
    rwa [hp, zero_dvd_iff] at hd
  have hC {a : ℝ} {z : R} (hz : z ∈ adicFiltration 0 a) :
      algebraMap R (MvPolynomial (Fin k × ZMod N) R) z ∈ G a :=
    C_mem_gaussFiltration hz
  have hg' := (algHom_sub_mem_of_mem_gaussFiltration (T.twistedAction g) G
    (antitone_gaussFiltration (antitone_adicFiltration 0)) hfg hX (T.twistedAction g)
    (le_refl (0 : ℝ)) (fun x ↦ by rw [sub_self]; exact zero_mem _) hC).1
  exact (hfil _ _).mp (mem_gaussFiltration_iff.mp hg' β)
    (by rw [hweight]; exact sub_pos.mpr (by exact_mod_cast hβ))

/-- When `p` vanishes, a form is deep precisely when its translates by inverse representatives
of the left parahoric cosets have no coefficients below that depth. -/
theorem mem_deepForms_iff_of_coset_surjective (hp : (T.p : R) = 0) {E : Type*}
    (g : E → GL (Fin k) W)
    (hg : Function.Surjective (fun e ↦ QuotientGroup.mk (g e)⁻¹ : E →
      GL (Fin k) W ⧸ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W)))
    {F : Exponent N k n → R} {d : ℕ} : F ∈ T.deepForms k n r d ↔
      ∀ e β, T.depth r β.val < d → (T.letterRep n (g e) *ᵥ F) β = 0 := by
  rw [T.mem_deepForms_iff]
  refine ⟨fun h e ↦ h (g e), fun h γ β hβ ↦ ?_⟩
  -- Inverting left cosets lets the parahoric act after the chosen edge translate.
  obtain ⟨e, he⟩ := hg (QuotientGroup.mk γ⁻¹)
  have hpar : γ * (g e)⁻¹ ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W) := by
    simpa only [inv_inv] using QuotientGroup.eq.mp he.symm
  let G := T.letterRep n (g e) *ᵥ F
  have hG (α : Fin k × ZMod N →₀ ℕ) (hα : T.depth r α < d) :
      (formToMvPolynomial G).coeff α = 0 := by
    by_cases ha : ∀ s, ∑ b, α (b, s) = n
    · simpa only [coeff_formToMvPolynomial G (⟨α, ha⟩ : Exponent N k n)] using
        h e ⟨α, ha⟩ hα
    · exact coeff_formToMvPolynomial_eq_zero G ha
  have hz := T.coeff_twistedAction_eq_zero_of_depth_lt_of_mem_parahoric hp hpar hG hβ
  simpa only [twistedAction_formToMvPolynomial, coeff_formToMvPolynomial, G,
    mulVec_mulVec, ← map_mul, inv_mul_cancel_right] using hz

/-- If the weighted edge coordinates lie in `w^j 𝔪`, the reduction at each origin consists
of deep forms of depth `j + 1`. The hypothesis on edges asks for coverage of every parahoric
coset at every origin, not for distinct representatives. -/
theorem residue_mem_deepForms_of_edge_restrictions [IsLocalRing R]
    (hw : IsLeftRegular T.w)
    {E X : Type*} {src : E → X} {g : E → GL (Fin k) W}
    (hcover : Function.Surjective (fun e ↦ (src e, QuotientGroup.mk (g e)⁻¹) : E →
      X × (GL (Fin k) W ⧸ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W))))
    {F : X → Exponent N k n → R} {j : ℕ}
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
    rw [map_letterRep, ← RingHom.map_mulVec, residue_eq_zero_iff]
    have h := hF e.val β
    rw [e.property] at h
    obtain ⟨y, hy, hy'⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp h
    obtain ⟨z, hz⟩ := hdvd
    have hmul : T.w ^ T.depth r β.val * (z * y) =
        T.w ^ T.depth r β.val * (T.letterRep n (gₓ e) *ᵥ F x) β := by
      simpa only [smul_eq_mul, hz, mul_assoc, gₓ] using hy'
    exact (hw.pow _ hmul) ▸ (maximalIdeal R).mul_mem_left z hy
  by_cases hp : (S.p : ResidueField R) = 0
  · apply (S.mem_deepForms_iff_of_coset_surjective hp gₓ hs).mpr
    intro e β hβ
    rw [map_depth] at hβ
    exact hzero e β (pow_dvd_pow T.w (Nat.le_of_lt_succ hβ))
  · -- If the scale is a unit, the edge test forces every coordinate to reduce to zero.
    have huw : IsUnit T.w := by
      have hp' : (T.p : R) ∉ maximalIdeal R := by
        simpa only [S, map_p, ← map_natCast (residue R), residue_eq_zero_iff] using hp
      rw [mem_maximalIdeal, mem_nonunits_iff, not_not, ← T.w_sq] at hp'
      exact (isUnit_pow_iff two_ne_zero).mp hp'
    obtain ⟨e, _⟩ := hs (QuotientGroup.mk 1)
    have hz : S.letterRep n (gₓ e) *ᵥ (residue R ∘ F x) = 0 :=
      funext fun β ↦ hzero e β (huw.pow _).dvd
    have hred := congrArg (fun v ↦ S.letterRep n (gₓ e)⁻¹ *ᵥ v) hz
    simp only [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec, mulVec_zero] at hred
    have hred' : (fun β ↦ residue R (F x β)) = 0 := hred
    rw [hred']
    exact (S.deepForms k n r (j + 1)).zero_mem

end TauCeti.FrobeniusCycle
