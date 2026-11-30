/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Star.Projection.Pair
public import TauCeti.Analysis.CStarAlgebra.Unitary.Polar
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.InvSqrtOneSub
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Continuity
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Sqrt.Basic

/-!
# Unitary conjugacy of nearby projections in a C⋆-algebra

To show that homotopy, Murray–von Neumann, and unitary equivalence coincide on nearby projections
(so sufficiently close projections represent the same `K₀` class in a fixed algebra, an ingredient
in proving inductive-limit continuity of `K₀`), Kato's `TauCeti.intertwiner p q` polar-normalizes
to `u = hp.projectionConjugacyUnitary hq h` for `‖p - q‖ < 1`, with
`(u : A) * p * star (u : A) = q`, `Joined 1 u`, `‖(u : A) - 1‖ ≤ √2 * ‖p - q‖`, closed unital
`𝕜'`-`⋆`-subalgebra preservation, and scalar part `1` in `Unitization ℂ A`.

## Main results

* `IsStarProjection.projectionConjugacyUnitary`,
  `IsStarProjection.continuous_projectionConjugacyUnitary`,
  `IsStarProjection.star_projectionConjugacyUnitary`,
  `IsStarProjection.exists_unitary_conjugate_mem_of_norm_sub_lt_one`,
  `IsStarProjection.exists_unitary_conjugate_of_norm_sub_lt_one`,
  `IsStarProjection.exists_unitization_unitary_conjugate_of_norm_sub_lt_one`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1966), Ch. I, §4.6.
* B. Blackadar, *Operator Algebras*, Springer (2006), §II.3.3; *K-Theory for Operator Algebras*,
  2nd ed., Cambridge Univ. Press (1998), 4.6.6.
-/

public section

open TauCeti
open scoped ContinuousFunctionalCalculus Real

namespace IsStarProjection
section
variable {A : Type*} [CStarAlgebra A] {p q : A}
/-- **Kato–Sz.-Nagy conjugating unitary** for star projections `p, q` with `‖p - q‖ < 1`, defined
as the polar unitary of `TauCeti.intertwiner p q`. -/
noncomputable def projectionConjugacyUnitary (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : ‖p - q‖ < 1) : unitary A :=
  let _ := CStarAlgebra.spectralOrder A; let _ := CStarAlgebra.spectralOrderedRing A
  (hp.isIdempotentElem.isUnit_intertwiner hq.isIdempotentElem h).unit.polarUnitary
/-- Functional-calculus formula for `IsStarProjection.projectionConjugacyUnitary`. -/
theorem coe_projectionConjugacyUnitary (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : ‖p - q‖ < 1) : (hp.projectionConjugacyUnitary hq h : A) =
      intertwiner p q * cfc (fun x : ℝ ↦ (√x)⁻¹) (1 - (p - q) ^ 2) := by
  let _ := CStarAlgebra.spectralOrder A; let _ := CStarAlgebra.spectralOrderedRing A
  rw [projectionConjugacyUnitary, Units.coe_polarUnitary_eq_mul_cfc_inv_sqrt, IsUnit.unit_spec,
    hp.star_intertwiner_mul_intertwiner hq]
/-- The Kato–Sz.-Nagy unitary of a projection `p` with itself is `1`. -/
@[simp] theorem projectionConjugacyUnitary_self (hp : IsStarProjection p) (h : ‖p - p‖ < 1) :
    hp.projectionConjugacyUnitary hp h = 1 := by
  let _ := CStarAlgebra.spectralOrder A; let _ := CStarAlgebra.spectralOrderedRing A
  have hunit :
      (hp.isIdempotentElem.isUnit_intertwiner hp.isIdempotentElem h).unit = 1 :=
    Units.ext <| by simp [hp.isIdempotentElem.intertwiner_self]
  rw [projectionConjugacyUnitary, hunit, Units.polarUnitary_one]
/-- Swapping `p` and `q` takes `IsStarProjection.projectionConjugacyUnitary` to its adjoint. -/
@[simp] theorem star_projectionConjugacyUnitary (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : ‖p - q‖ < 1) :
    star (hp.projectionConjugacyUnitary hq h) =
      hq.projectionConjugacyUnitary hp (norm_sub_rev p q ▸ h) := by
  let _ := CStarAlgebra.spectralOrder A; let _ := CStarAlgebra.spectralOrderedRing A
  rw [projectionConjugacyUnitary, projectionConjugacyUnitary, ← Units.polarUnitary_star]
  congr 1; ext; simp [hp.star_intertwiner hq]
/-- Joint continuity of `IsStarProjection.projectionConjugacyUnitary` on pairs of star projections
at distance strictly less than `1`. -/
theorem continuous_projectionConjugacyUnitary :
    Continuous fun x : {x : A × A // IsStarProjection x.1 ∧ IsStarProjection x.2 ∧
      ‖x.1 - x.2‖ < 1} ↦ x.property.1.projectionConjugacyUnitary x.property.2.1 x.property.2.2 := by
  let _ := CStarAlgebra.spectralOrder A; let _ := CStarAlgebra.spectralOrderedRing A
  refine Units.continuous_polarUnitary.comp <|
    (Units.isOpenEmbedding_val (R := A)).isEmbedding.continuous_iff.2 ?_
  simp only [Function.comp_def, IsUnit.unit_spec, intertwiner_def]
  fun_prop
/-- `hp.projectionConjugacyUnitary hq h` belongs to every closed unital `𝕜'`-`⋆`-subalgebra
(for any scalar monoid `𝕜'` over `ℝ`) containing `p` and `q`. -/
theorem projectionConjugacyUnitary_mem {𝕜' S : Type*} [Monoid 𝕜'] [MulAction 𝕜' A] [SetLike S A]
    [SubringClass S A] [SMul ℝ 𝕜'] [IsScalarTower ℝ 𝕜' A] [SMulMemClass S 𝕜' A] [StarMemClass S A]
    {s : S} [IsClosed (s : Set A)] (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : ‖p - q‖ < 1) (hp_mem : p ∈ s) (hq_mem : q ∈ s) :
    (hp.projectionConjugacyUnitary hq h : A) ∈ s := by
  let _ := CStarAlgebra.spectralOrder A; let _ := CStarAlgebra.spectralOrderedRing A
  rw [projectionConjugacyUnitary]; exact Units.polarUnitary_mem (𝕜' := 𝕜') _ <| by
    rw [IsUnit.unit_spec]; exact intertwiner_mem hp_mem hq_mem
/-- Unital `⋆`-ring homomorphisms preserve `IsStarProjection.projectionConjugacyUnitary`. -/
theorem map_projectionConjugacyUnitary {B F : Type*} [CStarAlgebra B] [FunLike F A B]
    [RingHomClass F A B] [StarHomClass F A B] (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : ‖p - q‖ < 1) (φ : F) (hφ : ‖φ p - φ q‖ < 1) :
    φ (hp.projectionConjugacyUnitary hq h : A) =
      (((hp.map φ).projectionConjugacyUnitary (hq.map φ) hφ : unitary B) : B) := by
  let _ := CStarAlgebra.spectralOrder A; let _ := CStarAlgebra.spectralOrderedRing A
  let _ := CStarAlgebra.spectralOrder B; let _ := CStarAlgebra.spectralOrderedRing B
  set u := (hp.isIdempotentElem.isUnit_intertwiner hq.isIdempotentElem h).unit
  have hu' : ((hp.map φ).isIdempotentElem.isUnit_intertwiner
      (hq.map φ).isIdempotentElem hφ).unit = Units.map (φ : A →* B) u := Units.ext <| by
    simp only [u, Units.coe_map, MonoidHom.coe_ofClass, IsUnit.unit_spec, map_intertwiner]
  rw [projectionConjugacyUnitary, projectionConjugacyUnitary, hu']
  exact (u.coe_polarUnitary_map φ).symm
/-- Intertwining identity `q * u = u * p` for `IsStarProjection.projectionConjugacyUnitary`. -/
theorem mul_projectionConjugacyUnitary_eq_projectionConjugacyUnitary_mul
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : ‖p - q‖ < 1) :
    q * (hp.projectionConjugacyUnitary hq h : A) =
      (hp.projectionConjugacyUnitary hq h : A) * p := by
  let _ := CStarAlgebra.spectralOrder A; let _ := CStarAlgebra.spectralOrderedRing A
  have hp' := hp.isIdempotentElem; have hq' := hq.isIdempotentElem
  rw [projectionConjugacyUnitary]; refine Units.mul_polarUnitary_eq_polarUnitary_mul _
    (by simpa using (hp'.intertwiner_mul hq').symm)
    (by simpa [hp.star_intertwiner hq] using hq'.intertwiner_mul hp')
/-- Conjugating `p` by `hp.projectionConjugacyUnitary hq h` yields `q`. -/
@[simp] theorem conjugate_projectionConjugacyUnitary (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : ‖p - q‖ < 1) :
    (hp.projectionConjugacyUnitary hq h : A) * p * star (hp.projectionConjugacyUnitary hq h : A) =
      q := by
  rw [← hp.mul_projectionConjugacyUnitary_eq_projectionConjugacyUnitary_mul hq h, mul_assoc,
    Unitary.mul_star_self_of_mem (hp.projectionConjugacyUnitary hq h).property, mul_one]
/-- Distance bound `‖(u : A) - 1‖ ≤ √2 * ‖p - q‖` for `u = hp.projectionConjugacyUnitary hq h`. -/
theorem norm_projectionConjugacyUnitary_sub_one_le (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : ‖p - q‖ < 1) :
    ‖(hp.projectionConjugacyUnitary hq h : A) - 1‖ ≤ √2 * ‖p - q‖ := by
  let _ := CStarAlgebra.spectralOrder A; let _ := CStarAlgebra.spectralOrderedRing A
  set u := hp.projectionConjugacyUnitary hq h; set z := intertwiner p q
  set a := 1 - (p - q) ^ 2; set w := cfc (fun x : ℝ ↦ (√x)⁻¹) a
  have hd : IsSelfAdjoint (p - q) := hp.isSelfAdjoint.sub hq.isSelfAdjoint
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    rw [← hp.star_intertwiner_mul_intertwiner hq]
    exact star_mul_self_nonneg _
  have hw_sa : IsSelfAdjoint w := cfc_predicate _ a
  have hstar_z_comm_w : star z * w = w * star z := by
    simpa only [star_mul, hw_sa.star_eq, z, a, w] using congrArg star
      ((hp.isIdempotentElem.commute_intertwiner_one_sub_sub_sq
        hq.isIdempotentElem).symm.cfc_real (fun x : ℝ ↦ (√x)⁻¹)).eq
  have haw : a * w = CFC.sqrt a := by
    have hd2_sa : IsSelfAdjoint ((p - q) ^ 2) := hd.pow 2
    have hd2_norm : ‖(p - q) ^ 2‖ < 1 := TauCeti.norm_pow_lt_one h two_ne_zero
    have hc_inv : ContinuousOn (fun x : ℝ ↦ (√x)⁻¹)
        ((fun t : ℝ ↦ 1 - t) '' spectrum ℝ ((p - q) ^ 2)) :=
      ContinuousOn.inv₀ (by fun_prop) <| by
        rintro _ ⟨t, ht, rfl⟩
        have hle := spectrum.norm_le_norm_of_mem ht; rw [Real.norm_eq_abs] at hle
        exact (Real.sqrt_pos.2 (by linarith [le_abs_self t])).ne'
    have h1 : cfc (fun t : ℝ ↦ (√(1 - t))⁻¹) ((p - q) ^ 2) = w := by
      have heq := cfc_comp (fun x : ℝ ↦ (√x)⁻¹) (fun t : ℝ ↦ 1 - t) ((p - q) ^ 2)
        hd2_sa hc_inv (by fun_prop)
      rwa [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) ((p - q) ^ 2),
        cfc_const_one ℝ _, cfc_id' ℝ _ hd2_sa] at heq
    have h2 : cfc (fun t : ℝ ↦ √(1 - t)) ((p - q) ^ 2) = CFC.sqrt a := by
      rw [CFC.sqrt_eq_real_sqrt _ ha_nonneg, cfcₙ_eq_cfc]
      have heq := cfc_comp (fun x : ℝ ↦ √x) (fun t : ℝ ↦ 1 - t) ((p - q) ^ 2)
        hd2_sa (by fun_prop) (by fun_prop)
      rwa [cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ t) ((p - q) ^ 2),
        cfc_const_one ℝ _, cfc_id' ℝ _ hd2_sa] at heq
    rw [((Commute.refl a).cfc_real (fun x : ℝ ↦ (√x)⁻¹)).eq.symm]
    change w * a = CFC.sqrt a
    rw [← h1, ← h2]
    exact TauCeti.cfc_inv_sqrt_one_sub_mul_one_sub hd2_sa hd2_norm
  have hu_add : (u : A) + star (u : A) = 2 * CFC.sqrt a := by
    rw [hp.coe_projectionConjugacyUnitary hq h, star_mul, hw_sa.star_eq, ← hstar_z_comm_w,
      ← add_mul, hp.intertwiner_add_star_intertwiner hq, mul_assoc, haw]
  have hstar_sub : star ((u : A) - 1) * ((u : A) - 1) = (2 : ℝ) • (1 - CFC.sqrt a) := by
    have hsq_sub : star ((u : A) - 1) * ((u : A) - 1) = (2 : A) - ((u : A) + star (u : A)) := by
      simp only [star_sub, star_one, sub_mul, mul_sub, mul_one, one_mul,
        Unitary.star_mul_self_of_mem u.property, ← one_add_one_eq_two]; abel
    rw [hsq_sub, hu_add, smul_sub, Algebra.smul_def, Algebra.smul_def, map_ofNat, mul_one]
  have ha_sub : ‖a - 1‖ ≤ ‖p - q‖ ^ 2 := by
    rw [show a - 1 = -((p - q) ^ 2) by simp [a], norm_neg, sq]
    exact (norm_mul_le _ _).trans_eq (sq _).symm
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [sq, ← CStarRing.norm_star_mul_self, hstar_sub, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_sub_rev, mul_pow, Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((CFC.norm_sqrt_sub_one_le ha_nonneg).trans ha_sub)
    (by positivity))
/-- `hp.projectionConjugacyUnitary hq h` lies in the path component of `1` in `unitary A`. -/
theorem joined_one_projectionConjugacyUnitary (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : ‖p - q‖ < 1) : Joined 1 (hp.projectionConjugacyUnitary hq h) :=
  Unitary.joined 1 _ ((hp.norm_projectionConjugacyUnitary_sub_one_le hq h).trans_lt <| by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2])
/-- **Unitary conjugacy in a closed unital `⋆`-subalgebra**: `p, q ∈ s` with `‖p - q‖ < 1` are
conjugate by `u : unitary A` in `s` with `Joined 1 u` and `‖(u : A) - 1‖ ≤ √2 * ‖p - q‖`. -/
theorem exists_unitary_conjugate_mem_of_norm_sub_lt_one {𝕜' S : Type*} [Monoid 𝕜'] [MulAction 𝕜' A]
    [SetLike S A] [SubringClass S A] [SMul ℝ 𝕜'] [IsScalarTower ℝ 𝕜' A] [SMulMemClass S 𝕜' A]
    [StarMemClass S A] {s : S} [IsClosed (s : Set A)] (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hp_mem : p ∈ s) (hq_mem : q ∈ s) (h : ‖p - q‖ < 1) :
    ∃ u : unitary A, (u : A) ∈ s ∧ Joined 1 u ∧ (u : A) * p * star (u : A) = q ∧
      ‖(u : A) - 1‖ ≤ √2 * ‖p - q‖ :=
  ⟨_, hp.projectionConjugacyUnitary_mem (𝕜' := 𝕜') hq h hp_mem hq_mem,
    hp.joined_one_projectionConjugacyUnitary hq h, hp.conjugate_projectionConjugacyUnitary hq h,
    hp.norm_projectionConjugacyUnitary_sub_one_le hq h⟩
/-- **Unitary conjugacy of nearby projections**: `p, q` with `‖p - q‖ < 1` are conjugate by
`u : unitary A` with `Joined 1 u` and `‖(u : A) - 1‖ ≤ √2 * ‖p - q‖`. -/
theorem exists_unitary_conjugate_of_norm_sub_lt_one (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : ‖p - q‖ < 1) :
    ∃ u : unitary A, Joined 1 u ∧ (u : A) * p * star (u : A) = q ∧
      ‖(u : A) - 1‖ ≤ √2 * ‖p - q‖ :=
  ⟨_, hp.joined_one_projectionConjugacyUnitary hq h, hp.conjugate_projectionConjugacyUnitary hq h,
    hp.norm_projectionConjugacyUnitary_sub_one_le hq h⟩
end
/-- If star projections `p, q : Unitization ℂ A` with `‖p - q‖ < 1` satisfy `p.fst = q.fst`, then
`(hp.projectionConjugacyUnitary hq h : Unitization ℂ A).fst = 1`. -/
theorem fst_projectionConjugacyUnitary_eq_one {A : Type*} [NonUnitalCStarAlgebra A]
    {p q : Unitization ℂ A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : ‖p - q‖ < 1) (hfst : p.fst = q.fst) :
    (hp.projectionConjugacyUnitary hq h : Unitization ℂ A).fst = 1 := by
  let _ := CStarAlgebra.spectralOrder (Unitization ℂ A)
  let _ := CStarAlgebra.spectralOrderedRing (Unitization ℂ A)
  rw [projectionConjugacyUnitary]; refine Units.fst_polarUnitary_eq_one ?_
  rw [IsUnit.unit_spec, ← Unitization.fstHom_apply ℂ A, map_intertwiner,
    Unitization.fstHom_apply, Unitization.fstHom_apply, ← hfst]
  exact (hp.isIdempotentElem.map (Unitization.fstHom ℂ A)).intertwiner_self
/-- **Unitary conjugacy of nearby projections (non-unital)**: `p, q` (`‖p - q‖ < 1`) are conjugate
in `Unitization ℂ A` by `u` with `fst = 1`, `Joined 1 u`, and `‖(u : _) - 1‖ ≤ √2 * ‖p - q‖`. -/
theorem exists_unitization_unitary_conjugate_of_norm_sub_lt_one {A : Type*}
    [NonUnitalCStarAlgebra A] {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : ‖p - q‖ < 1) :
    ∃ u : unitary (Unitization ℂ A), (u : Unitization ℂ A).fst = 1 ∧ Joined 1 u ∧
      (u : Unitization ℂ A) * (p : Unitization ℂ A) * star (u : Unitization ℂ A) =
        (q : Unitization ℂ A) ∧ ‖(u : Unitization ℂ A) - 1‖ ≤ √2 * ‖p - q‖ := by
  let ι := Unitization.inrNonUnitalStarAlgHom ℂ A; have hp' := hp.map ι; have hq' := hq.map ι
  have hnorm : ‖(p : Unitization ℂ A) - (q : Unitization ℂ A)‖ = ‖p - q‖ := by
    rw [← Unitization.inr_sub, Unitization.norm_inr]
  exact ⟨_, hp'.fst_projectionConjugacyUnitary_eq_one hq' (hnorm.symm ▸ h) (by simp [ι]),
    hp'.joined_one_projectionConjugacyUnitary hq' (hnorm.symm ▸ h),
    hp'.conjugate_projectionConjugacyUnitary hq' (hnorm.symm ▸ h),
    (hp'.norm_projectionConjugacyUnitary_sub_one_le hq' (hnorm.symm ▸ h)).trans_eq
      (congrArg _ hnorm)⟩
end IsStarProjection
