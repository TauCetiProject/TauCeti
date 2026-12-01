/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
import TauCeti.NumberTheory.NumberField.CMField.SignPrescription

/-!
# Compatibility of the archimedean phase with CM idele norms

To prescribe an unramified splitting character, the archimedean phase must be trivial on
products of principal ideles and CM idele norms whose finite parts are integral units.
For exact finite norm cancellation of a real principal element, the phase identity follows from
Hilbert reciprocity (`TauCeti.CMType.prod_phase_eq_one_of_finite_norm`). In the integral-unit case,
assume that every root of unity is the conjugate quotient of a global unit whose CM-type embedding
product is one. Dividing by this global unit makes the principal element real without changing
its phase. Surjectivity of the norm onto conjugation-fixed integral finite idele units then
reduces the calculation to exact cancellation. Finally, the archimedean coordinates of the CM
norm contribute no phase, since they are positive real numbers.

See O. T. O'Meara, *Introduction to Quadratic Forms*, §71, for Hilbert reciprocity. The
integral-unit argument follows `New.prod_div_norm_eq_one_of_mem_idelesUnitOff` in
`grh/src/Lib/ClassField/Global/CMSplittingCharacters.lean` of lsernau/grh-lean (revision `72fead1`).
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField NumberField.InfinitePlace
  TauCeti.GlobalNumberFields FiniteAdeleRing
open TauCeti.NumberField.IsCMField
  (isOfFinOrder_div_complexConj_of_principal_mul_norm_mem_integralUnits)
open scoped NumberField NumberField.AdeleRing AdeleGaloisAction ComplexConjugate

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation "F" => maximalRealSubfield E

/-- The phases of a real principal element multiply to one if its finite product with a CM idele
norm is an integral unit and the norm is surjective onto conjugation-fixed integral units. -/
private theorem prod_phase_algebraMap_eq_one_of_principal_mul_norm_mem_integralUnits (Φ : CMType E)
    (hNorm : ∀ u : (integralAdeles (𝓞 E) E)ˣ, star u = u → ∃ v, star v * v = u)
    (a : Fˣ) (z : 𝔸ᶠ[E]ˣ)
    (hu : unitEmbedding (𝓞 E) E (Units.map (algebraMap F E).toMonoidHom a) *
      (z * star z) ∈ integralUnits (𝓞 E) E) :
    ∏ w : InfinitePlace E, Φ.embedding w (algebraMap F E (a : F)) /
      ‖Φ.embedding w (algebraMap F E (a : F))‖ = 1 := by
  let u := unitEmbedding (𝓞 E) E (Units.map (algebraMap F E).toMonoidHom a) * (z * star z)
  have hstar : star u = u := by
    have ha : Units.map (complexConj E).toMonoidHom (Units.map (algebraMap F E).toMonoidHom a) =
        Units.map (algebraMap F E).toMonoidHom a := Units.ext (by
      rw [Units.coe_map, Units.coe_map, MulEquiv.coe_toMonoidHom,
        RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
      exact (complexConj E).commutes (a : F))
    simp only [u, star_mul, star_star, star_unitEmbedding, ha, mul_comm]
  rw [← range_units_map_val_eq_integralUnits] at hu
  let f := Units.map (integralAdeles (𝓞 E) E).val.toRingHom.toMonoidHom
  obtain ⟨u₀, hu₀ : f u₀ = u⟩ := hu
  have hf (v : (integralAdeles (𝓞 E) E)ˣ) : f (star v) = star (f v) := by
    apply Units.ext
    simp only [f, Units.coe_map, Units.coe_star]
    exact coe_star_integralAdeles (v : integralAdeles (𝓞 E) E)
  have hfix : star u₀ = u₀ := by
    have hf_inj : Function.Injective f := Units.map_injective
      (f := (integralAdeles (𝓞 E) E).val.toRingHom.toMonoidHom) Subtype.val_injective
    apply hf_inj
    rw [hf, hu₀, hstar]
  obtain ⟨v, hv⟩ := hNorm u₀ hfix
  have hv' : star (f v) * f v = u := by
    simpa only [map_mul, hf, hu₀] using congrArg f hv
  apply Φ.prod_phase_eq_one_of_finite_norm a (z / f v)
  have hone : unitEmbedding (𝓞 E) E (Units.map (algebraMap F E).toMonoidHom a) *
      (z / f v) * star (z / f v) = 1 := by
    rw [star_div, mul_assoc, div_mul_div_comm, mul_comm (f v), hv', ← mul_div_assoc]
    exact div_self' u
  simpa only [Units.val_mul, Units.coe_star, unitEmbedding_apply, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_one] using
    congrArg (fun t : 𝔸ᶠ[E]ˣ ↦ (t : 𝔸ᶠ[E])) hone

/-- The phases of the principal factor multiply to one if its finite product with a CM norm is an
integral unit, under integral norm surjectivity and the global-unit condition. -/
private theorem prod_phase_unitEmbedding_eq_one_of_principal_mul_norm_mem_integralUnits
    (Φ : CMType E)
    (hNorm : ∀ u : (integralAdeles (𝓞 E) E)ˣ, star u = u → ∃ v, star v * v = u)
    (hroots : ∀ x : E, IsOfFinOrder x → ∃ δ : (𝓞 E)ˣ,
      (δ : E) / complexConj E (δ : E) = x ∧ ∏ w : InfinitePlace E, Φ.embedding w (δ : E) = 1)
    (a : Eˣ) (z : 𝔸ᶠ[E]ˣ)
    (hu : unitEmbedding (𝓞 E) E a * (z * star z) ∈ integralUnits (𝓞 E) E) :
    ∏ w : InfinitePlace E, Φ.embedding w (a : E) / ‖Φ.embedding w (a : E)‖ = 1 := by
  have ht :=
    isOfFinOrder_div_complexConj_of_principal_mul_norm_mem_integralUnits a z hu
  obtain ⟨δ, hδ, hΦ⟩ := hroots _ ht
  let δ' : Eˣ := Units.map (algebraMap (𝓞 E) E).toMonoidHom δ
  have hδ₀ : (δ : E) ≠ 0 := δ'.ne_zero
  have ha₀ : complexConj E (a : E) ≠ 0 := (map_ne_zero (complexConj E)).2 a.ne_zero
  have hfix : complexConj E ((a / δ' : Eˣ) : E) = (a / δ' : Eˣ) := by
    simp only [Units.val_div_eq_div_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, δ', map_div₀]
    exact ((div_eq_div_iff_div_eq_div' ha₀ hδ₀).mp hδ.symm).symm
  let b₀ : F := ⟨(a / δ' : Eˣ), (complexConj_eq_self_iff E _).mp hfix⟩
  let b : Fˣ := Units.mk0 b₀ (fun h ↦ (a / δ').ne_zero (congrArg Subtype.val h))
  have hb : Units.map (algebraMap F E).toMonoidHom b = a / δ' := by
    apply Units.ext
    dsimp only [b]
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_mk0]
    rw [Subfield.algebraMap_ofSubfield]
    rfl
  have hmem : unitEmbedding (𝓞 E) E (Units.map (algebraMap F E).toMonoidHom b) *
      (z * star z) ∈ integralUnits (𝓞 E) E := by
    rw [hb, map_div, div_mul_eq_mul_div]
    exact (integralUnits (𝓞 E) E).div_mem hu
      (unitEmbedding_map_algebraMap_mem_integralUnits δ)
  have hphase :=
    Φ.prod_phase_algebraMap_eq_one_of_principal_mul_norm_mem_integralUnits hNorm b z hmem
  have hbδ : a = δ' * Units.map (algebraMap F E).toMonoidHom b := by rw [hb, mul_div_cancel]
  rw [hbδ]
  simp only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    δ', map_mul, norm_mul, Complex.ofReal_mul, mul_div_mul_comm, Finset.prod_mul_distrib, hphase,
    mul_one]
  rw [Finset.prod_div_distrib, ← Complex.ofReal_prod, ← norm_prod, hΦ]
  simp

/-- Reading conjugation on an idele through any CM-type completion embedding gives complex
conjugation. -/
private theorem completionEmbedding_ideleInfiniteCoord_complexConj (Φ : CMType E)
    (w : InfinitePlace E) (y : IdeleGroup (𝓞 E) E) :
    Φ.completionEmbedding w (w.ideleInfiniteCoord (complexConj E • y)) =
      conj (Φ.completionEmbedding w (w.ideleInfiniteCoord y)) := by
  simp only [coe_ideleInfiniteCoord, coe_idele_smul, adeleGaloisAction_fst,
    infiniteAdeleGaloisAction_apply, ← infiniteAdeleConj_def, infiniteAdeleConj_apply,
    completionEmbedding_star_apply]

/-- The archimedean phase of a principal idele times an extended CM idele norm is one whenever
its finite part is an integral unit and two hypotheses hold: the norm on integral finite idele
units is surjective onto the conjugation-fixed units, and every root of unity is the quotient of
a global unit by its conjugate with CM-type embedding product one. -/
theorem prod_phase_eq_one_of_principal_mul_norm_mem_integralUnits (Φ : CMType E)
    (hNorm : ∀ u : (integralAdeles (𝓞 E) E)ˣ, star u = u → ∃ v, star v * v = u)
    (hroots : ∀ x : E, IsOfFinOrder x → ∃ δ : (𝓞 E)ˣ,
      (δ : E) / complexConj E (δ : E) = x ∧ ∏ w : InfinitePlace E, Φ.embedding w (δ : E) = 1)
    (a : Eˣ) (y : IdeleGroup (𝓞 E) E) :
    let x := IdeleGroup.unitEmbedding (𝓞 E) E a * ideleExtension F E (ideleNormMap F E y)
    IdeleGroup.toFiniteIdele (𝓞 E) E x ∈ integralUnits (𝓞 E) E →
      (∏ w : InfinitePlace E, Φ.completionEmbedding w (w.ideleInfiniteCoord x) /
        ‖(w.ideleInfiniteCoord x : w.Completion)‖) = 1 := by
  dsimp only
  intro hu
  let z := IdeleGroup.toFiniteIdele (𝓞 E) E y
  have hn : IdeleGroup.toFiniteIdele (𝓞 E) E (ideleExtension F E (ideleNormMap F E y)) =
      z * star z := Units.ext (IdeleGroup.coe_toFiniteIdele_ideleExtension_ideleNormMap y)
  rw [map_mul, IdeleGroup.toFiniteIdele_unitEmbedding, hn] at hu
  have hphase :=
    Φ.prod_phase_unitEmbedding_eq_one_of_principal_mul_norm_mem_integralUnits hNorm hroots a z hu
  rw [← hphase]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [← Φ.norm_completionEmbedding, ideleExtension_ideleNormMap_eq_mul_complexConj_smul,
    map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul,
    Φ.completionEmbedding_ideleInfiniteCoord_complexConj, Complex.mul_conj',
    ideleInfiniteCoord_unitEmbedding, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, completionEmbedding_algebraMap, ← Complex.ofReal_pow, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Complex.ofReal_mul, mul_div_mul_right _ _]
  exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr (map_ne_zero _ |>.mpr (Units.ne_zero _)))

end TauCeti.CMType
