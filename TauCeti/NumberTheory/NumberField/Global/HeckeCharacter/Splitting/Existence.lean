/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.CharacterExtension
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.IntegralNormOne
import TauCeti.NumberTheory.NumberField.CMField.SignPrescription
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

/-!
# Existence of splitting characters

Let `E` be a CM field with complex conjugation `x ↦ conj x` and a CM type `Φ`, which identifies the
completion `E_w` at each infinite place `w` with `ℂ` through the embedding `Φ_w`. This file
constructs a splitting character of `E` for `Φ`
(`TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting`) when `E` contains a primitive fourth
and a primitive seventh root of unity (for instance a primitive `5040`-th root of unity) and every
root of unity of `E` is `δ / conj δ` for a unit `δ` of `𝓞_E` with `∏_w Φ_w(δ) = 1`
(`TauCeti.GlobalNumberFields.HeckeCharacter.exists_isSplitting`).

The character is prescribed as the phase `x ↦ ∏_w Φ_w(x_w) / |x_w|`
(`TauCeti.CMType.idelePhase`) on the open subgroup `U` of ideles whose finite part is a unit of
`Ô`, and as `1` on the subgroup `R` of products `y · c · conj c` with `y ∈ Eˣ` and `c` an idele.
The two prescriptions agree on `U ⊓ R`
(`TauCeti.CMType.idelePhase_eq_one_of_mem_integralUnits`): for `x = y · c · conj c` in `U`, the
quotient `conj y / y` is an integral element of absolute value one at every embedding, so a root
of unity `δ / conj δ`; then `a = y · δ` is fixed by conjugation, and the finite part of
`a · c · conj c` is a unit of `Ô` fixed by conjugation, hence a norm `conj t · t` under the root
of unity hypothesis (`NumberField.IsCMField.exists_star_mul_self_eq_of_isPrimitiveRoot`). So
`a · z · conj z = 1` for the finite idele `z = c_f / t`, which forces `∏_w Φ_w(a) > 0`
(`TauCeti.NumberField.IsCMField.prod_embedding_pos_of_algebraMap_mul_mul_star_eq_one`), and the
phase of `x` is that of `∏_w Φ_w(a)`. As the circle is divisible, the character on `U` extends to
the ideles trivially on `R` (`MonoidHom.exists_domRestrict_eq_and_le_ker`); it is continuous,
since it agrees with the phase on the open subgroup `U`, and it descends to the idele class group
as `R` contains the principal ideles. Conjugation inverts it because `x · conj x ∈ R`.

## Main definitions

* `TauCeti.CMType.idelePhase Φ`: the continuous character `x ↦ ∏_w Φ_w(x_w) / |x_w|` of the
  ideles of `E`, with values in the circle.

## Main results

* `TauCeti.CMType.idelePhase_complexConj_smul`: conjugation inverts the phase.
* `TauCeti.CMType.idelePhase_eq_one_of_mem_integralUnits`: the phase is `1` at every
  `y · c · conj c` whose finite part is a unit of `Ô`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_isSplitting`: existence of a splitting
  character under the root of unity hypotheses.
* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_isSplitting_of_isPrimitiveRoot_5040`: the same
  for a CM field containing a primitive `5040`-th root of unity.

## References

* A. Weil, *On a certain type of characters of the idèle-class group of an algebraic
  number-field*, Proceedings of the international symposium on algebraic number theory, Tokyo &
  Nikko, 1955 (1956), 1–7.
* A. Raghuram, *Notes on the arithmetic of Hecke L-functions*, arXiv:2207.03399, §4.

## Attribution

The statement and the construction follow `New.nonempty_splittingChar` and
`New.prod_div_norm_eq_one_of_mem_idelesUnitOff` in
`src/Lib/ClassField/Global/CMSplittingCharacters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean). The positivity input there goes through the Artin map;
here it is the sign constraint proved with the idele Hilbert character.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.IsCMField
open IsDedekindDomain.FiniteAdeleRing
open scoped AdeleGaloisAction ComplexOrder

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace GlobalNumberFields

/-- The finite part of the conjugate of an idele is the conjugate of its finite part. -/
theorem toFiniteIdele_complexConj_smul (x : IdeleGroup (𝓞 E) E) :
    IdeleGroup.toFiniteIdele (𝓞 E) E (complexConj E • x) =
      star (IdeleGroup.toFiniteIdele (𝓞 E) E x) := by
  ext1
  simp [toFiniteIdele_smul, finiteAdeleGaloisAction_apply, ← finiteAdeleConj_def]

end GlobalNumberFields

namespace CMType

open GlobalNumberFields

variable (Φ : CMType E)

/-- At an infinite place `w`, the CM coordinate of the conjugate of an idele is the complex
conjugate of its CM coordinate. -/
theorem completionEmbedding_ideleInfiniteCoord_complexConj_smul (w : InfinitePlace E)
    (x : IdeleGroup (𝓞 E) E) :
    Φ.completionEmbedding w (w.ideleInfiniteCoord (complexConj E • x)) =
      (starRingEnd ℂ) (Φ.completionEmbedding w (w.ideleInfiniteCoord x)) := by
  have h : Completion.extensionEmbedding w (w.ideleInfiniteCoord (complexConj E • x)) =
      (starRingEnd ℂ) (Completion.extensionEmbedding w (w.ideleInfiniteCoord x)) := by
    simp only [coe_ideleInfiniteCoord, coe_idele_smul, adeleGaloisAction_fst]
    rw [infiniteAdeleGaloisAction_apply, ← infiniteAdeleConj_def, infiniteAdeleConj_apply]
    exact InfiniteAdeleRing.extensionEmbedding_star_apply _ w
  rw [completionEmbedding_def]
  split_ifs
  · exact h
  · rw [RingHom.comp_apply, RingHom.comp_apply, h, Complex.conj_conj]

omit [IsCMField E] in
/-- The **phase** `x ↦ ∏_w Φ_w(x_w) / |x_w|` of an idele `x` of the CM field `E`, read in the CM
coordinates `Φ_w : E_w → ℂ`, as a continuous character of the ideles with values in the circle. -/
noncomputable def idelePhase : IdeleGroup (𝓞 E) E →ₜ* Circle where
  toFun x := ⟨∏ w : InfinitePlace E, Φ.completionEmbedding w (w.ideleInfiniteCoord x) /
      ‖(w.ideleInfiniteCoord x : w.Completion)‖, by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm, norm_prod, norm_div, Φ.norm_completionEmbedding,
      Complex.norm_real, norm_norm]
    exact Finset.prod_eq_one fun w _ ↦
      div_self (norm_ne_zero_iff.mpr (w.ideleInfiniteCoord x).ne_zero)⟩
  map_one' := by ext; simp
  map_mul' x y := by
    ext
    change _ = (_ : ℂ) * _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp only [map_mul, Units.val_mul, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_finsetProd _ fun w _ ↦ ?_) _
    have hc : Continuous fun x : IdeleGroup (𝓞 E) E ↦ (w.ideleInfiniteCoord x : w.Completion) :=
      Units.continuous_val.comp (continuous_ideleInfiniteCoord w)
    exact ((Φ.continuous_completionEmbedding w).comp hc).div
      (Complex.continuous_ofReal.comp (continuous_norm.comp hc)) fun x ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (w.ideleInfiniteCoord x).ne_zero)

omit [IsCMField E] in
@[simp]
theorem coe_idelePhase_apply (x : IdeleGroup (𝓞 E) E) :
    (Φ.idelePhase x : ℂ) = ∏ w : InfinitePlace E,
      Φ.completionEmbedding w (w.ideleInfiniteCoord x) /
        ‖(w.ideleInfiniteCoord x : w.Completion)‖ := (rfl)

omit [IsCMField E] in
/-- The phase of a principal idele is the product of the phases of the CM embeddings. -/
theorem coe_idelePhase_unitEmbedding (y : Eˣ) :
    (Φ.idelePhase (IdeleGroup.unitEmbedding (𝓞 E) E y) : ℂ) =
      ∏ w : InfinitePlace E, Φ.embedding w y / ‖Φ.embedding w y‖ := by
  rw [coe_idelePhase_apply]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [w.ideleInfiniteCoord_unitEmbedding, ← Φ.norm_completionEmbedding]
  simp [Φ.completionEmbedding_algebraMap]

/-- Conjugation inverts the phase: `Φ_w(conj x_w) / |x_w|` is the complex conjugate of
`Φ_w(x_w) / |x_w|`. -/
theorem idelePhase_complexConj_smul (x : IdeleGroup (𝓞 E) E) :
    Φ.idelePhase (complexConj E • x) = (Φ.idelePhase x)⁻¹ := by
  ext
  rw [Circle.coe_inv_eq_conj, coe_idelePhase_apply, coe_idelePhase_apply, map_prod]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [← Φ.norm_completionEmbedding, ← Φ.norm_completionEmbedding,
    completionEmbedding_ideleInfiniteCoord_complexConj_smul, map_div₀, Complex.conj_ofReal,
    Complex.norm_conj]

variable {Φ} in
/-- **The phase on `U ⊓ R`.** Suppose that the CM field `E` contains a primitive fourth and a
primitive seventh root of unity, and that every root of unity of `E` is `δ / conj δ` for a unit
`δ` of `𝓞_E` with `∏_w Φ_w(δ) = 1`. If `y ∈ Eˣ` and `c` is an idele such that the finite part of
`y · c · conj c` is a unit of `Ô`, then the phase of `y · c · conj c` is `1`. -/
theorem idelePhase_eq_one_of_mem_integralUnits {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7)
    (hE : ∀ ζ : E, IsOfFinOrder ζ →
      ∃ δ : (𝓞 E)ˣ, ∏ w, Φ.embedding w (δ : E) = 1 ∧ ζ = δ / complexConj E δ)
    {y : Eˣ} {c : IdeleGroup (𝓞 E) E}
    (hx : IdeleGroup.toFiniteIdele (𝓞 E) E (IdeleGroup.unitEmbedding (𝓞 E) E y *
      (c * complexConj E • c)) ∈ integralUnits (𝓞 E) E) :
    Φ.idelePhase (IdeleGroup.unitEmbedding (𝓞 E) E y * (c * complexConj E • c)) = 1 := by
  set cf : (FiniteAdeleRing (𝓞 E) E)ˣ := IdeleGroup.toFiniteIdele (𝓞 E) E c
  set u := IdeleGroup.toFiniteIdele (𝓞 E) E
    (IdeleGroup.unitEmbedding (𝓞 E) E y * (c * complexConj E • c))
  have hu : u = FiniteAdeleRing.unitEmbedding (𝓞 E) E y * (cf * star cf) := by
    simp [u, cf, toFiniteIdele_complexConj_smul]
  -- `conj y / y` is a root of unity
  set ζ : Eˣ := complexConj E • y / y
  have hζ : FiniteAdeleRing.unitEmbedding (𝓞 E) E ζ = star u / u := by
    have hy : star (FiniteAdeleRing.unitEmbedding (𝓞 E) E y) =
        FiniteAdeleRing.unitEmbedding (𝓞 E) E (complexConj E • y) := by
      ext1
      simp [AlgEquiv.smul_units_def]
    rw [hu, star_mul, star_mul, star_star, mul_comm (cf * star cf), hy, mul_div_mul_right_eq_div,
      map_div]
  obtain ⟨v, hv⟩ : ζ ∈ (Units.map (algebraMap (𝓞 E) E : 𝓞 E →* E)).range := by
    rw [← comap_unitEmbedding_integralUnits, Subgroup.mem_comap, hζ]
    exact div_mem (star_mem_integralUnits_iff.mpr hx) hx
  have hconj : complexConj E (ζ : E) = (ζ : E)⁻¹ := by
    simp [ζ, AlgEquiv.smul_units_def]
  have hfin : IsOfFinOrder (ζ : E) := by
    refine isOfFinOrder_iff_isIntegral_and_mul_complexConj_eq_one.mpr ⟨?_, ?_⟩
    · rw [← hv]
      exact (v : 𝓞 E).isIntegral_coe
    · rw [hconj, mul_inv_cancel₀ ζ.ne_zero]
  obtain ⟨δ, hδ, hζδ⟩ := hE _ hfin
  set a : Eˣ := y * Units.map (algebraMap (𝓞 E) E : 𝓞 E →* E) δ
  have ha : complexConj E (a : E) = a := by
    have hζv : (ζ : E) = complexConj E y / y := by simp [ζ, AlgEquiv.smul_units_def]
    have hδ0 : complexConj E (algebraMap (𝓞 E) E δ) ≠ 0 := by simp
    rw [hζv, div_eq_div_iff y.ne_zero hδ0] at hζδ
    simp only [a, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, map_mul]
    linear_combination hζδ
  -- the finite part of `a · c · conj c` is a unit of `Ô` fixed by conjugation, so a norm `t̄ t`
  set u' := u * FiniteAdeleRing.unitEmbedding (𝓞 E) E (Units.map (algebraMap (𝓞 E) E : 𝓞 E →* E) δ)
  have hu' : (u' : FiniteAdeleRing (𝓞 E) E) =
      algebraMap E (FiniteAdeleRing (𝓞 E) E) a * (cf * star (cf : FiniteAdeleRing (𝓞 E) E)) := by
    simp only [u', hu, a, Units.val_mul, Units.coe_star, FiniteAdeleRing.unitEmbedding_apply,
      map_mul]
    ring
  have hu'star : star u' = u' := by
    ext1
    rw [Units.coe_star, hu', star_mul, star_mul, star_star, ← algebraMap_complexConj, ha]
    ring
  obtain ⟨w', hw'⟩ := (range_units_map_val_eq_integralUnits (𝓞 E) E).ge
    (mul_mem hx (unitEmbedding_map_algebraMap_mem_integralUnits δ) : u' ∈ integralUnits (𝓞 E) E)
  have hw'v : ((w' : integralAdeles (𝓞 E) E) : FiniteAdeleRing (𝓞 E) E) = u' :=
    congrArg Units.val hw'
  obtain ⟨t, ht⟩ := exists_star_mul_self_eq_of_isPrimitiveRoot h₄ h₇ w' (Units.ext (Subtype.ext
    (by rw [Units.coe_star, coe_star_integralAdeles, hw'v, ← Units.coe_star, hu'star])))
  have htv : star ((t : integralAdeles (𝓞 E) E) : FiniteAdeleRing (𝓞 E) E) *
      ((t : integralAdeles (𝓞 E) E) : FiniteAdeleRing (𝓞 E) E) = u' := by
    rw [← hw'v, ← ht]
    simp
  -- so `a · z · conj z = 1` for `z = c_f / t`, and `∏_w Φ_w(a)` is positive
  set tf : (FiniteAdeleRing (𝓞 E) E)ˣ :=
    Units.map ((integralAdeles (𝓞 E) E).val.toRingHom : integralAdeles (𝓞 E) E →* _) t
  have hpos := NumberField.IsCMField.prod_embedding_pos_of_algebraMap_mul_mul_star_eq_one Φ
    (z := cf / tf) (by
      have h : FiniteAdeleRing.unitEmbedding (𝓞 E) E a * (cf * star cf) = star tf * tf :=
        Units.ext (by
          simp only [Units.val_mul, Units.coe_star]
          -- `tf` is `t` read in `𝔸_f`, and the principal finite idele of `a` is `a`
          rw [show (tf : FiniteAdeleRing (𝓞 E) E) = ((t : integralAdeles (𝓞 E) E) :
            FiniteAdeleRing (𝓞 E) E) from rfl, htv, hu']
          rfl)
      have h1 : FiniteAdeleRing.unitEmbedding (𝓞 E) E a * (cf / tf) * star (cf / tf) = 1 := by
        rw [← mul_inv_eq_one.mpr h]
        simp only [div_eq_mul_inv, star_mul, star_inv, mul_inv]
        ac_rfl
      have h2 := congrArg Units.val h1
      rwa [Units.val_mul, Units.val_mul, Units.coe_star] at h2)
  -- the phase of `y · c · conj c` is that of `y`, whose CM embeddings have the product of `a`
  have hprod : ∏ w : InfinitePlace E, Φ.embedding w (a : E) =
      ∏ w : InfinitePlace E, Φ.embedding w (y : E) := by
    simp [a, Finset.prod_mul_distrib, hδ]
  rw [hprod] at hpos
  rw [map_mul, map_mul, idelePhase_complexConj_smul, mul_inv_cancel, mul_one]
  ext
  rw [coe_idelePhase_unitEmbedding, Finset.prod_div_distrib, ← Complex.ofReal_prod, ← norm_prod,
    Complex.norm_of_nonneg' hpos.le, Circle.coe_one, div_self hpos.ne']

end CMType

namespace GlobalNumberFields.HeckeCharacter

/-- **Existence of splitting characters.** Let `E` be a CM field with a CM type `Φ`, containing a
primitive fourth and a primitive seventh root of unity, in which every root of unity is
`δ / conj δ` for a unit `δ` of `𝓞_E` with `∏_w Φ_w(δ) = 1`. Then `E` has a splitting character for
`Φ`. -/
theorem exists_isSplitting (Φ : CMType E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7)
    (hE : ∀ ζ : E, IsOfFinOrder ζ →
      ∃ δ : (𝓞 E)ˣ, ∏ w, Φ.embedding w (δ : E) = 1 ∧ ζ = δ / complexConj E δ) :
    ∃ υ : HeckeCharacter E, υ.IsSplitting Φ := by
  -- `U`: the ideles with finite part in `Ô^×`; `R`: the products `y · c · conj c`
  set U : Subgroup (IdeleGroup (𝓞 E) E) :=
    (integralUnits (𝓞 E) E).comap (IdeleGroup.toFiniteIdele (𝓞 E) E)
  set nrm : IdeleGroup (𝓞 E) E →* IdeleGroup (𝓞 E) E :=
    MonoidHom.id _ * MulDistribMulAction.toMonoidHom _ (complexConj E)
  set R : Subgroup (IdeleGroup (𝓞 E) E) := IdeleGroup.principalSubgroup (𝓞 E) E ⊔ nrm.range
  obtain ⟨ψ, hψU, hψR⟩ := MonoidHom.exists_domRestrict_eq_and_le_ker (N := R)
    ((Φ.idelePhase : IdeleGroup (𝓞 E) E →* Circle).domRestrict U) fun x hxR ↦ by
      obtain ⟨p, hp, n, hn, hx⟩ := Subgroup.mem_sup.mp hxR
      obtain ⟨y, rfl⟩ := hp
      obtain ⟨c, rfl⟩ := hn
      rw [show nrm c = c * complexConj E • c by simp [nrm]] at hx
      have hU : IdeleGroup.toFiniteIdele (𝓞 E) E (IdeleGroup.unitEmbedding (𝓞 E) E y *
          (c * complexConj E • c)) ∈ integralUnits (𝓞 E) E := by
        rw [hx]
        exact x.property
      rw [MonoidHom.domRestrict_apply, ← hx]
      exact Φ.idelePhase_eq_one_of_mem_integralUnits h₄ h₇ hE hU
  have hψ (x : IdeleGroup (𝓞 E) E) (hx : x ∈ U) : ψ x = Φ.idelePhase x :=
    DFunLike.congr_fun hψU ⟨x, hx⟩
  have hcont : Continuous ψ := by
    refine continuous_of_continuousAt_one ψ ((Φ.idelePhase.continuous.continuousAt).congr ?_)
    exact Filter.eventually_of_mem (((isOpen_integralUnits (𝓞 E) E).preimage
      (IdeleGroup.continuous_toFiniteIdele (𝓞 E) E)).mem_nhds U.one_mem)
      fun x hx ↦ (hψ x hx).symm
  let υ : HeckeCharacter E :=
    { toMonoidHom := QuotientGroup.lift _ (Circle.toUnits.comp ψ) fun x hx ↦
        MonoidHom.mem_ker.mpr (by
          rw [MonoidHom.comp_apply, hψR (le_sup_left (b := nrm.range) hx), map_one])
      continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
        (Circle.continuous_toUnits.comp hcont) }
  -- `υ` is `ψ` on idele representatives, by construction
  have hυ (x : IdeleGroup (𝓞 E) E) : (υ x : ℂ) = ψ x := rfl
  refine ⟨υ, ⟨fun c ↦ ?_, fun c ↦ ?_, fun x hx ↦ ?_⟩⟩
  · induction c using QuotientGroup.induction_on with | H x => simp [hυ]
  · induction c using QuotientGroup.induction_on with | H x => ?_
    have h : ψ x * ψ (complexConj E • x) = 1 := by
      rw [← map_mul]
      exact hψR (le_sup_right (a := IdeleGroup.principalSubgroup (𝓞 E) E) ⟨x, rfl⟩)
    rw [ideleClass_smul_mk]
    -- `υ` is `Circle.toUnits ∘ ψ` on idele representatives, by construction
    change Circle.toUnits (ψ _) = (Circle.toUnits (ψ x))⁻¹
    rw [eq_inv_of_mul_eq_one_right h, map_inv]
  · rw [hυ, hψ x hx, CMType.coe_idelePhase_apply]

/-- **Existence of splitting characters under the `5040` condition.** A CM field `E` with a CM type
`Φ`, containing a primitive `5040`-th root of unity, in which every root of unity is `δ / conj δ`
for a unit `δ` of `𝓞_E` with `∏_w Φ_w(δ) = 1`, has a splitting character for `Φ`. -/
theorem exists_isSplitting_of_isPrimitiveRoot_5040 (Φ : CMType E) {ζ : E}
    (hζ : IsPrimitiveRoot ζ 5040)
    (hE : ∀ ζ : E, IsOfFinOrder ζ →
      ∃ δ : (𝓞 E)ˣ, ∏ w, Φ.embedding w (δ : E) = 1 ∧ ζ = δ / complexConj E δ) :
    ∃ υ : HeckeCharacter E, υ.IsSplitting Φ :=
  exists_isSplitting Φ (hζ.pow_of_dvd (by norm_num) (by norm_num : 1260 ∣ 5040))
    (hζ.pow_of_dvd (by norm_num) (by norm_num : 720 ∣ 5040)) hE

end GlobalNumberFields.HeckeCharacter

end TauCeti
