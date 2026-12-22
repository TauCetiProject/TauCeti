/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Completions
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.MeasureTheory.Group.MapRestrict
import TauCeti.NumberTheory.NumberField.CMField.UnimodularHermitian
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Unimodular
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# Unitary groups over the completions at finitely many places are unimodular

Let `E` be a CM field, `S` a finite set of finite places of `E` and `E_T` the product of the
completions of `E` at the places of `T = S ∪ conj S`
(`NumberField.IsCMField.CompletionsAt E S`). Let `J = bᴴ b` with `b ∈ GL_n(E_T)`; for instance `J`
is the Gram matrix of a unimodular hermitian lattice over the integral finite adeles, if `E`
contains a primitive fourth and a primitive seventh root of unity. This file shows that the unitary
group `U(J)` over `E_T` is unimodular: its left Haar measures are right invariant.

The proof reduces this to the finite adelic unitary group `G_f`, which is unimodular
(`TauCeti.finiteAdelicUnitaryGroup.isMulRightInvariant_of_isHaarMeasure`). Restriction to the places
of `T`, followed by conjugation by `b`, is a homomorphism `π : G_f → U(J)`. Extending a matrix by
the identity outside `T` shows that every element of `U(J)` is the image of an element of `G_f` that
is integral outside `T`. So the Haar measure of `G_f`, restricted to the elements that are integral
outside `T`, has a left and right invariant image in `U(J)`. The compact set `π(K₀)`, where `K₀` is
the group of integral elements of `G_f`, has measure one for this image, so each left Haar
measure of `U(J)` is a multiple of the image.

## Main results

* `NumberField.IsCMField.CompletionsAt.isMulRightInvariant_of_star_mul_self_eq`: for `J = bᴴ b` with
  `b` invertible, left Haar measures on `U(J)` are right invariant.
* `NumberField.IsCMField.CompletionsAt.isMulRightInvariant_of_isHermitian_of_isUnit_det`: the same
  when `E` contains a primitive fourth and a primitive seventh root of unity and `J` comes from a
  hermitian matrix over the integral finite adeles whose determinant is a unit.

## Attribution

Adapted from `New.Filling.isMulLeftInvariant_haar_inv` in
`src/New/Spanning/MainTerm/FillingLevel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC). The
source treats the Gram matrix of the lattice of its filling data.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix MeasureTheory Measure NumberField
  NumberField.IsCMField TauCeti TauCeti.finiteAdelicUnitaryGroup
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField.CompletionsAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {S : Finset (HeightOneSpectrum (𝓞 E))} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {J : Matrix ι ι (CompletionsAt E S)}

/-- The restriction of `g ∈ G_f` to the places of `T = S ∪ conj S`, followed by the conjugation
`h ↦ b⁻¹ h b` onto the unitary group of `J = bᴴ b`. -/
private noncomputable def restrictConj {b : GL ι (CompletionsAt E S)}
    (hb : star (b : Matrix ι ι (CompletionsAt E S)) * b = J) :
    finiteAdelicUnitaryGroup E ι →* unitaryGroupOf J :=
  ((unitaryGroupOf.conjEquiv (K := E) (t := 1) (b := b)
      (A := (1 : Matrix ι ι 𝔸ᶠ[E]).map (restrict S)) one_ne_zero
      (by simpa [Matrix.map_one] using hb)).toMonoidHom.comp
    (unitaryGroupOf.map restrict_star)).comp (Subgroup.inclusion unitaryGroupOf_one.ge)

private theorem coe_restrictConj {b : GL ι (CompletionsAt E S)}
    (hb : star (b : Matrix ι ι (CompletionsAt E S)) * b = J)
    (g : finiteAdelicUnitaryGroup E ι) :
    (restrictConj hb g : GL ι (CompletionsAt E S)) =
      b⁻¹ * GeneralLinearGroup.map (restrict S) (g : GL ι 𝔸ᶠ[E]) * b := by
  simp [restrictConj, unitaryGroupOf.conjEquiv_apply]

private theorem continuous_restrictConj {b : GL ι (CompletionsAt E S)}
    (hb : star (b : Matrix ι ι (CompletionsAt E S)) * b = J) :
    Continuous (restrictConj hb) := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_restrictConj]
  have h_map : Continuous (GeneralLinearGroup.map (n := ι) (restrict (E := E) S)) :=
    (continuous_restrict S).generalLinearGroup_map
  exact (continuous_const.mul (h_map.comp continuous_subtypeVal)).mul continuous_const

/-- Every element of the unitary group of `J = bᴴ b` over `E_T` has a lift to `G_f` that is
integral off `T`: extend `b h b⁻¹` by the identity matrix. -/
private theorem exists_mem_integralOn_restrictConj_eq {b : GL ι (CompletionsAt E S)}
    (hb : star (b : Matrix ι ι (CompletionsAt E S)) * b = J) (h : unitaryGroupOf J) :
    ∃ g ∈ integralOn E ι (conjClosure S)ᶜ, restrictConj hb g = h := by
  have h_mem : b * h * b⁻¹ ∈ unitaryGroupOf ((1 : Matrix ι ι 𝔸ᶠ[E]).map (restrict S)) := by
    have hb' : star ((b⁻¹ : GL ι (CompletionsAt E S)) : Matrix ι ι (CompletionsAt E S)) *
        ((1 : E) • J) * (b⁻¹ : GL ι (CompletionsAt E S)) =
          (1 : Matrix ι ι 𝔸ᶠ[E]).map (restrict S) := by
      have hb₁ : star (b : Matrix ι ι (CompletionsAt E S)) * 1 * b = J := by rwa [mul_one]
      simpa [star_eq_conjTranspose] using
        conjTranspose_inv_mul_mul_mul_inv_mul hb₁ (1 : Matrix ι ι _) (1 : Matrix ι ι _)
    simpa using unitaryGroupOf.inv_mul_mul_mem hb' h.property
  refine ⟨Subgroup.inclusion unitaryGroupOf_one.le (extendUnitary 1 ⟨_, h_mem⟩),
    mem_integralOn_iff.2 fun w hw ↦ ?_, Subtype.ext ?_⟩
  · rw [finiteAdelicUnitaryGroup.proj_eq_map, Subgroup.coe_inclusion, coe_extendUnitary,
      map_proj_extendGL_eq_one_of_notMem _ hw]
    exact one_mem _
  · rw [coe_restrictConj, Subgroup.coe_inclusion, coe_extendUnitary, map_restrict_extendGL]
    group

/-- An element of `G_f` that is integral off `T`, and has the same restriction to `T` as an
element of `K₀`, lies in `K₀`. -/
private theorem preimage_image_inter_integralOn {b : GL ι (CompletionsAt E S)}
    (hb : star (b : Matrix ι ι (CompletionsAt E S)) * b = J) :
    restrictConj hb ⁻¹' (restrictConj hb '' integralAdelicUnitaryGroup E ι) ∩
      integralOn E ι (conjClosure S)ᶜ = integralAdelicUnitaryGroup E ι := by
  ext g
  refine ⟨fun ⟨⟨k, hk, hkg⟩, hg⟩ ↦ ?_, fun hg ↦ ⟨⟨g, hg, rfl⟩,
    integralAdelicUnitaryGroup_le_integralOn _ hg⟩⟩
  refine mem_integralAdelicUnitaryGroup_iff_forall_place.2 fun w ↦ ?_
  by_cases hw : w ∈ conjClosure S
  · -- At a place of `T`, the components of `g` and `k` agree.
    have h_eq : GeneralLinearGroup.map (restrict S) (k : GL ι 𝔸ᶠ[E]) =
        GeneralLinearGroup.map (restrict S) (g : GL ι 𝔸ᶠ[E]) := by
      simpa [coe_restrictConj] using congrArg Subtype.val hkg
    have h_proj : finiteAdelicUnitaryGroup.proj E ι w g =
        finiteAdelicUnitaryGroup.proj E ι w k := by
      refine Units.ext <| Matrix.ext fun i j ↦ ?_
      simpa using (congrArg (fun M : GL ι (CompletionsAt E S) ↦ M.val i j ⟨w, hw⟩) h_eq).symm
    rw [h_proj]
    exact mem_integralAdelicUnitaryGroup_iff_forall_place.1 hk w
  · exact mem_integralOn_iff.1 hg w hw

/-- **Unitary groups over `E_T` are unimodular.** Let `J = bᴴ b` with `b` an invertible matrix over
the product `E_T` of the completions of `E` at the places of `T = S ∪ conj S`. Then every left Haar
measure on the unitary group of `J` is right invariant. -/
theorem isMulRightInvariant_of_star_mul_self_eq [MeasurableSpace (unitaryGroupOf J)]
    [BorelSpace (unitaryGroupOf J)] {b : GL ι (CompletionsAt E S)}
    (hb : star (b : Matrix ι ι (CompletionsAt E S)) * b = J) (η : Measure (unitaryGroupOf J))
    [η.IsHaarMeasure] : η.IsMulRightInvariant := by
  have hJ : IsUnit J := hb ▸ b.isUnit.star.mul b.isUnit
  have h_emb := unitaryGroupOf.isClosedEmbedding_val hJ
  have := h_emb.locallyCompactSpace
  have := h_emb.isEmbedding.secondCountableTopology
  let μ := finiteAdelicUnitaryGroup.haar E ι
  have h_image : IsCompact (restrictConj hb '' integralAdelicUnitaryGroup E ι) :=
    (isCompact_integralAdelicUnitaryGroup E ι).image (continuous_restrictConj hb)
  refine isMulRightInvariant_of_hasStableLifts μ (continuous_restrictConj hb).measurable
    (.of_subgroup (integralOn E ι (conjClosure S)ᶜ) (exists_mem_integralOn_restrictConj_eq hb))
    h_image.measurableSet ?_ ?_ η
  all_goals
    rw [preimage_image_inter_integralOn]
    simp [μ]

/-- **The unitary group over `E_T` of a unimodular hermitian lattice is unimodular.** Suppose that
the CM field `E` contains a primitive fourth and a primitive seventh root of unity, and let `B` be a
hermitian matrix over the integral finite adeles of `E` whose determinant is a unit. Then every left
Haar measure on the unitary group of `B` over the product `E_T` of the completions of `E` at the
places of `T = S ∪ conj S` is right invariant. -/
theorem isMulRightInvariant_of_isHermitian_of_isUnit_det
    {B : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)} (hB : B.IsHermitian)
    (h_det : IsUnit B.det) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (hJ : B.map (fun x ↦ restrict S (x : 𝔸ᶠ[E])) = J)
    [MeasurableSpace (unitaryGroupOf J)] [BorelSpace (unitaryGroupOf J)]
    (η : Measure (unitaryGroupOf J)) [η.IsHaarMeasure] : η.IsMulRightInvariant := by
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hB.exists_conjTranspose_mul_mul_eq_one_of_isPrimitiveRoot h₄ h₇ h_det
  have hB' : (k⁻¹).valᴴ * k⁻¹.val = B := by
    have h := conjTranspose_inv_mul_mul_mul_inv_mul (x := k) hk
      (1 : Matrix ι ι _) (1 : Matrix ι ι _)
    rwa [mul_one, mul_one, conjTranspose_one, one_mul, mul_one, ← coe_units_inv] at h
  let f : FiniteAdeleRing.integralAdeles (𝓞 E) E →+* CompletionsAt E S :=
    (restrict S).comp (FiniteAdeleRing.integralAdeles (𝓞 E) E).subtype
  have hf (x : FiniteAdeleRing.integralAdeles (𝓞 E) E) : f (star x) = star (f x) := by
    simp [f, coe_star_integralAdeles, restrict_star]
  refine isMulRightInvariant_of_star_mul_self_eq (b := GeneralLinearGroup.map f k⁻¹) ?_ η
  rw [GeneralLinearGroup.val_map_apply, star_eq_conjTranspose, ← conjTranspose_map f hf,
    ← Matrix.map_mul, hB', ← hJ]
  ext
  simp [f]

end NumberField.IsCMField.CompletionsAt
