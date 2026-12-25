/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Idempotent
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces

/-!
# Reduction at split places for a unimodular hermitian form

Let `E` be a CM field, `Ô` its integral finite adeles and `w` a family of finite places of `E`,
pairwise distinct and none conjugate to another or to itself (so all split). For the identity form,
reduction `K₀ → ∏ᵢ GL_n(k_{wᵢ})` of the integral adelic unitary group is onto
(`TauCeti.integralAdelicUnitaryGroup.residuePi_surjective`). This file proves the same for the
unitary group of any hermitian matrix `H` that is invertible over `Ô`: every family
`xᵢ ∈ GL_n(k_{wᵢ})` is the reduction of a matrix of `GL_n(Ô)` preserving `H`.

The proof transports the lift for the identity form along a congruence. With `e ∈ Ô` the indicator
of the places `wᵢ`, the cut `C = e • H⁻¹ + (1 - e) • 1` lies in `GL_n(Ô)`, and since no `wᵢ` is
conjugate to another or to itself, `e * star e = 0` and `C` carries `H` to the form equal to `1` at
the `wᵢ` and their conjugates and to `H` elsewhere
(`IsIdempotentElem.star_cutGL_inv_mul_mul_cutGL_inv`). A unitary element `g` for the identity form
supported at those places is its own cut there, so it preserves that form
(`IsIdempotentElem.cutGL_mem_unitaryGroupOf_smul_add_smul`). Hence `C g C⁻¹` preserves `H`, and at
`wᵢ`, where `C` is `H⁻¹`, it reduces to the conjugate of the reduction of `g` by that of `H⁻¹`.

## Main results

* `TauCeti.exists_integralGL_mem_unitaryGroupOf_integralGLResiduePi_eq`: for `H ∈ GL_n(Ô)`
  hermitian in `𝔸_f`, every family `xᵢ ∈ GL_n(k_{wᵢ})` is the reduction at the places `wᵢ` of a
  matrix of `GL_n(Ô)` preserving `H`.

## References

* Adapted from `New.Data.filling_reduction_surjective` in
  `src/New/Spanning/Unfolding/FillingAdmissible.lean` of leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0),
  which descends from https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There
  the lift is read off an identification of the filling data with a standard level; here it is
  obtained for every unimodular hermitian form by a congruence to the identity at the places.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

open FiniteAdeleRing integralAdelicUnitaryGroup finiteAdelicUnitaryGroup

/-- **Reduction at split places is onto for a unimodular hermitian form.** Let `w` be a family of
finite places, pairwise distinct and none conjugate to another or to itself (so all split), and `H`
an invertible matrix over `Ô` whose image in `𝔸_f` is hermitian. Every family
`xᵢ ∈ GL_n(k_{wᵢ})` is the reduction at the places `wᵢ` of a matrix of `GL_n(Ô)` whose image in
`GL_n(𝔸_f)` preserves `H`. -/
theorem exists_integralGL_mem_unitaryGroupOf_integralGLResiduePi_eq {σ : Type*}
    {w : σ → HeightOneSpectrum (𝓞 E)} (hw : Function.Injective w)
    (hconj : ∀ i j, (w i).conjPlace ≠ w j) (H : GL ι (integralAdeles (𝓞 E) E))
    (hH : ((integralGL E ι H : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).IsHermitian)
    (x : ∀ i, GL ι (IsLocalRing.ResidueField ((w i).adicCompletionIntegers E))) :
    ∃ a : GL ι (integralAdeles (𝓞 E) E),
      integralGL E ι a ∈ unitaryGroupOf ((integralGL E ι H : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) ∧
        integralGLResiduePi E ι w a = x := by
  set W : Set (HeightOneSpectrum (𝓞 E)) := Set.range w
  have he : IsIdempotentElem (indicatorOne (K := E) W) := isIdempotentElem_indicatorOne W
  have h0 : indicatorOne (K := E) W * star (indicatorOne (K := E) W) = 0 :=
    indicatorOne_mul_star_eq_zero_iff.2 (by rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; exact hconj i j hj.symm)
  have hf_eq := indicatorOne_union_preimage_conjPlace_of_mul_star_eq_zero h0
  -- the indicator of the places `wᵢ`, as an integral adele
  set e₀ : integralAdeles (𝓞 E) E := ⟨indicatorOne W, indicatorOne_mem_integralAdeles W⟩
  have he₀ : IsIdempotentElem e₀ := Subtype.ext he
  have hres (i : σ) : integralProj E (w i) e₀ = 1 :=
    Subtype.ext (by simp [e₀, W, indicatorOne_apply_of_mem (Set.mem_range_self i)])
  -- at the places `wᵢ`, the cut of `H` along `e₀` reduces as `H` does
  have hredC : integralGLResiduePi E ι w (he₀.cutGL H) = integralGLResiduePi E ι w H := by
    funext i
    rw [integralGLResiduePi_apply, integralGLResiduePi_apply, GeneralLinearGroup.map_cutGL,
      GeneralLinearGroup.map_cutGL]
    ext : 1
    simp [hres i]
  set R := integralGLResiduePi E ι w H
  obtain ⟨g, hgS, hgx⟩ := exists_mem_supportedOn_residuePi_eq (ι := ι) hw hconj (R * x * R⁻¹)
  obtain ⟨a, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective g
  rw [residuePi_integralAdelicUnitaryGroupEquiv] at hgx
  refine ⟨he₀.cutGL H⁻¹ * a * (he₀.cutGL H⁻¹)⁻¹, ?_, ?_⟩
  · have hC : integralGL E ι (he₀.cutGL H⁻¹) = he.cutGL (integralGL E ι H)⁻¹ := by
      rw [integralGL_def, GeneralLinearGroup.map_cutGL, map_inv]
      ext : 1
      simp [e₀]
    have hcong := he.star_cutGL_inv_mul_mul_cutGL_inv h0 (integralGL E ι H) hH
    have hf : IsIdempotentElem (indicatorOne (K := E) W + star (indicatorOne (K := E) W)) :=
      hf_eq ▸ isIdempotentElem_indicatorOne _
    have hga := (integralAdelicUnitaryGroupEquiv E ι a : finiteAdelicUnitaryGroup E ι).property
    -- `a` is supported at the places `wᵢ` and their conjugates, so it is its own cut there
    have hsub : (⋃ i, {w i, (w i).conjPlace}) ⊆ W ∪ conjPlace ⁻¹' W :=
      Set.iUnion_subset fun i ↦ Set.pair_subset (.inl (Set.mem_range_self i))
        (.inr ⟨i, (conjPlace_conjPlace (w i)).symm⟩)
    have hcut := cutGL_indicatorOne_eq_self_of_mem_supportedOn (supportedOn_mono hsub hgS)
    simp only [coe_integralAdelicUnitaryGroupEquiv, hf_eq] at hga hcut
    have hmem := hf.cutGL_mem_unitaryGroupOf_smul_add_smul (by rw [star_add, star_star, add_comm])
      (unitaryGroupOf_one.ge hga) ((integralGL E ι H : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])
    rw [hcut] at hmem
    -- conjugating by the congruence `C` moves `a` to the unitary group of `H`
    have := ((unitaryGroupOf.frameEquiv hcong).symm ⟨_, hmem⟩).property
    rw [unitaryGroupOf.coe_frameEquiv_symm] at this
    simp only [map_mul, map_inv]
    rw [← hC] at this
    simpa only [map_inv, inv_inv] using this
  · simp only [map_mul, map_inv, hredC, hgx]
    group

end TauCeti
