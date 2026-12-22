/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ReadsAt

/-!
# Coefficients along the centre of a radical, and translations at a set of finite places

Let `E` be a CM field, `V` a hermitian space over `E` with adelic unitary group `G(s)`, and `D` an
isotropic splitting of `V` along `p`. For a function `f` on `G(s)` and `T ∈ M_p(E)`, `f_{D,T}` is
its Fourier coefficient along the centre of the unipotent radical of `D`
(`TauCeti.IsotropicSplitting.centerCoeff`). Let `S` be a set of finite places containing no place
together with its conjugate, and `π : 𝔸_f → F` a ring homomorphism reading the components at `S`
(`TauCeti.ReadsAt`), for instance the restriction to `∏_{v ∈ S} E_v`.

For `x ∈ G(s)` and `z ∈ M_p(F)` there is a finite point `h`, supported on `S ∪ conj S`, whose
component at `S` is the shear `1 + (x⁻¹ k)_S z (lCoord x)_S`, where `k` is the finite adelic frame
of `D` and `lCoord` its dual coordinate. It is the conjugate by `x` of an element of the centre, so
that translating `x` by `h⁻¹` multiplies `f_{D,T}(x)` by an additive character of `z`.

## Main results

* `TauCeti.IsotropicSplitting.exists_linearMap_eq_centerCoeff`: for a linear map `𝒟` with
  automorphic values on a subspace `M`, the coefficient `w ↦ (𝒟 w)_{D,T}(g)` is on `M` the
  restriction of a linear functional.
* `TauCeti.IsotropicSplitting.exists_mem_supportedOn_adelicCenter_mul_eq`: the conjugate by `x` of
  the central element of a matrix supported on `S`, and its component at `S`.
* `TauCeti.IsotropicSplitting.exists_mem_supportedOn_centerCoeff_mul_ofFinite`:
  `f_{D,T}(x h⁻¹) = ψ_S(tr(T_S z)) f_{D,T}(x)`.

## Attribution

Adapted from `New.Exchange.IsEquivariantLift.components_of_mat_eq_one_add`,
`New.Exchange.IsEquivariantLift.apply_shear`, `New.Exchange.IsEquivariantLift.centreCoeff_shear`
and `New.Exchange.IsEquivariantLift.exists_linear_centreCoeff` in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the statements are about an equivariant
lift; here they are separated from it, for any linear map with automorphic values and any function
left invariant under the rational points.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)

/-- **The coefficient as a linear functional.** Let `𝒟` be a linear map from a space `W` to
functions on `G(s)` whose values on a subspace `M` are automorphic. Then `w ↦ (𝒟 w)_{D,T}(g)` is, on
`M`, the restriction of a linear functional on `W`. -/
theorem exists_linearMap_eq_centerCoeff {W : Type*} [AddCommGroup W] [Module ℂ W]
    {M : Submodule ℂ W} {𝒟 : W →ₗ[ℂ] adelicUnitaryGroup E s → ℂ}
    (h𝒟 : ∀ w ∈ M, V.IsAutomorphicFunction (𝒟 w)) (T : Matrix p p E)
    (g : adelicUnitaryGroup E s) :
    ∃ L : W →ₗ[ℂ] ℂ, ∀ w ∈ M, L w = D.centerCoeff T (𝒟 w) g := by
  let L₀ : M →ₗ[ℂ] ℂ :=
    { toFun w := D.centerCoeff T (𝒟 w) g
      map_add' v w := by
        have hv := h𝒟 v v.property
        have hw := h𝒟 w w.property
        rw [Submodule.coe_add, map_add, D.centerCoeff_add (fun _ hγ ↦ hv.rationalPoint_mul hγ)
          hv.continuous (fun _ hγ ↦ hw.rationalPoint_mul hγ) hw.continuous]
      map_smul' c w := by
        rw [Submodule.coe_smul, map_smul, D.centerCoeff_smul, RingHom.id_apply, smul_eq_mul] }
  obtain ⟨L, hL⟩ := L₀.exists_extend
  exact ⟨L, fun w hw ↦ LinearMap.congr_fun hL ⟨w, hw⟩⟩

/-! ### Central elements at a set of finite places -/

variable {S : Set (HeightOneSpectrum (𝓞 E))} {F : Type*} [CommRing F] [TopologicalSpace F]
  {O : Subring F} {π : 𝔸ᶠ[E] →+* F}

omit [Fintype n] in
/-- For `S` disjoint from its conjugate, the component at `S` of `1 + (e_S P - conj e_S Q)` is
`1 + P_S`. -/
private theorem map_one_add_indicatorOne_smul_sub (hπ : ReadsAt O S π)
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (P Q : Matrix n n 𝔸ᶠ[E]) :
    (1 + (indicatorOne (K := E) S • P - star (indicatorOne (K := E) S) • Q)).map π =
      1 + P.map π := by
  have h₁ : π (indicatorOne S) = 1 := by
    rw [← hπ.apply_lift 1, ← map_one π, hπ.lift_apply_map, mul_one]
  have h₂ : π (star (indicatorOne S)) = 0 := by
    rw [← one_mul (π (star _)), ← h₁, ← map_mul, hS, map_zero]
  generalize indicatorOne (K := E) S = e at h₁ h₂ ⊢
  ext i j
  simp [h₁, h₂, Matrix.one_apply, apply_ite π]

/-- Conjugating the central element `z_D(e_S N)`, for `N` over the finite adeles and `e_S` the
indicator of a set `S` disjoint from its conjugate, by `x ∈ G(s)` gives a finite point `h` supported
on `S ∪ conj S`. Its component at `S` is `1 + (x⁻¹ k)_S N_S (lCoord x)_S`, for `k` and `lCoord` the
finite adelic frame and its dual coordinate, and has determinant `1`. -/
theorem exists_mem_supportedOn_adelicCenter_mul_eq (hπ : ReadsAt O S π)
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (N : Matrix p p 𝔸ᶠ[E]) (x : adelicUnitaryGroup E s) :
    ∃ h ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S),
      D.adelicCenter (0, indicatorOne (K := E) S • N) * x =
        x * adelicUnitaryGroup.ofFinite E s h ∧
      (GeneralLinearGroup.map π (h : GL n 𝔸ᶠ[E])).val =
        1 + (((adelicUnitaryGroup.finitePart E s x : GL n 𝔸ᶠ[E])⁻¹).val *
            D.finiteSplitting.k).map π * N.map π *
          (D.finiteSplitting.lCoord *
            (adelicUnitaryGroup.finitePart E s x : GL n 𝔸ᶠ[E]).val).map π ∧
      GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL (h : GL n 𝔸ᶠ[E])) = 1 := by
  set e : 𝔸ᶠ[E] := indicatorOne S
  set y : GL n 𝔸ᶠ[E] := (adelicUnitaryGroup.finitePart E s x).val
  set A := (y⁻¹).val * D.finiteSplitting.k
  set B := D.finiteSplitting.lCoord * y.val
  have hBA : B * A = 0 := by
    simp only [A, B, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc y.val, Units.mul_inv, Matrix.one_mul, lCoord_mul_k]
  let ν := D.adelicCenter (0, e • N)
  let h := adelicUnitaryGroup.finitePart E s (x⁻¹ * ν * x)
  have hh : (h : GL n 𝔸ᶠ[E]).val = 1 + A * (e • N - star e • Nᴴ) * B := by
    have h₁ : (h : GL n 𝔸ᶠ[E]) = y⁻¹ * (D.finiteSplitting.shear (e • N - (e • N)ᴴ)
        (by simp [neg_sub]) : GL n 𝔸ᶠ[E]) * y := by
      simp only [h, ν, y, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
        adelicUnitaryGroup.coe_finitePart, adelicCenter_snd]
    rw [h₁, Units.val_mul, Units.val_mul, val_shear, conjTranspose_smul]
    simp only [A, B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc,
      Units.inv_mul]
  have he : e * e = e := isIdempotentElem_indicatorOne S
  -- `h` is `1` where both `e` and `conj e` vanish, and only the first term is left where `e = 1`.
  have hsplit : (h : GL n 𝔸ᶠ[E]).val =
      1 + (e • (A * N * B) - star e • (A * Nᴴ * B)) := by
    rw [hh]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul]
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · refine finiteAdelicUnitaryGroup.mem_supportedOn_iff.2 fun w hw ↦ Units.ext ?_
    have hw' : w ∉ S ∧ w ∉ conjPlace ⁻¹' S := by simpa only [Set.mem_union, not_or] using hw
    ext i j : 2
    rw [finiteAdelicUnitaryGroup.proj_apply, hsplit]
    simp [e, star_indicatorOne, indicatorOne_apply_of_notMem hw'.1,
      indicatorOne_apply_of_notMem hw'.2, Matrix.one_apply, apply_ite (fun a : 𝔸ᶠ[E] ↦ a w)]
  · refine Subtype.ext (Prod.ext ?_ ?_)
    · simp
    · simp only [h, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul,
        Prod.snd_inv, adelicUnitaryGroup.coe_finitePart, adelicUnitaryGroup.coe_ofFinite,
        mul_assoc, mul_inv_cancel_left, ν, e]
  · rw [← Matrix.map_mul, ← Matrix.map_mul,
      ← map_one_add_indicatorOne_smul_sub hπ hS _ (A * Nᴴ * B), ← hsplit]
    rfl
  · ext
    rw [GeneralLinearGroup.val_det_apply, IsIdempotentElem.val_cutGL, hh]
    have h₂ : e • (1 + A * (e • N - star e • Nᴴ) * B) + (1 - e) • (1 : Matrix n n 𝔸ᶠ[E]) =
        1 + A * (e • N * B) := by
      simp only [smul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub, smul_smul, he, hS, zero_smul, sub_zero, sub_smul, one_smul, Matrix.mul_assoc]
      abel
    rw [h₂, det_one_add_mul_comm, Matrix.mul_assoc, hBA, Matrix.mul_zero, add_zero, det_one,
      Units.val_one]

omit [IsCMField E] [DecidableEq p] in
/-- The adelic additive character at `tr(T e_S N)` is the additive character at `S` at
`tr(T_S N_S)`. -/
theorem adeleAddChar_matrixProdTracePairing_indicatorOne_smul (hπ : ReadsAt O S π)
    (T : Matrix p p E) (N : Matrix p p 𝔸ᶠ[E]) :
    adeleAddChar E (matrixProdTracePairing T (0, indicatorOne (K := E) S • N)) =
      hπ.addChar (finiteAdeleAddChar E)
        (((T.map (algebraMap E 𝔸ᶠ[E])).map π) * N.map π).trace := by
  rw [← Matrix.map_mul, ← AddMonoidHom.map_trace, ReadsAt.addChar_apply_map,
    matrixProdTracePairing_apply, adeleAddChar_apply]
  simp

/-- **Translations at `S` that multiply the coefficients by a character.** For `x ∈ G(s)` and a
matrix `z` over `F` there is a finite point `h` supported on `S ∪ conj S`, with component
`1 + (x⁻¹ k)_S z (lCoord x)_S` at `S` of determinant `1`, such that
`f_{D,T}(x h⁻¹) = ψ_S(tr(T_S z)) f_{D,T}(x)` for every `f` left invariant under the rational points.
Here `ψ_S` is the additive character of `F` induced by the standard character of the finite
adeles. -/
theorem exists_mem_supportedOn_centerCoeff_mul_ofFinite (hπ : ReadsAt O S π)
    (hS : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (T : Matrix p p E) (x : adelicUnitaryGroup E s)
    (z : Matrix p p F) :
    ∃ h ∈ finiteAdelicUnitaryGroup.supportedOn E n (S ∪ conjPlace ⁻¹' S),
      (GeneralLinearGroup.map π (h : GL n 𝔸ᶠ[E])).val =
        1 + (((adelicUnitaryGroup.finitePart E s x : GL n 𝔸ᶠ[E])⁻¹).val *
            D.finiteSplitting.k).map π * z *
          (D.finiteSplitting.lCoord *
            (adelicUnitaryGroup.finitePart E s x : GL n 𝔸ᶠ[E]).val).map π ∧
      GeneralLinearGroup.det ((isIdempotentElem_indicatorOne S).cutGL (h : GL n 𝔸ᶠ[E])) = 1 ∧
      ∀ f : adelicUnitaryGroup E s → ℂ, (∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) →
        D.centerCoeff T f (x * adelicUnitaryGroup.ofFinite E s h⁻¹) =
          hπ.addChar (finiteAdeleAddChar E)
            ((T.map (algebraMap E 𝔸ᶠ[E])).map π * z).trace *
              D.centerCoeff T f x := by
  obtain ⟨N, rfl⟩ : ∃ N : Matrix p p 𝔸ᶠ[E], N.map π = z :=
    ⟨z.map hπ.lift, by ext; simp⟩
  obtain ⟨h, hh, hx, hmap, hdet⟩ := D.exists_mem_supportedOn_adelicCenter_mul_eq hπ hS N x
  refine ⟨h, hh, hmap, hdet, fun f hf ↦ ?_⟩
  -- `x h⁻¹ = z_D(-e_S N) x`.
  have hx' : x * adelicUnitaryGroup.ofFinite E s h⁻¹ =
      D.adelicCenter (-(0, indicatorOne (K := E) S • N)) * x := by
    rw [map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, ← hx, ← mul_assoc, ← adelicCenter_add,
      neg_add_cancel, adelicCenter_zero, one_mul]
  have hneg : matrixProdTracePairing (-T) (-(0, indicatorOne (K := E) S • N)) =
      matrixProdTracePairing T (0, indicatorOne (K := E) S • N) := by
    rw [matrixProdTracePairing_neg, map_neg, neg_neg]
  rw [hx', D.centerCoeff_adelicCenter_mul hf, hneg,
    adeleAddChar_matrixProdTracePairing_indicatorOne_smul hπ]

end TauCeti.IsotropicSplitting
