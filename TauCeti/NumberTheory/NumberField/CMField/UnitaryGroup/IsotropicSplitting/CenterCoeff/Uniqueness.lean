/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.PartialMean
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeakApproximation
import TauCeti.NumberTheory.NumberField.CMField.AddChar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact

/-!
# Automorphic functions are determined by their coefficients along the centre of a radical

Let `E` be a CM field, `V` a hermitian space over `E` with an adelic frame, and `D` a rational
isotropic splitting of `V` along `p`. The Fourier coefficient `f_{D,T}(g)` of a function `f` on the
adelic unitary group, for `T ∈ M_p(E)`, is the mean over `M ∈ M_p(𝔸) / M_p(E)` of
`ψ(tr(T M)) f(z_D(M) g)` (`TauCeti.IsotropicSplitting.centerCoeff`), where `z_D(M)` is the shear by
`M - M*`.

If `f` is left invariant under the rational points, `f_{D,T}` vanishes unless `T* = -T`, because
`z_D(M) = 1` for hermitian `M`. If `f` is also continuous, that is automorphic, then `f(g) = 0` as
soon as `f_{D,T}(g) = 0` for the skew-hermitian `T`. By weak approximation, `f = 0` as soon as the
coefficients at these `T` vanish at the finite points that are trivial at a given finite set of
places and at the conjugate places.

The coefficient is linear in `f`, so for a linear map with automorphic values `f_{D,T}(g)` is a
linear functional of the argument of the map.

## Main results

* `TauCeti.IsotropicSplitting.centerCoeff_eq_zero_of_conjTranspose_ne_neg`: only skew-hermitian
  indices have nonzero coefficients.
* `TauCeti.IsotropicSplitting.eq_zero_of_forall_centerCoeff_eq_zero`: vanishing at one point.
* `TauCeti.IsotropicSplitting.eq_zero_of_forall_centerCoeff_ofFinite_eq_zero`: vanishing
  everywhere, from the coefficients at finite points trivial at given places.
* `TauCeti.IsotropicSplitting.exists_linearMap_eq_centerCoeff`: for a linear map `𝒟` with
  automorphic values on a subspace `M`, the coefficient `w ↦ (𝒟 w)_{D,T}(g)` is on `M` the
  restriction of a linear functional.

## References

Adapted from `eq_zero_of_forall_centerCoeff_eq_zero` and the approximation step of
`New.Exchange.IsEquivariantLift.apply_eq_zero_of_centreCoeff_eq_zero` in
`src/New/Determinant/Exchange/StableSpacesStandardData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the vanishing at the other indices is a
step of the proof of the first result; here it is a separate statement. The linear functional is
adapted from `New.Exchange.IsEquivariantLift.exists_linear_centreCoeff` in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of the same repository and commit, where `𝒟` is an
equivariant lift.
-/

public section

noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)

/-- **Only skew-hermitian indices occur.** If `f` is left invariant under the rational points, its
Fourier coefficient `f_{D,T}` along the centre of the radical vanishes unless `T* = -T`. -/
theorem centerCoeff_eq_zero_of_conjTranspose_ne_neg {f : adelicUnitaryGroup E s → ℂ}
    (hΓ : ∀ γ ∈ V.rationalPoints, ∀ g, f (γ * g) = f g) {T : Matrix p p E} (hT : Tᴴ ≠ -T)
    (g : adelicUnitaryGroup E s) : D.centerCoeff T f g = 0 := by
  by_contra h
  -- translation by `z_D(M + M*) = 1` multiplies the coefficient by `ψ(tr(-T (M + M*)))`
  have hone (M : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) :
      adeleAddChar E (matrixProdTracePairing (-T + (-T)ᴴ) M) = 1 := by
    have hcancel : adeleAddChar E (matrixProdTracePairing (-T) (M + (M.1ᴴ, M.2ᴴ))) = 1 := by
      have h₁ := D.centerCoeff_adelicCenter_mul hΓ T (M + (M.1ᴴ, M.2ᴴ)) g
      rw [D.adelicCenter_eq_one_of_isHermitian (isHermitian_add_transpose_self M.1)
        (isHermitian_add_transpose_self M.2), one_mul, eq_comm, mul_eq_right₀ h] at h₁
      exact Circle.coe_eq_one.1 h₁
    simpa only [matrixProdTracePairing_add, map_add, AddChar.map_add_eq_mul,
      adeleAddChar_matrixProdTracePairing_conjTranspose] using hcancel
  have hzero : -T + (-T)ᴴ = 0 := by
    refine adeleAddChar_trace_map_mul_injective (funext fun x ↦ ?_)
    simpa [trace_map_mul_eq_prodEquiv] using hone (Matrix.prodEquiv p p _ _ x)
  have hneg : T = -Tᴴ := by simpa [neg_add_eq_zero] using hzero
  exact hT (neg_eq_iff_eq_neg.mpr hneg).symm

/-- **An automorphic function is determined by its coefficients along the centre of a radical.** If
`f` is automorphic and `f_{D,T}(g) = 0` for every skew-hermitian `T`, then `f(g) = 0`. -/
theorem eq_zero_of_forall_centerCoeff_eq_zero {f : adelicUnitaryGroup E s → ℂ}
    (hf : V.IsAutomorphicFunction f) {g : adelicUnitaryGroup E s}
    (h : ∀ T : Matrix p p E, Tᴴ = -T → D.centerCoeff T f g = 0) : f g = 0 := by
  have hF : (fun M ↦ f (D.adelicCenter M * g)) = 0 := by
    refine eq_zero_of_forall_quotientMean_adeleAddChar_matrixProdTracePairing_smul_eq_zero
      (hf.continuous.comp (D.continuous_adelicCenter.mul continuous_const)) (fun M N hN ↦ ?_)
      fun T ↦ ?_
    · obtain ⟨q, rfl⟩ := (mem_principalMatrixProdSubgroup E).mp hN
      rw [add_comm, adelicCenter_add, mul_assoc,
        hf.rationalPoint_mul (D.adelicCenter_mem_rationalPoints q)]
    · have hT : D.centerCoeff T f g = 0 := by
        by_cases hT : Tᴴ = -T
        · exact h T hT
        · exact D.centerCoeff_eq_zero_of_conjTranspose_ne_neg hf.rationalPoint_mul hT g
      simpa only [centerCoeff_def, ← matrixProdTracePairing_apply, smul_eq_mul] using hT
  simpa using congrFun hF 0

/-- **Vanishing of an automorphic function from its coefficients at finite points.** Let `S` be a
finite set of finite places. An automorphic function `f` is zero if `f_{D,T}((1, x)) = 0` for every
skew-hermitian `T` and every finite point `x` with component `1` at the places of `S ∪ conj S`. -/
theorem eq_zero_of_forall_centerCoeff_ofFinite_eq_zero {f : adelicUnitaryGroup E s → ℂ}
    (hf : V.IsAutomorphicFunction f) (S : Finset (HeightOneSpectrum (𝓞 E)))
    (h : ∀ T : Matrix p p E, Tᴴ = -T →
      ∀ x ∈ finiteAdelicUnitaryGroup.supportedOn E n (conjClosure S)ᶜ,
        D.centerCoeff T f (adelicUnitaryGroup.ofFinite E s x) = 0) : f = 0 := by
  refine (V.denseRange_mul_ofFinite S).equalizer hf.continuous continuous_const
    (funext fun ⟨γ, x⟩ ↦ ?_)
  exact (hf.rationalPoint_mul γ.property _).trans
    (D.eq_zero_of_forall_centerCoeff_eq_zero hf fun T hT ↦ h T hT x x.property)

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

end TauCeti.IsotropicSplitting
