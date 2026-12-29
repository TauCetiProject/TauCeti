/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Decay.Basic

/-!
# Theta integrals of local data

Let `E` be a CM field with Weil data `W`, containing primitive fourth and seventh roots of unity,
`S`, `T` framed hermitian spaces on `n`, `m`, `a` an automorphic character of `U(1)` and `θ` a form
on the space of data of `Hom(S, T)` invariant under its rational vectors. Let `π : 𝔸_f → F` read a
set `A` of finite places disjoint from its conjugate (`TauCeti.ReadsAt O A π`), for instance the
projection to the product `E_A` of the completions at a finite set `A`
(`TauCeti.readsAt_restrictAt`).

The **theta integral of a local datum** (`TauCeti.WeilData.localThetaIntegral`) of a Fock vector
`v` and a locally constant function `Ψ` with compact support on the `m × n` matrices over `F` is
`I(v, Ψ)(g) = ∫ θ(ω_{a,a}(g, h) D(v, Ψ)) dμ(h)`, where `D(v, Ψ) = v ⊗ ((Ψ ∘ π)·vac)` is the local
datum (`TauCeti.WeilData.localDatum`) and `μ` is a measure on `G(t)`. For a split tame character
`𝔠 = (ν, A)` of `U(1)`, `F = E_A`, `a = ν⁻¹ υ₁^⌊n/2⌋` and `μ` the quotient measure of `[U(T)]`,
this is the theta integral `I_𝔠(v, Ψ)` of `𝔠`; the constant terms of these integrals along
isotropic lines are computed from the line terms of their data.

If `Ψ` is supported on matrices `x` with `L xᵀ = 1` for some `L`, the theta kernel of `D(v, Ψ)` at
`(g, h)` is bounded by a moment of `v`, uniformly in `h`. So for a finite measure `μ` and a family
`v_y` of Fock vectors over an s-finite measure space `(Y, ρ)` all of whose moments are integrable in
`y`, the theta integral may be computed under the integral over `Y`
(`TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegral_integral`):
`I(∫ v_y dρ(y), Ψ)(g) = ∫ I(v_y, Ψ)(g) dρ(y)`. This applies to the cone integrals of a Fock vector,
whose theta integrals are the constant terms of theta integrals along an isotropic line.

## Main definitions

* `TauCeti.WeilData.localThetaIntegral`: the theta integral `I(v, Ψ)` of a local datum.

## Main results

* `TauCeti.WeilData.localThetaIntegral_smul_right`, `TauCeti.WeilData.localThetaIntegral_smul_left`
  and the `_zero` lemmas: `I(v, Ψ)` is homogeneous in `v` and in `Ψ`, and vanishes when either is
  `0`.
* `TauCeti.WeilData.exists_enorm_pairTheta_localDatum_le`: the kernel of `D(v, Ψ)` at `(g, h)` is
  at most `C M_N(v)`, with `C` and `N` independent of `h` and `v`.
* `TauCeti.WeilData.isTargetBounded_localDatum`: for `v` of finite moments and `Ψ` supported on
  matrices `x` with `L xᵀ = 1` for some `L`, `D(v, Ψ)` is target-bounded.
* `TauCeti.WeilData.localThetaIntegral_add_left`: for a finite measure, `v` of finite moments and
  `Ψ`, `Ψ'` supported on matrices `x` with `L xᵀ = 1` for some `L`, `I(v, Ψ)` is additive in `Ψ`.
* `TauCeti.WeilData.exists_linearMap_eq_thetaIntegral_localDatum`: under these hypotheses, and for
  any two characters of the pair, the theta integral of `D(v, Ψ)` is the value of a linear map of
  `Ψ`.
* `TauCeti.WeilData.integrable_pairTheta_localDatum`: integrability of the kernel on `G(t) × Y`.
* `TauCeti.WeilData.localThetaIntegral_integral`: the theta integral of an integral of Fock vectors
  is the integral of the theta integrals.

## References

Ported from `New.Exchange.thetaLarge` in `src/Lib/Weil/DualPair/ThetaIntegrals.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the character of the Weil
representation is `ν⁻¹ υ₁^⌊n/2⌋` for the bundled split tame character `𝔠 = (ν, A)`, the finite
places are read through the completions at `A` and the measure is the quotient measure of
`[U(T)]`; here the character `a`, the reading map `π` and the measure `μ` are parameters.
The bound on the kernel and the theta integral of an integral of Fock vectors are adapted from
`New.Exchange.integrable_theta_cone` and `New.Exchange.integral_coneKernel` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of the same repository. There the family of
Fock vectors is the integrand of a cone integral and `Ψ` is a standard row datum; here both are
arbitrary. Target-boundedness, additivity and the linear map are adapted from
`New.Exchange.exists_linear_thetaLarge` in
`src/New/Determinant/Exchange/EquivariantDifference.lean` of the same repository, where the theta
integral is extended to a linear map of the datum.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open scoped ENNReal
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [Ring F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  {Φ : CMType E} (W : WeilData Φ) {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [DecidableEq (InfinitePlace E)] {s : n → ℤˣ} {t : m → ℤˣ}
  {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t}
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) {θ : W.spaceOfData (pairSigns t s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (S.hom T).rationalVectors θ)
  [MeasurableSpace (adelicUnitaryGroup E t)] (μ : Measure (adelicUnitaryGroup E t))
  (hc : indicatorOne (K := E) A * star (indicatorOne (K := E) A) = 0) (h : ReadsAt O A π)

/-- The **theta integral of a local datum**
`I(v, Ψ)(g) = ∫ θ(ω_{a,a}(g, h)(v ⊗ (Ψ ∘ π)·vac)) dμ(h)` of a Fock vector `v` of the real
coordinates of `Hom(S, T)` and a locally constant function `Ψ` with compact support on the
`m × n` matrices over `F`, for the measure `μ` on `G(t)`. -/
def localThetaIntegral (Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    adelicUnitaryGroup E s → ℂ :=
  (W.pairThetaKernel a a h₄ h₇ hθ).thetaIntegral μ (W.localDatum (pairSigns t s) hc h Ψ v)

/-- The theta integral of a local datum is the theta integral, for the kernel of the pair with
both characters `a`, of the local datum `v ⊗ (Ψ ∘ π)·vac`. -/
theorem localThetaIntegral_def (Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ v =
      (W.pairThetaKernel a a h₄ h₇ hθ).thetaIntegral μ (W.localDatum (pairSigns t s) hc h Ψ v) :=
  (rfl)

/-- The theta integral of a local datum at `g` is `∫ θ(ω_{a,a}(g, h)(v ⊗ (Ψ ∘ π)·vac)) dμ(h)`. -/
theorem localThetaIntegral_apply (Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (g : adelicUnitaryGroup E s) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ v g =
      ∫ x, θ (W.pairWeilRep s t a a h₄ h₇ (g, x) (W.localDatum (pairSigns t s) hc h Ψ v)) ∂μ := by
  rw [localThetaIntegral_def, FramedHermitianSpace.ThetaKernel.thetaIntegral_def,
    pairThetaKernel_omega, pairThetaKernel_theta]

/-- The theta integral of the local datum of the Fock vector `0` is `0`. -/
@[simp]
theorem localThetaIntegral_zero_right (Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ 0 = 0 := by
  simp [localThetaIntegral_def]

/-- The theta integral of a local datum is homogeneous in the Fock vector. -/
theorem localThetaIntegral_smul_right (Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ)
    (c : ℂ) (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ (c • v) =
      c • W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ v := by
  rw [localThetaIntegral_def, localDatum_smul_right,
    FramedHermitianSpace.ThetaKernel.thetaIntegral_smul,
    localThetaIntegral_def]

/-- The theta integral of the local datum of the function `0` is `0`. -/
@[simp]
theorem localThetaIntegral_zero_left
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h 0 v = 0 := by
  simp [localThetaIntegral_def]

/-- The theta integral of a local datum is homogeneous in the function `Ψ`. -/
theorem localThetaIntegral_smul_left (Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ)
    (c : ℂ) (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h (c • Ψ) v =
      c • W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ v := by
  rw [localThetaIntegral_def, localDatum_smul_left,
    FramedHermitianSpace.ThetaKernel.thetaIntegral_smul,
    localThetaIntegral_def]

section Bound

variable [Nontrivial F] {Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ}
  (hΨ : ∀ x, Ψ.val x ≠ 0 → ∃ L : Matrix m n F, L * (of (Function.curry x))ᵀ = 1)

omit [IsCMField E] [DecidableEq n] [Fintype m] [DecidableEq (InfinitePlace E)] [Nontrivial F] in
include hΨ in
/-- The support condition on `Ψ`, read on finite adelic matrices `y` through `π`: the matrix of
`π ∘ y` is the entrywise image under `π` of the matrix of `y`. -/
private theorem exists_mul_transpose_map_eq_one (y : m × n → 𝔸ᶠ[E]) (hy : Ψ.val (π ∘ y) ≠ 0) :
    ∃ L : Matrix m n F, L * ((of (Function.curry y)).map π)ᵀ = 1 := by
  have hy' : (of (Function.curry y)).map π = of (Function.curry (π ∘ y)) := by ext; rfl
  exact hy' ▸ hΨ (π ∘ y) hy

omit [MeasurableSpace (adelicUnitaryGroup E t)] in
include hθ hΨ in
/-- **The theta kernel of a local datum is bounded by a moment of the Fock vector.** If `Ψ` is
supported on `m × n` matrices `x` with `L xᵀ = 1` for some `L`, then for every `g` there are `N` and
a finite `C` with `|θ(ω_{a,b}(g, h) D(v, Ψ))| ≤ C M_N(v)` for all `h` and all Fock vectors `v`. -/
theorem exists_enorm_pairTheta_localDatum_le (g : adelicUnitaryGroup E s) :
    ∃ (N : ℕ) (C : ℝ≥0∞), C ≠ ⊤ ∧ ∀ (x : adelicUnitaryGroup E t)
      (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))),
      ‖W.pairTheta a b h₄ h₇ θ (W.localDatum (pairSigns t s) hc h Ψ v) (g, x)‖ₑ ≤
        C * Fock.moment N v := by
  obtain ⟨B, N, C, h_decay⟩ := W.exists_norm_pairTheta_mul_height_pow_le_of_onto h₄ h₇ a b hθ π hc
    (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
      (LocallyConstant.mem_compactlySupported.1 Ψ.property))
    (exists_mul_transpose_map_eq_one hΨ) (W.dataVacuum_mem_finitePart (pairSigns t s)) 0
  -- The added `1` makes the bound infinite when the moment is.
  refine ⟨N, ENNReal.ofReal (|C * S.height g ^ B| + 1), ENNReal.ofReal_ne_top, fun x v ↦ ?_⟩
  by_cases hv : Fock.moment N v = ⊤
  · rw [hv, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  · have h_le := h_decay v g x hv
    rw [pow_zero, mul_one] at h_le
    rw [localDatum_def, ← ENNReal.ofReal_toReal hv, ← ENNReal.ofReal_mul (by positivity),
      ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (h_le.trans ?_)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (lt_add_one _).le)
      ENNReal.toReal_nonneg

omit [MeasurableSpace (adelicUnitaryGroup E t)] in
include hθ hΨ in
/-- **Local data on matrices with left invertible transpose are target-bounded.** If `Ψ` is
supported on `m × n` matrices `x` with `L xᵀ = 1` for some `L`, and `v` has finite moments, then
the local datum `D(v, Ψ)` is target-bounded for the theta kernel of the pair. -/
theorem isTargetBounded_localDatum
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))}
    (hv : Fock.HasFiniteMoments v) :
    (W.pairThetaKernel a b h₄ h₇ hθ).IsTargetBounded (W.localDatum (pairSigns t s) hc h Ψ v) := by
  rw [localDatum_def]
  exact W.isTargetBounded_realIntegrated_schrodingerOp_of_onto h₄ h₇ a b hθ π hc
    (h.isSchwartzBruhatAbove_comp Ψ.val.isLocallyConstant
      (LocallyConstant.mem_compactlySupported.1 Ψ.property))
    (exists_mul_transpose_map_eq_one hΨ) (W.dataVacuum_mem_finitePart (pairSigns t s)) hv

end Bound

section Add

variable [Nontrivial F] [OpensMeasurableSpace (adelicUnitaryGroup E t)] [IsFiniteMeasure μ]

/-- **The theta integral of a local datum is additive in the function**, for a finite measure, a
Fock vector `v` of finite moments and functions `Ψ`, `Ψ'` supported on `m × n` matrices `x` with
`L xᵀ = 1` for some `L`. -/
theorem localThetaIntegral_add_left {Ψ Ψ' : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ}
    (hΨ : ∀ x, Ψ.val x ≠ 0 → ∃ L : Matrix m n F, L * (of (Function.curry x))ᵀ = 1)
    (hΨ' : ∀ x, Ψ'.val x ≠ 0 → ∃ L : Matrix m n F, L * (of (Function.curry x))ᵀ = 1)
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))}
    (hv : Fock.HasFiniteMoments v) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h (Ψ + Ψ') v =
      W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ v + W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ' v := by
  rw [localThetaIntegral_def, localDatum_add_left,
    (W.isTargetBounded_localDatum a a h₄ h₇ hθ hc h hΨ hv).thetaIntegral_add μ
      (W.isTargetBounded_localDatum a a h₄ h₇ hθ hc h hΨ' hv),
    localThetaIntegral_def, localThetaIntegral_def]

include hθ in
/-- **Theta integrals of local data as a linear map of the function.** For a finite measure and a
Fock vector `v` of finite moments, some linear map of `Ψ` agrees with the theta integral of the
local datum `D(v, Ψ)`, for the kernel of the pair with characters `a` and `b`, on the functions `Ψ`
supported on `m × n` matrices `x` with `L xᵀ = 1` for some `L`. -/
theorem exists_linearMap_eq_thetaIntegral_localDatum
    {v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))}
    (hv : Fock.HasFiniteMoments v) :
    ∃ Λ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ →ₗ[ℂ] adelicUnitaryGroup E s → ℂ,
      ∀ Ψ, (∀ x, Ψ.val x ≠ 0 → ∃ L : Matrix m n F, L * (of (Function.curry x))ᵀ = 1) →
        Λ Ψ = (W.pairThetaKernel a b h₄ h₇ hθ).thetaIntegral μ
          (W.localDatum (pairSigns t s) hc h Ψ v) := by
  obtain ⟨Λ, hΛ⟩ := (W.pairThetaKernel a b h₄ h₇ hθ).exists_linearMap_eq_thetaIntegral μ
  -- the local datum is linear in `Ψ`
  let D : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ →ₗ[ℂ]
      W.spaceOfData (pairSigns t s) :=
    { toFun Ψ := W.localDatum (pairSigns t s) hc h Ψ v
      map_add' Ψ Ψ' := W.localDatum_add_left _ hc h Ψ Ψ' v
      map_smul' c Ψ := W.localDatum_smul_left _ hc h Ψ c v }
  have hD (Ψ) : D Ψ = W.localDatum (pairSigns t s) hc h Ψ v := by
    simp only [D, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨Λ ∘ₗ D, fun Ψ hΨ ↦ ?_⟩
  rw [LinearMap.comp_apply, hD]
  exact hΛ _ (W.isTargetBounded_localDatum a b h₄ h₇ hθ hc h hΨ hv)

end Add

section Integral

variable [Nontrivial F] {Ψ : LocallyConstant.compactlySupported ℂ (m × n → F) ℂ}
  (hΨ : ∀ x, Ψ.val x ≠ 0 → ∃ L : Matrix m n F, L * (of (Function.curry x))ᵀ = 1)
  [OpensMeasurableSpace (adelicUnitaryGroup E t)] [IsFiniteMeasure μ]
  {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
  {v : Y → Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))}
  (hv : AEStronglyMeasurable v ρ) (hv_moment : ∀ N, ∫⁻ y, Fock.moment N (v y) ∂ρ ≠ ⊤)

include hθ hΨ hv hv_moment in
/-- **The theta kernel of a family of local data is integrable.** Let `Ψ` be supported on `m × n`
matrices `x` with `L xᵀ = 1` for some `L`, let `μ` be a finite measure on `G(t)`, and let `v_y` be
an a.e. strongly measurable family of Fock vectors over `(Y, ρ)` with `∫ M_N(v_y) dρ(y) < ∞` for
every `N`. Then `(x, y) ↦ θ(ω_{a,b}(g, x) D(v_y, Ψ))` is integrable on `G(t) × Y` for every `g`. -/
theorem integrable_pairTheta_localDatum (g : adelicUnitaryGroup E s) :
    Integrable (fun p : adelicUnitaryGroup E t × Y ↦
      W.pairTheta a b h₄ h₇ θ (W.localDatum (pairSigns t s) hc h Ψ (v p.2)) (g, p.1))
      (μ.prod ρ) := by
  obtain ⟨N, C, hC, h_le⟩ := W.exists_enorm_pairTheta_localDatum_le a b h₄ h₇ hθ hc h hΨ g
  have h_cont : Continuous (Function.uncurry fun (x : adelicUnitaryGroup E t)
      (w : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s))) ↦
      W.pairTheta a b h₄ h₇ θ (W.localDatum (pairSigns t s) hc h Ψ w) (g, x)) :=
    (W.continuous_pairTheta a b h₄ h₇ θ).comp
      (((W.continuous_localDatum _ hc h Ψ).comp continuous_snd).prodMk
        (continuous_const.prodMk continuous_fst))
  refine ⟨h_cont.comp_aestronglyMeasurable₂ measurable_fst.aestronglyMeasurable hv.comp_snd,
    hasFiniteIntegral_iff_eNorm.2 ?_⟩
  calc ∫⁻ p, ‖W.pairTheta a b h₄ h₇ θ (W.localDatum (pairSigns t s) hc h Ψ (v p.2)) (g, p.1)‖ₑ
        ∂μ.prod ρ
      ≤ ∫⁻ p : adelicUnitaryGroup E t × Y, C * Fock.moment N (v p.2) ∂μ.prod ρ :=
        lintegral_mono fun p ↦ h_le p.1 (v p.2)
    _ ≤ ∫⁻ _ : adelicUnitaryGroup E t, ∫⁻ y, C * Fock.moment N (v y) ∂ρ ∂μ :=
        lintegral_prod_le _
    _ < ⊤ := by
        rw [lintegral_const, lintegral_const_mul' _ _ hC]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top (hv_moment N).lt_top)
          (measure_lt_top μ _)

variable [SFinite ρ]

include hΨ hv hv_moment in
/-- **The theta integral of an integral of Fock vectors, over the product.** Under the hypotheses of
`integrable_pairTheta_localDatum`, with `ρ` s-finite, the theta integral at `g` of the local datum
of `∫ v_y dρ(y)` is the integral of `θ(ω_{a,a}(g, x) D(v_y, Ψ))` over `(x, y) ∈ G(t) × Y`. -/
theorem localThetaIntegral_integral_eq_integral_prod (g : adelicUnitaryGroup E s) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ (∫ y, v y ∂ρ) g =
      ∫ p : adelicUnitaryGroup E t × Y,
        W.pairTheta a a h₄ h₇ θ (W.localDatum (pairSigns t s) hc h Ψ (v p.2)) (g, p.1)
          ∂μ.prod ρ := by
  have hv_int := (Fock.hasFiniteMoments_integral hv hv_moment).1
  have h_datum : Integrable (fun y ↦ W.localDatum (pairSigns t s) hc h Ψ (v y)) ρ := by
    simp only [localDatum_def]
    exact ((W.realIntegrated (pairSigns t s)).flip _).integrable_comp hv_int
  rw [localThetaIntegral_def, W.localDatum_integral _ hc h Ψ hv_int,
    FramedHermitianSpace.ThetaKernel.thetaIntegral_integral_eq_integral_prod _ μ h_datum
      (by simpa only [pairThetaKernel_omega, pairThetaKernel_theta, pairTheta_apply] using
        W.integrable_pairTheta_localDatum a a h₄ h₇ hθ μ hc h hΨ hv hv_moment g)]
  simp only [pairThetaKernel_omega, pairThetaKernel_theta, pairTheta_apply]

include hΨ hv hv_moment in
/-- **The theta integral of an integral of Fock vectors** is the integral of the theta integrals.
Let `Ψ` be supported on `m × n` matrices `x` with `L xᵀ = 1` for some `L`, let `μ` be a finite
measure on `G(t)`, `ρ` an s-finite measure on `Y`, and `v_y` an a.e. strongly measurable family of
Fock vectors over `(Y, ρ)` with `∫ M_N(v_y) dρ(y) < ∞` for every `N`. Then
`I(∫ v_y dρ(y), Ψ)(g) = ∫ I(v_y, Ψ)(g) dρ(y)`. -/
theorem localThetaIntegral_integral (g : adelicUnitaryGroup E s) :
    W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ (∫ y, v y ∂ρ) g =
      ∫ y, W.localThetaIntegral a h₄ h₇ hθ μ hc h Ψ (v y) g ∂ρ := by
  rw [W.localThetaIntegral_integral_eq_integral_prod a h₄ h₇ hθ μ hc h hΨ hv hv_moment,
    integral_prod_symm _
      (W.integrable_pairTheta_localDatum a a h₄ h₇ hθ μ hc h hΨ hv hv_moment g)]
  simp only [localThetaIntegral_apply, pairTheta_apply]

end Integral

end WeilData

end TauCeti
