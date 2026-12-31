/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.SelfDual
public import TauCeti.Analysis.Complex.AppellHumbert.StarDotProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FrameLattice
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# The theta dictionary for the standard lattice

Let `E` be a CM field with a CM type `Φ` and Weil data `(j, α, υ)`, and let `n` be a finite set.
A rational vector `γ ∈ Eⁿ` has a *finite image* `α⁻¹ γ ∈ 𝔸_fⁿ` (`TauCeti.WeilData.finImage`) and
a *real image* `u_γ = (κ_w⁻¹ Φ_w(γ_i))_{w,i} ∈ ℂ^{Φ × n}` (`TauCeti.WeilData.realImage`), the
two coordinates of the adelic vector `γ` in the real and finite coordinates of the Weil data. Let
`𝔞₀ⁿ = Eⁿ ∩ α Ôⁿ` (`TauCeti.WeilData.idealLattice`), the vectors whose finite image is integral.

On `ℂ^{Φ × n}` take the form `B (u, z) = u* z` (`TauCeti.Fock.starDotProductForm`), whose
Riemann form is `E (u, v) = -Im (u* v) / π`. With the semicharacter `u_γ ↦ semi(α⁻¹ γ)⁻¹` on
the real images of `𝔞₀ⁿ` (`TauCeti.WeilData.realLattice`) it is an Appell–Humbert datum
(`TauCeti.WeilData.thetaDatum`). Its twisted translations `T_γ = T_{u_γ}` are the translations
`(T_γ F)(z) = exp (-(u_γ* z + |u_γ|²/2)) F (z + u_γ)`, and its theta functions are the *theta
functions for `𝔞₀ⁿ`*: the entire functions fixed by the signed translations
`S_γ = semi(α⁻¹ γ) T_γ`, `γ ∈ 𝔞₀ⁿ` (`TauCeti.WeilData.mem_thetaSpace_thetaDatum_iff`).

* **Product formula.** `exp (π i E (u_γ, u_y)) = ψ₀(½ (α⁻¹ γ)* (α⁻¹ y))`
  (`TauCeti.WeilData.selfDualAddChar_half_star_finImage_dotProduct`) and
  `exp (2πi E (u_γ, u_y)) = ψ₀((α⁻¹ γ)* (α⁻¹ y))`
  (`TauCeti.WeilData.circleExp_riemannForm_thetaDatum_realImage`): the adelic Heisenberg datum
  is trivial on rational vectors, and in coordinates it is the Fock datum times the finite datum.
* **Canonical semicharacter.** If every embedding of the CM type sends the trace-one element `c₀`
  of the Weil data to `ω`, then `semi(α⁻¹ γ) = exp (π i E (conj ω u_γ, u_γ))`
  (`TauCeti.WeilData.semichar_finImage_eq_circleExp`), and its inverse is
  `exp (π i E (u_γ, conj ω u_γ))` (`TauCeti.WeilData.inv_semichar_finImage_eq_circleExp`).
  Combined with `TauCeti.WeilData.semichar_thetaDatum_realLatticeEquiv`, this makes the
  semicharacter of the theta datum on the real images of `𝔞₀ⁿ` the canonical one
  `u ↦ exp (π i E (u, conj ω u))`.
* **Self-duality.** `γ ∈ 𝔞₀ⁿ` exactly when `exp (2πi E (u_γ, u_y)) = 1` for all `y ∈ 𝔞₀ⁿ`
  (`TauCeti.WeilData.mem_idealLattice_iff_forall_circleExp`), because `Ôⁿ` is self-dual for `ψ₀`
  and `Eⁿ` is dense in `𝔸_fⁿ`; for `δ ∈ Eˣ`, `star δ • 𝔞₀ⁿ` is the dual of `δ⁻¹ 𝔞₀ⁿ`
  (`TauCeti.WeilData.mem_star_smul_idealLattice_iff`).
* **Signed translations.** On `𝔞₀ⁿ`, `S_{γ + γ'} = S_γ S_{γ'}`
  (`TauCeti.WeilData.semichar_smul_twistedTranslate_add`). The signs `semi(α⁻¹ γ)`, `γ ∈ 𝔞₀ⁿ`,
  are `±1` (`TauCeti.WeilData.semichar_sq_of_forall_mem`, and on the lattice of real images
  `TauCeti.WeilData.semichar_thetaDatum_sq`); their value `(-1)^k` with
  `k = Σ_{w,i} |Φ_w(γ_i)|²` is computed in
  `TauCeti.WeilData.exists_vectorLength_sq_eq_and_semichar_finImage_eq_neg_one_zpow`.
* **Lattice.** The real images of `𝔞₀ⁿ` form a full lattice in `ℂ^{Φ × n}`, the mixed image of the
  frame lattice of the scalar matrix `α` read in real coordinates.
* **Dimension one.** The datum is positive and its lattice is self-dual for its Riemann form
  (`TauCeti.WeilData.dualSubmodule_riemannForm_thetaDatum`), so its theta functions form a line
  (`TauCeti.WeilData.finrank_thetaSpace_thetaDatum`), by Frobenius' dimension formula.

## Attribution

Adapted from `New.idealLattice`, `New.ratShift`, `New.ratRiemannForm`, `New.exp_ratRiemannForm`,
`New.mem_idealLattice_iff_ratPhase`, `New.mem_star_smul_idealLattice_iff`,
`New.semichar_finiteImage_add`, `New.signedShift_add`, `New.IsThetaFunction`, `New.realLattice`,
`New.mem_thetaSpace_iff_isThetaFunction`, `New.isAppellHumbert_realLattice`,
`New.dualLattice_fockForm_le_realLattice` and `New.finrank_thetaSpace_realLattice` in
`src/Lib/Weil/Construction/ThetaDictionary.lean`, and from `New.semichar_finiteImage` in
`src/Lib/Weil/Construction/ThetaJets.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). Here the statements are made on Tau Ceti's
Weil data, real coordinates and Appell–Humbert data: the theta functions are the theta space of
an Appell–Humbert datum, the lattice comes from the frame lattice of `α`, and the semicharacter
is defined on the lattice directly.

## References

* A. Beauville, *Theta functions, old and new*, Theorem 3.5.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix Complex Module
open scoped NumberField NumberField.AdeleRing Real ComplexConjugate Pointwise nonZeroDivisors
open TauCeti.GlobalNumberFields

namespace TauCeti

namespace WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### The product formula -/

section ProductFormula

variable {n : Type*} [Fintype n]

open Fock in
/-- **The product formula.** For rational vectors `γ, y ∈ Eⁿ`, with real images `u_γ, u_y` and
finite images `α⁻¹ γ, α⁻¹ y`, `ψ₀(½ (α⁻¹ γ)* (α⁻¹ y)) = exp (π i E (u_γ, u_y))`, where
`E (u, v) = -Im (u* v) / π` is the Riemann form of `B (u, z) = u* z`. -/
theorem selfDualAddChar_half_star_finImage_dotProduct (γ y : n → E) :
    W.selfDualAddChar (algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star (W.finImage γ) ⬝ᵥ W.finImage y)) =
      Circle.exp (π * (starDotProductForm _).riemannForm (W.realImage γ) (W.realImage y)) := by
  classical
  -- The adelic datum is trivial on rational vectors, as `ψ` is trivial on `E`.
  have h_one : adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint 1
      (W.coordEquiv (W.realImage y, W.finImage y))
      (W.coordEquiv (W.realImage γ, W.finImage γ)) = 1 := by
    rw [coordEquiv_realImage_finImage, coordEquiv_realImage_finImage, adelicHeisenbergDatum_apply]
    simp only [Pi.one_apply, Units.val_one, Int.cast_one, diagonal_one, one_mulVec]
    simp only [dotProduct, Pi.star_apply, ← algebraMap_star_comm, ← map_mul, ← map_sum,
      infiniteAdeleAddChar_algebraMap, finiteAdeleAddChar_algebraMap, Circle.coe_inv,
      inv_mul_cancel₀ (Circle.coe_ne_zero _)]
  rw [W.adelicHeisenbergDatum_coordEquiv, heisenbergDatum_apply] at h_one
  -- The Fock datum is `exp (-π i E (u_γ, u_y))`.
  have h_fock : (star (W.realImage γ) ⬝ᵥ signMatrix (blockSign (InfinitePlace E) 1) *ᵥ
        W.realImage y - star (W.realImage y) ⬝ᵥ signMatrix (blockSign (InfinitePlace E) 1) *ᵥ
        W.realImage γ) / 2 =
      -(↑(π * (starDotProductForm _).riemannForm (W.realImage γ) (W.realImage y)) * I) := by
    -- All the signs are `+1`, so the Fock form is `u* v`, and `v* u` is its conjugate.
    have h_sign : signMatrix (blockSign (InfinitePlace E) (1 : n → ℤˣ)) = 1 := by
      simp [signMatrix_eq_diagonal]
    rw [h_sign, one_mulVec, one_mulVec, star_dotProduct (W.realImage y), RCLike.star_def, sub_conj,
      riemannForm_starDotProductForm_apply]
    field_simp
    push_cast
    ring
  apply Circle.ext
  rw [h_fock, exp_neg, inv_mul_eq_one₀ (exp_ne_zero _)] at h_one
  rw [Circle.coe_exp, ← h_one]

/-- **The phase of two rational vectors.** `ψ₀((α⁻¹ γ)* (α⁻¹ y)) = exp (2πi E (u_γ, u_y))`. -/
theorem selfDualAddChar_star_finImage_dotProduct (γ y : n → E) :
    W.selfDualAddChar (star (W.finImage γ) ⬝ᵥ W.finImage y) =
      Circle.exp (2 * π *
        (Fock.starDotProductForm _).riemannForm (W.realImage γ) (W.realImage y)) := by
  have h := W.selfDualAddChar_algebraMap_div_two_mul_sq 1 (star (W.finImage γ) ⬝ᵥ W.finImage y)
  rw [map_one, one_mul, one_div, W.selfDualAddChar_half_star_finImage_dotProduct, sq,
    ← Circle.exp_add] at h
  rw [← h]
  ring_nf

/-- **The semicharacter at a rational vector.** If every embedding of the CM type sends the
trace-one element `c₀` to `ω`, then `semi(α⁻¹ γ) = exp (π i E (conj ω u_γ, u_γ))`, where
`E (u, v) = -Im (u* v) / π` is the Riemann form of `B (u, z) = u* z`. -/
theorem semichar_finImage_eq_circleExp {ω : ℂ} (hω : ∀ τ, Φ.embedding τ W.traceOne = ω)
    (γ : n → E) :
    W.semichar (W.finImage γ) = Circle.exp (π *
      (Fock.starDotProductForm _).riemannForm (conj ω • W.realImage γ) (W.realImage γ)) := by
  -- With `c = star c₀`: `u_{c γ} = conj ω u_γ` and `semi(α⁻¹ γ) = ψ₀(½ (α⁻¹ c γ)* (α⁻¹ γ))`.
  have h_real : W.realImage (star W.traceOne • γ) = conj ω • W.realImage γ := by
    rw [realImage_smul]
    funext p
    rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, IsCMField.star_eq_complexConj,
      IsCMField.complexEmbedding_complexConj, hω]
  rw [← h_real, ← W.selfDualAddChar_half_star_finImage_dotProduct, semichar_apply]
  congr 1
  rw [finImage_smul, star_smul, smul_dotProduct, ← algebraMap_star_comm, star_star, smul_eq_mul]
  simp only [div_eq_mul_inv, map_mul, dotProduct, Pi.star_apply]
  ring

/-- **The inverse semicharacter at a rational vector.** If every embedding of the CM type sends
the trace-one element to `ω`, then `semi(α⁻¹ γ)⁻¹ = exp (π i E (u_γ, conj ω u_γ))`. Combined with
`TauCeti.WeilData.semichar_thetaDatum_realLatticeEquiv`, this makes the semicharacter of the theta
datum on the real images of `𝔞₀ⁿ` the canonical one `u ↦ exp (π i E (u, conj ω u))`. -/
theorem inv_semichar_finImage_eq_circleExp {ω : ℂ} (hω : ∀ τ, Φ.embedding τ W.traceOne = ω)
    (γ : n → E) :
    (W.semichar (W.finImage γ))⁻¹ = Circle.exp (π *
      (Fock.starDotProductForm _).riemannForm (W.realImage γ) (conj ω • W.realImage γ)) := by
  rw [W.semichar_finImage_eq_circleExp hω, ← Circle.exp_neg,
    ContinuousLinearMap.riemannForm_swap _ (W.realImage γ), mul_neg, neg_neg]

end ProductFormula

/-! ### The lattice `𝔞₀ⁿ` -/

section IdealLattice

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The lattice `𝔞₀ⁿ = Eⁿ ∩ α Ôⁿ` of the rational vectors whose finite image `α⁻¹ γ` is
integral, the frame lattice of the scalar matrix `α`. -/
def idealLattice : Submodule (𝓞 E) (n → E) :=
  (GeneralLinearGroup.scalar n W.α).frameLattice

/-- `𝔞₀ⁿ` is the frame lattice of the scalar matrix `α`. -/
theorem idealLattice_eq_frameLattice :
    W.idealLattice n = (GeneralLinearGroup.scalar n W.α).frameLattice :=
  (rfl)

/-- `𝔞₀ⁿ` is a finitely generated `𝓞 E`-module. -/
instance : Module.Finite (𝓞 E) (W.idealLattice n) := by
  rw [idealLattice_eq_frameLattice]
  infer_instance

variable {n}

/-- A rational vector lies in `𝔞₀ⁿ` exactly when its finite image is integral. -/
theorem mem_idealLattice {γ : n → E} :
    γ ∈ W.idealLattice n ↔ W.finImage γ ∈ piIntegralAdeles (𝓞 E) E n := by
  rw [idealLattice_eq_frameLattice, GeneralLinearGroup.mem_frameLattice_iff, mem_piIntegralAdeles,
    ← map_inv, GeneralLinearGroup.coe_scalar, finImage_def]
  simp [Units.smul_def, Matrix.scalar_apply, mulVec_diagonal]

/-- `𝔞₀ⁿ` is the Cartesian power of the fractional ideal `toFractionalIdeal W.α`. -/
theorem idealLattice_eq_pi :
    W.idealLattice n =
      Submodule.pi Set.univ fun _ : n ↦ (toFractionalIdeal W.α : Submodule (𝓞 E) E) := by
  ext γ
  simp only [W.mem_idealLattice, mem_piIntegralAdeles, W.finImage_def, Submodule.mem_pi,
    Set.mem_univ, forall_const, FractionalIdeal.mem_coeToSubmodule, Pi.smul_apply, Units.smul_def,
    smul_eq_mul, ← algebraMap_mem_finiteAdelicIdeal_iff, mem_finiteAdelicIdeal_iff W.α rfl]

/-- Scaling `𝔞₀ⁿ` by `c ∈ E` gives the Cartesian power of the scaled fractional ideal
`(c) * toFractionalIdeal W.α`. -/
theorem smul_idealLattice_eq_pi (c : E) :
    c • W.idealLattice n =
      Submodule.pi Set.univ fun _ : n ↦
        ((FractionalIdeal.spanSingleton (𝓞 E)⁰ c * toFractionalIdeal W.α :
          FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E) := by
  rw [W.idealLattice_eq_pi, ← SetLike.coe_set_eq, Submodule.coe_pointwise_smul,
    Submodule.coe_pi, Submodule.coe_pi, Set.smul_set_univ_pi]
  simp only [FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.coeToSubmodule_spanSingleton,
    Submodule.span_singleton_mul, Submodule.coe_pointwise_smul, Pi.smul_def]

/-- **`𝔞₀ⁿ` is self-dual for `ψ₀`**: `γ ∈ 𝔞₀ⁿ` exactly when `ψ₀((α⁻¹ γ)* (α⁻¹ y)) = 1` for every
`y ∈ 𝔞₀ⁿ`. -/
theorem mem_idealLattice_iff_forall_selfDualAddChar {γ : n → E} :
    γ ∈ W.idealLattice n ↔
      ∀ y ∈ W.idealLattice n, W.selfDualAddChar (star (W.finImage γ) ⬝ᵥ W.finImage y) = 1 := by
  rw [mem_idealLattice, ← W.forall_selfDualAddChar_star_dotProduct_eq_one_iff]
  refine ⟨fun h y hy ↦ h _ (W.mem_idealLattice.1 hy), fun h z hz ↦ ?_⟩
  -- `Ôⁿ` is open and finite images are dense, so `z` is a limit of finite images of `𝔞₀ⁿ`.
  have hz' := W.denseRange_finImage.open_subset_closure_inter (isOpen_piIntegralAdeles _ _ _) hz
  refine ((isClosed_eq (W.continuous_selfDualAddChar.comp (by fun_prop))
    continuous_const).closure_subset_iff.2 ?_) hz'
  rintro _ ⟨hmem, y, rfl⟩
  exact h y (W.mem_idealLattice.2 hmem)

/-- **`𝔞₀ⁿ` is self-dual for the Riemann form**: `γ ∈ 𝔞₀ⁿ` exactly when `exp (2πi E (u_γ, u_y))`
is `1` for every `y ∈ 𝔞₀ⁿ`, where `E (u, v) = -Im (u* v) / π`. -/
theorem mem_idealLattice_iff_forall_circleExp {γ : n → E} :
    γ ∈ W.idealLattice n ↔ ∀ y ∈ W.idealLattice n, Circle.exp (2 * π *
      (Fock.starDotProductForm _).riemannForm (W.realImage γ) (W.realImage y)) = 1 := by
  rw [mem_idealLattice_iff_forall_selfDualAddChar]
  simp only [selfDualAddChar_star_finImage_dotProduct]

/-- **`star δ • 𝔞₀ⁿ` is the dual of `δ⁻¹ 𝔞₀ⁿ`** for `δ ≠ 0`: `γ ∈ star δ • 𝔞₀ⁿ` exactly when
`ψ₀((α⁻¹ γ)* (α⁻¹ y)) = 1` for every `y ∈ δ⁻¹ 𝔞₀ⁿ`. -/
theorem mem_star_smul_idealLattice_iff {δ : E} (hδ : δ ≠ 0) {γ : n → E} :
    γ ∈ star δ • W.idealLattice n ↔ ∀ y ∈ δ⁻¹ • W.idealLattice n,
      W.selfDualAddChar (star (W.finImage γ) ⬝ᵥ W.finImage y) = 1 := by
  have h_star : star δ ≠ 0 := star_ne_zero.2 hδ
  have h_pair (y : n → E) : star (W.finImage ((star δ)⁻¹ • γ)) ⬝ᵥ W.finImage y =
      star (W.finImage γ) ⬝ᵥ W.finImage (δ⁻¹ • y) := by
    rw [finImage_smul, finImage_smul, star_smul, smul_dotProduct, dotProduct_smul,
      ← algebraMap_star_comm, star_inv₀, star_star]
  -- `γ ∈ star δ • 𝔞₀ⁿ` means `(star δ)⁻¹ • γ ∈ 𝔞₀ⁿ`, and `y ↦ δ⁻¹ y` identifies `𝔞₀ⁿ`
  -- with `δ⁻¹ 𝔞₀ⁿ`.
  refine (Set.mem_smul_set_iff_inv_smul_mem₀ h_star (W.idealLattice n : Set (n → E)) γ).trans ?_
  rw [SetLike.mem_coe, mem_idealLattice_iff_forall_selfDualAddChar]
  simp only [h_pair]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ h _ ?_⟩
  · simpa only [inv_inv, inv_smul_smul₀ hδ] using
      h _ ((Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hδ) _ y).1 hy)
  · exact Submodule.smul_mem_pointwise_smul _ _ _ hy

end IdealLattice

/-! ### The lattice of real images -/

section RealLattice

variable (n : Type*)

variable [Fintype n] [DecidableEq n]

/-- The lattice of the real images of `𝔞₀ⁿ` in `ℂ^{Φ × n}`. -/
def realLattice : Submodule ℤ (InfinitePlace E × n → ℂ) :=
  ((W.idealLattice n).restrictScalars ℤ).map W.realImage.toIntLinearMap

/-- `𝔞₀ⁿ` is isomorphic to its lattice of real images. -/
def realLatticeEquiv : (W.idealLattice n).restrictScalars ℤ ≃ₗ[ℤ] W.realLattice n :=
  Submodule.equivMapOfInjective _ W.realImage_injective _

variable {n}

/-- The lattice of real images consists of the real images of the vectors of `𝔞₀ⁿ`. -/
theorem mem_realLattice {x : InfinitePlace E × n → ℂ} :
    x ∈ W.realLattice n ↔ ∃ γ ∈ W.idealLattice n, W.realImage γ = x := by
  simp only [realLattice, Submodule.mem_map, Submodule.restrictScalars_mem,
    AddMonoidHom.coe_toIntLinearMap]

/-- The isomorphism of `𝔞₀ⁿ` with its lattice of real images is the real image. -/
@[simp]
theorem coe_realLatticeEquiv_apply (γ : (W.idealLattice n).restrictScalars ℤ) :
    (W.realLatticeEquiv n γ : InfinitePlace E × n → ℂ) = W.realImage γ :=
  Submodule.coe_equivMapOfInjective_apply ..

open scoped Classical in
/-- The lattice of real images is the preimage of the mixed image of `𝔞₀ⁿ`. -/
theorem realLattice_eq_comap : W.realLattice n =
    ZLattice.comap ℝ ((W.idealLattice n).mixedImage : Submodule ℤ (n → mixedEmbedding.mixedSpace E))
      (W.mixedCoord n).toLinearMap := by
  ext x
  rw [mem_realLattice, ← SetLike.mem_coe, ZLattice.coe_comap, Set.mem_preimage, SetLike.mem_coe,
    Submodule.mem_mixedImage]
  refine exists_congr fun γ ↦ and_congr_right fun _ ↦ ?_
  rw [← mixedCoord_realImage]
  exact (W.mixedCoord n).injective.eq_iff.symm

/-- The lattice of real images of `𝔞₀ⁿ` is discrete. -/
instance : DiscreteTopology (W.realLattice n) := by
  classical
  rw [realLattice_eq_comap]
  infer_instance

/-- The real images of `𝔞₀ⁿ` form a full lattice in `ℂ^{Φ × n}`. -/
instance : IsZLattice ℝ (W.realLattice n) where
  span_top := by
    classical
    have : IsZLattice ℝ (W.idealLattice n).mixedImage := by
      simpa only [idealLattice_eq_frameLattice] using
        GeneralLinearGroup.isZLattice_mixedImage_frameLattice (GeneralLinearGroup.scalar n W.α)
    rw [realLattice_eq_comap]
    exact IsZLattice.span_top

end RealLattice

/-! ### The Appell–Humbert datum of `𝔞₀ⁿ` -/

section Datum

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The semicharacter law on `𝔞₀ⁿ`**: for `γ, γ' ∈ 𝔞₀ⁿ`,
`semi(α⁻¹ (γ + γ')) = semi(α⁻¹ γ) semi(α⁻¹ γ') exp (π i E (u_γ', u_γ))`. -/
theorem semichar_finImage_add {γ γ' : n → E} (hγ : γ ∈ W.idealLattice n)
    (hγ' : γ' ∈ W.idealLattice n) :
    W.semichar (W.finImage (γ + γ')) = W.semichar (W.finImage γ) * W.semichar (W.finImage γ') *
      Circle.exp (π *
        (Fock.starDotProductForm _).riemannForm (W.realImage γ') (W.realImage γ)) := by
  rw [finImage_add, W.semichar_add_of_forall_mem (mem_piIntegralAdeles.1 (W.mem_idealLattice.1 hγ))
    (mem_piIntegralAdeles.1 (W.mem_idealLattice.1 hγ')),
    selfDualAddChar_half_star_finImage_dotProduct]

variable (n) in
/-- The **theta datum** of `𝔞₀ⁿ`: the Appell–Humbert datum for the lattice of real images of
`𝔞₀ⁿ`, with the form `B (u, z) = u* z` and the semicharacter `u_γ ↦ semi(α⁻¹ γ)⁻¹`. -/
def thetaDatum : AppellHumbertData (W.realLattice n) where
  form := Fock.starDotProductForm _
  re_form_comm := Fock.re_starDotProductForm_comm
  semichar l := (W.semichar (W.finImage ((W.realLatticeEquiv n).symm l : n → E)))⁻¹
  semichar_add_eq_circleExp_mul_mul l m := by
    obtain ⟨γ, rfl⟩ := (W.realLatticeEquiv n).surjective l
    obtain ⟨γ', rfl⟩ := (W.realLatticeEquiv n).surjective m
    simp only [← map_add, LinearEquiv.symm_apply_apply, Submodule.coe_add,
      coe_realLatticeEquiv_apply, W.semichar_finImage_add γ.property γ'.property, mul_inv]
    rw [← Circle.exp_neg, ContinuousLinearMap.riemannForm_swap _ (W.realImage (γ : n → E)),
      mul_neg, neg_neg, ContinuousLinearMap.riemannForm_apply, ← mul_div_assoc, mul_comm (2 : ℝ) π,
      mul_div_mul_left _ _ Real.pi_ne_zero]
    ac_rfl

/-- The form of the theta datum is `B (u, z) = u* z`. -/
@[simp]
theorem form_thetaDatum : (W.thetaDatum n).form = Fock.starDotProductForm _ :=
  (rfl)

/-- The Riemann-form phase of `W.thetaDatum n` on two real images equals the finite-adelic
character pairing `ψ₀((α⁻¹ γ)* (α⁻¹ y))`. -/
theorem circleExp_riemannForm_thetaDatum_realImage (γ y : n → E) :
    Circle.exp (2 * π * (W.thetaDatum n).riemannForm (W.realImage γ) (W.realImage y)) =
      W.selfDualAddChar (star (W.finImage γ) ⬝ᵥ W.finImage y) := by
  rw [AppellHumbertData.riemannForm_eq_form_riemannForm, W.form_thetaDatum,
    W.selfDualAddChar_star_finImage_dotProduct]

/-- The semicharacter of the theta datum at the real image of `γ ∈ 𝔞₀ⁿ` is `semi(α⁻¹ γ)⁻¹`. -/
@[simp]
theorem semichar_thetaDatum_realLatticeEquiv (γ : (W.idealLattice n).restrictScalars ℤ) :
    (W.thetaDatum n).semichar (W.realLatticeEquiv n γ) =
      (W.semichar (W.finImage (γ : n → E)))⁻¹ := by
  simp only [thetaDatum, LinearEquiv.symm_apply_apply]

/-- The semicharacter of the theta datum takes the values `±1`. -/
@[simp]
theorem semichar_thetaDatum_sq (l : W.realLattice n) : (W.thetaDatum n).semichar l ^ 2 = 1 := by
  obtain ⟨γ, rfl⟩ := (W.realLatticeEquiv n).surjective l
  rw [semichar_thetaDatum_realLatticeEquiv, inv_pow,
    W.semichar_sq_of_forall_mem (mem_piIntegralAdeles.1 (W.mem_idealLattice.1 γ.property)), inv_one]

/-- The theta datum is positive: `E (i u, u) = |u|² / π`. -/
theorem isPositive_thetaDatum : (W.thetaDatum n).IsPositive :=
    (W.thetaDatum n).isPositive_iff.2 fun u hu ↦ by
  rw [AppellHumbertData.riemannForm_eq_form_riemannForm, form_thetaDatum,
    Fock.riemannForm_starDotProductForm_smul_I_self]
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hu
  exact div_pos (Finset.sum_pos' (fun p _ ↦ normSq_nonneg _)
    ⟨p, Finset.mem_univ _, normSq_pos.2 hp⟩) Real.pi_pos

/-- **Theta functions for `𝔞₀ⁿ`.** A function is a theta function of the theta datum exactly when
it is entire and fixed by the signed translations `S_γ = semi(α⁻¹ γ) T_γ`, `γ ∈ 𝔞₀ⁿ`, where
`T_γ` is the twisted translation by the real image of `γ`. -/
theorem mem_thetaSpace_thetaDatum_iff {f : (InfinitePlace E × n → ℂ) → ℂ} :
    f ∈ (W.thetaDatum n).thetaSpace ↔ Differentiable ℂ f ∧ ∀ γ ∈ W.idealLattice n,
      (W.semichar (W.finImage γ) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage γ) f = f := by
  -- The automorphy law at `u_γ` and the fixed-point equation of `S_γ` are equivalent.
  have key (s : Circle) (X a b : ℂ) :
      a = ((s⁻¹ : Circle) : ℂ) * exp X * b ↔ (s : ℂ) * (exp (-X) * a) = b := by
    have hs := Circle.coe_ne_zero s
    rw [Circle.coe_inv, exp_neg]
    constructor <;> rintro rfl <;> field_simp
  have h_at (γ : (W.idealLattice n).restrictScalars ℤ) :
      (∀ z, f (z + W.realLatticeEquiv n γ) =
          (W.thetaDatum n).factor (W.realLatticeEquiv n γ) z * f z) ↔
        (W.semichar (W.finImage (γ : n → E)) : ℂ) •
          (W.thetaDatum n).twistedTranslate (W.realImage γ) f = f := by
    simp only [funext_iff, Pi.smul_apply, smul_eq_mul, AppellHumbertData.twistedTranslate_apply,
      AppellHumbertData.factor_def, semichar_thetaDatum_realLatticeEquiv,
      coe_realLatticeEquiv_apply, form_thetaDatum, key]
  rw [AppellHumbertData.mem_thetaSpace_iff]
  refine and_congr_right fun _ ↦ ⟨fun h γ hγ ↦ (h_at ⟨γ, hγ⟩).1 (h _), fun h l ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := (W.realLatticeEquiv n).surjective l
  exact (h_at γ).2 (h γ γ.property)

/-- **The signed translations are a homomorphism on `𝔞₀ⁿ`**: `S_{γ + γ'} = S_γ S_{γ'}` for
`γ, γ' ∈ 𝔞₀ⁿ`, where `S_γ = semi(α⁻¹ γ) T_γ`. -/
theorem semichar_smul_twistedTranslate_add {γ γ' : n → E} (hγ : γ ∈ W.idealLattice n)
    (hγ' : γ' ∈ W.idealLattice n) (f : (InfinitePlace E × n → ℂ) → ℂ) :
    (W.semichar (W.finImage (γ + γ')) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage (γ + γ')) f =
      (W.semichar (W.finImage γ) : ℂ) • (W.thetaDatum n).twistedTranslate (W.realImage γ)
        ((W.semichar (W.finImage γ') : ℂ) •
          (W.thetaDatum n).twistedTranslate (W.realImage γ') f) := by
  rw [map_smul, AppellHumbertData.twistedTranslate_twistedTranslate, smul_smul, smul_smul,
    ← map_add, W.semichar_finImage_add hγ hγ', AppellHumbertData.riemannForm_eq_form_riemannForm,
    form_thetaDatum, ContinuousLinearMap.riemannForm_swap _ (W.realImage γ), Circle.coe_mul,
    Circle.coe_mul, Circle.coe_exp]
  congr 1
  push_cast
  ring_nf

/-- **The lattice of real images of `𝔞₀ⁿ` is self-dual** for the Riemann form of the theta datum. -/
theorem dualSubmodule_riemannForm_thetaDatum :
    (W.thetaDatum n).riemannForm.dualSubmodule (W.realLattice n) = W.realLattice n := by
  refine le_antisymm (fun x hx ↦ ?_) (W.thetaDatum n).le_dualSubmodule
  -- A multiple `M • x`, with `M` the index of the lattice in its dual, is in the lattice.
  obtain ⟨hM0, hmul⟩ :=
    (W.thetaDatum n).relIndex_ne_zero_and_nsmul_relIndex_mem W.isPositive_thetaDatum.nondegenerate
  obtain ⟨γ, -, hγx⟩ := W.mem_realLattice.1 (hmul x hx)
  set M := (W.realLattice n).toAddSubgroup.relIndex
    ((W.thetaDatum n).riemannForm.dualSubmodule (W.realLattice n)).toAddSubgroup
  -- So `x` is the real image of `M⁻¹ γ`, which lies in `𝔞₀ⁿ` by self-duality.
  have hx' : W.realImage ((M : E)⁻¹ • γ) = x := by
    rw [realImage_smul, hγx]
    funext p
    simp [hM0]
  refine W.mem_realLattice.2 ⟨_, W.mem_idealLattice_iff_forall_circleExp.2 fun y hy ↦ ?_, hx'⟩
  obtain ⟨k, hk⟩ := Submodule.mem_one.1 ((LinearMap.BilinForm.mem_dualSubmodule _).1 hx _
    (W.mem_realLattice.2 ⟨y, hy, rfl⟩))
  rw [hx', ← form_thetaDatum (n := n), ← AppellHumbertData.riemannForm_eq_form_riemannForm, ← hk,
    algebraMap_int_eq, eq_intCast]
  exact Circle.exp_two_pi_mul_int k

/-- **The theta functions for `𝔞₀ⁿ` form a line.** The theta datum is positive and the lattice
of real images of `𝔞₀ⁿ` is its own dual for the Riemann form, so by Frobenius' dimension formula
its space of theta functions has dimension `1`. -/
theorem finrank_thetaSpace_thetaDatum : finrank ℂ (W.thetaDatum n).thetaSpace = 1 :=
  W.isPositive_thetaDatum.finrank_thetaSpace_eq_one_iff.2
    W.dualSubmodule_riemannForm_thetaDatum.le

end Datum

end WeilData

end TauCeti
