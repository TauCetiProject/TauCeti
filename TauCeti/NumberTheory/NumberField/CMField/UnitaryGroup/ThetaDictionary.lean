/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.SelfDual
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FrameLattice
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic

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
  (`TauCeti.WeilData.selfDualAddChar_half_star_finImage_dotProduct`): the adelic Heisenberg datum
  is trivial on rational vectors, and in coordinates it is the Fock datum times the finite datum.
* **Self-duality.** `γ ∈ 𝔞₀ⁿ` exactly when `exp (2πi E (u_γ, u_y)) = 1` for all `y ∈ 𝔞₀ⁿ`
  (`TauCeti.WeilData.mem_idealLattice_iff_forall_circleExp`), because `Ôⁿ` is self-dual for `ψ₀`
  and `Eⁿ` is dense in `𝔸_fⁿ`; for `δ ∈ Eˣ`, `δ̄ 𝔞₀ⁿ` is the dual of `δ⁻¹ 𝔞₀ⁿ`
  (`TauCeti.WeilData.mem_star_smul_idealLattice_iff`).
* **Signed translations.** On `𝔞₀ⁿ`, `S_{γ + γ'} = S_γ S_{γ'}`
  (`TauCeti.WeilData.semichar_smul_twistedTranslate_add`).
* **Lattice.** The real images of `𝔞₀ⁿ` form a full lattice in `ℂ^{Φ × n}`, the mixed image of the
  frame lattice of the scalar matrix `α` read in real coordinates.
* **Dimension one.** The datum is positive and its lattice is self-dual for its Riemann form, so
  its theta functions form a line (`TauCeti.WeilData.finrank_thetaSpace_thetaDatum`), by
  Frobenius' dimension formula.

## Attribution

Adapted from `New.fockForm`, `New.realImageHom`, `New.idealLattice`, `New.ratShift`,
`New.ratRiemannForm`, `New.exp_ratRiemannForm`, `New.mem_idealLattice_iff_ratPhase`,
`New.mem_star_smul_idealLattice_iff`, `New.semichar_finiteImage_add`, `New.signedShift_add`,
`New.IsThetaFunction`, `New.realLattice`, `New.mem_thetaSpace_iff_isThetaFunction`,
`New.isAppellHumbert_realLattice`, `New.dualLattice_fockForm_le_realLattice` and
`New.finrank_thetaSpace_realLattice` in `src/Lib/Weil/Construction/ThetaDictionary.lean` of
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
open scoped NumberField NumberField.AdeleRing Real ComplexConjugate Pointwise
open TauCeti.GlobalNumberFields

namespace TauCeti

/-! ### The standard Hermitian form -/

namespace Fock

variable (X : Type*) [Fintype X]

/-- The form `B (u, z) = u* z = ∑ conj (u x) z x` on `ℂ^X`, real linear in `u` and complex linear
in `z`. -/
def starDotProductForm : (X → ℂ) →L[ℝ] (X → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun u := LinearMap.toContinuousLinearMap
        { toFun z := star u ⬝ᵥ z
          map_add' := dotProduct_add (star u)
          map_smul' c z := dotProduct_smul c (star u) z }
      map_add' u v := ContinuousLinearMap.ext fun z ↦ by simp [add_dotProduct]
      map_smul' r u := ContinuousLinearMap.ext fun z ↦ by simp [smul_dotProduct] }

variable {X}

/-- The defining formula `B (u, z) = u* z`. -/
theorem starDotProductForm_apply (u z : X → ℂ) : starDotProductForm X u z = star u ⬝ᵥ z :=
  (rfl)

/-- Swapping the arguments of `u* z` conjugates it. -/
theorem starDotProductForm_swap (u z : X → ℂ) :
    starDotProductForm X z u = conj (starDotProductForm X u z) := by
  simp only [starDotProductForm_apply, dotProduct, Pi.star_apply, RCLike.star_def, map_sum,
    map_mul, conj_conj, mul_comm]

/-- The real part of `u* z` is symmetric. -/
theorem re_starDotProductForm_comm (u z : X → ℂ) :
    (starDotProductForm X u z).re = (starDotProductForm X z u).re := by
  rw [starDotProductForm_swap, conj_re]

/-- The Riemann form of `B (u, z) = u* z` is `E (u, v) = -Im (u* v) / π`. -/
theorem riemannForm_starDotProductForm_apply (u v : X → ℂ) :
    (starDotProductForm X).riemannForm u v = -(star u ⬝ᵥ v).im / π := by
  rw [ContinuousLinearMap.riemannForm_apply, starDotProductForm_swap, sub_im, conj_im,
    starDotProductForm_apply]
  field_simp
  ring

end Fock

namespace WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### Real and finite images of rational vectors -/

section Images

variable {n : Type*}

/-- The **real image** `u_γ = (κ_w⁻¹ Φ_w(γ_i))_{w,i} ∈ ℂ^{Φ × n}` of a rational vector `γ ∈ Eⁿ`:
the real coordinates of the infinite adelic vector `γ`. -/
def realImage : (n → E) →+ InfinitePlace E × n → ℂ :=
  W.realCoord.symm.toAddEquiv.toAddMonoidHom.comp
    ((algebraMap E (InfiniteAdeleRing E)).toAddMonoidHom.compLeft n)

/-- The real coordinates of the real image of `γ` are the infinite adele `γ`. -/
@[simp]
theorem realCoord_realImage (γ : n → E) :
    W.realCoord (W.realImage γ) = fun i ↦ algebraMap E (InfiniteAdeleRing E) (γ i) :=
  W.realCoord.apply_symm_apply _

/-- The entries of the real image: `(u_γ)_{w,i} = κ_w⁻¹ Φ_w(γ_i)`. -/
theorem realImage_apply (γ : n → E) (p : InfinitePlace E × n) :
    W.realImage γ p = (W.realScale p.1 : ℂ)⁻¹ * Φ.embedding p.1 (γ p.2) := by
  rw [← Φ.completionEmbedding_algebraMap]
  -- `realImage γ` is, by definition, `realCoord.symm` of the infinite adele `γ`, whose component
  -- at `w` is the image of `γ` in `E_w`.
  exact W.realCoord_symm_apply (fun i ↦ algebraMap E (InfiniteAdeleRing E) (γ i)) p

/-- A rational vector is determined by its real image. -/
theorem realImage_injective : Function.Injective (W.realImage (n := n)) := by
  refine (injective_iff_map_eq_zero _).2 fun γ hγ ↦ funext fun i ↦ ?_
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  have h := congrFun hγ (w, i)
  rw [realImage_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, map_eq_zero] at h
  exact h.resolve_left (W.ofReal_realScale_ne_zero w)

/-- The finite image of `c γ`, for `c ∈ E`, is `c` times the finite image of `γ`. -/
theorem finImage_smul (c : E) (γ : n → E) :
    W.finImage (c • γ) = algebraMap E 𝔸ᶠ[E] c • W.finImage γ := by
  ext i
  simp only [finImage_def, Pi.smul_apply, smul_eq_mul, map_mul, Units.smul_def]
  exact mul_left_comm _ _ _

/-- Finite images of rational vectors are dense in `𝔸_fⁿ`. -/
theorem denseRange_finImage : DenseRange (W.finImage (n := n)) := by
  have h := (W.finCoord (n := n)).symm.surjective.denseRange.comp
    (DenseRange.piMap fun _ ↦ denseRange_algebraMap (𝓞 E) E) (W.finCoord (n := n)).symm.continuous
  convert h using 1
  funext γ
  rw [Function.comp_apply, finCoord_symm_apply, finImage_def]
  -- `Pi.map` applies the diagonal embedding in each coordinate, by definition.
  rfl

end Images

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
  -- In coordinates, the rational vector `x` is `(u_x, α⁻¹ x)`.
  have h_rat (x : n → E) : W.coordEquiv (W.realImage x, W.finImage x) =
      (fun i ↦ algebraMap E (InfiniteAdeleRing E) (x i), fun i ↦ algebraMap E 𝔸ᶠ[E] (x i)) := by
    rw [coordEquiv_apply, realCoord_realImage, finCoord_apply, smul_finImage]
  -- The adelic datum is trivial on rational vectors, as `ψ` is trivial on `E`.
  have h_one : adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint 1
      (W.coordEquiv (W.realImage y, W.finImage y))
      (W.coordEquiv (W.realImage γ, W.finImage γ)) = 1 := by
    rw [h_rat, h_rat, adelicHeisenbergDatum_apply]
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
    have h_swap : ∑ p, conj (W.realImage y p) * W.realImage γ p =
        conj (∑ p, conj (W.realImage γ p) * W.realImage y p) := by
      simp only [map_sum, map_mul, conj_conj, mul_comm]
    simp only [star_dotProduct_signMatrix_mulVec, blockSign, Pi.one_apply, Units.val_one,
      Int.cast_one, one_mul]
    rw [h_swap, sub_conj, riemannForm_starDotProductForm_apply]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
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

end ProductFormula

/-! ### The lattice `𝔞₀ⁿ` -/

section IdealLattice

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The lattice `𝔞₀ⁿ = Eⁿ ∩ α Ôⁿ` of the rational vectors whose finite image `α⁻¹ γ` is
integral, the frame lattice of the scalar matrix `α`. -/
def idealLattice : Submodule (𝓞 E) (n → E) :=
  (GeneralLinearGroup.scalar n W.α).frameLattice

/-- `𝔞₀ⁿ` is a finitely generated `𝓞 E`-module. -/
instance : Module.Finite (𝓞 E) (W.idealLattice n) :=
  inferInstanceAs (Module.Finite (𝓞 E) (GeneralLinearGroup.scalar n W.α).frameLattice)

variable {n}

/-- A rational vector lies in `𝔞₀ⁿ` exactly when its finite image is integral. -/
theorem mem_idealLattice {γ : n → E} :
    γ ∈ W.idealLattice n ↔ W.finImage γ ∈ piIntegralAdeles (𝓞 E) E n := by
  rw [idealLattice, GeneralLinearGroup.mem_frameLattice_iff, mem_piIntegralAdeles, ← map_inv,
    GeneralLinearGroup.coe_scalar, finImage_def]
  simp [Units.smul_def, Matrix.scalar_apply, mulVec_diagonal]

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

/-- **`δ̄ 𝔞₀ⁿ` is the dual of `δ⁻¹ 𝔞₀ⁿ`** for `δ ≠ 0`: `γ ∈ δ̄ 𝔞₀ⁿ` exactly when
`ψ₀((α⁻¹ γ)* (α⁻¹ y)) = 1` for every `y ∈ δ⁻¹ 𝔞₀ⁿ`. -/
theorem mem_star_smul_idealLattice_iff {δ : E} (hδ : δ ≠ 0) {γ : n → E} :
    γ ∈ star δ • W.idealLattice n ↔ ∀ y ∈ δ⁻¹ • W.idealLattice n,
      W.selfDualAddChar (star (W.finImage γ) ⬝ᵥ W.finImage y) = 1 := by
  have h_star : star δ ≠ 0 := star_ne_zero.2 hδ
  -- `γ ∈ δ̄ 𝔞₀ⁿ` means `δ̄⁻¹ γ ∈ 𝔞₀ⁿ`, and `y ↦ δ⁻¹ y` identifies `𝔞₀ⁿ` with `δ⁻¹ 𝔞₀ⁿ`.
  have h_mem (c : E) (hc : c ≠ 0) (x : n → E) :
      x ∈ c • W.idealLattice n ↔ c⁻¹ • x ∈ W.idealLattice n := by
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨by rintro ⟨b, hb, rfl⟩; rwa [inv_smul_smul₀ hc],
      fun hx ↦ ⟨_, hx, smul_inv_smul₀ hc x⟩⟩
  have h_pair (y : n → E) : star (W.finImage ((star δ)⁻¹ • γ)) ⬝ᵥ W.finImage y =
      star (W.finImage γ) ⬝ᵥ W.finImage (δ⁻¹ • y) := by
    rw [finImage_smul, finImage_smul, star_smul, smul_dotProduct, dotProduct_smul,
      ← algebraMap_star_comm, star_inv₀, star_star]
  rw [h_mem _ h_star, mem_idealLattice_iff_forall_selfDualAddChar]
  simp only [h_mem _ (inv_ne_zero hδ), inv_inv, h_pair]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ h _ (by rwa [smul_inv_smul₀ hδ])⟩
  simpa only [inv_smul_smul₀ hδ] using h (δ • y) hy

end IdealLattice

/-! ### The lattice of real images -/

section RealLattice

variable (n : Type*)

/-- The real coordinates `ℂ^{Φ × n} ≃ E_∞ⁿ`, read in the mixed space of `E`. -/
def mixedCoord : (InfinitePlace E × n → ℂ) ≃L[ℝ] (n → mixedEmbedding.mixedSpace E) :=
  AddEquiv.toRealLinearEquiv
    (W.realCoord.toAddEquiv.trans
      (AddEquiv.piCongrRight fun _ ↦ (InfiniteAdeleRing.ringEquiv_mixedSpace E).toAddEquiv))
    (continuous_pi fun _ ↦ (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace E).comp
      ((continuous_apply _).comp W.realCoord.continuous))
    (W.realCoord.symm.continuous.comp (continuous_pi fun i ↦
      (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm E).comp (continuous_apply i)))

/-- The mixed coordinates of a real image are the mixed embedding of the vector. -/
theorem mixedCoord_realImage (γ : n → E) :
    W.mixedCoord n (W.realImage γ) = fun i ↦ mixedEmbedding E (γ i) := by
  funext i
  rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, ← congrFun (W.realCoord_realImage γ) i]
  -- `mixedCoord` is, by definition, `ringEquiv_mixedSpace` applied to the real coordinates.
  rfl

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
    x ∈ W.realLattice n ↔ ∃ γ ∈ W.idealLattice n, W.realImage γ = x :=
  Iff.rfl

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
    have : IsZLattice ℝ (W.idealLattice n).mixedImage :=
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
      coe_realLatticeEquiv_apply, W.semichar_finImage_add γ.property γ'.property,
      ContinuousLinearMap.riemannForm_apply, mul_inv]
    have h_exp (x y : ℂ) : -(π * ((x - y).im / (2 * π))) = (y - x).im / 2 := by
      rw [sub_im, sub_im]
      field_simp
      ring
    rw [← Circle.exp_neg, h_exp]
    ac_rfl

/-- The form of the theta datum is `B (u, z) = u* z`. -/
@[simp]
theorem form_thetaDatum : (W.thetaDatum n).form = Fock.starDotProductForm _ :=
  (rfl)

/-- The semicharacter of the theta datum at the real image of `γ ∈ 𝔞₀ⁿ` is `semi(α⁻¹ γ)⁻¹`. -/
@[simp]
theorem semichar_thetaDatum_realLatticeEquiv (γ : (W.idealLattice n).restrictScalars ℤ) :
    (W.thetaDatum n).semichar (W.realLatticeEquiv n γ) =
      (W.semichar (W.finImage (γ : n → E)))⁻¹ := by
  simp only [thetaDatum, LinearEquiv.symm_apply_apply]

/-- The Riemann form of the theta datum is that of `B (u, z) = u* z`. -/
theorem riemannForm_thetaDatum :
    (W.thetaDatum n).riemannForm = (Fock.starDotProductForm _).riemannForm := by
  ext u v
  rw [AppellHumbertData.riemannForm_apply, ContinuousLinearMap.riemannForm_apply, form_thetaDatum]

/-- The theta datum is positive: `E (i u, u) = |u|² / π`. -/
theorem isPositive_thetaDatum : (W.thetaDatum n).IsPositive :=
    (W.thetaDatum n).isPositive_iff.2 fun u hu ↦ by
  have h_term (z : ℂ) : (star (I * z) * z).im = -normSq z := by
    rw [RCLike.star_def, map_mul, conj_I, neg_mul, neg_mul, mul_assoc, ← normSq_eq_conj_mul_self]
    simp
  rw [riemannForm_thetaDatum, Fock.riemannForm_starDotProductForm_apply]
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, im_sum, h_term,
    Finset.sum_neg_distrib, neg_neg]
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
    ← map_add, W.semichar_finImage_add hγ hγ', riemannForm_thetaDatum,
    ContinuousLinearMap.riemannForm_swap _ (W.realImage γ), Circle.coe_mul, Circle.coe_mul,
    Circle.coe_exp]
  congr 1
  push_cast
  ring_nf

/-- **The theta functions for `𝔞₀ⁿ` form a line.** The theta datum is positive and the lattice
of real images of `𝔞₀ⁿ` is its own dual for the Riemann form, so by Frobenius' dimension formula
its space of theta functions has dimension `1`. -/
theorem finrank_thetaSpace_thetaDatum : finrank ℂ (W.thetaDatum n).thetaSpace = 1 := by
  have hD := W.isPositive_thetaDatum (n := n)
  rw [hD.finrank_thetaSpace_eq_one_iff]
  intro x hx
  -- A multiple `M • x`, with `M` the index of the lattice in its dual, is in the lattice.
  have hM0 : (W.realLattice n).toAddSubgroup.relIndex
      ((W.thetaDatum n).riemannForm.dualSubmodule (W.realLattice n)).toAddSubgroup ≠ 0 := by
    rw [← hD.finrank_thetaSpace_sq]
    exact pow_ne_zero _ hD.finrank_thetaSpace_pos.ne'
  obtain ⟨γ, -, hγx⟩ := W.mem_realLattice.1 ((Submodule.mem_toAddSubgroup _).1
    ((W.realLattice n).toAddSubgroup.nsmul_relIndex_mem ((Submodule.mem_toAddSubgroup _).2 hx)))
  set M := (W.realLattice n).toAddSubgroup.relIndex
    ((W.thetaDatum n).riemannForm.dualSubmodule (W.realLattice n)).toAddSubgroup
  -- So `x` is the real image of `M⁻¹ γ`, which lies in `𝔞₀ⁿ` by self-duality.
  have hx' : W.realImage ((M : E)⁻¹ • γ) = x := by
    funext p
    have h := congrFun hγx p
    rw [Pi.smul_apply, nsmul_eq_mul, realImage_apply] at h
    rw [realImage_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_natCast, ← mul_assoc,
      mul_comm _ (M : ℂ)⁻¹, mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM0),
      one_mul]
  refine W.mem_realLattice.2 ⟨_, W.mem_idealLattice_iff_forall_circleExp.2 fun y hy ↦ ?_, hx'⟩
  obtain ⟨k, hk⟩ := Submodule.mem_one.1 ((LinearMap.BilinForm.mem_dualSubmodule _).1 hx _
    (W.mem_realLattice.2 ⟨y, hy, rfl⟩))
  rw [hx', ← riemannForm_thetaDatum, ← hk, algebraMap_int_eq, eq_intCast]
  exact Circle.exp_two_pi_mul_int k

end Datum

end WeilData

end TauCeti
