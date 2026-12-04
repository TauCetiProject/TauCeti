/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Lp
public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# The circle Sobolev space `H⁰(S¹, E)` is `L²(S¹, E)`

Let `E` be a complex Hilbert space. The Fourier-coefficient Sobolev space `H⁰ = H⁰(AddCircle T, E)`
of `TauCeti/Analysis/Sobolev/Circle/Basic.lean` is the space `ℓ²(ℤ, E)` of square-summable
`E`-valued coefficient sequences. This file identifies it with the square-integrable `E`-valued
functions on the circle, for normalized Haar measure, by the vector-valued Parseval identity. For
`E = ℂ` this is `TauCeti.CircleSobolev.toLpₗᵢ`, built from Mathlib's scalar Fourier basis
`AddCircle.fourierBasis`; Mathlib has no vector-valued Fourier basis.

The vector-valued Fourier modes are the isometric embeddings `x ↦ e_n x` of `E` into
`L²(AddCircle T, E)`, where `(e_n x)(t) = AddCircle.fourier n t • x`
(`TauCeti.CircleSobolev.fourierModeₗᵢ`). Their inner products are those of the scalar Fourier
modes times those of `E`, so they form an orthogonal family, and they pair with an `L²` function
`f` through its Fourier coefficients (`fourierCoeff`, which Mathlib defines for vector values):
`⟪e_n x, f⟫ = ⟪x, f̂(n)⟫` (`TauCeti.CircleSobolev.inner_fourierModeₗᵢ_left`). A function orthogonal
to every mode therefore has vanishing Fourier coefficients, and is zero by the uniqueness of
Fourier coefficients of integrable functions
(`MeasureTheory.Integrable.ae_eq_zero_of_forall_fourierCoeff_eq_zero`). Hence the modes span a
dense subspace, and `L²(AddCircle T, E)` is the Hilbert sum of the modes
(`TauCeti.CircleSobolev.isHilbertSum_fourierModeₗᵢ`).

The Hilbert sum identifies `L²(AddCircle T, E)` with `ℓ²(ℤ, E)`, which is `H⁰`. Applied
pointwise, this turns `H⁰`-valued maps into maps with values in `L²(AddCircle T, E)`; for example,
it turns the slices of square-integrable sections of the cylinder `ℝ × S¹` into loops in `H⁰`
(`TauCeti.CylinderSobolev.sliceLpₗᵢ`).

## Main definitions

* `TauCeti.CircleSobolev.fourierModeₗᵢ T n`: the Fourier mode `x ↦ e_n x` as a linear isometry
  `E →ₗᵢ[ℂ] L²(AddCircle T, E)`.
* `TauCeti.CircleSobolev.toVectorLpₗᵢ T`: the linear isometric equivalence
  `H⁰(AddCircle T, E) ≃ₗᵢ[ℂ] L²(AddCircle T, E)`.

## Main statements

* `TauCeti.CircleSobolev.isHilbertSum_fourierModeₗᵢ`: `L²(AddCircle T, E)` is the Hilbert sum of
  the Fourier modes.
* `TauCeti.CircleSobolev.fourierCoeff_toVectorLpₗᵢ` and
  `TauCeti.CircleSobolev.coeff_toVectorLpₗᵢ_symm`: the Fourier coefficients of
  `toVectorLpₗᵢ T a` are the coefficients of `a`.
* `TauCeti.CircleSobolev.toVectorLpₗᵢ_single`: the monomial `x e^{inθ}` goes to the mode `e_n x`.
* `TauCeti.CircleSobolev.toVectorLpₗᵢ_complex`: for `E = ℂ` it is `TauCeti.CircleSobolev.toLpₗᵢ`.

## References

* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press,
  2004, Chapter I (the Fourier coefficients of `L²` functions and Parseval's identity).
-/

public section

noncomputable section

open MeasureTheory AddCircle
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

namespace CircleSobolev

variable (T : ℝ) [hT : Fact (0 < T)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### The vector-valued Fourier modes -/

/-- The continuous function `t ↦ AddCircle.fourier n t • x` on the circle. -/
private def fourierModeFun (n : ℤ) (x : E) : C(AddCircle T, E) :=
  ⟨fun t ↦ AddCircle.fourier n t • x, by fun_prop⟩

omit hT in
private theorem fourierModeFun_apply (n : ℤ) (x : E) (t : AddCircle T) :
    fourierModeFun T n x t = AddCircle.fourier n t • x :=
  (rfl)

/-- The inner product of two vector-valued Fourier modes is the inner product of the scalar
Fourier modes times the inner product of their values. -/
private theorem inner_toLp_fourierModeFun (m n : ℤ) (x y : E) :
    ⟪ContinuousMap.toLp (E := E) 2 haarAddCircle ℂ (fourierModeFun T m x),
      ContinuousMap.toLp (E := E) 2 haarAddCircle ℂ (fourierModeFun T n y)⟫_ℂ =
      (if m = n then 1 else 0) * ⟪x, y⟫_ℂ := by
  have h := orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := T)) m n
  rw [AddCircle.fourierLp, AddCircle.fourierLp, ContinuousMap.inner_toLp] at h
  rw [L2.inner_def, ← h, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle (fourierModeFun T m x),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle (fourierModeFun T n y)] with t hm hn
  rw [hm, hn, fourierModeFun_apply, fourierModeFun_apply, inner_smul_left, inner_smul_right]
  ring

/-- The Fourier mode `x ↦ e_n x`, `(e_n x)(t) = AddCircle.fourier n t • x`, as a linear map into
`L²(AddCircle T, E)`. -/
private def fourierModeₗ (n : ℤ) : E →ₗ[ℂ] Lp E 2 (haarAddCircle (T := T)) where
  toFun x := ContinuousMap.toLp (E := E) 2 haarAddCircle ℂ (fourierModeFun T n x)
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext t
    simp [fourierModeFun_apply, smul_add]
  map_smul' c x := by
    rw [← map_smul]
    congr 1
    ext t
    rw [ContinuousMap.smul_apply, fourierModeFun_apply, fourierModeFun_apply]
    exact smul_comm (AddCircle.fourier n t) c x

/-- The Fourier mode `e_n x` is, by definition, the `L²` class of `t ↦ fourier n t • x`. -/
private theorem fourierModeₗ_apply (n : ℤ) (x : E) :
    fourierModeₗ T n x = ContinuousMap.toLp (E := E) 2 haarAddCircle ℂ (fourierModeFun T n x) :=
  rfl

/-- **The vector-valued Fourier modes.** The isometric embedding `x ↦ e_n x` of `E` into
`L²(AddCircle T, E)`, for normalized Haar measure, where `(e_n x)(t) = fourier n t • x`. -/
def fourierModeₗᵢ (n : ℤ) : E →ₗᵢ[ℂ] Lp E 2 (haarAddCircle (T := T)) :=
  (fourierModeₗ T n).isometryOfInner fun x y ↦ by
    rw [fourierModeₗ_apply, fourierModeₗ_apply]
    exact (inner_toLp_fourierModeFun T n n x y).trans (by simp)

/-- The Fourier mode `e_n x` is the `L²` class of the continuous function
`t ↦ AddCircle.fourier n t • x`. -/
private theorem fourierModeₗᵢ_apply (n : ℤ) (x : E) :
    fourierModeₗᵢ T n x = ContinuousMap.toLp (E := E) 2 haarAddCircle ℂ (fourierModeFun T n x) := by
  rw [fourierModeₗᵢ, LinearMap.coe_isometryOfInner, fourierModeₗ_apply]

/-- The Fourier mode `e_n x` is almost everywhere the function `t ↦ AddCircle.fourier n t • x`. -/
theorem coeFn_fourierModeₗᵢ (n : ℤ) (x : E) :
    fourierModeₗᵢ T n x =ᵐ[haarAddCircle] fun t ↦ AddCircle.fourier n t • x := by
  rw [fourierModeₗᵢ_apply]
  exact ContinuousMap.coeFn_toLp (E := E) haarAddCircle (fourierModeFun T n x)

/-- The Fourier modes are orthonormal in the sense that `⟪e_m x, e_n y⟫ = δ_{mn} ⟪x, y⟫`. -/
theorem inner_fourierModeₗᵢ_fourierModeₗᵢ (m n : ℤ) (x y : E) :
    ⟪fourierModeₗᵢ T m x, fourierModeₗᵢ T n y⟫_ℂ = (if m = n then 1 else 0) * ⟪x, y⟫_ℂ := by
  rw [fourierModeₗᵢ_apply, fourierModeₗᵢ_apply]
  exact inner_toLp_fourierModeFun T m n x y

/-- The vector-valued Fourier modes form an orthogonal family. -/
theorem orthogonalFamily_fourierModeₗᵢ :
    OrthogonalFamily ℂ (fun _ : ℤ ↦ E) (fourierModeₗᵢ T) := fun m n hmn x y ↦ by
  simp [inner_fourierModeₗᵢ_fourierModeₗᵢ, hmn]

/-! ### Fourier coefficients of `L²` functions -/

variable [CompleteSpace E]

/-- **Fourier coefficients as inner products.** The pairing of the Fourier mode `e_n x` with
`f ∈ L²(AddCircle T, E)` is the pairing of `x` with the `n`-th Fourier coefficient of `f`. -/
theorem inner_fourierModeₗᵢ_left (n : ℤ) (x : E) (f : Lp E 2 (haarAddCircle (T := T))) :
    ⟪fourierModeₗᵢ T n x, f⟫_ℂ = ⟪x, AddCircle.fourierCoeff f n⟫_ℂ := by
  rw [L2.inner_def, AddCircle.fourierCoeff, ←
    integral_inner (((Lp.memLp f).integrable one_le_two).fourier_smul (-n))]
  refine integral_congr_ae ((coeFn_fourierModeₗᵢ T n x).mono fun t ht ↦ ?_)
  dsimp only at ht ⊢
  rw [ht, inner_smul_left, inner_smul_right, AddCircle.fourier_neg]

/-- The Fourier coefficients of the mode `e_n x` are `x` at `n` and `0` elsewhere. -/
@[simp]
theorem fourierCoeff_fourierModeₗᵢ (n : ℤ) (x : E) :
    AddCircle.fourierCoeff (fourierModeₗᵢ T n x) = Pi.single n x := by
  funext m
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [← inner_fourierModeₗᵢ_left, inner_fourierModeₗᵢ_fourierModeₗᵢ]
  rcases eq_or_ne m n with rfl | hmn
  · simp
  · simp [hmn]

/-- **The vector-valued Parseval theorem.** `L²(AddCircle T, E)` is the Hilbert sum of the
Fourier modes `x ↦ e_n x`. -/
theorem isHilbertSum_fourierModeₗᵢ :
    IsHilbertSum ℂ (fun _ : ℤ ↦ E) (fourierModeₗᵢ T) := by
  refine IsHilbertSum.mk (orthogonalFamily_fourierModeₗᵢ T) ?_
  rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ((Lp.memLp f).integrable one_le_two).ae_eq_zero_of_forall_fourierCoeff_eq_zero fun n ↦ ?_
  have h : ⟪fourierModeₗᵢ T n (AddCircle.fourierCoeff f n), f⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_iSup_of_mem n (LinearMap.mem_range_self _ _)) hf
  rwa [inner_fourierModeₗᵢ_left, inner_self_eq_zero] at h

/-! ### `H⁰` is `L²` of the circle -/

/-- **`H⁰(S¹, E)` is `L²(S¹, E)`.** The linear isometric equivalence between `H⁰` with values in a
complex Hilbert space `E` and the square-integrable `E`-valued functions on `AddCircle T`, for
normalized Haar measure, sending a coefficient sequence to the `L²` sum of its Fourier series. -/
def toVectorLpₗᵢ : CircleSobolev 0 E ≃ₗᵢ[ℂ] Lp E 2 (haarAddCircle (T := T)) :=
  toℓ2ₗᵢ.trans (isHilbertSum_fourierModeₗᵢ T).linearIsometryEquiv.symm

/-- The Fourier series of `a ∈ H⁰` converges in `L²` to `toVectorLpₗᵢ T a`. -/
theorem hasSum_fourierModeₗᵢ_coeff (a : CircleSobolev 0 E) :
    HasSum (fun n ↦ fourierModeₗᵢ T n (a.coeff n)) (toVectorLpₗᵢ T a) := by
  convert (isHilbertSum_fourierModeₗᵢ T).hasSum_linearIsometryEquiv_symm (toℓ2ₗᵢ a) using 1
  · ext n
    rw [coe_toℓ2ₗᵢ, toℓ2_apply, weight_zero_left, one_smul]
  · rw [toVectorLpₗᵢ, LinearIsometryEquiv.trans_apply]

/-- The Fourier coefficients of the `L²` function of `a ∈ H⁰` are the coefficients of `a`. -/
@[simp]
theorem fourierCoeff_toVectorLpₗᵢ (a : CircleSobolev 0 E) (n : ℤ) :
    AddCircle.fourierCoeff (toVectorLpₗᵢ T a) n = a.coeff n := by
  refine ext_inner_left ℂ fun x ↦ ?_
  rw [← inner_fourierModeₗᵢ_left]
  refine (((innerSL ℂ (fourierModeₗᵢ T n x)).hasSum
    (hasSum_fourierModeₗᵢ_coeff T a)).unique ?_)
  convert _root_.hasSum_single n fun m hm ↦ ?_ using 1
  · simp
  · simp [inner_fourierModeₗᵢ_fourierModeₗᵢ, Ne.symm hm]

/-- The coefficients of the element of `H⁰` attached to an `L²` function are its Fourier
coefficients. -/
@[simp]
theorem coeff_toVectorLpₗᵢ_symm (f : Lp E 2 (haarAddCircle (T := T))) (n : ℤ) :
    ((toVectorLpₗᵢ T).symm f).coeff n = AddCircle.fourierCoeff f n := by
  rw [← fourierCoeff_toVectorLpₗᵢ T, LinearIsometryEquiv.apply_symm_apply]

/-- The Fourier monomial `x e^{inθ}` of `H⁰` is the Fourier mode `e_n x`. -/
@[simp]
theorem toVectorLpₗᵢ_single (n : ℤ) (x : E) :
    toVectorLpₗᵢ T (single n x) = fourierModeₗᵢ T n x :=
  (toVectorLpₗᵢ T).symm.injective <| by
    rw [LinearIsometryEquiv.symm_apply_apply]
    ext m
    rw [coeff_toVectorLpₗᵢ_symm, fourierCoeff_fourierModeₗᵢ, coeff_single]

/-- For scalar values, `toVectorLpₗᵢ` is the identification `TauCeti.CircleSobolev.toLpₗᵢ` built
from Mathlib's Fourier basis. -/
theorem toVectorLpₗᵢ_complex : toVectorLpₗᵢ (E := ℂ) T = toLpₗᵢ T :=
  LinearIsometryEquiv.ext fun a ↦ (toVectorLpₗᵢ T).symm.injective <| by
    rw [LinearIsometryEquiv.symm_apply_apply]
    ext n
    rw [coeff_toVectorLpₗᵢ_symm, fourierCoeff_toLpₗᵢ]

end CircleSobolev

end TauCeti
