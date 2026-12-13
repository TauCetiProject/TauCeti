/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import TauCeti.Analysis.CStarAlgebra.Trace.Domain
public import TauCeti.Analysis.InnerProductSpace.QuaternionicStructure
public import TauCeti.Analysis.Normed.Operator.Completion
public import TauCeti.Analysis.RCLike.SesquilinearForm

/-!
# The GNS space of a trace on a C⋆-algebra

For a trace `τ` on a C⋆-algebra `B` (`TauCeti.IsTrace`), possibly unbounded, the products `y⋆x` of
square-integrable elements `x, y ∈ 𝔫_τ` lie in the domain `𝔪_τ` of the linear extension of `τ`,
and the *bitrace* `(x, y) ↦ τ(x⋆y)` (`TauCeti.IsTrace.bitrace`) is a positive Hermitian
sesquilinear form on `𝔫_τ` (Dixmier 1963, p. 229). The GNS space `H_τ` (`TauCeti.IsTrace.GNS`) is
the Hilbert space completion of `𝔫_τ` for it, and `Λ_τ : 𝔫_τ → H_τ` (`TauCeti.IsTrace.toGNS`) is
the class map, `⟪Λ_τ(x), Λ_τ(y)⟫ = τ(x⋆y)`. Its kernel is
`N_τ = {x ∈ 𝔫_τ : τ(x⋆x) = 0}` and its range is dense.

Since `𝔫_τ` is a two-sided ideal, `B` acts on `H_τ` from both sides:

* the left representation `π_τ(a) Λ_τ(x) = Λ_τ(a x)`
  (`TauCeti.IsTrace.gnsNonUnitalStarAlgHom`), bounded by `‖a‖` because `x⋆a⋆a x ≤ ‖a‖² x⋆x`;
* the right representation `π_τᵒᵖ(bᵒᵖ) Λ_τ(x) = Λ_τ(x b)` of `Bᵐᵒᵖ`
  (`TauCeti.IsTrace.gnsRightNonUnitalStarAlgHom`), bounded by `‖b‖` by the trace identity,
  `τ(b⋆x⋆x b) = τ(x b b⋆ x⋆) ≤ ‖b‖² τ(x x⋆) = ‖b‖² τ(x⋆x)`, and a star homomorphism by the
  traciality of the linear extension.

The two representations commute. The trace identity `τ(x x⋆) = τ(x⋆x)` also makes
`Λ_τ(x) ↦ Λ_τ(x⋆)` isometric, so it extends to the conjugation `J_τ` of `H_τ`
(`TauCeti.IsTrace.gnsConj`), a conjugate-linear isometric involution with
`⟪J_τ ξ, J_τ η⟫ = ⟪η, ξ⟫`, which exchanges the two representations:
`J_τ π_τ(a) J_τ = π_τᵒᵖ((a⋆)ᵒᵖ)`.

These are the unbounded counterparts of the GNS space, right representation and modular
conjugation of a tracial positive functional
(`TauCeti.Analysis.CStarAlgebra.GNS.RightRepresentation`,
`TauCeti.Analysis.CStarAlgebra.GNS.Conjugation.Basic`), except that only the elements of `𝔫_τ`,
not all of `B`, have a class in `H_τ`. They are the data from which the Hilbert algebra of `τ`
and its von Neumann algebra `π_τ(B)''` are built.

## Main definitions

* `TauCeti.IsTrace.bitrace`: the sesquilinear form `(x, y) ↦ τ(x⋆y)` on `𝔫_τ`.
* `TauCeti.IsTrace.PreGNS`, `TauCeti.IsTrace.GNS`: `𝔫_τ` with the semi-inner product `τ(x⋆y)`,
  and its Hilbert space completion `H_τ`.
* `TauCeti.IsTrace.toGNS`: the class map `Λ_τ : 𝔫_τ → H_τ`.
* `TauCeti.IsTrace.gnsNonUnitalStarAlgHom`: the left representation `π_τ` of `B` on `H_τ`.
* `TauCeti.IsTrace.gnsRightNonUnitalStarAlgHom`: the right representation `π_τᵒᵖ` of `Bᵐᵒᵖ`.
* `TauCeti.IsTrace.gnsConj`: the conjugation `J_τ`, extending `Λ_τ(x) ↦ Λ_τ(x⋆)`.

## Main results

* `TauCeti.IsTrace.inner_toGNS`, `TauCeti.IsTrace.norm_toGNS_sq`: `⟪Λ_τ(x), Λ_τ(y)⟫ = τ(x⋆y)`
  and `‖Λ_τ(x)‖² = τ(x⋆x)`.
* `TauCeti.IsTrace.toGNS_eq_zero_iff`, `TauCeti.IsTrace.denseRange_toGNS`: the kernel and the
  dense range of `Λ_τ`.
* `TauCeti.IsTrace.gnsNonUnitalStarAlgHom_apply_toGNS`,
  `TauCeti.IsTrace.gnsRightNonUnitalStarAlgHom_apply_toGNS`: `π_τ(a) Λ_τ(x) = Λ_τ(a x)` and
  `π_τᵒᵖ(bᵒᵖ) Λ_τ(x) = Λ_τ(x b)`.
* `TauCeti.IsTrace.commute_gnsNonUnitalStarAlgHom_gnsRightNonUnitalStarAlgHom`: `π_τ(B)` and
  `π_τᵒᵖ(Bᵐᵒᵖ)` commute.
* `TauCeti.IsTrace.gnsConj_apply_toGNS`, `TauCeti.IsTrace.gnsConj_gnsConj`,
  `TauCeti.IsTrace.inner_gnsConj_gnsConj`: `J_τ Λ_τ(x) = Λ_τ(x⋆)`, `J_τ² = 1` and `J_τ` is
  antiunitary.
* `TauCeti.IsTrace.gnsConj_gnsNonUnitalStarAlgHom_gnsConj`:
  `J_τ π_τ(a) J_τ = π_τᵒᵖ((a⋆)ᵒᵖ)`.

## References

* Jacques Dixmier, *Traces sur les C*-algèbres*, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262. Chapitre I, pp. 229–231: the bitrace of a trace and the Hilbert space it defines.
* The constructions follow Mathlib's `Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal` for a
  positive linear functional: `TauCeti.IsTrace.PreGNS` follows `PositiveLinearMap.PreGNS`, and
  `TauCeti.IsTrace.gnsNonUnitalStarAlgHom` follows `PositiveLinearMap.gnsNonUnitalStarAlgHom`;
  the right representation and the conjugation follow Tau Ceti's
  `PositiveLinearMap.gnsRightNonUnitalStarAlgHom` and `PositiveLinearMap.gnsConj` for a tracial
  positive functional.
-/

public section

open scoped ENNReal NNReal InnerProductSpace
open UniformSpace MulOpposite

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞}

namespace IsTrace

/-! ### The bitrace -/

/-- The **bitrace** of a trace: the sesquilinear form `(x, y) ↦ τ(x⋆y)` on the square-integrable
elements `𝔫_τ`, for the linear extension of `τ` to `𝔪_τ ∋ x⋆y`. It is conjugate-linear in the
first argument; Dixmier's bitrace `(x, y) ↦ τ(y⋆x)` (Dixmier 1963, p. 229) is its transpose. -/
noncomputable def bitrace (hτ : IsTrace τ) :
    hτ.sqIntegrableSubmodule →ₗ⋆[ℂ] hτ.sqIntegrableSubmodule →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y ↦ hτ.linearMap ⟨star (x : B) * y,
      hτ.star_mul_mem_domain (hτ.coe_mem_sqIntegrable y) (hτ.coe_mem_sqIntegrable x)⟩)
    (fun x x' y ↦ by
      rw [← map_add]
      congr 1
      ext
      simp [add_mul])
    (fun c x y ↦ by
      rw [← map_smul]
      congr 1
      ext
      simp [smul_mul_assoc])
    (fun x y y' ↦ by
      rw [← map_add]
      congr 1
      ext
      simp [mul_add])
    (fun c x y ↦ by
      rw [← map_smul]
      congr 1
      ext
      simp [mul_smul_comm])

/-- The value of the bitrace. -/
theorem bitrace_apply (hτ : IsTrace τ) (x y : hτ.sqIntegrableSubmodule) :
    hτ.bitrace x y = hτ.linearMap ⟨star (x : B) * y,
      hτ.star_mul_mem_domain (hτ.coe_mem_sqIntegrable y) (hτ.coe_mem_sqIntegrable x)⟩ :=
  (rfl)

/-- On the diagonal, the bitrace is the finite value `τ(x⋆x)`. -/
@[simp]
theorem bitrace_self (hτ : IsTrace τ) (x : hτ.sqIntegrableSubmodule) :
    hτ.bitrace x x = (τ (star (x : B) * x)).toReal :=
  hτ.linearMap_apply_of_mem_finitePart
    (star_mul_self_mem_finitePart_iff.2 (hτ.coe_mem_sqIntegrable x))

/-- The bitrace is Hermitian: `conj τ(x⋆y) = τ(y⋆x)`. -/
@[simp]
theorem conj_bitrace (hτ : IsTrace τ) (x y : hτ.sqIntegrableSubmodule) :
    starRingEnd ℂ (hτ.bitrace x y) = hτ.bitrace y x := by
  rw [bitrace_apply, ← hτ.linearMap_star, bitrace_apply]
  simp

/-! ### The GNS space -/

/-- The pre-Hilbert space of a trace: the square-integrable elements `𝔫_τ` with the
semi-inner product `⟪x, y⟫ = τ(x⋆y)`. This is a type synonym of `𝔫_τ`, whose norm as a subspace
of `B` is the C⋆-norm. -/
-- Exposed so that the instances below, transferred from `𝔫_τ`, compile in other modules.
@[expose] def PreGNS (hτ : IsTrace τ) : Type _ := hτ.sqIntegrableSubmodule

instance (hτ : IsTrace τ) : AddCommGroup hτ.PreGNS :=
  inferInstanceAs (AddCommGroup hτ.sqIntegrableSubmodule)

instance (hτ : IsTrace τ) : Module ℂ hτ.PreGNS :=
  inferInstanceAs (Module ℂ hτ.sqIntegrableSubmodule)

/-- The identification of `𝔫_τ` with the pre-Hilbert space of `τ`. -/
def toPreGNS (hτ : IsTrace τ) : hτ.sqIntegrableSubmodule ≃ₗ[ℂ] hτ.PreGNS :=
  LinearEquiv.refl ℂ _

/-- The semi-inner product of the pre-Hilbert space of a trace, the bitrace. -/
noncomputable abbrev preGNSCore (hτ : IsTrace τ) : PreInnerProductSpace.Core ℂ hτ.PreGNS :=
  ((hτ.bitrace.comp hτ.toPreGNS.symm.toLinearMap).compl₂ hτ.toPreGNS.symm.toLinearMap).sesqFormCore
    ⟨fun x y ↦ by simp⟩ fun x ↦ by simp

noncomputable instance (hτ : IsTrace τ) : SeminormedAddCommGroup hτ.PreGNS :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := hτ.preGNSCore)

noncomputable instance (hτ : IsTrace τ) : InnerProductSpace ℂ hτ.PreGNS :=
  InnerProductSpace.ofCore hτ.preGNSCore

/-- The inner product of the pre-Hilbert space of a trace is the bitrace. -/
theorem inner_toPreGNS (hτ : IsTrace τ) (x y : hτ.sqIntegrableSubmodule) :
    ⟪hτ.toPreGNS x, hτ.toPreGNS y⟫_ℂ = hτ.bitrace x y :=
  (LinearMap.sesqFormCore_inner _ _ _ (hτ.toPreGNS x) (hτ.toPreGNS y)).trans (by simp)

/-- The squared norm of `x` in the pre-Hilbert space of a trace is `τ(x⋆x)`. -/
theorem norm_toPreGNS_sq (hτ : IsTrace τ) (x : hτ.sqIntegrableSubmodule) :
    ‖hτ.toPreGNS x‖ ^ 2 = (τ (star (x : B) * x)).toReal := by
  rw [@norm_sq_eq_re_inner ℂ, inner_toPreGNS, bitrace_self, RCLike.re_to_complex,
    Complex.ofReal_re]

/-- The **GNS space** `H_τ` of a trace: the Hilbert space completion of `𝔫_τ` for the
semi-inner product `⟪x, y⟫ = τ(x⋆y)`. -/
abbrev GNS (hτ : IsTrace τ) := Completion hτ.PreGNS

/-- The **class map** `Λ_τ : 𝔫_τ → H_τ` of a trace. -/
noncomputable def toGNS (hτ : IsTrace τ) : hτ.sqIntegrableSubmodule →ₗ[ℂ] hτ.GNS :=
  (Completion.toComplL : hτ.PreGNS →L[ℂ] hτ.GNS).toLinearMap ∘ₗ hτ.toPreGNS.toLinearMap

/-- The class map `Λ_τ` is the embedding of the pre-Hilbert space into its completion. -/
theorem toGNS_apply (hτ : IsTrace τ) (x : hτ.sqIntegrableSubmodule) :
    hτ.toGNS x = (hτ.toPreGNS x : hτ.GNS) :=
  (rfl)

/-- `⟪Λ_τ(x), Λ_τ(y)⟫ = τ(x⋆y)`. -/
@[simp]
theorem inner_toGNS (hτ : IsTrace τ) (x y : hτ.sqIntegrableSubmodule) :
    ⟪hτ.toGNS x, hτ.toGNS y⟫_ℂ = hτ.bitrace x y := by
  rw [toGNS_apply, toGNS_apply, Completion.inner_coe, inner_toPreGNS]

/-- `‖Λ_τ(x)‖² = τ(x⋆x)`. -/
theorem norm_toGNS_sq (hτ : IsTrace τ) (x : hτ.sqIntegrableSubmodule) :
    ‖hτ.toGNS x‖ ^ 2 = (τ (star (x : B) * x)).toReal := by
  rw [toGNS_apply, Completion.norm_coe, norm_toPreGNS_sq]

/-- The kernel of `Λ_τ` is `N_τ = {x ∈ 𝔫_τ : τ(x⋆x) = 0}`. -/
theorem toGNS_eq_zero_iff (hτ : IsTrace τ) (x : hτ.sqIntegrableSubmodule) :
    hτ.toGNS x = 0 ↔ τ (star (x : B) * x) = 0 := by
  rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, norm_toGNS_sq,
    ENNReal.toReal_eq_zero_iff, or_iff_left (mem_sqIntegrable.1 (hτ.coe_mem_sqIntegrable x)).ne]

/-- The classes `Λ_τ(x)`, `x ∈ 𝔫_τ`, are dense in `H_τ`. -/
theorem denseRange_toGNS (hτ : IsTrace τ) : DenseRange hτ.toGNS :=
  Completion.denseRange_coe.comp hτ.toPreGNS.surjective.denseRange (Completion.continuous_coe _)

/-- Two continuous semilinear maps out of `H_τ` into a Hausdorff space agree when they agree on
the classes `Λ_τ(x)`. -/
theorem gns_continuousLinearMap_ext (hτ : IsTrace τ) {R : Type*} [Semiring R] {σ : ℂ →+* R}
    {E : Type*} [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [Module R E]
    {T S : hτ.GNS →SL[σ] E} (h : ∀ x, T (hτ.toGNS x) = S (hτ.toGNS x)) : T = S :=
  DFunLike.coe_injective (hτ.denseRange_toGNS.equalizer T.continuous S.continuous (funext h))

/-! ### The left representation -/

/-- `τ((a x)⋆(a x)) ≤ ‖a‖² τ(x⋆x)` for `x ∈ 𝔫_τ`, in real numbers. -/
private theorem toReal_map_star_mul_mul_le (hτ : IsTrace τ) (a : B)
    (x : hτ.sqIntegrableSubmodule) :
    (τ (star (a * x) * (a * x))).toReal ≤ ‖a‖ ^ 2 * (τ (star (x : B) * x)).toReal := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (mem_sqIntegrable.1 (hτ.coe_mem_sqIntegrable x))).ne
    (hτ.map_star_mul_mul_le a x)
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm, CStarRing.norm_star_mul_self, ← sq] at h

/-- Left multiplication by `a` on `𝔫_τ`. -/
private noncomputable def mulLeftSqIntegrable (hτ : IsTrace τ) (a : B) :
    hτ.sqIntegrableSubmodule →ₗ[ℂ] hτ.sqIntegrableSubmodule :=
  (LinearMap.mulLeft ℂ a).restrict fun _ hx ↦ hτ.mem_sqIntegrableSubmodule.2
    (hτ.mul_mem_sqIntegrable_left a (hτ.mem_sqIntegrableSubmodule.1 hx))

/-- Left multiplication by `a` on the pre-Hilbert space of a trace, bounded by `‖a‖`. -/
private noncomputable def leftMulPreGNS (hτ : IsTrace τ) (a : B) : hτ.PreGNS →L[ℂ] hτ.PreGNS :=
  (hτ.toPreGNS.toLinearMap ∘ₗ hτ.mulLeftSqIntegrable a ∘ₗ hτ.toPreGNS.symm.toLinearMap)
    |>.mkContinuous ‖a‖ fun v ↦ by
      obtain ⟨x, rfl⟩ := hτ.toPreGNS.surjective v
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      simpa [mul_pow, norm_toPreGNS_sq, mulLeftSqIntegrable] using
        hτ.toReal_map_star_mul_mul_le a x

private theorem leftMulPreGNS_toPreGNS (hτ : IsTrace τ) (a : B) (x : hτ.sqIntegrableSubmodule) :
    hτ.leftMulPreGNS a (hτ.toPreGNS x) =
      hτ.toPreGNS ⟨a * x, hτ.mem_sqIntegrableSubmodule.2
        (hτ.mul_mem_sqIntegrable_left a (hτ.coe_mem_sqIntegrable x))⟩ :=
  (rfl)

private theorem completion_leftMulPreGNS_toGNS (hτ : IsTrace τ) (a : B)
    (x : hτ.sqIntegrableSubmodule) :
    (hτ.leftMulPreGNS a).completion (hτ.toGNS x) =
      hτ.toGNS ⟨a * x, hτ.mem_sqIntegrableSubmodule.2
        (hτ.mul_mem_sqIntegrable_left a (hτ.coe_mem_sqIntegrable x))⟩ := by
  rw [toGNS_apply, ContinuousLinearMap.completion_apply_coe, leftMulPreGNS_toPreGNS, toGNS_apply]

/-- The **left representation** `π_τ` of `B` on the GNS space of a trace,
`π_τ(a) Λ_τ(x) = Λ_τ(a x)`. -/
noncomputable def gnsNonUnitalStarAlgHom (hτ : IsTrace τ) :
    B →⋆ₙₐ[ℂ] (hτ.GNS →L[ℂ] hτ.GNS) where
  toFun a := (hτ.leftMulPreGNS a).completion
  map_smul' c a := hτ.gns_continuousLinearMap_ext fun x ↦ by
    simp only [completion_leftMulPreGNS_toGNS, smul_apply, ← _root_.map_smul]
    congr 1
    ext
    simp [smul_mul_assoc]
  map_zero' := hτ.gns_continuousLinearMap_ext fun x ↦ by
    simp only [completion_leftMulPreGNS_toGNS, zero_apply, ← _root_.map_zero hτ.toGNS]
    congr 1
    ext
    simp
  map_add' a b := hτ.gns_continuousLinearMap_ext fun x ↦ by
    simp only [completion_leftMulPreGNS_toGNS, add_apply, ← _root_.map_add]
    congr 1
    ext
    simp [add_mul]
  map_mul' a b := hτ.gns_continuousLinearMap_ext fun x ↦ by
    simp only [completion_leftMulPreGNS_toGNS, mul_apply_eq_comp]
    congr 1
    ext
    simp [mul_assoc]
  map_star' a := by
    refine ((hτ.leftMulPreGNS (star a)).completion.eq_adjoint_iff
      (hτ.leftMulPreGNS a).completion).2 fun v w ↦ ?_
    induction v, w using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v w =>
      obtain ⟨x, rfl⟩ := hτ.toPreGNS.surjective v
      obtain ⟨y, rfl⟩ := hτ.toPreGNS.surjective w
      simp only [← toGNS_apply, completion_leftMulPreGNS_toGNS, inner_toGNS, bitrace_apply]
      congr 1
      ext
      simp [star_mul, mul_assoc]

/-- `π_τ(a) Λ_τ(x) = Λ_τ(a x)`. -/
@[simp]
theorem gnsNonUnitalStarAlgHom_apply_toGNS (hτ : IsTrace τ) (a : B)
    (x : hτ.sqIntegrableSubmodule) :
    hτ.gnsNonUnitalStarAlgHom a (hτ.toGNS x) =
      hτ.toGNS ⟨a * x, hτ.mem_sqIntegrableSubmodule.2
        (hτ.mul_mem_sqIntegrable_left a (hτ.coe_mem_sqIntegrable x))⟩ :=
  hτ.completion_leftMulPreGNS_toGNS a x

/-! ### The right representation -/

/-- `τ((x b)⋆(x b)) ≤ ‖b‖² τ(x⋆x)` for `x ∈ 𝔫_τ`, by the trace identity. -/
private theorem toReal_map_star_mul_mul_le_right (hτ : IsTrace τ) (b : B)
    (x : hτ.sqIntegrableSubmodule) :
    (τ (star (x * b) * (x * b))).toReal ≤ ‖b‖ ^ 2 * (τ (star (x : B) * x)).toReal := by
  -- `τ((x b)⋆(x b)) = τ((b⋆x⋆)⋆(b⋆x⋆)) ≤ ‖b b⋆‖ τ(x x⋆) = ‖b‖² τ(x⋆x)`.
  have hx : (star (x : B)) ∈ sqIntegrable τ := hτ.star_mem_sqIntegrable (hτ.coe_mem_sqIntegrable x)
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.coe_lt_top (mem_sqIntegrable.1 hx)).ne
    (hτ.map_star_mul_mul_le (star b) (star (x : B)))
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm, CStarRing.norm_star_mul_self,
    norm_star, ← sq, hτ.map_star_star_mul_star, ← star_mul, hτ.map_star_star_mul_star] at h

/-- Right multiplication by `b` on `𝔫_τ`. -/
private noncomputable def mulRightSqIntegrable (hτ : IsTrace τ) (b : B) :
    hτ.sqIntegrableSubmodule →ₗ[ℂ] hτ.sqIntegrableSubmodule :=
  (LinearMap.mulRight ℂ b).restrict fun _ hx ↦ hτ.mem_sqIntegrableSubmodule.2
    (hτ.mul_mem_sqIntegrable_right b (hτ.mem_sqIntegrableSubmodule.1 hx))

/-- Right multiplication by `b` on the pre-Hilbert space of a trace, bounded by `‖b‖`. -/
private noncomputable def rightMulPreGNS (hτ : IsTrace τ) (b : B) :
    hτ.PreGNS →L[ℂ] hτ.PreGNS :=
  (hτ.toPreGNS.toLinearMap ∘ₗ hτ.mulRightSqIntegrable b ∘ₗ hτ.toPreGNS.symm.toLinearMap)
    |>.mkContinuous ‖b‖ fun v ↦ by
      obtain ⟨x, rfl⟩ := hτ.toPreGNS.surjective v
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      simpa [mul_pow, norm_toPreGNS_sq, mulRightSqIntegrable] using
        hτ.toReal_map_star_mul_mul_le_right b x

private theorem rightMulPreGNS_toPreGNS (hτ : IsTrace τ) (b : B)
    (x : hτ.sqIntegrableSubmodule) :
    hτ.rightMulPreGNS b (hτ.toPreGNS x) =
      hτ.toPreGNS ⟨x * b, hτ.mem_sqIntegrableSubmodule.2
        (hτ.mul_mem_sqIntegrable_right b (hτ.coe_mem_sqIntegrable x))⟩ :=
  (rfl)

private theorem completion_rightMulPreGNS_toGNS (hτ : IsTrace τ) (b : B)
    (x : hτ.sqIntegrableSubmodule) :
    (hτ.rightMulPreGNS b).completion (hτ.toGNS x) =
      hτ.toGNS ⟨x * b, hτ.mem_sqIntegrableSubmodule.2
        (hτ.mul_mem_sqIntegrable_right b (hτ.coe_mem_sqIntegrable x))⟩ := by
  rw [toGNS_apply, ContinuousLinearMap.completion_apply_coe, rightMulPreGNS_toPreGNS,
    toGNS_apply]

/-- The **right representation** `π_τᵒᵖ` of `Bᵐᵒᵖ` on the GNS space of a trace,
`π_τᵒᵖ(bᵒᵖ) Λ_τ(x) = Λ_τ(x b)`. -/
noncomputable def gnsRightNonUnitalStarAlgHom (hτ : IsTrace τ) :
    Bᵐᵒᵖ →⋆ₙₐ[ℂ] (hτ.GNS →L[ℂ] hτ.GNS) where
  toFun b := (hτ.rightMulPreGNS b.unop).completion
  map_smul' c b := hτ.gns_continuousLinearMap_ext fun x ↦ by
    simp only [completion_rightMulPreGNS_toGNS, smul_apply, ← _root_.map_smul]
    congr 1
    ext
    simp [mul_smul_comm]
  map_zero' := hτ.gns_continuousLinearMap_ext fun x ↦ by
    simp only [completion_rightMulPreGNS_toGNS, zero_apply, ← _root_.map_zero hτ.toGNS]
    congr 1
    ext
    simp
  map_add' a b := hτ.gns_continuousLinearMap_ext fun x ↦ by
    simp only [completion_rightMulPreGNS_toGNS, add_apply, ← _root_.map_add]
    congr 1
    ext
    simp [mul_add]
  map_mul' a b := hτ.gns_continuousLinearMap_ext fun x ↦ by
    simp only [completion_rightMulPreGNS_toGNS, mul_apply_eq_comp]
    congr 1
    ext
    simp [mul_assoc]
  map_star' b := by
    refine ((hτ.rightMulPreGNS (star b).unop).completion.eq_adjoint_iff
      (hτ.rightMulPreGNS b.unop).completion).2 fun v w ↦ ?_
    induction v, w using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v w =>
      obtain ⟨x, rfl⟩ := hτ.toPreGNS.surjective v
      obtain ⟨y, rfl⟩ := hτ.toPreGNS.surjective w
      simp only [← toGNS_apply, completion_rightMulPreGNS_toGNS, inner_toGNS, bitrace_apply]
      -- `τ(b x⋆ y) = τ(x⋆ y b)` by traciality of the linear extension.
      have h := hτ.linearMap_mul_comm
        (hτ.star_mul_mem_domain (hτ.coe_mem_sqIntegrable y) (hτ.coe_mem_sqIntegrable x)) b.unop
      simp only [unop_star, star_mul, star_star, mul_assoc] at h ⊢
      exact h.symm

/-- `π_τᵒᵖ(bᵒᵖ) Λ_τ(x) = Λ_τ(x b)`. -/
@[simp]
theorem gnsRightNonUnitalStarAlgHom_apply_toGNS (hτ : IsTrace τ) (b : Bᵐᵒᵖ)
    (x : hτ.sqIntegrableSubmodule) :
    hτ.gnsRightNonUnitalStarAlgHom b (hτ.toGNS x) =
      hτ.toGNS ⟨x * b.unop, hτ.mem_sqIntegrableSubmodule.2
        (hτ.mul_mem_sqIntegrable_right b.unop (hτ.coe_mem_sqIntegrable x))⟩ :=
  hτ.completion_rightMulPreGNS_toGNS b.unop x

/-- The left and right representations of a trace commute. -/
theorem commute_gnsNonUnitalStarAlgHom_gnsRightNonUnitalStarAlgHom (hτ : IsTrace τ) (a : B)
    (b : Bᵐᵒᵖ) : Commute (hτ.gnsNonUnitalStarAlgHom a) (hτ.gnsRightNonUnitalStarAlgHom b) :=
  hτ.gns_continuousLinearMap_ext fun x ↦ by
    simp only [mul_apply_eq_comp, gnsRightNonUnitalStarAlgHom_apply_toGNS,
      gnsNonUnitalStarAlgHom_apply_toGNS]
    congr 2
    exact (mul_assoc _ _ _).symm

/-! ### The conjugation -/

/-- The conjugation `x ↦ x⋆` of the pre-Hilbert space of a trace, a conjugate-linear isometric
involution by the trace identity. -/
private noncomputable def preGNSConj (hτ : IsTrace τ) : hτ.PreGNS ≃ₗᵢ⋆[ℂ] hτ.PreGNS where
  toFun v := hτ.toPreGNS ⟨star (hτ.toPreGNS.symm v : B), hτ.mem_sqIntegrableSubmodule.2
    (hτ.star_mem_sqIntegrable (hτ.coe_mem_sqIntegrable (hτ.toPreGNS.symm v)))⟩
  invFun v := hτ.toPreGNS ⟨star (hτ.toPreGNS.symm v : B), hτ.mem_sqIntegrableSubmodule.2
    (hτ.star_mem_sqIntegrable (hτ.coe_mem_sqIntegrable (hτ.toPreGNS.symm v)))⟩
  map_add' v w := by
    rw [← map_add]
    congr 1
    ext
    simp
  map_smul' c v := by
    rw [← map_smul]
    congr 1
    ext
    simp
  left_inv v := by
    obtain ⟨x, rfl⟩ := hτ.toPreGNS.surjective v
    simp
  right_inv v := by
    obtain ⟨x, rfl⟩ := hτ.toPreGNS.surjective v
    simp
  norm_map' v := by
    obtain ⟨x, rfl⟩ := hτ.toPreGNS.surjective v
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    simp [norm_toPreGNS_sq, hτ.map_star_mul_self]

private theorem preGNSConj_toPreGNS (hτ : IsTrace τ) (x : hτ.sqIntegrableSubmodule) :
    hτ.preGNSConj (hτ.toPreGNS x) =
      hτ.toPreGNS ⟨star (x : B), hτ.mem_sqIntegrableSubmodule.2
        (hτ.star_mem_sqIntegrable (hτ.coe_mem_sqIntegrable x))⟩ :=
  (rfl)

private theorem preGNSConj_symm (hτ : IsTrace τ) : hτ.preGNSConj.symm = hτ.preGNSConj :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- The **conjugation** `J_τ` of the GNS space of a trace: the conjugate-linear isometric
involution extending `Λ_τ(x) ↦ Λ_τ(x⋆)`. -/
noncomputable def gnsConj (hτ : IsTrace τ) : hτ.GNS ≃ₗᵢ⋆[ℂ] hτ.GNS :=
  hτ.preGNSConj.completion

/-- `J_τ Λ_τ(x) = Λ_τ(x⋆)`. -/
@[simp]
theorem gnsConj_apply_toGNS (hτ : IsTrace τ) (x : hτ.sqIntegrableSubmodule) :
    hτ.gnsConj (hτ.toGNS x) = hτ.toGNS ⟨star (x : B), hτ.mem_sqIntegrableSubmodule.2
        (hτ.star_mem_sqIntegrable (hτ.coe_mem_sqIntegrable x))⟩ := by
  rw [gnsConj, toGNS_apply, LinearIsometryEquiv.completion_apply_coe, preGNSConj_toPreGNS,
    toGNS_apply]

/-- The conjugation is its own inverse. -/
@[simp]
theorem gnsConj_symm (hτ : IsTrace τ) : hτ.gnsConj.symm = hτ.gnsConj := by
  rw [gnsConj, LinearIsometryEquiv.completion_symm, preGNSConj_symm]

/-- The conjugation is an involution, `J_τ² = 1`. -/
@[simp]
theorem gnsConj_gnsConj (hτ : IsTrace τ) (ξ : hτ.GNS) : hτ.gnsConj (hτ.gnsConj ξ) = ξ := by
  simpa only [gnsConj_symm] using hτ.gnsConj.apply_symm_apply ξ

/-- The conjugation is antiunitary: `⟪J_τ ξ, J_τ η⟫ = ⟪η, ξ⟫`. -/
@[simp]
theorem inner_gnsConj_gnsConj (hτ : IsTrace τ) (ξ η : hτ.GNS) :
    ⟪hτ.gnsConj ξ, hτ.gnsConj η⟫_ℂ = ⟪η, ξ⟫_ℂ :=
  (hτ.gnsConj.toLinearIsometry.inner_map_map_eq_conj ξ η).trans (inner_conj_symm η ξ)

/-- The conjugation exchanges the two representations: `J_τ π_τ(a) J_τ = π_τᵒᵖ((a⋆)ᵒᵖ)`. -/
theorem gnsConj_gnsNonUnitalStarAlgHom_gnsConj (hτ : IsTrace τ) (a : B) (ξ : hτ.GNS) :
    hτ.gnsConj (hτ.gnsNonUnitalStarAlgHom a (hτ.gnsConj ξ)) =
      hτ.gnsRightNonUnitalStarAlgHom (op (star a)) ξ := by
  induction ξ using hτ.denseRange_toGNS.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    simp only [gnsConj_apply_toGNS, gnsNonUnitalStarAlgHom_apply_toGNS,
      gnsRightNonUnitalStarAlgHom_apply_toGNS, unop_op]
    congr 2
    simp

end IsTrace

end TauCeti
