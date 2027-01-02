/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Module.Defs
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Localization of a Hilbert C⋆-module at a positive functional

For a positive functional `ω` of a C⋆-algebra `A` and a right Hilbert `A`-module `E`, the
localization of `E` at `ω` is the completion of `E` modulo `{x | ω ⟨x, x⟩ = 0}` for the inner
product `ω ⟨x, y⟩`. It is a Hilbert space, and the localization map `x ↦ [x]` is bounded by
`√‖ω‖` and has dense range. No unit and no normalization of `ω` are needed.

## Main declarations

* `TauCeti.StateLocalization ω E`: the localization of `E` at `ω`, a Hilbert space.
* `TauCeti.StateLocalization.mk ω`: the localization map `E →L[ℂ] StateLocalization ω E`, with
  `inner_mk_mk`, `norm_sq_mk`, `norm_mk_le`, `mk_eq_zero_iff`, `denseRange_mk` and the
  extensionality lemma `StateLocalization.ext`.
* `TauCeti.StateLocalization.lift ω f`: the map `[x] ↦ f x` on the localization for a linear map
  `f` with `‖f x‖ ≤ C ‖[x]‖`, with `lift_mk` and `norm_lift_le`.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 9.
-/

public section

open MulOpposite UniformSpace
open scoped ComplexOrder InnerProductSpace

namespace TauCeti

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E]

namespace StateLocalization

/-- A copy of the Hilbert `A`-module `E`, to carry the semi-inner product `ω ⟨x, y⟩`. -/
@[expose] def Pre (_ω : A →P[ℂ] ℂ) (E : Type*) : Type _ := E

variable (ω : A →P[ℂ] ℂ)

instance : AddCommGroup (Pre ω E) := inferInstanceAs (AddCommGroup E)

instance : Module ℂ (Pre ω E) := inferInstanceAs (Module ℂ E)

variable (E) in
/-- The linear equivalence from `E` to its copy `Pre ω E`. -/
def toPre : E ≃ₗ[ℂ] Pre ω E := LinearEquiv.refl ℂ E

/-- The semi-inner product `ω ⟨x, y⟩` on `Pre ω E`. -/
@[instance_reducible]
noncomputable def preCore : PreInnerProductSpace.Core ℂ (Pre ω E) where
  inner x y := ω (unop (inner Aᵐᵒᵖ ((toPre E ω).symm x) ((toPre E ω).symm y)))
  conj_inner_symm x y := by
    rw [starRingEnd_apply, ← map_star, ← unop_star, CStarModule.star_inner]
  re_inner_nonneg x :=
    (RCLike.nonneg_iff.mp (map_nonneg ω (unop_nonneg.mpr CStarModule.inner_self_nonneg))).1
  add_left x y z := by simp [CStarModule.inner_add_left]
  smul_left x y r := by simp [CStarModule.inner_smul_left_complex]

noncomputable instance : SeminormedAddCommGroup (Pre ω E) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preCore ω)

noncomputable instance : InnerProductSpace ℂ (Pre ω E) := InnerProductSpace.ofCore (preCore ω)

@[simp] theorem inner_toPre (x y : E) :
    ⟪toPre E ω x, toPre E ω y⟫_ℂ = ω (unop (inner Aᵐᵒᵖ x y)) :=
  (rfl)

private theorem norm_toPre_le (x : E) : ‖toPre E ω x‖ ≤ Real.sqrt ‖(ω : A →L[ℂ] ℂ)‖ * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_toPre, mul_pow, Real.sq_sqrt (norm_nonneg _)]
  calc RCLike.re (ω (unop (inner Aᵐᵒᵖ x x)))
      ≤ ‖ω (unop (inner Aᵐᵒᵖ x x))‖ := RCLike.re_le_norm _
    _ ≤ ‖(ω : A →L[ℂ] ℂ)‖ * ‖unop (inner Aᵐᵒᵖ x x)‖ := (ω : A →L[ℂ] ℂ).le_opNorm _
    _ = ‖(ω : A →L[ℂ] ℂ)‖ * ‖x‖ ^ 2 := by rw [norm_unop, ← CStarModule.norm_sq_eq Aᵐᵒᵖ]

end StateLocalization

/-- **The localization of a right Hilbert `A`-module at a positive functional** `ω`: the
completion of `E` modulo the vectors with `ω ⟨x, x⟩ = 0` for the inner product `ω ⟨x, y⟩`. -/
abbrev StateLocalization (ω : A →P[ℂ] ℂ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul Aᵐᵒᵖ E] [CStarModule Aᵐᵒᵖ E] : Type _ :=
  Completion (StateLocalization.Pre ω E)

namespace StateLocalization

variable (ω : A →P[ℂ] ℂ)

/-- The localization map `x ↦ [x]`. -/
noncomputable def mk : E →L[ℂ] StateLocalization ω E :=
  Completion.toComplL.comp <| (toPre E ω).toLinearMap.mkContinuous
    (Real.sqrt ‖(ω : A →L[ℂ] ℂ)‖) (norm_toPre_le ω)

theorem mk_apply (x : E) : mk ω x = (toPre E ω x : StateLocalization ω E) := by
  simp [mk]

/-- `⟨[x], [y]⟩ = ω ⟨x, y⟩`. -/
@[simp] theorem inner_mk_mk (x y : E) :
    ⟪mk ω x, mk ω y⟫_ℂ = ω (unop (inner Aᵐᵒᵖ x y)) := by
  rw [mk_apply, mk_apply, Completion.inner_coe, inner_toPre]

/-- `‖[x]‖² = Re ω ⟨x, x⟩`. -/
theorem norm_sq_mk (x : E) : ‖mk ω x‖ ^ 2 = (ω (unop (inner Aᵐᵒᵖ x x))).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_mk_mk, RCLike.re_to_complex]

/-- `‖[x]‖ ≤ √‖ω‖ ‖x‖`. -/
theorem norm_mk_le (x : E) : ‖mk ω x‖ ≤ Real.sqrt ‖(ω : A →L[ℂ] ℂ)‖ * ‖x‖ := by
  rw [mk_apply, Completion.norm_coe]
  exact norm_toPre_le ω x

/-- The class of `x` vanishes exactly when `ω ⟨x, x⟩ = 0`. -/
theorem mk_eq_zero_iff (x : E) : mk ω x = 0 ↔ ω (unop (inner Aᵐᵒᵖ x x)) = 0 :=
  (inner_self_eq_zero (𝕜 := ℂ)).symm.trans (by rw [inner_mk_mk])

/-- The classes of the elements of `E` are dense in the localization. -/
theorem denseRange_mk : DenseRange (mk ω (E := E)) := by
  rw [show ⇑(mk ω (E := E)) = ((↑) : Pre ω E → StateLocalization ω E) ∘ toPre E ω from
    funext (mk_apply ω)]
  exact Completion.denseRange_coe.comp (toPre E ω).surjective.denseRange
    (Completion.continuous_coe _)

variable {ω} in
/-- Two continuous linear maps out of the localization agree once they agree on the classes of
the elements of `E`. -/
@[ext]
theorem ext {R G : Type*} [Semiring R] {σ : ℂ →+* R} [TopologicalSpace G] [AddCommMonoid G]
    [Module R G] [T2Space G] {f g : StateLocalization ω E →SL[σ] G}
    (h : f.comp (mk ω) = g.comp (mk ω)) : f = g :=
  ContinuousLinearMap.ext fun z ↦ (denseRange_mk ω).induction_on z
    (isClosed_eq f.continuous g.continuous) fun x ↦ congr($h x)

section Lift

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- **The universal property of the localization**: the continuous linear map `[x] ↦ f x` on the
localization, for a linear map `f` on `E` with `‖f x‖ ≤ C ‖[x]‖` for some `C` (`lift_mk`). -/
noncomputable def lift (f : E →ₗ[ℂ] G) : StateLocalization ω E →L[ℂ] G :=
  f.extendOfNorm (mk ω).toLinearMap

/-- `lift ω f [x] = f x`. -/
@[simp] theorem lift_mk {f : E →ₗ[ℂ] G} (hf : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖mk ω x‖) (x : E) :
    lift ω f (mk ω x) = f x :=
  LinearMap.extendOfNorm_eq (denseRange_mk ω) hf x

/-- `‖lift ω f‖ ≤ C` when `‖f x‖ ≤ C ‖[x]‖`. -/
theorem norm_lift_le {f : E →ₗ[ℂ] G} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, ‖f x‖ ≤ C * ‖mk ω x‖) :
    ‖lift ω f‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_mk ω) hC hf

end Lift

end StateLocalization

end TauCeti
