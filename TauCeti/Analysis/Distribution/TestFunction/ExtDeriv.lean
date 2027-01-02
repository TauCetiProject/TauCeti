/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.Calculus.DifferentialForm.Along
public import TauCeti.Analysis.Normed.Module.Alternating.Curry
public import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# The exterior derivative of test forms

For an open set `Ω` of a real normed space `E`, a *test `k`-form* on `Ω` with coefficients in
`F` is a test function `ω ∈ 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)`: a smooth compactly supported `k`-form whose
support lies in `Ω`. This file packages Mathlib's exterior derivative `extDeriv` of differential
forms on normed spaces as a continuous linear map between test forms, in the style of Mathlib's
`TestFunction.fderivCLM`. It is the case `P = id` of the exterior derivative `D_P` along a linear
map `P : V → E` (`ContinuousLinearMap.extDerivAlong`), which acts on the test functions
`ω ∈ 𝓓(Ω, V [⋀^Fin k]→L[ℝ] F)` with values in the alternating forms on `V`, and maps those of class
`C^n` to those of class `C^s` for `s + 1 ≤ n`. For the two projections `P : E × E → E` these are the
operators `d'` and `d''` on test superforms.

Test forms are the Euclidean chart model of the test forms acted on by currents: a `k`-current
on `Ω` is a continuous linear functional `T` on test `k`-forms, and its boundary is the transpose
`∂T = T ∘ d` of this exterior derivative. The identity `d ∘ d = 0` gives `∂ ∘ ∂ = 0`.

For a constant form `α`, a vector `y` and a scalar test function `g`, Cartan's formula reads
`d (g • ι_y α) + ι_y d (g • α) = ∂_y g • α`, where `ι_y α` is the interior product. In degree
`k + 1 ≥ dim E` the second term vanishes, so `g • ι_y α` has exterior derivative `∂_y g • α`.
Consequently, if a continuous linear functional `T` on test `(k + 1)`-forms, `k + 1 ≥ dim E`,
annihilates every exact test form, then the scalar distribution `g ↦ T (g • α)` has vanishing
distributional derivatives in every direction. This is the step that
reduces the constancy theorem for top-degree currents without boundary to the constancy of scalar
distributions whose derivatives all vanish.

## Main declarations

* `TestFunction.extDerivAlongCLM`: the exterior derivative `D_P` along a linear map `P : V → E`,
  from `C^n` to `C^s` test functions with values in the alternating forms on `V`, for `s + 1 ≤ n`.
  It satisfies `D_P ∘ D_P = 0` (`TestFunction.extDerivAlongCLM_extDerivAlongCLM_self`) and
  `D_P ∘ D_Q = -D_Q ∘ D_P` (`TestFunction.extDerivAlongCLM_anticomm`).
* `TestFunction.extDerivCLM`: the exterior derivative `𝓓(Ω, Λᵏ) →L[ℝ] 𝓓(Ω, Λᵏ⁺¹)`, the case `P = id`
  (`TestFunction.extDerivAlongCLM_id`).
* `TestFunction.extDerivCLM_apply`: pointwise, it is Mathlib's `extDeriv`.
* `TestFunction.extDerivCLM_extDerivCLM`: `d (d ω) = 0`.
* `TestFunction.extDerivCLM_monoCLM`: the exterior derivative commutes with extending a test form
  from `Ω'` to a larger open set `Ω`.
* `ContinuousLinearMap.comp_monoCLM_comp_extDerivCLM`: restricting a current to an open subset
  commutes with the boundary.
* `ContinuousLinearMap.add_comp_extDerivCLM_comp_extDerivCLM`: the boundary of `A + ∂B` is `∂A`.
* `TestFunction.extDerivCLM_postcompCLM_toSpanSingleton_curryLeft_add`: Cartan's formula
  `d (g • ι_y α) + ι_y d (g • α) = ∂_y g • α` for a constant form `α`.
* `TestFunction.extDerivCLM_postcompCLM_toSpanSingleton_curryLeft`: the top-degree formula
  `d (g • ι_y α) = ∂_y g • α`.
* `TestFunction.extDerivCLM_postcompCLM_curryLeft_eq_divergence`: the identity
  `d (ι_φ α) = div φ • α` for a test vector field `φ` and a constant top-degree form `α`.
* `TestFunction.map_postcompCLM_toSpanSingleton_lineDerivOp_eq_zero`: a functional on top-degree
  test forms annihilating exact forms induces scalar distributions with vanishing derivatives.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7.
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §1.
-/

public section

namespace TestFunction

open TopologicalSpace ContinuousAlternatingMap LineDeriv
open scoped Distributions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω Ω' : Opens E} {k : ℕ}

section Along

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n s t : ℕ∞}

/-- The exterior derivative `D_P` along a continuous linear map `P : V → E`, as a continuous linear
map from the `C^n` test functions on `Ω` with values in the alternating `k`-forms on `V` to the
`C^s` test functions with values in the `(k + 1)`-forms. For `s + 1 ≤ n` it is pointwise
`ContinuousLinearMap.extDerivAlong`. Otherwise it is the zero map, like Mathlib's
`TestFunction.fderivCLM`.

The orders `n` and `s` are implicit, as they can often be inferred from context, or specified by a
type ascription. -/
noncomputable def extDerivAlongCLM (P : V →L[ℝ] E) :
    𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] F) →L[ℝ] 𝓓^{s}(Ω, V [⋀^Fin (k + 1)]→L[ℝ] F) :=
  postcompCLM P.extDerivAlongCLM ∘L fderivCLM ℝ n s

/-- The exterior derivative of a test function along `P`, as a function, is its exterior derivative
along `P` if `s + 1 ≤ n`, and zero otherwise. -/
@[simp]
theorem coe_extDerivAlongCLM (P : V →L[ℝ] E) (ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] F)) :
    ⇑(extDerivAlongCLM P ω : 𝓓^{s}(Ω, V [⋀^Fin (k + 1)]→L[ℝ] F)) =
      if s + 1 ≤ n then P.extDerivAlong ω else 0 := by
  ext1 x
  split_ifs with hs
  · simp [extDerivAlongCLM, ContinuousLinearMap.extDerivAlong_def, hs]
  · simp [extDerivAlongCLM, hs, -ContinuousLinearMap.extDerivAlongCLM_apply]

/-- For `s + 1 ≤ n`, the exterior derivative of a `C^n` test function along `P`, as a function, is
its exterior derivative along `P`. -/
theorem coe_extDerivAlongCLM_of_le (hs : s + 1 ≤ n) (P : V →L[ℝ] E)
    (ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] F)) :
    ⇑(extDerivAlongCLM P ω : 𝓓^{s}(Ω, V [⋀^Fin (k + 1)]→L[ℝ] F)) = P.extDerivAlong ω := by
  simp [hs]

/-- The exterior derivative along `P` from `C^n` to `C^s` test functions is zero unless
`s + 1 ≤ n`. -/
theorem extDerivAlongCLM_eq_zero (hs : ¬s + 1 ≤ n) (P : V →L[ℝ] E) :
    (extDerivAlongCLM P :
      𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] F) →L[ℝ] 𝓓^{s}(Ω, V [⋀^Fin (k + 1)]→L[ℝ] F)) = 0 := by
  ext ω : 2
  simp [hs]

/-- **`D_P ∘ D_Q = -D_Q ∘ D_P`** on test functions with values in the alternating forms on `V`. -/
theorem extDerivAlongCLM_anticomm (P Q : V →L[ℝ] E) (ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] F)) :
    (extDerivAlongCLM P (extDerivAlongCLM Q ω : 𝓓^{s}(Ω, V [⋀^Fin (k + 1)]→L[ℝ] F)) :
        𝓓^{t}(Ω, V [⋀^Fin (k + 2)]→L[ℝ] F)) =
      -extDerivAlongCLM Q (extDerivAlongCLM P ω : 𝓓^{s}(Ω, V [⋀^Fin (k + 1)]→L[ℝ] F)) := by
  by_cases hs : s + 1 ≤ n
  · by_cases ht : t + 1 ≤ s
    · have h1 : (1 : WithTop ℕ∞) ≤ s := mod_cast le_add_self.trans ht
      have h2 : (1 : WithTop ℕ∞) + 1 ≤ n := (add_le_add_left h1 1).trans (mod_cast hs)
      ext1 x
      simpa [hs, ht] using congrFun
        (P.extDerivAlong_anticomm Q ω.contDiff (by simpa [one_add_one_eq_two] using h2)) x
    · simp [extDerivAlongCLM_eq_zero ht]
  · simp [extDerivAlongCLM_eq_zero hs]

/-- **`D_P ∘ D_P = 0`** on test functions with values in the alternating forms on `V`. -/
@[simp]
theorem extDerivAlongCLM_extDerivAlongCLM_self (P : V →L[ℝ] E)
    (ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] F)) :
    (extDerivAlongCLM P (extDerivAlongCLM P ω : 𝓓^{s}(Ω, V [⋀^Fin (k + 1)]→L[ℝ] F)) :
      𝓓^{t}(Ω, V [⋀^Fin (k + 2)]→L[ℝ] F)) = 0 := by
  have h := eq_neg_iff_add_eq_zero.1 (extDerivAlongCLM_anticomm (s := s) (t := t) P P ω)
  rw [← two_smul ℝ] at h
  exact (two_ne_zero' ℝ).isUnit.smul_eq_zero.1 h

/-- **`D_P ∘ D_P = 0`** on test functions with values in the alternating forms on `V`, as an
identity of continuous linear maps. -/
@[simp]
theorem extDerivAlongCLM_comp_extDerivAlongCLM_self (P : V →L[ℝ] E) :
    ((extDerivAlongCLM P :
        𝓓^{s}(Ω, V [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] 𝓓^{t}(Ω, V [⋀^Fin (k + 2)]→L[ℝ] F)) ∘L
      (extDerivAlongCLM P : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] F) →L[ℝ] _)) = 0 := by
  ext ω : 1
  exact extDerivAlongCLM_extDerivAlongCLM_self P ω

/-- The exterior derivative along a linear map does not enlarge the support of a test function. -/
theorem tsupport_extDerivAlongCLM_subset (P : V →L[ℝ] E) (ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] F)) :
    tsupport (extDerivAlongCLM P ω : 𝓓^{s}(Ω, V [⋀^Fin (k + 1)]→L[ℝ] F)) ⊆ tsupport ω := by
  rw [coe_extDerivAlongCLM]
  split_ifs
  · exact P.tsupport_extDerivAlong_subset
  · simp

/-- The exterior derivative along a linear map commutes with extending test functions from `Ω'` to a
larger open set `Ω`. If `Ω' ⊄ Ω` both sides are `0`, since `monoCLM` is then the zero map. -/
@[simp]
theorem extDerivAlongCLM_monoCLM (P : V →L[ℝ] E) (ω : 𝓓^{n}(Ω', V [⋀^Fin k]→L[ℝ] F)) :
    (extDerivAlongCLM P (monoCLM ℝ ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] F)) :
        𝓓^{s}(Ω, V [⋀^Fin (k + 1)]→L[ℝ] F)) =
      monoCLM ℝ (extDerivAlongCLM P ω : 𝓓^{s}(Ω', V [⋀^Fin (k + 1)]→L[ℝ] F)) := by
  by_cases h : Ω' ≤ Ω
  · ext x : 1
    simp [monoCLM_apply, h]
  · simp [monoCLM_eq_zero fun hh ↦ h hh.2]

end Along

/-- The **exterior derivative** of test `k`-forms on `Ω` with coefficients in `F`, as a
continuous linear map into the test `(k + 1)`-forms: the exterior derivative along the identity.
Pointwise it is Mathlib's `extDeriv`. -/
noncomputable def extDerivCLM :
    𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) :=
  extDerivAlongCLM (.id ℝ E)

/-- The exterior derivative of test functions along the identity is the exterior derivative of test
forms. -/
@[simp]
theorem extDerivAlongCLM_id :
    (extDerivAlongCLM (.id ℝ E) : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] _) = extDerivCLM :=
  (rfl)

/-- The exterior derivative of a test form is pointwise its exterior derivative as a
differential form. -/
@[simp]
theorem extDerivCLM_apply (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) (x : E) :
    extDerivCLM ω x = extDeriv (ω : E → E [⋀^Fin k]→L[ℝ] F) x := by
  rw [← extDerivAlongCLM_id]
  simp [-extDerivAlongCLM_id]

/-- The exterior derivative of a test form, as a function, is its exterior derivative as a
differential form. -/
theorem coe_extDerivCLM (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    (extDerivCLM ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F) = extDeriv (ω : E → E [⋀^Fin k]→L[ℝ] F) :=
  funext (extDerivCLM_apply ω)

/-- **`d ∘ d = 0`** on test forms. -/
@[simp]
theorem extDerivCLM_extDerivCLM (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    extDerivCLM (extDerivCLM ω) = 0 :=
  extDerivAlongCLM_extDerivAlongCLM_self _ ω

/-- **`d ∘ d = 0`** on test forms, as an identity of continuous linear maps. -/
@[simp]
theorem extDerivCLM_comp_extDerivCLM :
    (extDerivCLM ∘L extDerivCLM :
      𝓓(Ω, E [⋀^Fin k]→L[ℝ] F) →L[ℝ] 𝓓(Ω, E [⋀^Fin (k + 2)]→L[ℝ] F)) = 0 :=
  extDerivAlongCLM_comp_extDerivAlongCLM_self _

/-- The exterior derivative does not enlarge the support of a test form. -/
theorem tsupport_extDerivCLM_subset (ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) :
    tsupport (extDerivCLM ω : E → E [⋀^Fin (k + 1)]→L[ℝ] F) ⊆ tsupport ω :=
  tsupport_extDerivAlongCLM_subset _ ω

/-- The exterior derivative of a test form extended from `Ω'` to a larger open set `Ω` is the
extension of its exterior derivative. If `Ω' ⊄ Ω` both sides are `0`, since `monoCLM` is then the
zero map. -/
@[simp]
theorem extDerivCLM_monoCLM (ω : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] F)) :
    extDerivCLM (monoCLM ℝ ω : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] F)) =
      (monoCLM ℝ (extDerivCLM ω) : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F)) :=
  extDerivAlongCLM_monoCLM _ ω

/-- In degree zero, the exterior derivative of the `0`-form with values `f` is the `1`-form
`Df`. -/
theorem extDerivCLM_postcompCLM_constOfIsEmptyLIE (f : 𝓓(Ω, F)) :
    extDerivCLM (postcompCLM (constOfIsEmptyLIE ℝ E F (Fin 0) : F →L[ℝ] E [⋀^Fin 0]→L[ℝ] F) f) =
      postcompCLM
        (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1) :
          (E →L[ℝ] F) →L[ℝ] E [⋀^Fin 1]→L[ℝ] F)
        (fderivCLM ℝ ⊤ ⊤ f) := by
  ext x : 1
  simp only [extDerivCLM_apply, postcompCLM_apply, fderivCLM_apply]
  exact extDeriv_constOfIsEmpty (f : E → F) x

/-- **Cartan's formula for a constant form times a scalar test.** For a constant `(k + 1)`-form
`α`, a vector `y` and a scalar test function `g`,
`d (g • ι_y α) + ι_y d (g • α) = ∂_y g • α`. Here `ι_y α = α.curryLeft y` is the interior product,
and the left side is the Lie derivative of `g • α` along the constant vector field `y`. -/
theorem extDerivCLM_postcompCLM_toSpanSingleton_curryLeft_add (α : E [⋀^Fin (k + 1)]→L[ℝ] F)
    (y : E) (g : 𝓓(Ω, ℝ)) :
    extDerivCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (α.curryLeft y)) g) +
        postcompCLM (curryLeftFlipL y)
          (extDerivCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) g)) =
      postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) (∂_{y} g) := by
  ext x : 1
  have hg : DifferentiableAt ℝ (g : E → ℝ) x := g.contDiff.differentiable (by simp) x
  -- The derivative of `g • β` at `x`, for a constant form `β`, is `w ↦ Dg(x) w • β`.
  have hd {m : ℕ} (β : E [⋀^Fin m]→L[ℝ] F) :
      fderiv ℝ (ContinuousLinearMap.toSpanSingleton ℝ β ∘ (g : E → ℝ)) x =
        (fderiv ℝ (g : E → ℝ) x).smulRight β := by
    have hfun : ContinuousLinearMap.toSpanSingleton ℝ β ∘ (g : E → ℝ) = fun z ↦ g z • β :=
      funext fun z ↦ ContinuousLinearMap.toSpanSingleton_apply ℝ β (g z)
    rw [hfun]
    exact (hg.hasFDerivAt.smul_const β).fderiv
  have hcomp : curryLeftFlipL y ∘L (fderiv ℝ (g : E → ℝ) x).smulRight α =
      (fderiv ℝ (g : E → ℝ) x).smulRight (α.curryLeft y) := by
    ext w : 1
    simp
  have hcartan := alternatizeUncurryFin_curryLeft_comp_add_curryLeft
    ((fderiv ℝ (g : E → ℝ) x).smulRight α) y
  rw [hcomp] at hcartan
  simp only [_root_.add_apply, postcompCLM_apply, Function.comp_apply, curryLeftFlipL_apply_apply,
    extDerivCLM_apply, extDeriv]
  rw [hd, hd, hcartan]
  simp [lineDerivOp_eq_lineDerivCLM ℝ, hg.lineDeriv_eq_fderiv]

/-- **The exterior derivative in top degree.** If `dim E ≤ k + 1`, then for a constant
`(k + 1)`-form `α`, a vector `y` and a scalar test function `g`, the test `k`-form `g • ι_y α`
has exterior derivative `∂_y g • α`. Here `ι_y α = α.curryLeft y` is the interior product. -/
theorem extDerivCLM_postcompCLM_toSpanSingleton_curryLeft [FiniteDimensional ℝ E]
    (hk : Module.finrank ℝ E ≤ k + 1) (α : E [⋀^Fin (k + 1)]→L[ℝ] F) (y : E) (g : 𝓓(Ω, ℝ)) :
    extDerivCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (α.curryLeft y)) g) =
      postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) (∂_{y} g) := by
  rw [← extDerivCLM_postcompCLM_toSpanSingleton_curryLeft_add, left_eq_add]
  -- The `(k + 2)`-form `d (g • α)` vanishes on a space of dimension at most `k + 1`.
  ext x : 1
  have h0 : extDerivCLM (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) g) x = 0 :=
    eq_zero_of_finrank_lt _ (by simpa using Nat.lt_succ_of_le hk)
  simp [h0]

/-- Exterior differentiation after contraction by a test vector field of a constant top-degree
form gives the divergence of that field times the top form. -/
theorem extDerivCLM_postcompCLM_curryLeft_eq_divergence [FiniteDimensional ℝ E]
    (hk : Module.finrank ℝ E ≤ k + 1)
    (α : E [⋀^Fin (k + 1)]→L[ℝ] F) (φ : 𝓓(Ω, E)) :
    extDerivCLM (postcompCLM α.curryLeft φ) =
      postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) (divergenceCLM φ) := by
  classical
  let b := Module.finBasis ℝ E
  let g (i : Fin (Module.finrank ℝ E)) : 𝓓(Ω, ℝ) := postcompCLM (b.coord i).toContinuousLinearMap φ
  have hφ : φ = ∑ i, postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (b i)) (g i) := by
    exact (sum_postcompCLM_toSpanSingleton_coord b φ).symm
  have hι (i : Fin (Module.finrank ℝ E)) :
      postcompCLM α.curryLeft
          (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (b i)) (g i)) =
        postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (α.curryLeft (b i))) (g i) := by
    ext x
    simp
  rw [hφ]
  simp only [_root_.map_sum, hι, extDerivCLM_postcompCLM_toSpanSingleton_curryLeft hk,
    divergenceCLM_postcompCLM_toSpanSingleton]

/-- A continuous linear functional `T` on test `(k + 1)`-forms, `dim E ≤ k + 1`, that annihilates
every exact test form (that is, a top-degree current with zero boundary `T ∘ d = 0`) annihilates
`∂_y g • α` for every constant `(k + 1)`-form `α`, vector `y` and scalar test function `g`. Thus
the scalar distribution `g ↦ T (g • α)` has vanishing distributional derivatives. -/
theorem map_postcompCLM_toSpanSingleton_lineDerivOp_eq_zero [FiniteDimensional ℝ E]
    {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    {T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] G} (hT : T ∘L extDerivCLM = 0)
    (hk : Module.finrank ℝ E ≤ k + 1) (α : E [⋀^Fin (k + 1)]→L[ℝ] F) (y : E) (g : 𝓓(Ω, ℝ)) :
    T (postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ α) (∂_{y} g)) = 0 := by
  rw [← extDerivCLM_postcompCLM_toSpanSingleton_curryLeft hk, ← ContinuousLinearMap.comp_apply,
    hT, zero_apply]

end TestFunction

namespace ContinuousLinearMap

open TestFunction TopologicalSpace
open scoped Distributions

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  {Ω Ω' : Opens E} {k : ℕ}

/-- **Restriction commutes with the boundary**: for a current `T` on `Ω` and an open subset
`Ω' ⊆ Ω`, the boundary of the restriction `T ∘ monoCLM` of `T` to `Ω'` is the restriction of the
boundary `∂ T = T ∘ d`. -/
theorem comp_monoCLM_comp_extDerivCLM
    (T : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] G) :
    (T ∘L (monoCLM ℝ : 𝓓(Ω', E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] _)) ∘L extDerivCLM =
      (T ∘L extDerivCLM) ∘L (monoCLM ℝ : 𝓓(Ω', E [⋀^Fin k]→L[ℝ] F) →L[ℝ] _) := by
  ext ω
  simp [extDerivCLM_monoCLM]

/-- **The boundary of `A + ∂B` is `∂A`**, since `∂∂B = 0`. -/
theorem add_comp_extDerivCLM_comp_extDerivCLM [ContinuousAdd G]
    (A : 𝓓(Ω, E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] G)
    (B : 𝓓(Ω, E [⋀^Fin (k + 2)]→L[ℝ] F) →L[ℝ] G) :
    (A + B ∘L extDerivCLM) ∘L extDerivCLM = A ∘L extDerivCLM := by
  rw [add_comp, comp_assoc, extDerivCLM_comp_extDerivCLM, comp_zero, add_zero]

end ContinuousLinearMap
