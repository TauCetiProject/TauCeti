/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable

/-!
# Extending formal adjoint pairs along dense linear maps

`TauCeti.AdjointableMap.extendOfAdjointPair` extends a bounded map with a formal adjoint
between dense subspaces. `CStarModule.exists_bound_of_inner_eq` supplies the bound on the adjoint.
By `extendOfAdjointPair_unique` it is the only adjointable map sending `ι v` to `κ (f v)`,
and `adjoint_extendOfAdjointPair` exchanges the maps. The bound on the original map also bounds
the norm of the extension by `norm_extendOfAdjointPair_le`.
-/

public section

namespace TauCeti.AdjointableMap

variable {A X Y : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [SMul A X] [CStarModule A X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [SMul A Y] [CStarModule A Y]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ι : V →ₗ[ℂ] X} {κ : W →ₗ[ℂ] Y} {f : V →ₗ[ℂ] W} {g : W →ₗ[ℂ] V}
  [CompleteSpace X] [CompleteSpace Y]

/-- A bounded map `ι v ↦ κ (f v)` on a dense range with a formal adjoint `κ w ↦ ι (g w)`
on another dense range extends to an adjointable map between complete Hilbert modules.
The bound for `g` is inferred from that for `f` unless supplied explicitly. -/
noncomputable def extendOfAdjointPair (hι : DenseRange ι) (hκ : DenseRange κ)
    (hfg : ∀ v w, inner A (κ (f v)) (κ w) = inner A (ι v) (ι (g w)))
    (hf : ∃ c : ℝ, ∀ v, ‖κ (f v)‖ ≤ c * ‖ι v‖)
    (hg : ∃ c : ℝ, ∀ w, ‖ι (g w)‖ ≤ c * ‖κ w‖ := CStarModule.exists_bound_of_inner_eq hfg hf) :
    AdjointableMap A X Y where
  toContinuousLinearMap := (κ ∘ₗ f).extendOfNorm ι
  adjoint' := (ι ∘ₗ g).extendOfNorm κ
  inner_map_eq' x y := by
    have hc₁ := CStarModule.continuous_inner (A := A) (E := Y)
    have hc₂ := CStarModule.continuous_inner (A := A) (E := X)
    refine hι.induction_on x (isClosed_eq (hc₁.comp ((ContinuousLinearMap.continuous _).prodMk
      continuous_const)) (hc₂.comp (continuous_id.prodMk continuous_const))) fun v => ?_
    refine hκ.induction_on y (isClosed_eq (hc₁.comp (continuous_const.prodMk continuous_id))
      (hc₂.comp (continuous_const.prodMk (ContinuousLinearMap.continuous _)))) fun w => ?_
    rw [LinearMap.extendOfNorm_eq (f := κ ∘ₗ f) hι hf,
      LinearMap.extendOfNorm_eq (f := ι ∘ₗ g) hκ hg]
    exact hfg v w

variable {hι : DenseRange ι} {hκ : DenseRange κ}
  {hfg : ∀ v w, inner A (κ (f v)) (κ w) = inner A (ι v) (ι (g w))}
  {hf : ∃ c : ℝ, ∀ v, ‖κ (f v)‖ ≤ c * ‖ι v‖}
  {hg : ∃ c : ℝ, ∀ w, ‖ι (g w)‖ ≤ c * ‖κ w‖}

/-- The underlying continuous linear map is the bounded extension of `κ ∘ₗ f` along `ι`. -/
theorem toContinuousLinearMap_extendOfAdjointPair :
    (extendOfAdjointPair hι hκ hfg hf hg).toContinuousLinearMap = (κ ∘ₗ f).extendOfNorm ι :=
  (rfl)

@[simp] theorem extendOfAdjointPair_apply (v : V) :
    extendOfAdjointPair hι hκ hfg hf hg (ι v) = κ (f v) := by
  rw [← toContinuousLinearMap_apply, toContinuousLinearMap_extendOfAdjointPair]
  exact LinearMap.extendOfNorm_eq (f := κ ∘ₗ f) hι hf v

/-- The extension is the only adjointable map sending `ι v` to `κ (f v)`. -/
theorem extendOfAdjointPair_unique {T : AdjointableMap A X Y} (hT : ∀ v, T (ι v) = κ (f v)) :
    extendOfAdjointPair hι hκ hfg hf hg = T :=
  AdjointableMap.ext fun x => hι.induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
    fun v => by rw [extendOfAdjointPair_apply, hT]

/-- Taking the adjoint of the extension exchanges the two maps of the formal adjoint pair. -/
@[simp] theorem adjoint_extendOfAdjointPair :
    (extendOfAdjointPair hι hκ hfg hf hg).adjoint = extendOfAdjointPair hκ hι
      (fun w v => by rw [← CStarModule.star_inner, ← hfg, CStarModule.star_inner]) hg hf :=
  AdjointableMap.ext fun _ => adjoint_mk_apply ..

/-- The extension has norm at most `c` if `‖κ (f v)‖ ≤ c * ‖ι v‖` for all `v`. -/
theorem norm_extendOfAdjointPair_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, ‖κ (f v)‖ ≤ c * ‖ι v‖) : ‖extendOfAdjointPair hι hκ hfg hf hg‖ ≤ c := by
  rw [norm_def, toContinuousLinearMap_extendOfAdjointPair]
  exact LinearMap.opNorm_extendOfNorm_le (f := κ ∘ₗ f) hι hc h

end TauCeti.AdjointableMap
