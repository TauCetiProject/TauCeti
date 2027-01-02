/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.Hom
public import TauCeti.Analysis.CStarAlgebra.Ideal.Basic
public import TauCeti.Topology.ContinuousMap.Star
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Star
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.CompactlySupported

/-!
# Evaluation kernels in `C(X, A)` and `C₀(Y, A)` as closed ideals

For a non-unital complex C⋆-algebra `A`, the kernel `TwoSidedIdeal.ker φ` of a `⋆`-homomorphism
`φ` is a closed two-sided ideal, hence itself a `⋆`-algebra (`TwoSidedIdeal.instStar`). This file
identifies the kernels of point evaluations with the evaluation-kernel subalgebras of
`TauCeti.Topology.ContinuousMap.Ideals` and with `C₀` of an open subspace omitting one point.

## Main declarations

* `ContinuousMap.evalKerSubalgebraEquivKerEval`: for compact `X` and `x : X`,
  `evalKerSubalgebra ℂ A x ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x)`.
* `ZeroAtInftyContinuousMap.vanishingIdeal A x`: the ideal of the functions in `C₀(X, A)` vanishing
  at `x`, the kernel of the evaluation. It is closed, and it is a proper ideal if `X` is a locally
  compact regular space and `A` is not zero.
* `ZeroAtInftyContinuousMap.equivKerEvalOfRangeComplSingleton`: for an open embedding
  `e : X → Y` into an `R₁` space whose range omits only `y₀`, extension by zero gives
  `C₀(X, A) ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀)`.
-/

public section

open Set Topology
open scoped ZeroAtInfty

namespace ContinuousMap

/-- For a compact space `X` and `x : X`, `ContinuousMap.evalKerSubalgebra ℂ A x` is
`⋆`-isomorphic to the closed two-sided kernel ideal
`TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x)`. -/
def evalKerSubalgebraEquivKerEval (X A : Type*) [TopologicalSpace X] [CompactSpace X]
    [NonUnitalCStarAlgebra A] (x : X) :
    evalKerSubalgebra ℂ A x ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x) where
  toFun F := ⟨F.val, (TwoSidedIdeal.mem_ker _).mpr <| by
    simpa using mem_evalKerSubalgebra.mp F.property⟩
  invFun F := ⟨F.val, mem_evalKerSubalgebra.mpr <| by
    simpa using (TwoSidedIdeal.mem_ker _).mp F.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

@[simp] theorem coe_evalKerSubalgebraEquivKerEval_apply {X A : Type*} [TopologicalSpace X]
    [CompactSpace X] [NonUnitalCStarAlgebra A] (x : X) (F : evalKerSubalgebra ℂ A x) :
    ((evalKerSubalgebraEquivKerEval X A x F :
      TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x)) : C(X, A)) = F.val := (rfl)

@[simp] theorem coe_evalKerSubalgebraEquivKerEval_symm_apply {X A : Type*} [TopologicalSpace X]
    [CompactSpace X] [NonUnitalCStarAlgebra A] (x : X)
    (F : TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x)) :
    (((evalKerSubalgebraEquivKerEval X A x).symm F : evalKerSubalgebra ℂ A x) : C(X, A)) =
      F.val := (rfl)

end ContinuousMap

namespace ZeroAtInftyContinuousMap

section VanishingIdeal

variable {X A : Type*} [TopologicalSpace X] [NonUnitalCStarAlgebra A]

variable (A) in
/-- The ideal of the functions in `C₀(X, A)` vanishing at `x`. -/
def vanishingIdeal (x : X) : TwoSidedIdeal C₀(X, A) :=
  TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x)

variable (A) in
/-- The ideal of the functions vanishing at `x` is the kernel of the evaluation at `x`. -/
theorem vanishingIdeal_def (x : X) :
    vanishingIdeal A x = TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A x) := (rfl)

@[simp]
theorem mem_vanishingIdeal {x : X} {f : C₀(X, A)} : f ∈ vanishingIdeal A x ↔ f x = 0 := by
  simp [vanishingIdeal, TwoSidedIdeal.mem_ker]

/-- The ideal of the functions vanishing at `x` is closed. -/
instance isClosed_vanishingIdeal (x : X) : IsClosed (vanishingIdeal A x : Set C₀(X, A)) :=
  NonUnitalStarAlgHom.isClosed_ker (evalNonUnitalStarAlgHom ℂ A x)

/-- On a locally compact regular space, some function in `C₀(X, A)` does not vanish at `x`, if `A`
is not zero. -/
theorem vanishingIdeal_ne_top [LocallyCompactSpace X] [RegularSpace X] [Nontrivial A] (x : X) :
    vanishingIdeal A x ≠ ⊤ := by
  obtain ⟨u, hu, -⟩ := exists_eventually_eq_one_norm_le_one (R := ℂ) x
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  intro h
  have : u.smulConst a ∈ vanishingIdeal A x := h ▸ trivial
  exact ha (by simpa [hu.self_of_nhds] using this)

end VanishingIdeal

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [R1Space Y]
  {e : X → Y} {y₀ : Y}

/-- When an open embedding `e : X → Y` into an `R₁` space misses only the point `y₀`, extension by
zero identifies `C₀(X, A)` with `TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀)`. -/
noncomputable def equivKerEvalOfRangeComplSingleton (A : Type*) [NonUnitalCStarAlgebra A]
    (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ range e ↔ y = y₀) :
    C₀(X, A) ≃⋆ₐ[ℂ] TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀) :=
  (extendZeroStarAlgEquiv ℂ A he).trans
    { toFun g := ⟨g.val, (TwoSidedIdeal.mem_ker _).mpr <| by
        simpa using mem_zeroOnComplRangeSubalgebra.mp g.property y₀ ((hcompl y₀).mpr rfl)⟩
      invFun g := ⟨g.val, mem_zeroOnComplRangeSubalgebra.mpr fun y hy => by
        simpa [(hcompl y).mp hy] using
          (TwoSidedIdeal.mem_ker (evalNonUnitalStarAlgHom ℂ A y₀)).mp g.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }

@[simp] theorem coe_equivKerEvalOfRangeComplSingleton_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ range e ↔ y = y₀) (f : C₀(X, A)) :
    ((equivKerEvalOfRangeComplSingleton A he hcompl f :
      TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀)) : C₀(Y, A)) = extendZero he f := by
  simp [equivKerEvalOfRangeComplSingleton]

@[simp] theorem equivKerEvalOfRangeComplSingleton_symm_apply {A : Type*} [NonUnitalCStarAlgebra A]
    (he : IsOpenEmbedding e) (hcompl : ∀ y, y ∉ range e ↔ y = y₀)
    (g : TwoSidedIdeal.ker (evalNonUnitalStarAlgHom ℂ A y₀)) (x : X) :
    (equivKerEvalOfRangeComplSingleton A he hcompl).symm g x = (g : C₀(Y, A)) (e x) :=
  extendZeroStarAlgEquiv_symm_apply he _ x

end ZeroAtInftyContinuousMap
