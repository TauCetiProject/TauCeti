/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Derivative
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Complex derivatives act positively on local homology

A complex differentiable map with injective derivative and an isolated point in its fibre induces
the same local homology map as the translation with the same value at that point. This follows
from the real Jacobian comparison in `TauCeti.AlgebraicTopology.Singular.LocalHomology.Derivative`
and positivity of the real determinant of an injective complex-linear map.
-/

public section

universe w v u

open CategoryTheory Limits Topology

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A complex differentiable map with injective derivative induces the same local homology map as
the translation with the same value at the base point, provided that base point is isolated in
its fibre on the domain. -/
theorem localHomologyMap_domRestrict_eq_of_hasFDerivAt (R : A) {f : E → E} {f' : E →L[ℂ] E}
    {x : E} {U : Set E} (hU : U ∈ 𝓝 x) (hfU : ContinuousOn f U)
    (hf : HasFDerivAt f (f'.restrictScalars ℝ) x) (hf' : Function.Injective f')
    (hfx : ∀ y ∈ U, f y = f x → y = x) (k : ℕ) :
    localHomologyMap R (⟨U.domRestrict f, hfU.domRestrict⟩ : C(U, E))
        (S := {⟨x, mem_of_mem_nhds hU⟩}) (T := {f x}) (by
          rintro y hy
          exact Subtype.ext (hfx y y.property hy)) k =
      localHomologyMap R (⟨fun y : U ↦ f x + (y - x), by fun_prop⟩ : C(U, E))
        (S := {⟨x, mem_of_mem_nhds hU⟩}) (T := {f x}) (by
          rintro _ hy
          exact Subtype.ext <| sub_eq_zero.1 (add_eq_left.1 hy)) k := by
  have hdet : 0 < (f'.restrictScalars ℝ).det :=
    LinearMap.det_restrictScalars_pos_iff_injective.2 hf'
  have h := localHomologyMap_domRestrict_eq_sign_det_smul_of_hasFDerivAt R hU hfU hf
    (ne_of_gt hdet) hfx k
  simpa only [sign_pos hdet, SignType.coe_one, one_zsmul] using h

end TauCeti
