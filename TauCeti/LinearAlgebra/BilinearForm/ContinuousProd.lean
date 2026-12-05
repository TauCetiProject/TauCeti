/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import TauCeti.LinearAlgebra.BilinearForm.Prod

/-!
# Orthogonal products of continuous bilinear forms

The orthogonal product `((v, w), (v', w')) ↦ B v v' + B' w w'` of continuous bilinear forms `B`
on `V` and `B'` on `W` is a continuous bilinear form on `V × W`. Its underlying bilinear form is
the block-diagonal product `LinearMap.BilinForm.prod`, so the symmetry, nondegeneracy and
quadratic-form results for that product apply to it.

## Main declarations

* `ContinuousLinearMap.prodForm`: the orthogonal product of two continuous bilinear forms.
* `ContinuousLinearMap.toBilinForm_prodForm`: its bilinear form is the product
  `LinearMap.BilinForm.prod` of the two bilinear forms.
-/

public section

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup V]
  [NormedSpace 𝕜 V] [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The orthogonal product `((v, w), (v', w')) ↦ B v v' + B' w w'` of two continuous bilinear
forms. -/
def prodForm (B : V →L[𝕜] V →L[𝕜] 𝕜) (B' : W →L[𝕜] W →L[𝕜] 𝕜) :
    V × W →L[𝕜] V × W →L[𝕜] 𝕜 :=
  B.bilinearComp (fst 𝕜 V W) (fst 𝕜 V W) + B'.bilinearComp (snd 𝕜 V W) (snd 𝕜 V W)

/-- The orthogonal product pairs the components separately. -/
@[simp]
theorem prodForm_apply (B : V →L[𝕜] V →L[𝕜] 𝕜) (B' : W →L[𝕜] W →L[𝕜] 𝕜) (p q : V × W) :
    B.prodForm B' p q = B p.1 q.1 + B' p.2 q.2 :=
  (rfl)

/-- The bilinear form of an orthogonal product of continuous bilinear forms is the product of
their bilinear forms. -/
@[simp]
theorem toBilinForm_prodForm (B : V →L[𝕜] V →L[𝕜] 𝕜) (B' : W →L[𝕜] W →L[𝕜] 𝕜) :
    (B.prodForm B').toBilinForm = B.toBilinForm.prod B'.toBilinForm :=
  LinearMap.ext₂ fun p q ↦ by simp

end ContinuousLinearMap
