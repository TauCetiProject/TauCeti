/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.Prod

/-!
# Products of linear isometries

Two linear isometries `f : E →ₗᵢ[R] E'` and `g : F →ₗᵢ[R] F'` act componentwise on the products
`E × F → E' × F'`, which carry the supremum norm; this is again a linear isometry
(`LinearIsometry.prodMap`). It is the linear-isometry counterpart of `LinearMap.prodMap` and of
`LinearIsometryEquiv.prodCongr`, and as a continuous linear map it is the product
`ContinuousLinearMap.prodMap` (`LinearIsometry.toContinuousLinearMap_prodMap`).
-/

public section

namespace LinearIsometry

variable {R E F E' F' : Type*} [Semiring R]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F']
  [Module R E] [Module R F] [Module R E'] [Module R F']

/-- The componentwise product `(x, y) ↦ (f x, g y)` of two linear isometries, a linear isometry
for the supremum norms of the products. -/
def prodMap (f : E →ₗᵢ[R] E') (g : F →ₗᵢ[R] F') : E × F →ₗᵢ[R] E' × F' where
  toLinearMap := f.toLinearMap.prodMap g.toLinearMap
  norm_map' x := by simp [Prod.norm_def]

@[simp]
theorem prodMap_apply (f : E →ₗᵢ[R] E') (g : F →ₗᵢ[R] F') (x : E × F) :
    f.prodMap g x = (f x.1, g x.2) :=
  (rfl)

theorem coe_prodMap (f : E →ₗᵢ[R] E') (g : F →ₗᵢ[R] F') :
    ⇑(f.prodMap g) = Prod.map f g :=
  (rfl)

/-- As a continuous linear map, the product of two linear isometries is the product of the two
continuous linear maps. -/
@[simp]
theorem toContinuousLinearMap_prodMap (f : E →ₗᵢ[R] E') (g : F →ₗᵢ[R] F') :
    (f.prodMap g).toContinuousLinearMap = f.toContinuousLinearMap.prodMap g.toContinuousLinearMap :=
  (rfl)

end LinearIsometry
