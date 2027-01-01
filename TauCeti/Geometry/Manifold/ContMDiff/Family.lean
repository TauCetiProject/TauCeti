/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Families of maps with parameters in a manifold

A map on a product `(N × N') × M` of manifolds is a family of maps on `N' × M` with parameters in
`N`. This file records two ways to change the parameters of a `C^n` family.

* A family which is `C^n` at the points of an open set `O ⊆ N` of parameters is a `C^n` family over
  the manifold `O`. So statements about families parametrized by a manifold apply to families which
  are only regular over an open set of parameters.
* A `C^n` map on `N' × M` is a constant `C^n` family for any manifold `N` of parameters. So
  statements about families contain those about one map.

Fixing the parameter of a family is `ContMDiffAt.contMDiffAt_prod_prod_slice_right`.

## Main results

* `ContMDiffAt.contMDiffAt_prod_prod_opens`: restricting the first factor of `(N × N') × M` to an
  open subset preserves joint regularity.
* `ContMDiffAt.contMDiffAt_prod_prod_const`: a `C^n` map is `C^n` as a constant family.
-/

public section

open TopologicalSpace
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E₁ H₁ N : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} [TopologicalSpace N] [ChartedSpace H₁ N]
  {E₂ H₂ N' : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners 𝕜 E₂ H₂} [TopologicalSpace N'] [ChartedSpace H₂ N']
  {E₃ H₃ M : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃] [TopologicalSpace H₃]
  {I₃ : ModelWithCorners 𝕜 E₃ H₃} [TopologicalSpace M] [ChartedSpace H₃ M]
  {E₄ H₄ X : Type*} [NormedAddCommGroup E₄] [NormedSpace 𝕜 E₄] [TopologicalSpace H₄]
  {I₄ : ModelWithCorners 𝕜 E₄ H₄} [TopologicalSpace X] [ChartedSpace H₄ X] {n : WithTop ℕ∞}

/-- If a map `f` from a product `(N × N') × M` of manifolds is `C^n` at `((p, z), x)`, for a point
`p` of an open set `O ⊆ N`, then its restriction to `(O × N') × M` is `C^n` at this point. -/
theorem ContMDiffAt.contMDiffAt_prod_prod_opens {f : (N × N') × M → X} {O : Opens N} {p : O}
    {z : N'} {x : M} (hf : ContMDiffAt ((I₁.prod I₂).prod I₃) I₄ n f ((↑p, z), x)) :
    ContMDiffAt ((I₁.prod I₂).prod I₃) I₄ n
      (fun r : (O × N') × M ↦ f ((↑r.1.1, r.1.2), r.2)) ((p, z), x) :=
  hf.comp ((p, z), x) (((contMDiff_subtypeVal.comp (contMDiff_fst.comp contMDiff_fst)).prodMk
    (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd).contMDiffAt

/-- If a map `(z, x) ↦ f z x` on a product `N' × M` of manifolds is `C^n` at `(z, x)`, then the
constant family `((p, z), x) ↦ f z x` on `(N × N') × M` is `C^n` at `((p, z), x)` for every
parameter `p`. -/
theorem ContMDiffAt.contMDiffAt_prod_prod_const {f : N' → M → X} {p : N} {z : N'} {x : M}
    (hf : ContMDiffAt (I₂.prod I₃) I₄ n (Function.uncurry f) (z, x)) :
    ContMDiffAt ((I₁.prod I₂).prod I₃) I₄ n
      (fun r : (N × N') × M ↦ f r.1.2 r.2) ((p, z), x) :=
  hf.comp ((p, z), x) (contMDiff_fst.snd.prodMk contMDiff_snd).contMDiffAt
