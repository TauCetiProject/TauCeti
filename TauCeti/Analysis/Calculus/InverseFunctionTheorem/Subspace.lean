/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Local injectivity along a subspace

A map `f` whose derivative `f'` at `a` is injective on a finite-dimensional subspace `Q` takes the
value `f a` at no other point of the affine subspace `a + Q` near `a`
(`HasFDerivAt.eventually_eq_of_sub_mem_of_apply_eq`). The derivative need not be injective on the
whole space, and `f` need not be injective near `a`: this only says that the fibre of `f` through
`a` meets `a + Q` in an isolated point. It follows from Mathlib's `HasFDerivAt.eventually_ne`
applied to the restriction of `f` to `a + Q`, whose derivative is antilipschitz as an injective
linear map on a finite-dimensional space.
-/

public section

open Filter Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Local injectivity along a subspace.** If `f` has derivative `f'` at `a` and `f'` is injective
on a finite-dimensional subspace `Q`, then near `a` the only point `v` with `v - a ∈ Q` and
`f v = f a` is `a` itself. -/
theorem HasFDerivAt.eventually_eq_of_sub_mem_of_apply_eq {f : E → F} {f' : E →L[𝕜] F} {a : E}
    (hf : HasFDerivAt f f' a) {Q : Submodule 𝕜 E} [FiniteDimensional 𝕜 Q]
    (hQ : ∀ q ∈ Q, f' q = 0 → q = 0) :
    ∀ᶠ v in 𝓝 a, v - a ∈ Q → f v = f a → v = a := by
  -- Restrict `f` to the affine subspace `a + Q`, parametrized by `Q`.
  have hg : HasFDerivAt (fun q : Q ↦ f (a + q)) (f'.comp Q.subtypeL) 0 := by
    refine HasFDerivAt.comp (0 : Q) (by simpa using hf) ?_
    simpa using (Q.subtypeL.hasFDerivAt (x := (0 : Q))).const_add a
  obtain ⟨c, -, hc⟩ := LinearMap.exists_antilipschitzWith (f'.comp Q.subtypeL : Q →ₗ[𝕜] F)
    ((LinearMap.ker_eq_bot').2 fun q hq ↦ Subtype.ext (hQ q q.property hq))
  have hne := hg.eventually_ne (c := f a) ⟨c, hc⟩
  rw [eventually_nhdsWithin_iff, nhds_subtype_eq_comap, eventually_comap] at hne
  have hcont : Tendsto (fun v : E ↦ v - a) (𝓝 a) (𝓝 0) :=
    (continuous_sub_right a).tendsto' a 0 (sub_self a)
  filter_upwards [hcont.eventually hne] with v hv hvQ hfv
  by_contra hva
  exact hv ⟨v - a, hvQ⟩ rfl (fun h ↦ hva (sub_eq_zero.1 (congrArg Subtype.val h)))
    (by simpa using hfv)
