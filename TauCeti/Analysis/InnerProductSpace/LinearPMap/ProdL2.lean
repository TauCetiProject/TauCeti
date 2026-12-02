/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Normed.Operator.LinearPMap.ProdLp

/-!
# The adjoint of `x ↦ (f x, g x)` into a Hilbert direct sum

For densely defined partial linear maps `f : E →ₗ.[𝕜] E'` and `g : E →ₗ.[𝕜] F'` between inner
product spaces, let `T = f.withLpProd 2 g` be the partial linear map `x ↦ (f x, g x)` into the
Hilbert direct sum `WithLp 2 (E' × F')`, on `dom f ∩ dom g`. Pairing with `T` splits into the two
components, `⟪(a, b), T x⟫ = ⟪a, f x⟫ + ⟪b, g x⟫`. Hence `dom f† × dom g†` lies in the domain of
`T†`, and when `dom f ∩ dom g` is dense, `T†` acts there by `(a, b) ↦ f† a + g† b`.

The domain of `T†` can be strictly larger than `dom f† × dom g†`. For the operator
`u ↦ (d₀† u, d₁ u)` of a Hilbert complex the two agree, which is how the Laplacian of a Hilbert
complex is shown to be self-adjoint.

## Main results

* `LinearPMap.inner_toLp_withLpProd_apply`: `⟪(a, b), T x⟫ = ⟪a, f x⟫ + ⟪b, g x⟫`.
* `LinearPMap.toLp_mem_adjoint_withLpProd_domain`: `dom f† × dom g†` lies in `dom T†`.
* `LinearPMap.adjoint_withLpProd_apply_toLp`: on `dom f† × dom g†`, `T† (a, b) = f† a + g† b`.
-/

public section

open scoped LinearPMap

namespace LinearPMap

variable {𝕜 E E' F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']
  {f : E →ₗ.[𝕜] E'} {g : E →ₗ.[𝕜] F'}

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- Pairing with `x ↦ (f x, g x)` in the Hilbert direct sum splits into the two components:
`⟪(a, b), (f x, g x)⟫ = ⟪a, f x⟫ + ⟪b, g x⟫`. -/
theorem inner_toLp_withLpProd_apply (a : E') (b : F') (x : (f.withLpProd 2 g).domain) :
    ⟪WithLp.toLp 2 (a, b), f.withLpProd 2 g x⟫ =
      ⟪a, f ⟨x, withLpProd_domain_le_left x.property⟩⟫ +
        ⟪b, g ⟨x, withLpProd_domain_le_right x.property⟩⟫ := by
  rw [WithLp.prod_inner_apply, withLpProd_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]

variable [CompleteSpace E]

/-- For densely defined `f` and `g`, the pairs `(a, b)` with `a ∈ dom f†` and `b ∈ dom g†` lie in
the domain of the adjoint of `x ↦ (f x, g x)`. -/
theorem toLp_mem_adjoint_withLpProd_domain (hf : Dense (f.domain : Set E))
    (hg : Dense (g.domain : Set E)) {a : E'} {b : F'} (ha : a ∈ f†.domain) (hb : b ∈ g†.domain) :
    WithLp.toLp 2 (a, b) ∈ (f.withLpProd 2 g)†.domain := by
  refine mem_adjoint_domain_of_exists _ ⟨f† ⟨a, ha⟩ + g† ⟨b, hb⟩, fun x ↦ ?_⟩
  rw [inner_add_left, inner_toLp_withLpProd_apply]
  exact congrArg₂ (· + ·)
    (adjoint_isFormalAdjoint hf ⟨a, ha⟩ ⟨x, withLpProd_domain_le_left x.property⟩)
    (adjoint_isFormalAdjoint hg ⟨b, hb⟩ ⟨x, withLpProd_domain_le_right x.property⟩)

/-- When `dom f ∩ dom g` is dense, the adjoint of `x ↦ (f x, g x)` acts on `dom f† × dom g†` by
`(a, b) ↦ f† a + g† b`. -/
theorem adjoint_withLpProd_apply_toLp (hfg : Dense ((f.withLpProd 2 g).domain : Set E))
    {a : E'} {b : F'} (ha : a ∈ f†.domain) (hb : b ∈ g†.domain) :
    (f.withLpProd 2 g)† ⟨WithLp.toLp 2 (a, b), toLp_mem_adjoint_withLpProd_domain
        (hfg.mono withLpProd_domain_le_left) (hfg.mono withLpProd_domain_le_right) ha hb⟩ =
      f† ⟨a, ha⟩ + g† ⟨b, hb⟩ := by
  refine adjoint_apply_eq hfg _ fun x ↦ ?_
  rw [inner_add_left, inner_toLp_withLpProd_apply]
  exact congrArg₂ (· + ·)
    (adjoint_isFormalAdjoint (hfg.mono withLpProd_domain_le_left) ⟨a, ha⟩
      ⟨x, withLpProd_domain_le_left x.property⟩)
    (adjoint_isFormalAdjoint (hfg.mono withLpProd_domain_le_right) ⟨b, hb⟩
      ⟨x, withLpProd_domain_le_right x.property⟩)

end LinearPMap
