/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Idealizer
public import TauCeti.Topology.ContinuousMap.Bounded.ZeroAtInfty
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.CompactlySupported

/-!
# The multiplier algebra of `C₀(X)`

For a locally compact regular space `X`, for instance a locally compact Hausdorff space, the
multiplier algebra of `C₀(X, ℂ)` is the algebra of bounded continuous functions on `X`:
`ZeroAtInftyContinuousMap.multiplierStarAlgEquiv X : 𝓜(ℂ, C₀(X, ℂ)) ≃⋆ₐ[ℂ] (X →ᵇ ℂ)`.

* On any topological space `X`, a bounded continuous function `g` acts on `C₀(X, ℂ)` by pointwise
  multiplication on both sides, as the multiplier `BoundedContinuousFunction.toMultiplier g`; for
  `X` locally compact and regular this is the inverse isomorphism
  (`ZeroAtInftyContinuousMap.multiplierStarAlgEquiv_symm_apply`,
  `BoundedContinuousFunction.multiplierStarAlgEquiv_symm_apply_fst_apply`,
  `BoundedContinuousFunction.multiplierStarAlgEquiv_symm_apply_snd_apply`).
* The function `g` of a multiplier `m` satisfies `g x * f x = m.fst f x` and
  `f x * g x = m.snd f x` (`DoubleCentralizer.multiplierStarAlgEquiv_apply_mul_apply`,
  `DoubleCentralizer.mul_multiplierStarAlgEquiv_apply`); its value at `x` is `m.fst u x` for every
  `u` with `u x = 1` (`DoubleCentralizer.multiplierStarAlgEquiv_apply_eq_fst_apply`).
* On `C₀(X, ℂ)` the isomorphism is the inclusion `ZeroAtInftyContinuousMap.toBCF`
  (`ZeroAtInftyContinuousMap.multiplierStarAlgEquiv_coe`), and a multiplier lies in `C₀(X, ℂ)`
  exactly when its function vanishes at infinity
  (`BoundedContinuousFunction.multiplierStarAlgEquiv_symm_mem_range_coe_iff`).

As a star isomorphism of C⋆-algebras it is isometric (`StarAlgEquiv.norm_map`).

## Implementation notes

The inverse comes from the universal property of `𝓜(ℂ, A)` among ideal extensions,
`NonUnitalStarAlgHom.idealToMultiplier`, applied to the ideal `C₀(X, ℂ)` of `X →ᵇ ℂ`
(`BoundedContinuousFunction.mul_toBCF_mem_range_toBCF`).

## References

* Bruce Blackadar, *Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras*,
  II.7.3.12.
-/

public section

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction MultiplierAlgebra ZeroAtInfty

variable {X : Type*} [TopologicalSpace X]

namespace ZeroAtInftyContinuousMap

/-- The left centralizer of a multiplier of the commutative algebra `C₀(X, ℂ)` satisfies
`m.fst f * h = m.fst h * f`, evaluated at a point. -/
private theorem fst_apply_mul_apply_comm (m : 𝓜(ℂ, C₀(X, ℂ))) (f h : C₀(X, ℂ)) (x : X) :
    m.fst f x * h x = m.fst h x * f x := by
  have hfh : m.fst f * h = m.fst h * f := by
    rw [← DoubleCentralizer.fst_mul, mul_comm, DoubleCentralizer.fst_mul]
  simpa using congrArg (· x) hfh

/-- **Bounded continuous functions as multipliers.** A bounded continuous function `g` on `X` is
the multiplier of `C₀(X, ℂ)` that multiplies by `g` on both sides
(`BoundedContinuousFunction.toMultiplier_apply_fst_apply`,
`BoundedContinuousFunction.toMultiplier_apply_snd_apply`). -/
def _root_.BoundedContinuousFunction.toMultiplier : (X →ᵇ ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ)) :=
  (toBCFNonUnitalStarAlgHom ℂ).idealToMultiplier
    (by rw [coe_toBCFNonUnitalStarAlgHom]; exact toBCF_injective X ℂ)
    (by
      rw [coe_toBCFNonUnitalStarAlgHom]
      exact BoundedContinuousFunction.mul_toBCF_mem_range_toBCF)

@[simp]
theorem _root_.BoundedContinuousFunction.toMultiplier_apply_fst_apply (g : X →ᵇ ℂ) (f : C₀(X, ℂ))
    (x : X) : g.toMultiplier.fst f x = g x * f x := by
  rw [← toBCF_apply (g.toMultiplier.fst f) x, ← toBCFNonUnitalStarAlgHom_apply ℂ,
    BoundedContinuousFunction.toMultiplier, NonUnitalStarAlgHom.map_idealToMultiplier_fst,
    mul_apply, toBCFNonUnitalStarAlgHom_apply, toBCF_apply]

@[simp]
theorem _root_.BoundedContinuousFunction.toMultiplier_apply_snd_apply (g : X →ᵇ ℂ) (f : C₀(X, ℂ))
    (x : X) : g.toMultiplier.snd f x = f x * g x := by
  rw [← toBCF_apply (g.toMultiplier.snd f) x, ← toBCFNonUnitalStarAlgHom_apply ℂ,
    BoundedContinuousFunction.toMultiplier, NonUnitalStarAlgHom.map_idealToMultiplier_snd,
    mul_apply, toBCFNonUnitalStarAlgHom_apply, toBCF_apply]

/-- The multiplier of a function vanishing at infinity is that function. -/
@[simp]
theorem _root_.BoundedContinuousFunction.toMultiplier_toBCF (f : C₀(X, ℂ)) :
    f.toBCF.toMultiplier = f := by
  rw [BoundedContinuousFunction.toMultiplier, ← toBCFNonUnitalStarAlgHom_apply ℂ,
    NonUnitalStarAlgHom.idealToMultiplier_apply_map]

variable [LocallyCompactSpace X] [RegularSpace X]

private theorem toMultiplier_injective :
    Function.Injective (BoundedContinuousFunction.toMultiplier : (X →ᵇ ℂ) → 𝓜(ℂ, C₀(X, ℂ))) := by
  rw [BoundedContinuousFunction.toMultiplier, NonUnitalStarAlgHom.idealToMultiplier_injective_iff]
  intro g hg
  ext x
  obtain ⟨u, hu, -⟩ := exists_eventually_eq_one_norm_le_one (R := ℂ) x
  simpa [hu.self_of_nhds] using congrArg (· x) (hg u)

private theorem toMultiplier_bijective :
    Function.Bijective (BoundedContinuousFunction.toMultiplier : (X →ᵇ ℂ) → 𝓜(ℂ, C₀(X, ℂ))) := by
  refine ⟨toMultiplier_injective, fun m => ?_⟩
  choose u hu hu1 using exists_eventually_eq_one_norm_le_one (R := ℂ) (X := X)
  -- the value at `y` may be computed with any function equal to `1` at `y`
  have hval (y : X) {v : C₀(X, ℂ)} (hv : v y = 1) : m.fst (u y) y = m.fst v y := by
    simpa [hv, (hu y).self_of_nhds] using fst_apply_mul_apply_comm m (u y) v y
  have hcont : Continuous fun y => m.fst (u y) y :=
    continuous_iff_continuousAt.2 fun x => (m.fst (u x)).continuous.continuousAt.congr <|
      (hu x).mono fun y hy => (hval y hy).symm
  have hbound (y : X) : ‖m.fst (u y) y‖ ≤ ‖m‖ :=
    calc ‖m.fst (u y) y‖ ≤ ‖m.fst (u y)‖ := norm_coe_le_norm _ y
      _ ≤ ‖m.fst‖ * ‖u y‖ := (m.fst).le_opNorm (u y)
      _ ≤ ‖m‖ * 1 := mul_le_mul (DoubleCentralizer.norm_fst m).le (hu1 y) (norm_nonneg _)
        (norm_nonneg _)
      _ = ‖m‖ := mul_one _
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont ‖m‖ hbound, ?_⟩
  rw [eq_comm, BoundedContinuousFunction.toMultiplier, NonUnitalStarAlgHom.eq_idealToMultiplier_iff]
  intro f
  ext x
  simpa [(hu x).self_of_nhds] using fst_apply_mul_apply_comm m f (u x) x

variable (X) in
/-- **The multiplier algebra of `C₀(X)`.** On a locally compact regular space `X`, the multiplier
algebra of `C₀(X, ℂ)` is star-isomorphic to the algebra of bounded continuous functions on `X`;
a bounded continuous function acts by pointwise multiplication. -/
def multiplierStarAlgEquiv : 𝓜(ℂ, C₀(X, ℂ)) ≃⋆ₐ[ℂ] (X →ᵇ ℂ) :=
  (StarAlgEquiv.ofBijective BoundedContinuousFunction.toMultiplier toMultiplier_bijective).symm

/-- The inverse isomorphism sends a bounded continuous function to its multiplier. -/
theorem multiplierStarAlgEquiv_symm_apply (g : X →ᵇ ℂ) :
    (multiplierStarAlgEquiv X).symm g = g.toMultiplier := by
  rw [multiplierStarAlgEquiv, StarAlgEquiv.symm_symm, StarAlgEquiv.ofBijective_apply]

/-- The bounded continuous function of the multiplier of `g` is `g`. -/
@[simp]
theorem multiplierStarAlgEquiv_toMultiplier (g : X →ᵇ ℂ) :
    multiplierStarAlgEquiv X g.toMultiplier = g := by
  rw [← multiplierStarAlgEquiv_symm_apply, StarAlgEquiv.apply_symm_apply]

/-- The multiplier of a function vanishing at infinity is that function. -/
@[simp]
theorem multiplierStarAlgEquiv_symm_toBCF (f : C₀(X, ℂ)) :
    (multiplierStarAlgEquiv X).symm f.toBCF = f := by
  rw [multiplierStarAlgEquiv_symm_apply, BoundedContinuousFunction.toMultiplier_toBCF]

/-- On `C₀(X, ℂ)` the isomorphism is the inclusion into the bounded continuous functions. -/
@[simp]
theorem multiplierStarAlgEquiv_coe (f : C₀(X, ℂ)) :
    multiplierStarAlgEquiv X (f : 𝓜(ℂ, C₀(X, ℂ))) = f.toBCF :=
  ((StarAlgEquiv.symm_apply_eq _).1 (multiplierStarAlgEquiv_symm_toBCF f)).symm

end ZeroAtInftyContinuousMap

namespace BoundedContinuousFunction

open ZeroAtInftyContinuousMap

variable [LocallyCompactSpace X] [RegularSpace X]

/-- The multiplier of a bounded continuous function `g` multiplies on the left by `g`. -/
@[simp]
theorem multiplierStarAlgEquiv_symm_apply_fst_apply (g : X →ᵇ ℂ) (f : C₀(X, ℂ)) (x : X) :
    ((multiplierStarAlgEquiv X).symm g).fst f x = g x * f x := by
  rw [multiplierStarAlgEquiv_symm_apply, toMultiplier_apply_fst_apply]

/-- The multiplier of a bounded continuous function `g` multiplies on the right by `g`. -/
@[simp]
theorem multiplierStarAlgEquiv_symm_apply_snd_apply (g : X →ᵇ ℂ) (f : C₀(X, ℂ)) (x : X) :
    ((multiplierStarAlgEquiv X).symm g).snd f x = f x * g x := by
  rw [multiplierStarAlgEquiv_symm_apply, toMultiplier_apply_snd_apply]

/-- **Multipliers in `C₀(X)`.** The multiplier of a bounded continuous function `g` lies in
`C₀(X, ℂ)` exactly when `g` vanishes at infinity. -/
theorem multiplierStarAlgEquiv_symm_mem_range_coe_iff (g : X →ᵇ ℂ) :
    (multiplierStarAlgEquiv X).symm g ∈ Set.range (DoubleCentralizer.coe ℂ) ↔
      Tendsto g (cocompact X) (𝓝 0) := by
  rw [← mem_range_toBCF_iff]
  refine ⟨fun ⟨f, hf⟩ => ⟨f, ?_⟩, fun ⟨f, hf⟩ => ⟨f, ?_⟩⟩
  · rw [← multiplierStarAlgEquiv_coe, hf, StarAlgEquiv.apply_symm_apply]
  · rw [← hf, multiplierStarAlgEquiv_symm_toBCF]

end BoundedContinuousFunction

namespace DoubleCentralizer

open ZeroAtInftyContinuousMap

variable [LocallyCompactSpace X] [RegularSpace X]

/-- **The function of a multiplier.** The product of the bounded continuous function of a
multiplier `m` with `f : C₀(X, ℂ)` is `m.fst f`. -/
theorem multiplierStarAlgEquiv_apply_mul_apply (m : 𝓜(ℂ, C₀(X, ℂ))) (f : C₀(X, ℂ)) (x : X) :
    multiplierStarAlgEquiv X m x * f x = m.fst f x := by
  conv_rhs => rw [← (multiplierStarAlgEquiv X).symm_apply_apply m]
  rw [BoundedContinuousFunction.multiplierStarAlgEquiv_symm_apply_fst_apply]

/-- The product of `f : C₀(X, ℂ)` with the bounded continuous function of a multiplier `m` is
`m.snd f`. -/
theorem mul_multiplierStarAlgEquiv_apply (m : 𝓜(ℂ, C₀(X, ℂ))) (f : C₀(X, ℂ)) (x : X) :
    f x * multiplierStarAlgEquiv X m x = m.snd f x := by
  conv_rhs => rw [← (multiplierStarAlgEquiv X).symm_apply_apply m]
  rw [BoundedContinuousFunction.multiplierStarAlgEquiv_symm_apply_snd_apply]

/-- The function of a multiplier `m` takes at `x` the value `m.fst u x`, for every `u` with
`u x = 1`. -/
theorem multiplierStarAlgEquiv_apply_eq_fst_apply (m : 𝓜(ℂ, C₀(X, ℂ))) {u : C₀(X, ℂ)} {x : X}
    (hu : u x = 1) : multiplierStarAlgEquiv X m x = m.fst u x := by
  rw [← multiplierStarAlgEquiv_apply_mul_apply, hu, mul_one]

end DoubleCentralizer
