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

* A bounded continuous function `g` acts on `C₀(X, ℂ)` by pointwise multiplication on both sides
  (`multiplierStarAlgEquiv_symm_apply_fst_apply`, `multiplierStarAlgEquiv_symm_apply_snd_apply`).
* The function `g` of a multiplier `m` satisfies `g x * f x = m.fst f x` and
  `f x * g x = m.snd f x` (`multiplierStarAlgEquiv_apply_mul_apply`,
  `mul_multiplierStarAlgEquiv_apply`); its value at `x` is `m.fst u x` for every `u` with
  `u x = 1` (`multiplierStarAlgEquiv_apply_eq_fst_apply`).
* On `C₀(X, ℂ)` the isomorphism is the inclusion `ZeroAtInftyContinuousMap.toBCF`
  (`multiplierStarAlgEquiv_coe`), and a multiplier lies in `C₀(X, ℂ)` exactly when its function
  vanishes at infinity (`multiplierStarAlgEquiv_symm_mem_range_coe_iff`).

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

namespace ZeroAtInftyContinuousMap

variable {X : Type*} [TopologicalSpace X]

/-- The left centralizer of a multiplier of the commutative algebra `C₀(X, ℂ)` satisfies
`m.fst f * h = m.fst h * f`, evaluated at a point. -/
private theorem fst_apply_mul_apply_comm (m : 𝓜(ℂ, C₀(X, ℂ))) (f h : C₀(X, ℂ)) (x : X) :
    m.fst f x * h x = m.fst h x * f x := by
  have hfh : m.fst f * h = m.fst h * f := by
    rw [← DoubleCentralizer.fst_mul, mul_comm, DoubleCentralizer.fst_mul]
  simpa using congrArg (· x) hfh

/-- `C₀(X, ℂ)` is an ideal of `X →ᵇ ℂ`, stated for the bundled inclusion. -/
private theorem mul_mem_range (g : X →ᵇ ℂ) (f : C₀(X, ℂ)) :
    g * toBCFNonUnitalStarAlgHom ℂ f ∈ Set.range (toBCFNonUnitalStarAlgHom ℂ) := by
  rw [coe_toBCFNonUnitalStarAlgHom]
  exact g.mul_toBCF_mem_range_toBCF f

/-- Bounded continuous functions act on `C₀(X, ℂ)` by multiplication, through the universal
property of the multiplier algebra among ideal extensions. -/
private def bcfToMultiplier : (X →ᵇ ℂ) →⋆ₙₐ[ℂ] 𝓜(ℂ, C₀(X, ℂ)) :=
  (toBCFNonUnitalStarAlgHom ℂ).idealToMultiplier (toBCFNonUnitalStarAlgHom_injective ℂ)
    mul_mem_range

private theorem bcfToMultiplier_fst_apply (g : X →ᵇ ℂ) (f : C₀(X, ℂ)) (x : X) :
    (bcfToMultiplier g).fst f x = g x * f x := by
  have h := congrArg (· x) ((toBCFNonUnitalStarAlgHom ℂ).map_idealToMultiplier_fst
    (toBCFNonUnitalStarAlgHom_injective ℂ) mul_mem_range g f)
  simp only [coe_toBCFNonUnitalStarAlgHom, toBCF_apply, mul_apply] at h
  rw [bcfToMultiplier]
  exact h

private theorem eq_bcfToMultiplier_iff {m : 𝓜(ℂ, C₀(X, ℂ))} {g : X →ᵇ ℂ} :
    m = bcfToMultiplier g ↔ ∀ (f : C₀(X, ℂ)) (x : X), m.fst f x = g x * f x := by
  refine ⟨fun h f x => h ▸ bcfToMultiplier_fst_apply g f x, fun h => ?_⟩
  rw [bcfToMultiplier, NonUnitalStarAlgHom.eq_idealToMultiplier_iff]
  intro f
  ext x
  simpa using h f x

variable [LocallyCompactSpace X] [RegularSpace X]

/-- Every point carries a function vanishing at infinity that equals `1` near it and has norm at
most `1`. -/
private theorem exists_eventually_eq_one (x : X) :
    ∃ u : C₀(X, ℂ), (∀ᶠ y in 𝓝 x, u y = 1) ∧ ‖u‖ ≤ 1 := by
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨u, hu, hu1⟩ := exists_eqOn_one_norm_le_one (R := ℂ) hK
  exact ⟨u, eventually_of_mem hKx hu, hu1⟩

private theorem bcfToMultiplier_injective :
    Function.Injective (bcfToMultiplier : (X →ᵇ ℂ) → 𝓜(ℂ, C₀(X, ℂ))) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
  ext x
  obtain ⟨u, hu, -⟩ := exists_eventually_eq_one x
  have h := (eq_bcfToMultiplier_iff.1 hg.symm) u x
  simpa [hu.self_of_nhds] using h.symm

private theorem bcfToMultiplier_surjective :
    Function.Surjective (bcfToMultiplier : (X →ᵇ ℂ) → 𝓜(ℂ, C₀(X, ℂ))) := by
  intro m
  choose u hu hu1 using exists_eventually_eq_one (X := X)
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
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont ‖m‖ hbound,
    (eq_bcfToMultiplier_iff.2 fun f x => ?_).symm⟩
  simpa [(hu x).self_of_nhds] using fst_apply_mul_apply_comm m f (u x) x

variable (X) in
/-- **The multiplier algebra of `C₀(X)`.** On a locally compact regular space `X`, the multiplier
algebra of `C₀(X, ℂ)` is star-isomorphic to the algebra of bounded continuous functions on `X`;
a bounded continuous function acts by pointwise multiplication. -/
def multiplierStarAlgEquiv : 𝓜(ℂ, C₀(X, ℂ)) ≃⋆ₐ[ℂ] (X →ᵇ ℂ) :=
  (StarAlgEquiv.ofBijective bcfToMultiplier
    ⟨bcfToMultiplier_injective, bcfToMultiplier_surjective⟩).symm

/-- The multiplier of a bounded continuous function `g` multiplies on the left by `g`. -/
@[simp]
theorem multiplierStarAlgEquiv_symm_apply_fst_apply (g : X →ᵇ ℂ) (f : C₀(X, ℂ)) (x : X) :
    ((multiplierStarAlgEquiv X).symm g).fst f x = g x * f x :=
  bcfToMultiplier_fst_apply g f x

/-- The multiplier of a bounded continuous function `g` multiplies on the right by `g`. -/
@[simp]
theorem multiplierStarAlgEquiv_symm_apply_snd_apply (g : X →ᵇ ℂ) (f : C₀(X, ℂ)) (x : X) :
    ((multiplierStarAlgEquiv X).symm g).snd f x = f x * g x := by
  obtain ⟨u, hu, -⟩ := exists_eventually_eq_one x
  have h := congrArg (· x) (((multiplierStarAlgEquiv X).symm g).central f u)
  simp only [mul_apply, multiplierStarAlgEquiv_symm_apply_fst_apply,
    hu.self_of_nhds, mul_one] at h
  rw [h, mul_comm]

/-- **The function of a multiplier.** The product of the bounded continuous function of a
multiplier `m` with `f : C₀(X, ℂ)` is `m.fst f`. -/
theorem multiplierStarAlgEquiv_apply_mul_apply (m : 𝓜(ℂ, C₀(X, ℂ))) (f : C₀(X, ℂ)) (x : X) :
    multiplierStarAlgEquiv X m x * f x = m.fst f x := by
  conv_rhs => rw [← (multiplierStarAlgEquiv X).symm_apply_apply m]
  rw [multiplierStarAlgEquiv_symm_apply_fst_apply]

/-- The product of `f : C₀(X, ℂ)` with the bounded continuous function of a multiplier `m` is
`m.snd f`. -/
theorem mul_multiplierStarAlgEquiv_apply (m : 𝓜(ℂ, C₀(X, ℂ))) (f : C₀(X, ℂ)) (x : X) :
    f x * multiplierStarAlgEquiv X m x = m.snd f x := by
  conv_rhs => rw [← (multiplierStarAlgEquiv X).symm_apply_apply m]
  rw [multiplierStarAlgEquiv_symm_apply_snd_apply]

/-- The function of a multiplier `m` takes at `x` the value `m.fst u x`, for every `u` with
`u x = 1`. -/
theorem multiplierStarAlgEquiv_apply_eq_fst_apply (m : 𝓜(ℂ, C₀(X, ℂ))) {u : C₀(X, ℂ)} {x : X}
    (hu : u x = 1) : multiplierStarAlgEquiv X m x = m.fst u x := by
  rw [← multiplierStarAlgEquiv_apply_mul_apply, hu, mul_one]

/-- On `C₀(X, ℂ)` the isomorphism is the inclusion into the bounded continuous functions. -/
@[simp]
theorem multiplierStarAlgEquiv_coe (f : C₀(X, ℂ)) :
    multiplierStarAlgEquiv X (f : 𝓜(ℂ, C₀(X, ℂ))) = f.toBCF := by
  rw [← StarAlgEquiv.eq_symm_apply]
  refine DoubleCentralizer.ext_fst fun h => ?_
  ext x
  simp [DoubleCentralizer.coe_fst]

/-- The multiplier of a function vanishing at infinity is that function. -/
@[simp]
theorem multiplierStarAlgEquiv_symm_toBCF (f : C₀(X, ℂ)) :
    (multiplierStarAlgEquiv X).symm f.toBCF = f := by
  rw [StarAlgEquiv.symm_apply_eq, multiplierStarAlgEquiv_coe]

/-- **Multipliers in `C₀(X)`.** The multiplier of a bounded continuous function `g` lies in
`C₀(X, ℂ)` exactly when `g` vanishes at infinity. -/
theorem multiplierStarAlgEquiv_symm_mem_range_coe_iff (g : X →ᵇ ℂ) :
    (multiplierStarAlgEquiv X).symm g ∈ Set.range (DoubleCentralizer.coe ℂ) ↔
      Tendsto g (cocompact X) (𝓝 0) := by
  rw [← BoundedContinuousFunction.mem_range_toBCF_iff]
  refine ⟨fun ⟨f, hf⟩ => ⟨f, ?_⟩, fun ⟨f, hf⟩ => ⟨f, ?_⟩⟩
  · rw [← multiplierStarAlgEquiv_coe, hf, StarAlgEquiv.apply_symm_apply]
  · rw [← hf, multiplierStarAlgEquiv_symm_toBCF]

end ZeroAtInftyContinuousMap
