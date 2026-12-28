/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SmulLeft
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Postcomp

/-!
# Restriction of distributions to open subsets

A test function on an open set `Ω' ⊆ Ω`, extended by zero, is a test function on `Ω`
(`TestFunction.monoCLM`). Transposing, a distribution `T` on `Ω` restricts to the distribution
`T|_{Ω'} : φ ↦ T φ` on `Ω'`. This file packages the restriction as a continuous linear map
`Distribution.restrictCLM`, which, like `TestFunction.monoCLM`, is zero when `Ω'` is not contained
in `Ω`. Restriction is what makes distributions a sheaf on open sets; the gluing half of the sheaf
property is `Distribution.existsUnique_gluing`.

## Main declarations

* `Distribution.restrictCLM`: the restriction `T|_{Ω'}`, with `Distribution.restrictCLM_apply`.
* `Distribution.restrictCLM_self`, `Distribution.restrictCLM_restrictCLM`: restriction to `Ω`
  itself is the identity, and restrictions compose.
* `Distribution.restrictCLM_smul`: restriction commutes with scalars acting on the values, such
  as complex scalars on complex-valued distributions.
* `Distribution.restrictCLM_smulLeftCLM`, `Distribution.restrictCLM_smulLeftCLMOfContDiffOn`,
  `Distribution.mapCLM_restrictCLM`: restriction commutes with multiplication by smooth functions,
  also by functions smooth on `Ω` only, and with continuous linear maps of the values.
* `Distribution.restrictCLM_cutoffCLM_of_eqOn_one`: the distribution `φ ↦ T (g φ)` agrees with
  `T` on an open set where `g = 1`.
* `Distribution.complexPairing_restrictCLM`: the pairing of `T|_{Ω'}` with a complex test function.
* `Distribution.exists_opens_le_mem_restrictCLM_eq_zero_of_notMem_dsupport`: a distribution
  restricts to zero on a neighbourhood of each point outside its support.
* `Distribution.restrictCLM_eq_restrictCLM_iff_disjoint_dsupport`: two distributions agree on
  an open set if and only if the support of their difference does not meet it.
* `Distribution.restrictCLM_eq_restrictCLM_iff_dsupport_sub_subset`: two distributions agree away
  from a closed set `A` if and only if their difference is supported in `A`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §2.2.
-/

public section

noncomputable section

open Complex Set TopologicalSpace
open scoped Distributions

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω Ω' Ω'' : Opens E} {n : ℕ∞}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]

/-- The **restriction** `T|_{Ω'}` of a distribution `T` on `Ω` to an open set `Ω'`, defined by
`T|_{Ω'} φ = T φ` for test functions `φ` on `Ω'` extended by zero. It is zero unless `Ω' ≤ Ω`. -/
def restrictCLM : 𝓓'^{n}(Ω, F) →L[ℝ] 𝓓'^{n}(Ω', F) :=
  (TestFunction.monoCLM ℝ : 𝓓^{n}(Ω', ℝ) →L[ℝ] 𝓓^{n}(Ω, ℝ)).precompCompactConvergenceCLM F

@[simp]
theorem restrictCLM_apply (T : 𝓓'^{n}(Ω, F)) (φ : 𝓓^{n}(Ω', ℝ)) :
    restrictCLM T φ = T (TestFunction.monoCLM ℝ φ) :=
  (rfl)

/-- Restricting a distribution on `Ω` to `Ω` itself does nothing. -/
@[simp]
theorem restrictCLM_self (T : 𝓓'^{n}(Ω, F)) : (restrictCLM T : 𝓓'^{n}(Ω, F)) = T := by
  ext φ
  rw [restrictCLM_apply]
  congr 1
  ext x
  simp

/-- Restricting from `Ω` to `Ω'` and then to `Ω'' ≤ Ω'` is restricting from `Ω` to `Ω''`. -/
theorem restrictCLM_restrictCLM (h₁ : Ω'' ≤ Ω') (h₂ : Ω' ≤ Ω) (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (restrictCLM T : 𝓓'^{n}(Ω', F)) : 𝓓'^{n}(Ω'', F)) = restrictCLM T := by
  ext φ
  simp only [restrictCLM_apply]
  congr 1
  ext x
  simp [h₁, h₂, h₁.trans h₂]

/-- Restriction commutes with multiplication by scalars acting on the values. -/
@[simp]
theorem restrictCLM_smul {𝕜 : Type*} [Monoid 𝕜] [DistribMulAction 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    [ContinuousConstSMul 𝕜 F] (c : 𝕜) (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (c • T) : 𝓓'^{n}(Ω', F)) = c • restrictCLM T := by
  ext φ
  simp

/-- Restriction commutes with multiplication by a smooth function. -/
@[simp]
theorem restrictCLM_smulLeftCLM (g : E → ℝ) (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (smulLeftCLM Ω F n g T) : 𝓓'^{n}(Ω', F)) =
      smulLeftCLM Ω' F n g (restrictCLM T) := by
  ext φ
  simp

/-- Restriction to `Ω' ≤ Ω` commutes with multiplication by a function `C^n` on `Ω`. -/
@[simp]
theorem restrictCLM_smulLeftCLMOfContDiffOn {g : E → ℝ}
    (hg : ContDiffOn ℝ n g Ω) (h : Ω' ≤ Ω) (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (smulLeftCLMOfContDiffOn hg T) : 𝓓'^{n}(Ω', F)) =
      smulLeftCLMOfContDiffOn (hg.mono h) (restrictCLM T) := by
  ext φ
  simp [h]

/-- If `g` is one on an open set `V ≤ Ω'`, the distribution `φ ↦ T (g φ)` on `Ω'`
(`Distribution.cutoffCLM`) restricts to `V` as `T` does. For a test function `g` on `Ω` and
`Ω' = ⊤`: the extension by zero of `g T` agrees with `T` on every open set where `g = 1`. -/
theorem restrictCLM_cutoffCLM_of_eqOn_one {V : Opens E} {g : E → ℝ} (hg : ContDiff ℝ n g)
    (hgΩ : tsupport g ∩ Ω' ⊆ Ω) (hgV : EqOn g 1 V) (hVΩ' : V ≤ Ω') (T : 𝓓'^{n}(Ω, F)) :
    (restrictCLM (cutoffCLM hg hgΩ T) : 𝓓'^{n}(V, F)) = restrictCLM T := by
  -- `V` lies in the support of `g`, hence in `Ω`.
  have hVΩ : V ≤ Ω := fun x hx ↦
    hgΩ ⟨subset_tsupport g (by simp [hgV hx]), hVΩ' hx⟩
  ext φ
  simp only [restrictCLM_apply, cutoffCLM_apply]
  congr 1
  ext x
  by_cases hx : x ∈ V
  · simp [hVΩ, hVΩ', hgV hx]
  · simp [hVΩ, hVΩ', image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]

/-- Restriction commutes with applying a continuous linear map to the values. -/
@[simp]
theorem mapCLM_restrictCLM {F' : Type*} [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']
    [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F'] (A : F →L[ℝ] F') (T : 𝓓'^{n}(Ω, F)) :
    mapCLM A (restrictCLM T : 𝓓'^{n}(Ω', F)) = restrictCLM (mapCLM A T) := by
  ext φ
  simp

/-- The complex-linear extension of `T|_{Ω'}` pairs it with a complex test function `ψ` on `Ω'`
as `T` with the extension of `ψ` by zero. -/
@[simp]
theorem complexPairing_restrictCLM (T : 𝓓'^{n}(Ω, ℂ)) (ψ : 𝓓^{n}(Ω', ℂ)) :
    (restrictCLM T).complexPairing ψ = T.complexPairing (TestFunction.monoCLM ℝ ψ) := by
  simp [complexPairing_apply, TestFunction.postcompCLM_monoCLM]

/-- A distribution restricts to zero on an open neighbourhood `Ω' ≤ Ω` of each point of `Ω`
outside its support. -/
theorem exists_opens_le_mem_restrictCLM_eq_zero_of_notMem_dsupport {T : 𝓓'^{n}(Ω, F)} {x : E}
    (hx : x ∈ Ω) (hxT : x ∉ dsupport T) :
    ∃ Ω' ≤ Ω, x ∈ Ω' ∧ (restrictCLM T : 𝓓'^{n}(Ω', F)) = 0 := by
  obtain ⟨U, hTU, hU, hxU⟩ := (notMem_dsupport_iff x).1 hxT
  refine ⟨⟨U, hU⟩ ⊓ Ω, inf_le_right, ⟨hxU, hx⟩, ?_⟩
  ext φ
  rw [restrictCLM_apply, zero_apply]
  refine hTU _ ?_
  rw [TestFunction.coe_monoCLM_of_le le_rfl inf_le_right]
  exact φ.tsupport_subset.trans inf_le_left

/-- Two distributions on `Ω` agree on an open subset `Ω'` if and only if the support of their
difference does not meet `Ω'`. -/
theorem restrictCLM_eq_restrictCLM_iff_disjoint_dsupport {S T : 𝓓'^{n}(Ω, F)} (hΩ' : Ω' ≤ Ω) :
    (restrictCLM S : 𝓓'^{n}(Ω', F)) = restrictCLM T ↔ Disjoint (Ω' : Set E) (dsupport (S - T)) := by
  have hcomp : (restrictCLM S : 𝓓'^{n}(Ω', F)) = restrictCLM T ↔
      (S - T) ∘L (TestFunction.monoCLM ℝ : 𝓓^{n}(Ω', ℝ) →L[ℝ] 𝓓^{n}(Ω, ℝ)) = 0 := by
    rw [← sub_eq_zero, ← map_sub]
    -- A distribution is a `→L_c` map, a `def` synonym of `→L`, so `(S - T) ∘L monoCLM` only
    -- typechecks by unfolding that synonym. Rewriting with `ContinuousLinearMap.comp_apply`
    -- therefore fails (its target is not type-correct at reducible transparency), and the
    -- composite is evaluated by `change`.
    constructor
    · intro h
      refine ContinuousLinearMap.ext fun φ ↦ ?_
      change (S - T) (TestFunction.monoCLM ℝ φ) = 0
      simpa using DFunLike.congr_fun h φ
    · intro h
      ext φ
      have hφ : (S - T) (TestFunction.monoCLM ℝ φ) = 0 := DFunLike.congr_fun h φ
      simpa using hφ
  rw [hcomp]
  exact ⟨fun h ↦ disjoint_left.2 fun x hx ↦ notMem_dsupport_of_comp_monoCLM_eq_zero hΩ' h hx,
    comp_monoCLM_eq_zero_of_disjoint hΩ'⟩

/-- **The ambiguity of an extension across a closed set.** Two distributions on `Ω` agree away from
a closed set `A` if and only if their difference is supported in `A`. -/
theorem restrictCLM_eq_restrictCLM_iff_dsupport_sub_subset {S T : 𝓓'^{n}(Ω, F)} {A : Set E}
    (hA : IsClosed A) (hΩ' : (Ω' : Set E) = (Ω : Set E) \ A) :
    (restrictCLM S : 𝓓'^{n}(Ω', F)) = restrictCLM T ↔ dsupport (S - T) ⊆ A := by
  have hle : Ω' ≤ Ω := fun x hx ↦ (hΩ'.subset hx).1
  rw [restrictCLM_eq_restrictCLM_iff_disjoint_dsupport hle]
  refine ⟨fun h ↦ ?_, fun h ↦ disjoint_left.2 fun x hx hxs ↦ (hΩ'.subset hx).2 (h hxs)⟩
  -- A test function on `Ω` supported off `A` is supported in `Ω'`.
  have hvan : IsVanishingOn (S - T) Aᶜ := fun φ hφ ↦
    (isVanishingOn_iff_disjoint_dsupport (S - T) Ω'.isOpen).2 h φ
      (hΩ' ▸ fun x hx ↦ ⟨φ.tsupport_subset hx, hφ hx⟩)
  exact hvan.dsupport_subset hA

end Distribution
