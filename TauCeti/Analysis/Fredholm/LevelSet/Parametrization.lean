/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.LevelSet.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Fredholm.LevelSet.Smooth
import TauCeti.Analysis.Fredholm.LevelSet.Tangent

/-!
# Local parametrizations of regular level sets by a model space

Let `g : E → F` be a `C^n` map, `n ≠ 0`, between Banach spaces over `ℝ` or `ℂ`, with surjective
derivative and complemented kernel at a point `p` of the level set `{x | g x = c}`. The inverse of
the chart `TauCeti.levelSetChart` parametrizes this level set near `p` by the kernel of `dg_p`.
This file packages that parametrization, read in any model space `M` identified with the kernel,
as plain maps: a `C^n` map `φ : M → E` with `φ 0 = p` whose derivative at `0` is the
identification of `M` with the kernel, together with a left inverse `ψ` of `φ` on the level set,
continuous on an open neighbourhood `V` of `p`, such that near `0` the point `φ z` lies in
`V ∩ {x | g x = c}` and the tangent plane `range dφ_z` is the kernel of `dg` at `φ z`
(`TauCeti.exists_parametrization_levelSet`).

This is the form in which a regular level set is used as a parametrized surface, for instance to
recognize a regular zero set with `J`-invariant tangent planes as a `J`-holomorphic disc.

## Main results

* `TauCeti.exists_parametrization_levelSet`: a regular level set is, near each of its points, the
  image of a `C^n` parametrization by a model space of the kernel, with a continuous left inverse,
  with prescribed derivative at the point and with tangent planes the kernels of the derivative.
-/

public section

open Filter Function Set Topology
open scoped ContDiff

namespace TauCeti

variable {𝕜 E F M : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup M] [NormedSpace 𝕜 M]

/-- **A regular level set is locally a parametrized submanifold.** Let `g` be `C^n`, `n ≠ 0`, at a
point `p` with `g p = c`, with surjective derivative and complemented kernel there, and let `ι`
identify a model space `M` with that kernel. Then there are a map `φ : M → E`, `C^n` at `0` with
`φ 0 = p` and derivative `ι` there, an open set `V`, and a map `ψ : E → M`, continuous on
`V`, with `φ (ψ x) = x` for every `x ∈ V` with `g x = c`, such that for `z` near `0` the point
`φ z` lies in `V` and on the level set, `ψ (φ z) = z`, and `range dφ_z = ker dg_(φ z)`.

The map `φ` is the inverse of `TauCeti.levelSetChart` read through `ι`, and `ψ` is the chart,
`x ↦ ι⁻¹ (P (x - p))` for the projection `P` onto the kernel chosen by the complement. -/
theorem exists_parametrization_levelSet {n : ℕ∞ω} (hn : n ≠ 0) {g : E → F} {p : E} {c : F}
    (hg : ContDiffAt 𝕜 n g p) (hgp : g p = c) (hsurj : (fderiv 𝕜 g p).range = ⊤)
    (hK : (fderiv 𝕜 g p).ker.ClosedComplemented) (ι : M ≃L[𝕜] (fderiv 𝕜 g p).ker) :
    ∃ (φ : M → E) (ψ : E → M) (V : Set E), IsOpen V ∧ φ 0 = p ∧ ContDiffAt 𝕜 n φ 0 ∧
      fderiv 𝕜 φ 0 = (fderiv 𝕜 g p).ker.subtypeL.comp (ι : M →L[𝕜] _) ∧
      ContinuousOn ψ V ∧ (∀ x ∈ V, g x = c → φ (ψ x) = x) ∧
      ∀ᶠ z in 𝓝 0, φ z ∈ V ∧ g (φ z) = c ∧ ψ (φ z) = z ∧
        LinearMap.range (fderiv 𝕜 φ z : M →ₗ[𝕜] E) =
          LinearMap.ker (fderiv 𝕜 g (φ z) : E →ₗ[𝕜] F) := by
  have hd := hg.hasStrictFDerivAt_fderiv hn
  -- The chart `Φ` of the level set, `x ↦ P (x - p)` for a projection `P` onto the kernel of `dg_p`.
  set Φ := levelSetChart hd hsurj hK hgp
  set P := Classical.choose hK
  set V := (hd.implicitToOpenPartialHomeomorphOfComplemented g _ hsurj hK).source
  have hΦ (x : {x | g x = c}) : Φ x = P (x - p) := levelSetChart_apply hd hsurj hK hgp x
  have hsrc (x : {x | g x = c}) : x ∈ Φ.source ↔ (x : E) ∈ V := by
    rw [levelSetChart_source, mem_preimage]
  set φ : (fderiv 𝕜 g p).ker → E := fun k ↦ Φ.symm k
  have hφ : ContDiffAt 𝕜 n φ 0 := contDiffAt_coe_levelSetChart_symm hd hg hsurj hK hgp
  have hφ' : fderiv 𝕜 φ 0 = (fderiv 𝕜 g p).ker.subtypeL :=
    (hasStrictFDerivAt_coe_levelSetChart_symm hd hsurj hK hgp).hasFDerivAt.fderiv
  have hφψ (x : E) (hx : x ∈ V) (hgx : g x = c) : φ (P (x - p)) = x := by
    have h := Φ.left_inv ((hsrc ⟨x, hgx⟩).2 hx)
    rw [hΦ] at h
    exact congrArg Subtype.val h
  -- Near the chart origin the tangent plane `range dφ` is `ker dg`, by `TauCeti.levelSetChart`.
  have hφt : Tendsto φ (𝓝 0) (𝓝 p) := by
    simpa [φ, Φ] using hφ.continuousAt.tendsto
  have hev : ∀ᶠ k in 𝓝 0, φ k ∈ V ∧ g (φ k) = c ∧ P (φ k - p) = k ∧
      LinearMap.range (fderiv 𝕜 φ k : (fderiv 𝕜 g p).ker →ₗ[𝕜] E) =
        LinearMap.ker (fderiv 𝕜 g (φ k) : E →ₗ[𝕜] F) := by
    filter_upwards [Φ.open_target.mem_nhds (mem_levelSetChart_target hd hsurj hK hgp),
      hφt.eventually ((hd.isOpen_implicitCoordSource hsurj hK).mem_nhds
        (hd.mem_implicitCoordSource hsurj hK)),
      hφt.eventually ((hg.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)).eventually (by simp))]
      with k hk hkV hkg
    exact ⟨(hsrc _).1 (Φ.map_target hk), (Φ.symm k).property, by rw [← hΦ, Φ.right_inv hk],
      range_fderiv_coe_levelSetChart_symm_of_mem hd hsurj hK hgp hk hkV
        (hkg.differentiableAt one_ne_zero).hasFDerivAt⟩
  have hι : Tendsto ι (𝓝 0) (𝓝 0) := ι.continuous.tendsto' 0 0 (map_zero ι)
  refine ⟨φ ∘ ι, fun x ↦ ι.symm (P (x - p)), V, OpenPartialHomeomorph.open_source _,
    by simp [φ, Φ], ContDiffAt.comp (0 : M) (by rwa [map_zero]) ι.contDiff.contDiffAt, ?_,
    Continuous.continuousOn (by fun_prop), fun x hx hgx ↦ by
      simp only [comp_apply, ι.apply_symm_apply, hφψ x hx hgx],
    (hι.eventually hev).mono fun z hz ↦ ⟨hz.1, hz.2.1, by simp [hz.2.2.1], by
      rw [comp_apply, ← hz.2.2.2, ι.comp_right_fderiv]
      exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 ι.surjective)⟩⟩
  rw [ι.comp_right_fderiv, map_zero, hφ']

end TauCeti

end
