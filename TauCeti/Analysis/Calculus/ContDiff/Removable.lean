/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Removing exceptional points and exceptional sets of smoothness

Suppose that near every point `z` a function `u` agrees, except possibly at `z` itself, with a
function `g_z` which is `Cⁿ` at `z`. Then `u` agrees with a globally `Cⁿ` function at every point
where `u` is continuous (`exists_contDiff_eq_of_eventuallyEq_nhdsNE`). The `Cⁿ` function takes
the value `g_z z` at `z`; the local models are compatible because punctured neighbourhoods are
nontrivial. A typical use is a function with logarithmic singularities at finitely many points,
corrected by explicit singular terms: the corrected function is `Cⁿ` off the singular points, and
near each of them it agrees off the point with a `Cⁿ` local model.

An exceptional set `A` of any shape can be removed when the function vanishes on it and each of its
derivatives, computed off `A`, is `o(y - x)` at the points `x` of `A`: the function is then smooth
across `A` (`contDiffOn_of_isLittleO_iteratedFDeriv`), and all its derivatives vanish on `A`
(`iteratedFDeriv_eq_zero_of_isLittleO`). The step for a single derivative is that a map which
vanishes on `U ∩ A` and is `o(y - x)` along `U \ A` has derivative zero at `x` within `U`
(`hasFDerivWithinAt_zero_of_isLittleO`).
-/

public section

open Asymptotics Filter Set Topology
open scoped ContDiff

namespace TauCeti

section Points

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [∀ z : E, NeBot (𝓝[≠] z)] {n : WithTop ℕ∞} {u : E → F}

/-- If near every point `z` the function `u` agrees off `z` with a function `Cⁿ` at `z`, then
`u` agrees with a `Cⁿ` function at every point where `u` is continuous. -/
theorem exists_contDiff_eq_of_eventuallyEq_nhdsNE
    (hloc : ∀ z, ∃ g : E → F, ContDiffAt 𝕜 n g z ∧ u =ᶠ[𝓝[≠] z] g) :
    ∃ v : E → F, ContDiff 𝕜 n v ∧ ∀ z, ContinuousAt u z → v z = u z := by
  choose g hg hgu using hloc
  -- Near `z`, the local models `g w` at nearby points `w` all agree with `g z` at `w`.
  have key : ∀ z, (fun w ↦ g w w) =ᶠ[𝓝 z] g z := by
    intro z
    filter_upwards [((hg z).of_le (zero_le (a := n))).eventually (by simp),
      eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp (hgu z))] with w hw₁ hw₂
    rcases eq_or_ne w z with rfl | hwz
    · rfl
    · have hA : u =ᶠ[𝓝[≠] w] g z := nhdsWithin_le_nhds <|
        (hw₂.and (eventually_ne_nhds hwz)).mono fun w' h ↦ h.1 h.2
      exact tendsto_nhds_unique_of_eventuallyEq
        ((hg w).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hw₁.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ((hgu w).symm.trans hA)
  refine ⟨fun w ↦ g w w, contDiff_iff_contDiffAt.mpr fun z ↦
    (hg z).congr_of_eventuallyEq (key z), fun z hz ↦ ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hg z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hz.tendsto.mono_left nhdsWithin_le_nhds) (hgu z).symm

end Points

section Sets

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {A U : Set E}

/-- A map vanishing on `U ∩ A` which is `o(y - x)` along `U \ A` at a point `x` of `U` has
derivative zero at `x` within `U`. -/
theorem hasFDerivWithinAt_zero_of_isLittleO {x : E} (hx : x ∈ U) (h0 : ∀ y ∈ U ∩ A, f y = 0)
    (hf : f =o[𝓝[U \ A] x] fun y ↦ y - x) : HasFDerivWithinAt f (0 : E →L[𝕜] F) U x := by
  have hU : f =o[𝓝[U] x] fun y ↦ y - x := by
    rw [← inter_union_sdiff U A, nhdsWithin_union]
    refine ((isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl).sup hf
    filter_upwards [self_mem_nhdsWithin] with y hy using (h0 y hy).symm
  have hfx : f x = 0 := hU.isBigO.eq_zero_imp.self_of_nhdsWithin hx (sub_self x)
  simpa [hasFDerivWithinAt_iff_isLittleO, hfx] using hU

/-- If `f` vanishes on `A` and its derivatives of order less than `n` off `A` are `o(y - x)` at
every point `x` of `A` in the open set `U`, then the `n`-th derivative of `f` vanishes on `A` in
`U`. -/
theorem iteratedFDeriv_eq_zero_of_isLittleO (hU : IsOpen U) (h0 : ∀ x ∈ U ∩ A, f x = 0) {n : ℕ}
    (hlim : ∀ x ∈ U ∩ A, ∀ k < n, iteratedFDeriv 𝕜 k f =o[𝓝[Aᶜ] x] fun y ↦ y - x)
    {x : E} (hx : x ∈ U ∩ A) : iteratedFDeriv 𝕜 n f x = 0 := by
  induction n generalizing x with
  | zero =>
    ext
    simp [h0 x hx]
  | succ n ih =>
    have h := (hasFDerivWithinAt_zero_of_isLittleO (𝕜 := 𝕜) hx.1
      (fun _ ↦ ih fun x hx k hk ↦ hlim x hx k (hk.trans n.lt_succ_self))
      ((hlim x hx n n.lt_succ_self).mono (nhdsWithin_mono x (sdiff_subset_compl U A)))).hasFDerivAt
      (hU.mem_nhds hx.1)
    ext v
    simp [iteratedFDeriv_succ_apply_left, h.fderiv]

/-- **Removing an exceptional set.** Let `f` be smooth at the points of the open set `U` off `A`,
and zero on `A`. If each derivative of `f` off `A` is `o(y - x)` at every point `x` of `A` in `U`,
then `f` is smooth on `U`. -/
theorem contDiffOn_of_isLittleO_iteratedFDeriv (hU : IsOpen U)
    (hf : ∀ x ∈ U \ A, ContDiffAt 𝕜 ∞ f x) (h0 : ∀ x ∈ U ∩ A, f x = 0)
    (hlim : ∀ x ∈ U ∩ A, ∀ n : ℕ, iteratedFDeriv 𝕜 n f =o[𝓝[Aᶜ] x] fun y ↦ y - x) :
    ContDiffOn 𝕜 ∞ f U := by
  refine contDiffOn_of_differentiableOn fun n _ ↦ DifferentiableOn.congr (fun x hx ↦ ?_)
    fun x hx ↦ iteratedFDerivWithin_of_isOpen n hU hx
  by_cases hxA : x ∈ A
  · have hlim' := (hlim x ⟨hx, hxA⟩ n).mono (nhdsWithin_mono x (sdiff_subset_compl U A))
    exact (hasFDerivWithinAt_zero_of_isLittleO (𝕜 := 𝕜) hx (fun _ hy ↦
      iteratedFDeriv_eq_zero_of_isLittleO hU h0 (fun x hx k _ ↦ hlim x hx k) hy)
      hlim').differentiableWithinAt
  · exact ((hf x ⟨hx, hxA⟩).differentiableAt_iteratedFDeriv
      (by exact_mod_cast ENat.natCast_lt_top n)).differentiableWithinAt

end Sets

end TauCeti
