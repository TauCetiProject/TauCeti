/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.LinearMap.Coprod

/-!
# Real parameter spaces for a complement of a complex line

Let `F` be a complex normed space of finite dimension and `ξ ∈ F` nonzero. The complex line
`{z ξ}` has real dimension two, so any real normed space `N` of dimension `dim_ℝ F - 2` embeds as a
real complement of it. Such an embedding `ι` gives linear coordinates `(w, z) ↦ ι w + z ξ` on `F`,
the linear model of a chart whose slices `w = const` are complex curves.

## Main results

* `TauCeti.exists_bijective_coprod_smulRight`: the map `(w, z) ↦ ι w + z ξ` is bijective for some
  continuous real-linear `ι : N → F`.
-/

public section

namespace TauCeti

/-- **Real parameter spaces for a complement of a complex line.** A finite-dimensional real normed
space `N` of dimension two less than that of the complex space `F` embeds as a complement of the
complex line spanned by `ξ ≠ 0`: the map `(w, z) ↦ ι w + z ξ` is bijective for some real-linear
`ι : N → F`. -/
theorem exists_bijective_coprod_smulRight {N F : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hN : Module.finrank ℝ N + 2 = Module.finrank ℝ F) {ξ : F} (hξ : ξ ≠ 0) :
    ∃ ι : N →L[ℝ] F,
      Function.Bijective (ι.coprod ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ)) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  set L : ℂ →ₗ[ℝ] F := ((ContinuousLinearMap.id ℝ ℂ).smulRight ξ).toLinearMap
  have hL : Function.Injective L := fun z z' h ↦ smul_left_injective ℂ hξ (by simpa [L] using h)
  obtain ⟨ι, hι⟩ := LinearMap.exists_bijective_coprod_of_injective (N := N) hL
    (by rwa [Complex.finrank_real_complex])
  exact ⟨LinearMap.toContinuousLinearMap ι, hι⟩

end TauCeti
