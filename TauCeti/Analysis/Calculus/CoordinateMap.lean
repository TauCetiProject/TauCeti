/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Topology.Algebra.Module.FiniteDimension.CenteredCoords
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Smoothness of maps that act on each coordinate of a chart

Let `χ` be a chart of a normed space with values in `ι → 𝕜`. Functions `φ i : 𝕜 → 𝕜` define the map
`χ.coordMap φ = χ⁻¹ ∘ (φ i)ᵢ ∘ χ`, which applies `φ i` to the coordinate `i`
(`OpenPartialHomeomorph.coordMap`). If `χ` is a `C^n` diffeomorphism onto its target and the `φ i`
are `C^n` with nonvanishing derivatives, and if they map the target into itself, then `χ.coordMap φ`
is `C^n`, with invertible derivatives.

With a `φ` which compresses an interval (`TauCeti.exists_contDiff_deriv_pos_eqOn_Iic_mapsTo_Iio`),
these maps compress a set in one coordinate.

## Main declarations

* `OpenPartialHomeomorph.contDiffOn_coordMap`, `OpenPartialHomeomorph.det_fderiv_coordMap_ne_zero`:
  the smoothness of `χ.coordMap φ`, and the determinant of its derivative.
* `Module.Basis.contDiff_centeredCoords`, `Module.Basis.contDiff_centeredCoords_symm`: the
  coordinates in a basis centred at a point (`Module.Basis.centeredCoords`) are smooth, and so is
  their inverse.
-/

public section

noncomputable section

open Function Module Set

namespace OpenPartialHomeomorph

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] {χ : OpenPartialHomeomorph E (ι → 𝕜)} {φ : ι → 𝕜 → 𝕜} {n : WithTop ℕ∞}

/-- If `χ` is a `C^n` diffeomorphism onto its target and the `φ i` are `C^n` and map the target into
itself, then `χ.coordMap φ` is `C^n` on the source of `χ`. -/
theorem contDiffOn_coordMap (hχ : ContDiffOn 𝕜 n χ χ.source)
    (hχ' : ContDiffOn 𝕜 n χ.symm χ.target) (ht : MapsTo (Pi.map φ) χ.target χ.target)
    (hφ : ∀ i, ContDiff 𝕜 n (φ i)) : ContDiffOn 𝕜 n (χ.coordMap φ) χ.source := by
  have h : ContDiff 𝕜 n (Pi.map φ) := contDiff_pi.2 fun i =>
    (hφ i).comp (contDiff_apply 𝕜 (fun _ => 𝕜) i)
  rw [coordMap_def]
  exact hχ'.comp (h.comp_contDiffOn hχ) fun _ hx => ht (χ.map_source hx)

/-- Let `χ` be a `C^n` diffeomorphism onto its target, with `n ≠ 0`, and let `x` be a point of the
source such that `(φ i (χ x i))ᵢ` is in the target. If the derivatives of the `φ i` do not vanish at
the coordinates of `x`, then the derivative of `χ.coordMap φ` at `x` has nonzero determinant. -/
theorem det_fderiv_coordMap_ne_zero (hn : n ≠ 0) (hχ : ContDiffOn 𝕜 n χ χ.source)
    (hχ' : ContDiffOn 𝕜 n χ.symm χ.target) {x : E} (hx : x ∈ χ.source)
    (ht : (fun i => φ i (χ x i)) ∈ χ.target) (hφ : ∀ i, deriv (φ i) (χ x i) ≠ 0) :
    (fderiv 𝕜 (χ.coordMap φ) x).det ≠ 0 := by
  have hφd : DifferentiableAt 𝕜 (Pi.map φ) (χ x) := (TauCeti.hasFDerivAt_piMap fun i =>
    (differentiableAt_of_deriv_ne_zero (hφ i)).hasFDerivAt).differentiableAt
  have hχd : DifferentiableAt 𝕜 χ x :=
    (hχ.differentiableOn hn).differentiableAt (χ.open_source.mem_nhds hx)
  have hx' : Pi.map φ (χ x) ∈ χ.target := ht
  have hχd' : DifferentiableAt 𝕜 χ.symm (Pi.map φ (χ x)) :=
    (hχ'.differentiableOn hn).differentiableAt (χ.open_target.mem_nhds hx')
  have hfd := (hχd'.hasFDerivAt.comp x (hφd.hasFDerivAt.comp x hχd.hasFDerivAt)).fderiv
  obtain ⟨L, hL⟩ := (χ.symm.isInvertible_fderiv_of_contDiffOn (n := n) hχ' (by simpa using hχ) hn
    hx').comp ((TauCeti.isInvertible_fderiv_piMap fun i => by
      rw [← toSpanSingleton_deriv, ContinuousLinearMap.isInvertible_toSpanSingleton_iff]
      exact hφ i).comp (χ.isInvertible_fderiv_of_contDiffOn hχ hχ' hn hx))
  rw [coordMap_def, hfd, ← hL]
  exact L.toLinearEquiv.isUnit_det'.ne_zero

end OpenPartialHomeomorph

namespace Module.Basis

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [Fintype ι]

/-- The coordinates in the basis `b`, centred at `c`, are smooth. -/
theorem contDiff_centeredCoords (b : Basis ι 𝕜 E) (c : E) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n (b.centeredCoords c) := by
  have h : ⇑(b.centeredCoords c) = fun x => b.equivFunL (x - c) := by ext; simp
  rw [h]
  exact b.equivFunL.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The inverse of the coordinates in the basis `b`, centred at `c`, is smooth. -/
theorem contDiff_centeredCoords_symm (b : Basis ι 𝕜 E) (c : E) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n (b.centeredCoords c).symm := by
  have h : ⇑(b.centeredCoords c).symm = fun y => ∑ i, y i • b i + c := funext fun y => by simp
  rw [h]
  fun_prop

end Module.Basis
