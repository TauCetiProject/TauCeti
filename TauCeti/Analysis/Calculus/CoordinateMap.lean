/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Maps that act on each coordinate of a chart

Let `χ` be a chart with values in `ι → 𝕜`. Functions `φ i : 𝕜 → 𝕜` define the map
`χ.coordMap φ = χ⁻¹ ∘ (φ i)ᵢ ∘ χ`, which applies `φ i` to the coordinate `i`. If `χ` is a `C^n`
diffeomorphism onto `ι → 𝕜` and the `φ i` are `C^n` with nonvanishing derivatives, then
`χ.coordMap φ` is `C^n`, with invertible derivatives.

For the coordinates in a basis `b` centred at a point `c`, the map which applies `φ` to the
coordinate `j` and fixes the others is `x ↦ x + (φ t - t) • b j`, where `t` is the coordinate `j` of
`x - c`.

With a `φ` which compresses an interval (`TauCeti.exists_contDiff_deriv_pos_eqOn_Iic_mapsTo_Iio`),
these maps compress a set in one coordinate.

## Main declarations

* `OpenPartialHomeomorph.coordMap`: the map, with `OpenPartialHomeomorph.contDiffOn_coordMap`,
  `OpenPartialHomeomorph.det_fderiv_coordMap_ne_zero` and
  `OpenPartialHomeomorph.injOn_coordMap`.
* `Module.Basis.centeredCoords`: the coordinates in a basis centred at a point.
* `Module.Basis.coordMap_centeredCoords_update`: the formula for the action on one coordinate.
-/

public section

noncomputable section

open Function Module Set

namespace OpenPartialHomeomorph

section Basic

variable {E ι : Type*} {Y : ι → Type*} [TopologicalSpace E] [∀ i, TopologicalSpace (Y i)]
  {χ : OpenPartialHomeomorph E (∀ i, Y i)} {φ : ∀ i, Y i → Y i} {x : E}

/-- The map which applies `φ i` to the coordinate `i` in the chart `χ`. -/
def coordMap (χ : OpenPartialHomeomorph E (∀ i, Y i)) (φ : ∀ i, Y i → Y i) : E → E :=
  χ.symm ∘ Pi.map φ ∘ χ

theorem coordMap_apply (χ : OpenPartialHomeomorph E (∀ i, Y i)) (φ : ∀ i, Y i → Y i) (x : E) :
    χ.coordMap φ x = χ.symm fun i => φ i (χ x i) := by
  rfl

/-- The coordinate `i` of `χ.coordMap φ x` is `φ i` of that of `x`. -/
theorem apply_coordMap (h : (fun i => φ i (χ x i)) ∈ χ.target) (i : ι) :
    χ (χ.coordMap φ x) i = φ i (χ x i) := by
  rw [coordMap_apply, χ.right_inv h]

/-- `χ.coordMap φ` fixes the points whose coordinates are fixed by the `φ i`. -/
theorem coordMap_eq_self (hx : x ∈ χ.source) (h : ∀ i, φ i (χ x i) = χ x i) :
    χ.coordMap φ x = x := by
  rw [coordMap_apply, funext h, χ.left_inv hx]

theorem injOn_coordMap (ht : χ.target = univ) (hφ : ∀ i, Injective (φ i)) :
    InjOn (χ.coordMap φ) χ.source := fun x hx y hy h =>
  χ.injOn hx hy <| funext fun i => hφ i <| by
    rw [← apply_coordMap (φ := φ) (ht ▸ mem_univ _), h, apply_coordMap (ht ▸ mem_univ _)]

end Basic

section Smooth

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] {χ : OpenPartialHomeomorph E (ι → 𝕜)} {φ : ι → 𝕜 → 𝕜} {n : WithTop ℕ∞}

theorem contDiffOn_coordMap (hχ : ContDiffOn 𝕜 n χ χ.source) (hχ' : ContDiff 𝕜 n χ.symm)
    (hφ : ∀ i, ContDiff 𝕜 n (φ i)) : ContDiffOn 𝕜 n (χ.coordMap φ) χ.source :=
  have h : ContDiff 𝕜 n (Pi.map φ) := contDiff_pi.2 fun i =>
    (hφ i).comp (contDiff_apply 𝕜 (fun _ => 𝕜) i)
  hχ'.comp_contDiffOn (h.comp_contDiffOn hχ)

/-- If `χ` is a `C^n` diffeomorphism onto `ι → 𝕜`, with `n ≠ 0`, and the derivatives of the `φ i`
do not vanish, then the derivative of `χ.coordMap φ` has nonzero determinant. -/
theorem det_fderiv_coordMap_ne_zero [FiniteDimensional 𝕜 E] (hn : n ≠ 0) (ht : χ.target = univ)
    (hχ : ContDiffOn 𝕜 n χ χ.source) (hχ' : ContDiff 𝕜 n χ.symm)
    (hφ : ∀ i t, deriv (φ i) t ≠ 0) {x : E} (hx : x ∈ χ.source) :
    (fderiv 𝕜 (χ.coordMap φ) x).det ≠ 0 := by
  have hφd : DifferentiableAt 𝕜 (Pi.map φ) (χ x) := (TauCeti.hasFDerivAt_piMap fun i =>
    (differentiableAt_of_deriv_ne_zero (hφ i (χ x i))).hasFDerivAt).differentiableAt
  have hχd : DifferentiableAt 𝕜 χ x :=
    (hχ.differentiableOn hn).differentiableAt (χ.open_source.mem_nhds hx)
  have hfd := ((hχ'.differentiable hn _).hasFDerivAt.comp x
    (hφd.hasFDerivAt.comp x hχd.hasFDerivAt)).fderiv
  rw [coordMap, hfd]
  refine ((χ.symm.isInvertible_fderiv_of_contDiffOn (n := n) hχ'.contDiffOn
    (by simpa using hχ) hn (by simp [ht])).comp
      ((TauCeti.isInvertible_fderiv_piMap fun i => by
        rw [← toSpanSingleton_deriv, ContinuousLinearMap.isInvertible_toSpanSingleton_iff]
        exact hφ i _).comp
        (χ.isInvertible_fderiv_of_contDiffOn hχ hχ'.contDiffOn hn hx))).det_ne_zero

end Smooth

end OpenPartialHomeomorph

namespace Module.Basis

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [Fintype ι]

/-- The coordinates `x ↦ (b.repr (x - c) i)ᵢ` in the basis `b`, centred at `c`. -/
def centeredCoords (b : Basis ι 𝕜 E) (c : E) : E ≃ₜ (ι → 𝕜) :=
  (Homeomorph.subRight c).trans b.equivFunL.toHomeomorph

@[simp]
theorem centeredCoords_apply (b : Basis ι 𝕜 E) (c x : E) (i : ι) :
    b.centeredCoords c x i = b.repr (x - c) i := by
  simp [centeredCoords]

@[simp]
theorem centeredCoords_symm_apply (b : Basis ι 𝕜 E) (c : E) (y : ι → 𝕜) :
    (b.centeredCoords c).symm y = b.equivFun.symm y + c := by
  rw [Homeomorph.symm_apply_eq]
  ext i
  rw [centeredCoords_apply, add_sub_cancel_right, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]

theorem contDiff_centeredCoords (b : Basis ι 𝕜 E) (c : E) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n (b.centeredCoords c) :=
  b.equivFunL.contDiff.comp (contDiff_id.sub contDiff_const)

theorem contDiff_centeredCoords_symm (b : Basis ι 𝕜 E) (c : E) {n : WithTop ℕ∞} :
    ContDiff 𝕜 n (b.centeredCoords c).symm := by
  have h : ⇑(b.centeredCoords c).symm = fun y => ∑ i, y i • b i + c := funext fun y => by simp
  rw [h]
  fun_prop

/-- In the coordinates of the basis `b` centred at `c`, the map which applies `φ` to the coordinate
`j` and fixes the others is a translation in the direction `b j`. -/
theorem coordMap_centeredCoords_update [DecidableEq ι] (b : Basis ι 𝕜 E) (c : E) (j : ι)
    (φ : 𝕜 → 𝕜) (x : E) :
    (b.centeredCoords c).toOpenPartialHomeomorph.coordMap (update (fun _ => id) j φ) x =
      x + (φ (b.repr (x - c) j) - b.repr (x - c) j) • b j := by
  refine (b.centeredCoords c).injective (funext fun i => ?_)
  have h := OpenPartialHomeomorph.apply_coordMap
    (χ := (b.centeredCoords c).toOpenPartialHomeomorph) (φ := update (fun _ => id) j φ) (x := x)
    (by simp) i
  simp only [Homeomorph.toOpenPartialHomeomorph_apply, centeredCoords_apply] at h ⊢
  rw [h, add_sub_right_comm, map_add, map_smul, repr_self, add_apply, smul_apply]
  rcases eq_or_ne i j with rfl | hi
  · simp
  · simp [hi]

end Module.Basis
