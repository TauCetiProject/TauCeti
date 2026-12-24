/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.LastCoordinate
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq
import TauCeti.Analysis.InnerProductSpace.OfLinearIsometry

/-!
# Lipschitz domains in rigid coordinates

`Set.IsLipschitzDomain` describes a boundary chart by an affine isometry onto the model space
`ℝ × E` sending the frontier point to the origin. This file unfolds that description into the
coordinate form of the classical definition (Grisvard, Definition 1.2.1.1): at each frontier
point `x` there are a linear isometry `L`, a radius `r`, a half-height `h` and a Lipschitz
function `γ` such that, for every `z` whose translate `L (z - x)` lies in the cylinder
`‖(L (z - x)).snd‖ < r`, `|(L (z - x)).fst| < h`, the point `z` lies in `Ω` exactly when
`L (z - x)` lies strictly above the graph of `γ`.

On `ℝⁿ⁺¹` the vertical direction of the classical definition is the last coordinate and the
graph is a function of the first `n` coordinates. Composing with the isometry
`EuclideanSpace.snocLinearIsometryEquiv`, which appends the last coordinate, turns the coordinate
form into exactly this statement, with `L` a linear isometry of `ℝⁿ⁺¹` itself. So
`Set.IsLipschitzDomain`, modelled on `ℝⁿ`, is the classical notion of a Lipschitz domain in
`ℝⁿ⁺¹`.

In a finite-dimensional inner product space `F` of dimension `n` the model space is no choice: a
chart embeds it isometrically in `F`, so it is a copy of `ℝⁿ⁻¹`, and every Lipschitz domain is one
modelled on `ℝⁿ⁻¹`.

## Main declarations

* `Set.isLipschitzDomain_iff_forall_exists_linearIsometryEquiv`: a set is a Lipschitz domain
  exactly when, after a translation and a linear isometry onto `ℝ × E`, it is near each frontier
  point the region above a Lipschitz graph inside an open cylinder.
* `Set.isLipschitzDomain_euclideanSpace_iff`: a set `Ω ⊆ ℝⁿ⁺¹` is a Lipschitz domain modelled on
  `ℝⁿ` exactly when, after a translation and a linear isometry of `ℝⁿ⁺¹`, it is near each
  frontier point the region above the graph of a Lipschitz function of the first `n` coordinates.
* `Set.IsLipschitzDomain.euclideanSpace`: a Lipschitz domain of an `n`-dimensional inner product
  space, for any model space, is a Lipschitz domain modelled on `ℝⁿ⁻¹`.

## References

* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, Definition 1.2.1.1.
-/

public section

open Metric Module Set TauCeti
open scoped NNReal

namespace Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lipschitz domains after a translation and a linear isometry.** A set `Ω ⊆ F` is a Lipschitz
domain modelled on `ℝ × E` exactly when at every frontier point `x` there are a linear isometry
`L : F ≃ ℝ × E`, a radius `r > 0`, a half-height `h > 0` and a Lipschitz function `γ : E → ℝ`
such that every `z` with `‖(L (z - x)).snd‖ < r` and `|(L (z - x)).fst| < h` lies in `Ω` exactly
when `γ (L (z - x)).snd < (L (z - x)).fst`. -/
theorem isLipschitzDomain_iff_forall_exists_linearIsometryEquiv {Ω : Set F} :
    Ω.IsLipschitzDomain E ↔ ∀ x ∈ frontier Ω,
      ∃ (L : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) (r h : ℝ) (K : ℝ≥0) (γ : E → ℝ),
        0 < r ∧ 0 < h ∧ LipschitzWith K γ ∧ ∀ z : F, ‖(L (z - x)).snd‖ < r →
          |(L (z - x)).fst| < h → (z ∈ Ω ↔ γ (L (z - x)).snd < (L (z - x)).fst) := by
  rw [isLipschitzDomain_iff_exists_mem_normalCylinder]
  refine forall₂_congr fun x _ => ⟨fun ⟨e₀, γ₀, K, h₀, r₀, hc₀, hx₀⟩ => ?_,
    fun ⟨L, r, h, K, γ, hr, hh, hγ, hmem⟩ => ?_⟩
  · obtain ⟨e, γ, h, r, hc, hex⟩ := hc₀.exists_isLipschitzChart_eq_zero hx₀
    -- An affine isometry sending `x` to the origin is its linear part applied to `z - x`.
    have he : ∀ z, e z = e.linearIsometryEquiv (z - x) := fun z => by
      rw [← vsub_eq_sub, AffineIsometryEquiv.map_vsub, hex, vsub_eq_sub, sub_zero]
    refine ⟨e.linearIsometryEquiv, r, h, K, γ, hc.radius_pos, hc.height_pos, hc.lipschitzWith,
      fun z hzr hzh => ?_⟩
    rw [← he] at hzr hzh ⊢
    exact hc.mem_iff (mem_normalCylinder.2 ⟨(abs_lt.1 hzh).1, (abs_lt.1 hzh).2, hzr⟩)
  · -- The chart `z ↦ L (z - x)`, which sends `x` to the centre of the cylinder.
    set e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
      (AffineIsometryEquiv.vaddConst ℝ x).symm.trans L.toAffineIsometryEquiv
    have he : ∀ z, e z = L (z - x) := fun z => by simp [e]
    refine ⟨e, γ, K, h, r, isLipschitzChart_of_forall_mem_iff hh hr hγ fun w hw => ?_,
      by simpa [he] using zero_mem_normalCylinder (E := E) hh hr⟩
    have hw' : L (e.symm w - x) = w := by rw [← he, e.apply_symm_apply]
    rw [mem_normalCylinder, ← hw'] at hw
    rw [hmem (e.symm w) hw.2.2 (abs_lt.2 ⟨hw.1, hw.2.1⟩), hw']

/-- **Lipschitz domains in `ℝⁿ⁺¹`, in coordinates** (Grisvard, Definition 1.2.1.1). A set
`Ω ⊆ ℝⁿ⁺¹` is a Lipschitz domain modelled on `ℝⁿ` exactly when at every frontier point `x`
there are a linear isometry `e` of `ℝⁿ⁺¹`, a radius `r > 0`, a half-height `h > 0` and a
Lipschitz function `γ : ℝⁿ → ℝ` such that, inside the open cylinder where the first `n`
coordinates of `e (z - x)` have norm less than `r` and its last coordinate has absolute value
less than `h`, the point `z` lies in `Ω` exactly when the last coordinate of `e (z - x)` exceeds
`γ` of its first `n` coordinates. -/
theorem isLipschitzDomain_euclideanSpace_iff {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) ↔ ∀ x ∈ frontier Ω,
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (r h : ℝ)
        (K : ℝ≥0) (γ : EuclideanSpace ℝ (Fin n) → ℝ), 0 < r ∧ 0 < h ∧ LipschitzWith K γ ∧
        ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
          ‖(WithLp.toLp 2 fun i : Fin n => e (z - x) i.castSucc : EuclideanSpace ℝ (Fin n))‖ <
            r →
          |e (z - x) (Fin.last n)| < h →
          (z ∈ Ω ↔ γ (WithLp.toLp 2 fun i : Fin n => e (z - x) i.castSucc) <
            e (z - x) (Fin.last n)) := by
  rw [isLipschitzDomain_iff_forall_exists_linearIsometryEquiv]
  refine forall₂_congr fun x _ => ⟨fun ⟨L, r, h, K, γ, hr, hh, hγ, hmem⟩ => ?_,
    fun ⟨e, r, h, K, γ, hr, hh, hγ, hmem⟩ => ?_⟩
  · -- Undo the splitting of the last coordinate on the model space.
    refine ⟨L.trans (EuclideanSpace.snocLinearIsometryEquiv n), r, h, K, γ, hr, hh, hγ,
      fun z => ?_⟩
    have hsnd : (WithLp.toLp 2 fun i : Fin n =>
        EuclideanSpace.snocLinearIsometryEquiv n (L (z - x)) i.castSucc) = (L (z - x)).snd := by
      ext i
      simp only [EuclideanSpace.snocLinearIsometryEquiv_apply_castSucc]
    simpa only [LinearIsometryEquiv.trans_apply, hsnd,
      EuclideanSpace.snocLinearIsometryEquiv_apply_last] using hmem z
  · refine ⟨e.trans (EuclideanSpace.snocLinearIsometryEquiv n).symm, r, h, K, γ, hr, hh, hγ,
      fun z => ?_⟩
    simpa only [LinearIsometryEquiv.trans_apply,
      EuclideanSpace.snocLinearIsometryEquiv_symm_apply_fst,
      EuclideanSpace.snocLinearIsometryEquiv_symm_apply_snd] using hmem z

/-- **The model space may be taken Euclidean.** A Lipschitz domain of an inner product space `F` of
dimension `n`, modelled on `ℝ × E` for some normed space `E`, is a Lipschitz domain modelled on
`ℝ × ℝⁿ⁻¹`. -/
theorem IsLipschitzDomain.euclideanSpace {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Ω : Set F} (hΩ : Ω.IsLipschitzDomain E) :
    Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin (finrank ℝ F - 1))) := by
  rw [isLipschitzDomain_iff_forall_exists_linearIsometryEquiv] at hΩ ⊢
  intro x hx
  obtain ⟨L, r, h, K, γ, hr, hh, hγ, hmem⟩ := hΩ x hx
  -- `L` embeds `E` isometrically in `F`, so `E` is isometric to `ℝⁿ⁻¹`.
  let _ : InnerProductSpace ℝ E := .ofLinearIsometry L.symmInr
  have _ : FiniteDimensional ℝ E := L.finiteDimensional_snd
  let g : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F - 1)) :=
    LinearIsometryEquiv.ofFinrankEq (by rw [L.finrank_snd, finrank_euclideanSpace_fin])
  refine ⟨L.trans (.withLpProdCongr 2 (.refl ℝ ℝ) g), r, h, K, γ ∘ g.symm, hr, hh,
    by simpa using hγ.comp g.symm.lipschitzWith, fun z hzr hzh ↦ ?_⟩
  simpa using hmem z (by rw [← g.norm_map]; simpa using hzr) (by simpa using hzh)

end Set
