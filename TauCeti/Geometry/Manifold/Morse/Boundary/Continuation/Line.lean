/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Geometry.Manifold.IntegralCurve.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The continuation field along a line

For a vector field `W` on `M × F`, with `F` a real normed space, and an affine line
`t ↦ P + t • D` in `F`, the field `TauCeti.lineContinuationField C W P D` on `M × ℝ` has space
component `W (x, P + t • D)` read in `M`, and time component `C t (1 - t²)`, the field of the
interval base. When the base component of `W` along the line is `C t (1 - t²) • D`, so that `W`
is tangent to `M × line`, the map `(x, t) ↦ (x, P + t • D)` carries the integral curves of the line
field exactly onto the integral curves of `W` running along the line
(`TauCeti.isMIntegralCurve_lineContinuationField_iff`). If moreover the trajectories of `W` through
the middle point `P + (1 / 2) • D` stay on the line, the middle-level slice of the continuation
trajectories of the line field from `(p, 0)` to `(q, 1)` is the set of points `x` through which a
trajectory of `W` runs from `(p, P)` to `(q, P + D)`
(`TauCeti.morseContinuationSlice_lineContinuationField_eq`). The line field is as smooth as `W`
(`TauCeti.contMDiff_lineContinuationField`), and for the product `(X x, Y b)` of a vector field `X`
on `M` with any field `Y` on `F` it is the continuation field of the constant path at `X`
(`TauCeti.lineContinuationField_prodVectorField`).

The edges of a triangle field are the main examples
(`TauCeti.IsTriangleField.isContinuationField_bottomEdge` and its siblings).

## Main definitions

* `TauCeti.lineContinuationField`: the continuation field on `M × ℝ` read off a field on `M × F`
  along an affine line of `F`.

## Main results

* `TauCeti.isMIntegralCurve_lineContinuationField_iff`: the integral curves of the line field are
  those of `W` along the line.
* `TauCeti.morseContinuationSlice_lineContinuationField_eq`: its continuation slices are read off
  the trajectories of `W`.
* `TauCeti.contMDiff_lineContinuationField`: the line field is as smooth as `W`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (composition of continuation maps, Lemma 4.3).
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The **continuation field along a line** of a vector field `W` on `M × F`: for the affine line
`t ↦ P + t • D` of `F`, the field on `M × ℝ` whose space component at `(x, t)` is the space
component of `W` at `(x, P + t • D)` and whose time component is `C t (1 - t²)`, the field of the
interval base. When `W` is tangent to `M × line` with base component `C t (1 - t²) • D`, its
trajectories along the line are those of this field (`isMIntegralCurve_lineContinuationField_iff`).
-/
noncomputable def lineContinuationField (C : ℝ)
    (W : (z : M × F) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, F)) z) (P D : F) :
    (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z :=
  fun z ↦ ((W (z.1, P + z.2 • D) : E × F).1, C * z.2 * (1 - z.2 ^ 2))

variable {C : ℝ} {W : (z : M × F) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, F)) z} {P D : F}

/-- The space component of the field along a line is the space component of `W` on the line. -/
@[simp]
theorem lineContinuationField_fst (z : M × ℝ) :
    (lineContinuationField C W P D z : E × ℝ).1 = (W (z.1, P + z.2 • D) : E × F).1 :=
  (rfl)

/-- The time component of the field along a line is the field `C t (1 - t²)` of the interval
base. -/
@[simp]
theorem lineContinuationField_snd (z : M × ℝ) :
    (lineContinuationField C W P D z : E × ℝ).2 = C * z.2 * (1 - z.2 ^ 2) :=
  (rfl)

variable (hD : D ≠ 0)
  (hW : ∀ x (t : ℝ), (W (x, P + t • D) : E × F).2 = (C * t * (1 - t ^ 2)) • D)
include hD hW

/-- **Trajectories along a line.** When the base component of `W` along the line
`t ↦ P + t • D`, `D ≠ 0`, is `C t (1 - t²) • D`, a curve `δ` in `M × ℝ` is an integral curve of the
field along the line exactly when its image `s ↦ ((δ s).1, P + (δ s).2 • D)` is an integral curve
of `W`. -/
theorem isMIntegralCurve_lineContinuationField_iff {δ : ℝ → M × ℝ} :
    IsMIntegralCurve δ (lineContinuationField C W P D) ↔
      IsMIntegralCurve (fun s ↦ ((δ s).1, P + (δ s).2 • D)) W := by
  refine ⟨fun hδ s ↦ ?_, fun hδ s ↦ ?_⟩
  · -- The base component moves with velocity `C t (1 - t²) • D`, the base component of `W`.
    have h₂ : HasDerivAt (fun s ↦ P + (δ s).2 • D) ((C * (δ s).2 * (1 - (δ s).2 ^ 2)) • D) s :=
      ((hδ.hasDerivAt_snd s).smul_const D).const_add P
    rw [← hW (δ s).1] at h₂
    have h₂' := hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_iff_hasFDerivAt.1 h₂)
    exact HasMFDerivAt.prodMk_curve (hδ s).fst_curve h₂'
  · -- A functional `ℓ` with `ℓ D = 1` reads the time off the base component.
    obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hD
    have h₂ : HasDerivAt (fun s ↦ ℓ (P + (δ s).2 • D) - ℓ P)
        (C * (δ s).2 * (1 - (δ s).2 ^ 2)) s := by
      have h := (ℓ.hasFDerivAt.comp_hasDerivAt s (hδ.hasDerivAt_snd s)).sub_const (ℓ P)
      simpa only [Function.comp_def, hW, map_smul, hℓ, smul_eq_mul, mul_one] using h
    simp only [map_add, map_smul, hℓ, smul_eq_mul, mul_one, add_sub_cancel_left] at h₂
    have h₂' := hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_iff_hasFDerivAt.1 h₂)
    exact HasMFDerivAt.prodMk_curve (hδ s).fst_curve h₂'

/-- **Continuation slices along a line.** When the base component of `W` along the line
`t ↦ P + t • D`, `D ≠ 0`, is `C t (1 - t²) • D` and every trajectory of `W` through the middle point
`P + (1 / 2) • D` of the line stays on the line, the middle-level slice of the continuation
trajectories of the field along the line from `(p, 0)` to `(q, 1)` consists of the points `x` such
that a trajectory of `W` through `(x, P + (1 / 2) • D)` runs from `(p, P)` to `(q, P + D)`. -/
theorem morseContinuationSlice_lineContinuationField_eq
    (hinv : ∀ γ : ℝ → M × F, IsMIntegralCurve γ W → (γ 0).2 = P + (1 / 2 : ℝ) • D →
      ∀ s, ∃ t : ℝ, (γ s).2 = P + t • D) (p q : M) :
    morseContinuationSlice (lineContinuationField C W P D) p q =
      {x | ∃ γ : ℝ → M × F, IsMIntegralCurve γ W ∧ γ 0 = (x, P + (1 / 2 : ℝ) • D) ∧
        Tendsto γ atBot (𝓝 (p, P)) ∧ Tendsto γ atTop (𝓝 (q, P + D))} := by
  ext x
  simp only [mem_morseContinuationSlice, mem_ofPred_eq]
  constructor
  · rintro ⟨δ, hδ, hδ0, hbot, htop⟩
    -- The image of `δ` on the line.
    have hΦ : Continuous fun z : M × ℝ ↦ (z.1, P + z.2 • D) := by fun_prop
    refine ⟨fun s ↦ ((δ s).1, P + (δ s).2 • D),
      (isMIntegralCurve_lineContinuationField_iff hD hW).1 hδ, by simp [hδ0], ?_, ?_⟩
    · simpa [Function.comp_def] using (hΦ.tendsto (p, 0)).comp hbot
    · simpa [Function.comp_def] using (hΦ.tendsto (q, 1)).comp htop
  · rintro ⟨γ, hγ, hγ0, hbot, htop⟩
    obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hD
    -- `γ` runs along the line, at the time read off by `ℓ`.
    have hline : ∀ s, P + ℓ ((γ s).2 - P) • D = (γ s).2 := fun s ↦ by
      obtain ⟨t, ht⟩ := hinv γ hγ (by rw [hγ0]) s
      rw [ht, add_sub_cancel_left, map_smul, hℓ, smul_eq_mul, mul_one]
    have hΨ : Continuous fun z : M × F ↦ (z.1, ℓ (z.2 - P)) := by fun_prop
    refine ⟨fun s ↦ ((γ s).1, ℓ ((γ s).2 - P)), ?_, ?_, ?_, ?_⟩
    · rw [isMIntegralCurve_lineContinuationField_iff hD hW]
      simpa only [hline] using hγ
    · simp [hγ0, hℓ]
    · simpa [Function.comp_def] using (hΨ.tendsto (p, P)).comp hbot
    · simpa [Function.comp_def, hℓ] using (hΨ.tendsto (q, P + D)).comp htop

omit hD hW

/-- **The field along a line is as smooth as `W`.** -/
theorem contMDiff_lineContinuationField [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ∞ω}
    (hW : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)).tangent n
      fun z ↦ (⟨z, W z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (M × F))) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent n fun z ↦
      (⟨z, lineContinuationField C W P D z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)) := by
  have hg : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n
      fun z : M × ℝ ↦ (z.1, P + z.2 • D) :=
    contMDiff_fst.prodMk ((contMDiff_iff_contDiff.2
      (by fun_prop : ContDiff ℝ n fun t : ℝ ↦ P + t • D)).comp contMDiff_snd)
  have hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun t : ℝ ↦ C * t * (1 - t ^ 2) :=
    (by fun_prop : ContDiff ℝ n fun t : ℝ ↦ C * t * (1 - t ^ 2)).contMDiff
  -- The tangent bundle of `M × F` splits as a product, and the space component of the field along
  -- the line is the first factor of the split section on the line.
  have h₁ := contMDiff_fst.comp (contMDiff_equivTangentBundleProd.comp (hW.comp hg))
  have h₂ := (contMDiff_tangentBundle_mk_modelSpace contMDiff_id hv).comp
    (contMDiff_snd (M := M) (N := ℝ) (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ)))
  exact contMDiff_equivTangentBundleProd_symm.comp (h₁.prodMk h₂)

/-- **The line fields of a product field are constant continuation fields.** For the product of a
vector field `X` on `M` with any field `Y` on `F`, the field along every line is the continuation
field of the constant path at `X`. -/
theorem lineContinuationField_prodVectorField (X : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (Y : (b : F) → TangentSpace 𝓘(ℝ, F) b) (C : ℝ) (P D : F) :
    lineContinuationField C (Manifold.prodVectorField X Y) P D = constantContinuationField X C := by
  funext z
  refine Prod.ext ?_
    ((lineContinuationField_snd z).trans (constantContinuationField_snd X C z).symm)
  rw [lineContinuationField_fst, Manifold.prodVectorField_fst, constantContinuationField_fst]

end TauCeti
