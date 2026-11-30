/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.TriangleField
public import TauCeti.Geometry.Manifold.Morse.Boundary.TriangleHomotopy
import TauCeti.Geometry.Manifold.IntegralCurve.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The edge continuations of a triangle field

A triangle field `W` on `M × ℝ²` from `X₀` through `X₁` to `X₂` (`TauCeti.IsTriangleField`)
compares the composite of two continuations `f₀ ⇝ f₁ ⇝ f₂` with the direct continuation `f₀ ⇝ f₂`.
The three faces of the ordered triangle `0 ≤ v ≤ u ≤ 1` are invariant under its base flow, and over
each of them `W` restricts to a continuation field on `M × ℝ`. This file constructs these three
continuations from `W` itself and identifies their trajectories with the trajectories of `W` over
the faces, so that the continuation maps compared by the triangle homotopy are those of `W`.

**Fields along a line.** For a vector field `W` on `M × F`, with `F` a real normed space, and an
affine line `t ↦ P + t • D` in `F`, the field `TauCeti.lineContinuationField C W P D` on `M × ℝ`
has space component `W (x, P + t • D)` read in `M`, and time component `C t (1 - t²)`, the field of
the interval base. When the base component of `W` along the line is `C t (1 - t²) • D`, so that `W`
is tangent to `M × line`, the map `(x, t) ↦ (x, P + t • D)` carries the integral curves of the line
field exactly onto the integral curves of `W` running along the line
(`TauCeti.isMIntegralCurve_lineContinuationField_iff`). If moreover the trajectories of `W` through
the middle point `P + (1 / 2) • D` stay on the line, the middle-level slice of the continuation
trajectories of the line field from `(p, 0)` to `(q, 1)` is the set of points `x` through which a
trajectory of `W` runs from `(p, P)` to `(q, P + D)`
(`TauCeti.morseContinuationSlice_lineContinuationField_eq`). The line field is as smooth as `W`
(`TauCeti.contMDiff_lineContinuationField`).

**The three edges of a triangle field.** For a triangle field the base component is the field
`(C u (1 - u²), C v (1 - v²))`. Along the edge `v = 0`, read as `t ↦ (0, 0) + t • (1, 0)`, along
the edge `u = 1`, read as `t ↦ (1, 0) + t • (0, 1)`, and along the diagonal `u = v`, read as
`t ↦ (0, 0) + t • (1, 1)`, it is `C t (1 - t²)` times the direction of the edge. The base flow
preserves the three edges, so the line fields of these three edges are continuation fields:

* from `X₀` to `X₁` along the edge `v = 0`
  (`TauCeti.IsTriangleField.isContinuationField_bottomEdge`);
* from `X₁` to `X₂` along the edge `u = 1`
  (`TauCeti.IsTriangleField.isContinuationField_rightEdge`);
* from `X₀` to `X₂` along the diagonal (`TauCeti.IsTriangleField.isContinuationField_diagonal`).

Their continuation slices are read off the trajectories of `W`: those of the edge `v = 0` from `p`
to `q` are the points through which a trajectory of `W` runs from `(p, (0, 0))` to `(q, (1, 0))`
crossing the base at `(1 / 2, 0)` (`TauCeti.IsTriangleField.morseContinuationSlice_bottomEdge`), and
likewise for the edge `u = 1` (`TauCeti.IsTriangleField.morseContinuationSlice_rightEdge`). Along
the diagonal the continuation slice from `p` to `r` is the part of the triangle slice
`TauCeti.morseTriangleSlice W p r` over the midpoint `(1 / 2, 1 / 2)` of the level `u + v = 1`
(`TauCeti.IsTriangleField.morseContinuationSlice_diagonal`).

So, with `V₀₁`, `V₁₂` and `V₀₂` the three edge fields of `W`, the four kinds of ends in the
triangle identity of `TauCeti.morseBoundary_comp_morseDegreeOneMap_morseTriangleSlice_add_eq_iff`
are all trajectories of the single field `W`: the triangle trajectories broken at the source and at
the target, the pairs of trajectories of `W` over the edges `v = 0` and `u = 1` broken at the corner
`(1, 0)`, and the trajectories of `W` over the diagonal, which are the triangle trajectories of
orbit parameter `0`.

For the product field `(X x, -∇ h(b))` of a vector field `X` with the field of the triangle base,
every edge field is the continuation field of the constant path at `X`
(`TauCeti.lineContinuationField_prodVectorField`).

## Main definitions

* `TauCeti.lineContinuationField`: the continuation field on `M × ℝ` read off a field on `M × F`
  along an affine line of `F`.

## Main results

* `TauCeti.isMIntegralCurve_lineContinuationField_iff`: the integral curves of the line field are
  those of `W` along the line.
* `TauCeti.morseContinuationSlice_lineContinuationField_eq`: its continuation slices are read off
  the trajectories of `W`.
* `TauCeti.contMDiff_lineContinuationField`: the line field is as smooth as `W`.
* `TauCeti.IsTriangleField.isContinuationField_bottomEdge`,
  `TauCeti.IsTriangleField.isContinuationField_rightEdge`,
  `TauCeti.IsTriangleField.isContinuationField_diagonal`: the three edge fields of a triangle field
  are continuation fields.
* `TauCeti.IsTriangleField.morseContinuationSlice_bottomEdge`,
  `TauCeti.IsTriangleField.morseContinuationSlice_rightEdge`,
  `TauCeti.IsTriangleField.morseContinuationSlice_diagonal`: their continuation slices.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (composition of continuation maps, Lemma 4.3).
-/

public section

open Filter Set
open scoped ContDiff Gradient Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### The continuation field along a line -/

section Line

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

end Line

/-! ### The three edges of a triangle field -/

section Triangle

variable {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x} {C : ℝ}
  {W : (z : M × WithLp 2 (ℝ × ℝ)) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) z}

/-- Along an affine line `t ↦ P + t • D` of the base plane, the space component of the field along
the line is eventually the field `Y` along a filter `l` converging to `t₀`, when the points of the
line eventually lie in the triangle along `l` and `W` has space component `Y` near `P + t₀ • D`
within the triangle. -/
private theorem eventually_lineContinuationField_fst_eq {P D b₀ : WithLp 2 (ℝ × ℝ)} {t₀ : ℝ}
    {l : Filter ℝ} (hl : l ≤ 𝓝 t₀) (hmem : ∀ᶠ t in l, P + t • D ∈ triangleBase)
    (hb₀ : P + t₀ • D = b₀) {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hY : ∀ᶠ b in 𝓝[triangleBase] b₀, ∀ x, (W (x, b) : E × WithLp 2 (ℝ × ℝ)).1 = Y x) :
    ∀ᶠ t in l, ∀ x, (lineContinuationField C W P D (x, t) : E × ℝ).1 = Y x := by
  have hcont : Tendsto (fun t : ℝ ↦ P + t • D) l (𝓝 b₀) :=
    hb₀ ▸ ((continuous_const.add (continuous_id.smul continuous_const)).tendsto t₀).mono_left hl
  exact (tendsto_nhdsWithin_iff.2 ⟨hcont, hmem⟩).eventually hY

namespace IsTriangleField

variable (hW : IsTriangleField X₀ X₁ X₂ C W)
include hW

/-- The base component of a triangle field along the line `t ↦ (a, b) + t • (c, d)`, in
coordinates. -/
private theorem snd_toLp_add_smul_toLp (x : M) (a b c d t : ℝ) :
    (W (x, WithLp.toLp 2 (a, b) + t • WithLp.toLp 2 (c, d)) : E × WithLp 2 (ℝ × ℝ)).2 =
      WithLp.toLp 2 (C * (a + t * c) * (1 - (a + t * c) ^ 2),
        C * (b + t * d) * (1 - (b + t * d) ^ 2)) := by
  rw [hW.snd_eq, gradient_triangleBasePotential]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The base component of a triangle field along the edge `v = 0`. -/
private theorem snd_bottomEdge (x : M) (t : ℝ) :
    (W (x, WithLp.toLp 2 (0, 0) + t • WithLp.toLp 2 (1, 0)) : E × WithLp 2 (ℝ × ℝ)).2 =
      (C * t * (1 - t ^ 2)) • WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) := by
  rw [hW.snd_toLp_add_smul_toLp]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp

/-- The base component of a triangle field along the edge `u = 1`. -/
private theorem snd_rightEdge (x : M) (t : ℝ) :
    (W (x, WithLp.toLp 2 (1, 0) + t • WithLp.toLp 2 (0, 1)) : E × WithLp 2 (ℝ × ℝ)).2 =
      (C * t * (1 - t ^ 2)) • WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) := by
  rw [hW.snd_toLp_add_smul_toLp]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp

/-- The base component of a triangle field along the diagonal `u = v`. -/
private theorem snd_diagonal (x : M) (t : ℝ) :
    (W (x, WithLp.toLp 2 (0, 0) + t • WithLp.toLp 2 (1, 1)) : E × WithLp 2 (ℝ × ℝ)).2 =
      (C * t * (1 - t ^ 2)) • WithLp.toLp 2 ((1 : ℝ), (1 : ℝ)) := by
  rw [hW.snd_toLp_add_smul_toLp]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp

/-- **The edge `v = 0` carries a continuation from `X₀` to `X₁`.** The field of a triangle field
along the edge `v = 0` of the triangle, read as the line `t ↦ (0, 0) + t • (1, 0)`, is a
continuation field from `X₀` to `X₁` at the same rate. -/
theorem isContinuationField_bottomEdge :
    IsContinuationField X₀ X₁ C
      (lineContinuationField C W (WithLp.toLp 2 (0, 0)) (WithLp.toLp 2 (1, 0))) where
  snd_eq _ _ := rfl
  eventually_fst_eq_left := eventually_lineContinuationField_fst_eq nhdsWithin_le_nhds
    (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
      simp [ht.1.le, ht.2.le])
    (by simp) hW.eventually_fst_eq_source
  eventually_fst_eq_right := eventually_lineContinuationField_fst_eq nhdsWithin_le_nhds
    (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ by
      simp [ht.1.le, ht.2.le])
    (by simp) hW.eventually_fst_eq_corner

/-- **The edge `u = 1` carries a continuation from `X₁` to `X₂`.** The field of a triangle field
along the edge `u = 1` of the triangle, read as the line `t ↦ (1, 0) + t • (0, 1)`, is a
continuation field from `X₁` to `X₂` at the same rate. -/
theorem isContinuationField_rightEdge :
    IsContinuationField X₁ X₂ C
      (lineContinuationField C W (WithLp.toLp 2 (1, 0)) (WithLp.toLp 2 (0, 1))) where
  snd_eq _ _ := rfl
  eventually_fst_eq_left := eventually_lineContinuationField_fst_eq nhdsWithin_le_nhds
    (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
      simp [ht.1.le, ht.2.le])
    (by simp) hW.eventually_fst_eq_corner
  eventually_fst_eq_right := eventually_lineContinuationField_fst_eq nhdsWithin_le_nhds
    (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ by
      simp [ht.1.le, ht.2.le])
    (by simp [WithLp.ext_iff]) hW.eventually_fst_eq_sink

/-- **The diagonal carries a continuation from `X₀` to `X₂`.** The field of a triangle field along
the diagonal `u = v` of the triangle, read as the line `t ↦ (0, 0) + t • (1, 1)`, is a continuation
field from `X₀` to `X₂` at the same rate. -/
theorem isContinuationField_diagonal :
    IsContinuationField X₀ X₂ C
      (lineContinuationField C W (WithLp.toLp 2 (0, 0)) (WithLp.toLp 2 (1, 1))) where
  snd_eq _ _ := rfl
  eventually_fst_eq_left := eventually_lineContinuationField_fst_eq nhdsWithin_le_nhds
    (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
      simp [ht.1.le, ht.2.le])
    (by simp) hW.eventually_fst_eq_source
  eventually_fst_eq_right := eventually_lineContinuationField_fst_eq nhdsWithin_le_nhds
    (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ by
      simp [ht.1.le, ht.2.le])
    (by simp) hW.eventually_fst_eq_sink

/-- **Continuation trajectories along the edge `v = 0`.** The middle-level slice of the
continuation trajectories from `(p, 0)` to `(q, 1)` of the field of a triangle field along the edge
`v = 0` consists of the points `x` such that a trajectory of the triangle field through
`(x, (1 / 2, 0))` runs from `(p, (0, 0))` to `(q, (1, 0))`. -/
theorem morseContinuationSlice_bottomEdge (p q : M) :
    morseContinuationSlice
        (lineContinuationField C W (WithLp.toLp 2 (0, 0)) (WithLp.toLp 2 (1, 0))) p q =
      {x | ∃ γ : ℝ → M × WithLp 2 (ℝ × ℝ), IsMIntegralCurve γ W ∧
        γ 0 = (x, WithLp.toLp 2 (1 / 2, 0)) ∧ Tendsto γ atBot (𝓝 (p, WithLp.toLp 2 (0, 0))) ∧
          Tendsto γ atTop (𝓝 (q, WithLp.toLp 2 (1, 0)))} := by
  have h := morseContinuationSlice_lineContinuationField_eq (C := C) (by simp) hW.snd_bottomEdge
    (fun γ hγ hγ0 s ↦ ⟨(γ s).2.fst, ?_⟩) p q
  · simpa only [← WithLp.toLp_smul, ← WithLp.toLp_add,
      Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] using h
  -- The base flow preserves the edge `v = 0`.
  simp only [← WithLp.toLp_smul, ← WithLp.toLp_add,
      Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add] at hγ0
  have h₀ : (γ 0).2 ∈ triangleBase := by simp [hγ0]; norm_num
  have hs := (snd_triangleBaseFlow_eq_zero_iff C (s - 0) (z := (γ 0).2)
    (by simp [hγ0])).2 (by simp [hγ0])
  rw [← hW.snd_eq_triangleBaseFlow hγ h₀] at hs
  exact (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp [hs]))

/-- **Continuation trajectories along the edge `u = 1`.** The middle-level slice of the
continuation trajectories from `(q, 0)` to `(r, 1)` of the field of a triangle field along the edge
`u = 1` consists of the points `x` such that a trajectory of the triangle field through
`(x, (1, 1 / 2))` runs from `(q, (1, 0))` to `(r, (1, 1))`. -/
theorem morseContinuationSlice_rightEdge (q r : M) :
    morseContinuationSlice
        (lineContinuationField C W (WithLp.toLp 2 (1, 0)) (WithLp.toLp 2 (0, 1))) q r =
      {x | ∃ γ : ℝ → M × WithLp 2 (ℝ × ℝ), IsMIntegralCurve γ W ∧
        γ 0 = (x, WithLp.toLp 2 (1, 1 / 2)) ∧ Tendsto γ atBot (𝓝 (q, WithLp.toLp 2 (1, 0))) ∧
          Tendsto γ atTop (𝓝 (r, WithLp.toLp 2 (1, 1)))} := by
  have h := morseContinuationSlice_lineContinuationField_eq (C := C) (by simp) hW.snd_rightEdge
    (fun γ hγ hγ0 s ↦ ⟨(γ s).2.snd, ?_⟩) q r
  · simpa only [← WithLp.toLp_smul, ← WithLp.toLp_add,
      Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] using h
  -- The base flow preserves the edge `u = 1`.
  simp only [← WithLp.toLp_smul, ← WithLp.toLp_add,
      Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] at hγ0
  have h₀ : (γ 0).2 ∈ triangleBase := by simp [hγ0]; norm_num
  have hs := (fst_triangleBaseFlow_eq_one_iff C (s - 0) (z := (γ 0).2)
    (by simp [hγ0])).2 (by simp [hγ0])
  rw [← hW.snd_eq_triangleBaseFlow hγ h₀] at hs
  exact (WithLp.ext_iff 2).2 (Prod.ext (by simp [hs]) (by simp))

/-- **Continuation trajectories along the diagonal are triangle trajectories.** The middle-level
slice of the continuation trajectories from `(p, 0)` to `(r, 1)` of the field of a triangle field
along the diagonal consists of the points `x` such that `(x, (1 / 2, 1 / 2))` lies on the slice
`TauCeti.morseTriangleSlice W p r` of the triangle trajectories: these are the triangle
trajectories whose base orbit is the diagonal. -/
theorem morseContinuationSlice_diagonal (p r : M) :
    morseContinuationSlice
        (lineContinuationField C W (WithLp.toLp 2 (0, 0)) (WithLp.toLp 2 (1, 1))) p r =
      (fun x ↦ (x, WithLp.toLp 2 (1 / 2, 1 / 2))) ⁻¹' morseTriangleSlice W p r := by
  have h := morseContinuationSlice_lineContinuationField_eq (C := C) (by simp) hW.snd_diagonal
    (fun γ hγ hγ0 s ↦ ⟨(γ s).2.fst, ?_⟩) p r
  · rw [h]
    ext x
    simp only [← WithLp.toLp_smul, ← WithLp.toLp_add,
        Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, zero_add,
      mem_ofPred_eq, mem_preimage, mem_morseTriangleSlice]
    exact ⟨fun hx ↦ ⟨by simp; norm_num, by norm_num, hx⟩, fun hx ↦ hx.2.2⟩
  -- The base flow preserves the diagonal.
  simp only [← WithLp.toLp_smul, ← WithLp.toLp_add,
      Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, zero_add] at hγ0
  have h₀ : (γ 0).2 ∈ triangleBase := by simp [hγ0]; norm_num
  have hs := (fst_triangleBaseFlow_eq_snd_iff C (s - 0) (z := (γ 0).2)
    (by simp [hγ0]; norm_num) (by simp [hγ0]; norm_num)).2 (by simp [hγ0])
  rw [← hW.snd_eq_triangleBaseFlow hγ h₀] at hs
  exact (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp [hs]))

end IsTriangleField

end Triangle

end TauCeti
