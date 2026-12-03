/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Symplectic.Annulus.CyclicAction
public import TauCeti.Geometry.Symplectic.Annulus.GeneratingFunction
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Global generating functions of twist maps of the strip

Let `F = (X, Y)` be a map of the plane, `C²` on a strip `ℝ × J` over an open interval `J`, which
*twists* there: `∂_y X` vanishes nowhere on the strip. For instance `F` is a lift of an
area-preserving twist diffeomorphism of the annulus `(ℝ / ℤ) × [0, 1]`, extended to an open collar
`J ⊇ [0, 1]`. This file shows that the twist coordinates `G(x, y) = (x, X(x, y))`
(`TauCeti.stripTwistCoord`) identify the strip with a *band* in the `(x, X)`-plane, and transports
functions on the strip, such as the generating function `S` of `TauCeti.stripGeneratingFunction`,
to functions on the whole band. When `F` preserves area and the line `y = 0`, the transport of
that generating function satisfies the generating equations everywhere on the band.

* Each vertical slice `t ↦ X(x, t)` has a derivative of constant sign on `J`, by Darboux's
  theorem, so it is strictly monotone or strictly antitone
  (`TauCeti.strictMonoOn_or_strictAntiOn_fst_slice`; for a twist of known sign,
  `TauCeti.strictMonoOn_fst_slice_of_pos` and `TauCeti.strictAntiOn_fst_slice_of_neg`), and `G` is
  injective on the strip (`TauCeti.injOn_stripTwistCoord`).
* For heights `c, d ∈ J`, `G` maps the closed strip `ℝ × [c, d]` onto the band between the two
  boundary graphs, `{(x, X) | X ∈ [X(x, c), X(x, d)]}`
  (`TauCeti.image_stripTwistCoord_preimage_snd_uIcc`). For `[c, d] = [0, 1]` this is the
  boundary-graph band of the twist map.
* With no twist hypothesis, the band `G(ℝ × J)` of a map `F` whose first component `X` is
  continuous on a strip over a compact set `J` is closed
  (`TauCeti.isClosed_image_stripTwistCoord_preimage_snd`). If `X` also commutes with a translation
  `(x, y) ↦ (x + a, y)`, `a ≠ 0`, there, such as `a = 1`, the displacement `X - x` is bounded on
  the band
  (`TauCeti.exists_forall_mem_image_stripTwistCoord_abs_sub_le`). These make the block of the bands
  of a chain of lifts compact on the diagonal quotient of the configuration space.
* By the inverse function theorem, `G` is a `C^n` local diffeomorphism on the open strip when `F`
  is `C^n`, `1 ≤ n` (`TauCeti.isLocalDiffeomorphOn_stripTwistCoord`), so the band `G(ℝ × J)` is
  open (`TauCeti.isOpen_image_stripTwistCoord`). Being injective, `G` is a `C^n` diffeomorphism
  from the strip onto that band (`IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn`), with inverse
  `Function.invFunOn G (ℝ × J)`.

The **band generating function** `S'(x, X) = S(G⁻¹(x, X))` of a function `S` on the strip
(`TauCeti.stripBandGeneratingFunction`) is then defined on an open neighbourhood of the closed
band. It recovers `S` through the twist coordinates
(`TauCeti.stripBandGeneratingFunction_stripTwistCoord`), and when `F` commutes with
`(x, y) ↦ (x + a, y)` on the strip and `S` is invariant under that translation, as for a lift of an
annulus map with `a = 1`, the band is invariant under the simultaneous translation
`(x, X) ↦ (x + a, X + a)` (`TauCeti.add_mem_image_stripTwistCoord_iff`) and `S'` is periodic with
period `(a, a)` on all of `ℝ × ℝ` (`TauCeti.periodic_stripBandGeneratingFunction`).

For `S` the generating function `TauCeti.stripGeneratingFunction F`, when `F` maps the line
`y = 0` into itself and preserves area on a sub-strip `ℝ × I` over an interval `I ⊆ J` containing
`0`, such as the whole strip `I = J` or the closed strip `I = [0, 1]` inside an open collar `J`:

* it satisfies the generating equations `∂₁ S'(x, X) = -y`, `∂₂ S'(x, X) = Y` at every point
  `(x, X) = G(x, y)` with `y ∈ I` (`TauCeti.hasFDerivAt_stripBandGeneratingFunction`), so it
  generates `F` on `ℝ × I` over the band `G(ℝ × I)`
  (`TauCeti.isStripGenerating_stripBandGeneratingFunction`), as the chain dictionary
  `TauCeti.exists_equiv_periodic_of_isStripGenerating` requires;
* it is `C^n` on the band when `F` is `C^(n + 1)`
  (`TauCeti.contDiffAt_stripBandGeneratingFunction`);
* it vanishes on the lower boundary graph `X = X(x, 0)`
  (`TauCeti.stripBandGeneratingFunction_stripTwistCoord_mk_zero`), which fixes its additive
  constant;
* `S` is invariant under `(x, y) ↦ (x + a, y)` on the strip when `F` commutes with it there
  (`TauCeti.stripGeneratingFunction_add_fst_of_mem`), so the band generating function is periodic;
* its derivative is differentiable on the band over the interior of `I` when `F` is `C²`
  (`TauCeti.differentiableAt_fderiv_stripBandGeneratingFunction`), and its second derivative there
  is
  `d²S'(v, w) = (X_x v₁ w₁ - v₁ w₂ - v₂ w₁ + Y_y v₂ w₂) / X_y`
  (`TauCeti.fderiv_fderiv_stripBandGeneratingFunction_apply`), so its mixed derivative
  `∂₁ ∂₂ S' = -1 / ∂_y X` has the sign opposite to that of the twist.

These are the global generating functions of the twist factors in the generating-function proof of
the Poincaré–Birkhoff theorem. With the convention `y = -∂₁ S'`, `Y = ∂₂ S'`, a positive twist
`(x, y) ↦ (x + c y, y)`, `c > 0`, has the generator `(X - x)² / (2c)`, with `∂₁ ∂₂ S' = -1 / c`.
More generally, the band generating function of the affine shear
`(x, y) ↦ (x + a + c y, y)` over the whole plane is `(X - x - a)² / (2c)`
(`TauCeti.stripBandGeneratingFunction_affineShear`). For `c ≠ 0` its source and target points
over `(x, X)` both have momentum `(X - x - a) / c`
(`TauCeti.stripGeneratingSource_affineShear_generatingFunction`,
`TauCeti.stripGeneratingTarget_affineShear_generatingFunction`).

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 4 (generating functions).
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Manifold Topology Interval

namespace TauCeti

variable {F : ℝ × ℝ → ℝ × ℝ} {J : Set ℝ}

/-! ### The twist coordinates on a strip -/

/-- Where `F = (X, Y)` twists at `(x, t)`, the vertical slice `s ↦ X(x, s)` has derivative the
twist `∂_y X(x, t)` at `t`. -/
private theorem hasDerivAt_fst_slice {x t : ℝ} (htwist : (fderiv ℝ F (x, t) (0, 1)).1 ≠ 0) :
    HasDerivAt (fun s ↦ (F (x, s)).1) (fderiv ℝ F (x, t) (0, 1)).1 t :=
  hasDerivAt_fst_slice_right <| differentiableAt_of_fderiv_ne_zero fun h ↦ htwist (by simp [h])

/-- On a strip `ℝ × J` over an interval `J`, where `F = (X, Y)` twists,
each vertical slice `t ↦ X(x, t)` is strictly monotone or strictly antitone on `J`: by Darboux's
theorem the twist `∂_y X` has constant sign along it. -/
theorem strictMonoOn_or_strictAntiOn_fst_slice (hJ : J.OrdConnected)
    (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0) (x : ℝ) :
    StrictMonoOn (fun t ↦ (F (x, t)).1) J ∨ StrictAntiOn (fun t ↦ (F (x, t)).1) J := by
  have hd (t : ℝ) (ht : t ∈ J) := hasDerivAt_fst_slice (htwist (x, t) (mem_preimage.2 ht))
  have hc : ContinuousOn (fun t ↦ (F (x, t)).1) J :=
    fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  have hd' (t : ℝ) (ht : t ∈ interior J) :=
    (hd t (interior_subset ht)).hasDerivWithinAt (s := interior J)
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hJ.convex
      (fun t ht ↦ (hd t ht).hasDerivWithinAt) (m := 0)
      (fun t ht ↦ htwist _ (mem_preimage.2 ht)) with h | h
  · exact .inr <| strictAntiOn_of_hasDerivWithinAt_neg hJ.convex hc hd'
      fun t ht ↦ h t (interior_subset ht)
  · exact .inl <| strictMonoOn_of_hasDerivWithinAt_pos hJ.convex hc hd'
      fun t ht ↦ h t (interior_subset ht)

/-- On a strip `ℝ × J` over an interval `J`, where `F = (X, Y)` twists positively, `∂_y X > 0`,
each vertical slice `t ↦ X(x, t)` is strictly increasing on `J`. -/
theorem strictMonoOn_fst_slice_of_pos (hJ : J.OrdConnected)
    (hpos : ∀ q ∈ Prod.snd ⁻¹' J, 0 < (fderiv ℝ F q (0, 1)).1) (x : ℝ) :
    StrictMonoOn (fun t ↦ (F (x, t)).1) J := by
  have hd (t : ℝ) (ht : t ∈ J) := hasDerivAt_fst_slice (hpos (x, t) (mem_preimage.2 ht)).ne'
  exact strictMonoOn_of_hasDerivWithinAt_pos hJ.convex
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    fun t ht ↦ hpos _ (mem_preimage.2 (interior_subset ht))

/-- On a strip `ℝ × J` over an interval `J`, where `F = (X, Y)` twists negatively, `∂_y X < 0`,
each vertical slice `t ↦ X(x, t)` is strictly decreasing on `J`. -/
theorem strictAntiOn_fst_slice_of_neg (hJ : J.OrdConnected)
    (hneg : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 < 0) (x : ℝ) :
    StrictAntiOn (fun t ↦ (F (x, t)).1) J := by
  have hd (t : ℝ) (ht : t ∈ J) := hasDerivAt_fst_slice (hneg (x, t) (mem_preimage.2 ht)).ne
  exact strictAntiOn_of_hasDerivWithinAt_neg hJ.convex
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    fun t ht ↦ hneg _ (mem_preimage.2 (interior_subset ht))

/-- On a strip `ℝ × J` over an interval `J`, where `F` twists, the twist coordinates
`(x, y) ↦ (x, X(x, y))` are injective. -/
theorem injOn_stripTwistCoord (hJ : J.OrdConnected)
    (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0) :
    InjOn (stripTwistCoord F) (Prod.snd ⁻¹' J) := by
  rintro ⟨x, s⟩ hs ⟨x', t⟩ ht h
  rw [stripTwistCoord_apply, stripTwistCoord_apply] at h
  obtain ⟨rfl, h⟩ := Prod.mk.inj h
  simp only [mem_preimage] at hs ht
  rcases strictMonoOn_or_strictAntiOn_fst_slice hJ htwist x with hm | ha
  · rw [hm.injOn hs ht h]
  · rw [ha.injOn hs ht h]

/-- **The boundary-graph band.** On a strip `ℝ × J` over an interval `J`, where `F = (X, Y)` twists,
the twist coordinates map the closed strip `ℝ × [c, d]`, for heights
`c, d ∈ J`, onto the band `{(x, X) | X ∈ [X(x, c), X(x, d)]}` between the two boundary graphs. -/
theorem image_stripTwistCoord_preimage_snd_uIcc (hJ : J.OrdConnected)
    (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0) {c d : ℝ} (hc : c ∈ J)
    (hd : d ∈ J) :
    stripTwistCoord F '' (Prod.snd ⁻¹' [[c, d]]) =
      {z | z.2 ∈ [[(F (z.1, c)).1, (F (z.1, d)).1]]} := by
  have hsub : [[c, d]] ⊆ J := hJ.uIcc_subset hc hd
  ext ⟨x, X⟩
  constructor
  · rintro ⟨⟨x', t⟩, ht, h⟩
    rw [stripTwistCoord_apply] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [mem_preimage] at ht
    rcases strictMonoOn_or_strictAntiOn_fst_slice hJ htwist x' with hm | ha
    · exact (hm.monotoneOn.mono hsub).mapsTo_uIcc ht
    · exact (ha.antitoneOn.mono hsub).mapsTo_uIcc ht
  · intro hX
    have hcont : ContinuousOn (fun t ↦ (F (x, t)).1) [[c, d]] := fun t ht ↦
      (hasDerivAt_fst_slice (htwist (x, t) (mem_preimage.2 (hsub ht)))).continuousAt
        |>.continuousWithinAt
    obtain ⟨t, ht, htX⟩ := intermediate_value_uIcc hcont hX
    exact ⟨(x, t), mem_preimage.2 ht, by simp [htX]⟩

/-- **The twist coordinates are a local diffeomorphism.** On a strip `ℝ × J` over an open set `J`,
where `F` is `C^n`, `1 ≤ n`, and twists, the twist coordinates `(x, y) ↦ (x, X(x, y))` are a `C^n`
local diffeomorphism. When `J` is an interval they are injective on the strip
(`TauCeti.injOn_stripTwistCoord`), so `IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn` makes them
a `C^n` diffeomorphism from the strip onto the open band, its image. -/
theorem isLocalDiffeomorphOn_stripTwistCoord {n : WithTop ℕ∞} (hn : 1 ≤ n) (hJ : IsOpen J)
    (hF : ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ n F q)
    (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0) :
    IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n (stripTwistCoord F) (Prod.snd ⁻¹' J) := by
  rintro ⟨q, hq⟩
  obtain ⟨e, -, he⟩ := exists_hasStrictFDerivAt_stripTwistCoord (hF q hq)
    (zero_lt_one.trans_le hn).ne' (htwist q hq)
  exact isLocalDiffeomorphAt_of_fderiv_eq
    (fun r hr ↦ (contDiffAt_stripTwistCoord (hF r hr)).contDiffWithinAt)
    (hJ.preimage continuous_snd) hq hn he.hasFDerivAt.fderiv.symm

/-- **The band is open.** On a strip `ℝ × J` over an open set `J`, where `F` is `C^n`, `1 ≤ n`, and
twists, the image `G(ℝ × J)` of the strip under the twist coordinates is open. -/
theorem isOpen_image_stripTwistCoord {n : WithTop ℕ∞} (hn : 1 ≤ n) (hJ : IsOpen J)
    (hF : ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ n F q)
    (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0) :
    IsOpen (stripTwistCoord F '' (Prod.snd ⁻¹' J)) :=
  (isLocalDiffeomorphOn_stripTwistCoord hn hJ hF htwist).isLocalHomeomorphOn.isOpen_image
    (hJ.preimage continuous_snd)

/-- The inverse of the twist coordinates on a strip over an open interval, where `F` is `C^n` and
twists, is `C^n` at every point of the band. -/
private theorem contDiffAt_invFunOn_stripTwistCoord {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hJ : IsOpen J) (hJc : J.OrdConnected) (hF : ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ n F q)
    (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0) {q : ℝ × ℝ}
    (hq : q ∈ Prod.snd ⁻¹' J) :
    ContDiffAt ℝ n (invFunOn (stripTwistCoord F) (Prod.snd ⁻¹' J)) (stripTwistCoord F q) := by
  have hS : IsOpen (Prod.snd ⁻¹' J : Set (ℝ × ℝ)) := hJ.preimage continuous_snd
  have hinj := injOn_stripTwistCoord hJc htwist
  have hd := isLocalDiffeomorphOn_stripTwistCoord hn hJ hF htwist
  exact (contMDiffOn_iff_contDiffOn.1 (hd.contMDiffOn_invFunOn hS hinj)).contDiffAt
    ((isOpen_image_stripTwistCoord hn hJ hF htwist).mem_nhds (mem_image_of_mem _ hq))

/-! ### The generating function on the band -/

/-- The **generating function on the twist band** of `F` over the strip `ℝ × J` with primitive
`S`: the function `S'(x, X) = S(x, y)` of the twist coordinates `(x, X) = (x, X(x, y))` of a point
`(x, y)` of the strip. For `S = TauCeti.stripGeneratingFunction F` this is the generating function
of an area-preserving `F` on the band; for the primitive `S` of `F*λ - λ` of a map which is exact
for a primitive `λ` of the area form, it is the generating function of that map. Its value off the
band is unspecified. -/
def stripBandGeneratingFunction (F : ℝ × ℝ → ℝ × ℝ) (J : Set ℝ) (S : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    ℝ :=
  S (invFunOn (stripTwistCoord F) (Prod.snd ⁻¹' J) z)

variable {S : ℝ × ℝ → ℝ}

theorem stripBandGeneratingFunction_def (z : ℝ × ℝ) :
    stripBandGeneratingFunction F J S z = S (invFunOn (stripTwistCoord F) (Prod.snd ⁻¹' J) z) :=
  (rfl)

/-- Where the twist coordinates are injective on the strip, the band generating function with
primitive `S` at `(x, X(x, y))` is `S(x, y)`. -/
theorem stripBandGeneratingFunction_stripTwistCoord
    (hinj : InjOn (stripTwistCoord F) (Prod.snd ⁻¹' J)) {q : ℝ × ℝ} (hq : q ∈ Prod.snd ⁻¹' J) :
    stripBandGeneratingFunction F J S (stripTwistCoord F q) = S q := by
  rw [stripBandGeneratingFunction_def, hinj.leftInvOn_invFunOn hq]

/-- The band generating function with primitive `TauCeti.stripGeneratingFunction F` vanishes on
the lower boundary graph `X = X(x, 0)`, the image of the line `y = 0` under the twist
coordinates. -/
theorem stripBandGeneratingFunction_stripTwistCoord_mk_zero
    (hinj : InjOn (stripTwistCoord F) (Prod.snd ⁻¹' J)) (h0 : 0 ∈ J) (x : ℝ) :
    stripBandGeneratingFunction F J (stripGeneratingFunction F) (stripTwistCoord F (x, 0)) =
      0 := by
  simpa using stripBandGeneratingFunction_stripTwistCoord (S := stripGeneratingFunction F) hinj
    (q := (x, 0)) (mem_preimage.2 h0)

/-- If the first component of `F` commutes at `q` with the translation `(x, y) ↦ (x + a, y)`, as it
does when `F` itself commutes with it, then the twist coordinates of `q + (a, 0)` are those of `q`
translated by `(a, a)`. -/
theorem stripTwistCoord_add_fst {a : ℝ} {q : ℝ × ℝ}
    (h : (F (q + (a, 0))).1 = (F q).1 + a) :
    stripTwistCoord F (q + (a, 0)) = stripTwistCoord F q + (a, a) := by
  ext <;> simp [h]

/-- **Periodicity of the band.** If the first component of `F` commutes on the strip `ℝ × J` with
the translation `(x, y) ↦ (x + a, y)`, as it does for a lift of an annulus map and `a = 1`, then the
band `G(ℝ × J)` of twist coordinates is invariant under the simultaneous translation
`(x, X) ↦ (x + a, X + a)`. -/
theorem add_mem_image_stripTwistCoord_iff {a : ℝ}
    (hFa : ∀ q ∈ Prod.snd ⁻¹' J, (F (q + (a, 0))).1 = (F q).1 + a) (z : ℝ × ℝ) :
    z + (a, a) ∈ stripTwistCoord F '' (Prod.snd ⁻¹' J) ↔
      z ∈ stripTwistCoord F '' (Prod.snd ⁻¹' J) := by
  refine ⟨fun ⟨q, hq, hqz⟩ ↦ ?_, fun ⟨q, hq, hqz⟩ ↦ ⟨q + (a, 0), by simpa using hq, ?_⟩⟩
  · have hq' : q - (a, 0) ∈ Prod.snd ⁻¹' J := by simpa using hq
    refine ⟨q - (a, 0), hq', add_right_cancel (b := (a, a)) ?_⟩
    rw [← stripTwistCoord_add_fst (hFa _ hq'), sub_add_cancel, hqz]
  · rw [stripTwistCoord_add_fst (hFa q hq), hqz]

/-- **The band over a compact strip is closed.** If the first component `X` of `F` is continuous on
the strip `ℝ × J` over a compact set `J`, such as a closed interval `[c, d]`, the image of that
strip under the twist coordinates `(x, y) ↦ (x, X(x, y))` is closed. The twist coordinates keep
the first coordinate, so near a point `(x, X)` the band is the image of the compact set
`[x - 1, x + 1] × J`. -/
theorem isClosed_image_stripTwistCoord_preimage_snd (hJ : IsCompact J)
    (hF : ContinuousOn (fun q ↦ (F q).1) (Prod.snd ⁻¹' J)) :
    IsClosed (stripTwistCoord F '' (Prod.snd ⁻¹' J)) := by
  have hG : ContinuousOn (stripTwistCoord F) (Prod.snd ⁻¹' J) := by
    rw [funext stripTwistCoord_apply]
    exact continuousOn_fst.prodMk hF
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  set K : Set (ℝ × ℝ) := Icc (z.1 - 1) (z.1 + 1) ×ˢ J
  have hK : IsCompact (stripTwistCoord F '' K) :=
    (isCompact_Icc.prod hJ).image_of_continuousOn (hG.mono fun q hq ↦ mem_preimage.2 hq.2)
  -- near `z` the band is the image of `K`, which is compact, hence closed
  set O : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioo (z.1 - 1) (z.1 + 1)
  have hO : IsOpen O := isOpen_Ioo.preimage continuous_fst
  have hzO : z ∈ O := mem_preimage.2 ⟨by linarith, by linarith⟩
  have hsub : O ∩ stripTwistCoord F '' (Prod.snd ⁻¹' J) ⊆ stripTwistCoord F '' K := by
    rintro _ ⟨hw, q, hq, rfl⟩
    rw [mem_preimage, stripTwistCoord_apply] at hw
    exact ⟨q, ⟨Ioo_subset_Icc_self hw, hq⟩, rfl⟩
  obtain ⟨q, hq, rfl⟩ := hK.isClosed.closure_subset_iff.2 hsub (hO.inter_closure ⟨hzO, hz⟩)
  exact ⟨q, mem_preimage.2 hq.2, rfl⟩

/-- **The band has bounded displacement.** If the first component `X` of `F = (X, Y)` is continuous
on the strip `ℝ × J` over a compact set `J` and commutes there with a translation
`(x, y) ↦ (x + a, y)`, `a ≠ 0`, as it does for a lift of an annulus map and `a = 1`, then the
displacement `X(x, y) - x` is bounded on the strip, so `|X - x| ≤ C` on the band of twist
coordinates for some `C`. -/
theorem exists_forall_mem_image_stripTwistCoord_abs_sub_le (hJ : IsCompact J)
    (hF : ContinuousOn (fun q ↦ (F q).1) (Prod.snd ⁻¹' J)) {a : ℝ} (ha : a ≠ 0)
    (hFa : ∀ q ∈ Prod.snd ⁻¹' J, (F (q + (a, 0))).1 = (F q).1 + a) :
    ∃ C, ∀ z ∈ stripTwistCoord F '' (Prod.snd ⁻¹' J), |z.2 - z.1| ≤ C := by
  have := isCompact_iff_compactSpace.1 hJ
  -- the displacement is periodic in `x` and jointly continuous with the height in compact `J`
  obtain ⟨C, hC⟩ := Function.Periodic.exists_bound_of_continuous_uncurry
    (f := fun (x : ℝ) (y : J) ↦ (F (x, y)).1 - x)
    (fun x ↦ funext fun y ↦ by
      have h := hFa (x, y) y.property
      simp only [Prod.mk_add_mk, add_zero] at h
      simp only [h]
      ring) ha
    ((hF.comp_continuous (f := fun p : ℝ × J ↦ ((p.1, (p.2 : ℝ)) : ℝ × ℝ)) (by fun_prop)
      fun p ↦ p.2.property).sub continuous_fst)
  refine ⟨C, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  simpa [stripTwistCoord_apply, Real.norm_eq_abs] using hC q.1 ⟨q.2, hq⟩

/-- **Periodicity of the band generating function.** If the first component of `F` commutes on the
strip `ℝ × J` with the translation `(x, y) ↦ (x + a, y)`, as it does for a lift of an annulus map
and `a = 1`, the twist coordinates are injective there and the primitive `S` is invariant under the
translation on the strip, then the band generating function is periodic with period `(a, a)` on
all of `ℝ × ℝ`: it is invariant under the simultaneous translation `(x, X) ↦ (x + a, X + a)` of the
band, and off the band, which is invariant under the translation
(`TauCeti.add_mem_image_stripTwistCoord_iff`), it takes the same unspecified value at `z` and
`z + (a, a)`. For the generating function of an area-preserving map, the invariance of `S` is
`TauCeti.stripGeneratingFunction_add_fst_of_mem`. -/
theorem periodic_stripBandGeneratingFunction (hinj : InjOn (stripTwistCoord F) (Prod.snd ⁻¹' J))
    {a : ℝ} (hFa : ∀ q ∈ Prod.snd ⁻¹' J, (F (q + (a, 0))).1 = (F q).1 + a)
    (hS : ∀ q ∈ Prod.snd ⁻¹' J, S (q + (a, 0)) = S q) :
    Periodic (stripBandGeneratingFunction F J S) (a, a) := by
  intro z
  by_cases hz : z ∈ stripTwistCoord F '' (Prod.snd ⁻¹' J)
  · obtain ⟨q, hq, rfl⟩ := hz
    have hqa : q + (a, 0) ∈ Prod.snd ⁻¹' J := by simpa using hq
    rw [← stripTwistCoord_add_fst (hFa q hq),
      stripBandGeneratingFunction_stripTwistCoord hinj hqa,
      stripBandGeneratingFunction_stripTwistCoord hinj hq, hS q hq]
  · rw [stripBandGeneratingFunction_def, stripBandGeneratingFunction_def,
      invFunOn_neg ((add_mem_image_stripTwistCoord_iff hFa z).not.2 hz), invFunOn_neg hz]

/-- Let `J` be an open interval containing `0`. If `F` commutes on the strip `ℝ × J` with the
translation `(x, y) ↦ (x + a, y)`, its generating function is invariant under that translation on
the strip: the vertical segment below a point of the strip lies in the open strip. -/
theorem stripGeneratingFunction_add_fst_of_mem (hJ : IsOpen J) (hJc : J.OrdConnected)
    (h0 : 0 ∈ J) {a : ℝ} (hFa : ∀ q ∈ Prod.snd ⁻¹' J, F (q + (a, 0)) = F q + (a, 0))
    {q : ℝ × ℝ} (hq : q ∈ Prod.snd ⁻¹' J) :
    stripGeneratingFunction F (q + (a, 0)) = stripGeneratingFunction F q :=
  stripGeneratingFunction_add_fst_of_eventuallyEq fun _ ht ↦
    eventually_of_mem ((hJ.preimage continuous_snd).mem_nhds (mem_preimage.2
      (hJc.uIcc_subset h0 (mem_preimage.1 hq) (uIoo_subset_uIcc_self ht)))) hFa

/-- **The generating equations on the band.** Let the twist coordinates be injective on the strip
`ℝ × J` over an open set `J`, and let `p = (x, y)` be a point of the strip at which `F = (X, Y)`
twists, such that `F` is `C²` along the segment from `(x, 0)` to `p`, maps `(x, 0)` to the line
`y = 0` and preserves area at the interior points of that segment. Then the band generating
function with primitive `TauCeti.stripGeneratingFunction F` has derivative `Y(p) dX - y dx` at
`(x, X(p))`: `∂₁ S'(x, X) = -y` and
`∂₂ S'(x, X) = Y(p)`. -/
theorem hasFDerivAt_stripBandGeneratingFunction (hJ : IsOpen J)
    (hinj : InjOn (stripTwistCoord F) (Prod.snd ⁻¹' J)) {p : ℝ × ℝ} (hp : p ∈ Prod.snd ⁻¹' J)
    (hF : ∀ t ∈ [[0, p.2]], ContDiffAt ℝ 2 F (p.1, t)) (hY : (F (p.1, 0)).2 = 0)
    (hdet : ∀ t ∈ uIoo 0 p.2, (fderiv ℝ F (p.1, t)).det = 1)
    (htwist : (fderiv ℝ F p (0, 1)).1 ≠ 0) :
    HasFDerivAt (stripBandGeneratingFunction F J (stripGeneratingFunction F))
      ((F p).2 • ContinuousLinearMap.snd ℝ ℝ ℝ - p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (stripTwistCoord F p) :=
  hasFDerivAt_of_eventuallyEq_stripGeneratingFunction hF hY hdet htwist <|
    eventually_of_mem ((hJ.preimage continuous_snd).mem_nhds hp) fun _ hq ↦
      stripBandGeneratingFunction_stripTwistCoord hinj hq

/-- **Band generating functions generate.** Let `F` twist, `∂_y X ≠ 0`, on a strip `ℝ × J` over
an open interval `J`, and let `I ⊆ J` be an interval containing `0` such that `F` is `C²` on
`ℝ × I`, preserves the area form `dx ∧ dy` there and maps the line `y = 0` into itself. Then the
band generating function over `J`, with primitive `TauCeti.stripGeneratingFunction F`, generates
`F` on `ℝ × I` over the band `G(ℝ × I)` of twist coordinates, in the sense of
`TauCeti.IsStripGenerating`. For `I = J` this is the whole band; for `I = [0, 1]` inside an open
collar `J`, only area preservation on the closed strip is needed, as for a lift of an
area-preserving map of the closed annulus extended to the collar by an arbitrary twist map. -/
theorem isStripGenerating_stripBandGeneratingFunction (hJ : IsOpen J) (hJc : J.OrdConnected)
    {I : Set ℝ} (hIJ : I ⊆ J) (hIc : I.OrdConnected) (h0 : (0 : ℝ) ∈ I)
    (hF : ∀ q ∈ Prod.snd ⁻¹' I, ContDiffAt ℝ 2 F q) (hY : ∀ x, (F (x, 0)).2 = 0)
    (hdet : ∀ q ∈ Prod.snd ⁻¹' I, (fderiv ℝ F q).det = 1)
    (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0) :
    IsStripGenerating (stripBandGeneratingFunction F J (stripGeneratingFunction F)) F
      (Prod.snd ⁻¹' I) (stripTwistCoord F '' (Prod.snd ⁻¹' I)) where
  mapsTo p hp := by simpa using mem_image_of_mem (stripTwistCoord F) hp
  surjOn _ := by simp
  hasFDerivAt p hp := by
    simpa using hasFDerivAt_stripBandGeneratingFunction hJ (injOn_stripTwistCoord hJc htwist)
      (hIJ hp) (fun _ ht ↦ hF _ (hIc.uIcc_subset h0 hp ht)) (hY p.1)
      (fun _ ht ↦ hdet _ (hIc.uIcc_subset h0 hp (uIoo_subset_uIcc_self ht))) (htwist p (hIJ hp))

/-- On a strip `ℝ × J` over an open interval `J` containing `0`, where `F` is `C^(n + 1)` and
twists, the band generating function with primitive `TauCeti.stripGeneratingFunction F` is `C^n`
at every point of the band. -/
theorem contDiffAt_stripBandGeneratingFunction {n : ℕ∞} (hJ : IsOpen J) (hJc : J.OrdConnected)
    (h0 : 0 ∈ J) (hF : ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ (n + 1) F q)
    (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0) {q : ℝ × ℝ}
    (hq : q ∈ Prod.snd ⁻¹' J) :
    ContDiffAt ℝ n (stripBandGeneratingFunction F J (stripGeneratingFunction F))
      (stripTwistCoord F q) := by
  have hn : 1 ≤ ((n + 1 : ℕ∞) : WithTop ℕ∞) := by simp
  have hinj := injOn_stripTwistCoord hJc htwist
  have hS : ContDiffAt ℝ n (stripGeneratingFunction F) q :=
    contDiffAt_stripGeneratingFunction fun t ht ↦
      hF _ (mem_preimage.2 (hJc.uIcc_subset h0 (mem_preimage.1 hq) ht))
  rw [← hinj.leftInvOn_invFunOn hq] at hS
  exact hS.comp _ ((contDiffAt_invFunOn_stripTwistCoord hn hJ hJc hF htwist hq).of_le (by simp))

/-- If `e (u, v) = (u, (A (u, v)).1)` for a linear map `A` of the plane with
`(A (0, 1)).1 ≠ 0`, then `e⁻¹ (a, b) = (a, (b - X_x a) / X_y)` in the notation `A = d(X, Y)`. -/
private theorem symm_apply_of_coe_eq_prod {A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ} {e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ}
    (he : (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp A))
    (htw : (A (0, 1)).1 ≠ 0) (v : ℝ × ℝ) :
    e.symm v = (v.1, (v.2 - (A (1, 0)).1 * v.1) / (A (0, 1)).1) := by
  set t := (v.2 - (A (1, 0)).1 * v.1) / (A (0, 1)).1
  have hA := A.apply_mk_eq_smul_add_smul v.1 t
  rw [e.symm_apply_eq, ← ContinuousLinearEquiv.coe_coe, he]
  ext
  · simp
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, hA, Prod.fst_add, Prod.smul_fst, smul_eq_mul, t]
    field_simp
    ring

/-- Over the interior of an interval `I ∋ 0` on which `F` preserves area, the derivative of the band
generating function is `Y dX - y dx`, read through the inverse `k` of the twist coordinates:
`dS'(z) = Y(k z) dX - (k z).2 dx` near every point of the band over the interior of `I`. -/
private theorem fderiv_stripBandGeneratingFunction_eventuallyEq (hJ : IsOpen J)
    (hJc : J.OrdConnected) {I : Set ℝ} (hIJ : I ⊆ J) (hIc : I.OrdConnected) (h0 : 0 ∈ I)
    (hF : ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ 2 F q) (hY : ∀ x, (F (x, 0)).2 = 0)
    (hdet : ∀ q ∈ Prod.snd ⁻¹' I, (fderiv ℝ F q).det = 1)
    (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0) {q : ℝ × ℝ}
    (hq : q ∈ Prod.snd ⁻¹' interior I) :
    fderiv ℝ (stripBandGeneratingFunction F J (stripGeneratingFunction F))
      =ᶠ[𝓝 (stripTwistCoord F q)]
      fun z ↦ (F (invFunOn (stripTwistCoord F) (Prod.snd ⁻¹' J) z)).2 •
          ContinuousLinearMap.snd ℝ ℝ ℝ -
        (invFunOn (stripTwistCoord F) (Prod.snd ⁻¹' J) z).2 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have hinj := injOn_stripTwistCoord hJc htwist
  have hiJ : interior I ⊆ J := interior_subset.trans hIJ
  have hband := (isOpen_image_stripTwistCoord one_le_two isOpen_interior
    (fun r hr ↦ hF r (hiJ hr)) (fun r hr ↦ htwist r (hiJ hr))).mem_nhds (mem_image_of_mem _ hq)
  filter_upwards [hband]
  rintro _ ⟨r, hr, rfl⟩
  have hseg : [[0, r.2]] ⊆ I := hIc.uIcc_subset h0 (interior_subset (mem_preimage.1 hr))
  have hd := hasFDerivAt_stripBandGeneratingFunction hJ hinj (hiJ hr)
    (fun t ht ↦ hF _ (mem_preimage.2 (hIJ (hseg ht)))) (hY r.1)
    (fun t ht ↦ hdet _ (mem_preimage.2 (hseg (uIoo_subset_uIcc_self ht)))) (htwist r (hiJ hr))
  rw [hd.fderiv, hinj.leftInvOn_invFunOn (hiJ hr)]

/-- **The derivative of the band generating function is differentiable.** On a strip `ℝ × J`
over an open interval `J`, let `F` be `C²` and twist, and let `I ⊆ J` be an interval containing
`0` on which `F` preserves area, with `F` mapping the line `y = 0` into itself. Then the derivative
of the band generating function `S'` is differentiable at every point of the band over the
interior of `I`: near it `dS'` is `Y dX - y dx`, read through the `C²` inverse of the twist
coordinates. -/
theorem differentiableAt_fderiv_stripBandGeneratingFunction (hJ : IsOpen J)
    (hJc : J.OrdConnected) {I : Set ℝ} (hIJ : I ⊆ J) (hIc : I.OrdConnected) (h0 : 0 ∈ I)
    (hF : ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ 2 F q) (hY : ∀ x, (F (x, 0)).2 = 0)
    (hdet : ∀ q ∈ Prod.snd ⁻¹' I, (fderiv ℝ F q).det = 1)
    (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0) {q : ℝ × ℝ}
    (hq : q ∈ Prod.snd ⁻¹' interior I) :
    DifferentiableAt ℝ (fderiv ℝ (stripBandGeneratingFunction F J (stripGeneratingFunction F)))
      (stripTwistCoord F q) := by
  rw [Filter.EventuallyEq.differentiableAt_iff
    (fderiv_stripBandGeneratingFunction_eventuallyEq hJ hJc hIJ hIc h0 hF hY hdet htwist hq)]
  have hqJ : q ∈ Prod.snd ⁻¹' J := hIJ (interior_subset (s := I) hq)
  have hk : DifferentiableAt ℝ (invFunOn (stripTwistCoord F) (Prod.snd ⁻¹' J))
      (stripTwistCoord F q) :=
    (contDiffAt_invFunOn_stripTwistCoord one_le_two hJ hJc hF htwist hqJ).differentiableAt
      two_ne_zero
  have hFk : DifferentiableAt ℝ F
      (invFunOn (stripTwistCoord F) (Prod.snd ⁻¹' J) (stripTwistCoord F q)) := by
    rw [(injOn_stripTwistCoord hJc htwist).leftInvOn_invFunOn hqJ]
    exact (hF q hqJ).differentiableAt two_ne_zero
  exact (((hFk.comp _ hk).snd).smul_const _).sub (hk.snd.smul_const _)

/-- **The Hessian of the band generating function.** On a strip `ℝ × J` over an open interval `J`,
let `F = (X, Y)` be `C²` and twist, and let `I ⊆ J` be an interval containing `0` on which `F`
preserves area, with `F` mapping the line `y = 0` into itself. Then at every point `(x, X(x, y))` of
the band with `y` in the interior of `I` the second derivative of the band generating function
`S'` is

`d²S'(v, w) = (X_x v₁ w₁ - v₁ w₂ - v₂ w₁ + Y_y v₂ w₂) / X_y`,

the derivatives of `F` being taken at `(x, y)`. In particular `∂₁ ∂₁ S' = X_x / X_y`, the mixed
derivative `∂₁ ∂₂ S' = -1 / X_y` has the sign opposite to the twist, and `∂₂ ∂₂ S' = Y_y / X_y`. -/
theorem fderiv_fderiv_stripBandGeneratingFunction_apply (hJ : IsOpen J) (hJc : J.OrdConnected)
    {I : Set ℝ} (hIJ : I ⊆ J) (hIc : I.OrdConnected) (h0 : 0 ∈ I)
    (hF : ∀ q ∈ Prod.snd ⁻¹' J, ContDiffAt ℝ 2 F q) (hY : ∀ x, (F (x, 0)).2 = 0)
    (hdet : ∀ q ∈ Prod.snd ⁻¹' I, (fderiv ℝ F q).det = 1)
    (htwist : ∀ q ∈ Prod.snd ⁻¹' J, (fderiv ℝ F q (0, 1)).1 ≠ 0) {q : ℝ × ℝ}
    (hq : q ∈ Prod.snd ⁻¹' interior I) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (stripBandGeneratingFunction F J (stripGeneratingFunction F)))
        (stripTwistCoord F q) v w =
      ((fderiv ℝ F q (1, 0)).1 * v.1 * w.1 - v.1 * w.2 - v.2 * w.1 +
        (fderiv ℝ F q (0, 1)).2 * v.2 * w.2) / (fderiv ℝ F q (0, 1)).1 := by
  set S := Prod.snd ⁻¹' J
  set G := stripTwistCoord F
  set k := invFunOn G S
  have hS : IsOpen S := hJ.preimage continuous_snd
  have hinj := injOn_stripTwistCoord hJc htwist
  have heq := fderiv_stripBandGeneratingFunction_eventuallyEq hJ hJc hIJ hIc h0 hF hY hdet htwist hq
  have hqI : q ∈ Prod.snd ⁻¹' I := interior_subset (s := I) hq
  have hqJ : q ∈ S := hIJ hqI
  -- The inverse `k` has derivative `e⁻¹` at `G q`, where `e` is the derivative of `G` at `q`.
  obtain ⟨e, he, hG⟩ :=
    exists_hasStrictFDerivAt_stripTwistCoord (hF q hqJ) two_ne_zero (htwist q hqJ)
  have hk : HasFDerivAt k (e.symm : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (G q) :=
    (hG.to_local_left_inverse (eventually_of_mem (hS.mem_nhds hqJ)
      fun _ hr ↦ hinj.leftInvOn_invFunOn hr)).hasFDerivAt
  have hkq : k (G q) = q := hinj.leftInvOn_invFunOn hqJ
  have hFq : HasFDerivAt F (fderiv ℝ F q) (k (G q)) := by
    rw [hkq]
    exact ((hF q hqJ).differentiableAt two_ne_zero).hasFDerivAt
  have hYk : HasFDerivAt (fun z ↦ (F (k z)).2)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ F q)).comp
        (e.symm : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)) (G q) :=
    (hasFDerivAt_snd.comp _ hFq).comp _ hk
  have hyk : HasFDerivAt (fun z ↦ (k z).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (e.symm : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)) (G q) :=
    hasFDerivAt_snd.comp _ hk
  have hD : HasFDerivAt (fun z ↦ (F (k z)).2 • ContinuousLinearMap.snd ℝ ℝ ℝ -
      (k z).2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ F q)).comp
        (e.symm : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) -
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (e.symm : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) (G q) :=
    (hYk.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)).sub
      (hyk.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ))
  rw [heq.fderiv_eq, hD.fderiv]
  -- Evaluate with `e⁻¹ v = (v₁, (v₂ - X_x v₁) / X_y)` and `X_x Y_y - X_y Y_x = 1`.
  have hdetq : (fderiv ℝ F q (1, 0)).1 * (fderiv ℝ F q (0, 1)).2 -
      (fderiv ℝ F q (1, 0)).2 * (fderiv ℝ F q (0, 1)).1 = 1 := by
    have h := hdet q hqI
    rwa [ContinuousLinearMap.det, LinearMap.det_finTwoProd] at h
  have htw := htwist q hqJ
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    symm_apply_of_coe_eq_prod he htw, ContinuousLinearMap.coe_snd']
  rw [(fderiv ℝ F q).apply_mk_eq_smul_add_smul v.1]
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
  field_simp
  linear_combination (-(v.1 * w.2)) * hdetq


/-! ### Affine shears -/

/-- **The band generating function of an affine shear.** The band generating function of the
affine shear `(x, y) ↦ (x + a + c y, y)` over the whole plane is
`S'(x, X) = (X - x - a)² / (2c)`. For `c ≠ 0` the shear twists everywhere; for `c = 0` both sides
are `0`, since the strip generating function `c y² / 2` vanishes and `x / 0 = 0`. For instance the
negative twist `(x, y) ↦ (x - (6y + 1) / 8, y)` (`a = -1 / 8`, `c = -3 / 4`) has the generator
`-(2/3) (x - X)² + (x - X) / 6 - 1 / 96`. -/
theorem stripBandGeneratingFunction_affineShear (a c : ℝ) (z : ℝ × ℝ) :
    stripBandGeneratingFunction (fun q : ℝ × ℝ ↦ (q.1 + a + c * q.2, q.2)) univ
        (stripGeneratingFunction fun q : ℝ × ℝ ↦ (q.1 + a + c * q.2, q.2)) z =
      (z.2 - z.1 - a) ^ 2 / (2 * c) := by
  obtain rfl | hc := eq_or_ne c 0
  · rw [stripBandGeneratingFunction_def, stripGeneratingFunction_affineShear]
    simp
  set F : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 + a + c * q.2, q.2)
  have hinj : InjOn (stripTwistCoord F) (Prod.snd ⁻¹' univ) := by
    rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    simp only [stripTwistCoord_apply, F, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simpa [hc] using h
  -- The point of the plane over `z` is `(z.1, (z.2 - z.1 - a) / c)`.
  have hz : stripTwistCoord F (z.1, (z.2 - z.1 - a) / c) = z := by
    ext
    · simp
    · simp only [stripTwistCoord_apply, F]
      field_simp
      ring
  calc stripBandGeneratingFunction F univ (stripGeneratingFunction F) z
      = stripBandGeneratingFunction F univ (stripGeneratingFunction F)
          (stripTwistCoord F (z.1, (z.2 - z.1 - a) / c)) := by
        rw [hz]
    _ = (z.2 - z.1 - a) ^ 2 / (2 * c) := by
        rw [stripBandGeneratingFunction_stripTwistCoord hinj (mem_preimage.2 (mem_univ _)),
          stripGeneratingFunction_affineShear]
        field_simp

/-- **The source point of an affine shear.** For `c ≠ 0`, the generator `(X - x - a)² / (2c)` of
the affine shear `(x, y) ↦ (x + a + c y, y)` has, over the positions `(x, X)`, the source point
`(x, (X - x - a) / c)`. -/
theorem stripGeneratingSource_affineShear_generatingFunction {a c : ℝ} (hc : c ≠ 0) (x X : ℝ) :
    stripGeneratingSource (fun z : ℝ × ℝ ↦ (z.2 - z.1 - a) ^ 2 / (2 * c)) (x, X) =
      (x, (X - x - a) / c) := by
  have h := hasFDerivAt_affineShear_generatingFunction (a := a) hc x ((X - x - a) / c)
  rw [show x + a + c * ((X - x - a) / c) = X by field_simp; ring] at h
  exact stripGeneratingSource_eq_of_hasFDerivAt h

/-- **The target point of an affine shear.** For `c ≠ 0`, the generator `(X - x - a)² / (2c)` of
the affine shear `(x, y) ↦ (x + a + c y, y)` has, over the positions `(x, X)`, the target point
`(X, (X - x - a) / c)`: the shear preserves the momentum. -/
theorem stripGeneratingTarget_affineShear_generatingFunction {a c : ℝ} (hc : c ≠ 0) (x X : ℝ) :
    stripGeneratingTarget (fun z : ℝ × ℝ ↦ (z.2 - z.1 - a) ^ 2 / (2 * c)) (x, X) =
      (X, (X - x - a) / c) := by
  have h := hasFDerivAt_affineShear_generatingFunction (a := a) hc x ((X - x - a) / c)
  rw [show x + a + c * ((X - x - a) / c) = X by field_simp; ring] at h
  exact stripGeneratingTarget_eq_of_hasFDerivAt h

end TauCeti
