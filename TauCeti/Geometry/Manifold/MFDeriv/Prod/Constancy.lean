/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.MFDeriv.Separation

/-!
# Maps of a product preserving the second coordinate, read off their differentials

Let `f : M × N → P × N` be a map of products. It *preserves the second coordinate* when
`(f p).2 = p.2` for every `p`, that is, when it maps every slice `M × {y}` into `P × {y}`.

* If `f` preserves the second coordinate, so does its differential at every point where `f` is
  differentiable: `(df_p w).2 = w.2` (`MDifferentiableAt.mfderiv_apply_snd_of_forall_snd_eq`). In
  particular `df_p` sends the horizontal vectors `(v, 0)` to vectors with vanishing second
  component.
* Conversely, over `ℝ`, if `M` is preconnected, `f` is differentiable, `df_p (v, 0)` has vanishing
  second component for every `p` and every `v`, and `f` preserves the second coordinate on a
  single slice `{x₀} × N`, then `f` preserves the second coordinate everywhere
  (`MDifferentiable.snd_apply_eq_of_mfderiv_apply_snd_eq_zero`): the second coordinate of `f`
  kills every horizontal tangent vector, so by `MDifferentiable.apply_eq_of_mfderiv_inl_eq_zero` it
  is constant along each slice `M × {y}` of the preconnected `M`, with the value `y` it takes at
  `x₀`.

For a self-map of the rectangle `[a, b] × [c, d]` the horizontal vectors are the multiples of
`∂_x`, so the converse says that a diffeomorphism equal to the identity on the left edge whose
pushforward of `∂_x` is everywhere horizontal maps every horizontal segment to itself. This gives
the horizontality condition in the description of the fibre of the map `f ↦ f_* ∂_x / |f_* ∂_x|`
in Smale's proof that the diffeomorphisms of the square equal to the identity near the boundary
form a contractible space.

Neither the condition on one slice nor the preconnectedness of `M` can be dropped. On `ℝ × ℝ` the
translation `(x, y) ↦ (x, y + 1)` has differential the identity, which preserves the second
component, but it moves every slice. If `M` is a discrete two-point space `{x₀, x₁}`, which has
only zero tangent vectors, the map equal to the identity on `{x₀} × ℝ` and to
`(x₁, y) ↦ (x₁, y + 1)` on `{x₁} × ℝ` moves the second slice.

## Main results

* `MDifferentiableAt.mfderiv_apply_snd_of_forall_snd_eq`: the differential of a map preserving
  the second coordinate preserves the second component of tangent vectors.
* `MDifferentiable.snd_apply_eq_of_mfderiv_apply_snd_eq_zero`: a differentiable map on `M × N`,
  with `M` preconnected, preserving the second coordinate on one slice `{x₀} × N` and whose
  differential sends horizontal vectors to vectors with vanishing second component, preserves the
  second coordinate.

## References

* S. Smale, *Diffeomorphisms of the 2-sphere*, Proc. Amer. Math. Soc. 10 (1959), 621–626,
  proof of Theorem B.
-/

public section

open scoped Manifold

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners 𝕜 F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]

/-- The differential of a map of products preserving the second coordinate preserves the second
component of tangent vectors: if `(f q).2 = q.2` for every `q`, then `(df_p w).2 = w.2`. -/
theorem MDifferentiableAt.mfderiv_apply_snd_of_forall_snd_eq {f : M × N → P × N} {p : M × N}
    (hf : MDifferentiableAt (I.prod J) (K.prod J) f p) (hsnd : ∀ q, (f q).2 = q.2)
    (w : TangentSpace (I.prod J) p) :
    (mfderiv (I.prod J) (K.prod J) f p w).2 = w.2 := by
  rw [← hf.mfderiv_snd_apply, show (fun q ↦ (f q).2) = Prod.snd from funext hsnd]
  exact TauCeti.mfderiv_snd_apply p w

end Field

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]

/-- **A map preserving the second coordinate on one slice, with horizontal derivatives having
vanishing second component, preserves the second coordinate.** Let `f : M × N → P × N` be
differentiable, with `M` preconnected. If `f` maps the slice `{x₀} × N` by `(f (x₀, y)).2 = y`, and
`df_p (v, 0)` has vanishing second component for every `p` and every `v`, then `(f p).2 = p.2` for
every `p`. -/
theorem MDifferentiable.snd_apply_eq_of_mfderiv_apply_snd_eq_zero [IsManifold I 1 M]
    [IsManifold J 1 N] [PreconnectedSpace M] {f : M × N → P × N}
    (hf : MDifferentiable (I.prod J) (K.prod J) f) {x₀ : M} (hx₀ : ∀ y, (f (x₀, y)).2 = y)
    (hzero : ∀ (p : M × N) (v : TangentSpace I p.1),
      (mfderiv (I.prod J) (K.prod J) f p (v, 0)).2 = 0)
    (p : M × N) : (f p).2 = p.2 :=
  -- The second coordinate `(f ·).2` kills every horizontal tangent vector, so it is constant along
  -- each slice `M × {y}`.
  ((mdifferentiable_snd.comp hf).apply_eq_of_mfderiv_inl_eq_zero
    (fun q v ↦ ((hf q).mfderiv_snd_apply (v, 0)).trans (hzero q v)) p.1 x₀ p.2).trans (hx₀ p.2)

end Real
