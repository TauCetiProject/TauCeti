/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# Vector fields related by a local isometry

Let `f : M → N` be a local Riemannian isometry and let `X`, `Y` be vector fields on `M` and `N` with
`df X = Y ∘ f`. Then `df (∇_v X) = ∇_{df v} Y`. This restates the naturality of the Levi-Civita
connection (`TauCeti.IsLocalRiemannianIsometry.mfderiv_leviCivitaConnection_mpullback`) without
pullbacks.

If `f : M → M` fixes `p`, has differential `-1` there and sends `X` to `-X`, then `∇X` vanishes at
`p`: for every `v`, the vector `∇_v X` is both `df (∇_v X)` and `-df (∇_v X)`.

## Main results

* `TauCeti.IsLocalRiemannianIsometry.mfderiv_leviCivitaConnection_of_mfderiv_eq`: a local isometry
  carries the covariant derivatives of a field to those of a related field.
* `TauCeti.IsLocalRiemannianIsometry.leviCivitaConnection_eq_zero_of_mfderiv_eq_neg`: a field
  reversed by an isometry with differential `-1` at `p` has vanishing covariant derivative at `p`.
-/

public section

open Bundle CovariantDerivative Manifold VectorField
open scoped ContDiff Manifold

namespace TauCeti.IsLocalRiemannianIsometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

section Related

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsManifold J 2 N] [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- **A local isometry carries covariant derivatives of related vector fields to each other**: if
`df X = Y ∘ f`, then `df (∇_v X) = ∇_{df v} Y`. -/
theorem mfderiv_leviCivitaConnection_of_mfderiv_eq {f : M → N}
    (hf : IsLocalRiemannianIsometry I J f) {X : Π x : M, TangentSpace I x}
    {Y : Π y : N, TangentSpace J y} (hXY : ∀ x, mfderiv I J f x (X x) = Y (f x)) {x : M}
    (hY : MDiffAt (T% Y) (f x)) (v : TangentSpace I x) :
    mfderiv I J f x (leviCivitaConnection I M X x v) =
      leviCivitaConnection J N Y (f x) (mfderiv I J f x v) := by
  have hX : mpullback I J f Y = X := by
    funext z
    rw [mpullback_apply, ← hXY z]
    exact (hf.isInvertible_mfderiv z).inverse_apply_self _
  rw [← hf.mfderiv_leviCivitaConnection_mpullback hY v, hX]

end Related

/-- **A vector field reversed by a reflection has vanishing covariant derivative at its centre.**
Let `f` be a local isometry of `M` with `f p = p` and `df_p = -1`, and let `X` be a vector field
with `df X = -X ∘ f`. Then `∇X = 0` at `p`. -/
theorem leviCivitaConnection_eq_zero_of_mfderiv_eq_neg {f : M → M}
    (hf : IsLocalRiemannianIsometry I I f) {p : M} (hp : f p = p)
    (hd : ∀ v : TangentSpace I p, mfderiv I I f p v = (-v : E)) {X : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) p) (hXf : ∀ x, mfderiv I I f x (X x) = -X (f x)) :
    leviCivitaConnection I M X p = 0 := by
  ext v
  have hX' : MDiffAt (T% X) (f p) := by rwa [hp]
  have h := hf.mfderiv_leviCivitaConnection_of_mfderiv_eq (Y := -X) hXf (x := p)
    (mdifferentiableAt_neg_section hX') v
  have hneg : leviCivitaConnection I M (-X) (f p) = -leviCivitaConnection I M X (f p) :=
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.neg hX'
  rw [hneg, neg_apply, hd, hd] at h
  -- All tangent spaces are the model space `E`, so the identity can be read there with `f p = p`.
  have h' : -(leviCivitaConnection I M X p v : E) =
      -(leviCivitaConnection I M X p (-v : E) : E) :=
    h.trans (congrArg (fun q ↦ -(leviCivitaConnection I M X q (-v : E) : E)) hp)
  have hself (a : E) (ha : a = -a) : a = 0 := by
    have h2 : (2 : ℝ) • a = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 ha
    simpa using h2
  exact hself _ ((neg_inj.1 h').trans (map_neg (leviCivitaConnection I M X p) v))

end TauCeti.IsLocalRiemannianIsometry
