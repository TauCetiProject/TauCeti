/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.CircleFamily.Torus
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Parameter derivatives of the fiberwise rescaling of families of tori

For finitely many positive period functions `p i, q i : B → ℝ_{>0}` on a manifold `B`, the
fiberwise rescaling `TauCeti.TorusFamily.rescale p IB q n` sends the torus `∀ i, AddCircle (p i b)`
over `b` to the torus `∀ i, AddCircle (q i b)`, rescaling each factor `[t]_(p i b) ↦
[(q i b / p i b) t]_(q i b)`. Since the rescaling factor depends on the base point, the derivative
of the rescaling in a base direction has a component along the fibers. This file computes it.

* **In normalized coordinates** the rescaling keeps the normalized angles, so it is the identity
  there, also to first order: the derivative of the normalization of `q` after the derivative of
  the rescaling is the derivative of the normalization of `p`
  (`TauCeti.TorusFamily.mfderiv_normalization_rescale_apply`).
* **On real representatives** `Q_p(b, t) = (b, ([t i]_(p i b))ᵢ)`
  (`TauCeti.TorusFamily.representative`), the rescaling is the map
  `R(b, t) = (b, ((q i b / p i b) t i)ᵢ)` (`TauCeti.TorusFamily.realRescale`), that is
  `rescale ∘ Q_p = Q_q ∘ R` (`TauCeti.TorusFamily.rescale_representative`). Its derivative at
  `(b, t)` sends a tangent vector `(v, s)` to

  `(v, ((q i b / p i b) s i + d(q i / p i)_b(v) t i)ᵢ)`

  (`TauCeti.TorusFamily.mfderiv_realRescale_apply`). The first term is the rescaling of the fiber
  direction by the constant factor of each fiber; the second is the base-direction term, which
  vanishes on the zero section `t = 0` and grows linearly with `t`. Through the representative
  maps, this is the derivative of the rescaling of the family
  (`TauCeti.TorusFamily.mfderiv_rescale_mfderiv_representative`). For `C¹` periods `Q_p` is a
  local diffeomorphism, so its derivative is invertible and this determines the derivative of
  `rescale`.

The real rescaling is the real normalization `(b, t) ↦ (b, (t i / p i b)ᵢ)` of `p` followed by
the inverse real normalization of `q`
(`TauCeti.TorusFamily.realNormalization_symm_comp_realNormalization`), so it is a `C^n`
diffeomorphism for `C^n` periods. The real rescalings satisfy the composition law
`R_(q, r) ∘ R_(p, q) = R_(p, r)` (`TauCeti.TorusFamily.realRescale_realRescale`) and commute with
base change (`TauCeti.TorusFamily.prodMap_realRescale`), so the chain rule carries these laws to
the derivatives. Only the differentiability of the periods at the base point is used, not their
smoothness. The derivatives do not depend on the smoothness index `n` with which the
normalizations and rescalings are bundled, and are stated for every `n`, including `n = 0`.

## Main definitions

* `TauCeti.TorusFamily.realRescale p q`: the rescaling `(b, t) ↦ (b, ((q i b / p i b) t i)ᵢ)` of
  real representatives.

## Main results

* `TauCeti.TorusFamily.rescale_representative`: the fiberwise rescaling on real representatives.
* `TauCeti.TorusFamily.realNormalization_symm_comp_realNormalization`: the real rescaling through
  the real normalizations.
* `TauCeti.TorusFamily.mfderiv_realRescale_apply`: the derivative of the real rescaling, with its
  base-direction term.
* `TauCeti.TorusFamily.mfderiv_rescale_mfderiv_representative`: the derivative of the fiberwise
  rescaling, read through the representative maps.
* `TauCeti.TorusFamily.mfderiv_normalization_rescale_apply`: in normalized coordinates the
  derivative of the fiberwise rescaling is the identity.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, second edition, Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (the angle variables of a family of invariant tori,
  whose periods vary with the action variables).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace TorusFamily

variable {B ι : Type*} (p q r : ι → B → PositivePeriod)

/-! ### The real rescaling -/

/-- The fiberwise rescaling read on real representatives: `(b, t) ↦ (b, ((q i b / p i b) t i)ᵢ)`.
It sends a real representative for the periods `p` of a point of the family of `p` to a real
representative for the periods `q` of its rescaling (`TorusFamily.rescale_representative`). -/
def realRescale (z : B × (ι → ℝ)) : B × (ι → ℝ) :=
  (z.1, fun i ↦ (q i z.1 : ℝ) / p i z.1 * z.2 i)

/-- The real rescaling multiplies each time coordinate by the ratio of the periods at the base
point. -/
theorem realRescale_apply (z : B × (ι → ℝ)) :
    realRescale p q z = (z.1, fun i ↦ (q i z.1 : ℝ) / p i z.1 * z.2 i) :=
  (rfl)

/-- The real rescaling keeps the base point. -/
@[simp]
theorem fst_realRescale (z : B × (ι → ℝ)) : (realRescale p q z).1 = z.1 := (rfl)

/-- The real rescaling multiplies each time coordinate by the ratio of the periods at the base
point. -/
@[simp]
theorem snd_realRescale (z : B × (ι → ℝ)) (i : ι) :
    (realRescale p q z).2 i = (q i z.1 : ℝ) / p i z.1 * z.2 i :=
  (rfl)

/-- Rescaling to the same periods is the identity. -/
@[simp]
theorem realRescale_self : realRescale p p = id :=
  funext fun z ↦ Prod.ext (rfl) (funext fun i ↦ by
    rw [snd_realRescale, div_self (p i z.1).property.ne', one_mul, id])

/-- Rescaling from `p` to `q` and then to `r` is the rescaling from `p` to `r`. -/
@[simp]
theorem realRescale_realRescale (z : B × (ι → ℝ)) :
    realRescale q r (realRescale p q z) = realRescale p r z :=
  Prod.ext (rfl) (funext fun i ↦ by
    simp only [snd_realRescale, fst_realRescale]
    field_simp [(q i z.1).property.ne'])

/-- The real rescaling commutes with base change: the real rescaling for the periods `p i ∘ f`
and `q i ∘ f` over `B'` covers the real rescaling for `p` and `q` along `f × id`. -/
theorem prodMap_realRescale {B' : Type*} (f : B' → B) (z : B' × (ι → ℝ)) :
    Prod.map f id (realRescale (fun i ↦ p i ∘ f) (fun i ↦ q i ∘ f) z) =
      realRescale p q (Prod.map f id z) :=
  (rfl)

/-- The fiberwise rescaling, read on real representatives, is the real rescaling: the class of
`t i` modulo `p i b` goes to the class of `(q i b / p i b) t i` modulo `q i b`. -/
@[simp]
theorem rescale_representative [Fintype ι] {EB HB : Type*} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) [TopologicalSpace B]
    [ChartedSpace HB B] (n : ℕ∞ω) (z : B × (ι → ℝ)) :
    rescale p IB q n (representative p z) = representative q (realRescale p q z) := by
  rw [representative_apply, rescale_mk, representative_apply]
  refine congrArg (mk z.1) (funext fun i ↦ ?_)
  rw [AddCircle.diffeomorphAddCircle_apply_mk, snd_realRescale]
  congr 1
  ring

/-! ### The derivative of the real rescaling -/

section Derivative

variable [Fintype ι] {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) [TopologicalSpace B] [ChartedSpace HB B]

/-- The real rescaling is `C^n` when the ratios `q i / p i` of the periods are. -/
theorem contMDiff_realRescale {n : ℕ∞ω}
    (hr : ∀ i, ContMDiff IB 𝓘(ℝ) n fun b ↦ (q i b : ℝ) / p i b) :
    ContMDiff (IB.prod 𝓘(ℝ, ι → ℝ)) (IB.prod 𝓘(ℝ, ι → ℝ)) n (realRescale p q) :=
  contMDiff_fst.prodMk (contMDiff_pi_module_iff.2 fun i ↦ ((hr i).comp contMDiff_fst).mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contMDiff.comp contMDiff_snd))

/-- For `C^n` periods, the real rescaling from `p` to `q` is the real normalization of `p`
followed by the inverse real normalization of `q`, so it is a `C^n` diffeomorphism. -/
theorem realNormalization_symm_comp_realNormalization {n : ℕ∞ω}
    (hp : ∀ i, ContMDiff IB 𝓘(ℝ) n (p i)) (hq : ∀ i, ContMDiff IB 𝓘(ℝ) n (q i)) :
    (realNormalization q IB hq).symm ∘ realNormalization p IB hp = realRescale p q :=
  funext fun z ↦ by
    rw [Function.comp_apply, realNormalization_apply, realNormalization_symm_apply,
      realRescale_apply]
    refine Prod.ext (rfl) (funext fun i ↦ ?_)
    ring

variable {p q IB}

/-- The time coordinate `t i` of the real rescaling is differentiable at a point over which the
ratio `q i / p i` of the periods is. -/
private theorem mdifferentiableAt_snd_realRescale {z : B × (ι → ℝ)} (i : ι)
    (hr : MDifferentiableAt IB 𝓘(ℝ) (fun b ↦ (q i b : ℝ) / p i b) z.1) :
    MDifferentiableAt (IB.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ)
      (fun z : B × (ι → ℝ) ↦ (q i z.1 : ℝ) / p i z.1 * z.2 i) z :=
  (hr.comp z mdifferentiableAt_fst).mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).mdifferentiableAt.comp z
      mdifferentiableAt_snd)

/-- The real rescaling is differentiable at a point over which the ratios `q i / p i` of the
periods are. -/
theorem mdifferentiableAt_realRescale {z : B × (ι → ℝ)}
    (hr : ∀ i, MDifferentiableAt IB 𝓘(ℝ) (fun b ↦ (q i b : ℝ) / p i b) z.1) :
    MDifferentiableAt (IB.prod 𝓘(ℝ, ι → ℝ)) (IB.prod 𝓘(ℝ, ι → ℝ)) (realRescale p q) z :=
  mdifferentiableAt_fst.prodMk
    (mdifferentiableAt_pi_space.2 fun i ↦ mdifferentiableAt_snd_realRescale i (hr i))

/-- **The derivative of the real rescaling.** At `(b, t)`, the derivative of
`(b, t) ↦ (b, ((q i b / p i b) t i)ᵢ)` sends `(v, s)` to
`(v, ((q i b / p i b) s i + d(q i / p i)_b(v) t i)ᵢ)`. The second term is the derivative in the base
direction `v` of the rescaling factor, times the time coordinate. -/
theorem mfderiv_realRescale_apply {z : B × (ι → ℝ)}
    (hr : ∀ i, MDifferentiableAt IB 𝓘(ℝ) (fun b ↦ (q i b : ℝ) / p i b) z.1)
    (w : TangentSpace (IB.prod 𝓘(ℝ, ι → ℝ)) z) :
    mfderiv (IB.prod 𝓘(ℝ, ι → ℝ)) (IB.prod 𝓘(ℝ, ι → ℝ)) (realRescale p q) z w =
      (w.1, fun i ↦ (q i z.1 : ℝ) / p i z.1 * w.2 i +
        mvfderiv IB (fun b ↦ (q i b : ℝ) / p i b) z.1 w.1 * z.2 i) := by
  have hs : MDifferentiableAt (IB.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, ι → ℝ)
      (fun z : B × (ι → ℝ) ↦ fun i ↦ (q i z.1 : ℝ) / p i z.1 * z.2 i) z :=
    mdifferentiableAt_pi_space.2 fun i ↦ mdifferentiableAt_snd_realRescale i (hr i)
  -- The `i`-th component of the derivative is the derivative of the `i`-th component, the product
  -- of the ratio of the periods, read on the base, with the `i`-th time coordinate.
  have hi : ∀ i, mfderiv (IB.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, ι → ℝ)
      (fun z : B × (ι → ℝ) ↦ fun i ↦ (q i z.1 : ℝ) / p i z.1 * z.2 i) z w i =
        (q i z.1 : ℝ) / p i z.1 * w.2 i +
          mvfderiv IB (fun b ↦ (q i b : ℝ) / p i b) z.1 w.1 * z.2 i := fun i ↦ by
    rw [← congrFun (mvfderiv_apply_eq_mfderiv_apply _ z w) i]
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).mvfderiv_comp_apply hs w
    rw [ContinuousLinearMap.proj_apply] at h
    rw [← h, Function.comp_def]
    simp only [ContinuousLinearMap.proj_apply]
    have hm := mvfderiv_comp_fst_mul_comp_snd_apply (h := fun t : ι → ℝ ↦ t i) (hr i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).mdifferentiableAt w
    beta_reduce at hm
    have hproj : mvfderiv 𝓘(ℝ, ι → ℝ) (fun t : ι → ℝ ↦ t i) z.2 w.2 = w.2 i :=
      (mvfderiv_eq_fderiv_apply _ _ _).trans (by
        rw [(hasFDerivAt_apply i z.2).fderiv]
        -- `ContinuousLinearMap.proj i` evaluates at `i` by definition. Its argument `w.2` lies in
        -- the tangent space of `ι → ℝ` only up to unfolding, so `ContinuousLinearMap.proj_apply`
        -- does not rewrite here.
        rfl)
    rw [hm]
    linear_combination (q i z.1 : ℝ) / p i z.1 * hproj
  rw [show realRescale p q = fun z ↦ (z.1, fun i ↦ (q i z.1 : ℝ) / p i z.1 * z.2 i) from
    funext (realRescale_apply p q), mfderiv_prodMk mdifferentiableAt_fst hs]
  exact Prod.ext (mfderiv_fst_apply z w) (funext hi)

end Derivative

/-! ### The derivative of the fiberwise rescaling -/

section Family

variable [Fintype ι] {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) [TopologicalSpace B] [ChartedSpace HB B]

variable {p q IB}

/-- **The derivative of the fiberwise rescaling.** Read through the real representative maps
`Q_p` and `Q_q`, the derivative of the rescaling from the periods `p` to the periods `q` sends the
image under `dQ_p` of a tangent vector `(v, s)` at `(b, t)` to the image under `dQ_q` of
`(v, ((q i b / p i b) s i + d(q i / p i)_b(v) t i)ᵢ)`. The fiber direction `s` is rescaled by the
ratio of the periods, and a base direction `v` acquires the fiber component
`(d(q i / p i)_b(v) t i)ᵢ`. -/
theorem mfderiv_rescale_mfderiv_representative (n : ℕ∞ω) {z : B × (ι → ℝ)}
    (hp : ∀ i, MDifferentiableAt IB 𝓘(ℝ) (p i) z.1)
    (hq : ∀ i, MDifferentiableAt IB 𝓘(ℝ) (q i) z.1)
    (w : TangentSpace (IB.prod 𝓘(ℝ, ι → ℝ)) z) :
    mfderiv (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
        (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) (rescale p IB q n) (representative p z)
        (mfderiv (IB.prod 𝓘(ℝ, ι → ℝ)) (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
          (representative p) z w) =
      mfderiv (IB.prod 𝓘(ℝ, ι → ℝ)) (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
        (representative q) (realRescale p q z)
        (w.1, fun i ↦ (q i z.1 : ℝ) / p i z.1 * w.2 i +
          mvfderiv IB (fun b ↦ (q i b : ℝ) / p i b) z.1 w.1 * z.2 i) := by
  have hr : ∀ i, MDifferentiableAt IB 𝓘(ℝ) (fun b ↦ (q i b : ℝ) / p i b) z.1 := fun i ↦
    ((contMDiff_subtypeVal (n := 1) _).mdifferentiableAt one_ne_zero |>.comp z.1 (hq i)).div
      (((contMDiff_subtypeVal (n := 1) _).mdifferentiableAt one_ne_zero).comp z.1 (hp i))
      (p i z.1).property.ne'
  have hcomp : rescale p IB q n ∘ representative p = representative q ∘ realRescale p q :=
    funext (rescale_representative p q IB n)
  -- Both sides are the derivative of `rescale ∘ Q_p = Q_q ∘ R` at `(b, t)`, by the chain rule.
  refine (mfderiv_comp_apply z (mdifferentiable_rescale p IB q n _)
    (mdifferentiableAt_representative IB hp) w).symm.trans
      ((congrArg (fun L : EB × (ι → ℝ) →L[ℝ] EB × (ι → ℝ) ↦ L w) (mfderiv_congr hcomp)).trans
        ((mfderiv_comp_apply z (mdifferentiableAt_representative IB hq)
          (mdifferentiableAt_realRescale hr) w).trans
            (congrArg _ (mfderiv_realRescale_apply hr w))))

/-- **In normalized coordinates the fiberwise rescaling has derivative the identity.** The
rescaling keeps the normalized angles, so the derivative of the normalization of `q`, after the
derivative of the rescaling from `p` to `q`, is the derivative of the normalization of `p`. -/
theorem mfderiv_normalization_rescale_apply (n : ℕ∞ω) (z : TorusFamily p)
    (v : TangentSpace (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) z) :
    mfderiv (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
        (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) (normalization q IB n)
        (rescale p IB q n z)
        (mfderiv (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
          (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) (rescale p IB q n) z v) =
      mfderiv (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
        (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) (normalization p IB n) z v := by
  -- Both sides are the derivative of `normalization q ∘ rescale = normalization p` at `z`.
  exact (mfderiv_comp_apply z (mdifferentiable_normalization q IB n _)
    (mdifferentiable_rescale p IB q n z) v).symm.trans
      (congrArg (fun L : EB × (ι → ℝ) →L[ℝ] EB × (ι → ℝ) ↦ L v)
        (mfderiv_congr (funext (normalization_rescale p IB q n))))

end Family

end TorusFamily

end TauCeti
