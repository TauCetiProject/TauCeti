/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Normal.Bundle
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.VariationField
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Topology.VectorBundle.Riemannian.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# The exponential map along a vector field over a map

Let `N` be a Riemannian manifold, `f : M → N` a map and `ν` a vector field along `f`,
`ν x ∈ T_{f x} N`. This file studies the map

`E (x, r) = exp_{f x} (r ν x)`, `(x, r) ∈ M × ℝ`

(`TauCeti.Manifold.riemannianExpAlong`). Its domain consists of those `(x, r)` for which `r ν x`
is in the domain of the exponential map (`TauCeti.Manifold.riemannianExpAlongDomain`). It contains
`M × {0}`, where `E (x, 0) = f x` even if `N` has boundary or is not Hausdorff.

Now suppose `N` is Hausdorff and boundaryless. For a hypersurface with inclusion `f` and unit
normal field `ν`, `E` is
the normal exponential of the hypersurface, whose restriction to a neighbourhood of `M × {0}` gives
the Fermi coordinates. When `f` is a curve, `E` is the exponential variation of the curve along `ν`
(`TauCeti.Manifold.exponentialVariation`) with the parameters swapped.

Over an open set `S` of `M` on which `ν` is continuous, the part of the domain over `S` is open
(`TauCeti.Manifold.isOpen_inter_riemannianExpAlongDomain`), and `E` is `C^m` on it when `ν` is `C^m`
on `S` (`TauCeti.Manifold.contMDiffOn_riemannianExpAlong_of_contMDiffOn`).

The curves `r ↦ E (x, r)` are geodesics with initial velocity `ν x`
(`TauCeti.Manifold.totalSpaceMk_curveVelocity_riemannianExpAlong_zero`), so `dE(∂_r)` has the norm
of `ν x` (`TauCeti.Manifold.norm_mfderiv_riemannianExpAlong_inr`). The **Gauss lemma** along `f` is

`⟪dE(∂_r), dE(u, 0)⟫ = ⟪ν x, df u⟫` for `u ∈ T_x M`,

at every point `(x, r)` of the domain with `x` interior to `M`, when `ν` has constant norm near `x`
(`TauCeti.Manifold.inner_mfderiv_riemannianExpAlong`). If `ν x` is normal to `f` the right-hand side
vanishes (`TauCeti.Manifold.inner_mfderiv_riemannianExpAlong_eq_zero`): the geodesics issuing
orthogonally from a hypersurface with unit speed are orthogonal to its parallel hypersurfaces.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 5 (tubular neighbourhoods and Fermi coordinates) and Chapter 6 (the
  Gauss lemma).
* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 3.1.10.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {ν : (x : M) → TangentSpace J (f x)}

/-! ### The map and its domain -/

variable (J f ν) in
/-- **The exponential map along a vector field** `ν` over a map `f : M → N`:
`(x, r) ↦ exp_{f x} (r ν x)`. Outside `TauCeti.Manifold.riemannianExpAlongDomain` it takes the junk
value of `TauCeti.Manifold.riemannianExp`. -/
def riemannianExpAlong (p : M × ℝ) : N :=
  riemannianExp J N (f p.1) (p.2 • ν p.1)

variable (J f ν) in
/-- The natural domain of `TauCeti.Manifold.riemannianExpAlong`: the pairs `(x, r)` for which
`r ν x` lies in the domain of the exponential map at `f x`. -/
def riemannianExpAlongDomain : Set (M × ℝ) :=
  {p | p.2 • ν p.1 ∈ expDomain J N (f p.1)}

theorem riemannianExpAlong_def (p : M × ℝ) :
    riemannianExpAlong J f ν p = riemannianExp J N (f p.1) (p.2 • ν p.1) :=
  (rfl)

@[simp]
theorem mem_riemannianExpAlongDomain {p : M × ℝ} :
    p ∈ riemannianExpAlongDomain J f ν ↔ p.2 • ν p.1 ∈ expDomain J N (f p.1) :=
  Iff.rfl

/-- Reversing the field `ν` reverses the parameter `r`. -/
theorem riemannianExpAlong_neg (x : M) (r : ℝ) :
    riemannianExpAlong J f (fun x ↦ -ν x) (x, r) = riemannianExpAlong J f ν (x, -r) := by
  rw [riemannianExpAlong_def, riemannianExpAlong_def, smul_neg, neg_smul]

theorem mk_zero_mem_riemannianExpAlongDomain (x : M) :
    (x, (0 : ℝ)) ∈ riemannianExpAlongDomain J f ν := by
  simp

variable [J.Boundaryless]

/-- The slice of the domain over `x` is the maximal interval of the geodesic with initial velocity
`ν x`. -/
theorem mk_mem_riemannianExpAlongDomain_iff {x : M} {r : ℝ} :
    (x, r) ∈ riemannianExpAlongDomain J f ν ↔ r ∈ geodesicInterval J N (f x) (ν x) :=
  mem_geodesicInterval_iff_smul_mem_expDomain.symm

variable [T2Space N]

/-- The curves `r ↦ exp_{f x} (r ν x)` are the maximal geodesics with initial velocity `ν x`. -/
theorem riemannianExpAlong_mk (x : M) :
    (fun r ↦ riemannianExpAlong J f ν (x, r)) = maximalGeodesic J N (f x) (ν x) :=
  funext fun r ↦ riemannianExp_smul (f x) (ν x) r

omit [J.Boundaryless] [T2Space N] in
@[simp]
theorem riemannianExpAlong_mk_zero (x : M) : riemannianExpAlong J f ν (x, 0) = f x := by
  simp [riemannianExpAlong_def]

/-- The geodesic `r ↦ E (x, r)` starts at `f x` with velocity `ν x`. The equality is in the tangent
bundle, since the velocity is a tangent vector at `E (x, 0)`, which equals `f x` only
propositionally. -/
theorem totalSpaceMk_curveVelocity_riemannianExpAlong_zero (x : M) :
    (⟨riemannianExpAlong J f ν (x, 0),
      curveVelocity J (fun r ↦ riemannianExpAlong J f ν (x, r)) 0⟩ : TangentBundle J N) =
      ⟨f x, ν x⟩ := by
  have h := (isGeodesicCurveOnFrom_riemannianExp_smul (f x) (ν x)).initial_eq
  rw [curveVelocityWithin_of_mem_nhds
    (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)] at h
  exact (congrArg (fun γ : ℝ → N ↦ (⟨γ 0, curveVelocity J γ 0⟩ : TangentBundle J N))
    (funext fun r ↦ riemannianExpAlong_def (x, r))).trans h

variable [TopologicalSpace M]

/-- For a field `ν` continuous on an open set `S`, the part of the domain over `S` is open. -/
theorem isOpen_inter_riemannianExpAlongDomain {S : Set M} (hS : IsOpen S)
    (hν : ContinuousOn (fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N)) S) :
    IsOpen (Prod.fst ⁻¹' S ∩ riemannianExpAlongDomain J f ν) :=
  ((TauCeti.VectorBundle.continuous_smul ℝ V (TangentSpace J)).comp_continuousOn
    (continuous_snd.continuousOn.prodMk
      (hν.comp continuous_fst.continuousOn (mapsTo_preimage _ _)))).isOpen_inter_preimage
    (hS.preimage continuous_fst) isOpen_setOfPred_mem_expDomain

/-- For a continuous field `ν`, the domain is open. -/
theorem isOpen_riemannianExpAlongDomain
    (hν : Continuous fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N)) :
    IsOpen (riemannianExpAlongDomain J f ν) := by
  simpa only [preimage_univ, univ_inter] using
    isOpen_inter_riemannianExpAlongDomain isOpen_univ hν.continuousOn

variable [ChartedSpace H M]

/-- For a field `ν` which is `C^m` on a set `S`, the map `(x, r) ↦ exp_{f x} (r ν x)` is `C^m` on
the part of its domain over `S`. -/
theorem contMDiffOn_riemannianExpAlong_of_contMDiffOn {m : ℕ∞} {S : Set M}
    (hν : ContMDiffOn I J.tangent m (fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N)) S) :
    ContMDiffOn (I.prod 𝓘(ℝ)) J m (riemannianExpAlong J f ν)
      (Prod.fst ⁻¹' S ∩ riemannianExpAlongDomain J f ν) :=
  (contMDiffOn_riemannianExp_tangentBundle.of_le (mod_cast le_top)).comp
    (contMDiff_snd.contMDiffOn.smul_totalSpace (hν.comp contMDiff_fst.contMDiffOn
      ((mapsTo_preimage Prod.fst S).mono_left inter_subset_left))) fun _ hp ↦ hp.2

/-- For a `C^m` field `ν`, the map `(x, r) ↦ exp_{f x} (r ν x)` is `C^m` on its domain. -/
theorem contMDiffOn_riemannianExpAlong {m : ℕ∞}
    (hν : ContMDiff I J.tangent m fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N)) :
    ContMDiffOn (I.prod 𝓘(ℝ)) J m (riemannianExpAlong J f ν)
      (riemannianExpAlongDomain J f ν) := by
  simpa only [preimage_univ, univ_inter] using
    contMDiffOn_riemannianExpAlong_of_contMDiffOn hν.contMDiffOn (S := univ)

/-- For a field `ν` which is `C^m` at `x`, the map `(x, r) ↦ exp_{f x} (r ν x)` is `C^m` at the
points `(x, r)` of its domain over `x`. -/
theorem contMDiffAt_riemannianExpAlong {m : ℕ∞} {p : M × ℝ}
    (hν : ContMDiffAt I J.tangent m (fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N)) p.1)
    (hp : p ∈ riemannianExpAlongDomain J f ν) :
    ContMDiffAt (I.prod 𝓘(ℝ)) J m (riemannianExpAlong J f ν) p := by
  have hexp : ContMDiffAt J.tangent J m
      (fun z : TangentBundle J N ↦ riemannianExp J N z.proj z.snd)
      (⟨f p.1, p.2 • ν p.1⟩ : TangentBundle J N) :=
    (contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds hp)).of_le (mod_cast le_top)
  exact hexp.comp p (contMDiffAt_snd.smul_totalSpace (hν.comp p contMDiffAt_fst))

/-! ### The differential -/

/-- The differential of `E` on `∂_r` is the velocity of the geodesic `r ↦ E (x, r)`. -/
theorem mfderiv_riemannianExpAlong_inr {x : M} {r : ℝ}
    (hν : ContMDiffAt I J.tangent 1 (fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N)) x)
    (hp : (x, r) ∈ riemannianExpAlongDomain J f ν) :
    mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) (x, r) (0, (1 : ℝ)) =
      curveVelocity J (fun s ↦ riemannianExpAlong J f ν (x, s)) r := by
  have hE := (contMDiffAt_riemannianExpAlong (m := 1) hν hp).mdifferentiableAt one_ne_zero
  have hl : HasMFDerivAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun s : ℝ ↦ (x, s)) r
      (ContinuousLinearMap.inr ℝ E ℝ) :=
    (hasMFDerivAt_const x r).prodMk (hasMFDerivAt_id r)
  rw [curveVelocity_apply]
  exact (DFunLike.congr_fun (hE.hasMFDerivAt.comp r hl).mfderiv (1 : ℝ)).symm

/-- `|dE(∂_r)| = |ν x|`: the geodesic `r ↦ E (x, r)` has constant speed. -/
theorem norm_mfderiv_riemannianExpAlong_inr {x : M} {r : ℝ}
    (hν : ContMDiffAt I J.tangent 1 (fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N)) x)
    (hp : (x, r) ∈ riemannianExpAlongDomain J f ν) :
    ‖mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) (x, r) (0, (1 : ℝ))‖ = ‖ν x‖ := by
  have h (γ : ℝ → N) (hγ : γ = maximalGeodesic J N (f x) (ν x)) :
      ‖curveVelocity J γ r‖ = ‖ν x‖ := by
    rw [hγ]
    exact norm_curveVelocity_maximalGeodesic (mk_mem_riemannianExpAlongDomain_iff.1 hp)
  rw [mfderiv_riemannianExpAlong_inr hν hp]
  exact h _ (riemannianExpAlong_mk x)

/-- Along a curve `σ` in `M`, the variation field of the geodesics `t ↦ E (σ s, t)` has constant
inner product with the velocity of the geodesic `t ↦ E (σ 0, t)`, if `ν` has constant norm near
`σ 0`. -/
private theorem hasDerivAt_inner_variationField {σ : ℝ → M} (hσ : ContMDiffAt 𝓘(ℝ) I 2 σ 0)
    (hν : ContMDiff I J.tangent 2 fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N))
    (hnorm : ∀ᶠ y in 𝓝 (σ 0), ‖ν y‖ = ‖ν (σ 0)‖) {t : ℝ}
    (ht : t ∈ geodesicInterval J N (f (σ 0)) (ν (σ 0))) :
    HasDerivAt (fun t ↦ ⟪variationField J (fun s t ↦ riemannianExpAlong J f ν (σ s, t)) t,
      curveVelocity J (fun t ↦ riemannianExpAlong J f ν (σ 0, t)) t⟫_ℝ) 0 t := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 V (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hν1 := hν.of_le one_le_two
  let F : ℝ → ℝ → N := fun s t ↦ riemannianExpAlong J f ν (σ s, t)
  have hD := mk_mem_riemannianExpAlongDomain_iff.2 ht
  have hFC : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    have hl : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) 2 (fun z : ℝ × ℝ ↦ (σ z.1, z.2)) (0, t) :=
      (hσ.comp (0, t) contMDiffAt_fst).prodMk contMDiffAt_snd
    exact ContMDiffAt.comp (I := 𝓘(ℝ).prod 𝓘(ℝ)) (0, t)
      (contMDiffAt_riemannianExpAlong (m := 2) (hν (σ 0)) hD) hl
  -- All the geodesics have speed `‖ν (σ 0)‖`.
  have hspeed : (fun s ↦ ‖curveVelocity J (F s) t‖ ^ 2) =ᶠ[𝓝 0] fun _ ↦ ‖ν (σ 0)‖ ^ 2 := by
    have hmem : ∀ᶠ s in 𝓝 0, (σ s, t) ∈ riemannianExpAlongDomain J f ν :=
      (hσ.continuousAt.prodMk continuousAt_const).eventually
        ((isOpen_riemannianExpAlongDomain hν.continuous).mem_nhds hD)
    filter_upwards [hmem, hσ.continuousAt.eventually hnorm] with s hs hs'
    rw [← hs', ← norm_mfderiv_riemannianExpAlong_inr (hν1 (σ s)) hs,
      mfderiv_riemannianExpAlong_inr (hν1 (σ s)) hs]
  have h1 := (hasDerivAt_norm_sq_curveVelocity hFC).unique
    ((hasDerivAt_const (0 : ℝ) (‖ν (σ 0)‖ ^ 2)).congr_of_eventuallyEq hspeed)
  have hacc : acceleration (leviCivitaConnection J N) (F 0) t = 0 := by
    have h0 : F 0 = maximalGeodesic J N (f (σ 0)) (ν (σ 0)) := riemannianExpAlong_mk _
    rw [h0]
    exact acceleration_maximalGeodesic_eq_zero ht
  have h2 := hasDerivAt_inner_variationField_curveVelocity hFC
  rw [hacc, inner_zero_right, add_zero] at h2
  convert h2 using 1
  rw [variationField_def]
  exact ((mul_eq_zero.1 h1).resolve_left two_ne_zero).symm

/-- **The Gauss lemma along a map.** For a `C²` vector field `ν` along `f` whose norm is constant
near an interior point `x`, the map `E (x, r) = exp_{f x} (r ν x)` satisfies
`⟪dE(∂_r), dE(u, 0)⟫ = ⟪ν x, df u⟫` at every point `(x, r)` of its domain over `x`. -/
theorem inner_mfderiv_riemannianExpAlong {x : M} {r : ℝ} (hx : I.IsInteriorPoint x)
    (hν : ContMDiff I J.tangent 2 fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N))
    (hnorm : ∀ᶠ y in 𝓝 x, ‖ν y‖ = ‖ν x‖) (hp : (x, r) ∈ riemannianExpAlongDomain J f ν)
    (u : TangentSpace I x) :
    ⟪mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) (x, r) (0, (1 : ℝ)),
      mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) (x, r) (u, (0 : ℝ))⟫_ℝ =
      ⟪ν x, mfderiv I J f x u⟫_ℝ := by
  have hν1 := hν.of_le one_le_two
  -- Vary the geodesic `t ↦ E (x, t)` along a curve `σ` through `x` with velocity `u`.
  obtain ⟨σ, rfl, hσ, rfl⟩ := exists_contMDiffAt_curveVelocity_eq (n := 2) x hx u (0 : ℝ)
  let F : ℝ → ℝ → N := fun s t ↦ riemannianExpAlong J f ν (σ s, t)
  set T : Set ℝ := geodesicInterval J N (f (σ 0)) (ν (σ 0))
  -- The variation field is `dE(u, 0)`.
  have hV (t : ℝ) (ht : t ∈ T) : variationField J F t =
      mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) (σ 0, t)
        (curveVelocity I σ 0, (0 : ℝ)) := by
    have hE := (contMDiffAt_riemannianExpAlong (m := 1) (hν1 (σ 0))
      (mk_mem_riemannianExpAlongDomain_iff.2 ht)).mdifferentiableAt one_ne_zero
    have hl := (hasMFDerivAt_curveVelocity (hσ.mdifferentiableAt two_ne_zero)).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) t (0 : ℝ))
    rw [variationField_apply, curveVelocity_apply]
    refine (DFunLike.congr_fun (hE.hasMFDerivAt.comp (0 : ℝ) hl).mfderiv (1 : ℝ)).trans ?_
    exact congrArg (mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) (σ 0, t))
      (Prod.ext (one_smul ℝ (curveVelocity I σ 0)) rfl)
  have hr : r ∈ T := mk_mem_riemannianExpAlongDomain_iff.1 hp
  have hconst (t : ℝ) (ht : t ∈ T) := hasDerivAt_inner_variationField hσ hν hnorm ht
  have h := isOpen_geodesicInterval.is_const_of_deriv_eq_zero
    ordConnected_geodesicInterval.isPreconnected
    (fun t ht ↦ (hconst t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hconst t ht).deriv) hr zero_mem_geodesicInterval
  rw [mfderiv_riemannianExpAlong_inr (hν1 (σ 0)) hp, ← hV r hr, real_inner_comm]
  refine h.trans ((real_inner_comm _ _).trans ?_)
  -- At `r = 0` the velocity is `ν x` and the variation field is `df u`.
  have hf : MDifferentiableAt I J f (σ 0) :=
    ((contMDiff_proj (TangentSpace J)).comp hν1).mdifferentiable one_ne_zero (σ 0)
  have h1 (γ : ℝ → N) (hγ : γ = f ∘ σ) :
      (curveVelocity J γ 0 : V) = mfderiv I J f (σ 0) (curveVelocity I σ 0) := by
    subst hγ
    exact curveVelocity_map hf (hσ.mdifferentiableAt two_ne_zero)
  have hbase := riemannianExpAlong_mk_zero (J := J) (ν := ν) (σ 0)
  rw [variationField_def]
  exact inner_eq_of_totalSpaceMk_eq (F := V)
    (totalSpaceMk_curveVelocity_riemannianExpAlong_zero (σ 0))
    (congrArg₂ (fun (y : N) (v : V) ↦ (⟨y, v⟩ : TangentBundle J N)) hbase
      (h1 _ (funext fun s ↦ riemannianExpAlong_mk_zero (σ s))))

/-- **The Gauss lemma for normal geodesics.** If `ν` has constant norm near an interior point `x`
and `ν x` is normal to `f`, then `dE(∂_r)` is orthogonal to `dE(u, 0)` for every `u ∈ T_x M`, at
every point `(x, r)` of the domain of `E (x, r) = exp_{f x} (r ν x)`. -/
theorem inner_mfderiv_riemannianExpAlong_eq_zero {x : M} {r : ℝ} (hx : I.IsInteriorPoint x)
    (hν : ContMDiff I J.tangent 2 fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N))
    (hnorm : ∀ᶠ y in 𝓝 x, ‖ν y‖ = ‖ν x‖) (hperp : ν x ∈ orthogonalNormalSpace I J f x)
    (hp : (x, r) ∈ riemannianExpAlongDomain J f ν) (u : TangentSpace I x) :
    ⟪mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) (x, r) (0, (1 : ℝ)),
      mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) (x, r) (u, (0 : ℝ))⟫_ℝ = 0 := by
  rw [inner_mfderiv_riemannianExpAlong hx hν hnorm hp, real_inner_comm]
  exact mem_orthogonalNormalSpace_iff.1 hperp u

end TauCeti.Manifold
