/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Along
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Norm
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Immersion.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Immersion.LevelSet
import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# The metric in normal coordinates of a hypersurface

Let `f : M → N` be a map into a boundaryless Riemannian manifold, `ν` a smooth unit normal field
along `f`, and `E (x, r) = exp_{f x} (r ν x)` the normal exponential
(`TauCeti.Manifold.riemannianExpAlong`). For every `r` the parallel map `x ↦ E (x, r)` pulls the
metric of `N` back to a symmetric bilinear form on `T_x M`,

`h_r(u, w) = ⟪dE(u, 0), dE(w, 0)⟫` at `(x, r)`

(`TauCeti.Manifold.normalCoordinateForm`). This file proves, at the points `(x, r)` of the domain
of `E`:

* `E* g = dr² + h_r`, that is `⟪dE(u, a), dE(w, b)⟫ = a b + h_r(u, w)`
  (`TauCeti.Manifold.inner_mfderiv_riemannianExpAlong_eq_mul_add`);
* `h_r` is positive definite where `dE` is injective
  (`TauCeti.Manifold.normalCoordinateForm_self_pos`), and `h_0` is the form induced by `f`
  (`TauCeti.Manifold.normalCoordinateForm_zero`);
* `h_r` depends smoothly on `(x, r)` (`TauCeti.Manifold.contMDiffOn_normalCoordinateForm`);
* `∂_r h_r = -2 ⟪B(u, w), ν⟫` at `r = 0`, for the second fundamental form `B` of `f`
  (`TauCeti.Manifold.hasDerivAt_normalCoordinateForm_zero`). If `f` takes values in a level set of
  `ρ` and `ν = grad ρ / |grad ρ|`, this is `2 Hess ρ(df u, df w) / |grad ρ|`
  (`TauCeti.Manifold.hasDerivAt_normalCoordinateForm_zero_normalize_mgradient`).

If `f` is a hypersurface and `E` a diffeomorphism from a neighbourhood of `M × {0}` onto its image,
this is the expression of the metric of `N` in Fermi coordinates. No injectivity and no condition on
the codimension is needed for the statements here.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 5 (tubular neighbourhoods and Fermi coordinates), Chapter 6 (the Gauss
  lemma) and Chapter 8 (the Weingarten equation).
* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Proposition 11.2.2.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
  {f : M → N} {ν : (x : M) → TangentSpace J (f x)}

/-! ### The form -/

variable (I J f ν) in
/-- The **metric in normal coordinates** `h_r` at `x`, for `p = (x, r)`: the pullback of the metric
of `N` along the parallel map `x ↦ E (x, r) = exp_{f x} (r ν x)`, a bilinear form on `T_x M`. On the
domain of `E` it is `h_r(u, w) = ⟪dE(u, 0), dE(w, 0)⟫`
(`TauCeti.Manifold.normalCoordinateForm_apply_eq_inner_mfderiv`). -/
def normalCoordinateForm (p : M × ℝ) : TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ :=
  let L : TangentSpace I p.1 →L[ℝ] TangentSpace J (riemannianExpAlong J f ν p) :=
    mfderiv I J (fun x ↦ riemannianExpAlong J f ν (x, p.2)) p.1
  (ContinuousLinearMap.precomp ℝ L).comp ((innerSL ℝ).comp L)

/-- The metric in normal coordinates is the form induced by the parallel map `x ↦ E (x, r)`. -/
theorem normalCoordinateForm_apply (p : M × ℝ) (u w : TangentSpace I p.1) :
    normalCoordinateForm I J f ν p u w =
      ⟪mfderiv I J (fun x ↦ riemannianExpAlong J f ν (x, p.2)) p.1 u,
        mfderiv I J (fun x ↦ riemannianExpAlong J f ν (x, p.2)) p.1 w⟫_ℝ :=
  (rfl)

/-- The metric in normal coordinates is symmetric. -/
theorem normalCoordinateForm_comm (p : M × ℝ) (u w : TangentSpace I p.1) :
    normalCoordinateForm I J f ν p u w = normalCoordinateForm I J f ν p w u := by
  rw [normalCoordinateForm_apply, normalCoordinateForm_apply, real_inner_comm]

/-- The metric in normal coordinates is positive semidefinite. -/
theorem normalCoordinateForm_self_nonneg (p : M × ℝ) (u : TangentSpace I p.1) :
    0 ≤ normalCoordinateForm I J f ν p u u := by
  rw [normalCoordinateForm_apply]
  exact real_inner_self_nonneg

variable [J.Boundaryless] [T2Space N]

/-- The metric in normal coordinates at `r = 0` is the form induced by `f`: `h_0 = f* g`. -/
theorem normalCoordinateForm_zero (x : M) (u w : TangentSpace I x) :
    normalCoordinateForm I J f ν (x, 0) u w = ⟪mfderiv I J f x u, mfderiv I J f x w⟫_ℝ := by
  rw [normalCoordinateForm_apply]
  have h : (fun x ↦ riemannianExpAlong J f ν (x, 0)) = f := funext riemannianExpAlong_mk_zero
  have key (φ : M → N) (hφ : φ = f) : ⟪mfderiv I J φ x u, mfderiv I J φ x w⟫_ℝ =
      ⟪mfderiv I J f x u, mfderiv I J f x w⟫_ℝ := by
    subst hφ
    rfl
  exact key _ h

/-- On the domain of `E`, the differential of the parallel map `x ↦ E (x, r)` is `u ↦ dE(u, 0)`. -/
theorem mfderiv_riemannianExpAlong_inl {p : M × ℝ}
    (hν : ContMDiff I J.tangent 1 fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N))
    (hp : p ∈ riemannianExpAlongDomain J f ν) (u : TangentSpace I p.1) :
    mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) p (u, (0 : ℝ)) =
      mfderiv I J (fun x ↦ riemannianExpAlong J f ν (x, p.2)) p.1 u := by
  have hE := (contMDiffAt_riemannianExpAlong (m := 1) hν hp).mdifferentiableAt one_ne_zero
  have hl : HasMFDerivAt I (I.prod 𝓘(ℝ)) (fun x : M ↦ (x, p.2)) p.1
      (ContinuousLinearMap.inl ℝ E ℝ) :=
    (hasMFDerivAt_id p.1).prodMk (hasMFDerivAt_const p.2 p.1)
  exact (DFunLike.congr_fun (hE.hasMFDerivAt.comp p.1 hl).mfderiv u).symm

/-- On the domain of `E`, the metric in normal coordinates is `h_r(u, w) = ⟪dE(u, 0), dE(w, 0)⟫`. -/
theorem normalCoordinateForm_apply_eq_inner_mfderiv {p : M × ℝ}
    (hν : ContMDiff I J.tangent 1 fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N))
    (hp : p ∈ riemannianExpAlongDomain J f ν) (u w : TangentSpace I p.1) :
    normalCoordinateForm I J f ν p u w =
      ⟪mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) p (u, (0 : ℝ)),
        mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) p (w, (0 : ℝ))⟫_ℝ := by
  rw [mfderiv_riemannianExpAlong_inl hν hp, mfderiv_riemannianExpAlong_inl hν hp,
    normalCoordinateForm_apply]

/-- The metric in normal coordinates is positive definite where the differential of `E` is
injective, in particular on the source of a normal tube. -/
theorem normalCoordinateForm_self_pos {p : M × ℝ}
    (hν : ContMDiff I J.tangent 1 fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N))
    (hp : p ∈ riemannianExpAlongDomain J f ν)
    (hinj : Function.Injective (mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) p))
    {u : TangentSpace I p.1} (hu : u ≠ 0) : 0 < normalCoordinateForm I J f ν p u u := by
  rw [normalCoordinateForm_apply_eq_inner_mfderiv hν hp]
  refine real_inner_self_pos.2 fun h ↦ hu ?_
  exact congrArg Prod.fst (hinj (h.trans (map_zero _).symm))

/-- **The metric in normal coordinates.** Let `ν` be a `C²` field along `f`, of norm one near an
interior point `x` of `M` and normal to `f` at `x`. At every point `(x, r)` of the domain of
`E (x, r) = exp_{f x} (r ν x)` the pullback of the metric of `N` along `E` is `dr² + h_r`:
`⟪dE(u, a), dE(w, b)⟫ = a b + h_r(u, w)`. -/
theorem inner_mfderiv_riemannianExpAlong_eq_mul_add {p : M × ℝ} (hx : I.IsInteriorPoint p.1)
    (hν : ContMDiff I J.tangent 2 fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N))
    (hν1 : ∀ᶠ y in 𝓝 p.1, ‖ν y‖ = 1) (hperp : ν p.1 ∈ orthogonalNormalSpace I J f p.1)
    (hp : p ∈ riemannianExpAlongDomain J f ν) (u w : TangentSpace I p.1) (a b : ℝ) :
    ⟪mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) p (u, a),
      mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) p (w, b)⟫_ℝ =
      a * b + normalCoordinateForm I J f ν p u w := by
  have hν' := hν.of_le one_le_two
  have hgauss := inner_mfderiv_riemannianExpAlong_eq_zero (r := p.2) hx hν
    (hν1.mono fun y hy ↦ hy.trans hν1.self_of_nhds.symm) hperp hp
  have hnorm := (norm_mfderiv_riemannianExpAlong_inr (r := p.2) hν' hp).trans hν1.self_of_nhds
  rw [normalCoordinateForm_apply_eq_inner_mfderiv hν' hp]
  have hsplit (v : TangentSpace I p.1) (t : ℝ) : ((v, t) : TangentSpace (I.prod 𝓘(ℝ)) p) =
      ((v, (0 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) +
        t • ((0, (1 : ℝ)) : TangentSpace (I.prod 𝓘(ℝ)) p) :=
    Prod.ext ((add_zero v).symm.trans (congrArg (v + ·) (smul_zero t).symm))
      (show t = 0 + t * 1 by ring)
  generalize mfderiv (I.prod 𝓘(ℝ)) J (riemannianExpAlong J f ν) p = L at hgauss hnorm ⊢
  have hL (v : TangentSpace I p.1) (t : ℝ) : L (v, t) = L (v, (0 : ℝ)) + t • L (0, (1 : ℝ)) :=
    (congrArg L (hsplit v t)).trans ((map_add L _ _).trans
      (congrArg (L (v, (0 : ℝ)) + ·) (map_smul L t _)))
  have hgauss' (v : TangentSpace I p.1) : ⟪L (v, (0 : ℝ)), L (0, (1 : ℝ))⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (hgauss v)
  rw [hL u a, hL w b, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, hgauss w,
    hgauss' u, real_inner_self_eq_norm_sq, hnorm]
  ring

/-! ### Smoothness -/

/-- **The metric in normal coordinates is smooth in `(x, r)`.** If the field `ν` is `C^k` with
`m + 1 ≤ k`, then `(x, r) ↦ h_r` at `x` is a `C^m` map from the domain of `E` to the bundle of
bilinear forms on the tangent spaces of `M`. -/
theorem contMDiffOn_normalCoordinateForm [IsManifold I 1 M] {m k : ℕ∞} (hmk : m + 1 ≤ k)
    (hν : ContMDiff I J.tangent k fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N)) :
    ContMDiffOn (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) m
      (fun p : M × ℝ ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.1
        (normalCoordinateForm I J f ν p))
      (riemannianExpAlongDomain J f ν) := by
  intro p hp
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have hE : ContMDiffAt (I.prod 𝓘(ℝ)) J k (riemannianExpAlong J f ν) p :=
    contMDiffAt_riemannianExpAlong hν hp
  have hmk' : (m : ℕ∞ω) + 1 ≤ k := by exact_mod_cast hmk
  obtain ⟨g, hg, hgi⟩ := (inferInstance : IsContMDiffRiemannianBundle J ∞ V
    (fun y : N ↦ TangentSpace J y)).exists_contMDiff
  -- The derivative in `x` of `E (x, r)` is smooth in `(x, r)`.
  have hL := ContMDiffAt.mfderiv (x₀ := p) (n := k) (m := m)
    (fun (q : M × ℝ) (x : M) ↦ riemannianExpAlong J f ν (x, q.2)) Prod.fst
    (ContMDiffAt.comp (p, p.1) (g := riemannianExpAlong J f ν) hE
      (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp (p, p.1) contMDiffAt_fst)))
    contMDiffAt_fst hmk'
  have hb := ((hg.of_le (mod_cast le_top : (m : ℕ∞ω) ≤ ∞)).contMDiffAt
    (x := riemannianExpAlong J f ν p)).comp p (hE.of_le (le_self_add.trans hmk'))
  have h := contMDiffAt_trivializationAt_bilinearForm_pullback (I := I) (J := J)
    (g := (Prod.fst : M × ℝ → M)) (f := riemannianExpAlong J f ν)
    (b := fun q ↦ g (riemannianExpAlong J f ν q))
    (L := fun q ↦ mfderiv I J (fun x ↦ riemannianExpAlong J f ν (x, q.2)) q.1)
    continuousAt_fst hb hL
  have hform (q : M × ℝ) : normalCoordinateForm I J f ν q =
      (ContinuousLinearMap.precomp ℝ
        (mfderiv I J (fun x ↦ riemannianExpAlong J f ν (x, q.2)) q.1)).comp
        ((g (riemannianExpAlong J f ν q)).comp
          (mfderiv I J (fun x ↦ riemannianExpAlong J f ν (x, q.2)) q.1)) := by
    ext u w
    rw [normalCoordinateForm_apply]
    exact hgi _ _ _
  refine (contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_fst, ?_⟩).contMDiffWithinAt
  simpa only [hform] using h

/-! ### The derivative at `r = 0` -/

variable [IsManifold I 2 M]

/-- **The first variation of the induced metric along normal geodesics.** For a `C²` field `ν` along
`f`, the derivative of the metric in normal coordinates at `r = 0` is
`∂_r h_r(u, w) = ⟪∇_u ν, df w⟫ + ⟪df u, ∇_w ν⟫`, for the Levi-Civita connection of `N`. -/
theorem hasDerivAt_normalCoordinateForm {x : M} (hx : I.IsInteriorPoint x)
    (hν : ContMDiff I J.tangent 2 fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N))
    (u w : TangentSpace I x) :
    HasDerivAt (fun r ↦ normalCoordinateForm I J f ν (x, r) u w)
      (⟪(leviCivitaConnection J N).alongMap I f ν x u, mfderiv I J f x w⟫_ℝ +
        ⟪mfderiv I J f x u, (leviCivitaConnection J N).alongMap I f ν x w⟫_ℝ) 0 := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 V (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let Φ : ℝ → M → N := fun r x ↦ riemannianExpAlong J f ν (x, r)
  have hΦ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (Function.uncurry Φ) (0, x) :=
    ContMDiffAt.comp (0, x) (g := riemannianExpAlong J f ν) (f := Prod.swap)
      (contMDiffAt_riemannianExpAlong (m := 2) hν (mk_zero_mem_riemannianExpAlongDomain x))
      (contMDiffAt_snd.prodMk contMDiffAt_fst)
  have h := hasDerivAt_inner_mfderiv_family (isMetricCompatible_leviCivitaConnection J (M := N))
    ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero J)) hΦ hx u w
  refine h.congr_deriv ?_
  -- At `r = 0` the family is `f`, and its variation field is `ν`.
  have hvel (y : M) : (⟨Φ 0 y, familyVariationField J Φ 0 y⟩ : TangentBundle J N) =
      ⟨f y, ν y⟩ := by
    have h2 (γ : ℝ → N) (hγ : γ = maximalGeodesic J N (f y) (ν y)) :
        (⟨γ 0, curveVelocity J γ 0⟩ : TangentBundle J N) = ⟨f y, ν y⟩ := by
      subst hγ
      exact TotalSpace.ext (maximalGeodesic_zero _ _)
        (heq_of_eq (curveVelocity_maximalGeodesic_zero _ _))
    rw [familyVariationField_apply]
    exact h2 _ (riemannianExpAlong_mk y)
  have key (φ : M → N) (W : (y : M) → TangentSpace J (φ y)) (hφ : φ = f)
      (hW : ∀ y, (⟨φ y, W y⟩ : TangentBundle J N) = ⟨f y, ν y⟩) :
      ⟪(leviCivitaConnection J N).alongMap I φ W x u, mfderiv I J φ x w⟫_ℝ +
        ⟪mfderiv I J φ x u, (leviCivitaConnection J N).alongMap I φ W x w⟫_ℝ =
      ⟪(leviCivitaConnection J N).alongMap I f ν x u, mfderiv I J f x w⟫_ℝ +
        ⟪mfderiv I J f x u, (leviCivitaConnection J N).alongMap I f ν x w⟫_ℝ := by
    subst hφ
    obtain rfl : W = ν := funext fun y ↦ eq_of_heq (TotalSpace.mk.inj (hW y)).2
    rfl
  exact key _ _ (funext riemannianExpAlong_mk_zero) hvel

variable [FiniteDimensional ℝ E]

/-- **The second fundamental form in normal coordinates.** For a `C²` normal field `ν` along `f`,
the derivative of the metric in normal coordinates at `r = 0` is
`∂_r h_r(u, w) = -2 ⟪B(u, w), ν⟫`, where `B` is the second fundamental form of `f`. -/
theorem hasDerivAt_normalCoordinateForm_zero {x : M} (hx : I.IsInteriorPoint x)
    (hν : ContMDiff I J.tangent 2 fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N))
    (hperp : ∀ᶠ y in 𝓝 x, ν y ∈ orthogonalNormalSpace I J f y) (u w : TangentSpace I x) :
    HasDerivAt (fun r ↦ normalCoordinateForm I J f ν (x, r) u w)
      (-2 * ⟪immersionSecondFundamentalFormAt (leviCivitaConnection J N) f x u w, ν x⟫_ℝ) 0 := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 V (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf : ContMDiffAt I J 2 f x := (contMDiff_proj (TangentSpace J)).comp hν x
  have hcoord := mdifferentiableAt_sectionCoord f ν (hν.mdifferentiable two_ne_zero x)
    (FiberBundle.mem_baseSet_trivializationAt V (TangentSpace J) (f x))
  have hW := inner_alongMap_mfderiv_of_eventually_mem
    (isMetricCompatible_leviCivitaConnection J (M := N)) hf hcoord hperp
  refine (hasDerivAt_normalCoordinateForm hx hν u w).congr_deriv ?_
  rw [real_inner_comm ((leviCivitaConnection J N).alongMap I f ν x w), hW, hW,
    immersionSecondFundamentalFormAt_comm ((isTorsionFree_iff_torsion_eq_zero _).2
      (torsion_leviCivitaConnection_eq_zero J)) w u]
  ring

/-- **The derivative of the metric in normal coordinates of a level set.** Let `f` take values in a
level set of `ρ` near `x`, and let `ν = grad ρ / |grad ρ|` along `f`. The derivative of the metric
in normal coordinates at `r = 0` is `∂_r h_r(u, w) = 2 Hess ρ(df u, df w) / |grad ρ|`. -/
theorem hasDerivAt_normalCoordinateForm_zero_normalize_mgradient {ρ : N → ℝ} {x : M}
    (hx : I.IsInteriorPoint x)
    (hν : ContMDiff I J.tangent 2 fun x ↦
      (⟨f x, NormedSpace.normalize (mgradient J ρ (f x))⟩ : TangentBundle J N))
    (hρ : ContMDiffAt J 𝓘(ℝ) 2 ρ (f x)) (hlevel : ∀ᶠ y in 𝓝 x, ρ (f y) = ρ (f x))
    (u w : TangentSpace I x) :
    HasDerivAt (fun r ↦ normalCoordinateForm I J f
        (fun x ↦ NormedSpace.normalize (mgradient J ρ (f x))) (x, r) u w)
      (2 * hessian J ρ (f x) (mfderiv I J f x u) (mfderiv I J f x w) /
        ‖mgradient J ρ (f x)‖) 0 := by
  have : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle J 1 V (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hf : ContMDiffAt I J 2 f x := (contMDiff_proj (TangentSpace J)).comp hν x
  have hperp : ∀ᶠ y in 𝓝 x,
      NormedSpace.normalize (mgradient J ρ (f y)) ∈ orthogonalNormalSpace I J f y :=
    (eventually_mgradient_mem_orthogonalNormalSpace hlevel).mono fun y hy ↦
      Submodule.smul_mem _ _ hy
  refine (hasDerivAt_normalCoordinateForm_zero hx hν hperp u w).congr_deriv ?_
  rw [NormedSpace.normalize, inner_smul_right,
    inner_immersionSecondFundamentalFormAt_mgradient hf hρ hlevel u w]
  ring

end TauCeti.Manifold

end
