/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.HalfSpace
public import TauCeti.Geometry.Manifold.Riemannian.Covering.CartanHadamard
public import TauCeti.Geometry.Manifold.Riemannian.Covering.Criterion
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Metric.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
import TauCeti.Topology.Covering.Homeomorph

/-!
# The Killing–Hopf theorem for complete hyperbolic surfaces

A complete simply connected Riemannian surface of constant sectional curvature `-1` is
isometric to the Poincaré upper half-plane. This is the two-dimensional Killing–Hopf
identification used to present a closed hyperbolic surface as a quotient of `ℍ`.

Fix basepoints `p` of `M` and `q` of `ℍ`. Since every tangent space is a two-dimensional real
inner product space, choose a linear isometry `L : T_p M ≃ T_q ℍ`. The exponential maps at the
basepoints are diffeomorphisms by Cartan–Hadamard, and the map
`F = exp_q ∘ L ∘ (exp_p)⁻¹` is a local Riemannian isometry: along a radial segment, the pullback
metric of the exponential map in constant curvature is the constant-curvature model metric, so
`L` intertwines the two pullback metrics (`inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt`).
Since `M` is complete, `F` is a covering map, and since both `M` and `ℍ` are simply connected it is
bijective; hence `F` is a Riemannian isometry.

## Main result

* `TauCeti.exists_riemannianIsometry_upperHalfPlane`: a complete simply connected Riemannian
  surface with the model `𝓘(ℝ, ℂ)` and constant sectional curvature `-1` is Riemannian-isometric
  to `ℍ`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Chapter 10 (Jacobi fields and
  constant curvature) and Chapter 11 (the Cartan–Hadamard theorem).
* W. P. Thurston, *Three-Dimensional Geometry and Topology*, Vol. 1, Section 3.4.
-/

public section

open Bundle CovariantDerivative Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold InnerProductSpace UpperHalfPlane

noncomputable section

namespace TauCeti

variable {M : Type*} [MetricSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]

/-- In constant sectional curvature `-1`, a linear isometry of tangent spaces intertwines the
pullback metrics of the exponential maps at the basepoints. -/
private theorem inner_mfderiv_riemannianExp_eq_of_linearIsometry
    [IsRiemannianManifold 𝓘(ℝ, ℂ) M] [CompleteSpace M]
    (p : M) (q : ℍ)
    (L : TangentSpace 𝓘(ℝ, ℂ) p ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, ℂ) q)
    (hM : (leviCivitaConnection 𝓘(ℝ, ℂ) M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ)) (-1))
    (v w z : TangentSpace 𝓘(ℝ, ℂ) p) :
    inner ℝ
        (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℂ) q) 𝓘(ℝ, ℂ) (riemannianExp 𝓘(ℝ, ℂ) ℍ q) (L v) (L w))
        (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℂ) q) 𝓘(ℝ, ℂ) (riemannianExp 𝓘(ℝ, ℂ) ℍ q) (L v) (L z)) =
      inner ℝ
        (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℂ) p) 𝓘(ℝ, ℂ) (riemannianExp 𝓘(ℝ, ℂ) M p) v w)
        (mfderiv 𝓘(ℝ, TangentSpace 𝓘(ℝ, ℂ) p) 𝓘(ℝ, ℂ) (riemannianExp 𝓘(ℝ, ℂ) M p) v z) := by
  have hN : (leviCivitaConnection 𝓘(ℝ, ℂ) ℍ).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ)) (-1) :=
    TauCeti.UpperHalfPlane.hasConstantSectionalCurvature
  have hvM : v ∈ expDomain 𝓘(ℝ, ℂ) M p := by
    rw [expDomain_eq_univ_of_completeSpace p]
    exact mem_univ _
  have hvN : L v ∈ expDomain 𝓘(ℝ, ℂ) ℍ q := by
    rw [expDomain_eq_univ_of_completeSpace q]
    exact mem_univ _
  have hMpath : ∀ t ∈ Icc (0 : ℝ) 1, (leviCivitaConnection 𝓘(ℝ, ℂ) M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ))
      (riemannianExp 𝓘(ℝ, ℂ) M p (t • v)) (-1) :=
    fun t _ ↦ hM.hasSectionalCurvatureAt _
  have hNpath : ∀ t ∈ Icc (0 : ℝ) 1, (leviCivitaConnection 𝓘(ℝ, ℂ) ℍ).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ))
      (riemannianExp 𝓘(ℝ, ℂ) ℍ q (t • L v)) (-1) :=
    fun t _ ↦ hN.hasSectionalCurvatureAt _
  rw [inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt hvN hNpath,
    inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt hvM hMpath]
  have hproj (u : TangentSpace 𝓘(ℝ, ℂ) p) :
      (ℝ ∙ L v).starProjection (L u) = L ((ℝ ∙ v).starProjection u) := by
    simp only [Submodule.starProjection_singleton, map_smul, L.inner_map_map, L.norm_map]
  have hnorm : ‖L v‖ = ‖v‖ := L.norm_map v
  rw [hproj w, hproj z, hnorm, ← L.map_sub, ← L.map_sub, L.inner_map_map, L.inner_map_map]

/-- **Killing–Hopf for complete hyperbolic surfaces.** A complete simply connected Riemannian
surface with model `𝓘(ℝ, ℂ)` and constant sectional curvature `-1` is Riemannian-isometric to the
Poincaré upper half-plane. -/
theorem exists_riemannianIsometry_upperHalfPlane
    [IsRiemannianManifold 𝓘(ℝ, ℂ) M] [CompleteSpace M] [SimplyConnectedSpace M]
    (hK : (leviCivitaConnection 𝓘(ℝ, ℂ) M).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ)) (-1))
    (p : M) :
    Nonempty (RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M ℍ) := by
  classical
  let q : ℍ := UpperHalfPlane.I
  have hN : (leviCivitaConnection 𝓘(ℝ, ℂ) ℍ).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ)) (-1) :=
    TauCeti.UpperHalfPlane.hasConstantSectionalCurvature
  have hM_nonpos : ∀ x (u w : TangentSpace 𝓘(ℝ, ℂ) x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection 𝓘(ℝ, ℂ) M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ)) x u w ≤ 0 := by
    intro x u w huw
    rw [(hK.hasSectionalCurvatureAt x).sectionalCurvature_eq u w huw]
    norm_num
  have hN_nonpos : ∀ x (u w : TangentSpace 𝓘(ℝ, ℂ) x), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection 𝓘(ℝ, ℂ) ℍ).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ)) x u w ≤ 0 := by
    intro x u w huw
    rw [(hN.hasSectionalCurvatureAt x).sectionalCurvature_eq u w huw]
    norm_num
  let V := TangentSpace 𝓘(ℝ, ℂ) p
  let W := TangentSpace 𝓘(ℝ, ℂ) q
  let L : V ≃ₗᵢ[ℝ] W :=
    (stdOrthonormalBasis ℝ V).repr.trans (stdOrthonormalBasis ℝ W).repr.symm
  let eM : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, ℂ)⟯ M := cartanHadamardDiffeomorph hM_nonpos p
  let eN : W ≃ₘ^∞⟮𝓘(ℝ, W), 𝓘(ℝ, ℂ)⟯ ℍ := cartanHadamardDiffeomorph hN_nonpos q
  let F : M → ℍ := fun x => eN (L (eM.symm x))
  have hF_contMDiff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F := by
    refine eN.contMDiff.comp ?_
    refine (L.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff).comp ?_
    exact eM.symm.contMDiff
  have hF_comp : F ∘ (eM : V → M) = (eN : W → ℍ) ∘ (L : V → W) := by
    funext v
    simp only [Function.comp_apply, F, Diffeomorph.symm_apply_apply]
  have hF_inner : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
      inner ℝ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x u) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x v) =
        inner ℝ u v := by
    intro x u v
    let p' : V := eM.symm x
    let de : TangentSpace (𝓘(ℝ, V)) p' →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x :=
      mfderiv (𝓘(ℝ, V)) 𝓘(ℝ, ℂ) (eM : V → M) p'
    have hde : de.IsInvertible := eM.isInvertible_mfderiv (by simp)
    let w := de.inverse u
    let z := de.inverse v
    have huw : u = de w := (hde.self_apply_inverse u).symm
    have hvz : v = de z := (hde.self_apply_inverse v).symm
    have hx : (eM : V → M) p' = x := eM.apply_symm_apply x
    have hLderiv (w : TangentSpace (𝓘(ℝ, V)) p') :
        mfderiv (𝓘(ℝ, V)) (𝓘(ℝ, W)) (L : V → W) p' w = L w := by
      change (mfderiv (𝓘(ℝ, V)) (𝓘(ℝ, W)) (L : V →L[ℝ] W) p') w = (L : V →L[ℝ] W) w
      exact congrArg (fun A : V →L[ℝ] W ↦ A w)
        (ContinuousLinearMap.mfderiv_eq
          (f := (L : V →L[ℝ] W)) (x := p'))
    have hchain (w : TangentSpace (𝓘(ℝ, V)) p') :
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x (de w) =
          mfderiv (𝓘(ℝ, W)) 𝓘(ℝ, ℂ) (eN : W → ℍ) (L p') (L w) := by
      have hleft : mfderiv (𝓘(ℝ, V)) 𝓘(ℝ, ℂ) (F ∘ (eM : V → M)) p' w =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x (de w) := by
        rw [mfderiv_comp_apply_of_eq (x := p') (y := x)
          (hF_contMDiff.mdifferentiableAt (by simp)) (eM.mdifferentiable (by simp) p') hx]
        rfl
      have hright : mfderiv (𝓘(ℝ, V)) 𝓘(ℝ, ℂ) ((eN : W → ℍ) ∘ (L : V → W)) p' w =
          mfderiv (𝓘(ℝ, W)) 𝓘(ℝ, ℂ) (eN : W → ℍ) (L p') (L w) := by
        have hcomp := mfderiv_comp (x := p') (g := (eN : W → ℍ)) (f := (L : V → W))
          (eN.mdifferentiable (by simp) (L p'))
          (L.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.mdifferentiableAt
            (n := ∞) (by simp))
        rw [hcomp]
        simp only [ContinuousLinearMap.comp_apply]
        rw [hLderiv]
      rw [← hleft, hF_comp, hright]
    have heM_eq (w : TangentSpace (𝓘(ℝ, V)) p') :
        de w = mfderiv (𝓘(ℝ, V)) 𝓘(ℝ, ℂ)
          (riemannianExp 𝓘(ℝ, ℂ) M p) p' w := by
      change mfderiv (𝓘(ℝ, V)) 𝓘(ℝ, ℂ) (eM : V → M) p' w =
        mfderiv (𝓘(ℝ, V)) 𝓘(ℝ, ℂ) (riemannianExp 𝓘(ℝ, ℂ) M p) p' w
      rw [show (eM : V → M) = riemannianExp 𝓘(ℝ, ℂ) M p from
        coe_cartanHadamardDiffeomorph hM_nonpos p]
    have heN_eq (w : TangentSpace (𝓘(ℝ, W)) (L p')) :
        mfderiv (𝓘(ℝ, W)) 𝓘(ℝ, ℂ) (eN : W → ℍ) (L p') w =
          mfderiv (𝓘(ℝ, W)) 𝓘(ℝ, ℂ)
            (riemannianExp 𝓘(ℝ, ℂ) ℍ q) (L p') w := by
      rw [show (eN : W → ℍ) = riemannianExp 𝓘(ℝ, ℂ) ℍ q from
        coe_cartanHadamardDiffeomorph hN_nonpos q]
    have hFx : F x = riemannianExp 𝓘(ℝ, ℂ) ℍ q (L p') := by
      change eN (L (eM.symm x)) = riemannianExp 𝓘(ℝ, ℂ) ℍ q (L p')
      rw [show (eN : W → ℍ) = riemannianExp 𝓘(ℝ, ℂ) ℍ q from
        coe_cartanHadamardDiffeomorph hN_nonpos q]
    have hx_exp : riemannianExp 𝓘(ℝ, ℂ) M p p' = x := by
      rw [← coe_cartanHadamardDiffeomorph hM_nonpos p]
      exact hx
    rw [huw, hvz, hchain w, hchain z, heN_eq (L w), heN_eq (L z), heM_eq w, heM_eq z]
    rw [hFx, ← hx_exp]
    exact inner_mfderiv_riemannianExp_eq_of_linearIsometry p q L hK p' w z
  have hF_isLocal : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F := by
    refine ⟨hF_contMDiff, fun x ↦ ?_, hF_inner⟩
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F x) := by
      intro u v huv
      have h0 : inner ℝ (u - v) (u - v) = 0 := by
        have h := hF_inner x (u - v) (u - v)
        rw [map_sub, huv, sub_self] at h
        simpa using h.symm
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    exact (isInvertible_mfderiv_iff_injective
      (f := F) (x := x) (hdim := by simp [Complex.finrank_real_complex])).2 hinj
  obtain ⟨Φ, -⟩ := hF_isLocal.exists_riemannianIsometry_comp_eq
    (q := (id : ℍ → ℍ)) (a := p) (b := F p)
    IsCoveringMap.id (IsLocalRiemannianIsometry.id 𝓘(ℝ, ℂ) ℍ) rfl
  exact ⟨Φ⟩

end TauCeti

end
