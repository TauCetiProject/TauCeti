/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.UniversalCover
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Covering
public import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry
public import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction.Discrete
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
public import TauCeti.Geometry.Manifold.Riemannian.Covering.Universal
public import TauCeti.Geometry.Manifold.Riemannian.Hadamard.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.KillingHopf
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Smooth
public import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
public import TauCeti.Topology.Covering.Quotient
public import TauCeti.Topology.MetricSpace.CATZero.Circumcenter
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.Orbit.Quotient
import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry.Orientation
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Complex.RiemannianConformality
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.Riemannian.Covering.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-!
# The Fuchsian presentation of a closed hyperbolic Riemann surface

A compact connected Riemann surface `X` of negative Euler characteristic carries a unique
hyperbolic metric `G` compatible with its complex structure. Taking the universal cover
`p : U → X`, pulling back `G`, and applying the Killing–Hopf theorem
(`TauCeti.exists_riemannianIsometry_upperHalfPlane`) identifies `U` isometrically with `ℍ`.
Transporting the deck transformations of `p` gives a discrete torsion-free subgroup `Γ` of
`PGL(2, ℝ)`, and the quotient `ℍ / Γ` is isometric to `X` with its metric `G`. The deck
transformations are holomorphic for the complex structure pulled back from `X`, hence preserve
the complex orientation; consequently `Γ` lies in the image of `PSL(2, ℝ)`.

## Main results

* `TauCeti.RiemannSurface.exists_fuchsianPresentation`: a compact connected Riemann surface of
  negative Euler characteristic, equipped with a compatible hyperbolic metric `G`, is isometric
  to `ℍ / Γ` for a discrete torsion-free subgroup `Γ ≤ PSL(2, ℝ)` acting through
  `PSL(2, ℝ) → PGL(2, ℝ)`.
* `TauCeti.RiemannSurface.exists_fuchsianPresentation_pgl`: the same presentation with
  `Γ ≤ PGL(2, ℝ)`.

## References

* Y. Imayoshi and M. Taniguchi, *An Introduction to Teichmüller Spaces*, Chapter 2.
* W. P. Thurston, *Three-Dimensional Geometry and Topology*, Vol. 1, Section 3.4.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Chapters 10 and 11.
-/

public section

open Bundle CovariantDerivative Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

noncomputable section

namespace TauCeti

/-! ### Metric of a quotient covering -/

/-- The infimum of the `ofReal` distances is the `ofReal` of the infimum. -/
private lemma toReal_iInf_ofReal {ι : Type*} [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (⨅ i, ENNReal.ofReal (f i)).toReal = ⨅ i, f i := by
  set a := ⨅ i, f i
  have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨i, rfl⟩; exact hf i⟩
  have ht_ne_top : (⨅ i, ENNReal.ofReal (f i)) ≠ ⊤ := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ i₀)
  apply le_antisymm
  · refine le_ciInf fun i => ?_
    have hle : (⨅ j, ENNReal.ofReal (f j)) ≤ ENNReal.ofReal (f i) := iInf_le _ i
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal (hf i))
  · by_contra h
    have h : (⨅ i, ENNReal.ofReal (f i)).toReal < a := not_le.mp h
    have ha_pos : 0 < a := lt_of_le_of_lt ENNReal.toReal_nonneg h
    have hlt : (⨅ i, ENNReal.ofReal (f i)) < ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_toReal ht_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).2 h
    obtain ⟨i, hi⟩ := iInf_lt_iff.mp hlt
    exact not_lt.mpr (ciInf_le hbdd i) ((ENNReal.ofReal_lt_ofReal_iff ha_pos).1 hi)

/-- For a Riemannian quotient covering `q : ℍ → X` by `Δ ≤ PGL(2, ℝ)`, the Riemannian distance
downstairs is the orbit distance upstairs. -/
private theorem dist_eq_iInf_orbit {X : Type*} [MetricSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℝ, ℂ) ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
    [IsRiemannianManifold 𝓘(ℝ, ℂ) X]
    (q : ℍ → X) (Δ : Subgroup PGL(2, ℝ))
    (hq : IsQuotientCoveringMap q Δ)
    (hqloc : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q)
    (y₁ y₂ : ℍ) :
    dist (q y₁) (q y₂) = ⨅ δ : Δ, dist y₁ (δ • y₂) := by
  have hcover : IsCoveringMap q := hq.isCoveringMap
  have hfiber : ∀ {a b : ℍ}, q a = q b ↔ a ∈ MulAction.orbit Δ b := fun {_ _} =>
    hq.apply_eq_iff_mem_orbit
  have hed : edist (q y₁) (q y₂) = ⨅ δ : Δ, edist y₁ (δ • y₂) := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) (x := q y₁) (y := q y₂)]
    rw [TauCeti.IsLocalRiemannianIsometry.riemannianEDist_eq_iInf_fiber
      (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) hqloc hcover y₁ (q y₂)]
    have hstep1 : (⨅ z : {z : ℍ // q z = q y₂}, riemannianEDist 𝓘(ℝ, ℂ) y₁ z) =
        ⨅ z : {z : ℍ // q z = q y₂}, edist y₁ z := by
      congr 1
      ext z
      exact (IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) (x := y₁) (y := (z : ℍ))).symm
    rw [hstep1]
    have hstep2 : (⨅ z : {z : ℍ // q z = q y₂}, edist y₁ z) =
        ⨅ δ : Δ, edist y₁ (δ • y₂) := by
      apply le_antisymm
      · refine le_iInf fun δ => ?_
        refine iInf_le (fun z : {z : ℍ // q z = q y₂} => edist y₁ z) ⟨δ • y₂, ?_⟩
        exact (hfiber).mpr (MulAction.mem_orbit_iff.mpr ⟨δ, rfl⟩)
      · refine le_iInf fun z => ?_
        rcases MulAction.mem_orbit_iff.mp ((hfiber).mp z.property) with ⟨δ, hδ⟩
        rw [← hδ]
        exact iInf_le (fun δ : Δ => edist y₁ (δ • y₂)) δ
    exact hstep2
  have hE : ENNReal.ofReal (dist (q y₁) (q y₂)) =
      ⨅ δ : Δ, ENNReal.ofReal (dist y₁ (δ • y₂)) := by
    rw [← edist_dist, hed]
    simp_rw [edist_dist]
  have hE' : dist (q y₁) (q y₂) = (⨅ δ : Δ, ENNReal.ofReal (dist y₁ (δ • y₂))).toReal := by
    rw [← hE, ENNReal.toReal_ofReal dist_nonneg]
  rw [hE']
  exact toReal_iInf_ofReal (fun δ : Δ => dist y₁ (δ • y₂)) (fun _ => dist_nonneg)

/-! ### The presentation theorem -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T3Space X] [PreconnectedSpace X]

local instance instIsManifoldReal : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
  IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero
    (inferInstance : IsManifold 𝓘(ℂ) 1 X)

local instance instIsManifoldComplex : IsManifold 𝓘(ℂ) ∞ X :=
  IsManifold.of_ne_zero ∞ one_ne_zero (inferInstance : IsManifold 𝓘(ℂ) 1 X)

local instance instTopologicalSpacePGL : TopologicalSpace PGL(2, ℝ) :=
  Matrix.ProjGenLinGroup.instTopologicalSpacePGL

local instance instIsTopologicalGroupPGL : IsTopologicalGroup PGL(2, ℝ) :=
  inferInstance

local instance instIsIsometricSMulSubgroupPGL (Δ : Subgroup PGL(2, ℝ)) :
    IsIsometricSMul Δ ℍ :=
  SetLike.isIsometricSMul Δ

local instance instPseudoMetricSpaceOrbitQuotient (Δ : Subgroup PGL(2, ℝ)) :
    PseudoMetricSpace (MulAction.orbitRel.Quotient Δ ℍ) :=
  MulAction.orbitRel.Quotient.instPseudoMetricSpace

local instance instContinuousSMulPGL : ContinuousSMul PGL(2, ℝ) ℍ where
  continuous_smul := by
    rw [← (Matrix.ProjGenLinGroup.isOpenQuotientMap_mk (n := Fin 2) (R := ℝ)).prodMap
      IsOpenQuotientMap.id |>.continuous_comp_iff]
    have hfun : (fun p : PGL(2, ℝ) × ℍ => p.1 • p.2) ∘
        Prod.map (Matrix.ProjGenLinGroup.mk (n := Fin 2) (R := ℝ) :
          GL (Fin 2) ℝ → PGL(2, ℝ)) id =
        fun p : GL (Fin 2) ℝ × ℍ => p.1 • p.2 := by
      funext p
      exact UpperHalfPlane.pglMk_smul p.1 p.2
    rw [hfun]
    exact continuous_smul

local instance instLocallyPathConnectedSpace : LocallyPathConnectedSpace X :=
  (𝓘(ℝ, ℂ)).locallyPathConnectedSpace_of_chartedSpace X

local instance instSemilocallySimplyConnectedSpace : TauCeti.SemilocallySimplyConnectedSpace X :=
  (𝓘(ℝ, ℂ)).semilocallySimplyConnectedSpace X

private lemma deck_isLocalRiemannianIsometry
    (G : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := X)) (x₀ : X)
    (δ : deck (TauCeti.UniversalCover.proj (x₀ := x₀))) :
    let _ : RiemannianBundle (fun z : TauCeti.UniversalCover x₀ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
      ⟨(G.metric.universalCover x₀).toRiemannianMetric⟩
    IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (δ.val : TauCeti.UniversalCover x₀ → TauCeti.UniversalCover x₀) := by
  let U := TauCeti.UniversalCover x₀
  let proj : U → X := TauCeti.UniversalCover.proj
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    ⟨(G.metric.universalCover x₀).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun z : U ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    Bundle.instIsContMDiffRiemannianBundle (G.metric.universalCover x₀)
  let _ : IsContinuousRiemannianBundle ℂ (fun z : U ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ∞) (F := ℂ)
      (V := fun z : U ↦ TangentSpace 𝓘(ℝ, ℂ) z)
  let _ : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, ℂ)
  let _ : MetricSpace U := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) U
  have hproj_cont : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (proj : U → X) :=
    TauCeti.UniversalCover.contMDiff_proj (n := ∞) x₀
  have hdeck_cont (δ : deck proj) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (δ.val : U → U) := by
    rw [TauCeti.UniversalCover.contMDiff_iff]
    refine ⟨δ.val.continuous, ?_⟩
    have hcomp : proj ∘ (δ.val : U → U) = proj := deck.comp_eq δ
    rw [hcomp]
    exact hproj_cont
  have hdeck_loc (δ : deck proj) :
      IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (δ.val : U → U) := by
    have hchain (z : U) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj (δ.val z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (δ.val : U → U) z v) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj z v := by
      have hcomp : proj ∘ (δ.val : U → U) = proj := deck.comp_eq δ
      have h := mfderiv_comp_apply (x := z) (g := proj) (f := (δ.val : U → U))
        (hproj_cont.mdifferentiableAt (by simp))
        ((hdeck_cont δ).mdifferentiableAt (by simp)) v
      rw [hcomp] at h
      exact h.symm
    refine { contMDiff := hdeck_cont δ
             isInvertible_mfderiv := fun z => ?_
             inner_mfderiv := fun z v w => ?_ }
    · refine (isInvertible_mfderiv_iff_injective (f := (δ.val : U → U)) (x := z)
        (hdim := by simp [Complex.finrank_real_complex])).2 ?_
      intro x y hxy
      apply (TauCeti.UniversalCover.isInvertible_mfderiv_proj z).injective
      rw [← hchain z x, ← hchain z y, hxy]
    · have h_left : inner ℝ
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (δ.val : U → U) z v)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (δ.val : U → U) z w) =
          G.metric.inner (proj z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj z v)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj z w) := by
        have hstep := Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle
          (G.metric.universalCover x₀) (δ.val z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (δ.val : U → U) z v)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (δ.val : U → U) z w)
        refine hstep.trans ?_
        rw [Bundle.ContMDiffRiemannianMetric.universalCover_inner G.metric (δ.val z)]
        have hbase : proj (δ.val z) = proj z := congrFun (deck.comp_eq δ) z
        change G.metric.inner (proj (δ.val z))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj (δ.val z)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (δ.val : U → U) z v))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj (δ.val z)
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (δ.val : U → U) z w)) =
          G.metric.inner (proj z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj z v)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj z w)
        rw [hchain z v, hchain z w, hbase]
      have h_right : inner ℝ v w =
          G.metric.inner (proj z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj z v)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj z w) := by
        have hstep := Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle
          (G.metric.universalCover x₀) z v w
        exact hstep.trans
          (Bundle.ContMDiffRiemannianMetric.universalCover_inner G.metric z v w)
      exact h_left.trans h_right.symm
  exact hdeck_loc δ

private lemma hasConstantSectionalCurvature_and_nonpos_universalCover
    (G : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := X)) (x₀ : X) :
    let U := TauCeti.UniversalCover x₀
    let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
      ⟨(G.metric.universalCover x₀).toRiemannianMetric⟩
    (leviCivitaConnection 𝓘(ℝ, ℂ) U).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ)) (-1) ∧
      ∀ z (u w : TangentSpace 𝓘(ℝ, ℂ) z), LinearIndependent ℝ ![u, w] →
        (leviCivitaConnection 𝓘(ℝ, ℂ) U).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ)) z u w ≤ 0 := by
  let U := TauCeti.UniversalCover x₀
  let proj : U → X := TauCeti.UniversalCover.proj
  let _ : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) := ⟨G.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContMDiffRiemannianBundle G.metric
  let _ : IsContinuousRiemannianBundle ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ∞) (F := ℂ)
      (V := fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x)
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    ⟨(G.metric.universalCover x₀).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun z : U ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    Bundle.instIsContMDiffRiemannianBundle (G.metric.universalCover x₀)
  let _ : IsContinuousRiemannianBundle ℂ (fun z : U ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ∞) (F := ℂ)
      (V := fun z : U ↦ TangentSpace 𝓘(ℝ, ℂ) z)
  let _ : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, ℂ)
  let _ : MetricSpace U := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) U
  have hproj_loc : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj :=
    Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_universalCoverProj
      (I := 𝓘(ℝ, ℂ)) G.metric x₀
  have hK_U : (leviCivitaConnection 𝓘(ℝ, ℂ) U).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ)) (-1) := by
    rw [CovariantDerivative.hasConstantSectionalCurvature_iff]
    intro z
    rw [CovariantDerivative.hasSectionalCurvatureAt_iff]
    intro u w huw
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj z) :=
      (TauCeti.UniversalCover.isInvertible_mfderiv_proj z).injective
    have hpair : LinearIndependent ℝ
        ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj z u, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj z w] := by
      have h := huw.map' (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj z).toLinearMap ?_
      · convert h using 1
        ext i
        fin_cases i <;> rfl
      rw [LinearMap.ker_eq_bot]
      exact hinj
    rw [← hproj_loc.sectionalCurvature_mfderiv z u w]
    exact (G.hasConstantSectionalCurvature.hasSectionalCurvatureAt (proj z)).sectionalCurvature_eq
      _ _ hpair
  have hU_nonpos : ∀ z (u w : TangentSpace 𝓘(ℝ, ℂ) z), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection 𝓘(ℝ, ℂ) U).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ)) z u w ≤ 0 := by
    intro z u w huw
    rw [(hK_U.hasSectionalCurvatureAt z).sectionalCurvature_eq u w huw]
    norm_num
  dsimp only
  exact ⟨hK_U, hU_nonpos⟩

private lemma exists_isometryEquiv_orbitQuotient
    (G : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := X))
    (Δ : Subgroup PGL(2, ℝ)) (q : ℍ → X)
    (hquot_q : IsQuotientCoveringMap q Δ)
    (hq_loc : let _ : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
        ⟨G.metric.toRiemannianMetric⟩
      IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q)
    (hq_surj : Function.Surjective q)
    (hfib : ∀ {y₁ y₂ : ℍ}, q y₁ = q y₂ ↔ y₁ ∈ MulAction.orbit Δ y₂) :
    Nonempty (let _ : MetricSpace (WithMetric G.metric) :=
        TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) (WithMetric G.metric);
      WithMetric G.metric ≃ᵢ MulAction.orbitRel.Quotient Δ ℍ) := by
  let _ : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    ⟨G.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContMDiffRiemannianBundle G.metric
  let _ : IsContinuousRiemannianBundle ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ∞) (F := ℂ)
      (V := fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x)
  let _ : MetricSpace X := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) X
  let eXfun : MulAction.orbitRel.Quotient Δ ℍ → X :=
    Quotient.lift q (fun y₁ y₂ h => hfib.mpr (MulAction.orbitRel_apply.mp h))
  have heXfun_inj : Function.Injective eXfun := by
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h y₁ y₂ =>
      intro h
      apply Quotient.sound
      exact MulAction.orbitRel_apply.mpr (hfib.mp h)
  have heXfun_surj : Function.Surjective eXfun := by
    intro x
    obtain ⟨y, rfl⟩ := hq_surj x
    exact ⟨Quotient.mk'' y, rfl⟩
  let eXequiv : MulAction.orbitRel.Quotient Δ ℍ ≃ X :=
    Equiv.ofBijective eXfun ⟨heXfun_inj, heXfun_surj⟩
  have heX_isometry : Isometry eXequiv := by
    refine Isometry.of_dist_eq fun a b => ?_
    induction a, b using Quotient.inductionOn₂ with
    | h y₁ y₂ =>
      have h1 : eXequiv (Quotient.mk'' y₁) = q y₁ := rfl
      have h2 : eXequiv (Quotient.mk'' y₂) = q y₂ := rfl
      rw [h1, h2, dist_eq_iInf_orbit q Δ hquot_q hq_loc y₁ y₂,
        MulAction.orbitRel.Quotient.dist_mk_mk]
  let eX : MulAction.orbitRel.Quotient Δ ℍ ≃ᵢ X := ⟨eXequiv, heX_isometry⟩
  -- The tautological Riemannian isometry between `WithMetric G.metric` and `X`
  let _ : MetricSpace (WithMetric G.metric) :=
    TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) (WithMetric G.metric)
  let eWithR : TauCeti.RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (WithMetric G.metric) X :=
    { toDiffeomorph := WithMetric.diffeomorph G.metric ∞
      inner_mfderiv' := by
        intro x v w
        rw [show ⇑(WithMetric.diffeomorph G.metric ∞) = WithMetric.ofWithMetric from
          WithMetric.coe_diffeomorph (g := G.metric) ∞]
        refine (Bundle.ContMDiffRiemannianMetric.inner_riemannianBundle G.metric
          (WithMetric.ofWithMetric x)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (WithMetric.ofWithMetric : WithMetric G.metric → X) x v)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (WithMetric.ofWithMetric : WithMetric G.metric → X) x w)).trans
          ?_
        exact (WithMetric.inner_def (g := G.metric) x v w).symm }
  let eWith : WithMetric G.metric ≃ᵢ X := IsometryClass.toIsometryEquiv eWithR
  dsimp only
  exact ⟨eWith.trans eX.symm⟩

private lemma exists_fixed_point_of_isOfFinOrder {D U : Type*} [Group D] [MetricSpace U]
    [MulAction D U] [IsIsometricSMul D U] [IsCATZeroSpace U] [CompleteSpace U] (u₀ : U) {δ : D}
    (hfin : IsOfFinOrder δ) : ∃ c : U, δ • c = c := by
  let L : Subgroup D := Subgroup.zpowers δ
  let _ : Fintype L := Fintype.ofEquiv (Fin (orderOf δ)) (finEquivZPowers hfin)
  let _ : MulAction L U := MulAction.compHom U L.subtype
  let _ : IsIsometricSMul L U :=
    ⟨fun l => Isometry.of_dist_eq fun x y => by
      change dist ((l : D) • x) ((l : D) • y) = dist x y
      exact (isometry_smul U (l : D)).dist_eq x y⟩
  have horbit : (MulAction.orbit L u₀).Finite := by
    have h := (Set.toFinite (Set.univ : Set L)).image (fun l : L => l • u₀)
    simpa [MulAction.orbit, Set.image_univ] using h
  obtain ⟨c, hc⟩ := exists_forall_smul_eq_of_isBounded_orbit (G := L) (x₀ := u₀)
    horbit.isCompact.isBounded
  exact ⟨c, hc ⟨δ, by simp [L]⟩⟩

private lemma isMulTorsionFree_map_of_injective {D H : Type*} [Group D] [Group H]
    (f : D →* H) (hf : Function.Injective f) (hD : IsMulTorsionFree D) :
    IsMulTorsionFree ((⊤ : Subgroup D).map f) := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  intro c hcne hfin
  rcases Subgroup.mem_map.mp c.property with ⟨δ, -, hδc⟩
  have hfin_coe : IsOfFinOrder (c : H) := Submonoid.isOfFinOrder_coe.2 hfin
  have hfin' : IsOfFinOrder (f δ) := by simpa [hδc] using hfin_coe
  have hfinδ : IsOfFinOrder δ :=
    (Function.Injective.isOfFinOrder_iff (f := f) hf).1 hfin'
  have hδ1 : δ = 1 := by
    by_contra h
    rw [isMulTorsionFree_iff_not_isOfFinOrder] at hD
    exact (hD h) hfinδ
  have hc1 : c = 1 := by
    apply Subtype.ext
    change (c : H) = 1
    rw [← hδc, hδ1, map_one]
  exact hcne hc1

/-- Core construction: the quotient presentation by a torsion-free subgroup of `PGL(2, ℝ)`,
together with the quotient map. -/
private theorem fuchsianPresentation_core
    [CompactSpace X]
    (G : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := X)) (x₀ : X) :
    ∃ (Δ : Subgroup PGL(2, ℝ)) (q : ℍ → X),
      IsQuotientCoveringMap q Δ ∧ IsMulTorsionFree Δ ∧
      Nonempty (let _ : MetricSpace (WithMetric G.metric) :=
          TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) (WithMetric G.metric);
        WithMetric G.metric ≃ᵢ MulAction.orbitRel.Quotient Δ ℍ) := by
  classical
  let _ : RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) := ⟨G.metric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    Bundle.instIsContMDiffRiemannianBundle G.metric
  let _ : IsContinuousRiemannianBundle ℂ (fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ∞) (F := ℂ)
      (V := fun x : X ↦ TangentSpace 𝓘(ℝ, ℂ) x)
  let _ : MetricSpace X := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) X
  let _ : LocallyPathConnectedSpace X := (𝓘(ℝ, ℂ)).locallyPathConnectedSpace_of_chartedSpace X
  let _ : TauCeti.SemilocallySimplyConnectedSpace X :=
    (𝓘(ℝ, ℂ)).semilocallySimplyConnectedSpace X
  let _ : Nonempty X := ⟨x₀⟩
  let _ : ConnectedSpace X := { toPreconnectedSpace := inferInstance, toNonempty := ⟨x₀⟩ }
  have hpath : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  let U := TauCeti.UniversalCover x₀
  let proj : U → X := TauCeti.UniversalCover.proj
  let _ : RiemannianBundle (fun z : U ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    ⟨(G.metric.universalCover x₀).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun z : U ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    Bundle.instIsContMDiffRiemannianBundle (G.metric.universalCover x₀)
  let _ : IsContinuousRiemannianBundle ℂ (fun z : U ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ∞) (F := ℂ)
      (V := fun z : U ↦ TangentSpace 𝓘(ℝ, ℂ) z)
  let _ : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, ℂ)
  let _ : MetricSpace U := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) U
  have hproj_cover : IsCoveringMap proj := TauCeti.UniversalCover.isCoveringMap x₀
  have hproj_loc : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) proj :=
    Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_universalCoverProj
      (I := 𝓘(ℝ, ℂ)) G.metric x₀
  have hproj_reg : TauCeti.Deck.IsRegular proj := TauCeti.UniversalCover.isRegular_proj x₀
  have hX_geod : TauCeti.Manifold.IsGeodesicallyCompleteAt 𝓘(ℝ, ℂ) X x₀ :=
    isGeodesicallyCompleteAt_of_completeSpace (I := 𝓘(ℝ, ℂ)) (M := X) x₀
  have hcompleteU : @CompleteSpace U (MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) U).toUniformSpace :=
    Bundle.ContMDiffRiemannianMetric.completeSpace_universalCover G.metric x₀ (by
      simpa using hX_geod)
  have hcurv := hasConstantSectionalCurvature_and_nonpos_universalCover G x₀
  dsimp only at hcurv
  obtain ⟨hK_U, hU_nonpos⟩ := hcurv
  let Φ : TauCeti.RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U ℍ :=
    Classical.choice (exists_riemannianIsometry_upperHalfPlane (M := U) hK_U
      (TauCeti.UniversalCover.basepointLift x₀))
  let _ : IsRiemannianManifold 𝓘(ℝ, ℂ) U := by infer_instance
  let eU : U ≃ᵢ ℍ := Φ
  let q : ℍ → X := fun y => proj (eU.symm y)
  have hq_cover : IsCoveringMap q :=
    hproj_cover.comp_homeomorph eU.symm.toHomeomorph
  have hq_loc : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) q := by
    have hfun : (eU.symm : ℍ → U) = (Φ.symm : ℍ → U) :=
      TauCeti.RiemannianIsometry.coe_toIsometryEquiv_symm Φ
    have hsym : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eU.symm : ℍ → U) := by
      rw [hfun]
      exact TauCeti.RiemannianIsometry.isLocalRiemannianIsometry Φ.symm
    exact hproj_loc.comp hsym
  have hreg_q : TauCeti.Deck.IsRegular q := by
    refine hproj_reg.conj eU.toHomeomorph ?_
    intro u
    change proj (eU.symm (eU u)) = proj u
    rw [eU.symm_apply_apply]
  -- The deck group of the universal covering
  let D := deck proj
  have hdeck_loc (δ : D) : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (δ.val : U → U) :=
    deck_isLocalRiemannianIsometry G x₀ δ
  have hdeck_dist (δ : D) (x y : U) :
      dist (δ.val x) (δ.val y) = dist x y := by
    apply le_antisymm
    · have hle := (hdeck_loc δ).riemannianEDist_le x y
      have hle' : ENNReal.ofReal (dist (δ.val x) (δ.val y)) ≤
          ENNReal.ofReal (dist x y) := by
        rw [← edist_dist, ← edist_dist]
        rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) (x := δ.val x) (y := δ.val y),
          IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) (x := x) (y := y)]
        exact hle
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 hle'
    · have hle := (hdeck_loc δ⁻¹).riemannianEDist_le (δ.val x) (δ.val y)
      have hx : (δ⁻¹).val (δ.val x) = x := by simp
      have hy : (δ⁻¹).val (δ.val y) = y := by simp
      have hle' : ENNReal.ofReal (dist x y) ≤
          ENNReal.ofReal (dist (δ.val x) (δ.val y)) := by
        rw [← edist_dist, ← edist_dist]
        rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) (x := x) (y := y),
          IsRiemannianManifold.out (I := 𝓘(ℝ, ℂ)) (x := δ.val x) (y := δ.val y)]
        simpa [hx, hy] using hle
      exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 hle'
  let _ : IsIsometricSMul D U :=
    ⟨fun δ => Isometry.of_dist_eq fun x y => by
      change dist (δ.val x) (δ.val y) = dist x y
      exact hdeck_dist δ x y⟩
  have hD_free : IsCancelSMul D U := TauCeti.Deck.isCancelSMul hproj_cover
  -- Conjugation of deck transformations to isometries of `ℍ`
  let conjHom : D →* (ℍ ≃ᵢ ℍ) :=
    { toFun := fun δ =>
        (eU.symm.trans
          (IsometryEquiv.mk δ.val.toEquiv (by
            refine Isometry.of_dist_eq fun x y => ?_
            change dist (δ.val x) (δ.val y) = dist x y
            exact hdeck_dist δ x y))).trans eU
      map_one' := by
        ext z
        simp [IsometryEquiv.trans_apply]
      map_mul' := by
        intro δ ε
        ext z
        simp [IsometryEquiv.trans_apply] }
  let pglSymm : (ℍ ≃ᵢ ℍ) →* PGL(2, ℝ) :=
    (TauCeti.UpperHalfPlane.pglEquivIsometryEquiv.symm : (ℍ ≃ᵢ ℍ) →* PGL(2, ℝ))
  let f : D →* PGL(2, ℝ) := pglSymm.comp conjHom
  let Δ : Subgroup PGL(2, ℝ) := (⊤ : Subgroup D).map f
  have hf_action (δ : D) (z : ℍ) : (f δ) • z = eU (δ.val (eU.symm z)) := by
    simp [f, pglSymm, conjHom, TauCeti.UpperHalfPlane.pglEquivIsometryEquiv_symm_smul,
      IsometryEquiv.trans_apply]
  have hconj_inj : Function.Injective conjHom := by
    intro δ ε h
    apply Subtype.ext
    refine Homeomorph.ext fun y => ?_
    apply eU.injective
    have hz := congrArg (fun e : ℍ ≃ᵢ ℍ => e (eU y)) h
    simpa [conjHom, IsometryEquiv.trans_apply, eU.symm_apply_apply] using hz
  have hf_inj : Function.Injective f := by
    intro δ ε h
    have h1 : (TauCeti.UpperHalfPlane.pglEquivIsometryEquiv.symm)
        (conjHom δ) = (TauCeti.UpperHalfPlane.pglEquivIsometryEquiv.symm) (conjHom ε) := by
      simpa [f, pglSymm] using h
    exact hconj_inj
      (TauCeti.UpperHalfPlane.pglEquivIsometryEquiv.symm.injective h1)
  have hfib : ∀ {y₁ y₂ : ℍ}, q y₁ = q y₂ ↔ y₁ ∈ MulAction.orbit Δ y₂ := by
    intro y₁ y₂
    have hproj_fiber : proj (eU.symm y₁) = proj (eU.symm y₂) ↔
        eU.symm y₁ ∈ MulAction.orbit D (eU.symm y₂) :=
      hproj_reg.apply_eq_iff_mem_orbit
    constructor
    · intro h
      change proj (eU.symm y₁) = proj (eU.symm y₂) at h
      rcases MulAction.mem_orbit_iff.mp (hproj_fiber.mp h) with ⟨δ, hδ⟩
      refine MulAction.mem_orbit_iff.mpr
        ⟨⟨f δ, Subgroup.mem_map.mpr ⟨δ, trivial, rfl⟩⟩, ?_⟩
      change (f δ) • y₂ = y₁
      rw [hf_action δ y₂]
      have hδ' : δ.val (eU.symm y₂) = eU.symm y₁ := by
        exact hδ
      rw [hδ', eU.apply_symm_apply]
    · rintro ⟨c, hc_act⟩
      rcases Subgroup.mem_map.mp c.property with ⟨δ, -, hδc⟩
      change (c : PGL(2, ℝ)) • y₂ = y₁ at hc_act
      rw [← hδc] at hc_act
      have hδ : δ.val (eU.symm y₂) = eU.symm y₁ := by
        apply eU.injective
        rw [← hf_action δ y₂, hc_act, eU.apply_symm_apply]
      exact hproj_fiber.mpr (MulAction.mem_orbit_iff.mpr ⟨δ, by
        exact hδ⟩)
  have hfreeΔ : IsCancelSMul Δ ℍ := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro c z hz
    rcases Subgroup.mem_map.mp c.property with ⟨δ, -, hδc⟩
    change (c : PGL(2, ℝ)) • z = z at hz
    rw [← hδc] at hz
    have hδz : δ.val (eU.symm z) = eU.symm z := by
      apply eU.injective
      rw [← hf_action δ z, hz, eU.apply_symm_apply]
    have hδ1 : δ = 1 := by
      rw [isCancelSMul_iff_eq_one_of_smul_eq] at hD_free
      exact hD_free δ (eU.symm z) hδz
    apply Subtype.ext
    change (c : PGL(2, ℝ)) = 1
    rw [← hδc, hδ1, map_one]
  have hcontΔ : ContinuousConstSMul Δ ℍ :=
    ⟨fun c => (isometry_smul ℍ (c : PGL(2, ℝ))).continuous⟩
  have hq_surj : Function.Surjective q := hreg_q.1
  have hquot_q : IsQuotientCoveringMap q Δ :=
    (isQuotientCoveringMap_iff_isCoveringMap_and q Δ).mpr
      ⟨hq_cover, hq_surj, hcontΔ, hfreeΔ, by intro y₁ y₂; exact hfib⟩
  -- Torsion-freeness: the deck group is torsion-free by Cartan's fixed point theorem.
  let _ : IsCATZeroSpace (TauCeti.UniversalCover x₀) :=
    cartanHadamard_isCATZeroSpace hU_nonpos
  let _ : IsCATZeroSpace U := cartanHadamard_isCATZeroSpace hU_nonpos
  let u₀ : U := (TauCeti.UniversalCover.basepointLift x₀ : TauCeti.UniversalCover x₀)
  have hD_tf : IsMulTorsionFree D := by
    rw [isMulTorsionFree_iff_not_isOfFinOrder]
    intro δ hδne hfin
    obtain ⟨c, hc⟩ := exists_fixed_point_of_isOfFinOrder (D := D) (U := U) u₀ hfin
    have hδ1 : δ = 1 := by
      rw [isCancelSMul_iff_eq_one_of_smul_eq] at hD_free
      exact hD_free δ c hc
    exact hδne hδ1
  have hΔ_tf : IsMulTorsionFree Δ := by
    simpa [Δ] using isMulTorsionFree_map_of_injective f hf_inj hD_tf
  refine ⟨Δ, q, hquot_q, hΔ_tf, ?_⟩
  exact exists_isometryEquiv_orbitQuotient G Δ q hquot_q hq_loc hq_surj hfib

/-- **Fuchsian presentation, projective form.** A compact connected Riemann surface `X` with a
hyperbolic metric `G` is isometric to the quotient of `ℍ` by a torsion-free subgroup of
`PGL(2, ℝ)`, and the quotient map is a covering map. -/
theorem exists_fuchsianPresentation_pgl
    [CompactSpace X]
    (G : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := X)) (x₀ : X) :
    ∃ (Δ : Subgroup PGL(2, ℝ)) (q : ℍ → X),
      IsQuotientCoveringMap q Δ ∧ IsMulTorsionFree Δ ∧
      Nonempty (let _ : MetricSpace (WithMetric G.metric) :=
          TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) (WithMetric G.metric);
        WithMetric G.metric ≃ᵢ MulAction.orbitRel.Quotient Δ ℍ) :=
  fuchsianPresentation_core G x₀

/-- **Discreteness of the projective Fuchsian group.** If the action of `PGL(2, ℝ)` on `ℍ` is
known to be proper, then the subgroup produced by `exists_fuchsianPresentation_pgl` is discrete.
The properness of the `PGL(2, ℝ)` action is the one remaining input for the unconditional
discreteness statement. -/
theorem exists_fuchsianPresentation_pgl_discrete
    [CompactSpace X]
    (hproper : ProperSMul PGL(2, ℝ) ℍ)
    (G : HyperbolicMetric (I := 𝓘(ℝ, ℂ)) (M := X)) (x₀ : X) :
    ∃ (Δ : Subgroup PGL(2, ℝ)) (q : ℍ → X),
      DiscreteTopology Δ ∧ IsQuotientCoveringMap q Δ ∧ IsMulTorsionFree Δ ∧
      Nonempty (let _ : MetricSpace (WithMetric G.metric) :=
          TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) (WithMetric G.metric);
        WithMetric G.metric ≃ᵢ MulAction.orbitRel.Quotient Δ ℍ) := by
  obtain ⟨Δ, q, hq, htf, hiso⟩ := fuchsianPresentation_core G x₀
  refine ⟨Δ, q, ?_, hq, htf, hiso⟩
  let _ : ProperSMul PGL(2, ℝ) ℍ := hproper
  exact (Subgroup.properlyDiscontinuousSMul_iff_discreteTopology Δ).mp
    hq.properlyDiscontinuousSMul

end TauCeti

end
