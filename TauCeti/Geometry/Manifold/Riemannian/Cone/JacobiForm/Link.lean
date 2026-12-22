/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.JacobiForm.Stability
public import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.GroundState
import TauCeti.Geometry.Manifold.Cone.AmbientTest
import TauCeti.Geometry.Manifold.Cone.TestExtension
import TauCeti.Geometry.Manifold.Riemannian.Schrodinger.RayleighC1
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Topology.Algebra.Support

/-!
# Lowest Jacobi mode of a spherical link

For a smooth closed spherical link, the squared second fundamental form is smooth. The
corresponding link Rayleigh minimum is attained by a smooth eigenfunction, which can be used as
the link factor of a radial product cutoff on the regular cone.
-/

public section

open Bundle CovariantDerivative MeasureTheory Metric Module Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold.Cone

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {n : ℕ} [Fact (finrank ℝ F = n + 1)] {f : M → sphere (0 : F) 1}

/-- The squared norm of the spherical second fundamental form of a smooth link is smooth. -/
theorem contMDiff_linkSecondFundamentalFormNormSq (hf : ContMDiff I (𝓡 n) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I (𝓡 n) f x)) :
    ContMDiff I 𝓘(ℝ) ∞ (immersionSecondFundamentalFormNormSq (I := I)
      (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f) := by
  have : IsManifold I (∞ + 1 + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have : IsContMDiffRiemannianBundle I (∞ + 1) E (fun x : M ↦ TangentSpace I x) := by
    simpa using
      (inferInstance : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
  have : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun y : sphere (0 : F) 1 ↦ TangentSpace (𝓡 n) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) le_top
  exact contMDiff_immersionSecondFundamentalFormNormSq
    (cov := leviCivitaConnection (𝓡 n) (sphere (0 : F) 1))
    (hf := by simpa using hf) hinj

/-- The bottom of the spherical link Jacobi form is attained by a nonzero smooth mode. Its
Rayleigh equality supplies the link-factor identity used in sharp cone tests. -/
theorem exists_lowest_sphericalLinkJacobiEigenpair [I.Boundaryless] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (hf : ContMDiff I (𝓡 n) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I (𝓡 n) f x)) :
    let V := immersionSecondFundamentalFormNormSq (I := I)
      (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f
    let ν := riemannianVolume I M
    ∃ (lam : ℝ) (ψ : C^∞⟮I, M; ℝ⟯), ψ ≠ 0 ∧
      (∀ x, -laplaceBeltrami I ψ x - V x * ψ x = lam * ψ x) ∧
      (0 < ∫ x, ψ x ^ 2 ∂ν) ∧
      (lam * (∫ x, ψ x ^ 2 ∂ν) = ∫ x, ‖mgradient I ψ x‖ ^ 2 - V x * ψ x ^ 2 ∂ν) ∧
      ∀ (v : M → ℝ), ContMDiff I 𝓘(ℝ) 1 v →
        lam * (∫ x, v x ^ 2 ∂ν) ≤ ∫ x, ‖mgradient I v x‖ ^ 2 - V x * v x ^ 2 ∂ν := by
  intro V ν
  have hV : ContMDiff I 𝓘(ℝ) ∞ V := contMDiff_linkSecondFundamentalFormNormSq hf hinj
  obtain ⟨lam, ψ, hψ, heq, hmin, hbound⟩ := exists_lowest_smoothSchrodingerEigenpair hV.neg
  have hmass : 0 < ∫ x, ψ x ^ 2 ∂ν := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hψ
    have hψx : ψ x ≠ 0 := by simpa only [ContMDiffMap.coe_zero, Pi.zero_apply] using hx
    exact ((map_continuous ψ).pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _) (pow_ne_zero _ hψx)
  refine ⟨lam, ψ, hψ, ?_, hmass, ?_, ?_⟩
  · simpa only [Pi.neg_apply, neg_mul, ← sub_eq_add_neg] using heq
  · simpa only [Pi.neg_apply, neg_mul, ← sub_eq_add_neg] using hmin
  · intro v hv
    have hpot := hV.continuous.neg.memLp_top_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) ν
    simpa only [Pi.neg_apply, neg_mul, ← sub_eq_add_neg] using
      schrodinger_rayleigh_bound_of_forall_smooth hpot lam hbound hv

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The optimal inverse-square bound on compactly supported `C¹` cone profiles is the
lowest link Jacobi eigenvalue plus the sharp radial Hardy constant. The link Rayleigh quotient
attains its minimum at this eigenvalue. -/
theorem exists_isGreatest_coneJacobi_lowerBound [I.Boundaryless] [T2Space M] [Nonempty M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [SecondCountableTopology M]
    [FiniteDimensional ℝ F]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hf : ContMDiff I (𝓡 n) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I (𝓡 n) f x))
    {m : ℕ} (hd : finrank ℝ E = m + 2) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    letI : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      ⟨g.cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℝ × E)
        (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
      instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
    let ν := riemannianVolume I M
    let V := immersionSecondFundamentalFormNormSq (I := I)
      (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f
    let Q := fun v : M → ℝ ↦ ∫ x, ‖mgradient I v x‖ ^ 2 - V x * v x ^ 2 ∂ν
    let νC := riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M)
    let Q_C := fun u : ℝ × M → ℝ ↦ ∫ p : radiusDomain × M,
      (‖mgradient (𝓘(ℝ).prod I) (fun q : radiusDomain × M ↦ u (q.1, q.2)) p‖ ^ 2 -
        immersionSecondFundamentalFormNormSq (I := 𝓘(ℝ).prod I)
          (leviCivitaConnection 𝓘(ℝ, F) F)
          (parametrization ((((↑) : sphere (0 : F) 1 → F)) ∘ f)) p * u (p.1, p.2) ^ 2) ∂νC
    let W_C := fun u : ℝ × M → ℝ ↦ ∫ p : radiusDomain × M,
      ((p.1 : ℝ) ^ 2)⁻¹ * u (p.1, p.2) ^ 2 ∂νC
    ∃ lam : ℝ,
      IsLeast {q : ℝ | ∃ (v : M → ℝ), ContMDiff I 𝓘(ℝ) 1 v ∧
        0 < (∫ x, v x ^ 2 ∂ν) ∧ Q v / (∫ x, v x ^ 2 ∂ν) = q} lam ∧
      IsGreatest {c : ℝ | ∀ (u : ℝ × M → ℝ),
        ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u →
        HasCompactSupport u → c * W_C u ≤ Q_C u} (lam + ((m + 1 : ℝ) / 2) ^ 2) ∧
      (∀ ζ : F → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
        let u : ℝ × M → ℝ := fun p ↦ ζ (p.1 • (f p.2 : F))
        (lam + ((m + 1 : ℝ) / 2) ^ 2) * W_C u ≤ Q_C u) ∧
      (Manifold.IsSmoothEmbedding I (𝓡 n) ∞ f →
        IsGreatest {c : ℝ | ∀ ζ : C^∞⟮𝓘(ℝ, F), F; 𝓘(ℝ), ℝ⟯, HasCompactSupport ζ →
          let u : ℝ × M → ℝ := fun p ↦ ζ (p.1 • (f p.2 : F))
          c * W_C u ≤ Q_C u} (lam + ((m + 1 : ℝ) / 2) ^ 2)) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : RiemannianBundle (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    ⟨g.cone.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (ℝ × E)
      (fun q : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) q) :=
    instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
  intro ν V Q νC Q_C W_C
  obtain ⟨lam, ψ, _, _, hmass, hmin, hbound⟩ := exists_lowest_sphericalLinkJacobiEigenpair hf hinj
  refine ⟨lam, ⟨⟨ψ, ψ.contMDiff.of_le (by simp), hmass, (div_eq_iff hmass.ne').2 hmin.symm⟩,
    ?_⟩, ?_⟩
  · rintro q ⟨v, hv, hm, rfl⟩
    exact (le_div_iff₀ hm).2 (hbound v hv)
  have hlow (u : ℝ × M → ℝ) (hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u)
      (hc : HasCompactSupport u) :
      (lam + ((m + 1 : ℝ) / 2) ^ 2) * W_C u ≤ Q_C u :=
    coneJacobi_lower_bound_of_hasCompactSupport g (hf.of_le (by simp)) u hu hc hd lam
      (contMDiff_linkSecondFundamentalFormNormSq hf hinj).continuous
      (.of_forall fun r ↦ hbound _
        (hu.comp ((contMDiff_const (c := r)).prodMk contMDiff_id)))
  have hamb (ζ : F → ℝ) (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) :
      let u : ℝ × M → ℝ := fun p ↦ ζ (p.1 • (f p.2 : F))
      (lam + ((m + 1 : ℝ) / 2) ^ 2) * W_C u ≤ Q_C u := by
    intro u
    have hfull : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u :=
      hζ.contMDiff.comp (contMDiff_fst.smul
        ((contMDiff_coe_sphere.comp (hf.of_le (by simp))).comp contMDiff_snd))
    have hcomp : HasCompactSupport u :=
      hasCompactSupport_ambientTest (fun x ↦ mem_sphere_zero_iff_norm.1 (f x).property) hζc
    exact hlow u hfull hcomp
  refine ⟨⟨hlow, ?_⟩, hamb, ?_⟩
  · intro c hc
    by_contra! hlt
    obtain ⟨a, ha, hac, _, htest⟩ := exists_coneJacobi_lt_of_linkRayleigh
      g (hf.of_le (by simp)) ψ (ψ.contMDiff.of_le (by simp))
      (HasCompactSupport.of_compactSpace _) hd hlt
      (contMDiff_linkSecondFundamentalFormNormSq hf hinj).continuous hmass hmin.symm
    let u : ℝ × M → ℝ := fun p ↦ a p.1 * ψ p.2
    have hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u :=
      ((ha.of_le (by simp)).contMDiff.comp contMDiff_fst).mul
        ((ψ.contMDiff.of_le (by simp)).comp contMDiff_snd)
    have huc : HasCompactSupport u := by
      have heq : u = fun p ↦ ψ p.2 • a p.1 := funext fun p ↦ mul_comm _ _
      rw [heq]
      have hprod := hac.prod (HasCompactSupport.of_compactSpace (ψ : M → ℝ))
      exact hprod.of_isClosed_subset (isClosed_tsupport _) (tsupport_snd_smul_fst_subset ψ a)
    exact htest.not_ge (hc u hu huc)
  · intro hemb
    refine ⟨fun ζ hζc ↦ hamb ζ ((ζ.contMDiff.of_le (by simp)).contDiff) hζc, ?_⟩
    intro c hc
    by_contra! hlt
    obtain ⟨a, ha, hac, ⟨ε, hε, hzero⟩, htest⟩ := exists_coneJacobi_lt_of_linkRayleigh
      g (hf.of_le (by simp)) ψ (ψ.contMDiff.of_le (by simp))
      (HasCompactSupport.of_compactSpace _) hd hlt
      (contMDiff_linkSecondFundamentalFormNormSq hf hinj).continuous hmass hmin.symm
    let e := SmoothEmbedding.ofIsSmoothEmbedding f hemb
    obtain ⟨ζ, hζ, hζc, hprod⟩ := exists_ambientTest_eq_radial_mul_link e ψ ha hac hε hzero
    let z : C^∞⟮𝓘(ℝ, F), F; 𝓘(ℝ), ℝ⟯ := ⟨ζ, hζ.contMDiff⟩
    have hz := hc z hζc
    have hEq : (fun p : radiusDomain × M ↦ ζ ((p.1 : ℝ) • (f p.2 : F))) =
        (fun p : radiusDomain × M ↦ a p.1 * ψ p.2) := by
      funext p
      simpa only [parametrization_def, e, SmoothEmbedding.ofIsSmoothEmbedding_apply] using hprod p
    dsimp only [W_C, Q_C, z, ContMDiffMap.coeFn_mk] at hz
    rw [hEq] at hz
    have hEqPt (p : radiusDomain × M) :
        ζ ((p.1 : ℝ) • (f p.2 : F)) = a p.1 * ψ p.2 := congrFun hEq p
    simp_rw [hEqPt] at hz
    exact htest.not_ge hz

end TauCeti.Manifold.Cone
