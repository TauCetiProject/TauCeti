/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Label
import TauCeti.Algebra.Group.Periods
import TauCeti.Algebra.Module.ZLattice.ConvergingBasis
import TauCeti.Analysis.Complex.Wirtinger.NormalizedLimit
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.NormalCoordinate
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.MetricSpace.Holder

/-!
# Nondegenerate pseudoholomorphic tori are isolated

Let `T` be an embedded pseudoholomorphic torus `f : ℂ ⧸ Λ → X` in an almost complex four-manifold,
with a framed normal line, whose normal operator `∂bar + ν + μ conj` has nonzero determinant sign,
equivalently trivial kernel. We show that `T` is isolated: `J`-holomorphic maps `wₙ : ℂ → X` with
periods `pₙ` converging to a basis of `Λ`, which converge to `f` with their first derivatives,
have images contained in that of `T` for all large `n`.

The proof is by rescaling. Otherwise the normal coordinates `vₙ = N ∘ wₙ` of a subsequence are
nonzero functions which satisfy the equation of the normal operator up to `o(vₙ)`
(`TauCeti.NormallyFramedTorus.exists_normalCoordinate`). A subsequence of suitable multiples
`cₙ vₙ` converges to a nonzero solution of the equation
(`TauCeti.exists_strictMono_tendstoLocallyUniformly_mul_of_isLittleO`). It is `Λ`-periodic because
the periods converge, so it is a nonzero element of the kernel of the normal operator.

## Main results

* `TauCeti.NormallyFramedTorus.eventually_range_subset_of_tendsto`: a nondegenerate torus is
  isolated.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Asymptotics Bundle Set Module Complex ComplexConjugate Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

open SmoothAlmostComplexStructure

variable {W H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {J : SmoothAlmostComplexStructure I' X}

variable [FiniteDimensional ℝ W]

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance instFactFinrankComplexTorusIsolation : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

namespace NormallyFramedTorus

variable {hW : finrank ℝ W = 4} [I'.Boundaryless] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]

/-- A nonzero `C¹` function on the plane that is periodic under generators of the lattice and solves
the equation of the normal operator makes the untwisted sign vanish. -/
private theorem twistSign_zero_eq_zero (T : NormallyFramedTorus J hW) {P : Fin 2 → ℂ}
    (hP : AddSubgroup.closure (range P) = T.lattice) {u : ℂ → ℂ} (hu₀ : u ≠ 0)
    (hu : ContDiff ℝ 1 u) (hper : ∀ i, Function.Periodic u (P i))
    (heq : ∀ z : ℂ, conjWirtingerDeriv u z 1 + torusLinearCoeff T.normalOperator z * u z +
      torusConjCoeff T.normalOperator z * conj (u z) = 0) : T.twistSign 0 = 0 := by
  rw [twistSign_eq_zero_iff, Submodule.ne_bot_iff]
  have hle : T.lattice ≤ Function.periods u := by
    rw [← hP, AddSubgroup.closure_le, range_subset_iff]
    exact fun i ↦ Function.mem_periods.2 (hper i)
  refine ⟨u, ⟨mem_signTwisted_zero.2 fun g ↦ Function.mem_periods.1 (hle g.property), ?_⟩, hu₀⟩
  exact mem_contDiffCauchyRiemannKernel.2
    ⟨mem_cauchyRiemannKernel.2 ⟨hu.differentiable one_ne_zero, heq⟩, hu⟩

/-- For `J`-holomorphic planes converging to the torus with first derivatives, the normal coordinate
solves the equation of the normal operator up to a relatively small error. -/
private theorem isLittleO_conjWirtingerDeriv_comp (T : NormallyFramedTorus J hW) {U : Set X}
    {N : X → ℂ} (hU : IsOpen U) (hN : ContMDiffOn I' 𝓘(ℝ, ℂ) ∞ N U)
    {w : ℕ → ℂ → X} (hwU : ∀ n z, w n z ∈ U)
    (hJ : ∀ n, IsPseudoholomorphic (ofComplexManifold ℂ ℂ) J (w n)) {z₀ : ℂ}
    (ho : (fun v : TangentBundle I' X ↦
        J.dbarFunction N v.proj v.snd +
          (torusLinearCoeff T.normalOperator z₀ * N v.proj +
            torusConjCoeff T.normalOperator z₀ * conj (N v.proj)))
        =o[𝓝 ⟨T.toSmoothEmbedding z₀, mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding z₀ (1 : ℂ)⟩]
          fun v ↦ N v.proj)
    (hlim : Tendsto (fun q : ℕ × ℂ ↦
        (⟨w q.1 q.2, mfderiv 𝓘(ℝ, ℂ) I' (w q.1) q.2 (1 : ℂ)⟩ : TangentBundle I' X))
      (atTop ×ˢ 𝓝 z₀)
      (𝓝 ⟨T.toSmoothEmbedding z₀, mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding z₀ (1 : ℂ)⟩)) :
    (fun q : ℕ × ℂ ↦ conjWirtingerDeriv (N ∘ w q.1) q.2 1 +
        torusLinearCoeff T.normalOperator q.2 * (N ∘ w q.1) q.2 +
        torusConjCoeff T.normalOperator q.2 * conj ((N ∘ w q.1) q.2))
      =o[atTop ×ˢ 𝓝 z₀] fun q ↦ (N ∘ w q.1) q.2 := by
  have h1 := ho.comp_tendsto hlim
  -- The coefficients at `z` differ from those at `z₀` by `o(1)`.
  have hc {a : ℂ ⧸ T.lattice → ℂ} (ha : Continuous a) : (fun q : ℕ × ℂ ↦ a q.2 - a z₀)
      =o[atTop ×ˢ 𝓝 z₀] fun _ ↦ (1 : ℂ) := by
    rw [isLittleO_one_iff, tendsto_sub_nhds_zero_iff]
    exact (ha.comp QuotientAddGroup.continuous_mk).continuousAt.tendsto.comp tendsto_snd
  have hD := T.contMDiffCovariantDerivativeOn_normalOperator
  have h2 := (hc hD.contMDiff_torusLinearCoeff.continuous).mul_isBigO
    (isBigO_refl (fun q : ℕ × ℂ ↦ (N ∘ w q.1) q.2) _)
  have h3 := (hc hD.contMDiff_torusConjCoeff.continuous).mul_isBigO
    (IsBigO.of_bound' (f := fun q : ℕ × ℂ ↦ conj ((N ∘ w q.1) q.2))
      (g := fun q : ℕ × ℂ ↦ (N ∘ w q.1) q.2) (.of_forall fun q ↦ by simp))
  simp only [one_mul] at h2 h3
  refine ((h1.add h2).add h3).congr_left fun q ↦ ?_
  have h : conjWirtingerDeriv (N ∘ w q.1) q.2 1 = J.dbarFunction N (w q.1 q.2)
      (mfderiv 𝓘(ℝ, ℂ) I' (w q.1) q.2 (1 : ℂ)) := by
    rw [← dbarFunction_ofComplexManifold_self_apply, dbarFunction_comp_of_isPseudoholomorphicAt
      ((hJ q.1).isPseudoholomorphicAt q.2) (((hN _ (hwU q.1 q.2)).contMDiffAt
        (hU.mem_nhds (hwU q.1 q.2))).mdifferentiableAt (by simp))]
    -- The vector `1 : ℂ` is a tangent vector of `ℂ` at `q.2`.
    exact ContinuousLinearMap.comp_apply _ _ (show TangentSpace 𝓘(ℝ, ℂ) q.2 from (1 : ℂ))
  rw [h]
  simp only [Function.comp_apply]
  ring

omit [I'.Boundaryless] [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)] in
/-- Planes converging to the torus and periodic under vectors that converge to generators of the
lattice eventually lie in a given neighbourhood of the torus. -/
private theorem eventually_forall_mem_of_isOpen (T : NormallyFramedTorus J hW) {U : Set X}
    (hU : IsOpen U) (hTU : range T.toSmoothEmbedding ⊆ U) {w : ℕ → ℂ → X} {R : ℝ}
    (hR : ∀ᶠ n in atTop, ∀ z, ∃ c, ‖z + c‖ ≤ R ∧ Function.Periodic (w n) c)
    (hlim : ∀ z₀ : ℂ, Tendsto (fun q : ℕ × ℂ ↦ w q.1 q.2) (atTop ×ˢ 𝓝 z₀)
      (𝓝 (T.toSmoothEmbedding z₀))) :
    ∀ᶠ n in atTop, ∀ z, w n z ∈ U := by
  filter_upwards [(isCompact_closedBall (0 : ℂ) R).eventually_forall_mem_of_tendsto_prod_nhds hU
    (fun z₀ _ ↦ hlim z₀) fun z₀ _ ↦ hTU ⟨z₀, rfl⟩, hR] with n hn hn' z
  obtain ⟨c, hc, hwc⟩ := hn' z
  rw [← hwc z]
  exact hn _ (by simpa using hc)

/-- The limit case: if `J`-holomorphic planes, none of which lies on the torus, converge to it, then
the normal operator of the torus is degenerate. -/
private theorem twistSign_zero_eq_zero_of_tendsto (T : NormallyFramedTorus J hW) {U : Set X}
    {N : X → ℂ} (hU : IsOpen U) (hN : ContMDiffOn I' 𝓘(ℝ, ℂ) ∞ N U)
    (ho : ∀ x : ℂ ⧸ T.lattice, (fun v : TangentBundle I' X ↦
        J.dbarFunction N v.proj v.snd +
          (torusLinearCoeff T.normalOperator x * N v.proj +
            torusConjCoeff T.normalOperator x * conj (N v.proj)))
        =o[𝓝 ⟨T.toSmoothEmbedding x, mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding x (1 : ℂ)⟩]
          fun v ↦ N v.proj)
    {P : Fin 2 → ℂ} (hP : AddSubgroup.closure (range P) = T.lattice)
    {w : ℕ → ℂ → X} (hw : ∀ n, ContMDiff 𝓘(ℝ, ℂ) I' ∞ (w n))
    (hJ : ∀ n, IsPseudoholomorphic (ofComplexManifold ℂ ℂ) J (w n))
    (hwU : ∀ n z, w n z ∈ U) (hw₀ : ∀ n, N ∘ w n ≠ 0)
    {p : ℕ → Fin 2 → ℂ} (hp : Tendsto p atTop (𝓝 P))
    (hper : ∀ n i, Function.Periodic (w n) (p n i))
    {R : ℝ} (hR : ∀ n z, ∃ c, ‖z + c‖ ≤ R ∧ Function.Periodic (w n) c)
    (hlim : ∀ z₀ : ℂ, Tendsto (fun q : ℕ × ℂ ↦
        (⟨w q.1 q.2, mfderiv 𝓘(ℝ, ℂ) I' (w q.1) q.2 (1 : ℂ)⟩ : TangentBundle I' X))
      (atTop ×ˢ 𝓝 z₀)
      (𝓝 ⟨T.toSmoothEmbedding z₀, mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding z₀ (1 : ℂ)⟩)) :
    T.twistSign 0 = 0 := by
  have hD := T.contMDiffCovariantDerivativeOn_normalOperator
  -- The coefficients are `C¹` on the plane, hence Lipschitz on compact sets.
  have hmk {a : ℂ ⧸ T.lattice → ℂ} (ha : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ a) (L : Set ℂ)
      (hL : IsCompact L) : ∃ C, HolderOnWith C 1 (fun z : ℂ ↦ a z) L := by
    have h : ContDiff ℝ 1 fun z : ℂ ↦ a z :=
      ((ha.comp (AddSubgroup.isLocalDiffeomorph_quotientMk (𝕜 := ℝ) T.lattice
        (n := ∞)).contMDiff).contDiff).of_le (by simp)
    exact h.locallyLipschitz.locallyLipschitzOn.exists_holderOnWith_of_isCompact le_rfl hL
      (subset_univ L)
  obtain ⟨φ, hφ, c, u, hcu, hu₀, hu, heq⟩ :=
    exists_strictMono_tendstoLocallyUniformly_mul_of_isLittleO (v := fun n ↦ N ∘ w n)
      one_pos (hmk hD.contMDiff_torusLinearCoeff) (hmk hD.contMDiff_torusConjCoeff)
      (fun n ↦ (hN.comp_contMDiff (hw n) (hwU n)).contDiff) hw₀
      (isCompact_closedBall (0 : ℂ) R)
      (fun n z ↦ (hR n z).imp fun c hc ↦ ⟨by simpa using hc.1, fun z ↦ congrArg N (hc.2 z)⟩)
      fun z₀ ↦ T.isLittleO_conjWirtingerDeriv_comp hU hN hwU hJ (ho z₀) (hlim z₀)
  refine T.twistSign_zero_eq_zero hP hu₀ hu (fun i z ↦ ?_) heq
  -- The limit inherits the limits of the periods.
  have h1 : Tendsto (fun n ↦ z + p (φ n) i) atTop (𝓝 (z + P i)) :=
    ((tendsto_pi_nhds.1 (hp.comp hφ.tendsto_atTop) i).const_add z)
  have h2 := hcu.tendsto_comp hu.continuous.continuousAt h1
  refine tendsto_nhds_unique (h2.congr fun n ↦ ?_)
    (hcu.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z))
  exact congrArg (fun q ↦ (c n : ℂ) * N q) (hper (φ n) i z)

/-- **A nondegenerate torus is isolated.** Let `T` be a framed pseudoholomorphic torus whose normal
operator has nonzero determinant sign, that is, trivial kernel. Let `wₙ : ℂ → X` be `C¹`
`J`-holomorphic maps with periods `pₙ` that converge to a basis `P` of the lattice of `T`. If the
`wₙ`, with their first derivatives, converge to `T` locally uniformly on `ℂ`, then the image of `wₙ`
is contained in that of `T` for all large `n`. Every lattice has such a basis `P`, given by a period
pair (`Submodule.exists_periodPair_lattice_eq_of_isZLattice`). -/
theorem eventually_range_subset_of_tendsto [T2Space X] [SecondCountableTopology X]
    (T : NormallyFramedTorus J hW) (hT : T.twistSign 0 ≠ 0) {P : Basis (Fin 2) ℝ ℂ}
    (hP : AddSubgroup.closure (range P) = T.lattice)
    {w : ℕ → ℂ → X} (hw : ∀ n, ContMDiff 𝓘(ℝ, ℂ) I' 1 (w n))
    (hJ : ∀ n, IsPseudoholomorphic (ofComplexManifold ℂ ℂ) J (w n))
    {p : ℕ → Fin 2 → ℂ} (hp : Tendsto p atTop (𝓝 P))
    (hper : ∀ n i, Function.Periodic (w n) (p n i))
    (hlim : ∀ z₀ : ℂ, Tendsto (fun q : ℕ × ℂ ↦
        (⟨w q.1 q.2, mfderiv 𝓘(ℝ, ℂ) I' (w q.1) q.2 (1 : ℂ)⟩ : TangentBundle I' X))
      (atTop ×ˢ 𝓝 z₀)
      (𝓝 ⟨T.toSmoothEmbedding z₀, mfderiv 𝓘(ℝ, ℂ) I' T.toSmoothEmbedding z₀ (1 : ℂ)⟩)) :
    ∀ᶠ n in atTop, range (w n) ⊆ range T.toSmoothEmbedding := by
  obtain ⟨U, N, hU, hN, hTU, hN₀, -, -, ho⟩ := T.exists_normalCoordinate
  obtain ⟨R, hR⟩ := ZSpan.exists_eventually_forall_exists_mem_closure_norm_add_le hp
  have hle (n) : AddSubgroup.closure (range (p n)) ≤ Function.periods (w n) := by
    rw [AddSubgroup.closure_le, range_subset_iff]
    exact fun i ↦ Function.mem_periods.2 (hper n i)
  have hR' : ∀ᶠ n in atTop, ∀ z, ∃ c, ‖z + c‖ ≤ R ∧ Function.Periodic (w n) c :=
    hR.mono fun n hn z ↦ (hn z).imp fun c hc ↦ ⟨hc.2, Function.mem_periods.1 (hle n hc.1)⟩
  have hwU := T.eventually_forall_mem_of_isOpen hU hTU hR' fun z₀ ↦
    ((FiberBundle.continuous_proj W (TangentSpace I')).tendsto _).comp (hlim z₀)
  -- Otherwise a subsequence stays off the torus, and its normal coordinates have a limit.
  by_contra h
  obtain ⟨φ, hφ, hφw⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 h).and_eventually (hR'.and hwU))
  refine hT (T.twistSign_zero_eq_zero_of_tendsto hU hN ho hP
    (fun n ↦ (hJ (φ n)).contMDiff (hw (φ n))) (fun n ↦ hJ (φ n)) (fun n ↦ (hφw n).2.2)
    (fun n h₀ ↦ (hφw n).1 ?_) (hp.comp hφ.tendsto_atTop) (fun n ↦ hper (φ n))
    (fun n ↦ (hφw n).2.1) fun z₀ ↦ (hlim z₀).comp (hφ.tendsto_atTop.prodMap tendsto_id))
  exact range_subset_iff.2 fun z ↦ hN₀ _ ((hφw n).2.2 z) (congrFun h₀ z)

end NormallyFramedTorus

end TauCeti
