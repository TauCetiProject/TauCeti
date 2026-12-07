/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Degree
public import TauCeti.Geometry.Manifold.VectorBundle.Section.EulerNumber.Winding
import TauCeti.Geometry.Manifold.Orientation.CoordinateBall
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorBundle.Section.Generic
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection

/-!
# The curvature integral of a Hermitian line over a closed surface is its Euler number

Let `(V, J, ∇)` be a Hermitian line over a closed surface `M` oriented by `oM`
(`CovariantDerivative.IsHermitianLine`), with real curvature form `f`, so that `i F_∇ = -f`, and
orient the real plane bundle `V` by the frames `(v, J v)`. This file proves the rank-one
Chern–Weil formula on `M`:

`∫_M f = -2π ⟨e(V), [M]⟩`, that is `∫_M i F_∇ / 2π = ⟨e(V), [M]⟩`

(`CovariantDerivative.IsHermitianLine.`
`integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass`), where
`e(V)` is the Euler class of the oriented plane bundle `V`, the first Chern class of the complex
line `(V, J)`. So the integral of `i F_∇ / 2π` against the fundamental class is an integer that
depends only on the topological line, not on the unitary connection: it is the degree of the line,
read from any unitary connection.

The proof assembles Chern's computation with the count of zeros of a section.

* **A generic section.** `V` has a smooth section `σ` with finitely many zeros, all transverse
  (`TauCeti.exists_contMDiffSection_regular_finite_zero_of_finrank_eq`), and `⟨e(V), [M]⟩` is the
  sum of the local indices of `σ` at its zeros
  (`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex`).
* **Chern's computation.** `∫_M f = -2π ∑_p deg d_p`, where `d_p` is the loop of coordinates of
  `σ / ‖σ‖` in a unit frame `(e, J e)` along a small circle about the zero `p`
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_sum_degree`).
* **The local data at a zero.** About each zero `p` we choose an orientation-preserving
  parametrization `g` of a neighbourhood by `ℝ²` with `g 0 = p`
  (`TauCeti.Manifold.Orientation.`
  `exists_isOpenEmbedding_contMDiff_isOrientationPreservingAt_euclideanSpace`), a smooth section
  `e` of unit length near `p` whose value at `p` begins a positive frame `(e p, J e p)`
  (`TauCeti.VectorBundle.exists_contMDiff_section_eq_and_norm_eq_one`), a radius `b` so small that
  the disc of radius `b` meets no other zero, and a cutoff equal to `1` near `p`
  (`IsCompact.exists_contMDiff_one_nhds_tsupport_subset`).
* **Winding numbers are local indices.** For every sufficiently small radius `r`, the loop `d_p`
  of directions of `σ` in the frame `(e, J e)` along the circle of radius `r` has degree the local
  index of `σ` at `p`
  (`TauCeti.VectorBundleOrientation.eventually_degree_toBasedLoop_eq_sectionIndex`), since the
  frame is positive at `p`.

## Main results

* `CovariantDerivative.IsHermitianLine.`
  `integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass`:
  `∫_M f = -2π ⟨e(V), [M]⟩` for a Hermitian line over a closed oriented surface.

## References

* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §11 (the global angular form and the Euler class).
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6 (the index of a nondegenerate zero).
-/

public section

open Bundle Filter Module Set TauCeti
open Metric Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace CovariantDerivative.IsHermitianLine

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] [T2Space M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, X)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, X) ∞ F V]
  {cov : CovariantDerivative 𝓘(ℝ, X) F V} {J : Π x : M, V x →L[ℝ] V x}

omit [FiniteDimensional ℝ X] [T2Space M] in
/-- The loop of coordinates of `σ / ‖σ‖` in the frame `(e, J e)` along a loop `γ` avoiding the
zeros of `σ` on which `e` has unit length. -/
private theorem exists_frameCoordinate_loop (hL : cov.IsHermitianLine J) {σ e : Π x : M, V x}
    (hσ : ContMDiff 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F)) ∞ (T% σ))
    (he : ContMDiff 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F)) ∞ (T% e)) {γ : Circle → M} (hγ : Continuous γ)
    (hγσ : ∀ ζ, σ (γ ζ) ≠ 0) (he₁ : ∀ ζ, ‖e (γ ζ)‖ = 1) :
    ∃ d : C(Circle, Circle), ∀ ζ, (d ζ : ℂ) =
      inner ℝ (e (γ ζ)) (‖σ (γ ζ)‖⁻¹ • σ (γ ζ)) +
        inner ℝ (J (γ ζ) (e (γ ζ))) (‖σ (γ ζ)‖⁻¹ • σ (γ ζ)) * Complex.I := by
  set c : M → ℂ := fun y ↦ inner ℝ (e y) (‖σ y‖⁻¹ • σ y) +
    inner ℝ (J y (e y)) (‖σ y‖⁻¹ • σ y) * Complex.I
  -- Away from the zeros of `σ`, both coordinates are continuous.
  have hc (y : M) (hy : σ y ≠ 0) : ContinuousAt c y := by
    have hu := TauCeti.VectorBundle.contMDiffAt_inv_norm_smul hσ hy
    have hJe : ContMDiff 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F)) ∞ (T% fun x ↦ J x (e x)) :=
      hL.contMDiff.clm_bundle_apply he
    exact (Complex.continuous_ofReal.continuousAt.comp ((he y).inner_bundle hu).continuousAt).add
      ((Complex.continuous_ofReal.continuousAt.comp
        ((hJe y).inner_bundle hu).continuousAt).mul continuousAt_const)
  have hnorm (ζ : Circle) : ‖c (γ ζ)‖ = 1 := by
    have h := hL.inner_sq_add_inner_apply_sq_eq_norm_sq (he₁ ζ) (‖σ (γ ζ)‖⁻¹ • σ (γ ζ))
    have h₁ : ‖‖σ (γ ζ)‖⁻¹ • σ (γ ζ)‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (hγσ ζ)
    rw [h₁, one_pow] at h
    rw [Complex.norm_add_mul_I, h, Real.sqrt_one]
  refine ⟨⟨fun ζ ↦ ⟨c (γ ζ), mem_sphere_zero_iff_norm.2 (hnorm ζ)⟩, ?_⟩, fun ζ ↦ rfl⟩
  exact (continuous_iff_continuousAt.2 fun ζ ↦ (hc _ (hγσ ζ)).comp hγ.continuousAt).subtype_mk _

/-- A closed ball about `0` whose image under a map `g` continuous at `0` lies in a given
neighbourhood of `g 0` and meets a given finite set at most in `g 0`. -/
private theorem exists_pos_image_closedBall_subset {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg : ContinuousAt g 0) {W : Set M} (hW : W ∈ 𝓝 (g 0)) (Z : Finset M) :
    ∃ b > 0, g '' closedBall 0 b ⊆ W ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, g x ∈ Z → g x = g 0 := by
  have hN : W ∩ ((Z : Set M) \ {g 0})ᶜ ∈ 𝓝 (g 0) :=
    inter_mem hW ((Z.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hg hN)
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (ε / 2) ⊆ g ⁻¹' _ :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  refine ⟨ε / 2, half_pos hε, ?_, fun x hx hxZ ↦ by_contra fun h ↦ (hsub hx).2 ⟨hxZ, h⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (hsub hx).1

variable [ContMDiffCovariantDerivative cov ∞]

/-- **The local data of Chern's computation at a transverse zero.** Let `p` be a point of the
finite zero set `Z` of a section `σ` with transverse zeros. Then there are an
orientation-preserving smooth open embedding `g : ℝ² → M` with `g 0 = p`; radii `r` and `b` with
`0 < r` such that the closed disc of radius `b` meets `Z` only at its centre; a cutoff `ψ` equal to
`1` on the disc of radius `r` and supported in the open disc of radius `b`; a smooth section `e` of
unit length on an open set `W` containing the disc of radius `b`, with smooth phase form `θ`; and a
loop `d` of coordinates of `σ / ‖σ‖` in the frame `(e, J e)` along the circle of radius `r`, whose
degree is the local index of `σ` at `p`. For `p ∉ Z` the statement is empty; it is stated for every
`p` so that the data can be chosen as functions of `p`. -/
private theorem exists_zero_data (hX : finrank ℝ X = 2)
    (oM : Manifold.Orientation 𝓘(ℝ, X) M (Fin 2)) (hL : cov.IsHermitianLine J)
    (o : VectorBundleOrientation F V (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (V x),
      b.toBasis.orientation = o x ∧ J x (b 0) = b 1)
    {σ : Π x : M, V x} (hσ : ContMDiff 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F)) ∞ (T% σ))
    {Z : Finset M} (hZ : ∀ y, σ y = 0 ↔ y ∈ Z)
    (hreg : ∀ y, σ y = 0 → Function.Surjective (sectionLinearization (F := F) 𝓘(ℝ, X) id σ y))
    (p : M) :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → M) (r b : ℝ) (ψ : M → ℝ) (e : Π x : M, V x) (W : Set M)
      (θ : SmoothForm 𝓘(ℝ, X) M ℝ 1) (d : C(Circle, Circle)), p ∈ Z →
      IsOpenEmbedding g ∧
      (∀ x, (Manifold.Orientation.euclideanSpace 2).IsOrientationPreservingAt oM g x) ∧
      g 0 = p ∧ ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, X) ∞ g ∧ 0 < r ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, g x ∈ Z → x = 0) ∧
      ContMDiff 𝓘(ℝ, X) 𝓘(ℝ) 1 ψ ∧ (∀ x ∈ closedBall 0 r, ψ (g x) = 1) ∧
      tsupport ψ ⊆ g '' ball 0 b ∧ ContMDiff 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F)) ∞ (T% e) ∧
      IsOpen W ∧ g '' closedBall 0 b ⊆ W ∧ (∀ y ∈ W, ‖e y‖ = 1) ∧
      (∀ x (v : TangentSpace 𝓘(ℝ, X) x), θ.val x ![v] = cov.phaseForm J e x v) ∧
      (∀ (ζ : Circle) (y : M), y = g (Complex.orthonormalBasisOneI.repr (r * ζ)) →
        (d ζ : ℂ) = inner ℝ (e y) (‖σ y‖⁻¹ • σ y) +
          inner ℝ (J y (e y)) (‖σ y‖⁻¹ • σ y) * Complex.I) ∧
      Circle.degree d.toBasedLoop = o.sectionIndex (n := 1) hL.finrank_eq_two
        (oM.toHomologicalOrientation hX) hσ.continuous p := by
  by_cases hp : p ∈ Z
  swap
  · exact ⟨fun _ ↦ p, 0, 0, 0, 0, ∅, 0, 1, fun h ↦ absurd h hp⟩
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, X)) (n := ∞)
    (F := F) (V := V)
  have : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hX]; norm_num)
  have hp0 : σ p = 0 := (hZ p).2 hp
  -- A positive orthonormal frame `(b₀ 0, J b₀ 0)` at `p`, and a unit section `e` through `b₀ 0`.
  obtain ⟨b₀, hb₀o, hb₀J⟩ := hJo p
  obtain ⟨e, he, hep, W, hW, hpW, he₁⟩ :=
    TauCeti.VectorBundle.exists_contMDiff_section_eq_and_norm_eq_one 𝓘(ℝ, X) F
      (b₀.orthonormal.1 0)
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J e hL.contMDiff he
  -- An oriented parametrization about `p`, and a disc in `W` meeting no other zero.
  obtain ⟨g, hg0, hg, hgs, hgo⟩ :=
    Manifold.Orientation.exists_isOpenEmbedding_contMDiff_isOrientationPreservingAt_euclideanSpace
      oM p
  obtain ⟨b, hb, hbW, hbZ⟩ :=
    exists_pos_image_closedBall_subset hg.continuous.continuousAt (hg0 ▸ hW.mem_nhds hpW) Z
  have hgZ (x) (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b) (hxZ : g x ∈ Z) : x = 0 :=
    hg.injective (hbZ x hx hxZ)
  -- Along small circles about `p` the winding number in the frame `(e, J e)` is the local index.
  have hwind := VectorBundleOrientation.eventually_degree_toBasedLoop_eq_sectionIndex hX o
    hL.finrank_eq_two oM hσ.continuous hp0 ((hσ p).mdifferentiableAt (by simp)) (hreg p hp0)
    (t := ![e, fun x ↦ J x (e x)])
    (Fin.forall_fin_two.2
      ⟨(he p).continuousAt, ((hL.contMDiff.clm_bundle_apply he) p).continuousAt⟩)
    b₀ (Fin.forall_fin_two.2 ⟨hep.symm, by simp [hep, hb₀J]⟩) hb₀o hg0 (hgo 0)
  obtain ⟨r, hrw, hr0, hrb⟩ := (hwind.and (Ioo_mem_nhdsGT hb)).exists
  -- A cutoff equal to `1` on the disc of radius `r`, supported in the open disc of radius `b`.
  obtain ⟨ψ, hψ, hψ1, -, hψb, -⟩ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).image hg.continuous)
      |>.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, X) (hg.isOpenMap _ isOpen_ball)
        (image_mono (closedBall_subset_ball hrb))
  -- The circle of radius `r` lies in `W` and misses the zeros of `σ`.
  have hcirc (ζ : Circle) : Complex.orthonormalBasisOneI.repr (r * ζ) ∈ closedBall 0 b ∧
      Complex.orthonormalBasisOneI.repr (r * ζ) ≠ 0 := by
    have hn : ‖Complex.orthonormalBasisOneI.repr (r * ζ)‖ = r := by
      rw [LinearIsometryEquiv.norm_map, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
    exact ⟨mem_closedBall_zero_iff.2 (hn.trans_le hrb.le), fun h ↦ hr0.ne (by simpa [h] using hn)⟩
  obtain ⟨d, hd⟩ := exists_frameCoordinate_loop hL hσ he
    (γ := fun ζ ↦ g (Complex.orthonormalBasisOneI.repr (r * ζ))) (by fun_prop)
    (fun ζ h ↦ (hcirc ζ).2 (hgZ _ (hcirc ζ).1 ((hZ _).1 h)))
    (fun ζ ↦ he₁ _ (hbW ⟨_, (hcirc ζ).1, rfl⟩))
  exact ⟨g, r, b, ψ, e, W, θ, d, fun _ ↦ ⟨hg, hgo, hg0, hgs, hr0, hgZ, hψ.of_le (by simp),
    fun x hx ↦ hψ1.self_of_nhdsSet _ ⟨x, hx, rfl⟩, hψb, he, hW, hbW, he₁, hθ,
    fun ζ y hy ↦ hy ▸ hd ζ, hrw d fun ζ ↦ by simpa using hd ζ⟩⟩

/-- **The curvature integral of a Hermitian line over a closed surface is `-2π` times its Euler
number.** Let `(V, J, ∇)` be a Hermitian line over a closed surface `M` oriented by `oM`, with real
curvature form `f` (so that `i F_∇ = -f`), and let `o` be the orientation of `V` in which some
orthonormal frame `(b₀, J b₀)` of each fibre is positive, the orientation of `V` as a complex line.
Then `∫_M f = -2π ⟨e(V), [M]⟩`: the integral of `i F_∇ / 2π` over `M` is the Euler class of the
oriented plane bundle `V` evaluated on the fundamental class of `M`. This is rank-one Chern–Weil
on a closed surface, `⟨c₁(V), [M]⟩ = ∫_M i F_∇ / 2π`. -/
theorem integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
    [CompactSpace M] (hX : finrank ℝ X = 2) (oM : Manifold.Orientation 𝓘(ℝ, X) M (Fin 2))
    (hL : cov.IsHermitianLine J) (o : VectorBundleOrientation F V (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (V x),
      b.toBasis.orientation = o x ∧ J x (b 0) = b 1) :
    integralTopForm oM (cov.lineCurvatureForm J) =
      -(2 * π * ((oM.toHomologicalOrientation hX).evalFundamentalClass hX
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
          (o.eulerClass hL.finrank_eq_two)).down) := by
  classical
  -- A section `σ` with finitely many zeros, all transverse.
  obtain ⟨σ, hreg, hZf⟩ := exists_contMDiffSection_regular_finite_zero_of_finrank_eq (n := ∞)
    (X := X) (V := V) (hX.trans hL.finrank_eq_two.symm)
  have hσ : ContMDiff 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F)) ∞ (T% (σ : Π x, V x)) := σ.contMDiff
  set Z := hZf.toFinset
  have hZ (y : M) : σ y = 0 ↔ y ∈ Z := by simp [Z]
  -- The phase form of `σ / ‖σ‖`, as a one-form defined everywhere.
  let η : RoughForm 𝓘(ℝ, X) M ℝ 1 := fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ X ℝ
    (0 : Fin 1) (cov.phaseForm J (fun y ↦ ‖σ y‖⁻¹ • σ y) y)
  choose g r b ψ e W θ d hg ho hg0 hgs hr hgZ hψ hψr hψb he hW hbW he₁ hθ hd hdeg using
    exists_zero_data hX oM hL o hJo hσ hZ hreg
  -- Chern's computation through the local data at the zeros, and the Euler number as the sum of
  -- the local indices.
  rw [integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_sum_degree oM hL hσ hZ (η := η)
      (fun y _ v ↦ ContinuousAlternatingMap.ofSubsingleton_apply_apply ..) (fun _ ↦ ⊤) g
      (fun p hp ↦ (hg p hp).comp (⊤ : TopologicalSpace.Opens _).isOpen.isOpenEmbedding_subtypeVal)
      (fun p hp x _ ↦ ho p hp x) hg0 r b hr (fun _ _ ↦ subset_univ _)
      (fun p hp x _ ↦ (hgs p hp x).of_le (by simp)) hgZ ψ hψ hψr hψb e he W hW hbW he₁ θ hθ d hd,
    VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex o hL.finrank_eq_two
      (oM.toHomologicalOrientation hX) hσ.continuous hX hZf]
  push_cast
  exact congrArg (fun s ↦ -(2 * π * s))
    (Finset.sum_congr rfl fun p hp ↦ congrArg ((↑) : ℤ → ℝ) (hdeg p hp))

end CovariantDerivative.IsHermitianLine
