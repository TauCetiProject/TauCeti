/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Multisection.Normalization
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Multisection.Compact
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.RootMultigraph
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.Topology.FiberBundle.Separation

/-!
# The closed normalization of the root multigraph in a normal bundle

Let `V` be a complex line bundle over a closed Riemann surface `M`, with a real Cauchy–Riemann
operator given in the charts of a finite atlas by `D v = ∂bar v + ν v + μ conj v`, and let `J_N` be
the associated almost complex structure on the total space, whose holomorphic sections are the
solutions of `D v = 0`. A *normal multisection* of degree `m` is a family of multisets of `m` points
in the fibres of `V` whose elementary symmetric functions `b_j` are of class `C¹` and solve

`∂bar b_j + j ν b_j + μ ∑ w, conj w * e_{j-1}(R \ {w}) = 0`,

which is the equation `∂bar w + ν w + μ conj w = 0` for the individual roots `w`, written so that it
makes sense across their collisions. These are the equations satisfied by the coefficients of the
monic polynomial which a limit of Seiberg–Witten vortices attaches to a multiply covered curve.

The main theorem normalizes the multigraph of the roots globally: it is the image, with
multiplicities, of finitely many closed connected Riemann surfaces, mapped to the total space by
`C¹` `J_N`-holomorphic maps, whose projections to `M` are nonconstant holomorphic maps, of total
degree `m` when `M` is connected. So no component is contained in a fibre.

As an application, if `V` has negative degree then the only normal multisection of degree `m` is `m`
times the zero section.

## Main definitions

* `TauCeti.FiniteBundleAtlas.multisectionCoord`: a multisection of `V`, read in a chart of the
  atlas.
* `TauCeti.FiniteBundleAtlas.IsNormalMultisection`: normal multisections of degree `m`.

## Main results

* `TauCeti.FiniteBundleAtlas.isNormalMultisection_singleton_iff`: the normal multisections of degree
  one are the `C¹` solutions of `D v = 0`, written in the charts of the atlas.
* `TauCeti.FiniteBundleAtlas.isNormalMultisection_one_iff`: the same, for a real Cauchy–Riemann
  operator with the given coefficients.
* `TauCeti.FiniteBundleAtlas.IsNormalMultisection.exists_multisectionBranches`: the local
  branches of a normal multisection, given by `C¹` pseudoholomorphic discs in the total space.
* `TauCeti.FiniteBundleAtlas.IsNormalMultisection.exists_normalization`: the closed normalization of
  the root multigraph.
* `TauCeti.FiniteBundleAtlas.IsNormalMultisection.sum_mult_mul_degree_eq`: over a connected base,
  the normalization has total degree `m`.
* `TauCeti.FiniteBundleAtlas.IsNormalMultisection.eq_replicate_zero_of_evalFundamentalClass_neg`:
  confinement to the zero section in negative degree.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom. 44
  (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Filter Complex ComplexConjugate Metric Polynomial
open scoped Manifold ContDiff Topology NNReal TauCeti.ComplexManifold

namespace TauCeti

namespace FiniteBundleAtlas

open SmoothAlmostComplexStructure RiemannSurface MultisectionBranches

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle ℂ V] (A : FiniteBundleAtlas ℂ M ℂ V)

/-- A multisection of a line bundle, read in the chart `i` of a finite bundle atlas: a multiset of
complex numbers depending on the chart coordinate. -/
def multisectionCoord (i : Fin A.n) (R : ∀ x, Multiset (V x)) (z : ℂ) : Multiset ℂ :=
  (R ((A.chart i).symm z)).map fun v ↦ (A.triv i ⟨(A.chart i).symm z, v⟩).2

theorem multisectionCoord_def (i : Fin A.n) (R : ∀ x, Multiset (V x)) (z : ℂ) :
    A.multisectionCoord i R z =
      (R ((A.chart i).symm z)).map fun v ↦ (A.triv i ⟨(A.chart i).symm z, v⟩).2 :=
  (rfl)

@[simp]
theorem card_multisectionCoord (i : Fin A.n) (R : ∀ x, Multiset (V x)) (z : ℂ) :
    Multiset.card (A.multisectionCoord i R z) = Multiset.card (R ((A.chart i).symm z)) :=
  Multiset.card_map _ _

/-- **Normal multisections** of degree `m` for the coefficients `ν`, `μ` of a real Cauchy–Riemann
operator `D v = ∂bar v + ν v + μ conj v` on a line bundle: families of multisets of `m` points in
the fibres whose elementary symmetric functions, read in the charts of the atlas, are of class `C¹`
and solve the equations which `D w = 0` for each root `w` implies for them. -/
structure IsNormalMultisection (ν μ : Fin A.n → ℂ → ℂ) (m : ℕ) (R : ∀ x, Multiset (V x)) :
    Prop where
  /-- Every fibre contains `m` points, with multiplicity. -/
  card_eq : ∀ x, Multiset.card (R x) = m
  /-- The elementary symmetric functions of the roots are of class `C¹`. -/
  contDiffOn_esymm : ∀ i, ∀ j ∈ Finset.Icc 1 m,
    ContDiffOn ℝ 1 (fun z ↦ (A.multisectionCoord i R z).esymm j) (A.image i)
  /-- The equation `∂bar b_j + j ν b_j + μ ∑ w, conj w * e_{j-1}(R \ {w}) = 0`. -/
  conjWirtingerDeriv_esymm_add_add_eq_zero : ∀ i, ∀ z ∈ A.image i, ∀ j ∈ Finset.Icc 1 m,
    conjWirtingerDeriv (fun z ↦ (A.multisectionCoord i R z).esymm j) z 1 +
      j * (A.multisectionCoord i R z).esymm j * ν i z +
      ((A.multisectionCoord i R z).map fun w ↦
        conj w * ((A.multisectionCoord i R z).erase w).esymm (j - 1)).sum * μ i z = 0

@[simp]
theorem multisectionCoord_singleton (i : Fin A.n) (s : ∀ x, V x) (z : ℂ) :
    A.multisectionCoord i (fun x ↦ {s x}) z = {A.coord i s z} := by
  rw [multisectionCoord_def, Multiset.map_singleton, A.coord_def]

/-- A section of the line bundle is a normal multisection of degree one exactly when it is of class
`C¹` and solves `∂bar v + ν v + μ conj v = 0` in the charts of the atlas. -/
theorem isNormalMultisection_singleton_iff {ν μ : Fin A.n → ℂ → ℂ} {s : ∀ x, V x} :
    A.IsNormalMultisection ν μ 1 (fun x ↦ {s x}) ↔
      ∀ i, ContDiffOn ℝ 1 (A.coord i s) (A.image i) ∧ ∀ z ∈ A.image i,
        conjWirtingerDeriv (A.coord i s) z 1 + ν i z * A.coord i s z +
          μ i z * conj (A.coord i s z) = 0 := by
  have h1 (i : Fin A.n) : (fun z ↦ (A.multisectionCoord i (fun x ↦ {s x}) z).esymm 1) =
      A.coord i s := by
    ext z
    simp [Multiset.esymm_one]
  constructor
  · refine fun h i ↦ ⟨h1 i ▸ h.contDiffOn_esymm i 1 (by simp), fun z hz ↦ ?_⟩
    have := h.conjWirtingerDeriv_esymm_add_add_eq_zero i z hz 1 (by simp)
    rw [h1 i, congrFun (h1 i) z] at this
    simp only [multisectionCoord_singleton, Multiset.map_singleton, Multiset.sum_singleton,
      Nat.cast_one, one_mul, Nat.sub_self, Multiset.esymm_zero, mul_one] at this
    linear_combination this
  · refine fun h ↦ ⟨fun _ ↦ Multiset.card_singleton _, fun i j hj ↦ ?_, fun i z hz j hj ↦ ?_⟩
    · obtain rfl : j = 1 := by simpa using hj
      exact h1 i ▸ (h i).1
    · obtain rfl : j = 1 := by simpa using hj
      rw [h1 i, congrFun (h1 i) z]
      simp only [multisectionCoord_singleton, Multiset.map_singleton, Multiset.sum_singleton,
        Nat.cast_one, one_mul, Nat.sub_self, Multiset.esymm_zero, mul_one]
      linear_combination (h i).2 z hz

/-- Over the image of a chart, the points of a multisection are the images of its coordinates under
the chart of the total space. -/
theorem map_mk_eq_map_totalSpaceChart [∀ x, Zero (V x)] {i : Fin A.n} (R : ∀ x, Multiset (V x))
    {z : ℂ} (hz : z ∈ A.image i) :
    (R ((A.chart i).symm z)).map (TotalSpace.mk' ℂ ((A.chart i).symm z)) =
      (A.multisectionCoord i R z).map fun w ↦ A.totalSpaceChart i (z, w) := by
  rw [multisectionCoord_def, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  have h := A.totalSpaceChart_chart_triv (y := ⟨(A.chart i).symm z, v⟩) (A.symm_mem_dom hz)
  rw [(A.chart i).right_inv (A.image_subset_target_inter_preimage_baseSet i hz).1] at h
  exact h.symm

/-- The conjugate linear form on `ℂ` with value `c` at `1`. -/
private def conjForm (c : ℂ) : ℂ →L⋆[ℂ] ℂ := c • ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ)

private theorem conjForm_apply_one (c : ℂ) : conjForm c 1 = c := by simp [conjForm]

variable {A} in
/-- **The equation of a normal multisection, as an equation of conjugate linear forms.** The
coefficients `ν i z` and `μ i z` act through the conjugate linear forms `w ↦ ν i z * conj w` and
`w ↦ μ i z * conj w`, whose values at `1` are the coefficients. -/
theorem IsNormalMultisection.conjWirtingerDeriv_esymm_add_smul_add_smul_eq_zero
    {ν μ : Fin A.n → ℂ → ℂ} {m : ℕ} {R : ∀ x, Multiset (V x)}
    (hR : A.IsNormalMultisection ν μ m R) (i : Fin A.n) {z : ℂ} (hz : z ∈ A.image i) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 m) :
    conjWirtingerDeriv (fun z ↦ (A.multisectionCoord i R z).esymm j) z +
      (j * (A.multisectionCoord i R z).esymm j) •
        (ν i z • ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ)) +
      ((A.multisectionCoord i R z).map fun w ↦
        conj w * ((A.multisectionCoord i R z).erase w).esymm (j - 1)).sum •
        (μ i z • ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ)) = 0 :=
  ContinuousLinearMap.coe_injective (LinearMap.ext_ring (by
    simpa using hR.conjWirtingerDeriv_esymm_add_add_eq_zero i z hz j hj))

/-- A smooth function gives a field of conjugate linear forms which is Lipschitz on compact sets. -/
private theorem exists_holderOnWith_conjForm {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) {K : Set ℂ}
    (hK : IsCompact K) : ∃ C, HolderOnWith C 1 (fun z ↦ conjForm (f z)) K := by
  have h : ContDiff ℝ 1 fun z ↦ conjForm (f z) := (hf.of_le (by simp)).smul contDiff_const
  exact (h.locallyLipschitz (𝕂 := ℝ)).locallyLipschitzOn.exists_holderOnWith_of_isCompact
    le_rfl hK (subset_univ K)

section Normalization

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M]
  {V : M → Type v} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] {A : FiniteBundleAtlas ℂ M ℂ V}
  {ν μ : Fin A.n → ℂ → ℂ} {m : ℕ} {R : ∀ x, Multiset (V x)}

/-- A disc `t ↦ (z₀ + tᵏ, v t)` in `ℂ × ℂ` which is `C¹` and `J_N`-holomorphic, followed by a bundle
chart, is a `C¹` pseudoholomorphic disc in the total space. -/
private theorem contMDiffAt_and_isPseudoholomorphicAt_totalSpaceChart
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    {i : Fin A.n} {z₀ : ℂ} {k : ℕ} {v : ℂ → ℂ} {δ : ℝ} (hv : ContDiffOn ℝ 1 v (ball 0 δ))
    (hJ : IsJHolomorphicOn (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (normalModelStructure (ν i) (μ i)) (fun t ↦ (z₀ + t ^ k, v t)) (ball 0 δ)) {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) δ) (hti : z₀ + t ^ k ∈ A.image i) :
    letI := chartedSpaceTotalSpaceProd ℂ ℂ V
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) 1 (fun t ↦ A.totalSpaceChart i (z₀ + t ^ k, v t)) t ∧
      IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) h.smoothNormalModelStructure
        (fun t ↦ A.totalSpaceChart i (z₀ + t ^ k, v t)) t := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
  have hC : ContDiffAt ℝ 1 (fun t ↦ (z₀ + t ^ k, v t)) t :=
    (contDiffAt_const.add (contDiffAt_id.pow _)).prodMk
      (hv.contDiffAt (isOpen_ball.mem_nhds ht))
  refine ⟨((A.isLocalDiffeomorphAt_totalSpaceChart hti).contMDiffAt.of_le (by simp)).comp
    t hC.contMDiffAt, (h.isPseudoholomorphicAt_comp_iff
      (hC.differentiableAt one_ne_zero).mdifferentiableAt ⟨hti, trivial⟩).2 ?_⟩
  rw [ofComplexManifold_self_eq_constSmooth, isPseudoholomorphicAt_iff_isJHolomorphicAt,
    _root_.funext (AlmostComplexStructure.constSmooth_almostComplexStructureAt _),
    h.almostComplexStructureAt_chartStructure]
  exact (hJ.isJHolomorphicWithinAt ht).isJHolomorphicAt_of_mem_nhds (isOpen_ball.mem_nhds ht)

omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] in
/-- The branches of a multisection of a line bundle given by discs `t ↦ (z₀ + t^(kₐ), vₐ t)` in a
bundle chart, `z₀` the chart coordinate of `x`. -/
private def multisectionBranchesOfDiscs {x : M} {i : Fin A.n} (hx : x ∈ A.dom i) {ι : Type}
    [Fintype ι] {k N : ι → ℕ} {v : ι → ℂ → ℂ} (hk : ∀ a, 0 < k a) (hN : ∀ a, 0 < N a) {ρ : ℝ}
    (hρ : 0 < ρ) (himg : ∀ {s : ℂ}, ‖s‖ < ρ → A.chart i x + s ∈ A.image i)
    (hroots : ∀ s : ℂ, ‖s‖ < ρ → A.multisectionCoord i R (A.chart i x + s) =
      ∑ a, N a • (nthRoots (k a) s).map (v a))
    (hcont : ∀ a, ∀ t : ℂ, ‖t ^ k a‖ < ρ →
      ContinuousAt (fun t ↦ A.totalSpaceChart i (A.chart i x + t ^ k a, v a t)) t)
    (hinj : ∀ a a', ∀ t t' : ℂ, ‖t ^ k a‖ < ρ → ‖t' ^ k a'‖ < ρ → t ≠ 0 →
      (A.chart i x + t ^ k a, v a t) = (A.chart i x + t' ^ k a', v a' t') → a = a' ∧ t = t') :
    MultisectionBranches (fun x ↦ (R x).map (TotalSpace.mk' ℂ x)) x where
  Branch := ι
  sheets := k
  mult := N
  sheets_pos := hk
  mult_pos := hN
  chart := A.chart i
  chart_mem_maximalAtlas :=
    have : IsManifold 𝓘(ℂ) ω M := IsManifold.of_ne_zero ω one_ne_zero inferInstance
    IsManifold.chart_mem_maximalAtlas _
  mem_chart_source := A.dom_subset_chart_source i hx
  radius := ρ
  radius_pos := hρ
  ball_subset_target := fun z hz ↦ (A.image_subset_target_inter_preimage_baseSet i (by
    simpa using himg (mem_ball_iff_norm.1 hz))).1
  disc := fun a t ↦ A.totalSpaceChart i (A.chart i x + t ^ k a, v a t)
  continuousOn_disc := fun a t ht ↦ (hcont a t ht).continuousWithinAt
  eq_sum := fun s hs ↦ by
    rw [mem_ball_zero_iff] at hs
    rw [A.map_mk_eq_map_totalSpaceChart R (himg hs), hroots s hs,
      ← Multiset.coe_mapAddMonoidHom, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_nsmul, Multiset.coe_mapAddMonoidHom, Multiset.map_map]
    refine congrArg (N a • ·) (Multiset.map_congr rfl fun t ht ↦ ?_)
    rw [Function.comp_apply, (mem_nthRoots (hk a)).1 ht]
  eq_and_eq_of_disc_eq := fun a a' t t' ht ht' h0 heq ↦ hinj a a' t t' ht ht' h0
    (A.injOn_totalSpaceChart i ⟨himg ht, trivial⟩ ⟨himg ht', trivial⟩ heq)

/-- **Local branches of a normal multisection.** At every point of the base, a normal multisection
is normalized by finitely many `C¹` discs in the total space, pseudoholomorphic for the normal model
structure: this is the normalization of the root multigraph at a collision, read in a bundle
chart. -/
theorem IsNormalMultisection.exists_multisectionBranches
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hR : A.IsNormalMultisection ν μ m R) (x : M) :
    letI := chartedSpaceTotalSpaceProd ℂ ℂ V
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
    ∃ B : MultisectionBranches (fun x ↦ (R x).map (TotalSpace.mk' ℂ x)) x,
      ∀ a, ∀ t ∈ B.domain a, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) 1 (B.disc a) t ∧
        IsPseudoholomorphicAt (ofComplexManifold ℂ ℂ) h.smoothNormalModelStructure
          (B.disc a) t := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
  obtain ⟨i, hx⟩ := A.exists_mem_dom x
  have hz : A.chart i x ∈ A.image i := A.mem_image.2 ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (A.image i).isOpen _ hz
  obtain ⟨ι, _, k, N, v, ε, hε, δ, _, hk, hN, -, hroots, hnth, hinj, hdisj, -, hvc, hJ, -⟩ :=
    exists_eq_sum_map_nthRoots_isJHolomorphicOn_of_isPreconnected (m := m)
      (b := fun j z ↦ (A.multisectionCoord i R z).esymm j) (R := A.multisectionCoord i R)
      (ν := fun z ↦ conjForm (ν i z)) (μ := fun z ↦ conjForm (μ i z)) (α := 1)
      isOpen_ball (convex_ball (A.chart i x) r).isPreconnected
      (fun j hj ↦ (hR.contDiffOn_esymm i j hj).mono hrU)
      (fun z _ ↦ ⟨(A.card_multisectionCoord i R z).trans (hR.card_eq _), fun _ _ ↦ rfl⟩) one_pos
      (fun K _ hK ↦ exists_holderOnWith_conjForm (h.contDiff_coeff i).1 hK)
      (fun K _ hK ↦ exists_holderOnWith_conjForm (h.contDiff_coeff i).2 hK)
      (fun z hz j hj ↦ hR.conjWirtingerDeriv_esymm_add_smul_add_smul_eq_zero i (hrU hz) hj)
      (mem_ball_self hr)
  simp only [conjForm_apply_one] at hJ
  -- over the disc of radius `min ε r` the branches lie in the discs of parameters of radius `δ`
  have hdom (a : ι) {t : ℂ} (ht : ‖t ^ k a‖ < min ε r) : t ∈ ball (0 : ℂ) δ :=
    hnth a (t ^ k a) (mem_ball_zero_iff.2 (ht.trans_le (min_le_left _ _))) t
      ((mem_nthRoots (hk a)).2 rfl)
  have himg {s : ℂ} (hs : ‖s‖ < min ε r) : A.chart i x + s ∈ A.image i :=
    hrU (by simpa [mem_ball, dist_eq_norm] using hs.trans_le (min_le_right _ _))
  have hdisc (a : ι) (t : ℂ) (ht : ‖t ^ k a‖ < min ε r) :=
    contMDiffAt_and_isPseudoholomorphicAt_totalSpaceChart h (hvc a) (hJ a) (hdom a ht) (himg ht)
  refine ⟨multisectionBranchesOfDiscs hx hk hN (lt_min hε hr) himg
    (fun s hs ↦ hroots s (mem_ball_zero_iff.2 (hs.trans_le (min_le_left _ _))))
    (fun a t ht ↦ (hdisc a t ht).1.continuousAt) fun a a' t t' ht ht' h0 heq ↦ ?_,
    fun a t ht ↦ hdisc a t (mem_domain.1 ht)⟩
  obtain rfl : a = a' := by
    by_contra haa'
    exact hdisj a a' haa' t (hdom a ht) t' (hdom a' ht') h0 heq
  exact ⟨rfl, hinj a (hdom a ht) (hdom a ht') heq⟩

/-- **The closed normalization of the root multigraph.** Over a closed Riemann surface, a normal
multisection has a normalization by finitely many closed connected Riemann surfaces, mapped to the
total space by `C¹` maps which are pseudoholomorphic for the normal model structure and lie over
nonconstant holomorphic maps to the base. When `M` is connected, the total degree of these is `m`,
by `TauCeti.FiniteBundleAtlas.IsNormalMultisection.sum_mult_mul_degree_eq`. -/
theorem IsNormalMultisection.exists_normalization [CompactSpace M] [T2Space M]
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hR : A.IsNormalMultisection ν μ m R) :
    letI := chartedSpaceTotalSpaceProd ℂ ℂ V
    haveI := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
    ∃ 𝒩 : MultisectionNormalization.{u, max u v, max u v}
        fun x ↦ (R x).map (TotalSpace.mk' ℂ x), ∀ c,
      (∀ s, 𝒩.proj c s = (𝒩.map c s).proj) ∧
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 (𝒩.map c) ∧
      IsPseudoholomorphic (ofComplexManifold ℂ (𝒩.Surface c)) h.smoothNormalModelStructure
        (𝒩.map c) := by
  let _ := chartedSpaceTotalSpaceProd ℂ ℂ V
  have _ := isManifold_chartedSpaceOfModelProd (𝕜 := ℝ) (E := ℂ) (E' := ℂ) (n := ∞)
      (M := TotalSpace ℂ V)
  choose B hB using fun x ↦ hR.exists_multisectionBranches h x
  obtain ⟨𝒩, hproj, hloc⟩ := exists_multisectionNormalization
    (FiberBundle.continuous_proj ℂ V) (fun x e he ↦ by
      obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 he
      rfl) B
  refine ⟨𝒩, fun c ↦ ⟨hproj c, ?_, isPseudoholomorphic_iff.2 fun s ↦ ?_⟩⟩
  · rw [← modelWithCornersSelf_prod]
    intro s
    obtain ⟨x, a, ψ, hψ, hψs, hev⟩ := hloc c s
    have hψ' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ s := by
      have := hψ.restrictScalars ℝ
      rw [modelWithCornersSelf_restrictScalars] at this
      exact this.of_le (by simp)
    exact ((hB x a _ hψs).1.comp s hψ').congr_of_eventuallyEq hev
  · obtain ⟨x, a, ψ, hψ, hψs, hev⟩ := hloc c s
    exact ((hB x a _ hψs).2.comp (isPseudoholomorphicAt_ofComplexManifold_iff.2
      (hψ.mdifferentiableAt (by simp)))).congr_of_eventuallyEq hev

omit [IsManifold 𝓘(ℂ, ℂ) ∞ M] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] in
/-- **The total degree of a normalization of a normal multisection.** Over a connected base, the
projections of the components of a normalization of a normal multisection of degree `m` have total
degree `m`, counted with multiplicity. -/
theorem IsNormalMultisection.sum_mult_mul_degree_eq [IsManifold 𝓘(ℂ) 1 M] [T2Space M]
    [ConnectedSpace M] (hR : A.IsNormalMultisection ν μ m R)
    (𝒩 : MultisectionNormalization fun x ↦ (R x).map (TotalSpace.mk' ℂ x)) :
    ∑ c, 𝒩.mult c * degree (𝒩.proj c) = m := by
  rw [← 𝒩.card_eq_sum_mult_mul_degree (Classical.arbitrary M), Multiset.card_map, hR.card_eq]

end Normalization

section DegreeOne

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M ℂ V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  {ν μ : Fin A.n → ℂ → ℂ}

/-- **Normal multisections of degree one are the solutions of the operator.** Let `ν` and `μ` be the
zeroth-order coefficients of a real Cauchy–Riemann operator `D` in the charts of `A`. The normal
multisections of degree one for `ν` and `μ` are the families `x ↦ {s x}` for the `C¹` sections `s`
with `D s = 0`. -/
theorem isNormalMultisection_one_iff
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    {R : ∀ x, Multiset (V x)} :
    A.IsNormalMultisection ν μ 1 R ↔ ∃ s : Π x, V x,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 1 (fun x ↦ TotalSpace.mk' ℂ x (s x)) ∧
        D s = 0 ∧ R = fun x ↦ {s x} := by
  constructor
  · intro hR
    choose s hs using fun x ↦ Multiset.card_eq_one.1 (hR.card_eq x)
    obtain rfl : R = fun x ↦ {s x} := funext hs
    have h := A.isNormalMultisection_singleton_iff.1 hR
    have hsc := A.contMDiff_of_forall_contDiffOn_coord fun i ↦ (h i).1
    refine ⟨s, hsc, funext fun x ↦ ?_, rfl⟩
    obtain ⟨i, hx⟩ := A.exists_mem_dom x
    exact (A.conjWirtingerDeriv_coord_add_add_eq_zero_iff hD hZ
      (hsc.mdifferentiable one_ne_zero x) hx).1 ((h i).2 _ (A.mem_image.2 ⟨x, hx, rfl⟩))
  · rintro ⟨s, hs, hs0, rfl⟩
    refine A.isNormalMultisection_singleton_iff.2 fun i ↦
      ⟨A.contDiffOn_coord_image hs i, fun z hz ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hz
    exact (A.conjWirtingerDeriv_coord_add_add_eq_zero_iff hD hZ
      (hs.mdifferentiable one_ne_zero x) hx).2 (congrFun hs0 x)

end DegreeOne

section NegativeDegree

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  {V : M → Type} [TopologicalSpace (TotalSpace ℂ V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℝ, ℂ)] {A : FiniteBundleAtlas ℂ M ℂ V}
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  {ν μ : Fin A.n → ℂ → ℂ} {m : ℕ} {R : ∀ x, Multiset (V x)}

/-- **Confinement in negative degree.** Let `D` be a smooth real Cauchy–Riemann operator on a line
bundle of negative degree over a closed connected Riemann surface. Suppose that `ν` and `μ` are the
zeroth-order coefficients of `D` in the charts of `A`, so that `D v = ∂bar v + ν v + μ conj v`, and
that the bundle charts of `A` form a normal model atlas for `ν` and `μ`. Then the only normal
multisection of degree `m` for `ν` and `μ` is `m` times the zero section. -/
theorem IsNormalMultisection.eq_replicate_zero_of_evalFundamentalClass_neg
    (hD : IsRealCauchyRiemannOperator ℂ (ofComplexManifold ℂ M) D)
    (hDs : ContMDiffCovariantDerivativeOn ℂ ∞ D univ)
    (h : letI := chartedSpaceTotalSpaceProd ℂ ℂ V
      IsNormalModelAtlas A.totalSpaceChart (fun i ↦ (A.image i : Set ℂ) ×ˢ univ) ν μ)
    (hZ : ∀ i, ∀ z ∈ A.image i, ∀ v, A.chartZeroOrder D i z v 1 = ν i z * v + μ i z * conj v)
    (hR : A.IsNormalMultisection ν μ m R)
    (hneg : ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ V (r := 0) (Module.finrank_self ℂ))).down < 0)
    (x : M) : R x = Multiset.replicate m 0 := by
  have : IsManifold 𝓘(ℂ) 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨𝒩, h𝒩⟩ := hR.exists_normalization h
  refine Multiset.eq_replicate.2 ⟨hR.card_eq x, fun v hv ↦ ?_⟩
  -- the root `v` lies on a component, which lies on the zero section
  obtain ⟨c, s, -, hs⟩ := 𝒩.mem_iff.1 (Multiset.mem_map_of_mem (TotalSpace.mk' ℂ x) hv)
  obtain ⟨hproj, hsmooth, hhol⟩ := h𝒩 c
  obtain ⟨s₁, s₂, hne⟩ := (𝒩.proj c).nonconstant
  have h0 := A.snd_eq_zero_of_evalFundamentalClass_neg hD hDs h hZ hsmooth hhol
    ⟨s₁, s₂, fun hss ↦ hne ((hproj s₁).trans ((congrArg _ hss).trans (hproj s₂).symm))⟩ hneg s
  rw [hs] at h0
  exact h0

end NegativeDegree

end FiniteBundleAtlas

end TauCeti
