/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Space
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Analysis.MvPolynomial.PolynomialSpace
import TauCeti.Analysis.Normed.Affine.Simplex
import TauCeti.Analysis.Sobolev.Trace.FlatBoundary
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.NumericalAnalysis.FiniteElement.Boundary

/-!
# Sobolev Lagrange submodules and boundary-vanishing converse

For a simplicial mesh `M`, an additive Haar measure `mu`, an open set `Ω`, an exponent
`1 ≤ p ≤ ∞`, and a polynomial degree `k`, this module defines the Sobolev Lagrange submodules:

* `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p`: elements of `W^{1,p}(Ω)` that agree almost
  everywhere on `Ω` with an element of `M.lagrangeSpace k`.
* `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p0`: the corresponding submodule of `W^{1,p}_0(Ω)`.

Every global Lagrange function is in `L^p(mu)` for any measure finite on compact sets
(`TauCeti.SimplicialMesh.memLp_of_mem_lagrangeSpace`). When `M.domainOpens ≤ Ω`, almost everywhere
agreement on `Ω` determines the Lagrange representative uniquely under any open-positive measure
(`TauCeti.SimplicialMesh.eq_of_ae_eq_of_mem_lagrangeSpace`), inducing the injective linear map
`TauCeti.SimplicialMesh.toLagrangeSpace`, while both Sobolev submodules are finite-dimensional over
`ℝ` for every `Ω`. Finally, combining the flat-boundary balls on open boundary facets with
`TauCeti.W1p.eq_zero_of_ae_eq_zero_of_inner_lt` and density of open facets yields the
boundary-vanishing converse on `frontier M.domain`
(`TauCeti.SimplicialMesh.eq_zero_of_mem_frontier_of_ae_eq_zero_compl`,
`TauCeti.SimplicialMesh.eq_zero_of_mem_frontier_of_mem_w1p0Submodule`,
`TauCeti.SimplicialMesh.eq_zero_of_mem_frontier_of_mem_lagrangeSpace_of_mem_w1p0Submodule`, and
`TauCeti.SimplicialMesh.toLagrangeSpace_eq_zero_of_mem_frontier`).

## Main results

* `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p`, `TauCeti.SimplicialMesh.lagrangeSubmoduleW1p0`:
  Sobolev and zero-boundary Sobolev Lagrange submodules in `W^{1,p}(Ω)` and `W^{1,p}_0(Ω)`.
* `TauCeti.SimplicialMesh.eq_of_ae_eq_of_mem_lagrangeSpace`: uniqueness of a global Lagrange
  function representing an almost-everywhere class on a set containing `M.domainOpens`.
* `TauCeti.SimplicialMesh.memLp_of_mem_lagrangeSpace`: `L^p` membership of global Lagrange
  functions.
* `TauCeti.SimplicialMesh.toLagrangeSpace`: injective linear map extracting the unique continuous
  Lagrange representative when `M.domainOpens ≤ Ω`.
* `TauCeti.SimplicialMesh.finiteDimensional_lagrangeSubmoduleW1p` and
  `TauCeti.SimplicialMesh.finiteDimensional_lagrangeSubmoduleW1p0`: finite-dimensionality.
* `TauCeti.SimplicialMesh.eq_zero_of_mem_frontier_of_ae_eq_zero_compl`,
  `TauCeti.SimplicialMesh.eq_zero_of_mem_frontier_of_mem_w1p0Submodule`,
  `TauCeti.SimplicialMesh.eq_zero_of_mem_frontier_of_mem_lagrangeSpace_of_mem_w1p0Submodule`, and
  `TauCeti.SimplicialMesh.toLagrangeSpace_eq_zero_of_mem_frontier`: boundary vanishing on
  `frontier M.domain` for representatives of `W^{1,p}_0(Ω)`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Theorem 18.8.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 3.3.
-/

public section

noncomputable section

namespace TauCeti.SimplicialMesh

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

section Uniqueness

variable {d : ℕ} (M : SimplicialMesh d)

/-- Two global Lagrange functions agreeing almost everywhere on a set containing `M.domainOpens`
with respect to an open-positive measure are equal everywhere. -/
theorem eq_of_ae_eq_of_mem_lagrangeSpace {mu : Measure (EuclideanSpace ℝ (Fin d))}
    [mu.IsOpenPosMeasure] {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : (M.domainOpens : Set (EuclideanSpace ℝ (Fin d))) ⊆ s) {k₁ k₂ : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ M.lagrangeSpace k₁) (hg : g ∈ M.lagrangeSpace k₂)
    (hfg : f =ᵐ[mu.restrict s] g) : f = g := by
  have hfc := M.continuousOn_of_mem_lagrangeSpace k₁ hf
  have hgc := M.continuousOn_of_mem_lagrangeSpace k₂ hg
  have h_open : EqOn f g M.domainOpens :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hs hfg)
      M.domainOpens.isOpen
      (hfc.mono (M.coe_domainOpens ▸ interior_subset))
      (hgc.mono (M.coe_domainOpens ▸ interior_subset))
  have h_dom : EqOn f g M.domain :=
    h_open.of_subset_closure hfc hgc (M.coe_domainOpens ▸ interior_subset)
      M.closure_domainOpens.symm.subset
  ext x
  by_cases hx : x ∈ M.domain
  · exact h_dom hx
  · rw [((M.mem_lagrangeSpace_iff (k := k₁)).1 hf).1 hx,
      ((M.mem_lagrangeSpace_iff (k := k₂)).1 hg).1 hx]

/-- Every global Lagrange function belongs to `L^p(mu)` for any `p : ℝ≥0∞` and any measure `mu`
finite on compact sets. -/
theorem memLp_of_mem_lagrangeSpace {mu : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasureOnCompacts mu] {p : ℝ≥0∞} {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ M.lagrangeSpace k) : MemLp f p mu := by
  have h_ind : M.domain.indicator f = f := by
    ext x
    by_cases hx : x ∈ M.domain
    · simp [hx]
    · simp [hx, ((M.mem_lagrangeSpace_iff (k := k)).1 hf).1 hx]
  rw [← h_ind, memLp_indicator_iff_restrict M.isClosed_domain.measurableSet.nullMeasurableSet]
  have hcont := M.continuousOn_of_mem_lagrangeSpace k hf
  obtain ⟨C, hC⟩ := M.isCompact_domain.exists_bound_of_continuousOn hcont
  have : IsFiniteMeasure (mu.restrict M.domain) :=
    isFiniteMeasure_restrict.2 M.isCompact_domain.measure_lt_top.ne
  refine MemLp.of_bound (hcont.aestronglyMeasurable M.isClosed_domain.measurableSet) C ?_
  filter_upwards [ae_restrict_mem M.isClosed_domain.measurableSet] with x hx
  exact hC x hx

end Uniqueness

section Submodules

variable {d : ℕ} (M : SimplicialMesh d)
  (mu : Measure (EuclideanSpace ℝ (Fin d))) [mu.IsAddHaarMeasure]
  (Ω : Opens (EuclideanSpace ℝ (Fin d)))
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The submodule of `W^{1,p}(Ω)` consisting of Sobolev functions that agree almost everywhere on
`Ω` with a continuous piecewise polynomial in `M.lagrangeSpace k`. -/
def lagrangeSubmoduleW1p (k : ℕ) : Submodule ℝ (W1p mu Ω p) where
  carrier := {u | ∃ f ∈ M.lagrangeSpace k, W1p.value u =ᵐ[mu.restrict Ω] f}
  zero_mem' := ⟨0, Submodule.zero_mem _, W1p.value_zero_ae⟩
  add_mem' := by
    rintro u v ⟨f, hf, huf⟩ ⟨g, hg, hvg⟩
    exact ⟨f + g, Submodule.add_mem _ hf hg, (W1p.value_add_ae u v).trans (huf.add hvg)⟩
  smul_mem' := by
    rintro c u ⟨f, hf, huf⟩
    exact ⟨c • f, Submodule.smul_mem _ c hf, (W1p.value_smul_ae c u).trans (huf.const_smul c)⟩

theorem mem_lagrangeSubmoduleW1p_iff {k : ℕ} {u : W1p mu Ω p} :
    u ∈ M.lagrangeSubmoduleW1p mu Ω p k ↔
      ∃ f ∈ M.lagrangeSpace k, W1p.value u =ᵐ[mu.restrict Ω] f :=
  (Iff.rfl)

theorem lagrangeSubmoduleW1p_mono : Monotone (M.lagrangeSubmoduleW1p mu Ω p) := by
  intro k₁ k₂ hk u ⟨f, hf, huf⟩
  rw [mem_lagrangeSpace_iff] at hf
  refine ⟨f, (M.mem_lagrangeSpace_iff (k := k₂)).2 ⟨hf.1, fun i => ?_⟩, huf⟩
  obtain ⟨q, hq, hqi⟩ := hf.2 i
  exact ⟨q, polynomialsDegLE_mono _ hk hq, hqi⟩

/-- The submodule of `W^{1,p}_0(Ω)` consisting of zero-boundary Sobolev functions that agree almost
everywhere on `Ω` with an element of `M.lagrangeSpace k`. -/
def lagrangeSubmoduleW1p0 (k : ℕ) : Submodule ℝ (W1p0 mu Ω p) :=
  (M.lagrangeSubmoduleW1p mu Ω p k).comap (w1p0Submodule mu Ω p).toSubmodule.subtype

theorem mem_lagrangeSubmoduleW1p0_iff {k : ℕ} {u : W1p0 mu Ω p} :
    u ∈ M.lagrangeSubmoduleW1p0 mu Ω p k ↔
      ∃ f ∈ M.lagrangeSpace k,
        W1p.value (u : W1p mu Ω p) =ᵐ[mu.restrict Ω] f :=
  (Iff.rfl)

theorem lagrangeSubmoduleW1p0_mono : Monotone (M.lagrangeSubmoduleW1p0 mu Ω p) :=
  fun _ _ hk => Submodule.comap_mono (M.lagrangeSubmoduleW1p_mono mu Ω p hk)

end Submodules

section Representative

variable {d : ℕ} (M : SimplicialMesh d)
  (mu : Measure (EuclideanSpace ℝ (Fin d))) [mu.IsAddHaarMeasure]
  (Ω : Opens (EuclideanSpace ℝ (Fin d)))
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Every Sobolev function in `M.lagrangeSubmoduleW1p mu Ω p k` has a unique representative in
`M.lagrangeSpace k` when `M.domainOpens ≤ Ω`. -/
theorem existsUnique_lagrangeSpace_of_mem_lagrangeSubmoduleW1p (hΩ : M.domainOpens ≤ Ω) {k : ℕ}
    {u : W1p mu Ω p} (hu : u ∈ M.lagrangeSubmoduleW1p mu Ω p k) :
    ∃! f : M.lagrangeSpace k,
      W1p.value u =ᵐ[mu.restrict Ω] (f : EuclideanSpace ℝ (Fin d) → ℝ) := by
  obtain ⟨f, hf, huf⟩ := hu
  refine ⟨⟨f, hf⟩, huf, fun g hg => Subtype.ext ?_⟩
  exact M.eq_of_ae_eq_of_mem_lagrangeSpace hΩ g.property hf (hg.symm.trans huf)

private noncomputable def chooseLagrangeRep (hΩ : M.domainOpens ≤ Ω) {k : ℕ}
    (u : M.lagrangeSubmoduleW1p mu Ω p k) : M.lagrangeSpace k :=
  Classical.choose
    (M.existsUnique_lagrangeSpace_of_mem_lagrangeSubmoduleW1p mu Ω p hΩ u.property).exists

private theorem value_ae_eq_chooseLagrangeRep (hΩ : M.domainOpens ≤ Ω) {k : ℕ}
    (u : M.lagrangeSubmoduleW1p mu Ω p k) :
    W1p.value (u : W1p mu Ω p) =ᵐ[mu.restrict Ω]
      (chooseLagrangeRep M mu Ω p hΩ u : EuclideanSpace ℝ (Fin d) → ℝ) :=
  Classical.choose_spec
    (M.existsUnique_lagrangeSpace_of_mem_lagrangeSubmoduleW1p mu Ω p hΩ u.property).exists

private theorem chooseLagrangeRep_eq_of_ae (hΩ : M.domainOpens ≤ Ω) {k : ℕ}
    (u : M.lagrangeSubmoduleW1p mu Ω p k) {f : M.lagrangeSpace k}
    (huf : W1p.value (u : W1p mu Ω p) =ᵐ[mu.restrict Ω]
      (f : EuclideanSpace ℝ (Fin d) → ℝ)) :
    chooseLagrangeRep M mu Ω p hΩ u = f :=
  Subtype.ext <| M.eq_of_ae_eq_of_mem_lagrangeSpace hΩ
    (chooseLagrangeRep M mu Ω p hΩ u).property f.property
    ((value_ae_eq_chooseLagrangeRep M mu Ω p hΩ u).symm.trans huf)

/-- Linear map sending a Sobolev Lagrange function in `M.lagrangeSubmoduleW1p mu Ω p k` to its
unique continuous representative in `M.lagrangeSpace k` when `M.domainOpens ≤ Ω`. -/
def toLagrangeSpace (hΩ : M.domainOpens ≤ Ω) (k : ℕ) :
    M.lagrangeSubmoduleW1p mu Ω p k →ₗ[ℝ] M.lagrangeSpace k where
  toFun := chooseLagrangeRep M mu Ω p hΩ
  map_add' u v := chooseLagrangeRep_eq_of_ae M mu Ω p hΩ (u + v) <|
    (W1p.value_add_ae (u : W1p mu Ω p) v).trans
      ((value_ae_eq_chooseLagrangeRep M mu Ω p hΩ u).add
        (value_ae_eq_chooseLagrangeRep M mu Ω p hΩ v))
  map_smul' c u := chooseLagrangeRep_eq_of_ae M mu Ω p hΩ (c • u) <|
    (W1p.value_smul_ae c (u : W1p mu Ω p)).trans
      ((value_ae_eq_chooseLagrangeRep M mu Ω p hΩ u).const_smul c)

theorem value_ae_eq_toLagrangeSpace (hΩ : M.domainOpens ≤ Ω) {k : ℕ}
    (u : M.lagrangeSubmoduleW1p mu Ω p k) :
    W1p.value (u : W1p mu Ω p) =ᵐ[mu.restrict Ω]
      (M.toLagrangeSpace mu Ω p hΩ k u : EuclideanSpace ℝ (Fin d) → ℝ) :=
  value_ae_eq_chooseLagrangeRep M mu Ω p hΩ u

theorem toLagrangeSpace_eq_iff (hΩ : M.domainOpens ≤ Ω) {k : ℕ}
    (u : M.lagrangeSubmoduleW1p mu Ω p k) (f : M.lagrangeSpace k) :
    M.toLagrangeSpace mu Ω p hΩ k u = f ↔
      W1p.value (u : W1p mu Ω p) =ᵐ[mu.restrict Ω]
        (f : EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨fun h => h ▸ M.value_ae_eq_toLagrangeSpace mu Ω p hΩ u,
    chooseLagrangeRep_eq_of_ae M mu Ω p hΩ u⟩

theorem toLagrangeSpace_injective (hΩ : M.domainOpens ≤ Ω) (k : ℕ) :
    Function.Injective (M.toLagrangeSpace mu Ω p hΩ k) := by
  intro u v huv
  have hval : W1p.value (u : W1p mu Ω p) =ᵐ[mu.restrict Ω] W1p.value (v : W1p mu Ω p) :=
    (M.value_ae_eq_toLagrangeSpace mu Ω p hΩ u).trans
      (huv ▸ (M.value_ae_eq_toLagrangeSpace mu Ω p hΩ v).symm)
  exact Subtype.ext (W1p.ext_value (Lp.ext hval))

end Representative

section FiniteDimensional

variable {d : ℕ} (M : SimplicialMesh d)
  (mu : Measure (EuclideanSpace ℝ (Fin d))) [mu.IsAddHaarMeasure]
  (Ω : Opens (EuclideanSpace ℝ (Fin d)))
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private def lagrangeToLp (k : ℕ) : M.lagrangeSpace k →ₗ[ℝ] Lp ℝ p (mu.restrict Ω) where
  toFun f := ((M.memLp_of_mem_lagrangeSpace f.property).restrict Ω).toLp f
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' _ _ := MemLp.toLp_const_smul _ _

instance finiteDimensional_lagrangeSubmoduleW1p (k : ℕ) :
    FiniteDimensional ℝ (M.lagrangeSubmoduleW1p mu Ω p k) := by
  let T := lagrangeToLp M mu Ω p k
  have hmaps : ∀ u ∈ M.lagrangeSubmoduleW1p mu Ω p k,
      W1p.valueL.toLinearMap u ∈ LinearMap.range T := by
    rintro u ⟨f, hf, huf⟩
    refine ⟨⟨f, hf⟩, Lp.ext ?_⟩
    dsimp only [T, lagrangeToLp, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ContinuousLinearMap.coe_coe, W1p.valueL_apply]
    exact (MemLp.coeFn_toLp ((M.memLp_of_mem_lagrangeSpace hf).restrict Ω)).trans huf.symm
  let φ := W1p.valueL.toLinearMap.restrict hmaps
  refine FiniteDimensional.of_injective φ fun u v huv => Subtype.ext (W1p.ext_value ?_)
  simpa only [φ, LinearMap.coe_restrict_apply, ContinuousLinearMap.coe_coe, W1p.valueL_apply] using
    congrArg Subtype.val huv

instance finiteDimensional_lagrangeSubmoduleW1p0 (k : ℕ) :
    FiniteDimensional ℝ (M.lagrangeSubmoduleW1p0 mu Ω p k) := by
  have hmaps : ∀ u ∈ M.lagrangeSubmoduleW1p0 mu Ω p k,
      (w1p0Submodule mu Ω p).toSubmodule.subtype u ∈ M.lagrangeSubmoduleW1p mu Ω p k :=
    fun _ hu => hu
  refine FiniteDimensional.of_injective
    (V₂ := M.lagrangeSubmoduleW1p mu Ω p k)
    ((w1p0Submodule mu Ω p).toSubmodule.subtype.restrict hmaps) ?_
  rw [LinearMap.injective_restrict_iff, Submodule.ker_subtype]
  exact disjoint_bot_right

end FiniteDimensional

section BoundaryVanishing

variable {d : ℕ} (M : SimplicialMesh d)
  {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Boundary-vanishing converse for globally extended Sobolev functions.** If `w ∈ W^{1,p}(⊤)`
(`1 ≤ p ≤ ∞`) vanishes almost everywhere outside `M.domain` and agrees almost everywhere on
`M.domainOpens` with a function `f` continuous on `M.domain`, then `f` vanishes everywhere on
`frontier M.domain`. -/
theorem eq_zero_of_mem_frontier_of_ae_eq_zero_compl {w : W1p mu ⊤ p}
    (hwc : W1p.value w =ᵐ[mu.restrict M.domainᶜ] 0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f M.domain) (hwf : W1p.value w =ᵐ[mu.restrict M.domainOpens] f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier M.domain) : f x = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso
    rcases (M.domain : Set (EuclideanSpace ℝ (Fin 0))).eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · simp [h0] at hx
    · have huniv : M.domain = univ := Set.eq_univ_iff_forall.2 fun z => Subsingleton.elim z y ▸ hy
      simp [huniv] at hx
  · have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨i, r, hbf, hx_facet⟩ := M.exists_isBoundaryFacet_mem hx
    obtain ⟨y, hy_mem, hyr, hypos, htend⟩ := (M.cell i).exists_tendsto_openFacet _ hx_facet
    have hy_zero (n : ℕ) : f (y n) = 0 := by
      obtain ⟨ν, δ, hν, hδ, hcell, hpos, hcompl⟩ :=
        M.exists_ball_flat_boundary_of_isBoundaryFacet hbf (hyr n) (hypos n)
      exact W1p.eq_zero_of_ae_eq_zero_of_inner_lt hν hδ (subset_univ _)
        (hf.mono (hcell.trans (M.closedInterior_subset_domain i)))
        (ae_restrict_of_ae_restrict_of_subset hcompl hwc)
        (ae_restrict_of_ae_restrict_of_subset hpos hwf)
    have hcont_seq : Tendsto (fun n => f (y n)) atTop (𝓝 (f x)) := by
      refine (hf x (M.isClosed_domain.closure_subset hx.1)).tendsto.comp ?_
      refine tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall fun n => ?_⟩
      exact M.closedInterior_subset_domain i
        ((M.cell i).closedInterior_faceOpposite_subset_closedInterior r (hy_mem n))
    exact tendsto_nhds_unique hcont_seq (by simp [hy_zero])

/-- **Boundary-vanishing converse on a simplicial mesh.** For any dimension `d`, any additive Haar
measure `mu`, any open `Ω ≥ M.domainOpens`, and any `1 ≤ p ≤ ∞`, if `u ∈ W^{1,p}_0(Ω)` vanishes
almost everywhere on `Ω \ M.domain` and agrees almost everywhere on `M.domainOpens` with a
function `f` continuous on `M.domain`, then `f` vanishes everywhere on `frontier M.domain`. -/
theorem eq_zero_of_mem_frontier_of_mem_w1p0Submodule
    (hΩ : M.domainOpens ≤ Ω) {u : W1p mu Ω p} (hu0 : u ∈ w1p0Submodule mu Ω p)
    (hu_compl : W1p.value u =ᵐ[mu.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ M.domain)] 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f M.domain)
    (huf : W1p.value u =ᵐ[mu.restrict M.domainOpens] f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier M.domain) : f x = 0 := by
  have hwc : W1p.value (W1p0.extendByZeroL le_top ⟨u, hu0⟩ : W1p mu ⊤ p)
      =ᵐ[mu.restrict M.domainᶜ] 0 := by
    have hsub : M.domainᶜ ⊆ ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ M.domain) ∪ (Ω : Set _)ᶜ := by
      intro z hz
      by_cases hzO : z ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
      · exact Or.inl ⟨hzO, hz⟩
      · exact Or.inr hzO
    exact ae_restrict_of_ae_restrict_of_subset hsub <|
      (ae_restrict_union_iff _ _ _).2
        ⟨Filter.EventuallyEq.trans
          (ae_restrict_of_ae_restrict_of_subset sdiff_subset
            (W1p0.value_extendByZeroL_top_ae_restrict ⟨u, hu0⟩))
          hu_compl,
        W1p0.value_extendByZeroL_top_ae_restrict_compl ⟨u, hu0⟩⟩
  have hwf : W1p.value (W1p0.extendByZeroL le_top ⟨u, hu0⟩ : W1p mu ⊤ p)
      =ᵐ[mu.restrict M.domainOpens] f :=
    Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset hΩ
        (W1p0.value_extendByZeroL_top_ae_restrict ⟨u, hu0⟩))
      huf
  exact M.eq_zero_of_mem_frontier_of_ae_eq_zero_compl hwc hf hwf hx

/-- If a Lagrange function in `M.lagrangeSpace k` represents an element of `W^{1,p}_0(Ω)` almost
everywhere on `Ω` with `M.domainOpens ≤ Ω`, then it vanishes everywhere on `frontier M.domain`. -/
theorem eq_zero_of_mem_frontier_of_mem_lagrangeSpace_of_mem_w1p0Submodule {k : ℕ}
    (hΩ : M.domainOpens ≤ Ω) {u : W1p mu Ω p} (hu0 : u ∈ w1p0Submodule mu Ω p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ M.lagrangeSpace k)
    (huf : W1p.value u =ᵐ[mu.restrict Ω] f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier M.domain) : f x = 0 := by
  have hu_compl : W1p.value u =ᵐ[mu.restrict ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ M.domain)] 0 :=
    Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset sdiff_subset huf)
      ((ae_restrict_iff' (Ω.isOpen.sdiff M.isClosed_domain).measurableSet).2 <|
        Eventually.of_forall fun _ hz => ((M.mem_lagrangeSpace_iff (k := k)).1 hf).1 hz.2)
  exact M.eq_zero_of_mem_frontier_of_mem_w1p0Submodule hΩ hu0 hu_compl
    (M.continuousOn_of_mem_lagrangeSpace k hf)
    (ae_restrict_of_ae_restrict_of_subset hΩ huf) hx

/-- The continuous Lagrange representative of a zero-boundary Sobolev Lagrange function vanishes
everywhere on `frontier M.domain`. -/
theorem toLagrangeSpace_eq_zero_of_mem_frontier (hΩ : M.domainOpens ≤ Ω) {k : ℕ}
    (u : M.lagrangeSubmoduleW1p mu Ω p k)
    (hu0 : (u : W1p mu Ω p) ∈ w1p0Submodule mu Ω p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier M.domain) :
    (M.toLagrangeSpace mu Ω p hΩ k u : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
  M.eq_zero_of_mem_frontier_of_mem_lagrangeSpace_of_mem_w1p0Submodule hΩ hu0
    (M.toLagrangeSpace mu Ω p hΩ k u).property
    (M.value_ae_eq_toLagrangeSpace mu Ω p hΩ u) hx

end BoundaryVanishing

end TauCeti.SimplicialMesh
