/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Coordinates
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Calculus.IteratedFDeriv.Mul
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module

/-!
# Differential operators between vector bundles in local coordinates

Let `M` be a Hausdorff manifold modelled on a finite-dimensional real space `E`, and let `V` and
`W` be smooth real vector bundles over `M` with finite-dimensional model fibres `F` and `F'`. A
linear map `P : Γ(V) → Γ(W)` between the smooth sections is a differential operator of order at
most `m` in Grothendieck's sense (`TauCeti.differentialOperators`) when all its `(m + 1)`-fold
commutators with multiplication by smooth functions vanish; no continuity of `P` is assumed. The
classical notion asks instead that in every chart `e` of the maximal atlas, with coordinates along a
basis `b` of `E`, and in all frames `tV` of `V` and `tW` of `W` over the chart source, `P` be a
finite coordinate expression with matrix-valued coefficients:

`tW (P s x) = ∑_{|α| ≤ m} c_α(e x) (∂^α (tV s ∘ e⁻¹)(e x))`,  `x ∈ e.source`,

where `tV s ∘ e⁻¹ : y ↦ tV (s (e⁻¹ y))` reads the section `s` in the chart and the frame, `∂^α` is
the iterated derivative along the basis vectors, each `bᵢ` taken `αᵢ` times
(`TauCeti.multiIndexWord`), and the coefficients `c_α : E → (F →L[ℝ] F')` are smooth on the chart
target. This file proves that the two notions agree
(`Module.Basis.mem_differentialOperators_section_iff_forall_exists_contDiffOn_apply_eq_sum`) and
that the coefficients are unique. It is the bundle version of
`Module.Basis.mem_differentialOperators_iff_forall_exists_contDiffOn_apply_eq_sum`, for operators on
the smooth functions.

* Grothendieck's operators have coordinate expressions in every chart and frames
  (`OpenPartialHomeomorph.exists_contDiffOn_forall_continuousLinearMapAt_apply_eq_sum`). Near each
  point `y` of the chart target choose a cutoff `θ` equal to `1` near `y`. Near `e⁻¹ y` a section
  `s` is the sum of the sections `tV⁻¹ ((θ fⱼ) • vⱼ) ∘ e`, where `(vⱼ)` is a basis of `F` and `fⱼ`
  is the `j`-th frame coefficient of `s` read in the chart and cut off by `θ`. So, `P` being local,
  each coefficient of `tW (P s)` along the dual basis `(ℓᵢ)` of `F'` near `e⁻¹ y` is a sum of
  values of the entries `(ℓᵢ, vⱼ)` of the chart compression of `P` by `θ`
  (`OpenPartialHomeomorph.continuousLinearMapAt_apply_eq_sum_sectionChartCompression`). These
  entries are differential operators on `C^∞(E)`
  (`OpenPartialHomeomorph.sectionChartCompression_mem_differentialOperators`), hence coordinate
  expressions with smooth coefficients, and the coefficients for two cutoffs agree near every point
  where both are `1`, so they glue to smooth matrix-valued coefficients on the whole chart target.
* The values `c_α(e x)`, `|α| ≤ m`, are determined by the values `tW (P s x)`
  (`OpenPartialHomeomorph.eq_of_forall_sum_apply_iteratedFDeriv_continuousLinearMapAt_eq`): testing
  on sections `f • σ`, where `σ` has constant frame coefficients `v` near `x`, reduces this to the
  uniqueness of scalar coordinate expressions
  (`OpenPartialHomeomorph.eq_of_forall_sum_mul_iteratedFDeriv_comp_symm_eq`).
* Conversely, an operator whose value at each point `x` only depends on the derivatives of order at
  most `m` at `e x` of the chart and frame expression `tV s ∘ e⁻¹` of `s`, for some chart `e` and
  frame `tV` around `x`, is a differential operator of order at most `m`
  (`TauCeti.mem_differentialOperators_section_of_forall_apply_eq_zero_of_iteratedFDeriv_eq_zero`):
  a section in `I_x ^ (m + 1) Γ(V)`, for the ideal `I_x` of smooth functions vanishing at `x`, has
  such a vanishing jet
  (`iteratedFDeriv_continuousLinearMapAt_eq_zero_of_mem_smoothVanishingIdeal_pow_smul_top` in the
  namespace `OpenPartialHomeomorph`), and `P` has order at most `m` exactly when it kills these
  sections at `x` (`TauCeti.mem_differentialOperators_section_iff_forall_apply_eq_zero`).

## Main results

* `OpenPartialHomeomorph.exists_contDiffOn_forall_continuousLinearMapAt_apply_eq_sum`: a
  differential operator of order at most `m` between bundles is a coordinate expression of order
  `m` with smooth matrix-valued coefficients in every chart and frames.
* `OpenPartialHomeomorph.eq_of_forall_sum_apply_iteratedFDeriv_continuousLinearMapAt_eq`: the
  coefficients are unique.
* `TauCeti.mem_differentialOperators_section_of_forall_apply_eq_zero_of_iteratedFDeriv_eq_zero`:
  operators depending only on jets in charts and frames are differential operators.
* `Module.Basis.mem_differentialOperators_section_iff_forall_exists_contDiffOn_apply_eq_sum`: the
  differential operators of order at most `m` between bundles are exactly the operators which are
  coordinate expressions of order `m` with smooth matrix-valued coefficients in every chart and
  frames.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §§12, 19.
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §2 (differential operators between vector bundles in local frames).
-/

public section

noncomputable section

open Set Filter Finset Topology TauCeti Bundle
open scoped ContDiff Manifold Distributions

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W 𝓘(ℝ, E)]
  (tV : Trivialization F (π F V)) [MemTrivializationAtlas tV] (hV : e.source ⊆ tV.baseSet)
  (tW : Trivialization F' (π F' W)) [MemTrivializationAtlas tW] (hW : e.source ⊆ tW.baseSet)

/-! ### Derivatives of sections read in a chart and a frame -/

omit [T2Space M] in
include he hV in
/-- Near a point `y` such that the cutoff `φ` is `1` near `y`, the derivatives at `y` of the
`ℓ`-coefficient `φ · ℓ (tV s ∘ e⁻¹)` of a section `s` are `ℓ` applied to the derivatives of its
frame coefficients `tV s ∘ e⁻¹`. -/
theorem iteratedFDeriv_sectionCutoffPushforward {φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {y : E}
    (hy : y ∈ e.target) (hφ : (φ : E → ℝ) =ᶠ[𝓝 y] 1) (ℓ : F →L[ℝ] ℝ) (s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯)
    (k : ℕ) :
    iteratedFDeriv ℝ k (e.sectionCutoffPushforward he tV hV φ ℓ s) y =
      ℓ.compContinuousMultilinearMap (iteratedFDeriv ℝ k
        (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) y) := by
  rw [((e.sectionCutoffPushforward_eventuallyEq he tV hV hφ ℓ s).iteratedFDeriv ℝ k).eq_of_nhds]
  exact ℓ.iteratedFDeriv_comp_left
    (e.contDiffAt_continuousLinearMapAt_symm_apply tV (contMDiffOn_symm_of_mem_maximalAtlas he) s
      hy (hV (e.map_target hy)))
    (by exact_mod_cast le_top)

omit [T2Space M] in
include he in
/-- **Sections in a power of the vanishing ideal have vanishing jets in charts and frames.** If
`s ∈ I_x ^ (m + 1) Γ(V)`, then the frame coefficients `tV s ∘ e⁻¹` of `s`, read in a chart `e` of
the maximal atlas and a frame `tV` around `x`, have vanishing derivatives of order at most `m` at
`e x`. -/
theorem iteratedFDeriv_continuousLinearMapAt_eq_zero_of_mem_smoothVanishingIdeal_pow_smul_top
    {x : M} (hx : x ∈ e.source) (hxV : x ∈ tV.baseSet) {m : ℕ} {s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯}
    (hs : s ∈ smoothVanishingIdeal 𝓘(ℝ, E) x ^ (m + 1) •
      (⊤ : Submodule C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯)) {k : ℕ} (hk : k ≤ m) :
    iteratedFDeriv ℝ k (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x) =
      0 := by
  have hy : e.symm (e x) ∈ tV.baseSet := by rwa [e.left_inv hx]
  have hG (t : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) := e.contDiffAt_continuousLinearMapAt_symm_apply tV
    (contMDiffOn_symm_of_mem_maximalAtlas he) t (e.map_source hx) hy
  refine Submodule.smul_induction_on (p := fun s ↦ ∀ k ≤ m,
    iteratedFDeriv ℝ k (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x) = 0)
    hs (fun f hf t _ k hk ↦ ?_) (fun a b ha hb k hk ↦ ?_) k hk
  · -- The frame coefficients of `f • t` are those of `t` times the chart expression `g` of `f`,
    -- which vanishes to order `m + 1` at `e x`.
    set g : E → ℝ := (f : M → ℝ) ∘ e.symm
    have hg : ContDiffAt ℝ ∞ g (e x) :=
      ContMDiffAt.contDiffAt_comp_symm_of_mem_maximalAtlas f.contMDiff.contMDiffAt he hx
    let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
    have hfun : (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) ((f • t) (e.symm y))) =
        fun y ↦ (L ∘ g) y (tV.continuousLinearMapAt ℝ (e.symm y) (t (e.symm y))) := by
      funext y
      simp [L, g]
    rw [hfun]
    refine iteratedFDeriv_clm_apply_eq_zero_of_lt_add (L.contDiff.contDiffAt.comp _ hg) (hG t)
      (m := m + 1) (n := 0) (fun i hi ↦ ?_) (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) (by omega)
      (by exact_mod_cast le_top)
    rw [L.iteratedFDeriv_comp_left hg (by exact_mod_cast le_top),
      e.iteratedFDeriv_comp_symm_eq_zero_of_mem_smoothVanishingIdeal_pow he hx hf (by omega)]
    ext
    simp [ContinuousLinearMap.compContinuousMultilinearMap_coe]
  · have hfun : (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) ((a + b) (e.symm y))) =
        (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (a (e.symm y))) +
          fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (b (e.symm y)) := by
      funext y
      simp
    rw [hfun, iteratedFDeriv_add_apply ((hG a).of_le (by exact_mod_cast le_top))
      ((hG b).of_le (by exact_mod_cast le_top)), ha k hk, hb k hk, add_zero]

/-! ### Chart compressions of local operators -/

section Local

variable {P : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', W⟯}
  (hP : ∀ (s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) (x : M), (∀ᶠ y in 𝓝 x, s y = 0) → P s x = 0)
include he hV hW hP

/-- **Chart compressions between bundles agree where their cutoffs are `1`.** If two cutoffs `θ`
and `θ'` are both `1` near `y`, the `(ℓ, v)` entries of the compressions of a local operator `P`
by `θ` and by `θ'` take the same values near `y`. -/
theorem eventually_sectionChartCompression_apply_eq {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {y : E} (hy : y ∈ e.target) (hθ : (θ : E → ℝ) =ᶠ[𝓝 y] 1) (hθ' : (θ' : E → ℝ) =ᶠ[𝓝 y] 1)
    (ℓ : F' →L[ℝ] ℝ) (v : F) :
    ∀ᶠ z in 𝓝 y, ∀ g, e.sectionChartCompression he tV hV tW hW θ θ ℓ v P g z =
      e.sectionChartCompression he tV hV tW hW θ' θ' ℓ v P g z := by
  filter_upwards [e.open_target.mem_nhds hy, hθ.eventually_nhds, hθ'.eventually_nhds]
    with z hz (hθz : (θ : E → ℝ) =ᶠ[𝓝 z] 1) (hθ'z : (θ' : E → ℝ) =ᶠ[𝓝 z] 1) g
  have hzx : e (e.symm z) = z := e.right_inv hz
  have hz' := e.map_target hz
  -- The two pulled back sections agree near `e⁻¹ z`, so `P` takes the same value on them there.
  have hsub := hP (e.sectionCutoffPullback he tV hV θ v g - e.sectionCutoffPullback he tV hV θ' v g)
    (e.symm z) (by
      filter_upwards [e.sectionCutoffPullback_eventuallyEq he tV hV hz' (hzx ▸ hθz) v g,
        e.sectionCutoffPullback_eventuallyEq he tV hV hz' (hzx ▸ hθ'z) v g] with x' h₁ h₂
      rw [ContMDiffSection.coe_sub, Pi.sub_apply, h₁, h₂, sub_self])
  rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub
  rw [sectionChartCompression_apply, sectionChartCompression_apply, hθz.eq_of_nhds,
    hθ'z.eq_of_nhds, hsub]

/-- **A local operator between bundles read through chart compressions.** Let `(vⱼ)` be a basis of
the model fibre of `V`, and let the cutoff `θ` be `1` near `e x`. The coefficient along `ℓ`, in the
frame `tW`, of the value of a local operator `P` on a section `s` at `x` is the sum over `j` of the
values at `e x` of the `(ℓ, vⱼ)` entries of the compression of `P` by `θ` on the `j`-th frame
coefficient of `s`, read in the chart and cut off by `θ`. -/
theorem continuousLinearMapAt_apply_eq_sum_sectionChartCompression [FiniteDimensional ℝ F]
    {ι : Type*} [Fintype ι] (bF : Module.Basis ι ℝ F) {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {x : M} (hx : x ∈ e.source) (hθ : (θ : E → ℝ) =ᶠ[𝓝 (e x)] 1) (ℓ : F' →L[ℝ] ℝ)
    (s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    ℓ (tW.continuousLinearMapAt ℝ x (P s x)) =
      ∑ j, e.sectionChartCompression he tV hV tW hW θ θ ℓ (bF j) P
        (e.sectionCutoffPushforward he tV hV θ (bF.coord j).toContinuousLinearMap s) (e x) := by
  -- Near `x`, `s` is the sum of the sections pulled back from its cut-off frame coefficients.
  have hs := hP (s - ∑ j, e.sectionCutoffPullback he tV hV θ (bF j)
      (e.sectionCutoffPushforward he tV hV θ (bF.coord j).toContinuousLinearMap s)) x (by
    filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx).eventually hθ,
      eventually_all.2 fun j ↦ e.sectionCutoffPullback_eventuallyEq he tV hV hx hθ (bF j)
        (e.sectionCutoffPushforward he tV hV θ (bF.coord j).toContinuousLinearMap s)]
      with x' hx' hθx' hj
    rw [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
      sub_eq_zero]
    simp only [hj, sectionCutoffPushforward_apply, hθx', Pi.one_apply, one_mul,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, ← map_sum, bF.sum_repr]
    rw [e.left_inv hx']
    exact (tV.symmL_continuousLinearMapAt (R := ℝ) (hV hx') (s x')).symm)
  rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero, map_sum,
    ContMDiffSection.coe_sum, Finset.sum_apply] at hs
  rw [hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sectionChartCompression_apply, e.left_inv hx, hθ.eq_of_nhds, Pi.one_apply, one_mul]

end Local

/-! ### Coordinate expressions in a chart and frames -/

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ} (b : Module.Basis (Fin n) ℝ E)

include he hV hW in
/-- The coordinate expression of a differential operator between bundles at a single point `x`,
with the coefficients of the compressions by one cutoff `θ` equal to `1` near `e x`: the matrix of
the coefficient of `∂^α` in the bases `bF` and `bF'` of the model fibres has the entries
`coordinateCoeff b.smoothCoord` of the `(bF'.coord i, bF j)` entries of the compression by `θ`. -/
private theorem continuousLinearMapAt_apply_eq_sum_coordinateCoeff {ι κ : Type*} [Fintype ι]
    [Fintype κ] [FiniteDimensional ℝ F] [FiniteDimensional ℝ F']
    (bF : Module.Basis ι ℝ F) (bF' : Module.Basis κ ℝ F')
    {P : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', W⟯} {m : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m) {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {x : M}
    (hx : x ∈ e.source) (hθ : (θ : E → ℝ) =ᶠ[𝓝 (e x)] 1) (s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    tW.continuousLinearMapAt ℝ x (P s x) = ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
      (∑ i, ∑ j, coordinateCoeff b.smoothCoord (e.sectionChartCompression he tV hV tW hW θ θ
          (bF'.coord i).toContinuousLinearMap (bF j) P) α (e x) •
            (bF.coord j).toContinuousLinearMap.smulRight (bF' i))
        (iteratedFDeriv ℝ (∑ i, α i)
          (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
            (b ∘ multiIndexWord α)) := by
  classical
  have hy : e x ∈ e.target := e.map_source hx
  refine bF'.ext_elem fun i ↦ ?_
  -- Each entry of the compression by `θ` is a coordinate expression on `C^∞(E)`, evaluated on the
  -- cut-off frame coefficients of `s`.
  have hentry (j) : e.sectionChartCompression he tV hV tW hW θ θ
      (bF'.coord i).toContinuousLinearMap (bF j) P
      (e.sectionCutoffPushforward he tV hV θ (bF.coord j).toContinuousLinearMap s) (e x) =
        ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k, coordinateCoeff b.smoothCoord
          (e.sectionChartCompression he tV hV tW hW θ θ (bF'.coord i).toContinuousLinearMap (bF j)
            P) α (e x) * bF.repr (iteratedFDeriv ℝ (∑ i, α i)
              (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
                (b ∘ multiIndexWord α)) j := by
    conv_lhs => rw [b.eq_coordinateOperator_coordinateCoeff
      (e.sectionChartCompression_mem_differentialOperators he tV hV tW hW θ θ _ (bF j) hP),
      coordinateOperator_apply]
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply, smul_eq_mul, ContMDiffMap.coe_mul,
      Pi.mul_apply, multiIndexDeriv_apply_eq_iteratedFDeriv_multiIndexWord,
      e.iteratedFDeriv_sectionCutoffPushforward he tV hV hy hθ,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  -- The `i`-th coefficient of a value of the matrix.
  have hcoeff (a : κ → ι → ℝ) (w : F) :
      bF'.repr ((∑ i', ∑ j, a i' j • (bF.coord j).toContinuousLinearMap.smulRight (bF' i')) w) i =
        ∑ j, a i j * bF.repr w j := by
    rw [← bF'.coord_apply]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, map_sum, map_smul,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi']) (by simp)]
    simp
  -- Read the `i`-th coefficient of the left side through the compression by `θ`.
  have hℓ := e.continuousLinearMapAt_apply_eq_sum_sectionChartCompression he tV hV tW hW
    (fun s x hs ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP hs) bF hx hθ
    (bF'.coord i).toContinuousLinearMap s
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] at hℓ
  simp only [hℓ, hentry, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, hcoeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]

include he hV hW in
/-- **Differential operators between bundles in local coordinates.** In every chart `e` of the
maximal atlas and frames `tV` and `tW` over its source, a differential operator `P : Γ(V) → Γ(W)`
of order at most `m` is a coordinate expression

`tW (P s x) = ∑_{|α| ≤ m} c_α(e x) (∂^α (tV s ∘ e⁻¹)(e x))`,  `x ∈ e.source`,

with coefficients `c_α : E → (F →L[ℝ] F')` smooth on the chart target, where `∂^α` is the iterated
derivative along the basis vectors `bᵢ`, each taken `αᵢ` times. -/
theorem exists_contDiffOn_forall_continuousLinearMapAt_apply_eq_sum [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ F'] {P : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', W⟯} {m : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m) :
    ∃ c : (Fin n → ℕ) → E → F →L[ℝ] F', (∀ α, ContDiffOn ℝ ∞ (c α) e.target) ∧
      ∀ x ∈ e.source, ∀ s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
        tW.continuousLinearMapAt ℝ x (P s x) = ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          c α (e x) (iteratedFDeriv ℝ (∑ i, α i)
            (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
              (b ∘ multiIndexWord α)) := by
  classical
  set bF := Module.finBasis ℝ F
  set bF' := Module.finBasis ℝ F'
  -- At every point `y` of the chart target, a cutoff `θ y` equal to `1` near `y`, and the
  -- coordinate coefficients `C y i j` of the `(bF'.coord i, bF j)` entry of the compression by
  -- `θ y`.
  have hθ (y : E) (hy : y ∈ e.target) :
      ∃ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ), (θ : E → ℝ) =ᶠ[𝓝 y] 1 :=
    (TestFunction.exists_eventually_eq_one_nhds (Ω := ⟨e.target, e.open_target⟩) hy).imp
      fun _ h ↦ h
  choose! θ hθ using hθ
  set C : E → Fin (Module.finrank ℝ F') → Fin (Module.finrank ℝ F) → (Fin n → ℕ) →
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := fun y i j ↦ coordinateCoeff b.smoothCoord
    (e.sectionChartCompression he tV hV tW hW (θ y) (θ y) (bF'.coord i).toContinuousLinearMap
      (bF j) P)
  -- Near each `y`, the coefficients `C z` at `z` are those of the compression by `θ y`.
  have hCz (y : E) (hy : y ∈ e.target) (i j) (α : Fin n → ℕ) :
      ∀ᶠ z in 𝓝 y, C z i j α z = C y i j α z := by
    filter_upwards [e.open_target.mem_nhds hy, (hθ y hy).eventually_nhds] with z hz hθyz
    exact coordinateCoeff_apply_eq_of_forall_apply_eq _
      (e.eventually_sectionChartCompression_apply_eq he tV hV tW hW
        (fun s x hs ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP hs) hz
        (hθ z hz) hθyz _ (bF j)).self_of_nhds α
  -- The matrix units `U i j = ℓⱼ ⊗ wᵢ`, for `ℓⱼ` the dual basis of `bF` and `wᵢ = bF' i`.
  set U : Fin (Module.finrank ℝ F') → Fin (Module.finrank ℝ F) → F →L[ℝ] F' := fun i j ↦
    (bF.coord j).toContinuousLinearMap.smulRight (bF' i)
  refine ⟨fun α y ↦ ∑ i, ∑ j, C y i j α y • U i j, fun α y hy ↦ ?_, fun x hx s ↦
    e.continuousLinearMapAt_apply_eq_sum_coordinateCoeff he tV hV tW hW b bF bF' hP hx
      (hθ (e x) (e.map_source hx)) s⟩
  -- Near `y`, the coefficient is a finite sum of smooth functions times constant matrices.
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq
    (f := fun z ↦ ∑ i, ∑ j, C y i j α z • U i j) (ContDiff.contDiffAt (ContDiff.sum fun i _ ↦
      ContDiff.sum fun j _ ↦ (contMDiff_iff_contDiff.1 (C y i j α).contMDiff).smul
        contDiff_const)) ?_)
  filter_upwards [eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ hCz y hy i j α] with z hz
  simp only [hz]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
include he hV in
/-- **Uniqueness of coordinate expressions between bundles.** If two families `a_α` and `a'_α` of
linear maps `F →L[ℝ] F'` give the same value `∑_{|α| ≤ m} a_α (∂^α (tV s ∘ e⁻¹)(e x))` for every
smooth section `s` of `V`, at a point `x` of the chart source, then `a_α = a'_α` for `|α| ≤ m`. In
particular the coefficients of the coordinate expression of a differential operator between bundles
in a chart and frames are unique on the chart target. -/
theorem eq_of_forall_sum_apply_iteratedFDeriv_continuousLinearMapAt_eq {x : M} (hx : x ∈ e.source)
    {m : ℕ} {a a' : (Fin n → ℕ) → F →L[ℝ] F'}
    (h : ∀ s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
      ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          a α (iteratedFDeriv ℝ (∑ i, α i)
            (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
              (b ∘ multiIndexWord α)) =
        ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          a' α (iteratedFDeriv ℝ (∑ i, α i)
            (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
              (b ∘ multiIndexWord α)))
    {β : Fin n → ℕ} (hβ : ∑ i, β i ≤ m) :
    a β = a' β := by
  have hy : e x ∈ e.target := e.map_source hx
  obtain ⟨θ, hθ⟩ := TestFunction.exists_eventually_eq_one_nhds (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) hy
  ext v
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_
  -- The section `σ` has frame coefficients `v` near `x`; test on the sections `f • σ`.
  set σ := e.sectionCutoffPullback he tV hV θ v 1
  -- Near `e x`, the frame coefficients of `f • σ` are `(f ∘ e⁻¹) • v`.
  have hloc (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
      (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) ((f • σ) (e.symm y))) =ᶠ[𝓝 (e x)]
        fun y ↦ ((f : M → ℝ) ∘ e.symm) y • v := by
    filter_upwards [e.open_target.mem_nhds hy, hθ] with z hz hθz
    rw [ContMDiffSection.smul_apply, map_smul,
      sectionCutoffPullback_apply_of_mem he tV hV _ _ _ (e.map_target hz), e.right_inv hz, hθz,
      tV.continuousLinearMapAt_symmL (hV (e.map_target hz))]
    simp
  have hder (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (α : Fin n → ℕ) :
      iteratedFDeriv ℝ (∑ i, α i)
          (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) ((f • σ) (e.symm y))) (e x)
          (b ∘ multiIndexWord α) =
        iteratedFDeriv ℝ (∑ i, α i) ((f : M → ℝ) ∘ e.symm) (e x) (b ∘ multiIndexWord α) • v := by
    rw [((hloc f).iteratedFDeriv ℝ _).eq_of_nhds, iteratedFDeriv_smul_const_apply
      ((ContMDiffAt.contDiffAt_comp_symm_of_mem_maximalAtlas (n := ∞) f.contMDiff.contMDiffAt he
        hx).of_le (by exact_mod_cast le_top))]
    simp [ContinuousLinearMap.compContinuousMultilinearMap_coe]
  -- Applying `ℓ` reduces the claim to the uniqueness of scalar coordinate expressions.
  refine e.eq_of_forall_sum_mul_iteratedFDeriv_comp_symm_eq he b hx (a := fun α ↦ ℓ (a α v))
    (a' := fun α ↦ ℓ (a' α v)) (fun f ↦ ?_) hβ
  have hf := congrArg ℓ (h (f • σ))
  simp only [hder, map_smul, map_sum, smul_eq_mul] at hf
  simpa only [mul_comm] using hf

end OpenPartialHomeomorph

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W 𝓘(ℝ, E)]

/-- **Operators between bundles depending on jets in charts are differential operators.** If every
point `x` lies in the source of a chart `e` of the maximal atlas and in the base set of a frame `tV`
of `V` such that `(P s)(x) = 0` whenever the frame coefficients `tV s ∘ e⁻¹` of `s`, read in the
chart, have vanishing derivatives of order at most `m` at `e x`, then `P : Γ(V) → Γ(W)` is a
differential operator of order at most `m` in Grothendieck's sense. -/
theorem mem_differentialOperators_section_of_forall_apply_eq_zero_of_iteratedFDeriv_eq_zero
    {P : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', W⟯} {m : ℕ}
    (h : ∀ x : M, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, x ∈ e.source ∧
      ∃ (tV : Trivialization F (π F V)) (_ : MemTrivializationAtlas tV), x ∈ tV.baseSet ∧
        ∀ s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯, (∀ k ≤ m, iteratedFDeriv ℝ k
          (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x) = 0) → P s x = 0) :
    P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m := by
  refine mem_differentialOperators_section_iff_forall_apply_eq_zero.2 fun x s hs ↦ ?_
  obtain ⟨e, he, hx, tV, _, hxV, hP⟩ := h x
  exact hP s fun k hk ↦
    e.iteratedFDeriv_continuousLinearMapAt_eq_zero_of_mem_smoothVanishingIdeal_pow_smul_top he tV
      hx hxV hs hk

end TauCeti

namespace Module.Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W 𝓘(ℝ, E)]
  {P : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', W⟯} {m : ℕ}

/-- **Differential operators between bundles in local coordinates.** A linear map
`P : Γ(V) → Γ(W)` between the smooth sections of bundles of finite rank is a differential operator
of order at most `m`, in the sense of iterated commutators with multiplication operators, if and
only if in every chart `e` of the maximal atlas and all frames `tV` and `tW` over its source it is a
coordinate expression

`tW (P s x) = ∑_{|α| ≤ m} c_α(e x) (∂^α (tV s ∘ e⁻¹)(e x))`,  `x ∈ e.source`,

with coefficients `c_α : E → (F →L[ℝ] F')` smooth on the chart target, where `∂^α` is the iterated
derivative along the basis vectors `bᵢ`, each taken `αᵢ` times. No continuity of `P` is assumed. -/
theorem mem_differentialOperators_section_iff_forall_exists_contDiffOn_apply_eq_sum {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) :
    P ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
        Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m ↔
      ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M,
        ∀ (tV : Trivialization F (π F V)) [MemTrivializationAtlas tV], e.source ⊆ tV.baseSet →
        ∀ (tW : Trivialization F' (π F' W)) [MemTrivializationAtlas tW], e.source ⊆ tW.baseSet →
        ∃ c : (Fin n → ℕ) → E → F →L[ℝ] F', (∀ α, ContDiffOn ℝ ∞ (c α) e.target) ∧
          ∀ x ∈ e.source, ∀ s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
            tW.continuousLinearMapAt ℝ x (P s x) =
              ∑ k ∈ Finset.range (m + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
                c α (e x) (iteratedFDeriv ℝ (∑ i, α i)
                  (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
                    (b ∘ TauCeti.multiIndexWord α)) := by
  refine ⟨fun hP e he tV _ hV tW _ hW ↦ ?_, fun h ↦ ?_⟩
  · exact e.exists_contDiffOn_forall_continuousLinearMapAt_apply_eq_sum he tV hV tW hW b hP
  refine TauCeti.mem_differentialOperators_section_of_forall_apply_eq_zero_of_iteratedFDeriv_eq_zero
    fun x ↦ ?_
  -- The chart at `x`, restricted to the base sets of the frames at `x`.
  set tV := trivializationAt F V x
  set tW := trivializationAt F' W x
  have hopen : IsOpen (tV.baseSet ∩ tW.baseSet) := tV.open_baseSet.inter tW.open_baseSet
  set e := (chartAt E x).restr (tV.baseSet ∩ tW.baseSet)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hopen
  have hsource : e.source = (chartAt E x).source ∩ (tV.baseSet ∩ tW.baseSet) :=
    (chartAt E x).restr_source' _ hopen
  have hx : x ∈ e.source := by
    rw [hsource]
    exact ⟨mem_chart_source E x, FiberBundle.mem_baseSet_trivializationAt F V x,
      FiberBundle.mem_baseSet_trivializationAt F' W x⟩
  obtain ⟨c, -, hc⟩ := h e he tV (fun y hy ↦ (hsource ▸ hy).2.1) tW
    (fun y hy ↦ (hsource ▸ hy).2.2)
  refine ⟨e, he, hx, tV, inferInstance,
    FiberBundle.mem_baseSet_trivializationAt F V x, fun s hs ↦ ?_⟩
  -- The frame coefficients of `P s` at `x` vanish, and so does `P s x`.
  have h0 : tW.continuousLinearMapAt ℝ x (P s x) = 0 := by
    rw [hc x hx s]
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun α hα ↦ ?_
    have hαm : ∑ i, α i ≤ m := (Finset.mem_piAntidiag.1 hα).1 ▸ Nat.lt_succ_iff.1
      (Finset.mem_range.1 hk)
    rw [hs _ hαm]
    simp
  rw [← tW.symmL_continuousLinearMapAt (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt F' W x)
    (P s x), h0, map_zero]

end Module.Basis
