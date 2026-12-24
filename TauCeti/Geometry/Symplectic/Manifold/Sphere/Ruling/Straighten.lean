/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Diffeomorph.StripReparam.Straighten
public import TauCeti.Geometry.Manifold.Instances.OnePoint.InvChart
public import TauCeti.Geometry.Symplectic.Manifold.Prod
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.Complex.RadialCollapse
import TauCeti.Geometry.Symplectic.Manifold.Prod.RelativeMoser
import TauCeti.Geometry.Symplectic.Manifold.Sphere.SplitFormClass
import TauCeti.Geometry.Symplectic.Manifold.StripReparam.Straighten

/-!
# Correcting a ruling diffeomorphism to a symplectomorphism standard near infinity

Let `S² = OnePoint ℂ` be the Riemann sphere, `σ` a two-form on `S²` taming its complex structure,
that is, a positive area form, and `(X, κ)` a symplectic manifold. Let `c` be a partial
diffeomorphism from `S² × S²` to `X`, defined near the two spheres `S² × {∞}` and `{∞} × S²` at
infinity and pulling `κ` back to the product form `σ ⊕ σ` there. This file shows that a
diffeomorphism `F : S² × S² → X` adapted to two transverse families of symplectic spheres in `X` can
be replaced by a symplectomorphism from `σ ⊕ σ` to `κ` which equals `c` near the two spheres at
infinity (`TauCeti.SmoothTwoForm.exists_mpullback_eq_prod_eventually_eq_of_sameStripLeaves`).

The hypotheses on `F` are those met by the diffeomorphism built from two families of
pseudoholomorphic spheres, which sends a pair of leaves, one of each family, to their intersection
point. Let `U` be an open neighbourhood of `∞` in `S²` such that `c` is defined on `S² × U` and
`U × S²`.

* Each leaf `S² × {w}` and `{w} × S²` with `w ∈ U` has the same image under `F` and `c`
  (`TauCeti.SameStripLeaves`), and `F = c` on the two spheres at infinity. So near infinity the
  two families are those of `c`, with parametrizations normalized on the two spheres.
* The families depend holomorphically on the parameter near infinity: writing
  `F (z, w) = c (φ (z, w), w)` for `w ∈ U` and `F (z, w) = c (z, θ (z, w))` for `z ∈ U`, the maps
  `φ (z, ·)` and `θ (·, w)` are holomorphic on `U`.
* `F^* κ` is positive on both coordinate planes: the leaves are symplectic, positively oriented.

The leaves are only required to be positive. In general `F` need not equal `c` near the spheres
at infinity, and the ambient forms `F^* κ` and `σ ⊕ σ` need not agree even at points of the
spheres: `F = c` on the spheres themselves, so only the restrictions of the two forms to the
spheres coincide. Equality of the ambient forms along the spheres holds only after straightening.

**Proof.** Let `ρ` be a radial collapse of a small disc `D` about `∞` to `∞`, supported in `U`
(`TauCeti.exists_contMDiff_family_collapse_disc`). The straightened map
`F' = F ∘ G` of `TauCeti.SameStripLeaves.straighten` equals `c` on `(S² × D) ∪ (D × S²)`, and `F'^*
κ` is still positive on both coordinate planes, because `ρ` has nonnegative Jacobian and the
families are holomorphic in the parameter
(`TauCeti.SameStripLeaves.eval₂_mpullback_straighten_pos`). So `F'^* κ` equals `σ ⊕ σ` along the two
spheres at infinity, which generate `H₂(S² × S²)`, and is therefore cohomologous to it
(`TauCeti.sub_prod_mem_exactForms_of_eq_on_ruling_spheres`). Moser's argument relative to the two
spheres (`TauCeti.SmoothTwoForm.exists_mpullback_eq_prod_eventually_eq_of_caps`) then changes `F'`
away from them to a symplectomorphism.

## Main results

* `TauCeti.SmoothTwoForm.exists_mpullback_eq_prod_eventually_eq_of_sameStripLeaves`: a
  diffeomorphism from `S² × S²` adapted to two families of symplectic spheres, standard and
  holomorphic in the parameter near infinity, can be corrected to a symplectomorphism equal to the
  given embedding near the two spheres at infinity.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, proof of Theorem 9.4.7 (ii).
* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985),
  307–347, §0.3.C.
-/

public section

open Set Function Topology Metric TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

/-- **A radial collapse near infinity.** Every open neighbourhood `U` of `∞` in the Riemann sphere
contains open neighbourhoods `D ⊆ V` of `∞`, with `D` simply connected, and a smooth self-map `ρ` of
the sphere of nonnegative Jacobian which collapses `D` to `∞`, maps `V` into itself, and fixes every
point outside a closed subset `K` of `V`. -/
private theorem exists_collapse_infty {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (hU₀ : OnePoint.infty ∈ U) :
    ∃ (V : Set (OnePoint ℂ)) (D : Opens (OnePoint ℂ)) (K : Set (OnePoint ℂ))
      (ρ : OnePoint ℂ → OnePoint ℂ), IsOpen V ∧ V ⊆ U ∧ (D : Set (OnePoint ℂ)) ⊆ V ∧
      OnePoint.infty ∈ D ∧ IsSimplyConnected (D : Set (OnePoint ℂ)) ∧ IsClosed K ∧ K ⊆ V ∧
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ρ ∧ (∀ x ∉ K, ρ x = x) ∧ MapsTo ρ V V ∧
      (∀ x ∈ D, ρ x = OnePoint.infty) ∧
      ∀ σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ), σ.Tames (ofComplexManifold ℂ (OnePoint ℂ)) →
        ∀ (x : OnePoint ℂ) (b b' : TangentSpace 𝓘(ℝ, ℂ) x), 0 < σ.eval₂ x b b' →
          0 ≤ σ.eval₂ (ρ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ x b)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ x b') := by
  set κ := extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ)
  have hκt : κ.target = univ := by simp [κ, OnePoint.chartAt_infty, OnePoint.invChart_target]
  have hopen (r : ℝ) : IsOpen (κ.source ∩ κ ⁻¹' ball (κ OnePoint.infty) r) :=
    (continuousOn_extChartAt _).isOpen_inter_preimage (isOpen_extChartAt_source _) isOpen_ball
  -- A disc about `∞` in the chart contained in `U`.
  obtain ⟨R, hR, hRU⟩ : ∃ R > 0, κ.source ∩ κ ⁻¹' ball (κ OnePoint.infty) R ⊆ U := by
    obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 (extChartAt_preimage_mem_nhds
      (I := 𝓘(ℝ, ℂ)) (hU.mem_nhds hU₀))
    exact ⟨R, hR, fun x hx ↦ κ.left_inv hx.1 ▸ hRU hx.2⟩
  obtain ⟨ρ, K, hρ, hK, hKV, hρK, hρV, -, hρD, hρσ⟩ :=
    exists_contMDiff_family_collapse_disc (OnePoint.infty : OnePoint ℂ) (half_pos hR)
      (half_lt_self hR)
      (by rw [show (extChartAt 𝓘(ℝ, ℂ) (OnePoint.infty : OnePoint ℂ)).target = univ from hκt]
          exact subset_univ _)
  refine ⟨_, ⟨_, hopen (R / 2)⟩, K, ρ 1, hopen R, hRU,
    inter_subset_inter_right _ (preimage_mono (ball_subset_ball (half_le_self hR.le))),
    ⟨mem_extChartAt_source _, mem_ball_self (half_pos hR)⟩, ?_, hK.isClosed, hKV,
    hρ.comp (contMDiff_const.prodMk contMDiff_id), hρK 1, hρV 1,
    fun x hx ↦ hρD x ⟨hx.1, ball_subset_closedBall hx.2⟩, hρσ⟩
  -- The disc `D` is the image of a convex disc under the inverse of the chart.
  have he : IsOpenEmbedding κ.symm := by
    have := (OnePoint.invChart (𝕜 := ℂ)).symm.isOpenEmbedding (by simp)
    simp only [κ, extChartAt_coe_symm, OnePoint.chartAt_infty, modelWithCornersSelf_coe_symm,
      comp_id]
    exact this
  have := (convex_ball (κ OnePoint.infty) (R / 2)).contractibleSpace
    ⟨_, mem_ball_self (half_pos hR)⟩
  rw [Opens.coe_mk, ← κ.symm_image_eq_source_inter_preimage (hκt ▸ subset_univ _),
    he.isEmbedding.isSimplyConnected_image]
  exact SimplyConnectedSpace.ofContractible _

namespace SmoothTwoForm

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {κ : SmoothTwoForm I X} {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)} {U : Set (OnePoint ℂ)}
  {c : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I (OnePoint ℂ × OnePoint ℂ) X ∞}

/-- Let `D` be a simply connected open neighbourhood of `∞` in the Riemann sphere `S²`, and `F` a
diffeomorphism from `S² × S²` onto the symplectic manifold `(X, κ)`, equal on `S² × D` and `D × S²`
to a map `c` pulling `κ` back to `σ ⊕ σ` there. If `F^* κ` is positive on both coordinate planes,
there is a symplectomorphism from `σ ⊕ σ` to `κ` equal to `c` near the two spheres `S² × {∞}` and
`{∞} × S²`. -/
private theorem exists_mpullback_eq_prod_eventually_eq_of_eqOn_disc (hκ : κ.IsSymplectic)
    (hσ : σ.IsSymplectic) {D : Opens (OnePoint ℂ)} (hD₀ : OnePoint.infty ∈ D)
    (hD : IsSimplyConnected (D : Set (OnePoint ℂ))) {c : OnePoint ℂ × OnePoint ℂ → X}
    (hcκ : ∀ p ∈ univ ×ˢ (D : Set (OnePoint ℂ)) ∪ (D : Set (OnePoint ℂ)) ×ˢ univ,
      ∀ v w : TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) p,
        κ.eval₂ (c p) (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I c p v)
          (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I c p w) = (σ.prod σ).eval₂ p v w)
    (F : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), I⟯ X)
    (hF : EqOn F c (univ ×ˢ (D : Set (OnePoint ℂ)) ∪ (D : Set (OnePoint ℂ)) ×ˢ univ))
    (hF₁ : ∀ (p : OnePoint ℂ × OnePoint ℂ) (v v' : TangentSpace 𝓘(ℝ, ℂ) p.1),
      0 < σ.eval₂ p.1 v v' → 0 < (SmoothForm.mpullback F F.contMDiff κ).eval₂ p (v, 0) (v', 0))
    (hF₂ : ∀ (p : OnePoint ℂ × OnePoint ℂ) (w w' : TangentSpace 𝓘(ℝ, ℂ) p.2),
      0 < σ.eval₂ p.2 w w' → 0 < (SmoothForm.mpullback F F.contMDiff κ).eval₂ p (0, w) (0, w')) :
    ∃ G : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), I⟯ X,
      SmoothForm.mpullback G G.contMDiff κ = σ.prod σ ∧
        ∀ᶠ p in 𝓝ˢ ({OnePoint.infty} ×ˢ univ ∪ univ ×ˢ {OnePoint.infty}), G p = c p := by
  have hS : IsOpen (univ ×ˢ (D : Set (OnePoint ℂ)) ∪ (D : Set (OnePoint ℂ)) ×ˢ univ) :=
    (isOpen_univ.prod D.isOpen).union (D.isOpen.prod isOpen_univ)
  have hFD (p : OnePoint ℂ × OnePoint ℂ) (hp : p.1 ∈ D ∨ p.2 ∈ D) :
      (SmoothForm.mpullback F F.contMDiff κ).val p = (σ.prod σ).val p := by
    have hpD : p ∈ univ ×ˢ (D : Set (OnePoint ℂ)) ∪ (D : Set (OnePoint ℂ)) ×ˢ univ := by
      simpa [or_comm] using hp
    have hloc : F =ᶠ[𝓝 p] c := hF.eventuallyEq_of_mem (hS.mem_nhds hpD)
    refine SmoothBundleForm.apply_eq_of_eval₂_eq fun v w ↦ ?_
    rw [← hcκ p hpD, SmoothBundleForm.eval₂_apply, SmoothForm.coe_mpullback,
      hloc.mpullback_eq κ.val, mpullback_apply_pair, ← SmoothBundleForm.eval₂_apply]
  -- The two forms agree along the two spheres, so they are cohomologous.
  have hex := sub_prod_mem_exactForms_of_eq_on_ruling_spheres (OnePoint.infty, OnePoint.infty)
    (hκ.isClosed.mpullback F F.contMDiff) σ σ (fun z ↦ hFD _ (.inr hD₀))
    fun w ↦ hFD _ (.inl hD₀)
  rw [exactForms_succ, LinearMap.mem_range] at hex
  obtain ⟨α, hα⟩ := hex
  have hD₁ := singleton_subset_iff.2 hD₀
  obtain ⟨G, hG, hGF⟩ := exists_mpullback_eq_prod_eventually_eq_of_caps hκ.isNondegenerate
    Complex.finrank_real_complex Complex.finrank_real_complex hσ hσ F
    (α := α) (by rw [← hα, mextDerivₗ_apply]) hF₁ hF₂ hD hD hFD
    isClosed_singleton isClosed_singleton hD₁ hD₁
  refine ⟨G, hG, ?_⟩
  have hDn : ∀ᶠ p in 𝓝ˢ ({OnePoint.infty} ×ˢ univ ∪ univ ×ˢ {OnePoint.infty}),
      p ∈ univ ×ˢ (D : Set (OnePoint ℂ)) ∪ (D : Set (OnePoint ℂ)) ×ˢ univ :=
    hS.mem_nhdsSet.2 (by
      rw [union_comm]
      exact union_subset_union (prod_mono_right hD₁) (prod_mono_left hD₁))
  filter_upwards [hGF, hDn] with p hp hpD
  rw [hp, hF hpD]

/-- **Correcting a ruling diffeomorphism to a symplectomorphism standard near infinity.** Let `σ` be
a positive area form on the Riemann sphere `S²`, and `(X, κ)` a symplectic manifold. Let `U` be an
open neighbourhood of `∞` in `S²`, and `c` a partial diffeomorphism from `S² × S²` to `X`, defined
on the strips `S² × U` and `U × S²`, where it pulls `κ` back to `σ ⊕ σ`. Let `F : S² × S² → X` be a
diffeomorphism such that

* `F` and `c` have the same strip leaves over `U`, and agree on the two spheres `S² × {∞}` and
  `{∞} × S²`;
* for every `z` the first component of `w ↦ c⁻¹ (F (z, w))` is holomorphic on `U`, and for every
  `w` the second component of `z ↦ c⁻¹ (F (z, w))` is holomorphic on `U`;
* `F^* κ` is positive on both coordinate planes at every point.

Then there is a symplectomorphism `G` from `σ ⊕ σ` to `κ` which equals `c` near the two spheres. -/
theorem exists_mpullback_eq_prod_eventually_eq_of_sameStripLeaves (hκ : κ.IsSymplectic)
    (hσ : σ.Tames (ofComplexManifold ℂ (OnePoint ℂ))) (hU : IsOpen U) (hU₀ : OnePoint.infty ∈ U)
    (hc : univ ×ˢ U ∪ U ×ˢ univ ⊆ c.source)
    (hcκ : ∀ p ∈ univ ×ˢ U ∪ U ×ˢ univ, ∀ v w : TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) p,
      κ.eval₂ (c p) (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I c p v)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I c p w) = (σ.prod σ).eval₂ p v w)
    (F : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), I⟯ X)
    (hF : SameStripLeaves U c F)
    (hFh : ∀ z, F (z, OnePoint.infty) = c (z, OnePoint.infty))
    (hFv : ∀ w, F (OnePoint.infty, w) = c (OnePoint.infty, w))
    (hφ : ∀ z, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ (c.symm (F (z, w))).1) U)
    (hθ : ∀ w, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (c.symm (F (z, w))).2) U)
    (hF₁ : ∀ (p : OnePoint ℂ × OnePoint ℂ) (v v' : TangentSpace 𝓘(ℝ, ℂ) p.1),
      0 < σ.eval₂ p.1 v v' → 0 < (SmoothForm.mpullback F F.contMDiff κ).eval₂ p (v, 0) (v', 0))
    (hF₂ : ∀ (p : OnePoint ℂ × OnePoint ℂ) (w w' : TangentSpace 𝓘(ℝ, ℂ) p.2),
      0 < σ.eval₂ p.2 w w' → 0 < (SmoothForm.mpullback F F.contMDiff κ).eval₂ p (0, w) (0, w')) :
    ∃ G : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), I⟯ X,
      SmoothForm.mpullback G G.contMDiff κ = σ.prod σ ∧
        ∀ᶠ p in 𝓝ˢ ({OnePoint.infty} ×ˢ univ ∪ univ ×ˢ {OnePoint.infty}), G p = c p := by
  obtain ⟨V, D, K, ρ, hV, hVU, hDV, hD₀, hD, hK, hKV, hρ, hρK, hρV, hρD, hρσ⟩ :=
    exists_collapse_infty hU hU₀
  have hstrip : univ ×ˢ V ∪ V ×ˢ univ ⊆ univ ×ˢ U ∪ U ×ˢ univ :=
    union_subset_union (prod_mono_right hVU) (prod_mono_left hVU)
  have hcV := hstrip.trans hc
  have h : SameStripLeaves V c F.toPartialDiffeomorph := by
    rw [Diffeomorph.coe_toPartialDiffeomorph]
    exact hF.mono hVU
  -- The straightened diffeomorphism, equal to `c` over the disc `D`.
  set F' := (h.straighten hcV (by simp) hV hK hKV hρ hρK hρV).trans F with hF'
  have hF'c (p) (hp : p ∈ univ ×ˢ (D : Set (OnePoint ℂ)) ∪ (D : Set (OnePoint ℂ)) ×ˢ univ) :
      F' p = c p := by
    have hFp (p) : F.toPartialDiffeomorph p = F p := congrFun F.coe_toPartialDiffeomorph p
    rw [← h.apply_straighten_of_mem hcV (by simp) hV hK hKV hρ hρK hρV hDV hρD
      (fun z ↦ (hFp _).trans (hFh z)) (fun w ↦ (hFp _).trans (hFv w)) hp, hFp, hF',
      Diffeomorph.coe_trans, comp_apply]
  have hσs : σ.IsSymplectic :=
    ⟨SmoothForm.isClosed_of_finrank_le Complex.finrank_real_complex.le σ, hσ.isNondegenerate⟩
  have hpos := h.eval₂_mpullback_straighten_pos hcV hV (fun p hp ↦ hcκ p (hstrip hp)) hK hKV hρ hρK
    hρV hσ Complex.finrank_real_complex hF₁ hF₂ ?_ ?_ (hρσ σ hσ)
  · exact exists_mpullback_eq_prod_eventually_eq_of_eqOn_disc hκ hσs hD₀ hD
      (fun p hp ↦ hcκ p (hstrip (union_subset_union (prod_mono_right hDV) (prod_mono_left hDV) hp)))
      F' hF'c (fun p ↦ (hpos p).1) fun p ↦ (hpos p).2
  · intro z w hw
    refine isPseudoholomorphicAt_ofComplexManifold_iff.2 (((hφ z).mdifferentiableAt
      (hU.mem_nhds (hVU hw))).congr_of_eventuallyEq ?_)
    filter_upwards [hV.mem_nhds hw] with w' hw'
    rw [stripTransition_of_mem (Or.inl ⟨mem_univ z, hw'⟩), Diffeomorph.coe_toPartialDiffeomorph]
  · intro w z hz
    refine isPseudoholomorphicAt_ofComplexManifold_iff.2 (((hθ w).mdifferentiableAt
      (hU.mem_nhds (hVU hz))).congr_of_eventuallyEq ?_)
    filter_upwards [hV.mem_nhds hz] with z' hz'
    rw [stripTransition_of_mem (Or.inr ⟨hz', mem_univ w⟩), Diffeomorph.coe_toPartialDiffeomorph]

end SmoothTwoForm

end TauCeti
