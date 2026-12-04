/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.CurveQuotient.RiemannSurface
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.BranchPoint
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Locality
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Atlas
import TauCeti.Geometry.Manifold.Sobolev.Pseudoholomorphic.Regularity
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity

/-!
# The simple curve underlying a closed pseudoholomorphic curve is pseudoholomorphic

Let `S` be a compact connected Hausdorff Riemann surface, `N` a Hausdorff manifold with a smooth
almost complex structure `J`, and `u : S → N` a nonconstant pseudoholomorphic map of class `C¹`,
with the finite preimage `B = u⁻¹(u(Crit u))` of its critical values. In McDuff–Salamon's
construction of the simple curve underlying `u` (Proposition 2.5.1), `u` factors as `u = v ∘ π`
through the quotient map `π : S → S / Γ` by the closure `Γ` of the coincident-branch relation,
with a continuous curve `v : S / Γ → N` (`TauCeti.CoincidentBranchQuotient.curve`), which is
pseudoholomorphic on the regular part `(S / Γ) \ π(B)`
(`TauCeti.CoincidentBranchQuotient.isPseudoholomorphicOn_curve`). This file shows that `v` is
smooth (`TauCeti.CoincidentBranchQuotient.contMDiff_curve`) and pseudoholomorphic on the whole
Riemann surface `S / Γ` (`TauCeti.CoincidentBranchQuotient.isPseudoholomorphic_curve`), the
finitely many points of `π(B)` included.

The extension across a point `π z` of `π(B)` needs no energy estimate. Take the holomorphic charts
`e` of `S / Γ` and `χ` of `S` centred at `π z` and `z` in which `π` reads as `t ↦ t ^ e_z`
(`TauCeti.CoincidentBranchQuotient.exists_isHolomorphicChart_eq_pow`). For a chart `ψ` of `N`, the
coordinate expression `w = ψ ∘ v ∘ e⁻¹` then satisfies `w (t ^ e_z) = (ψ ∘ u ∘ χ⁻¹) t`, a smooth
function of `t`. Off `0` it solves the Cauchy–Riemann equation read in the charts, since `v` is
pseudoholomorphic off `π(B)`, so it is a weak solution across `0` with the exponent
`2 + 2 / e_z > 2` (`TauCeti.isWeakCauchyRiemannOn_ball_of_forall_add_pow_eq`). Hence `v` is weakly
pseudoholomorphic near `π z` in the sense of `TauCeti.IsWeakPseudoholomorphicOn`, and elliptic
regularity (`TauCeti.IsWeakPseudoholomorphicOn.contMDiffOn`) makes it smooth there.

## Main results

In the namespace `TauCeti.CoincidentBranchQuotient`:

* `contMDiff_curve`: the curve `v` with `u = v ∘ π` is smooth on `S / Γ`.
* `isPseudoholomorphic_curve`: it is pseudoholomorphic on `S / Γ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Proposition 2.5.1 and its proof.
* C. Wendl, *Lectures on holomorphic curves in symplectic and contact geometry*,
  arXiv:1011.1690, Proposition 4.3.
-/

public section

open Function Set Filter Topology Metric
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.CoincidentBranchQuotient

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [T2Space S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {J : SmoothAlmostComplexStructure I N} {u : S → N}

/-- **The curve is `C¹` where `π` is a local biholomorphism.** At the image of a point `z` with
`e_z = 1`, the curve `v` is `u` composed with a holomorphic local inverse of `π`. -/
private theorem contMDiffAt_curve_of_eq_one (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {z : S} (hz : coincidentBranchMultiplicity I u z = 1) :
    letI := chartedSpace hu hJu hne
    ContMDiffAt 𝓘(ℝ, ℂ) I 1 (curve I hu.continuous) (mk I u z) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne 1
  have hπ := isLocalDiffeomorphAt_mk hu hJu hne hz
  have hL : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 hπ.localInverse (mk I u z) := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      hπ.contMDiffAt_localInverse.restrictScalars ℝ
  refine ((hu _).comp _ hL).congr_of_eventuallyEq ?_
  filter_upwards [hπ.localInverse_eventuallyEq_right] with q hq
  simp only [Function.comp_apply, id_eq] at hq ⊢
  conv_lhs => rw [← hq]
  exact curve_mk hu.continuous _

/-- **The curve is weakly pseudoholomorphic on the regular part**, for every exponent: there it is
`C¹` and pseudoholomorphic. -/
private theorem isWeakPseudoholomorphicOn_curve_regularLocus (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (p : ENNReal) :
    letI := chartedSpace hu hJu hne
    haveI := isManifold hu hJu hne ∞
    IsWeakPseudoholomorphicOn (ContMDiffAlmostComplexStructureFamily.const (J.toContMDiff ⊤)) 0 p
      (curve I hu.continuous) (regularLocus I u) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  have hu₂ : ContMDiff 𝓘(ℝ, ℂ) I 2 u := (hJu.contMDiff hu).of_le (WithTop.coe_le_coe.2 le_top)
  have hc : ContMDiffOn 𝓘(ℝ, ℂ) I 1 (curve I hu.continuous) (regularLocus I u) := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := mem_regularLocus.1 hq
    exact (contMDiffAt_curve_of_eq_one hu hJu hne (coincidentBranchMultiplicity_eq_one_of_notMem
      hu₂ hJu hne (notMem_criticalValuePreimage_of_mem_regularSource hz))).contMDiffWithinAt
  exact (isWeakPseudoholomorphicOn_iff_isPseudoholomorphicOn J
    (isOpen_regularLocus hu₂ hJu hne) hc).2 (isPseudoholomorphicOn_curve hu hJu hne)

omit [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [PreconnectedSpace S] [T2Space S] [IsManifold I ∞ N] in
/-- **The coordinate equation across the centre of a branch chart.** Let `φ` be a chart of
`S / Γ` and `χ` a holomorphic chart of `S` centred at `z` with `φ (π w) = χ(w) ^ k` on the source of
`χ`, and let `ψ` be a chart of `N` at `u z`. If the coordinate expression `ψ ∘ v ∘ φ⁻¹` solves a
weak Cauchy–Riemann equation on a punctured disc `B(0, ε) \ {0}`, it solves it on a disc `B(0, r)`
with the exponent `2 + 2 / k`: after the substitution `t ↦ t ^ k` it is the smooth map
`ψ ∘ u ∘ χ⁻¹`. -/
private theorem exists_ball_isWeakCauchyRiemannOn_chart (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) {z : S}
    {k : ℕ} (hk : k ≠ 0) {φ : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ}
    {χ : OpenPartialHomeomorph S ℂ} (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    (hzχ : z ∈ χ.source) (hχ0 : χ z = 0) (hmaps : MapsTo (mk I u) χ.source φ.source)
    (hpow : ∀ w ∈ χ.source, φ (mk I u w) = χ w ^ k) {ψ : OpenPartialHomeomorph N H}
    (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ N) (hzψ : u z ∈ ψ.source) {Jc : ℂ → E → E →L[ℝ] E}
    {η : ℂ → E → E} {p : ENNReal} {ε : ℝ} (hε : 0 < ε)
    (hoff : IsWeakCauchyRiemannOn p (ball 0 ε \ {0}) Jc η
      (ψ.extendTrans I (Homeomorph.refl E) ∘ curve I hu.continuous ∘ φ.symm)) :
    ∃ r > 0, IsWeakCauchyRiemannOn (ENNReal.ofReal (2 + 2 / k)) (ball 0 r) Jc η
      (ψ.extendTrans I (Homeomorph.refl E) ∘ curve I hu.continuous ∘ φ.symm) := by
  set Ψ := ψ.extendTrans I (Homeomorph.refl E)
  set O := χ.target ∩ χ.symm ⁻¹' (u ⁻¹' ψ.source)
  have hO : IsOpen O := χ.isOpen_inter_preimage_symm (ψ.open_source.preimage hu.continuous)
  have h0O : (0 : ℂ) ∈ O := by
    refine ⟨hχ0 ▸ χ.map_source hzχ, ?_⟩
    rwa [mem_preimage, mem_preimage, ← hχ0, χ.left_inv hzχ]
  have hU : ContDiffOn ℝ 1 (Ψ ∘ u ∘ χ.symm) O := by
    have hχs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 χ.symm χ.target := by
      simpa only [modelWithCornersSelf_restrictScalars] using
        (contMDiffOn_symm_of_mem_maximalAtlas hχ).restrictScalars ℝ
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact ((ψ.contMDiffOn_extendTrans hψ (Ψ := Homeomorph.refl E) contDiff_id.contDiffOn).of_le
      (by exact_mod_cast le_top)).comp (hu.comp_contMDiffOn (hχs.mono inter_subset_left))
        fun s hs ↦ by simpa [Ψ] using hs.2
  have hw : ∀ s ∈ O, (Ψ ∘ curve I hu.continuous ∘ φ.symm) (0 + s ^ k) = (Ψ ∘ u ∘ χ.symm) s := by
    intro s hs
    have hsχ := χ.map_target hs.1
    have h1 : s ^ k = φ (mk I u (χ.symm s)) := by rw [hpow _ hsχ, χ.right_inv hs.1]
    simp only [Function.comp_apply, zero_add]
    rw [h1, φ.left_inv (hmaps hsχ), curve_mk]
  -- Choose the radii: `B(0, ρ') ⊆ O` and `ρᵏ ≤ ε`, with `ρ < ρ'`.
  obtain ⟨ρ', hρ', hρ'O⟩ := Metric.isOpen_iff.1 hO 0 h0O
  set ρ := min (ρ' / 2) (min 1 ε)
  have hρ : 0 < ρ := lt_min (half_pos hρ') (lt_min one_pos hε)
  have hρρ' : ρ < ρ' := (min_le_left _ _).trans_lt (half_lt_self hρ')
  have hρk : ρ ^ k ≤ ε := (pow_le_of_le_one hρ.le ((min_le_right _ _).trans (min_le_left _ _))
    hk).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨ρ ^ k, pow_pos hρ k, isWeakCauchyRiemannOn_ball_of_forall_add_pow_eq hk hρ hρρ'
    (hU.mono hρ'O) (fun s hs ↦ hw s (hρ'O hs))
    (hoff.mono (sdiff_subset_sdiff_left (ball_subset_ball hρk)))⟩

/-- **The coordinate equation in a branch chart.** Let `φ` be a holomorphic chart of `S / Γ` and
`χ` a holomorphic chart of `S` centred at `z`, with `φ (π w) = χ(w) ^ k` on the source of `χ`, and
let `t` be an open set whose points other than `π z` lie in the regular part. In every chart `ψ` of
`N`, the coordinate expression of `v` solves the coordinate equation on the part of the target of
`φ` over `t`, with the exponent `2 + 2 / k`. -/
private theorem isWeakCauchyRiemannOn_chart_curve (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    {z : S} {k : ℕ} (hk : k ≠ 0) {φ : OpenPartialHomeomorph (CoincidentBranchQuotient I u) ℂ}
    (hφA : letI := chartedSpace hu hJu hne
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (CoincidentBranchQuotient I u))
    {χ : OpenPartialHomeomorph S ℂ} (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 S)
    (hzχ : z ∈ χ.source) (hχ0 : χ z = 0) (hmaps : MapsTo (mk I u) χ.source φ.source)
    (hpow : ∀ w ∈ χ.source, φ (mk I u w) = χ w ^ k) {t : Set (CoincidentBranchQuotient I u)}
    (ht : IsOpen t) (htR : ∀ y ∈ t, y ≠ mk I u z → y ∈ regularLocus I u)
    {ψ : OpenPartialHomeomorph N H} (hψ : ψ ∈ IsManifold.maximalAtlas I ∞ N) :
    letI := chartedSpace hu hJu hne
    haveI := isManifold hu hJu hne ∞
    IsWeakCauchyRiemannOn (ENNReal.ofReal (2 + 2 / k))
      (φ.target ∩ φ.symm ⁻¹' (t ∩ curve I hu.continuous ⁻¹' ψ.source))
      ((ContMDiffAlmostComplexStructureFamily.const (IP := 𝓘(ℝ, ℂ))
        (P := CoincidentBranchQuotient I u) (J.toContMDiff ⊤)).chartField φ
          (ψ.extendTrans I (Homeomorph.refl E)))
      ((0 : InhomogeneousTerm ((ofComplexManifold ℂ (CoincidentBranchQuotient I u)).toContMDiff
        ⊤) (ContMDiffAlmostComplexStructureFamily.const (J.toContMDiff ⊤))).chartTerm φ
          (ψ.extendTrans I (Homeomorph.refl E)))
      (ψ.extendTrans I (Homeomorph.refl E) ∘ curve I hu.continuous ∘ φ.symm) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  set v := curve I hu.continuous
  set Ω := φ.target ∩ φ.symm ⁻¹' (t ∩ v ⁻¹' ψ.source)
  have hφz : φ (mk I u z) = 0 := by rw [hpow z hzχ, hχ0, zero_pow hk]
  -- Off `0`, the coordinate domain lies over the regular part.
  have hΩR : Ω \ {0} ⊆ φ.target ∩ φ.symm ⁻¹' (regularLocus I u ∩ v ⁻¹' ψ.source) :=
    fun y ⟨hy, hy0⟩ ↦ ⟨hy.1, htR _ hy.2.1 fun h ↦ hy0 (by
      rw [← φ.right_inv hy.1, h, hφz]
      exact mem_singleton 0), hy.2.2⟩
  have hoff := ((isWeakPseudoholomorphicOn_curve_regularLocus hu hJu hne
    (ENNReal.ofReal (2 + 2 / k))).isWeakCauchyRiemannOn_chart hφA hψ).mono hΩR
  refine isWeakCauchyRiemannOn_iff_locally.2 fun y hy ↦ ?_
  rcases ne_or_eq y 0 with hy0 | rfl
  · exact ⟨Ω \ {0}, inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hy0)), hoff⟩
  -- At `0`, the coordinate expression is a smooth function after the substitution `t ↦ t ^ k`.
  have hΩ : IsOpen Ω := φ.isOpen_inter_preimage_symm
    ((continuous_curve hu.continuous).continuousOn.isOpen_inter_preimage ht ψ.open_source)
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ 0 hy
  have hzψ : u z ∈ ψ.source := by
    rw [← curve_mk (I := I) hu.continuous z, ← φ.left_inv (hmaps hzχ), hφz]
    exact hy.2.2
  obtain ⟨r, hr, h⟩ := exists_ball_isWeakCauchyRiemannOn_chart hu hk hχ hzχ hχ0 hmaps hpow hψ hzψ
    hε (hoff.mono (sdiff_subset_sdiff_left hεΩ))
  exact ⟨ball 0 r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr), h⟩

/-- **The curve is weakly pseudoholomorphic near every point.** Every point `π z` of `S / Γ` has
an open neighbourhood on which `v` is weakly pseudoholomorphic for the exponent `2 + 2 / e_z`:
the branch chart at `π z`, deprived of the other points of `π(B)`. -/
private theorem exists_isWeakPseudoholomorphicOn_curve (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (q : CoincidentBranchQuotient I u) :
    letI := chartedSpace hu hJu hne
    haveI := isManifold hu hJu hne ∞
    ∃ t : Set (CoincidentBranchQuotient I u), IsOpen t ∧ q ∈ t ∧ ∃ p : ENNReal, 2 < p ∧
      IsWeakPseudoholomorphicOn (ContMDiffAlmostComplexStructureFamily.const (J.toContMDiff ⊤))
        0 p (curve I hu.continuous) t := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  have hu₂ : ContMDiff 𝓘(ℝ, ℂ) I 2 u := (hJu.contMDiff hu).of_le (WithTop.coe_le_coe.2 le_top)
  have := t2Space hu₂ hJu hne
  obtain ⟨z, rfl⟩ := mk_surjective q
  set k := coincidentBranchMultiplicity I u z
  have hk : 0 < k := coincidentBranchMultiplicity_pos hu₂ hJu hne z
  obtain ⟨φ, χ, hφ, hχ, hzχ, hχ0, hmaps, hpow⟩ := exists_isHolomorphicChart_eq_pow hu hJu hne z
  have hφA : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (CoincidentBranchQuotient I u) :=
    (mem_maximalAtlas_iff hu hJu hne one_ne_zero).2 hφ
  -- The neighbourhood `t`: the source of `φ`, without the points of `π(B)` other than `π z`.
  set P := mk I u '' criticalValuePreimage I u \ {mk I u z}
  have hP : IsClosed P :=
    (((finite_criticalValuePreimage hu hJu hne).image _).sdiff).isClosed
  set t := φ.source ∩ Pᶜ
  have ht : IsOpen t := φ.open_source.inter hP.isOpen_compl
  -- Off `π z`, the neighbourhood lies in the regular part.
  have htR : ∀ y ∈ t, y ≠ mk I u z → y ∈ regularLocus I u := fun y hy hyz ↦ by
    rw [regularLocus_eq_compl_image hu hJu hne]
    exact fun hyB ↦ hy.2 ⟨hyB, hyz⟩
  refine ⟨t, ht, ⟨hmaps hzχ, fun h ↦ h.2 rfl⟩, ENNReal.ofReal (2 + 2 / k), ?_, ?_⟩
  · rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have : (0 : ℝ) < 2 / k := by positivity
    linarith
  exact isWeakPseudoholomorphicOn_of_forall_exists_chart (A := {φ}) (by simpa using hφA)
    (B := IsManifold.maximalAtlas I ∞ N) subset_rfl
    (fun y _ ↦ ⟨_, IsManifold.chart_mem_maximalAtlas _, mem_chart_source H _⟩)
    (continuous_curve hu.continuous).continuousOn fun ψ hψ y hy _ ↦ ⟨φ, rfl, hy.1,
      isWeakCauchyRiemannOn_chart_curve hu hJu hne hk.ne' hφA hχ hzχ hχ0 hmaps hpow ht htR hψ⟩

/-- **The simple curve is smooth.** Let `u` be a nonconstant `C¹` pseudoholomorphic map from a
compact connected Hausdorff Riemann surface `S` into a Hausdorff almost complex manifold `N`. Then
the curve `v : S / Γ → N` with `u = v ∘ π` is smooth on the Riemann surface `S / Γ`, with the atlas
of branch charts `TauCeti.CoincidentBranchQuotient.chartedSpace`, including at the finitely many
images of the preimage `B = u⁻¹(u(Crit u))` of the critical values of `u`. -/
theorem contMDiff_curve (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    ContMDiff 𝓘(ℝ, ℂ) I ∞ (curve I hu.continuous) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  intro q
  obtain ⟨t, ht, hqt, p, hp, h⟩ := exists_isWeakPseudoholomorphicOn_curve hu hJu hne q
  exact (h.contMDiffOn ht hp).contMDiffAt (ht.mem_nhds hqt)

/-- **The simple curve is pseudoholomorphic.** Let `u` be a nonconstant `C¹` pseudoholomorphic map
from a compact connected Hausdorff Riemann surface `S` into a Hausdorff almost complex manifold
`N`. Then the curve `v : S / Γ → N` with `u = v ∘ π` is pseudoholomorphic on the Riemann surface
`S / Γ`, with the atlas of branch charts `TauCeti.CoincidentBranchQuotient.chartedSpace`, including
at the finitely many images of the preimage `B = u⁻¹(u(Crit u))` of the critical values of `u`. -/
theorem isPseudoholomorphic_curve (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    letI := chartedSpace hu hJu hne
    haveI := isManifold hu hJu hne ∞
    IsPseudoholomorphic (ofComplexManifold ℂ (CoincidentBranchQuotient I u)) J
      (curve I hu.continuous) := by
  let := chartedSpace hu hJu hne
  have := isManifold hu hJu hne ∞
  refine isPseudoholomorphic_iff.2 fun q ↦ ?_
  obtain ⟨t, ht, hqt, p, -, h⟩ := exists_isWeakPseudoholomorphicOn_curve hu hJu hne q
  have hc : ContMDiffOn 𝓘(ℝ, ℂ) I 1 (curve I hu.continuous) t :=
    ((contMDiff_curve hu hJu hne).of_le (by exact_mod_cast le_top)).contMDiffOn
  exact (((isWeakPseudoholomorphicOn_iff_isPseudoholomorphicOn J ht hc).1 h)
    |>.isPseudoholomorphicWithinAt hqt).isPseudoholomorphicAt_of_mem_nhds (ht.mem_nhds hqt)

end TauCeti.CoincidentBranchQuotient
