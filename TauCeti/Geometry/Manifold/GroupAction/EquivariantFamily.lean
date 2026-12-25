/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Topology.Covering.DeckChange
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Equivariant maps for deformations of a homomorphism

Let `p : E → X` be a smooth covering which is the quotient by a group `Γ`, with `X` compact, let
`ρ₀ : Γ →* G` be a homomorphism to a Lie group, and let `ρ` be a homomorphism close to `ρ₀`. The
smooth maps `F : E → G` with

`F (δ • e) = ρ₀ δ * F e * (ρ δ)⁻¹`

are the isomorphisms between the principal `G`-bundles over `X` associated to `ρ` and `ρ₀`. This
file constructs such maps, close to the constant map `1` and depending smoothly on `ρ`
(`IsQuotientCoveringMap.exists_family_apply_smul_eq`); in particular nearby homomorphisms have
isomorphic bundles.

As the homomorphisms do not form a manifold in general, smooth dependence is expressed with a
parameter manifold `C` and a family of maps `R c : Γ → G`, smooth in `c ∈ C`, with `R c₀ = ρ₀`. The
values `R c` need not be homomorphisms, and the equivariance of `F c` is asserted for those `c` for
which `R c` is one. For a group with finite generating set `S`, one takes for `C` the space of maps
`S → G`, and for `R c γ` the value at `c` of a word in `S` representing `γ`.

**Construction.** Over the domain of a local inverse `τ` of `p`, every point is `e = γ • τ (p e)`
for a unique `γ = γ(e)`, and `ρ₀(γ(e)) R_c(γ(e))⁻¹` is a solution. Given a solution `F` over an open
set, the function `a = ρ₀(γ)⁻¹ F_c R_c(γ)` is invariant under `Γ` and equal to `1` for `c = c₀`, and
`F_c = ρ₀(γ) a R_c(γ)⁻¹`. Contracting `a` to `1` in a chart of `G`, in a ratio given by a cutoff
function on `X`, interpolates between the two solutions. Finitely many such steps give a solution
over `X`.

## Main results

* `IsQuotientCoveringMap.exists_family_apply_smul_eq`: the family of equivariant maps.

## References

* W. M. Goldman, *Geometric structures on manifolds and varieties of representations*, Contemp.
  Math. 74 (1988), 169–198, for the flat bundles of nearby representations.
-/

public section

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

/-! ### Contracting to a point in a chart -/

section ChartContract

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G]

variable (IG) in
/-- The contraction to `g₀` in the preferred chart at `g₀`: the point which divides the segment from
`g` to `g₀`, read in that chart, in the ratio `t`. -/
private def chartContract (g₀ : G) (t : ℝ) (g : G) : G :=
  (extChartAt IG g₀).symm (AffineMap.lineMap (extChartAt IG g₀ g) (extChartAt IG g₀ g₀) t)

variable {g₀ g : G}

private theorem chartContract_zero (hg : g ∈ (extChartAt IG g₀).source) :
    chartContract IG g₀ 0 g = g := by
  rw [chartContract, AffineMap.lineMap_apply_zero, (extChartAt IG g₀).left_inv hg]

private theorem chartContract_one : chartContract IG g₀ 1 g = g₀ := by
  rw [chartContract, AffineMap.lineMap_apply_one, extChartAt_to_inv]

private theorem chartContract_self (t : ℝ) : chartContract IG g₀ t g₀ = g₀ := by
  rw [chartContract, AffineMap.lineMap_same_apply, extChartAt_to_inv]

/-- The contraction is jointly smooth near every point `(t, g₀)`. -/
private theorem eventually_contMDiffAt_chartContract [IG.Boundaryless] [IsManifold IG ∞ G] (t : ℝ) :
    ∀ᶠ q : ℝ × G in 𝓝 (t, g₀),
      ContMDiffAt (𝓘(ℝ, ℝ).prod IG) IG ∞ (fun q : ℝ × G ↦ chartContract IG g₀ q.1 q.2) q := by
  set φ := extChartAt IG g₀
  have hs : ∀ᶠ q : ℝ × G in 𝓝 (t, g₀), q.2 ∈ φ.source :=
    continuousAt_snd.eventually (extChartAt_source_mem_nhds g₀)
  have hsm {q : ℝ × G} (hq : q.2 ∈ φ.source) : ContMDiffAt (𝓘(ℝ, ℝ).prod IG) 𝓘(ℝ, EG) ∞
      (fun q : ℝ × G ↦ AffineMap.lineMap (φ q.2) (φ g₀) q.1) q := by
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod IG) 𝓘(ℝ, EG) ∞ (fun q : ℝ × G ↦ φ q.2) q :=
      (contMDiffAt_extChartAt' (by simpa [φ] using hq)).comp q contMDiffAt_snd
    simp only [AffineMap.lineMap_apply_module]
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod IG) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × G ↦ q.1) q := contMDiffAt_fst
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod IG) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × G ↦ 1 - q.1) q :=
      contMDiffAt_const.sub h2
    exact (ContMDiffAt.smul h3 h1).add (ContMDiffAt.smul h2 contMDiffAt_const)
  have ht : ∀ᶠ q : ℝ × G in 𝓝 (t, g₀), AffineMap.lineMap (φ q.2) (φ g₀) q.1 ∈ φ.target := by
    refine (hsm (q := (t, g₀)) (mem_extChartAt_source g₀)).continuousAt.eventually ?_
    simp only [AffineMap.lineMap_same_apply]
    exact extChartAt_target_mem_nhds g₀
  filter_upwards [hs, ht] with q hq hq'
  exact ((contMDiffOn_extChartAt_symm g₀).contMDiffAt
    ((isOpen_extChartAt_target g₀).mem_nhds hq')).comp q (hsm hq)

end ChartContract

namespace IsQuotientCoveringMap

/-! ### Equivariant families -/

variable {E X Γ G C : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group Γ] [MulAction Γ E]
  {p : E → X} (hp : IsQuotientCoveringMap p Γ)
  {EE HE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE] [TopologicalSpace HE]
  {IE : ModelWithCorners ℝ EE HE} [ChartedSpace HE E]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EC HC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC} [TopologicalSpace C] [ChartedSpace HC C]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {R : C → Γ → G} {c₀ : C} {ρ₀ : Γ →* G}

variable (IC IE IG R c₀ ρ₀) in
/-- A **partial solution** over `O ⊆ X`: a family of maps `F c : E → G` which is jointly smooth near
the points `(c₀, e)` with `p e ∈ O`, is `1` for `c = c₀`, and has the required equivariance, with
no regularity over the other points of `X`. -/
private structure IsPartialSolution (F : C → E → G) (O : Set X) : Prop where
  eventually_contMDiffAt (e : E) (he : p e ∈ O) : ∀ᶠ q in 𝓝 (c₀, e),
    ContMDiffAt (IC.prod IE) IG ∞ (uncurry F) q
  apply_base (e : E) : F c₀ e = 1
  apply_smul (c : C) (ρ : Γ →* G) (hρ : ∀ γ, R c γ = ρ γ) (δ : Γ) (e : E) :
    F c (δ • e) = ρ₀ δ * F c e * (ρ δ)⁻¹

include hp in
/-- There is a partial solution over the empty set, defined separately on every fibre of `p`. -/
private theorem isPartialSolution_empty (h₀ : ∀ γ, R c₀ γ = ρ₀ γ) :
    ∃ F : C → E → G, IsPartialSolution (p := p) IE IC IG R c₀ ρ₀ F ∅ := by
  refine ⟨fun c e ↦ ρ₀ (hp.deckChange (surjInv hp.surjective (p e)) e (p e)) *
    (R c (hp.deckChange (surjInv hp.surjective (p e)) e (p e)))⁻¹, by simp, by simp [h₀],
    fun c ρ hρ δ e ↦ ?_⟩
  simp only [hp.map_smul, hρ, hp.deckChange_smul_right
    (hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective (p e)), map_mul]
  group

variable (IG R ρ₀) in
open scoped Classical in
/-- Interpolation between `F` and the solution `ρ₀(γ) R_c(γ)⁻¹` over the domain of the local inverse
`τ` of `p` through `y`, where `e = γ • τ (p e)`. With `a = ρ₀(γ)⁻¹ F_c(e) R_c(γ)`, a function
invariant under `Γ`, the two are `ρ₀(γ) a R_c(γ)⁻¹` and `ρ₀(γ) 1 R_c(γ)⁻¹`, and the interpolation
contracts `a` to `1` in the ratio `χ (p e)`. -/
private def patch (F : C → E → G) (y : E) (χ : X → ℝ) (c : C) (e : E) : G :=
  if χ (p e) = 0 then F c e else
    ρ₀ (hp.deckChange y e (p e)) * chartContract IG 1 (χ (p e))
      ((ρ₀ (hp.deckChange y e (p e)))⁻¹ * F c e * R c (hp.deckChange y e (p e))) *
        (R c (hp.deckChange y e (p e)))⁻¹

omit [TopologicalSpace C] in
private theorem patch_of_eq_zero (F : C → E → G) (y : E) {χ : X → ℝ} (c : C) {e : E}
    (h : χ (p e) = 0) : hp.patch IG R ρ₀ F y χ c e = F c e :=
  ite_eq_left h

omit [TopologicalSpace C] in
private theorem patch_of_ne_zero (F : C → E → G) (y : E) {χ : X → ℝ} (c : C) {e : E}
    (h : χ (p e) ≠ 0) : hp.patch IG R ρ₀ F y χ c e =
      ρ₀ (hp.deckChange y e (p e)) * chartContract IG 1 (χ (p e))
        ((ρ₀ (hp.deckChange y e (p e)))⁻¹ * F c e * R c (hp.deckChange y e (p e))) *
          (R c (hp.deckChange y e (p e)))⁻¹ :=
  ite_eq_right h

variable [LieGroup IG ∞ G] [IG.Boundaryless]

/-- The interpolation is smooth over the points where `F` is, also on the domain of the local
inverse. -/
private theorem eventually_contMDiffAt_patch_of_mem_tsupport (h₀ : ∀ γ, R c₀ γ = ρ₀ γ)
    (hR : ∀ γ, ContMDiff IC IG ∞ fun c ↦ R c γ) (hpsm : ContMDiff IE IB ∞ p)
    {F : C → E → G} {e y : E} {χ : X → ℝ}
    (hF : ∀ᶠ q in 𝓝 (c₀, e), ContMDiffAt (IC.prod IE) IG ∞ (uncurry F) q) (hF₀ : F c₀ e = 1)
    (hχ : ContMDiff IB 𝓘(ℝ, ℝ) ∞ χ)
    (he : p e ∈ (hp.isLocalHomeomorph.localInverseAt y).source) :
    ∀ᶠ q in 𝓝 (c₀, e),
      ContMDiffAt (IC.prod IE) IG ∞ (uncurry (hp.patch IG R ρ₀ F y χ)) q := by
  set γ := hp.deckChange y e (p e)
  have hRq (q : C × E) : ContMDiffAt (IC.prod IE) IG ∞ (fun q : C × E ↦ R q.1 γ) q :=
    ((hR γ).comp contMDiff_fst).contMDiffAt
  set a : C × E → G := fun q ↦ (ρ₀ γ)⁻¹ * uncurry F q * R q.1 γ
  have ha : ∀ᶠ q in 𝓝 (c₀, e), ContMDiffAt (IC.prod IE) IG ∞ a q :=
    hF.mono fun q hq ↦ (contMDiffAt_const.mul hq).mul (hRq q)
  have ha₀ : a (c₀, e) = 1 := by simp [a, hF₀, h₀]
  have hat : Tendsto a (𝓝 (c₀, e)) (𝓝 1) := ha₀ ▸ ha.self_of_nhds.continuousAt
  have hχq (q : C × E) : ContMDiffAt (IC.prod IE) 𝓘(ℝ, ℝ) ∞ (fun q : C × E ↦ χ (p q.2)) q :=
    ((hχ.comp hpsm).comp contMDiff_snd).contMDiffAt
  have hlim : Tendsto (fun q : C × E ↦ (χ (p q.2), a q)) (𝓝 (c₀, e)) (𝓝 (χ (p e), 1)) :=
    (hχq (c₀, e)).continuousAt.prodMk_nhds hat
  -- Near `(c₀, e)` the deck transformation is constant and `a` stays in the chart at `1`.
  have heq : ∀ᶠ q in 𝓝 (c₀, e), uncurry (hp.patch IG R ρ₀ F y χ) q =
      ρ₀ γ * chartContract IG 1 (χ (p q.2)) (a q) * (R q.1 γ)⁻¹ := by
    filter_upwards [continuousAt_snd.eventually (hp.eventually_deckChange_apply_eq he),
      hat.eventually (extChartAt_source_mem_nhds (I := IG) (1 : G))] with q hq hq'
    simp only [uncurry_def]
    by_cases h : χ (p q.2) = 0
    · rw [hp.patch_of_eq_zero F y q.1 h, h, chartContract_zero hq']
      simp [a, mul_assoc, uncurry_def]
    · simp only [hp.patch_of_ne_zero F y q.1 h, hq, a, uncurry_def, γ]
  filter_upwards [eventually_eventually_nhds.2 heq, ha,
    hlim.eventually (eventually_contMDiffAt_chartContract (IG := IG) _)] with q hq hqa hq'
  have h : ContMDiffAt (IC.prod IE) IG ∞
      (fun q ↦ ρ₀ γ * chartContract IG 1 (χ (p q.2)) (a q) * (R q.1 γ)⁻¹) q :=
    (contMDiffAt_const.mul (hq'.comp q ((hχq q).prodMk hqa))).mul (hRq q).inv
  exact h.congr_of_eventuallyEq hq

omit [IG.Boundaryless] in
/-- The interpolation is smooth over the interior of the set where `χ = 1`. -/
private theorem eventually_contMDiffAt_patch_of_eventually_eq_one
    (hR : ∀ γ, ContMDiff IC IG ∞ fun c ↦ R c γ) (F : C → E → G) {e y : E} {χ : X → ℝ}
    (he : p e ∈ (hp.isLocalHomeomorph.localInverseAt y).source)
    (hχ : ∀ᶠ x in 𝓝 (p e), χ x = 1) :
    ∀ᶠ q in 𝓝 (c₀, e),
      ContMDiffAt (IC.prod IE) IG ∞ (uncurry (hp.patch IG R ρ₀ F y χ)) q := by
  set γ := hp.deckChange y e (p e)
  have heq : ∀ᶠ q : C × E in 𝓝 (c₀, e),
      uncurry (hp.patch IG R ρ₀ F y χ) q = ρ₀ γ * (R q.1 γ)⁻¹ := by
    filter_upwards [continuousAt_snd.eventually (hp.eventually_deckChange_apply_eq he),
      (hp.continuous.comp continuous_snd).continuousAt.eventually hχ] with q hq hq'
    replace hq' : χ (p q.2) = 1 := hq'
    refine (hp.patch_of_ne_zero F y q.1 (by simp [hq'])).trans ?_
    rw [hq', chartContract_one, hq, mul_one]
  filter_upwards [eventually_eventually_nhds.2 heq] with q hq
  exact (contMDiffAt_const.mul
    ((hR γ).comp contMDiff_fst).contMDiffAt.inv).congr_of_eventuallyEq hq

/-- Interpolating extends a partial solution over the interior of the set where `χ = 1`. -/
private theorem IsPartialSolution.patch (h₀ : ∀ γ, R c₀ γ = ρ₀ γ)
    (hR : ∀ γ, ContMDiff IC IG ∞ fun c ↦ R c γ) (hpsm : ContMDiff IE IB ∞ p)
    {F : C → E → G} {O : Set X}
    (hF : IsPartialSolution (p := p) IE IC IG R c₀ ρ₀ F O) {y : E} {χ : X → ℝ}
    (hχ : ContMDiff IB 𝓘(ℝ, ℝ) ∞ χ)
    (hχs : tsupport χ ⊆ (hp.isLocalHomeomorph.localInverseAt y).source) :
    IsPartialSolution (p := p) IE IC IG R c₀ ρ₀ (hp.patch IG R ρ₀ F y χ)
      (O ∪ {x | ∀ᶠ x' in 𝓝 x, χ x' = 1}) := by
  have hχs' {x : X} (hx : χ x ≠ 0) : x ∈ (hp.isLocalHomeomorph.localInverseAt y).source :=
    hχs (subset_tsupport _ hx)
  refine ⟨fun e he ↦ ?_, fun e ↦ ?_, fun c ρ hρ δ e ↦ ?_⟩
  · rcases he with he | he
    · by_cases hx : p e ∈ tsupport χ
      · exact hp.eventually_contMDiffAt_patch_of_mem_tsupport h₀ hR hpsm
          (hF.eventually_contMDiffAt e he) (hF.apply_base e) hχ (hχs hx)
      · have hpq : ContinuousAt (fun q : C × E ↦ p q.2) (c₀, e) :=
          (hp.continuous.comp continuous_snd).continuousAt
        have heq : ∀ᶠ q : C × E in 𝓝 (c₀, e),
            uncurry (hp.patch IG R ρ₀ F y χ) q = uncurry F q :=
          (hpq.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx)).mono fun q hq ↦
              hp.patch_of_eq_zero F y q.1 (image_eq_zero_of_notMem_tsupport hq)
        filter_upwards [eventually_eventually_nhds.2 heq, hF.eventually_contMDiffAt e he]
          with q hq hq'
        exact hq'.congr_of_eventuallyEq hq
    · exact hp.eventually_contMDiffAt_patch_of_eventually_eq_one hR F
        (hχs' (by simp [he.self_of_nhds])) he
  · by_cases h : χ (p e) = 0
    · rw [hp.patch_of_eq_zero F y c₀ h, hF.apply_base]
    · simp [hp.patch_of_ne_zero F y c₀ h, hF.apply_base, h₀, chartContract_self]
  · have hpe : p (δ • e) = p e := hp.map_smul δ
    by_cases h : χ (p e) = 0
    · rw [hp.patch_of_eq_zero F y c h, hp.patch_of_eq_zero F y c (hpe ▸ h),
        hF.apply_smul c ρ hρ]
    · rw [hp.patch_of_ne_zero F y c h, hp.patch_of_ne_zero F y c (hpe ▸ h), hpe,
        hp.deckChange_smul_right (hχs' h), hF.apply_smul c ρ hρ, hρ, hρ, map_mul, map_mul]
      have h : (ρ₀ δ * ρ₀ (hp.deckChange y e (p e)))⁻¹ * (ρ₀ δ * F c e * (ρ δ)⁻¹) *
          (ρ δ * ρ (hp.deckChange y e (p e))) =
          (ρ₀ (hp.deckChange y e (p e)))⁻¹ * F c e * ρ (hp.deckChange y e (p e)) := by group
      rw [h]
      group

/-- Smooth cutoff functions equal to `1` near a point and supported in a given neighbourhood. -/
private theorem exists_cutoff [FiniteDimensional ℝ EB] [T2Space X] [IsManifold IB ∞ X]
    {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ χ : X → ℝ, ContMDiff IB 𝓘(ℝ, ℝ) ∞ χ ∧ tsupport χ ⊆ s ∧ ∀ᶠ x' in 𝓝 x, χ x' = 1 := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IB) x).mem_iff.1 hs
  exact ⟨f, f.contMDiff, hf, f.eventuallyEq_one⟩

omit [LieGroup IG ∞ G] [IG.Boundaryless] in
include hp in
/-- Over a compact base, the maps of a jointly smooth equivariant family are smooth everywhere, for
parameters near `c₀`. -/
private theorem eventually_forall_contMDiff [CompactSpace X] [ContMDiffMul IG ∞ G]
    [ContMDiffConstSMul IE ∞ Γ E] {F : C → E → G}
    (hF : ∀ e, ∀ᶠ q in 𝓝 (c₀, e), ContMDiffAt (IC.prod IE) IG ∞ (uncurry F) q)
    (hFρ : ∀ (c : C) (ρ : Γ →* G), (∀ γ, R c γ = ρ γ) →
      ∀ δ e, F c (δ • e) = ρ₀ δ * F c e * (ρ δ)⁻¹) :
    ∀ᶠ c in 𝓝 c₀, ∀ ρ : Γ →* G, (∀ γ, R c γ = ρ γ) → ContMDiff IE IG ∞ (F c) := by
  suffices h : ∀ᶠ c in 𝓝 c₀, ∀ x ∈ (univ : Set X), ∃ e, p e = x ∧ ContMDiffAt IE IG ∞ (F c) e by
    filter_upwards [h] with c hc ρ hρ a
    -- The point `a` is a translate of a point `e` at which `F c` is smooth.
    obtain ⟨e, hea, he⟩ := hc (p a) (mem_univ _)
    obtain ⟨δ, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hea
    have h₂ : ContMDiffAt IE IG ∞ (fun x ↦ F c (δ • x)) a :=
      he.comp a (contMDiff_const_smul δ a)
    refine ((contMDiffAt_const (c := (ρ₀ δ)⁻¹)).mul h₂).mul (contMDiffAt_const (c := ρ δ))
      |>.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
    simp [hFρ c ρ hρ, mul_assoc]
  refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ ?_
  obtain ⟨e, rfl⟩ := hp.surjective x
  set φ := hp.isLocalHomeomorph.localInverseAt e
  have he : p e ∈ φ.source := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hφe : φ (p e) = e := hp.isLocalHomeomorph.localInverseAt_apply_self
  have hlim : ContinuousAt (Prod.map id φ : C × X → C × E) (c₀, p e) :=
    continuousAt_id.prodMap (φ.continuousAt he)
  filter_upwards [hlim.eventually (by simpa only [Prod.map, id_eq, hφe] using hF e),
    (continuousAt_snd (p := (c₀, p e))).eventually (φ.open_source.mem_nhds he)] with z hz hzφ
  exact ⟨φ z.2, hp.isLocalHomeomorph.apply_localInverseAt_of_mem hzφ,
    hz.comp (φ z.2) (contMDiffAt_const.prodMk contMDiffAt_id)⟩

include hp in
/-- **Smooth families of equivariant maps for deformations of a homomorphism.** Let `p : E → X` be a
smooth covering with group `Γ` and compact base, `ρ₀ : Γ →* G` a homomorphism to a Lie group, and
`R : C → Γ → G` a family of maps, smooth in the parameter `c`, with `R c₀ = ρ₀`. There is a family
of maps `F c : E → G`, jointly smooth near `{c₀} × E`, with `F c₀ = 1`, such that whenever `R c` is
a homomorphism `ρ`, the map `F c` satisfies `F c (δ • e) = ρ₀ δ * F c e * (ρ δ)⁻¹`, takes the value
`1` at the given point `e₀` and, if `c` is close to `c₀`, is smooth on `E`. -/
theorem exists_family_apply_smul_eq [CompactSpace X] [FiniteDimensional ℝ EB] [T2Space X]
    [IsManifold IB ∞ X] [ContMDiffConstSMul IE ∞ Γ E] (h₀ : ∀ γ, R c₀ γ = ρ₀ γ)
    (hR : ∀ γ, ContMDiff IC IG ∞ fun c ↦ R c γ) (hpsm : ContMDiff IE IB ∞ p) (e₀ : E) :
    ∃ F : C → E → G,
      (∀ e, ∀ᶠ q in 𝓝 (c₀, e), ContMDiffAt (IC.prod IE) IG ∞ (uncurry F) q) ∧
      (∀ e, F c₀ e = 1) ∧
      (∀ (c : C) (ρ : Γ →* G), (∀ γ, R c γ = ρ γ) →
        F c e₀ = 1 ∧ ∀ δ e, F c (δ • e) = ρ₀ δ * F c e * (ρ δ)⁻¹) ∧
      ∀ᶠ c in 𝓝 c₀, ∀ ρ : Γ →* G, (∀ γ, R c γ = ρ γ) → ContMDiff IE IG ∞ (F c) := by
  choose χ hχ hχs hχ₁ using fun x : X ↦ exists_cutoff (IB := IB)
    ((hp.isLocalHomeomorph.localInverseAt (surjInv hp.surjective x)).open_source.mem_nhds
      (hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective x))
  -- Interpolate successively over a finite cover of `X`.
  have hfin (t : Finset X) : ∃ F : C → E → G, IsPartialSolution (p := p) IE IC IG R c₀ ρ₀ F
      {x | ∃ i ∈ t, ∀ᶠ x' in 𝓝 x, χ i x' = 1} := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using hp.isPartialSolution_empty h₀
    | insert i t _ ih =>
      obtain ⟨F, hF⟩ := ih
      refine ⟨hp.patch IG R ρ₀ F (surjInv hp.surjective i) (χ i), ?_⟩
      convert hF.patch hp h₀ hR hpsm (hχ i) (hχs i) using 1
      ext x
      simp [or_comm]
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun i ↦ {x | ∀ᶠ x' in 𝓝 x, χ i x' = 1})
    fun i _ ↦ eventually_eventually_nhds.2 (hχ₁ i)
  obtain ⟨F, hF⟩ := hfin t
  -- One more interpolation, near `p e₀`, makes the value at `e₀` equal to `1`.
  obtain ⟨ψ, hψ, hψs, hψ₁⟩ := exists_cutoff (IB := IB)
    ((hp.isLocalHomeomorph.localInverseAt e₀).open_source.mem_nhds
      (hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := e₀)))
  have hF' := hF.patch hp h₀ hR hpsm hψ hψs
  have hsm (e : E) := hF'.eventually_contMDiffAt e <| Or.inl <| by
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht.2 (mem_univ (p e)))
    exact ⟨i, hi, h⟩
  have h1 : ψ (p e₀) = 1 := hψ₁.self_of_nhds
  refine ⟨hp.patch IG R ρ₀ F e₀ ψ, hsm, hF'.apply_base,
    fun c ρ hρ ↦ ⟨?_, hF'.apply_smul c ρ hρ⟩, hp.eventually_forall_contMDiff hsm hF'.apply_smul⟩
  simp [hp.patch_of_ne_zero F e₀ c (h1 ▸ one_ne_zero), h1, hρ, chartContract_one]

end IsQuotientCoveringMap
