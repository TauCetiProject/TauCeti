/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Prod
public import TauCeti.Topology.VectorBundle.IsometricAction.HermitianSum
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension

/-!
# Smooth isometric actions on vector bundles

Let a Lie group `G` act on a manifold `M` and, by fibrewise linear isometries
`Φ g x : E (g⁻¹ • x) → E x`, on a vector bundle `E → M` over `𝕜 = ℝ` or `ℂ`
(`TauCeti.IsometricBundleAction`). The definition of such an action asks each `Φ g` to be continuous
in charts for fixed `g`. This file defines the actions that are `C^n` jointly in the group element
and the point (`TauCeti.IsometricBundleAction.IsContMDiff`): for all trivializations `t`, `t'` of
the atlas and every vector `v` of the model fibre, `(g, x) ↦ t' (Φ g x (t⁻¹ v))` is `C^n` where it
is defined. These are the `G`-equivariant vector bundles over which one averages differential and
pseudodifferential operators.

For a smooth action, the inverse fibre maps `E x → E (g⁻¹ • x)` are smooth too, `G` moves smooth
sections to smooth sections, and the moved section depends smoothly on the group element.
Smoothness holds for the action on a trivial bundle through a smooth representation on its fibre,
and passes to Whitney sums and to orthogonal sums.

For actions by linear isomorphisms that preserve no metric (`TauCeti.LinearBundleAction`),
differentiability is instead stated for the action map `(g, v) ↦ g⁻¹ • v` on `G × TotalSpace F E`
(`TauCeti.LinearBundleAction.contMDiffSMul_totalSpaceMulAction`). The form in trivializations used
here is the one in which the averages of operators over a compact group take the fibre maps.

## Main definitions

* `TauCeti.IsometricBundleAction.IsContMDiff`: the action is `C^n` in trivializations, jointly in
  the group element and the point.

## Main results

* `TauCeti.IsometricBundleAction.IsContMDiff.contMDiffOn_linearIsometryEquiv_symm`: the inverses of
  the fibre maps are `C^n` in trivializations.
* `TauCeti.IsometricBundleAction.IsContMDiff.contMDiff_apply_section`: `(g, x) ↦ (g · s)(x)` is
  `C^n` for a `C^n` section `s`.
* `TauCeti.IsometricBundleAction.IsContMDiff.contMDiff_mk_linearIsometryEquiv_symm`:
  `(g, v) ↦ g⁻¹ • v` is `C^n` on `G × TotalSpace F E`.
* `TauCeti.IsometricBundleAction.isContMDiff_trivial`,
  `TauCeti.IsometricBundleAction.IsContMDiff.prod` and
  `TauCeti.IsometricBundleAction.IsContMDiff.hermitianSum`: smoothness of the actions on trivial
  bundles, Whitney sums and orthogonal sums.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §5
  (smooth `G`-vector bundles over a `G`-manifold and averaging over `G`).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti

namespace IsometricBundleAction

variable {𝕜 : Type*} [RCLike 𝕜]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [MulAction G M] {n : ℕ∞ω}

section Basic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  {Φ : IsometricBundleAction 𝕜 F E G}

variable (IG I n Φ) in
/-- The isometric action `Φ` of `G` on `E → M` is `C^n` in trivializations, jointly in the group
element and the point: for all trivializations `t`, `t'` of the atlas and every vector `v` of the
model fibre, `(g, x) ↦ t' (Φ g x (t⁻¹ v))` is `C^n` on the set where `x` lies in the base set of
`t'` and `g⁻¹ • x` in that of `t`. -/
def IsContMDiff : Prop :=
  ∀ (t : Trivialization F (π F E)) [MemTrivializationAtlas t]
    (t' : Trivialization F (π F E)) [MemTrivializationAtlas t'] (v : F),
    ContMDiffOn (IG.prod I) 𝓘(ℝ, F) n
      (fun p : G × M ↦ t'.continuousLinearMapAt 𝕜 p.2 (Φ p.1 p.2 (t.symmL 𝕜 (p.1⁻¹ • p.2) v)))
      {p | p.2 ∈ t'.baseSet ∧ p.1⁻¹ • p.2 ∈ t.baseSet}

/-- The characterization of `C^n` isometric actions by their chart expressions. -/
theorem isContMDiff_iff : Φ.IsContMDiff IG I n ↔
    ∀ (t : Trivialization F (π F E)) [MemTrivializationAtlas t]
      (t' : Trivialization F (π F E)) [MemTrivializationAtlas t'] (v : F),
      ContMDiffOn (IG.prod I) 𝓘(ℝ, F) n
        (fun p : G × M ↦ t'.continuousLinearMapAt 𝕜 p.2 (Φ p.1 p.2 (t.symmL 𝕜 (p.1⁻¹ • p.2) v)))
        {p | p.2 ∈ t'.baseSet ∧ p.1⁻¹ • p.2 ∈ t.baseSet} :=
  Iff.rfl

/-- A `C^n` isometric action is `C^m` for `m ≤ n`. -/
theorem IsContMDiff.of_le {m : ℕ∞ω} (h : Φ.IsContMDiff IG I n) (hmn : m ≤ n) :
    Φ.IsContMDiff IG I m :=
  fun t _ t' _ v ↦ (h t t' v).of_le hmn

/-- The inverses `E x → E (g⁻¹ • x)` of the fibre maps of a `C^n` isometric action are `C^n` in
trivializations, jointly in the group element and the point. -/
theorem IsContMDiff.contMDiffOn_linearIsometryEquiv_symm [LieGroup IG n G]
    [ContMDiffSMul IG I n G M] (h : Φ.IsContMDiff IG I n)
    (t : Trivialization F (π F E)) [MemTrivializationAtlas t]
    (t' : Trivialization F (π F E)) [MemTrivializationAtlas t'] (v : F) :
    ContMDiffOn (IG.prod I) 𝓘(ℝ, F) n
      (fun p : G × M ↦ t'.continuousLinearMapAt 𝕜 (p.1⁻¹ • p.2)
        ((Φ.linearIsometryEquiv p.1 p.2).symm (t.symmL 𝕜 p.2 v)))
      {p | p.2 ∈ t.baseSet ∧ p.1⁻¹ • p.2 ∈ t'.baseSet} := by
  refine ((h t t' v).comp (((contMDiff_inv IG n).comp contMDiff_fst).prodMk
    (contMDiff_inv_smul IG I n)).contMDiffOn fun p hp ↦ ?_).congr fun p _ ↦ ?_
  · simpa only [mem_ofPred_eq, mem_preimage, Function.comp_apply, inv_inv, smul_inv_smul] using
      hp.symm
  · exact congrArg _ (Φ.linearIsometryEquiv_symm_apply_section p.1 (fun x ↦ t.symmL 𝕜 x v) p.2)

/-- Let `A q : E (a q) → E (c q)` be linear maps between fibres, parametrized by a manifold `N`,
whose expressions in the preferred trivializations at `a q₀` and `c q₀` are `C^n` at `q₀` for each
fixed vector of the model fibre. If `c` and the family of vectors `v q ∈ E (a q)` are `C^n` at `q₀`,
then so is `q ↦ A q (v q)`, as a map to the total space. -/
private theorem contMDiffAt_mk_apply_of_symmL [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
    {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
    {a c : N → M} {A : ∀ q, E (a q) →L[𝕜] E (c q)} {v : ∀ q, E (a q)} {q₀ : N}
    (hA : ∀ w : F, ContMDiffAt J 𝓘(ℝ, F) n
      (fun q ↦ (trivializationAt F E (c q₀)).continuousLinearMapAt 𝕜 (c q)
        (A q ((trivializationAt F E (a q₀)).symmL 𝕜 (a q) w))) q₀)
    (hc : ContMDiffAt J I n c q₀)
    (hv : ContMDiffAt J (I.prod 𝓘(ℝ, F)) n (fun q ↦ TotalSpace.mk' F (a q) (v q)) q₀) :
    ContMDiffAt J (I.prod 𝓘(ℝ, F)) n (fun q ↦ TotalSpace.mk' F (c q) (A q (v q))) q₀ := by
  obtain ⟨ha, hw⟩ := contMDiffAt_totalSpace_iff.1 hv
  refine contMDiffAt_totalSpace_iff.2 ⟨hc, ?_⟩
  set t := trivializationAt F E (a q₀)
  set t' := trivializationAt F E (c q₀)
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ 𝕜 F
  -- The chart expressions of the fibre maps, as real-linear maps, depend smoothly on `q` because
  -- their values at each fixed vector do.
  let X : N → F →L[ℝ] F := fun q ↦
    (t'.continuousLinearMapAt 𝕜 (c q) ∘L A q ∘L t.symmL 𝕜 (a q)).restrictScalars ℝ
  have hXv (q : N) (w : F) :
      X q w = t'.continuousLinearMapAt 𝕜 (c q) (A q (t.symmL 𝕜 (a q) w)) := by
    simp only [X, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply]
  have hX : ContMDiffAt J 𝓘(ℝ, F →L[ℝ] F) n X q₀ :=
    contMDiffAt_clm_apply.2 fun w ↦ by simpa only [hXv] using hA w
  refine (hX.clm_apply hw).congr_of_eventuallyEq ?_
  filter_upwards [ha.continuousAt.preimage_mem_nhds
      (t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E _)),
    hc.continuousAt.preimage_mem_nhds
      (t'.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E _))] with q hq hq'
  -- In the chart `t'`, the image vector is the chart expression applied to the coordinates in `t`.
  have hvq : v q = t.symmL 𝕜 (a q) (t (TotalSpace.mk' F (a q) (v q))).2 := by
    rw [t.symmL_apply hq]
    exact (t.symm_apply_apply_mk hq _).symm
  rw [← t'.continuousLinearMapAt_apply_of_mem 𝕜 hq', hXv, ← hvq]

/-- **A smooth action moves smooth sections smoothly.** If the isometric action `Φ` is `C^n` and
`(g, x) ↦ g⁻¹ • x` is `C^n`, then for a `C^n` section `s` of `E` the moved section
`(g, x) ↦ Φ g x (s (g⁻¹ • x))` is `C^n` jointly in the group element and the point. -/
theorem IsContMDiff.contMDiff_apply_section [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
    (h : Φ.IsContMDiff IG I n) (hsmul : ContMDiff (IG.prod I) I n fun p : G × M ↦ p.1⁻¹ • p.2)
    {s : ∀ x, E x} (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) n fun x ↦ TotalSpace.mk' F x (s x)) :
    ContMDiff (IG.prod I) (I.prod 𝓘(ℝ, F)) n
      fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2))) := by
  intro q₀
  set t := trivializationAt F E (q₀.1⁻¹ • q₀.2)
  set t' := trivializationAt F E q₀.2
  have hU : {p : G × M | p.2 ∈ t'.baseSet ∧ p.1⁻¹ • p.2 ∈ t.baseSet} ∈ nhds q₀ :=
    ((t'.open_baseSet.preimage continuous_snd).inter
      (t.open_baseSet.preimage hsmul.continuous)).mem_nhds
        ⟨mem_baseSet_trivializationAt F E _, mem_baseSet_trivializationAt F E _⟩
  exact contMDiffAt_mk_apply_of_symmL (A := fun q ↦ (Φ q.1 q.2).toContinuousLinearMap)
    (fun w ↦ by
      simpa only [LinearIsometry.coe_toContinuousLinearMap] using (h t t' w).contMDiffAt hU)
    (contMDiff_snd q₀) ((hs _).comp q₀ (hsmul q₀))

/-- **A smooth action is smooth on the total space.** If the isometric action `Φ` is `C^n`, then so
is the map `(g, v) ↦ g⁻¹ • v` on `G × TotalSpace F E`, which sends a vector `v` over `x` to
`(Φ g x)⁻¹ v` over `g⁻¹ • x`. -/
theorem IsContMDiff.contMDiff_mk_linearIsometryEquiv_symm [IsScalarTower ℝ 𝕜 F]
    [FiniteDimensional 𝕜 F] [LieGroup IG n G] [ContMDiffSMul IG I n G M]
    (h : Φ.IsContMDiff IG I n) :
    ContMDiff (IG.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) n
      fun q : G × TotalSpace F E ↦ TotalSpace.mk' F (q.1⁻¹ • q.2.proj)
        ((Φ.linearIsometryEquiv q.1 q.2.proj).symm q.2.snd) := by
  intro q₀
  have hproj : ContMDiff (IG.prod (I.prod 𝓘(ℝ, F))) (IG.prod I) n
      fun q : G × TotalSpace F E ↦ (q.1, q.2.proj) :=
    contMDiff_fst.prodMk ((contMDiff_proj E).comp contMDiff_snd)
  have hsmul := contMDiff_inv_smul (G := G) (M := M) IG I n
  set t := trivializationAt F E q₀.2.proj
  set t' := trivializationAt F E (q₀.1⁻¹ • q₀.2.proj)
  have hU : {p : G × M | p.2 ∈ t.baseSet ∧ p.1⁻¹ • p.2 ∈ t'.baseSet} ∈
      nhds (q₀.1, q₀.2.proj) :=
    ((t.open_baseSet.preimage continuous_snd).inter
      (t'.open_baseSet.preimage hsmul.continuous)).mem_nhds
        ⟨mem_baseSet_trivializationAt F E _, mem_baseSet_trivializationAt F E _⟩
  exact contMDiffAt_mk_apply_of_symmL
    (A := fun q : G × TotalSpace F E ↦
      (Φ.linearIsometryEquiv q.1 q.2.proj).symm.toLinearIsometry.toContinuousLinearMap)
    (fun w ↦ by
      simpa only [LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, Function.comp_def] using
        ((h.contMDiffOn_linearIsometryEquiv_symm t t' w).contMDiffAt hU).comp q₀ (hproj q₀))
    ((hsmul.comp hproj) q₀) (contMDiff_snd q₀)

/-- A `C^n` isometric action moves continuous sections continuously: for a continuous section `s`,
the moved section `(g, x) ↦ Φ g x (s (g⁻¹ • x))` is jointly continuous. -/
theorem IsContMDiff.continuous_apply_section [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
    (h : Φ.IsContMDiff IG I n) (hsmul : Continuous fun p : G × M ↦ p.1⁻¹ • p.2)
    {s : ∀ x, E x} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) :
    Continuous fun q : G × M ↦ TotalSpace.mk' F q.2 (Φ q.1 q.2 (s (q.1⁻¹ • q.2))) :=
  ((h.of_le zero_le).contMDiff_apply_section (contMDiff_zero_iff.2 hsmul)
    (contMDiff_zero_iff.2 hs)).continuous

/-- Each element `g` of a Lie group acting `C^n` on `M` and on `E` moves a `C^n` section `s` of `E`
to a `C^n` section, `y ↦ Φ g y (s (g⁻¹ • y))`. -/
theorem IsContMDiff.exists_contMDiffSection_apply_eq [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F]
    [LieGroup IG n G] [ContMDiffSMul IG I n G M] (h : Φ.IsContMDiff IG I n) (g : G)
    (s : Cₛ^n⟮I; F, E⟯) : ∃ v : Cₛ^n⟮I; F, E⟯, ∀ y, v y = Φ g y (s (g⁻¹ • y)) :=
  ⟨⟨fun y ↦ Φ g y (s (g⁻¹ • y)), (h.contMDiff_apply_section (contMDiff_inv_smul IG I n)
    s.contMDiff).comp (contMDiff_const.prodMk contMDiff_id)⟩, fun _ ↦ rfl⟩

end Basic

section Trivial

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- The action on a trivial bundle through a representation `σ` of `G` on the fibre by linear
isometries is `C^n` when the orbits `g ↦ σ g v` are. -/
theorem isContMDiff_trivial {σ : G →* F ≃ₗᵢ[𝕜] F}
    (hσ : ∀ v, ContMDiff IG 𝓘(ℝ, F) n fun g ↦ σ g v) :
    (trivial M σ).IsContMDiff IG I n := by
  intro t _ t' _ v
  obtain rfl := Trivial.eq_trivialization M F t
  obtain rfl := Trivial.eq_trivialization M F t'
  simpa [Function.comp_def] using ((hσ v).comp contMDiff_fst).contMDiffOn

end Trivial

section Sum

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedSpace ℝ F₂]
  {E₁ E₂ : M → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, NormedAddCommGroup (E₂ x)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂]

section Prod

variable [∀ x, NormedSpace 𝕜 (E₁ x)] [∀ x, NormedSpace 𝕜 (E₂ x)]
  [VectorBundle 𝕜 F₁ E₁] [VectorBundle 𝕜 F₂ E₂]
  {Φ₁ : IsometricBundleAction 𝕜 F₁ E₁ G} {Φ₂ : IsometricBundleAction 𝕜 F₂ E₂ G}

/-- The componentwise action on the Whitney sum of two bundles is `C^n` when both actions are. -/
theorem IsContMDiff.prod (h₁ : Φ₁.IsContMDiff IG I n) (h₂ : Φ₂.IsContMDiff IG I n) :
    (Φ₁.prod Φ₂).IsContMDiff IG I n := by
  intro t _ t' _ v
  have h := Bundle.Prod.contMDiffOn_continuousLinearMapAt_prodMap_symmL (IP := IG.prod I)
    (a := fun p : G × M ↦ p.1⁻¹ • p.2) (c := fun p ↦ p.2)
    (A := fun p ↦ (Φ₁ p.1 p.2).toContinuousLinearMap)
    (B := fun p ↦ (Φ₂ p.1 p.2).toContinuousLinearMap)
    (fun e _ e' _ v ↦ (h₁ e e' v).mono fun _ hp ↦ ⟨hp.2, hp.1⟩)
    (fun e _ e' _ v ↦ (h₂ e e' v).mono fun _ hp ↦ ⟨hp.2, hp.1⟩) t t' v
  refine ContMDiffOn.congr (h.mono ?_) fun p _ ↦ ?_
  · exact fun _ hp ↦ ⟨hp.2, hp.1⟩
  · simp only [prod_apply]
    -- `ContinuousLinearMap.prodMap` applies `A p` and `B p` to the two components by definition,
    -- and `(Φ₁ g x).toContinuousLinearMap` has the same values as `Φ₁ g x`. The lemma
    -- `ContinuousLinearMap.coe_prodMap'` does not unify with this goal, which is stated on the
    -- fibres of the Whitney sum `E₁ ×ᵇ E₂` rather than on the products `E₁ x × E₂ x`.
    rfl

end Prod

section HermitianSum

variable [∀ x, InnerProductSpace 𝕜 (E₁ x)] [∀ x, InnerProductSpace 𝕜 (E₂ x)]
  [VectorBundle 𝕜 F₁ E₁] [VectorBundle 𝕜 F₂ E₂]
  {Φ₁ : IsometricBundleAction 𝕜 F₁ E₁ G} {Φ₂ : IsometricBundleAction 𝕜 F₂ E₂ G}

/-- The componentwise action on the orthogonal sum of two Hermitian bundles is `C^n` when both
actions are. -/
theorem IsContMDiff.hermitianSum (h₁ : Φ₁.IsContMDiff IG I n) (h₂ : Φ₂.IsContMDiff IG I n) :
    (Φ₁.hermitianSum Φ₂).IsContMDiff IG I n := by
  -- `HermitianSum 𝕜 E₁ E₂` is a copy of `E₁ ×ᵇ E₂` with the same trivializations, and
  -- `HermitianSum.toProd` is the identity of a fibre, so the chart expressions of the fibre maps
  -- are, definitionally, those of the componentwise action `Φ₁.prod Φ₂` on the Whitney sum.
  exact fun t ht t' ht' v ↦ (@isContMDiff_iff.1 (h₁.prod h₂) t ht t' ht' v).congr fun p _ ↦ by
    simp only [prod_apply]
    exact congrArg (t'.continuousLinearMapAt 𝕜 p.2) (toProd_hermitianSum_apply Φ₁ Φ₂ p.1 p.2 _)

end HermitianSum

end Sum

end IsometricBundleAction
end TauCeti
