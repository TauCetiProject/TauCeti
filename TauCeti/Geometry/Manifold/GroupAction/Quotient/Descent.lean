/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Quotient
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Smooth descent along a free proper orbit projection

Let a finite-dimensional real Lie group act freely, properly and smoothly on a finite-dimensional
boundaryless manifold. The orbit projection is a surjective smooth submersion.
Thus an invariant map is `C^m` exactly when its descent is `C^m`, for `m ≤ ∞`.
This universal property gives smooth maps between orbit manifolds from equivariant maps on their
total spaces. In particular, a commuting action descends to the quotient, and an equivariant
diffeomorphism identifies the two quotient manifolds.

In the namespaces `ProperSMul` and `ProperVAdd`:

* `contMDiffAt_orbitRelQuotientLift_iff`, `contMDiff_orbitRelQuotientLift_iff` and
  `existsUnique_contMDiff_comp_quotientMk_eq` give the local and global descent criteria.
* `contMDiffSMul_orbitRelQuotient` and `contMDiffConstSMul_orbitRelQuotient`, with their additive
  counterparts, descend a commuting smooth action or an action by smooth maps.
* `contMDiff_orbitRelQuotientMap` and `isSubmersion_orbitRelQuotientMap` descend equivariant
  `C^m` maps and, for `1 ≤ m ≤ ∞`, equivariant `C^m` submersions.
* `orbitRelQuotientDiffeomorph` sends the orbit of `x` to the orbit of `e x` for an equivariant
  `C^m` diffeomorphism `e`.

For properly discontinuous actions on manifolds modelled on the same space as the quotient,
see `TauCeti.Geometry.Manifold.Quotient.Descent`.
-/

public section

noncomputable section

open Function Set Filter Manifold Module Topology TauCeti
open scoped ContDiff Manifold

namespace ProperSMul

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] [ProperSMul G M] [IsCancelSMul G M]

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  {m : ℕ∞ω}

/-- For a free proper smooth Lie group action and `m ≤ ∞`, the descent
`TauCeti.MulAction.orbitRelQuotientLift f hf` of a `G`-invariant map `f : M → N` is `C^m` at `[x]`
exactly when `f` is `C^m` at `x`. -/
theorem contMDiffAt_orbitRelQuotientLift_iff (hm : m ≤ ∞) {f : M → N}
    {hf : ∀ (g : G) (x : M), f (g • x) = f x} {x : M} :
    letI := orbitRelQuotientChartedSpace I G I' M
    ContMDiffAt 𝓘(ℝ, QuotientModelSpace E E') IN m
      (TauCeti.MulAction.orbitRelQuotientLift f hf)
      (Quotient.mk (_root_.MulAction.orbitRel G M) x) ↔
      ContMDiffAt I' IN m f x := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  rw [← (((isSubmersion_quotientMk (I := I) (G := G) (I' := I') (M := M)).isSubmersionAt
    x).contMDiffAt_comp_iff hm), TauCeti.MulAction.orbitRelQuotientLift_comp_mk]

/-- **Smooth descent to the orbit space.** For a free proper smooth Lie group action and `m ≤ ∞`,
the descent `TauCeti.MulAction.orbitRelQuotientLift f hf` of a `G`-invariant map `f : M → N` is
`C^m` on `M ⧸ G` exactly when `f` is `C^m` on `M`. -/
theorem contMDiff_orbitRelQuotientLift_iff (hm : m ≤ ∞) {f : M → N}
    {hf : ∀ (g : G) (x : M), f (g • x) = f x} :
    letI := orbitRelQuotientChartedSpace I G I' M
    ContMDiff 𝓘(ℝ, QuotientModelSpace E E') IN m
      (TauCeti.MulAction.orbitRelQuotientLift f hf) ↔
      ContMDiff I' IN m f := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  rw [← ((isSubmersion_quotientMk (I := I) (G := G) (I' := I') (M := M)).contMDiff_comp_iff
    Quotient.mk_surjective hm), TauCeti.MulAction.orbitRelQuotientLift_comp_mk]

/-- **Universal property of the quotient manifold.** For a free proper smooth Lie group action,
every `G`-invariant `C^m` map (`m ≤ ∞`) `f : M → N` factors uniquely through
`Quotient.mk (MulAction.orbitRel G M)` as a `C^m` map on `M ⧸ G`. -/
theorem existsUnique_contMDiff_comp_quotientMk_eq (hm : m ≤ ∞) {f : M → N}
    (hf_diff : ContMDiff I' IN m f) (hf_inv : ∀ (g : G) (x : M), f (g • x) = f x) :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∃! f' : _root_.MulAction.orbitRel.Quotient G M → N,
      ContMDiff 𝓘(ℝ, QuotientModelSpace E E') IN m f' ∧
        f' ∘ Quotient.mk (_root_.MulAction.orbitRel G M) = f := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  refine (isSubmersion_quotientMk (I := I) (G := G) (I' := I')
    (M := M)).existsUnique_contMDiff_comp_eq Quotient.mk_surjective hm hf_diff ?_
  rintro x y hxy
  obtain ⟨g, rfl⟩ := _root_.MulAction.orbitRel_apply.1 (Quotient.exact hxy)
  exact hf_inv g y

/-- **Commuting actions descend smoothly to the orbit manifold.** For a free proper smooth Lie
group action of `G` on `M` and `m ≤ ∞`, a `C^m` action of `L` on `M` commuting with that of `G`
induces a `C^m` action `l • [x] = [l • x]` on `M ⧸ G`
(`MulAction.orbitRel.Quotient.instSMulOfSMulCommClass`), for any charted parameter space `L`. -/
theorem contMDiffSMul_orbitRelQuotient (hm : m ≤ ∞) {EL HL L : Type*} [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
    [TopologicalSpace L] [ChartedSpace HL L] [SMul L M]
    [SMulCommClass L G M] [ContMDiffSMul IL I' m L M] :
    letI := orbitRelQuotientChartedSpace I G I' M
    ContMDiffSMul IL 𝓘(ℝ, QuotientModelSpace E E') m L
      (_root_.MulAction.orbitRel.Quotient G M) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  refine ⟨fun ⟨l, q⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  obtain ⟨U, hU, hx, s, -, hs, hsec⟩ :=
    exists_contMDiffOn_section_quotientMk (I := I) (G := G) (I' := I') x
  have hls : ContMDiffAt (IL.prod 𝓘(ℝ, QuotientModelSpace E E')) (IL.prod I') m
      (Prod.map id s) (l, Quotient.mk (_root_.MulAction.orbitRel G M) x) :=
    contMDiffAt_id.prodMap ((hs.of_le hm).contMDiffAt (hU.mem_nhds hx))
  refine (((contMDiff_quotientMk (I := I) (G := G) (I' := I')).of_le hm).contMDiffAt.comp _
    (ContMDiffSMul.contMDiff_smul.contMDiffAt.comp _ hls)).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto (l, Quotient.mk _ x)) (hU.mem_nhds hx)] with z hz
  exact congrArg (fun q ↦ z.1 • q) (hsec z.2 hz).symm

/-- **Commuting actions by smooth maps descend to the orbit manifold.** For a free proper smooth Lie
group action of `G` on `M` and `m ≤ ∞`, an action of `L` on `M` by `C^m` maps commuting with that
of `G` induces an action `l • [x] = [l • x]` on `M ⧸ G` by `C^m` maps. No topology on `L` is
needed. -/
theorem contMDiffConstSMul_orbitRelQuotient (hm : m ≤ ∞) {L : Type*} [SMul L M]
    [SMulCommClass L G M] [ContMDiffConstSMul I' m L M] :
    letI := orbitRelQuotientChartedSpace I G I' M
    ContMDiffConstSMul 𝓘(ℝ, QuotientModelSpace E E') m L
      (_root_.MulAction.orbitRel.Quotient G M) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  have hπ := isSubmersion_quotientMk (I := I) (G := G) (I' := I') (M := M)
  refine ⟨fun l ↦ (hπ.contMDiff_comp_iff Quotient.mk_surjective hm).1 ?_⟩
  rw [_root_.MulAction.orbitRel.Quotient.smul_comp_mk]
  exact (hπ.contMDiff.of_le hm).comp (contMDiff_const_smul l)

section Equivariant

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace H₂ G₂] [Group G₂] [LieGroup I₂ ∞ G₂]
  {E₂' : Type*} [NormedAddCommGroup E₂'] [NormedSpace ℝ E₂'] [FiniteDimensional ℝ E₂']
  {H₂' : Type*} [TopologicalSpace H₂'] {I₂' : ModelWithCorners ℝ E₂' H₂'} [I₂'.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂' M₂] [IsManifold I₂' ∞ M₂] [MulAction G₂ M₂]
  [ContMDiffSMul I₂ I₂' ∞ G₂ M₂] [ProperSMul G₂ M₂] [IsCancelSMul G₂ M₂]

/-- **Smoothness of equivariant maps on orbit spaces.** For `m ≤ ∞`, a `C^m` map `φ : M →ₑ[σ] M₂`
between two free proper smooth Lie group actions descends to a `C^m` map `M ⧸ G → M₂ ⧸ G₂`. -/
theorem contMDiff_orbitRelQuotientMap (hm : m ≤ ∞) {σ : G → G₂} {φ : M →ₑ[σ] M₂}
    (hφ : ContMDiff I' I₂' m φ) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    ContMDiff 𝓘(ℝ, QuotientModelSpace E E') 𝓘(ℝ, QuotientModelSpace E₂ E₂') m
      (MulActionHom.orbitRelQuotientMap φ) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  rw [← (isSubmersion_quotientMk (I := I) (G := G) (I' := I') (M := M)).contMDiff_comp_iff
    Quotient.mk_surjective hm, MulActionHom.orbitRelQuotientMap_comp_mk]
  exact ((contMDiff_quotientMk (I := I₂) (G := G₂) (I' := I₂') (M := M₂)).of_le hm).comp hφ

/-- **Submersions on orbit spaces.** For `1 ≤ m ≤ ∞`, a `C^m` submersion `φ : M →ₑ[σ] M₂` between
two free proper smooth Lie group actions descends to a `C^m` submersion `M ⧸ G → M₂ ⧸ G₂`. -/
theorem isSubmersion_orbitRelQuotientMap (hm : m ≤ ∞) (hm₁ : 1 ≤ m) {σ : G → G₂}
    {φ : M →ₑ[σ] M₂} (hφ : IsSubmersion I' I₂' m φ) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    IsSubmersion 𝓘(ℝ, QuotientModelSpace E E') 𝓘(ℝ, QuotientModelSpace E₂ E₂') m
      (MulActionHom.orbitRelQuotientMap φ) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  have : IsManifold I' m M := .of_le hm
  have : IsManifold 𝓘(ℝ, QuotientModelSpace E E') m (_root_.MulAction.orbitRel.Quotient G M) :=
    .of_le hm
  have : IsManifold 𝓘(ℝ, QuotientModelSpace E₂ E₂') m
      (_root_.MulAction.orbitRel.Quotient G₂ M₂) := .of_le hm
  have hq := (isSubmersion_quotientMk (I := I₂) (G := G₂) (I' := I₂') (M := M₂)).of_le hm
  refine IsSubmersion.of_comp ?_ ((contMDiff_quotientMk (I := I) (G := G)).of_le hm)
    Quotient.mk_surjective (contMDiff_orbitRelQuotientMap hm hφ.contMDiff) hm₁
  rw [MulActionHom.orbitRelQuotientMap_comp_mk]
  exact hq.comp hφ hm₁

variable (I I₂) in
/-- **An equivariant `C^m` diffeomorphism induces a `C^m` diffeomorphism of orbit manifolds.**
For `m ≤ ∞`, if `e : M ≃ₘ^m⟮I', I₂'⟯ M₂` intertwines two free proper smooth Lie group actions
along a group isomorphism `φ : G ≃* G₂`, then
`TauCeti.MulAction.orbitRelQuotientCongr φ e.toEquiv he` is a `C^m` diffeomorphism
`(M ⧸ G) ≃ₘ^m (M₂ ⧸ G₂)`. No smoothness assumption on `φ` is needed. -/
def orbitRelQuotientDiffeomorph (hm : m ≤ ∞) (φ : G ≃* G₂) (e : M ≃ₘ^m⟮I', I₂'⟯ M₂)
    (he : ∀ (g : G) (x : M), e (g • x) = φ g • e x) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    _root_.MulAction.orbitRel.Quotient G M ≃ₘ^m⟮𝓘(ℝ, QuotientModelSpace E E'),
      𝓘(ℝ, QuotientModelSpace E₂ E₂')⟯ _root_.MulAction.orbitRel.Quotient G₂ M₂ :=
  letI := orbitRelQuotientChartedSpace I G I' M
  letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  { toEquiv := TauCeti.MulAction.orbitRelQuotientCongr φ e.toEquiv he
    contMDiff_toFun := by
      let ψ : M →ₑ[φ] M₂ := ⟨e, he⟩
      refine (contMDiff_orbitRelQuotientMap (I := I) (I₂ := I₂) (φ := ψ) hm
        e.contMDiff).congr fun q ↦ Quotient.inductionOn q fun x ↦ ?_
      rw [MulActionHom.orbitRelQuotientMap_mk]
      exact TauCeti.MulAction.orbitRelQuotientCongr_mk φ e.toEquiv he x
    contMDiff_invFun := by
      let ψ : M₂ →ₑ[φ.symm] M := ⟨e.symm, fun g y ↦ e.injective (by simp [he])⟩
      refine (contMDiff_orbitRelQuotientMap (I := I₂) (I₂ := I) (φ := ψ) hm
        e.symm.contMDiff).congr fun q ↦ Quotient.inductionOn q fun y ↦ ?_
      rw [MulActionHom.orbitRelQuotientMap_mk]
      exact TauCeti.MulAction.orbitRelQuotientCongr_symm_mk φ e.toEquiv he y }

variable (I I₂) in
/-- The underlying equivalence of `orbitRelQuotientDiffeomorph` is
`TauCeti.MulAction.orbitRelQuotientCongr`. -/
@[simp]
theorem orbitRelQuotientDiffeomorph_toEquiv (hm : m ≤ ∞) (φ : G ≃* G₂)
    (e : M ≃ₘ^m⟮I', I₂'⟯ M₂) (he : ∀ (g : G) (x : M), e (g • x) = φ g • e x) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    (orbitRelQuotientDiffeomorph I I₂ hm φ e he).toEquiv =
      TauCeti.MulAction.orbitRelQuotientCongr φ e.toEquiv he :=
  (rfl)

variable (I I₂) in
/-- `orbitRelQuotientDiffeomorph` sends `[x]` to `[e x]`. -/
@[simp]
theorem orbitRelQuotientDiffeomorph_mk (hm : m ≤ ∞) (φ : G ≃* G₂)
    (e : M ≃ₘ^m⟮I', I₂'⟯ M₂) (he : ∀ (g : G) (x : M), e (g • x) = φ g • e x) (x : M) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    orbitRelQuotientDiffeomorph I I₂ hm φ e he
      (Quotient.mk (_root_.MulAction.orbitRel G M) x) =
      Quotient.mk (_root_.MulAction.orbitRel G₂ M₂) (e x) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  exact TauCeti.MulAction.orbitRelQuotientCongr_mk φ e.toEquiv he x

variable (I I₂) in
/-- The diffeomorphism of orbit spaces induced by an equivariant diffeomorphism `e` is the map of
orbit spaces induced by `e` as an equivariant map. -/
theorem coe_orbitRelQuotientDiffeomorph (hm : m ≤ ∞) (φ : G ≃* G₂)
    (e : M ≃ₘ^m⟮I', I₂'⟯ M₂) (he : ∀ (g : G) (x : M), e (g • x) = φ g • e x) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    ⇑(orbitRelQuotientDiffeomorph I I₂ hm φ e he) =
      MulActionHom.orbitRelQuotientMap (⟨e, he⟩ : M →ₑ[φ] M₂) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    rw [MulActionHom.orbitRelQuotientMap_mk]
    exact orbitRelQuotientDiffeomorph_mk I I₂ hm φ e he x

variable (I I₂) in
/-- The inverse of `orbitRelQuotientDiffeomorph` sends `[y]` to `[e.symm y]`. -/
@[simp]
theorem orbitRelQuotientDiffeomorph_symm_mk (hm : m ≤ ∞) (φ : G ≃* G₂)
    (e : M ≃ₘ^m⟮I', I₂'⟯ M₂) (he : ∀ (g : G) (x : M), e (g • x) = φ g • e x) (y : M₂) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    (orbitRelQuotientDiffeomorph I I₂ hm φ e he).symm
      (Quotient.mk (_root_.MulAction.orbitRel G₂ M₂) y) =
      Quotient.mk (_root_.MulAction.orbitRel G M) (e.symm y) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  exact TauCeti.MulAction.orbitRelQuotientCongr_symm_mk φ e.toEquiv he y

end Equivariant

end ProperSMul

namespace ProperVAdd

open ProperSMul (QuotientModelSpace)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [AddGroup G] [LieAddGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [AddAction G M]
  [ContMDiffVAdd I I' ∞ G M] [ProperVAdd G M] [IsCancelVAdd G M]

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  {m : ℕ∞ω}

/-- Pointwise smooth descent (`m ≤ ∞`) for a `G`-invariant map out of a free proper smooth additive
Lie group action. -/
theorem contMDiffAt_orbitRelQuotientLift_iff (hm : m ≤ ∞) {f : M → N}
    {hf : ∀ (g : G) (x : M), f (g +ᵥ x) = f x} {x : M} :
    letI := orbitRelQuotientChartedSpace I G I' M
    ContMDiffAt 𝓘(ℝ, QuotientModelSpace E E') IN m
      (TauCeti.AddAction.orbitRelQuotientLift f hf)
      (Quotient.mk (_root_.AddAction.orbitRel G M) x) ↔
      ContMDiffAt I' IN m f x := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  rw [← (((isSubmersion_quotientMk (I := I) (G := G) (I' := I') (M := M)).isSubmersionAt
    x).contMDiffAt_comp_iff hm), TauCeti.AddAction.orbitRelQuotientLift_comp_mk]

/-- Smooth descent (`m ≤ ∞`) for a `G`-invariant map out of a free proper smooth additive Lie group
action. -/
theorem contMDiff_orbitRelQuotientLift_iff (hm : m ≤ ∞) {f : M → N}
    {hf : ∀ (g : G) (x : M), f (g +ᵥ x) = f x} :
    letI := orbitRelQuotientChartedSpace I G I' M
    ContMDiff 𝓘(ℝ, QuotientModelSpace E E') IN m
      (TauCeti.AddAction.orbitRelQuotientLift f hf) ↔
      ContMDiff I' IN m f := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  rw [← ((isSubmersion_quotientMk (I := I) (G := G) (I' := I') (M := M)).contMDiff_comp_iff
    Quotient.mk_surjective hm), TauCeti.AddAction.orbitRelQuotientLift_comp_mk]

/-- Universal property of the additive quotient manifold (`m ≤ ∞`). -/
theorem existsUnique_contMDiff_comp_quotientMk_eq (hm : m ≤ ∞) {f : M → N}
    (hf_diff : ContMDiff I' IN m f) (hf_inv : ∀ (g : G) (x : M), f (g +ᵥ x) = f x) :
    letI := orbitRelQuotientChartedSpace I G I' M
    ∃! f' : _root_.AddAction.orbitRel.Quotient G M → N,
      ContMDiff 𝓘(ℝ, QuotientModelSpace E E') IN m f' ∧
        f' ∘ Quotient.mk (_root_.AddAction.orbitRel G M) = f := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  refine (isSubmersion_quotientMk (I := I) (G := G) (I' := I')
    (M := M)).existsUnique_contMDiff_comp_eq Quotient.mk_surjective hm hf_diff ?_
  rintro x y hxy
  obtain ⟨g, rfl⟩ := _root_.AddAction.orbitRel_apply.1 (Quotient.exact hxy)
  exact hf_inv g y

/-- For a free proper smooth additive Lie group action of `G` on `M` and `m ≤ ∞`, a `C^m` additive
action of `L` on `M` commuting with that of `G` induces a `C^m` additive action
`l +ᵥ [x] = [l +ᵥ x]` on `M ⧸ G`, for any charted parameter space `L`. -/
theorem contMDiffVAdd_orbitRelQuotient (hm : m ≤ ∞) {EL HL L : Type*} [NormedAddCommGroup EL]
    [NormedSpace ℝ EL] [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
    [TopologicalSpace L] [ChartedSpace HL L] [VAdd L M]
    [VAddCommClass L G M] [ContMDiffVAdd IL I' m L M] :
    letI := orbitRelQuotientChartedSpace I G I' M
    ContMDiffVAdd IL 𝓘(ℝ, QuotientModelSpace E E') m L
      (_root_.AddAction.orbitRel.Quotient G M) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  refine ⟨fun ⟨l, q⟩ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  obtain ⟨U, hU, hx, s, -, hs, hsec⟩ :=
    exists_contMDiffOn_section_quotientMk (I := I) (G := G) (I' := I') x
  have hls : ContMDiffAt (IL.prod 𝓘(ℝ, QuotientModelSpace E E')) (IL.prod I') m
      (Prod.map id s) (l, Quotient.mk (_root_.AddAction.orbitRel G M) x) :=
    contMDiffAt_id.prodMap ((hs.of_le hm).contMDiffAt (hU.mem_nhds hx))
  refine (((contMDiff_quotientMk (I := I) (G := G) (I' := I')).of_le hm).contMDiffAt.comp _
    (ContMDiffVAdd.contMDiff_vadd.contMDiffAt.comp _ hls)).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto (l, Quotient.mk _ x)) (hU.mem_nhds hx)] with z hz
  exact congrArg (fun q ↦ z.1 +ᵥ q) (hsec z.2 hz).symm

/-- For a free proper smooth additive Lie group action of `G` on `M` and `m ≤ ∞`, an additive
action of `L` on `M` by `C^m` maps commuting with that of `G` induces an additive action
`l +ᵥ [x] = [l +ᵥ x]` on `M ⧸ G` by `C^m` maps. No topology on `L` is needed. -/
theorem contMDiffConstVAdd_orbitRelQuotient (hm : m ≤ ∞) {L : Type*} [VAdd L M]
    [VAddCommClass L G M] [ContMDiffConstVAdd I' m L M] :
    letI := orbitRelQuotientChartedSpace I G I' M
    ContMDiffConstVAdd 𝓘(ℝ, QuotientModelSpace E E') m L
      (_root_.AddAction.orbitRel.Quotient G M) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  have hπ := isSubmersion_quotientMk (I := I) (G := G) (I' := I') (M := M)
  refine ⟨fun l ↦ (hπ.contMDiff_comp_iff Quotient.mk_surjective hm).1 ?_⟩
  rw [_root_.AddAction.orbitRel.Quotient.vadd_comp_mk]
  exact (hπ.contMDiff.of_le hm).comp (contMDiff_const_vadd l)

section Equivariant

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace H₂ G₂] [AddGroup G₂] [LieAddGroup I₂ ∞ G₂]
  {E₂' : Type*} [NormedAddCommGroup E₂'] [NormedSpace ℝ E₂'] [FiniteDimensional ℝ E₂']
  {H₂' : Type*} [TopologicalSpace H₂'] {I₂' : ModelWithCorners ℝ E₂' H₂'} [I₂'.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂' M₂] [IsManifold I₂' ∞ M₂] [AddAction G₂ M₂]
  [ContMDiffVAdd I₂ I₂' ∞ G₂ M₂] [ProperVAdd G₂ M₂] [IsCancelVAdd G₂ M₂]

/-- **Smoothness of equivariant maps on additive orbit spaces.** For `m ≤ ∞`, a `C^m` equivariant
map `φ : AddActionHom σ M M₂` between two free proper smooth additive Lie group actions descends to
a `C^m` map of additive orbit spaces. -/
theorem contMDiff_orbitRelQuotientMap (hm : m ≤ ∞) {σ : G → G₂} {φ : AddActionHom σ M M₂}
    (hφ : ContMDiff I' I₂' m φ) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    ContMDiff 𝓘(ℝ, QuotientModelSpace E E') 𝓘(ℝ, QuotientModelSpace E₂ E₂') m
      (AddActionHom.orbitRelQuotientMap φ) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  rw [← (isSubmersion_quotientMk (I := I) (G := G) (I' := I') (M := M)).contMDiff_comp_iff
    Quotient.mk_surjective hm, AddActionHom.orbitRelQuotientMap_comp_mk]
  exact ((contMDiff_quotientMk (I := I₂) (G := G₂) (I' := I₂') (M := M₂)).of_le hm).comp hφ

/-- **Submersions on additive orbit spaces.** For `1 ≤ m ≤ ∞`, a `C^m` submersion
`φ : AddActionHom σ M M₂` between two free proper smooth additive Lie group actions descends to a
`C^m` submersion of additive orbit spaces. -/
theorem isSubmersion_orbitRelQuotientMap (hm : m ≤ ∞) (hm₁ : 1 ≤ m) {σ : G → G₂}
    {φ : AddActionHom σ M M₂} (hφ : IsSubmersion I' I₂' m φ) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    IsSubmersion 𝓘(ℝ, QuotientModelSpace E E') 𝓘(ℝ, QuotientModelSpace E₂ E₂') m
      (AddActionHom.orbitRelQuotientMap φ) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  have : IsManifold I' m M := .of_le hm
  have : IsManifold 𝓘(ℝ, QuotientModelSpace E E') m (_root_.AddAction.orbitRel.Quotient G M) :=
    .of_le hm
  have : IsManifold 𝓘(ℝ, QuotientModelSpace E₂ E₂') m
      (_root_.AddAction.orbitRel.Quotient G₂ M₂) := .of_le hm
  have hq := (isSubmersion_quotientMk (I := I₂) (G := G₂) (I' := I₂') (M := M₂)).of_le hm
  refine IsSubmersion.of_comp ?_ ((contMDiff_quotientMk (I := I) (G := G)).of_le hm)
    Quotient.mk_surjective (contMDiff_orbitRelQuotientMap hm hφ.contMDiff) hm₁
  rw [AddActionHom.orbitRelQuotientMap_comp_mk]
  exact hq.comp hφ hm₁

variable (I I₂) in
/-- **An equivariant `C^m` diffeomorphism induces a `C^m` diffeomorphism of additive orbit
manifolds.** For `m ≤ ∞`, if `e : M ≃ₘ^m⟮I', I₂'⟯ M₂` intertwines two free proper smooth additive
Lie group actions along an additive group isomorphism `φ : G ≃+ G₂`, then
`TauCeti.AddAction.orbitRelQuotientCongr φ e.toEquiv he` is a `C^m` diffeomorphism of additive
orbit spaces. No smoothness assumption on `φ` is needed. -/
def orbitRelQuotientDiffeomorph (hm : m ≤ ∞) (φ : G ≃+ G₂) (e : M ≃ₘ^m⟮I', I₂'⟯ M₂)
    (he : ∀ (g : G) (x : M), e (g +ᵥ x) = φ g +ᵥ e x) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    _root_.AddAction.orbitRel.Quotient G M ≃ₘ^m⟮𝓘(ℝ, QuotientModelSpace E E'),
      𝓘(ℝ, QuotientModelSpace E₂ E₂')⟯ _root_.AddAction.orbitRel.Quotient G₂ M₂ :=
  letI := orbitRelQuotientChartedSpace I G I' M
  letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  { toEquiv := TauCeti.AddAction.orbitRelQuotientCongr φ e.toEquiv he
    contMDiff_toFun := by
      let ψ : AddActionHom φ M M₂ := ⟨e, he⟩
      refine (contMDiff_orbitRelQuotientMap (I := I) (I₂ := I₂) (φ := ψ) hm
        e.contMDiff).congr fun q ↦ Quotient.inductionOn q fun x ↦ ?_
      rw [AddActionHom.orbitRelQuotientMap_mk]
      exact TauCeti.AddAction.orbitRelQuotientCongr_mk φ e.toEquiv he x
    contMDiff_invFun := by
      let ψ : AddActionHom φ.symm M₂ M := ⟨e.symm, fun g y ↦ e.injective (by simp [he])⟩
      refine (contMDiff_orbitRelQuotientMap (I := I₂) (I₂ := I) (φ := ψ) hm
        e.symm.contMDiff).congr fun q ↦ Quotient.inductionOn q fun y ↦ ?_
      rw [AddActionHom.orbitRelQuotientMap_mk]
      exact TauCeti.AddAction.orbitRelQuotientCongr_symm_mk φ e.toEquiv he y }

variable (I I₂) in
/-- The underlying equivalence of `orbitRelQuotientDiffeomorph` is
`TauCeti.AddAction.orbitRelQuotientCongr`. -/
@[simp]
theorem orbitRelQuotientDiffeomorph_toEquiv (hm : m ≤ ∞) (φ : G ≃+ G₂)
    (e : M ≃ₘ^m⟮I', I₂'⟯ M₂) (he : ∀ (g : G) (x : M), e (g +ᵥ x) = φ g +ᵥ e x) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    (orbitRelQuotientDiffeomorph I I₂ hm φ e he).toEquiv =
      TauCeti.AddAction.orbitRelQuotientCongr φ e.toEquiv he :=
  (rfl)

variable (I I₂) in
/-- `orbitRelQuotientDiffeomorph` sends `[x]` to `[e x]`. -/
@[simp]
theorem orbitRelQuotientDiffeomorph_mk (hm : m ≤ ∞) (φ : G ≃+ G₂)
    (e : M ≃ₘ^m⟮I', I₂'⟯ M₂) (he : ∀ (g : G) (x : M), e (g +ᵥ x) = φ g +ᵥ e x) (x : M) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    orbitRelQuotientDiffeomorph I I₂ hm φ e he
      (Quotient.mk (_root_.AddAction.orbitRel G M) x) =
      Quotient.mk (_root_.AddAction.orbitRel G₂ M₂) (e x) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  exact TauCeti.AddAction.orbitRelQuotientCongr_mk φ e.toEquiv he x

variable (I I₂) in
/-- The diffeomorphism of orbit spaces induced by an equivariant diffeomorphism `e` is the map of
orbit spaces induced by `e` as an equivariant map. -/
theorem coe_orbitRelQuotientDiffeomorph (hm : m ≤ ∞) (φ : G ≃+ G₂)
    (e : M ≃ₘ^m⟮I', I₂'⟯ M₂) (he : ∀ (g : G) (x : M), e (g +ᵥ x) = φ g +ᵥ e x) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    ⇑(orbitRelQuotientDiffeomorph I I₂ hm φ e he) =
      AddActionHom.orbitRelQuotientMap (⟨e, he⟩ : AddActionHom φ M M₂) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    rw [AddActionHom.orbitRelQuotientMap_mk]
    exact orbitRelQuotientDiffeomorph_mk I I₂ hm φ e he x

variable (I I₂) in
/-- The inverse of `orbitRelQuotientDiffeomorph` sends `[y]` to `[e.symm y]`. -/
@[simp]
theorem orbitRelQuotientDiffeomorph_symm_mk (hm : m ≤ ∞) (φ : G ≃+ G₂)
    (e : M ≃ₘ^m⟮I', I₂'⟯ M₂) (he : ∀ (g : G) (x : M), e (g +ᵥ x) = φ g +ᵥ e x) (y : M₂) :
    letI := orbitRelQuotientChartedSpace I G I' M
    letI := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
    (orbitRelQuotientDiffeomorph I I₂ hm φ e he).symm
      (Quotient.mk (_root_.AddAction.orbitRel G₂ M₂) y) =
      Quotient.mk (_root_.AddAction.orbitRel G M) (e.symm y) := by
  let _ := orbitRelQuotientChartedSpace I G I' M
  let _ := orbitRelQuotientChartedSpace I₂ G₂ I₂' M₂
  exact TauCeti.AddAction.orbitRelQuotientCongr_symm_mk φ e.toEquiv he y

end Equivariant

end ProperVAdd
