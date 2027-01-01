/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Poisson.Chart
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.SingularPoisson.Germ
import TauCeti.GroupTheory.GroupAction.Orbit.Invariant
import TauCeti.Order.Filter.Germ
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# The local charts of a singular reduced space are isomorphisms of Poisson algebras

Let a Lie group `G` act smoothly and properly on a symplectic manifold `(M, σ)` by
symplectomorphisms, with coadjoint-equivariant momentum map `μ`, and let `O` be a coadjoint orbit
which is embedded in `𝔤*`: a value fixed by the coadjoint action, or a locally closed orbit of a
σ-compact group. Let `p ∈ μ⁻¹(O)` have stabilizer `K`, with symplectic slice `(V, ω_V)` and
quadratic momentum map `μ_V` of the linear action of `K` on `V`. Near the orbit of `p`, the singular
reduced space `X = μ⁻¹(O) / G` has a chart `χ` with values in the reduced space `X_V = μ_V⁻¹(0) / K`
of the slice.

This file proves that `χ` is an isomorphism of Poisson algebras: at every orbit `q` in its source,
composition with `χ` is an isomorphism from the algebra of germs at `χ(q)` of smooth functions on
`X_V` onto the algebra of germs at `q` of smooth functions on `X`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.reducedSmoothGerms`), and it is a Poisson
homomorphism from the bracket of `ω_V` to the bracket of `σ`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.reducedSmoothGermsPoissonBracket`).
This is the local isomorphism of Poisson algebras in the proof of Bates–Lerman, Theorem 15.

The theorem takes the data of the Marle–Guillemin–Sternberg local model at `p` as hypotheses. They
always exist, and
`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Poisson.Chart.Global` gives the charts
in terms of the action alone.

## Main results

* `exists_openPartialHomeomorph_forall_exists_algEquiv_reducedSmoothGerms`, in the namespace
  `TauCeti.CotangentBundle`: the chart at `G · p` and the isomorphisms of Poisson algebras of germs
  which it induces.

## References

* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, Theorem 15 and its proof; pp. 14–15 of arXiv dg-ga/9407003v1.
* R. Sjamaar and E. Lerman, *Stratified symplectic spaces and reduction*, Ann. of Math. (2) 134
  (1991), 375–422.
-/

public section

noncomputable section

open Filter Function MulAction Set Topology
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Charts of reduced spaces induced by a slice map -/

section SliceChart

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  [ContMDiffSMul I IM ∞ G M] {σ : SmoothTwoForm IM M}
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {c : Module.Dual ℝ (GroupLieAlgebra I G)}
  {EL HL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
  [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL}
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [Group L] [LieGroup IL ∞ L]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [MulAction L N]
  [ContMDiffSMul IL IN ∞ L N] {τ : SmoothTwoForm IN N}
  {μN : N → Module.Dual ℝ (GroupLieAlgebra IL L)} {d : Module.Dual ℝ (GroupLieAlgebra IL L)}

/-- A chart `χ` between the reduced spaces of a Hamiltonian `G`-space `M` and a Hamiltonian
`L`-space `N` is induced by a slice map `ψ`, defined on an invariant open subset `S` of `N` and with
values in an invariant open subset `U` of `M`, restriction along which matches invariant smooth
functions and their brackets. -/
private structure IsInducedBySliceMap {h : σ.IsEquivariantMomentMap μ}
    {hN : τ.IsEquivariantMomentMap μN}
    (χ : OpenPartialHomeomorph (orbitRel.Quotient G (h.orbitPreimageSubMulAction c))
      (orbitRel.Quotient L (hN.orbitPreimageSubMulAction d)))
    (U : Set M) (S : Set N) (ψ : N → M) : Prop where
  isOpen_U : IsOpen U
  smul_mem_U (g : G) (x : M) : x ∈ U → g • x ∈ U
  isOpen_S : IsOpen S
  smul_mem_S (k : L) (v : N) : v ∈ S → k • v ∈ S
  contMDiffOn : ContMDiffOn IN IM ∞ ψ S
  mapsTo : MapsTo ψ S U
  /-- The slice map takes orbits into orbits. -/
  exists_smul_eq (k : L) (v : N) : v ∈ S → ∃ g : G, ψ (k • v) = g • ψ v
  mem_source_iff (x : h.orbitPreimageSubMulAction c) : Quotient.mk _ x ∈ χ.source ↔ (x : M) ∈ U
  /-- The slice map takes the level of `N` to the level of `M` and induces the inverse of `χ`. -/
  exists_apply_mk_eq (v : hN.orbitPreimageSubMulAction d) : (v : N) ∈ S →
    ∃ hv : ψ v ∈ h.orbitPreimageSubMulAction c, χ (Quotient.mk _ ⟨ψ v, hv⟩) = Quotient.mk _ v
  /-- The slice map meets every orbit in the source of `χ`. -/
  exists_mk_eq (q : orbitRel.Quotient G (h.orbitPreimageSubMulAction c)) : q ∈ χ.source →
    ∃ v : hN.orbitPreimageSubMulAction d, (v : N) ∈ S ∧
      ∃ hv : ψ v ∈ h.orbitPreimageSubMulAction c, Quotient.mk _ ⟨ψ v, hv⟩ = q
  /-- Restriction along the slice map is onto. -/
  exists_eqOn (f₀ : N → ℝ) : ContMDiffOn IN 𝓘(ℝ) ∞ f₀ S → (∀ k : L, ∀ v ∈ S, f₀ (k • v) = f₀ v) →
    ∃ f : M → ℝ, (∀ (g : G) x, f (g • x) = f x) ∧ ContMDiffOn IM 𝓘(ℝ) ∞ f U ∧ EqOn (f ∘ ψ) f₀ S
  /-- Restriction along the slice map preserves brackets on the level. -/
  poissonBracket_eq (f₁ f₂ : M → ℝ) : ContMDiff IM 𝓘(ℝ) ∞ f₁ → ContMDiff IM 𝓘(ℝ) ∞ f₂ →
    (∀ (g : G) x, f₁ (g • x) = f₁ x) → (∀ (g : G) x, f₂ (g • x) = f₂ x) →
    ∀ v : hN.orbitPreimageSubMulAction d, (v : N) ∈ S →
      σ.poissonBracket f₁ f₂ (ψ v) = τ.poissonBracket (f₁ ∘ ψ) (f₂ ∘ ψ) v

namespace IsInducedBySliceMap

variable {h : σ.IsEquivariantMomentMap μ} {hN : τ.IsEquivariantMomentMap μN}
  {χ : OpenPartialHomeomorph (orbitRel.Quotient G (h.orbitPreimageSubMulAction c))
    (orbitRel.Quotient L (hN.orbitPreimageSubMulAction d))}
  {U : Set M} {S : Set N} {ψ : N → M}
  {q : orbitRel.Quotient G (h.orbitPreimageSubMulAction c)}

/-- The restriction along the slice map of an invariant function is invariant. -/
private theorem comp_smul (hS : IsInducedBySliceMap χ U S ψ) {f : M → ℝ}
    (hfG : ∀ (g : G) x, f (g • x) = f x) (k : L) (v : N) (hv : v ∈ S) :
    (f ∘ ψ) (k • v) = (f ∘ ψ) v := by
  obtain ⟨g, hg⟩ := hS.exists_smul_eq k v hv
  rw [comp_apply, comp_apply, hg, hfG]

/-- The inverse of `χ` sends the orbit of `v` to the orbit of `ψ v`. -/
private theorem symm_mk (hS : IsInducedBySliceMap χ U S ψ)
    {v : hN.orbitPreimageSubMulAction d} (hv : (v : N) ∈ S)
    (hψv : ψ v ∈ h.orbitPreimageSubMulAction c) :
    χ.symm (Quotient.mk _ v) = Quotient.mk _ ⟨ψ v, hψv⟩ := by
  obtain ⟨_, hχv⟩ := hS.exists_apply_mk_eq v hv
  rw [← hχv]
  exact χ.left_inv ((hS.mem_source_iff _).2 (hS.mapsTo hv))

/-- Smooth functions on the reduced space of `N` pull back along `χ` to smooth germs. -/
private theorem coe_comp_mem (hS : IsInducedBySliceMap χ U S ψ) [ProperSMul G M]
    {F : orbitRel.Quotient L (hN.orbitPreimageSubMulAction d) → ℝ}
    (hF : F ∈ hN.reducedSmoothFunctions d) (hq : q ∈ χ.source) :
    ((F ∘ χ : _ → ℝ) : Germ (𝓝 q) ℝ) ∈ h.reducedSmoothGerms c q := by
  obtain ⟨f₀, hf₀, hf₀L, hF⟩ := hN.mem_reducedSmoothFunctions_iff.1 hF
  obtain ⟨f, hfG, hf, hff₀⟩ := hS.exists_eqOn f₀ hf₀.contMDiffOn fun k v _ ↦ hf₀L k v
  induction q using Quotient.inductionOn with | h x =>
  refine (h.coe_mem_reducedSmoothGerms_iff_exists_contMDiffOn x).2 ⟨U, f, hS.isOpen_U,
    hS.smul_mem_U, (hS.mem_source_iff x).1 hq, hf, fun g y _ ↦ hfG g y, fun y hy ↦ ?_⟩
  -- The orbit of `y ∈ U` contains some `ψ v`, where `f` takes the value `f₀ v`.
  obtain ⟨v, hv, hψv, hvy⟩ := hS.exists_mk_eq _ ((hS.mem_source_iff y).2 hy)
  obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hvy))
  have hfy : f y = f₀ v := by
    rw [← hff₀ hv, comp_apply, ← hfG g y]
    exact congrArg f (congrArg Subtype.val hg)
  obtain ⟨_, hχv⟩ := hS.exists_apply_mk_eq v hv
  rw [comp_apply, ← hvy, hχv, hF, hfy]

/-- Smooth functions on the reduced space of `M` pull back along `χ⁻¹` to smooth germs. -/
private theorem coe_comp_symm_mem (hS : IsInducedBySliceMap χ U S ψ) [ProperSMul L N]
    {F : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF : F ∈ h.reducedSmoothFunctions c) (hq : q ∈ χ.source) :
    ((F ∘ χ.symm : _ → ℝ) : Germ (𝓝 (χ q)) ℝ) ∈ hN.reducedSmoothGerms d (χ q) := by
  obtain ⟨f, hf, hfG, hF⟩ := h.mem_reducedSmoothFunctions_iff.1 hF
  obtain ⟨v, hv, hψv, rfl⟩ := hS.exists_mk_eq q hq
  obtain ⟨_, hχv⟩ := hS.exists_apply_mk_eq v hv
  rw [hχv]
  refine (hN.coe_mem_reducedSmoothGerms_iff_exists_contMDiffOn v).2 ⟨S, f ∘ ψ, hS.isOpen_S,
    hS.smul_mem_S, hv, hf.comp_contMDiffOn hS.contMDiffOn, hS.comp_smul hfG, fun u hu ↦ ?_⟩
  obtain ⟨hψu, -⟩ := hS.exists_apply_mk_eq u hu
  rw [comp_apply, hS.symm_mk hu hψu, hF, comp_apply]

/-- The reduced brackets correspond under `χ`. -/
private theorem reducedPoissonBracket_eventuallyEq (hS : IsInducedBySliceMap χ U S ψ)
    [ProperSMul L N] [BoundarylessManifold IM M] [BoundarylessManifold IN N]
    (hσ : σ.IsNondegenerate)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hτ : τ.IsNondegenerate)
    (hτL : ∀ k : L, SmoothForm.mpullback (fun v : N ↦ k • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IL) k) τ = τ)
    {F₁ F₂ : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ}
    (hF₁ : F₁ ∈ h.reducedSmoothFunctions c) (hF₂ : F₂ ∈ h.reducedSmoothFunctions c)
    {F₁' F₂' : orbitRel.Quotient L (hN.orbitPreimageSubMulAction d) → ℝ}
    (hF₁' : F₁' ∈ hN.reducedSmoothFunctions d) (hF₂' : F₂' ∈ hN.reducedSmoothFunctions d)
    (hq : q ∈ χ.source) (h₁ : F₁ =ᶠ[𝓝 q] F₁' ∘ χ) (h₂ : F₂ =ᶠ[𝓝 q] F₂' ∘ χ) :
    h.reducedPoissonBracket c F₁ F₂ =ᶠ[𝓝 q] hN.reducedPoissonBracket d F₁' F₂' ∘ χ := by
  filter_upwards [χ.open_source.mem_nhds hq, h₁.eventually_nhds, h₂.eventually_nhds]
    with q' hq' h₁' h₂'
  obtain ⟨v, hv, hψv, rfl⟩ := hS.exists_mk_eq q' hq'
  obtain ⟨_, hχv⟩ := hS.exists_apply_mk_eq v hv
  obtain ⟨f₁, hf₁, hf₁G, hFf₁⟩ := h.mem_reducedSmoothFunctions_iff.1 hF₁
  obtain ⟨f₂, hf₂, hf₂G, hFf₂⟩ := h.mem_reducedSmoothFunctions_iff.1 hF₂
  -- Near `v`, the function `F' [u]` is `F [ψ u] = f (ψ u)`, so `f ∘ ψ` is a local lift of `F'`.
  have hlift {F : orbitRel.Quotient G (h.orbitPreimageSubMulAction c) → ℝ} {f : M → ℝ}
      (hFf : ∀ x : h.orbitPreimageSubMulAction c, F (Quotient.mk _ x) = f x)
      {F' : orbitRel.Quotient L (hN.orbitPreimageSubMulAction d) → ℝ}
      (hFF' : F =ᶠ[𝓝 (Quotient.mk _ ⟨ψ v, hψv⟩)] F' ∘ χ) :
      ∀ᶠ u : hN.orbitPreimageSubMulAction d in 𝓝 v, F' (Quotient.mk _ u) = (f ∘ ψ) u := by
    have hχ : ∀ᶠ r in 𝓝 (Quotient.mk _ v), F (χ.symm r) = F' r := by
      rw [← hχv]
      exact ((χ.eventually_nhds (fun r ↦ F (χ.symm r) = F' r) hq').2 <| by
        filter_upwards [hFF', χ.open_source.mem_nhds hq'] with r hr hrs
        rw [χ.left_inv hrs, hr, comp_apply])
    filter_upwards [continuous_quotient_mk'.continuousAt.eventually hχ,
      continuous_subtypeVal.continuousAt.eventually (hS.isOpen_S.mem_nhds hv)] with u hu huS
    obtain ⟨hψu, -⟩ := hS.exists_apply_mk_eq u huS
    exact hu.symm.trans ((congrArg F (hS.symm_mk huS hψu)).trans (hFf _))
  rw [comp_apply, hχv, h.reducedPoissonBracket_mk hσ hσG hf₁ hf₁G hFf₁ hf₂ hf₂G hFf₂,
    hN.reducedPoissonBracket_mk_of_contMDiffOn hτ hτL hF₁' hF₂' hS.isOpen_S hS.smul_mem_S
      (hf₁.comp_contMDiffOn hS.contMDiffOn) (hS.comp_smul hf₁G)
      (hf₂.comp_contMDiffOn hS.contMDiffOn) (hS.comp_smul hf₂G) v hv
      (hlift hFf₁ h₁') (hlift hFf₂ h₂')]
  exact hS.poissonBracket_eq f₁ f₂ hf₁ hf₂ hf₁G hf₂G v hv

/-- Composition with `χ`, as a homomorphism of algebras of germs of smooth functions. -/
private def germPullback (hS : IsInducedBySliceMap χ U S ψ) [ProperSMul G M] (hq : q ∈ χ.source) :
    hN.reducedSmoothGerms d (χ q) →ₐ[ℝ] h.reducedSmoothGerms c q :=
  ((Germ.compTendsto'AlgHom (R := ℝ) (A := ℝ) (χ : Germ (𝓝 q) _)
    (Germ.coe_tendsto.2 (χ.continuousAt hq).tendsto)).comp
      (hN.reducedSmoothGerms d (χ q)).val).codRestrict _ fun φ ↦ by
    obtain ⟨F, hF, hFφ⟩ := hN.mem_reducedSmoothGerms_iff.1 φ.property
    rw [AlgHom.comp_apply, Subalgebra.val_apply, ← hFφ, Germ.compTendsto'AlgHom_apply,
      Germ.compTendsto'_coe _ (χ.continuousAt hq).tendsto, Germ.coe_compTendsto]
    exact hS.coe_comp_mem hF hq

private theorem coe_germPullback (hS : IsInducedBySliceMap χ U S ψ) [ProperSMul G M]
    (hq : q ∈ χ.source) (φ : hN.reducedSmoothGerms d (χ q)) :
    (hS.germPullback hq φ : Germ (𝓝 q) ℝ) =
      (φ : Germ (𝓝 (χ q)) ℝ).compTendsto χ (χ.continuousAt hq).tendsto := by
  rw [germPullback, AlgHom.coe_codRestrict, AlgHom.comp_apply, Subalgebra.val_apply,
    Germ.compTendsto'AlgHom_apply]
  exact Germ.compTendsto'_coe _ _

private theorem coe_germPullback_toReducedSmoothGerms (hS : IsInducedBySliceMap χ U S ψ)
    [ProperSMul G M] (hq : q ∈ χ.source) (F : hN.reducedSmoothFunctions d) :
    (hS.germPullback hq (hN.toReducedSmoothGerms d (χ q) F) : Germ (𝓝 q) ℝ) =
      (((F : _ → ℝ) ∘ χ : _ → ℝ) : Germ (𝓝 q) ℝ) := by
  rw [coe_germPullback, SmoothTwoForm.IsEquivariantMomentMap.coe_toReducedSmoothGerms]
  exact Germ.coe_compTendsto _ _

private theorem bijective_germPullback (hS : IsInducedBySliceMap χ U S ψ) [ProperSMul G M]
    [ProperSMul L N] (hq : q ∈ χ.source) : Bijective (hS.germPullback hq) := by
  refine ⟨fun φ₁ φ₂ hφ ↦ ?_, fun φ ↦ ?_⟩
  · obtain ⟨F₁, rfl⟩ := hN.toReducedSmoothGerms_surjective d _ φ₁
    obtain ⟨F₂, rfl⟩ := hN.toReducedSmoothGerms_surjective d _ φ₂
    have hφ' := congrArg Subtype.val hφ
    rw [coe_germPullback_toReducedSmoothGerms, coe_germPullback_toReducedSmoothGerms,
      Germ.coe_eq] at hφ'
    refine hN.toReducedSmoothGerms_eq_iff.2 ?_
    rw [EventuallyEq, ← χ.map_nhds_eq hq]
    exact hφ'
  · obtain ⟨F, rfl⟩ := h.toReducedSmoothGerms_surjective c q φ
    refine ⟨⟨((F : _ → ℝ) ∘ χ.symm : _ → ℝ), hS.coe_comp_symm_mem F.property hq⟩,
      Subtype.ext ?_⟩
    rw [coe_germPullback, SmoothTwoForm.IsEquivariantMomentMap.coe_toReducedSmoothGerms]
    refine (Germ.coe_compTendsto _ _).trans (Germ.coe_eq.2 ?_)
    filter_upwards [χ.open_source.mem_nhds hq] with r hr
    simp only [comp_apply, χ.left_inv hr]

/-- **A chart induced by a slice map is an isomorphism of Poisson algebras of germs.** -/
private theorem exists_algEquiv (hS : IsInducedBySliceMap χ U S ψ) [ProperSMul G M]
    [ProperSMul L N] [BoundarylessManifold IM M] [BoundarylessManifold IN N]
    (hσ : σ.IsSymplectic)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hτ : τ.IsSymplectic)
    (hτL : ∀ k : L, SmoothForm.mpullback (fun v : N ↦ k • v)
      (ContMDiffSMul.contMDiff_const_smul (I := IL) k) τ = τ) (hq : q ∈ χ.source) :
    ∃ e : hN.reducedSmoothGerms d (χ q) ≃ₐ[ℝ] h.reducedSmoothGerms c q,
      (∀ φ, (e φ : Germ (𝓝 q) ℝ) =
        (φ : Germ (𝓝 (χ q)) ℝ).compTendsto χ (χ.continuousAt hq).tendsto) ∧
      PoissonBracket.IsPoissonHom (hN.reducedSmoothGermsPoissonBracket d (χ q) hτ hτL)
        (h.reducedSmoothGermsPoissonBracket c q hσ hσG) (e : _ →ₐ[ℝ] _) := by
  refine ⟨AlgEquiv.ofBijective _ (hS.bijective_germPullback hq), fun φ ↦ ?_,
    PoissonBracket.isPoissonHom_iff.2 fun φ₁ φ₂ ↦ ?_⟩
  · rw [AlgEquiv.coe_ofBijective, coe_germPullback]
  · obtain ⟨F₁', rfl⟩ := hN.toReducedSmoothGerms_surjective d _ φ₁
    obtain ⟨F₂', rfl⟩ := hN.toReducedSmoothGerms_surjective d _ φ₂
    obtain ⟨F₁, hF₁⟩ := h.toReducedSmoothGerms_surjective c q
      (hS.germPullback hq (hN.toReducedSmoothGerms d _ F₁'))
    obtain ⟨F₂, hF₂⟩ := h.toReducedSmoothGerms_surjective c q
      (hS.germPullback hq (hN.toReducedSmoothGerms d _ F₂'))
    have hlift {F : h.reducedSmoothFunctions c} {F' : hN.reducedSmoothFunctions d}
        (hF : h.toReducedSmoothGerms c q F =
          hS.germPullback hq (hN.toReducedSmoothGerms d _ F')) :
        (F : _ → ℝ) =ᶠ[𝓝 q] (F' : _ → ℝ) ∘ χ :=
      Germ.coe_eq.1 ((h.coe_toReducedSmoothGerms F).symm.trans
        ((congrArg Subtype.val hF).trans (hS.coe_germPullback_toReducedSmoothGerms hq F')))
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_ofBijective, ← hF₁, ← hF₂,
      hN.reducedSmoothGermsPoissonBracket_toReducedSmoothGerms,
      h.reducedSmoothGermsPoissonBracket_toReducedSmoothGerms]
    refine Subtype.ext ?_
    rw [coe_germPullback_toReducedSmoothGerms,
      SmoothTwoForm.IsEquivariantMomentMap.coe_toReducedSmoothGerms, Germ.coe_eq,
      SmoothTwoForm.IsEquivariantMomentMap.coe_reducedSmoothFunctionsPoissonBracket_apply,
      SmoothTwoForm.IsEquivariantMomentMap.coe_reducedSmoothFunctionsPoissonBracket_apply]
    exact (hS.reducedPoissonBracket_eventuallyEq hσ.isNondegenerate hσG hτ.isNondegenerate hτL
      F₁.property F₂.property F₁'.property F₂'.property hq (hlift hF₁) (hlift hF₂)).symm

end IsInducedBySliceMap

end SliceChart

/-! ### The charts at an orbit -/

section Chart

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G} [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {𝔪 : Type*} [NormedAddCommGroup 𝔪] [NormedSpace ℝ 𝔪] [FiniteDimensional ℝ 𝔪]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction K V] [SMulCommClass K ℝ V] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K V]
  [DistribMulAction K (StrongDual ℝ 𝔪)]
  [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, StrongDual ℝ 𝔪 × V) ∞ K (StrongDual ℝ 𝔪 × V)]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [MulAction G M]
  [ContMDiffSMul I IM ∞ G M] [ProperSMul G M]
  {σ : SmoothTwoForm IM M}
  {ωV : SymplecticForm V} {ν : E →L[ℝ] ℝ} {P : E →L[ℝ] 𝔪}
  {R : E →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}
  (hf : ContMDiff 𝓘(ℝ, StrongDual ℝ 𝔪 × V) 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (localModelMap ωV ν P R))
  (hfK : ∀ (k : K) (z : StrongDual ℝ 𝔪 × V), localModelMap ωV ν P R (k • z) =
    localModelMap ωV ν P R z ∘L Lie.adjointContinuousLinearMap (I := I) (k : G)⁻¹)
  (hσK : ∀ k : K, SmoothForm.mpullback (fun z : StrongDual ℝ 𝔪 × V ↦ k • z)
    (ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, F)) k) (localModelForm 𝔪 ωV) =
      localModelForm 𝔪 ωV)
  (hμ : (localModelForm 𝔪 ωV).IsMomentMap
    (InfinitesimalAction.fundamental 𝓘(ℝ, F) K 𝓘(ℝ, StrongDual ℝ 𝔪 × V) (StrongDual ℝ 𝔪 × V))
    fun z ↦ (localModelMap ωV ν P R z : E →ₗ[ℝ] ℝ) ∘ₗ
      (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
  {𝔮 : Submodule ℝ (GroupLieAlgebra I G)} {j : 𝔪 →ₗ[ℝ] GroupLieAlgebra I G} {p : M}

include hf hfK hμ in
/-- **The local charts of a singular reduced space are isomorphisms of Poisson algebras**
(Bates–Lerman, Theorem 15). Under the hypotheses of the Marle–Guillemin–Sternberg normal form at `p`
(`TauCeti.CotangentBundle.exists_partialDiffeomorph_balancedProductInducedMomentMap_eq`), let `σ`
be symplectic, let `p ∈ μ⁻¹(O)` for the coadjoint orbit `O` of `c`, and let the orbit map
`[g] ↦ Ad*_g ν` of the momentum value `ν = μ(p)`, read in a basis `b` of `𝔤`, be a topological
embedding: for instance `ν` is fixed by the coadjoint action, or `O` is locally closed and `G` is
σ-compact. Then there is a homeomorphism `χ` from an open neighbourhood of the orbit of `p` in the
reduced space `X = μ⁻¹(O) / G` onto an open subset of the reduced space `X_V = μ_V⁻¹(0) / K` of
the symplectic slice, sending `G · p` to `K · 0`, such that:
* for every orbit `q` in the source of `χ`, composition with `χ` is an isomorphism of algebras from
  the germs at `χ q` of smooth functions on `X_V` onto the germs at `q` of smooth functions on `X`,
  which is a Poisson homomorphism from the bracket for `ω_V` to the bracket for `σ`;
* whenever `χ` sends `G · x` to `K · v`, the stabilizer `G_x` is conjugate in `G` to `K_v`. -/
theorem exists_openPartialHomeomorph_forall_exists_algEquiv_reducedSmoothGerms
    {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} (hσs : σ.IsSymplectic)
    (hσ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hμM : σ.IsEquivariantMomentMap μ) (hνp : μ p = (ν : E →ₗ[ℝ] ℝ))
    {c : Module.Dual ℝ (GroupLieAlgebra I G)} (hpc : p ∈ hμM.orbitPreimageSubMulAction c)
    (hK : (K : Set G) = stabilizer G p)
    (hj : ∀ m, P (j m) = m) (hP𝔮 : ∀ q ∈ 𝔮, P q = 0)
    (hC : IsCompl (LinearMap.range (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap)
      (LinearMap.range (j.coprod 𝔮.subtype)))
    (hjν : ∀ (m : 𝔪) (ζ : GroupLieAlgebra I G), ν (⁅j m, ζ⁆ : GroupLieAlgebra I G) = 0)
    (e : ((𝔪 × Module.Dual ℝ 𝔪) × (𝔮 × V)) ≃ₗ[ℝ] TangentSpace IM p)
    (he : ∀ x y, σ.eval₂ p (e x) (e y) = y.1.2 x.1.1 - x.1.2 y.1.1 +
      ν (⁅(x.2.1 : GroupLieAlgebra I G), y.2.1⁆ : GroupLieAlgebra I G) + ωV x.2.2 y.2.2)
    (he𝔪 : ∀ m, e ((m, 0), (0, 0)) = InfinitesimalAction.fundamental I G IM M (j m) p)
    (he𝔮 : ∀ q : 𝔮, e ((0, 0), (q, 0)) = InfinitesimalAction.fundamental I G IM M q p)
    (heK : ∀ (k : K) (a : StrongDual ℝ 𝔪) (v : V),
      e ((0, ((k • a : StrongDual ℝ 𝔪) : 𝔪 →ₗ[ℝ] ℝ)), (0, k • v)) =
        mfderiv IM IM (fun x : M ↦ (k : G) • x) p (e ((0, (a : 𝔪 →ₗ[ℝ] ℝ)), (0, v))))
    {κ : Type*} (b : Module.Basis κ ℝ (GroupLieAlgebra I G))
    (hO : IsEmbedding fun o : G ⧸ (Lie.coadjointRepresentation ℝ I G).stabilizer
        (ν : E →ₗ[ℝ] ℝ) ↦
      fun i ↦ (Lie.coadjointRepresentation ℝ I G).orbitMap (ν : E →ₗ[ℝ] ℝ) o (b i)) :
    have hωK := fun k ↦ (mpullback_smul_localModelForm_eq_iff (F := F) ωV k).1 (hσK k)
    let hμV := ωV.isEquivariantMomentMap_linearActionMomentMap (I := 𝓘(ℝ, F)) hωK
    ∃ χ : OpenPartialHomeomorph
        (orbitRel.Quotient G (hμM.orbitPreimageSubMulAction c))
        (orbitRel.Quotient K (hμV.orbitPreimageSubMulAction 0)),
      (∀ (hp : p ∈ hμM.orbitPreimageSubMulAction c)
        (h0 : (0 : V) ∈ hμV.orbitPreimageSubMulAction 0),
        Quotient.mk _ ⟨p, hp⟩ ∈ χ.source ∧ χ (Quotient.mk _ ⟨p, hp⟩) = Quotient.mk _ ⟨0, h0⟩) ∧
      (∀ (q : orbitRel.Quotient G (hμM.orbitPreimageSubMulAction c))
        (hq : q ∈ χ.source),
        ∃ ε : hμV.reducedSmoothGerms 0 (χ q) ≃ₐ[ℝ] hμM.reducedSmoothGerms c q,
          (∀ φ, (ε φ : Germ (𝓝 q) ℝ) =
            (φ : Germ (𝓝 (χ q)) ℝ).compTendsto χ (χ.continuousAt hq).tendsto) ∧
          PoissonBracket.IsPoissonHom
            (hμV.reducedSmoothGermsPoissonBracket 0 (χ q) ωV.isSymplectic_constSmooth
              fun k ↦ ωV.mpullback_smul_constSmooth 𝓘(ℝ, F) (hωK k))
            (hμM.reducedSmoothGermsPoissonBracket c q hσs hσ) (ε : _ →ₐ[ℝ] _)) ∧
      ∀ (x : hμM.orbitPreimageSubMulAction c) (v : hμV.orbitPreimageSubMulAction 0),
        Quotient.mk _ x ∈ χ.source → χ (Quotient.mk _ x) = Quotient.mk _ v →
          ∃ g : G, stabilizer G (x : M) =
            ((stabilizer K (v : V)).map K.subtype).map (MulAut.conj g).toMonoidHom := by
  intro hωK hμV
  obtain ⟨χ, U, S, ψ, hU, hpU, hUG, -, hS, h0S, hψ0, hψ, hψU, hψK, hχU, hχψ, hvan, hext, hbr,
      hstab⟩ :=
    exists_openPartialHomeomorph_orbitRelQuotient_orbitPreimageSubMulAction_poissonBracket hf hfK
      hσK hμ hσs.isClosed hσ hμM (hσs.isNondegenerate.nondegenerate_bilinFormAt p) hνp hpc hK hj
      hP𝔮 hC hjν e he he𝔪 he𝔮 heK b hO
  -- The slice map takes the zero level of `μ_V` to `μ⁻¹(O)`, and meets every orbit of the latter
  -- in `U`.
  have hψZ (v : hμV.orbitPreimageSubMulAction 0) (hv : (v : V) ∈ S) :
      ψ v ∈ hμM.orbitPreimageSubMulAction c :=
    mapsTo_of_forall_eqOn_comp ℝ (fun f₁ f₂ h₁ h₂ ↦ (hvan f₁ f₂ h₁ h₂).1)
      (T := hμM.orbitPreimageSubMulAction c) (fun g _ ↦ SubMulAction.smul_mem _ g)
      (fun _ hx ↦ hx.2) ⟨hv, hμV.mem_orbitPreimageSubMulAction_zero.1 v.property⟩
  have hψs := fun x ↦
    exists_mem_orbit_of_forall_eqOn ℝ (fun f₁ f₂ h₁ h₂ ↦ (hvan f₁ f₂ h₁ h₂).2) (x := x)
  have hchart : IsInducedBySliceMap χ U S ψ :=
    { isOpen_U := hU
      smul_mem_U := hUG
      isOpen_S := hS
      smul_mem_S := fun k v hv ↦ (hψK k v hv).1
      contMDiffOn := hψ
      mapsTo := hψU
      exists_smul_eq := fun k v hv ↦ ⟨k, (hψK k v hv).2⟩
      mem_source_iff := fun x ↦ hχU x x.property
      exists_apply_mk_eq := fun v hv ↦ ⟨hψZ v hv, hχψ v v.property hv (hψZ v hv)⟩
      exists_mk_eq := fun q hq ↦ by
        induction q using Quotient.inductionOn with | h x =>
        obtain ⟨v, ⟨hv, hv0⟩, g, hg⟩ := hψs x ⟨(hχU x x.property).1 hq, x.property⟩
        let w : hμV.orbitPreimageSubMulAction 0 :=
          ⟨v, hμV.mem_orbitPreimageSubMulAction_zero.2 hv0⟩
        exact ⟨w, hv, hψZ w hv, Quotient.sound ⟨g, Subtype.ext hg⟩⟩
      exists_eqOn := hext
      poissonBracket_eq := fun f₁ f₂ hf₁ hf₂ hf₁G hf₂G v hv ↦
        hbr f₁ f₂ hf₁G hf₂G v hv (hμV.mem_orbitPreimageSubMulAction_zero.1 v.property)
          (hf₁.mdifferentiableAt (by simp)) (hf₂.mdifferentiableAt (by simp)) }
  -- The stabilizer `K` is compact, so its action on the slice is proper.
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : CompactSpace K :=
    isCompact_iff_compactSpace.1 (hK ▸ ProperSMul.isCompact_stabilizer p : IsCompact (K : Set G))
  have : ContinuousSMul K V := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, V)) ∞
  have : ProperSMul K V := properSMul_of_compactSpace K V
  refine ⟨χ, fun hp h0 ↦ ⟨(hχU p hp).2 hpU, ?_⟩, fun q hq ↦
    hchart.exists_algEquiv hσs hσ ωV.isSymplectic_constSmooth
      (fun k ↦ ωV.mpullback_smul_constSmooth 𝓘(ℝ, F) (hωK k)) hq,
    fun x v ↦ hstab x x.property v v.property⟩
  have h := hχψ 0 h0 h0S (hψ0.symm ▸ hp)
  simpa only [hψ0] using h

end Chart

end TauCeti.CotangentBundle
