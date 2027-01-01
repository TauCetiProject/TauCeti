/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.SliceChart
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Manifold.GroupAction.Slice.Chart
import TauCeti.Topology.Algebra.GroupAction.SliceChart

/-!
# Symplectic maps between orbit spaces

A symplectic orbifold can be given as the orbit space `P / G` of a proper, locally free action of a
Lie group `G` on a manifold `P`, together with a closed `G`-invariant two-form `σ` on `P` whose null
directions are the orbit directions: such a form is the pullback of a symplectic form on `P / G`,
and it is symplectic on the slices of the action, which are the orbifold charts. The condition on
`σ` is `TauCeti.SmoothTwoForm.IsTransverselySymplectic`.

A map `φ : P₁ / G₁ → P₂ / G₂` of orbit spaces is *symplectic*
(`TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap`) when near every point of `P₁` it lifts to a
smooth map `f` into `P₂` with `f^* σ₂ = σ₁`. Restricted to a slice, and with its values moved
along the orbits of `G₂` into a slice of `P₂`, a lift gives a symplectic map between slices; moving
along the orbits does not change the pullback of `σ₂`
(`TauCeti.RoughForm.mpullback_eq_of_eventually_smul_eq`). So this is the usual notion of a
symplectic map of orbifolds in terms of local lifts to orbifold charts. It is the right one for
*effective* orbifolds, those whose isotropy groups are generically trivial: there an isomorphism
is determined by the map of underlying spaces. No lift is part of the data, so symplectic maps of
orbit spaces that agree on overlaps glue.

## Main definitions

* `TauCeti.SmoothTwoForm.IsTransverselySymplectic`: `σ` is closed and `G`-invariant, its null
  directions are the orbit directions, and `G` acts locally freely.
* `TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap`: a map of orbit spaces with local lifts that
  are smooth and pull `σ₂` back to `σ₁`.

## Main results

* `TauCeti.SmoothTwoForm.exists_contMDiffOn_isSymplecticMapOn_comp`: local lifts compose, so
  composites of symplectic maps are symplectic
  (`TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap.comp`).
* `TauCeti.SmoothTwoForm.exists_contMDiffOn_isSymplecticMapOn_of_leftInverse`: local inverses of
  symplectic maps between orbit spaces of the same dimension have symplectic local lifts, so the
  inverse of a bijective one is symplectic (`TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap.symm`).
* `TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap.natCard_stabilizer_le`: for proper actions with
  transversely symplectic forms and orbit spaces of the same dimension, if the isotropy groups of
  `P₁ / G₁` are generically trivial, a symplectic map does not decrease the orders of the isotropy
  groups.
* `TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap.natCard_stabilizer_eq`: under the same
  hypotheses, a symplectic bijection between effective orbifolds preserves the orders of the
  isotropy groups.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 2.4 (maps of effective
  orbifolds through local lifts, and orbit spaces of locally free actions).
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, arXiv:dg-ga/9511008.
-/

public section

noncomputable section

open Filter Function Module MulAction Set TopologicalSpace Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### Transversely symplectic forms -/

section Transverse

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P]
  [MulAction G P] [ContMDiffSMul I IP ∞ G P]

variable (I G) in
/-- **Transversely symplectic forms.** A two-form `σ` on a manifold `P` with a smooth action of a
Lie group `G` is transversely symplectic when it is closed and `G`-invariant, its null directions
are exactly the orbit directions, and `G` acts locally freely. If `G` acts properly, `P / G` is an
orbifold, and these are the pullbacks to `P` of the symplectic forms on `P / G`. -/
structure IsTransverselySymplectic (σ : SmoothTwoForm IP P) : Prop where
  /-- The form is closed. -/
  isClosed : σ.IsClosed
  /-- The form is invariant. -/
  mpullback_smul (g : G) :
    SmoothForm.mpullback (fun x : P ↦ g • x) (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ
  /-- The null directions of the form are the orbit directions. -/
  ker_bilinFormAt (x : P) :
    LinearMap.ker (σ.bilinFormAt x) = (InfinitesimalAction.fundamental I G IP P).orbitTangent x
  /-- The action is locally free. -/
  isotropy_eq_bot (x : P) : (InfinitesimalAction.fundamental I G IP P).isotropy x = ⊥

end Transverse

/-! ### Symplectic maps of orbit spaces -/

section Map

variable {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
  {E₁ H₁ P₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace P₁] [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁]
  [MulAction G₁ P₁]
  {E₂ H₂ P₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace P₂] [ChartedSpace H₂ P₂] [IsManifold I₂ ∞ P₂]
  [MulAction G₂ P₂]
  {E₃ H₃ P₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace P₃] [ChartedSpace H₃ P₃] [IsManifold I₃ ∞ P₃]
  [MulAction G₃ P₃]

/-- **Symplectic maps of orbit spaces.** Let `G₁` and `G₂` act on manifolds `P₁` and `P₂` with
two-forms `σ₁` and `σ₂`. A map `φ : P₁ / G₁ → P₂ / G₂` is symplectic when every point of `P₁` has an
open neighbourhood `U` with a smooth map `f : U → P₂` that lifts `φ`, `[f y] = φ [y]`, and pulls
`σ₂` back to `σ₁`. When the `σᵢ` are transversely symplectic for proper actions and the orbifolds
`Pᵢ / Gᵢ` are effective and of the same dimension `dim Pᵢ - dim Gᵢ`, the bijective symplectic maps
are the isomorphisms of symplectic orbifolds. For orbifolds that are not effective the notion
ignores the ineffective isotropy. -/
def IsOrbitSpaceSymplecticMap (σ₁ : SmoothTwoForm I₁ P₁) (σ₂ : SmoothTwoForm I₂ P₂)
    (φ : Quotient (orbitRel G₁ P₁) → Quotient (orbitRel G₂ P₂)) : Prop :=
  ∀ x : P₁, ∃ U : Set P₁, IsOpen U ∧ x ∈ U ∧ ∃ f : P₁ → P₂, ContMDiffOn I₁ I₂ ∞ f U ∧
    σ₁.IsSymplecticMapOn σ₂ f U ∧ ∀ y ∈ U, Quotient.mk _ (f y) = φ (Quotient.mk _ y)

variable {σ₁ : SmoothTwoForm I₁ P₁} {σ₂ : SmoothTwoForm I₂ P₂} {σ₃ : SmoothTwoForm I₃ P₃}
  {φ : Quotient (orbitRel G₁ P₁) → Quotient (orbitRel G₂ P₂)}
  {ψ : Quotient (orbitRel G₂ P₂) → Quotient (orbitRel G₃ P₃)}

/-- A map of orbit spaces is symplectic exactly when it has a smooth symplectic lift near every
point. -/
theorem isOrbitSpaceSymplecticMap_iff :
    IsOrbitSpaceSymplecticMap σ₁ σ₂ φ ↔
      ∀ x : P₁, ∃ U : Set P₁, IsOpen U ∧ x ∈ U ∧ ∃ f : P₁ → P₂, ContMDiffOn I₁ I₂ ∞ f U ∧
        σ₁.IsSymplecticMapOn σ₂ f U ∧ ∀ y ∈ U, Quotient.mk _ (f y) = φ (Quotient.mk _ y) :=
  Iff.rfl

/-- **Global lifts.** A map of orbit spaces with a smooth lift that pulls `σ₂` back to `σ₁` is
symplectic. -/
theorem IsSymplecticMap.isOrbitSpaceSymplecticMap {f : P₁ → P₂} (h : σ₁.IsSymplecticMap σ₂ f)
    (hf : ContMDiff I₁ I₂ ∞ f) (hφ : ∀ y, Quotient.mk _ (f y) = φ (Quotient.mk _ y)) :
    IsOrbitSpaceSymplecticMap σ₁ σ₂ φ := fun _ ↦
  ⟨univ, isOpen_univ, mem_univ _, f, hf.contMDiffOn, h.isSymplecticMapOn _, fun y _ ↦ hφ y⟩

/-- The identity of an orbit space is symplectic. -/
@[simp]
theorem isOrbitSpaceSymplecticMap_id (σ₁ : SmoothTwoForm I₁ P₁) :
    IsOrbitSpaceSymplecticMap (G₁ := G₁) (G₂ := G₁) σ₁ σ₁ id :=
  (isSymplecticMap_id σ₁).isOrbitSpaceSymplecticMap contMDiff_id fun _ ↦ rfl

/-- **Composing local lifts.** Let `f` be a smooth lift of `φ` near `x` that pulls `σ₂` back to
`σ₁`, and `g` a smooth lift of `ψ` near `f x` that pulls `σ₃` back to `σ₂`. Then `ψ ∘ φ` has a
smooth lift near `x` that pulls `σ₃` back to `σ₁`. -/
theorem exists_contMDiffOn_isSymplecticMapOn_comp {x : P₁} {U : Set P₁} (hU : IsOpen U)
    (hxU : x ∈ U) {f : P₁ → P₂} (hf : ContMDiffOn I₁ I₂ ∞ f U) (hfσ : σ₁.IsSymplecticMapOn σ₂ f U)
    (hfφ : ∀ y ∈ U, Quotient.mk _ (f y) = φ (Quotient.mk _ y)) {V : Set P₂} (hV : IsOpen V)
    (hxV : f x ∈ V) {g : P₂ → P₃} (hg : ContMDiffOn I₂ I₃ ∞ g V)
    (hgσ : σ₂.IsSymplecticMapOn σ₃ g V) (hgψ : ∀ y ∈ V, Quotient.mk _ (g y) = ψ (Quotient.mk _ y)) :
    ∃ W : Set P₁, IsOpen W ∧ x ∈ W ∧ ∃ h : P₁ → P₃, ContMDiffOn I₁ I₃ ∞ h W ∧
      σ₁.IsSymplecticMapOn σ₃ h W ∧ ∀ y ∈ W, Quotient.mk _ (h y) = (ψ ∘ φ) (Quotient.mk _ y) := by
  have hUV : MapsTo f (U ∩ f ⁻¹' V) V := fun _ hy ↦ hy.2
  have hUf := hf.continuousOn.isOpen_inter_preimage hU hV
  refine ⟨U ∩ f ⁻¹' V, hUf, ⟨hxU, hxV⟩, g ∘ f, hg.comp (hf.mono inter_subset_left) hUV,
    hgσ.comp (hfσ.mono inter_subset_left) hUV
      (fun y hy ↦ (hg.contMDiffAt (hV.mem_nhds hy.2)).mdifferentiableAt (by simp))
      (fun y hy ↦ (hf.contMDiffAt (hU.mem_nhds hy.1)).mdifferentiableAt (by simp)),
    fun y hy ↦ ?_⟩
  rw [comp_apply, comp_apply, hgψ _ hy.2, hfφ y hy.1]

namespace IsOrbitSpaceSymplecticMap

/-- Composites of symplectic maps of orbit spaces are symplectic. -/
theorem comp (hψ : IsOrbitSpaceSymplecticMap σ₂ σ₃ ψ) (hφ : IsOrbitSpaceSymplecticMap σ₁ σ₂ φ) :
    IsOrbitSpaceSymplecticMap σ₁ σ₃ (ψ ∘ φ) := by
  intro x
  obtain ⟨U, hU, hxU, f, hf, hfσ, hfφ⟩ := hφ x
  obtain ⟨V, hV, hxV, g, hg, hgσ, hgψ⟩ := hψ (f x)
  exact exists_contMDiffOn_isSymplecticMapOn_comp hU hxU hf hfσ hfφ hV hxV hg hgσ hgψ

/-- Symplectic maps of orbit spaces are continuous. -/
protected theorem continuous (hφ : IsOrbitSpaceSymplecticMap σ₁ σ₂ φ) : Continuous φ := by
  refine isQuotientMap_quotient_mk'.continuous_iff.2 (continuous_iff_continuousAt.2 fun x ↦ ?_)
  obtain ⟨U, hU, hxU, f, hf, -, hfφ⟩ := hφ x
  exact ((continuous_quot_mk.comp_continuousOn hf.continuousOn).continuousAt
    (hU.mem_nhds hxU)).congr (eventually_of_mem (hU.mem_nhds hxU) hfφ)

end IsOrbitSpaceSymplecticMap

end Map

/-! ### Inverses and isotropy groups -/

section Proper

variable {EG₁ HG₁ : Type*} [NormedAddCommGroup EG₁] [NormedSpace ℝ EG₁] [FiniteDimensional ℝ EG₁]
  [TopologicalSpace HG₁] {J₁ : ModelWithCorners ℝ EG₁ HG₁} {G₁ : Type*} [TopologicalSpace G₁]
  [ChartedSpace HG₁ G₁] [Group G₁] [LieGroup J₁ ∞ G₁]
  {EG₂ HG₂ : Type*} [NormedAddCommGroup EG₂] [NormedSpace ℝ EG₂] [FiniteDimensional ℝ EG₂]
  [TopologicalSpace HG₂] {J₂ : ModelWithCorners ℝ EG₂ HG₂} {G₂ : Type*} [TopologicalSpace G₂]
  [ChartedSpace HG₂ G₂] [Group G₂] [LieGroup J₂ ∞ G₂]
  {E₁ H₁ P₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] [TopologicalSpace P₁]
  [ChartedSpace H₁ P₁] [IsManifold I₁ ∞ P₁] [MulAction G₁ P₁] [ContMDiffSMul J₁ I₁ ∞ G₁ P₁]
  [ProperSMul G₁ P₁]
  {E₂ H₂ P₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace P₂]
  [ChartedSpace H₂ P₂] [IsManifold I₂ ∞ P₂] [MulAction G₂ P₂] [ContMDiffSMul J₂ I₂ ∞ G₂ P₂]
  {σ₁ : SmoothTwoForm I₁ P₁} {σ₂ : SmoothTwoForm I₂ P₂}

/-- A slice of `P₁` at `x`, on which the lift `f` is defined and is a slice for the action on
`P₂`. -/
private theorem exists_slice_comp
    (h₁ : σ₁.IsTransverselySymplectic J₁ G₁) (h₂ : σ₂.IsTransverselySymplectic J₂ G₂)
    (hdim : finrank ℝ E₁ + finrank ℝ EG₂ = finrank ℝ E₂ + finrank ℝ EG₁)
    {U : Set P₁} (hU : IsOpen U) {f : P₁ → P₂} (hf : ContMDiffOn I₁ I₂ ∞ f U)
    (hfσ : σ₁.IsSymplecticMapOn σ₂ f U) {x : P₁} (hx : x ∈ U) :
    ∃ (V : Submodule ℝ E₁) (ρ : stabilizer G₁ x → V → V) (s : V → P₁) (W : Opens V),
      (∀ k, Continuous (ρ k)) ∧ (∀ k, ρ k 0 = 0) ∧ (0 : V) ∈ W ∧ s 0 = x ∧ MapsTo s W U ∧
      (∀ k, ∀ v ∈ W, s (ρ k v) = (k : G₁) • s v) ∧
      IsLocalDiffeomorphOn (J₁.prod 𝓘(ℝ, V)) I₁ ∞ (fun p : G₁ × V ↦ p.1 • s p.2)
        (univ ×ˢ (W : Set V)) ∧
      ContMDiff 𝓘(ℝ, V) I₁ ∞ (fun v : W ↦ s v) ∧
      IsLocalDiffeomorph (J₂.prod 𝓘(ℝ, V)) I₂ ∞ fun p : G₂ × W ↦ p.1 • f (s p.2) := by
  have : T2Space G₁ := J₁.t2Space_of_lieGroup ∞
  have : T2Space P₁ := t2Space_of_properSMul_of_t1Group (G := G₁)
  obtain ⟨V, ρ, s, U₀, hV, -, hU₀, h0, hs0, -, hs, hloc, hρ, -⟩ :=
    ProperSMul.exists_slice_of_isotropy_eq_bot J₁ (h₁.isotropy_eq_bot x)
  let W : Opens V := ⟨U₀ ∩ s ⁻¹' U, hs.continuousOn.isOpen_inter_preimage hU₀ hU⟩
  have hWU : (W : Set V) ⊆ U₀ := inter_subset_left
  have hlocW := fun p : (univ ×ˢ (W : Set V) : Set (G₁ × V)) ↦
    hloc ⟨p.val, p.property.1, hWU p.property.2⟩
  have hsW : ContMDiff 𝓘(ℝ, V) I₁ ∞ (fun v : W ↦ s v) := fun v ↦
    ((hs v (hWU v.property)).contMDiffAt (hU₀.mem_nhds (hWU v.property))).comp v
      contMDiff_subtypeVal.contMDiffAt
  have hfs : ContMDiff 𝓘(ℝ, V) I₂ ∞ (fun v : W ↦ f (s v)) := fun v ↦
    (hf.contMDiffAt (hU.mem_nhds v.property.2)).comp v (hsW v)
  refine ⟨V, fun k ↦ ρ k, s, W, fun k ↦ (ρ k).continuous, fun k ↦ map_zero _,
    ⟨h0, by rwa [mem_preimage, hs0]⟩, hs0, fun v hv ↦ hv.2, fun k v hv ↦ (hρ k v (hWU hv)).2,
    hlocW, hsW, ?_⟩
  -- The pullback of `σ₂` along `f ∘ s` is that of `σ₁` along `s`, which is symplectic.
  have hsymp : IsSymplectic (SmoothForm.mpullback _ hsW σ₁) :=
    isSymplectic_mpullback_slice contMDiff_id σ₁ h₁.isClosed (fun y ↦ by
      rw [SmoothForm.mpullback_id]; exact h₁.ker_bilinFormAt y) hsW hlocW
  have heq : SmoothForm.mpullback _ hfs σ₂ = SmoothForm.mpullback _ hsW σ₁ :=
    (isSymplecticMap_iff_mpullback_eq hfs).1 (isSymplecticMapOn_univ.1
      (hfσ.comp ((isSymplecticMap_mpullback σ₁ hsW).isSymplecticMapOn _) (fun v _ ↦ v.property.2)
        (fun v _ ↦ (hf.contMDiffAt (hU.mem_nhds v.property.2)).mdifferentiableAt (by simp))
        (fun v _ ↦ (hsW v).mdifferentiableAt (by simp))))
  refine isLocalDiffeomorph_smul_of_isNondegenerate_mpullback (α := σ₂) hfs
    (fun v ↦ (h₂.ker_bilinFormAt _).ge) (fun v ↦ h₂.isotropy_eq_bot _)
    (heq ▸ hsymp.isNondegenerate) ?_
  -- `dim V = dim P₁ - dim G₁`.
  have h3 : finrank ℝ ((InfinitesimalAction.fundamental J₁ G₁ I₁ P₁).orbitTangent x) +
      finrank ℝ V = finrank ℝ E₁ := Submodule.finrank_add_eq_of_isCompl hV
  have h4 : finrank ℝ ((InfinitesimalAction.fundamental J₁ G₁ I₁ P₁).orbitTangent x) =
      finrank ℝ EG₁ :=
    InfinitesimalAction.finrank_orbitTangent_of_isotropy_eq_bot _ _ (h₁.isotropy_eq_bot x)
  omega

/-- **Lifts of a local inverse.** Let `f` be a smooth lift, on a neighbourhood `U` of `x`, of a map
`φ` between orbit spaces of the same dimension `dim Pᵢ - dim Gᵢ`, with `f^* σ₂ = σ₁` for
transversely symplectic forms and `G₁` acting properly. If `ψ` is a left inverse of `φ` at the
classes of the points of `U`, then `ψ` has a smooth lift that pulls `σ₁` back to `σ₂` near every
point `y₀` in the class `φ [x]`. -/
theorem exists_contMDiffOn_isSymplecticMapOn_of_leftInverse
    (h₁ : σ₁.IsTransverselySymplectic J₁ G₁) (h₂ : σ₂.IsTransverselySymplectic J₂ G₂)
    (hdim : finrank ℝ E₁ + finrank ℝ EG₂ = finrank ℝ E₂ + finrank ℝ EG₁)
    {φ : Quotient (orbitRel G₁ P₁) → Quotient (orbitRel G₂ P₂)}
    {ψ : Quotient (orbitRel G₂ P₂) → Quotient (orbitRel G₁ P₁)}
    {x : P₁} {U : Set P₁} (hU : IsOpen U) (hxU : x ∈ U) {f : P₁ → P₂}
    (hf : ContMDiffOn I₁ I₂ ∞ f U) (hfσ : σ₁.IsSymplecticMapOn σ₂ f U)
    (hfφ : ∀ y ∈ U, Quotient.mk _ (f y) = φ (Quotient.mk _ y))
    (hψ : ∀ y ∈ U, ψ (φ (Quotient.mk _ y)) = Quotient.mk _ y)
    {y₀ : P₂} (hy₀ : φ (Quotient.mk _ x) = Quotient.mk _ y₀) :
    ∃ W : Set P₂, IsOpen W ∧ y₀ ∈ W ∧ ∃ g : P₂ → P₁, ContMDiffOn I₂ I₁ ∞ g W ∧
      σ₂.IsSymplecticMapOn σ₁ g W ∧ ∀ y ∈ W, Quotient.mk _ (g y) = ψ (Quotient.mk _ y) := by
  obtain ⟨V, -, s, W, -, -, h0, hs0, hsU, -, -, hs, hF⟩ :=
    exists_slice_comp h₁ h₂ hdim hU hf hfσ hxU
  -- `y₀ = k • f x` is a value of the slice map `F (k, v) = k • f (s v)`.
  obtain ⟨k, hk⟩ : ∃ k : G₂, k • f x = y₀ :=
    TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 ((hfφ x hxU).trans hy₀)
  have hFk := hF (k, ⟨0, h0⟩)
  have hFy : (fun p : G₂ × W ↦ p.1 • f (s p.2)) (k, ⟨0, h0⟩) = y₀ := by
    simp only [hs0, hk]
  -- The lift of `ψ` is `s` after the second component of the local inverse of `F`.
  set L := hFk.localInverse
  have hLopen : IsOpen L.source := hFk.localInverse_open_source
  have hL {y : P₂} (hy : y ∈ L.source) : ContMDiffAt I₂ (J₂.prod 𝓘(ℝ, V)) ∞ L y :=
    hFk.contMDiffOn_localInverse.contMDiffAt (hLopen.mem_nhds hy)
  have hLy {y : P₂} (hy : y ∈ L.source) : (L y).1 • f (s (L y).2) = y :=
    hFk.localInverse_right_inv hy
  have hh {y : P₂} (hy : y ∈ L.source) : ContMDiffAt I₂ I₁ ∞ (fun y ↦ s (L y).2) y :=
    (hs _).comp y (contMDiffAt_snd.comp y (hL hy))
  refine ⟨L.source, hLopen, hFy ▸ hFk.localInverse_mem_source, fun y ↦ s (L y).2,
    fun y hy ↦ (hh hy).contMDiffWithinAt, isSymplecticMapOn_iff.2 fun y hy v w ↦ ?_, fun y hy ↦ ?_⟩
  · have hfy := (hf.contMDiffAt (hU.mem_nhds (hsU (L y).2.property))).mdifferentiableAt (by simp)
    have hhy := (hh hy).mdifferentiableAt (by simp)
    -- Moving `f (s (L y).2)` back to `y` along the orbits of `G₂` does not change the pullback of
    -- `σ₂`, which is invariant and vanishes on orbit directions.
    have hγ := RoughForm.mpullback_eq_of_eventually_smul_eq (I := J₂) (α := σ₂.val)
      (f₁ := f ∘ fun y ↦ s (L y).2) (f₂ := id) (γ := fun y ↦ (L y).1)
      (by rw [← SmoothForm.coe_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := J₂) _),
        h₂.mpullback_smul])
      (fun v j hj ↦ apply_eq_zero_of_le_ker_bilinFormAt (h₂.ker_bilinFormAt _).ge v hj)
      ((contMDiffAt_fst.comp y (hL hy)).mdifferentiableAt (by simp)) (hfy.comp y hhy)
      (eventually_of_mem (hLopen.mem_nhds hy) fun _ ↦ hLy)
    rw [TauCeti.mpullback_id] at hγ
    rw [SmoothBundleForm.eval₂_apply σ₂, hγ, TauCeti.mpullback_apply_pair,
      mfderiv_comp_apply y hfy hhy, mfderiv_comp_apply y hfy hhy, ← SmoothBundleForm.eval₂_apply]
    exact (hfσ.apply (hsU (L y).2.property) _ _).symm
  · rw [← hψ _ (hsU (L y).2.property), ← hfφ _ (hsU (L y).2.property)]
    exact congrArg ψ (TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.2
      ⟨_, hLy hy⟩)

namespace IsOrbitSpaceSymplecticMap

/-- **The inverse of a symplectic map of orbit spaces is symplectic.** Let `φ` be a bijection of
orbit spaces of the same dimension `dim Pᵢ - dim Gᵢ`, for transversely symplectic forms, with `G₁`
acting properly. If `φ` is symplectic, so is its inverse. -/
protected theorem symm (h₁ : σ₁.IsTransverselySymplectic J₁ G₁)
    (h₂ : σ₂.IsTransverselySymplectic J₂ G₂)
    (hdim : finrank ℝ E₁ + finrank ℝ EG₂ = finrank ℝ E₂ + finrank ℝ EG₁)
    {φ : Quotient (orbitRel G₁ P₁) ≃ Quotient (orbitRel G₂ P₂)}
    (hφ : IsOrbitSpaceSymplecticMap σ₁ σ₂ φ) : IsOrbitSpaceSymplecticMap σ₂ σ₁ φ.symm := by
  intro y₀
  obtain ⟨x, hx⟩ := Quotient.exists_rep (φ.symm (Quotient.mk _ y₀))
  obtain ⟨U, hU, hxU, f, hf, hfσ, hfφ⟩ := hφ x
  exact exists_contMDiffOn_isSymplecticMapOn_of_leftInverse h₁ h₂ hdim hU hxU hf hfσ hfφ
    (fun y _ ↦ φ.symm_apply_apply _) (by rw [hx, Equiv.apply_symm_apply])

omit [LieGroup J₁ ∞ G₁] [FiniteDimensional ℝ EG₁] [FiniteDimensional ℝ E₁] [I₁.Boundaryless]
  [IsManifold I₁ ∞ P₁] [ContMDiffSMul J₁ I₁ ∞ G₁ P₁] [ProperSMul G₁ P₁] in
/-- If the points with trivial stabilizer are dense, every slice contains such a point `v` whose
images `ρ k v` under finitely many continuous maps fixing `0` lie in a given neighbourhood `O` of
`0`. -/
private theorem exists_stabilizer_eq_bot_mem_slice (hdense : Dense {x : P₁ | stabilizer G₁ x = ⊥})
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Opens V} (h0 : (0 : V) ∈ W)
    {s : V → P₁} (hslice : IsLocalDiffeomorphOn (J₁.prod 𝓘(ℝ, V)) I₁ ∞
      (fun p : G₁ × V ↦ p.1 • s p.2) (univ ×ˢ (W : Set V)))
    {κ : Type*} [Finite κ] {ρ : κ → V → V} (hρc : ∀ k, Continuous (ρ k)) (hρ0 : ∀ k, ρ k 0 = 0)
    {O : Set W} (hO : O ∈ 𝓝 (⟨0, h0⟩ : W)) :
    ∃ v ∈ W, (∀ k, ∃ w ∈ O, (w : V) = ρ k v) ∧ stabilizer G₁ (s v) = ⊥ := by
  have hO' : ∀ᶠ v in 𝓝 (0 : V), ∀ k, ∃ w ∈ O, (w : V) = ρ k v :=
    eventually_all.2 fun k ↦ ((hρc k).tendsto' 0 0 (hρ0 k)).eventually
      (W.isOpen.isOpenMap_subtypeVal.image_mem_nhds hO)
  obtain ⟨B, hB, hBo, h0B⟩ := mem_nhds_iff.1 (inter_mem (W.isOpen.mem_nhds h0) hO')
  obtain ⟨v, hvB, hvfree⟩ := mem_closure_iff.1
    (MulAction.subset_closure_setOf_stabilizer_slice_eq_bot hslice.isLocalHomeomorphOn hdense h0)
    B hBo h0B
  exact ⟨v, (hB hvB).1, (hB hvB).2, hvfree⟩

/-- **Symplectic maps do not decrease orbifold isotropy.** Let `σ₁` and `σ₂` be transversely
symplectic forms for proper actions of `G₁` and `G₂`, with orbit spaces of the same dimension
`dim Pᵢ - dim Gᵢ`, and suppose that the points of `P₁` with trivial stabilizer are dense, that is,
that the orbifold `P₁ / G₁` is effective. If a symplectic map of orbit spaces sends the class of `x`
to the class of `y`, the stabilizer of `y` has at least as many elements as that of `x`. -/
theorem natCard_stabilizer_le [ProperSMul G₂ P₂] [I₂.Boundaryless]
    (h₁ : σ₁.IsTransverselySymplectic J₁ G₁) (h₂ : σ₂.IsTransverselySymplectic J₂ G₂)
    (hdim : finrank ℝ E₁ + finrank ℝ EG₂ = finrank ℝ E₂ + finrank ℝ EG₁)
    (hdense : Dense {x : P₁ | stabilizer G₁ x = ⊥})
    {φ : Quotient (orbitRel G₁ P₁) → Quotient (orbitRel G₂ P₂)}
    (hφ : IsOrbitSpaceSymplecticMap σ₁ σ₂ φ) {x : P₁} {y : P₂}
    (hxy : φ (Quotient.mk _ x) = Quotient.mk _ y) :
    Nat.card (stabilizer G₁ x) ≤ Nat.card (stabilizer G₂ y) := by
  -- A slice at `x` maps injectively to a slice at `f x`, and a generic orbit of `G₁` near `x` meets
  -- the slice at `x` in as many points as the stabilizer of `x` has elements.
  have : T2Space G₁ := J₁.t2Space_of_lieGroup ∞
  have : T2Space P₁ := t2Space_of_properSMul_of_t1Group (G := G₁)
  have : T2Space G₂ := J₂.t2Space_of_lieGroup ∞
  have : T2Space P₂ := t2Space_of_properSMul_of_t1Group (G := G₂)
  have : IsTopologicalGroup G₂ := topologicalGroup_of_lieGroup J₂ ∞
  obtain ⟨U, hU, hxU, f, hf, hfσ, hfφ⟩ := hφ x
  -- The stabilizers of `y` and of `f x`, on the same orbit, are conjugate.
  obtain ⟨g, hg⟩ : ∃ g : G₂, g • f x = y :=
    MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 ((hfφ x hxU).trans hxy)
  rw [← Nat.card_congr (stabilizerEquivStabilizer hg.symm).toEquiv]
  obtain ⟨V, ρ, s, W, hρc, hρ0, h0, hs0, hsU, hρs, hslice, -, hF⟩ :=
    exists_slice_comp h₁ h₂ hdim hU hf hfσ hxU
  obtain ⟨V₂, ρ₂, s₂, U₂, -, -, hU₂, h02, hs₂, -, -, hloc, -, hiff⟩ :=
    ProperSMul.exists_slice_of_isotropy_eq_bot J₂ (h₂.isotropy_eq_bot (f x))
  -- Near `0`, the slice at `x` moves into the slice at `f x` by a transition `t`, unique up to the
  -- stabilizer of `f x` and injective.
  obtain ⟨γ, t, hγ, -, -, -, ht⟩ := exists_contMDiffAt_smul_eq_slice_and_smul_eq_slice_iff hU₂ hloc
    (K₂ := (stabilizer G₂ (f x) : Set G₂)) (A := fun k ↦ ρ₂ k) hiff (τ := fun v : W ↦ f (s v))
    (contMDiff_of_contMDiff_smul_slice hF.contMDiff ⟨0, h0⟩) h02 (g := 1)
    (by rw [one_smul, hs₂]; exact congrArg f hs0)
  obtain ⟨N, hN, hinj⟩ := (hF (1, ⟨0, h0⟩)).exists_mem_nhds_injOn
  obtain ⟨O, hO, htO⟩ := MulAction.exists_mem_nhds_injOn_of_smul_eq_slice hN hinj
    hγ.continuousAt (ht.mono fun _ h ↦ h.2.1)
  have : Finite (stabilizer G₁ x) :=
    (ProperSMul.finite_stabilizer_of_isotropy_eq_bot J₁ (h₁.isotropy_eq_bot x)).to_subtype
  have : Finite (stabilizer G₂ (f x)) :=
    (ProperSMul.finite_stabilizer_of_isotropy_eq_bot J₂ (h₂.isotropy_eq_bot (f x))).to_subtype
  obtain ⟨v, hv, hvO, hvfree⟩ :=
    exists_stabilizer_eq_bot_mem_slice hdense h0 hslice hρc hρ0 (inter_mem hO ht)
  choose w hwO hw using hvO
  have hsw (k : stabilizer G₁ x) : s (w k) = (k : G₁) • s v := by rw [hw, hρs k v hv]
  -- The translates lie on one orbit of `G₂`, so they differ by stabilizers of `f x`.
  have hκ (k : stabilizer G₁ x) : ∃ κ : stabilizer G₂ (f x), ρ₂ κ (t (w 1)) = t (w k) := by
    have hmk (k : stabilizer G₁ x) :
        Quotient.mk (orbitRel G₂ P₂) (f (s (w k))) = φ (Quotient.mk _ (s v)) := by
      rw [hfφ _ (hsU (w k).property), hsw]
      exact congrArg φ (MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.2
        ⟨(k : G₁)⁻¹, inv_smul_smul _ _⟩)
    obtain ⟨a, ha⟩ :=
      MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 ((hmk 1).trans (hmk k).symm)
    obtain ⟨hκ, hκt⟩ := ((hwO 1).2.2.2 (γ (w k) * a) _ (hwO k).2.1).1
      (by rw [mul_smul, ha]; exact (hwO k).2.2.1)
    exact ⟨⟨_, hκ⟩, hκt⟩
  choose κ hκ using hκ
  -- Distinct stabilizers of `x` give distinct translates, so distinct stabilizers of `f x`.
  refine Nat.card_le_card_of_injective κ fun k k' hkk' ↦ Subtype.ext (inv_mul_eq_one.1 ?_)
  have hwk : w k = w k' := htO (hwO k).1 (hwO k').1 (by rw [← hκ k, ← hκ k', hkk'])
  rw [← Subgroup.mem_bot, ← hvfree, mem_stabilizer_iff, mul_smul, ← hsw k', ← hwk, hsw k,
    inv_smul_smul]

/-- **Isomorphisms of effective orbifolds preserve isotropy.** Let `σ₁` and `σ₂` be transversely
symplectic forms for proper actions of `G₁` and `G₂`, with orbit spaces of the same dimension
`dim Pᵢ - dim Gᵢ`, and suppose that the points with trivial stabilizer are dense in `P₁` and in
`P₂`, that is, that both orbifolds are effective. If a symplectic bijection of orbit spaces sends
the class of `x` to the class of `y`, the stabilizers of `x` and of `y` have the same number of
elements. -/
theorem natCard_stabilizer_eq [ProperSMul G₂ P₂] [I₂.Boundaryless]
    (h₁ : σ₁.IsTransverselySymplectic J₁ G₁) (h₂ : σ₂.IsTransverselySymplectic J₂ G₂)
    (hdim : finrank ℝ E₁ + finrank ℝ EG₂ = finrank ℝ E₂ + finrank ℝ EG₁)
    (hdense₁ : Dense {x : P₁ | stabilizer G₁ x = ⊥})
    (hdense₂ : Dense {x : P₂ | stabilizer G₂ x = ⊥})
    {φ : Quotient (orbitRel G₁ P₁) ≃ Quotient (orbitRel G₂ P₂)}
    (hφ : IsOrbitSpaceSymplecticMap σ₁ σ₂ φ) {x : P₁} {y : P₂}
    (hxy : φ (Quotient.mk _ x) = Quotient.mk _ y) :
    Nat.card (stabilizer G₁ x) = Nat.card (stabilizer G₂ y) :=
  (hφ.natCard_stabilizer_le h₁ h₂ hdim hdense₁ hxy).antisymm
    ((hφ.symm h₁ h₂ hdim).natCard_stabilizer_le h₂ h₁ (by omega) hdense₂
      (φ.symm_apply_eq.2 hxy.symm))

end IsOrbitSpaceSymplecticMap

end Proper

end TauCeti.SmoothTwoForm
