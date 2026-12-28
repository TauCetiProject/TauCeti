/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.SliceChart
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap

import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
import TauCeti.Geometry.Manifold.GroupAction.Slice.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Symplectic maps between orbit spaces

A symplectic orbifold can be given as the orbit space `P / G` of a proper, locally free action of a
Lie group `G` on a manifold `P`, together with a closed `G`-invariant two-form `σ` on `P` whose null
directions are the orbit directions: such a form is the pullback of a symplectic form on `P / G`,
and it is symplectic on the slices of the action, which are the orbifold charts. The condition on
`σ` is `TauCeti.SmoothTwoForm.IsTransverselySymplectic`.

A map `φ : P₁ / G₁ → P₂ / G₂` of orbit spaces is *symplectic*
(`TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap`) when near every point of `P₁` it lifts to a
smooth map `f` into `P₂` with `f^* σ₂ = σ₁`. A lift restricts to a symplectic map between slices,
so this is the usual notion of a symplectic map of orbifolds in terms of local lifts to orbifold
charts. It is the right one for *effective* orbifolds, those whose isotropy groups are generically
trivial: there an isomorphism is determined by the map of underlying spaces. No lift is part of the
data, so symplectic maps of orbit spaces that agree on overlaps glue.

## Main definitions

* `TauCeti.SmoothTwoForm.IsTransverselySymplectic`: `σ` is closed and `G`-invariant, its null
  directions are the orbit directions, and `G` acts locally freely.
* `TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap`: a map of orbit spaces with local lifts that
  are smooth and pull `σ₂` back to `σ₁`.

## Main results

* `TauCeti.SmoothTwoForm.IsTransverselySymplectic.eval₂_mfderiv_smul`: moving a family of points
  along the orbits does not change the pullback of `σ`.
* `TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap.comp`: composites are symplectic.
* `TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap.symm`: the inverse of a bijective symplectic map
  between orbit spaces of the same dimension is symplectic.
* `TauCeti.SmoothTwoForm.IsOrbitSpaceSymplecticMap.natCard_stabilizer_le`: if the isotropy groups
  of `P₁ / G₁` are generically trivial, a symplectic map does not decrease the orders of the
  isotropy groups. So an isomorphism of effective symplectic orbifolds preserves them.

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

variable {σ : SmoothTwoForm IP P}

/-- **Moving along the orbits does not change the pullback of a transversely symplectic form.** Let
`a : Q → P` and `γ : Q → G` be differentiable at `z`. Then the pullbacks of `σ` along
`z' ↦ γ z' • a z'` and along `a` agree at `z`: the two differentials differ, up to the action of
`γ z`, by orbit directions, which are null. -/
theorem IsTransverselySymplectic.eval₂_mfderiv_smul (h : σ.IsTransverselySymplectic I G)
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {J : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q] {a : Q → P} {γ : Q → G}
    {z : Q} (hγ : MDifferentiableAt J I γ z) (ha : MDifferentiableAt J IP a z)
    (v w : TangentSpace J z) :
    SmoothBundleForm.eval₂ σ (γ z • a z) (mfderiv J IP (fun z' ↦ γ z' • a z') z v)
        (mfderiv J IP (fun z' ↦ γ z' • a z') z w) =
      SmoothBundleForm.eval₂ σ (a z) (mfderiv J IP a z v) (mfderiv J IP a z w) := by
  have : LieGroup I 1 G := .of_le (n := ∞) (by simp)
  have : ContMDiffSMul I IP 1 G P := contMDiffSMulOneOfInfty
  -- The differential of `γ • a` is that of `a`, up to an orbit direction, followed by `γ z`.
  have hd (u : TangentSpace J z) : ∃ ξ ∈ LinearMap.ker (σ.bilinFormAt (a z)),
      mfderiv J IP (fun z' ↦ γ z' • a z') z u =
        mfderiv IP IP (fun y : P ↦ γ z • y) (a z) (ξ + mfderiv J IP a z u) := by
    let ζ : GroupLieAlgebra I G := mfderiv I I ((γ z)⁻¹ * ·) (γ z) (mfderiv J I γ z u)
    refine ⟨fundamentalVectorField IP ζ (a z), (h.ker_bilinFormAt (a z)).ge
      ((InfinitesimalAction.mem_orbitTangent_iff _ _).2 ⟨ζ, by
        rw [InfinitesimalAction.fundamental_apply]⟩), ?_⟩
    have hc := mfderiv_comp_apply (I' := I.prod IP) (g := fun q : G × P ↦ q.1 • q.2) z
      ((ContMDiffSMul.contMDiff_smul (I := I) (I' := IP) (n := 1)).mdifferentiableAt one_ne_zero)
      (hγ.prodMk ha) u
    refine hc.trans ?_
    rw [mfderiv_prodMk hγ ha]
    refine (mfderiv_smul_apply (I := I) (γ z) (a z) _).trans ?_
    rw [map_add]
    -- The two sides agree up to projections of the pair `(dγ u, da u)`.
    rfl
  obtain ⟨ξ, hξ, hv⟩ := hd v
  obtain ⟨η, hη, hw⟩ := hd w
  have hinv := SmoothForm.eval₂_mpullback (fun y : P ↦ γ z • y)
    (ContMDiffSMul.contMDiff_const_smul (I := I) (γ z)) σ (a z) (ξ + mfderiv J IP a z v)
      (η + mfderiv J IP a z w)
  rw [h.mpullback_smul] at hinv
  have hξ0 (u) : SmoothBundleForm.eval₂ σ (a z) ξ u = 0 := by
    rw [← SmoothForm.bilinFormAt_apply, LinearMap.mem_ker.1 hξ, LinearMap.zero_apply]
  have hη0 (u) : SmoothBundleForm.eval₂ σ (a z) u η = 0 := by
    rw [SmoothBundleForm.eval₂_swap, ← SmoothForm.bilinFormAt_apply, LinearMap.mem_ker.1 hη,
      LinearMap.zero_apply, neg_zero]
  rw [hv, hw, ← hinv, SmoothBundleForm.eval₂_add_left, hξ0, zero_add,
    SmoothBundleForm.eval₂_add_right, hη0, zero_add]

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
`Pᵢ / Gᵢ` are effective, the bijective symplectic maps are the isomorphisms of symplectic
orbifolds. For orbifolds that are not effective the notion ignores the ineffective isotropy. -/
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

namespace IsOrbitSpaceSymplecticMap

/-- Composites of symplectic maps of orbit spaces are symplectic. -/
theorem comp (hψ : IsOrbitSpaceSymplecticMap σ₂ σ₃ ψ) (hφ : IsOrbitSpaceSymplecticMap σ₁ σ₂ φ) :
    IsOrbitSpaceSymplecticMap σ₁ σ₃ (ψ ∘ φ) := by
  intro x
  obtain ⟨U, hU, hxU, f, hf, hfσ, hfφ⟩ := hφ x
  obtain ⟨V, hV, hxV, g, hg, hgσ, hgψ⟩ := hψ (f x)
  have hUV : MapsTo f (U ∩ f ⁻¹' V) V := fun _ hy ↦ hy.2
  have hUf := hf.continuousOn.isOpen_inter_preimage hU hV
  refine ⟨U ∩ f ⁻¹' V, hUf, ⟨hxU, hxV⟩, g ∘ f, hg.comp (hf.mono inter_subset_left) hUV,
    hgσ.comp (hfσ.mono inter_subset_left) hUV
      (fun y hy ↦ (hg.contMDiffAt (hV.mem_nhds hy.2)).mdifferentiableAt (by simp))
      (fun y hy ↦ (hf.contMDiffAt (hU.mem_nhds hy.1)).mdifferentiableAt (by simp)),
    fun y hy ↦ ?_⟩
  rw [comp_apply, comp_apply, hgψ _ hy.2, hfφ y hy.1]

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
  have heq : SmoothForm.mpullback _ hfs σ₂ = SmoothForm.mpullback _ hsW σ₁ := by
    refine SmoothBundleForm.ext_eval₂_iff.2 fun v w w' ↦ ?_
    have hd (u) := mfderiv_comp_apply (I' := I₁) (g := f) (f := fun v : W ↦ s v) v
      ((hf.contMDiffAt (hU.mem_nhds v.property.2)).mdifferentiableAt (by simp))
      ((hsW v).mdifferentiableAt (by simp)) u
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback]
    exact (congrArg₂ _ (hd w) (hd w')).trans (hfσ.apply v.property.2 _ _)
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
  obtain ⟨V, -, s, W, -, -, h0, hs0, hsU, -, -, hs, hF⟩ :=
    exists_slice_comp h₁ h₂ hdim hU hf hfσ hxU
  -- `y₀ = k • f x` is a value of the slice map `F (k, v) = k • f (s v)`.
  obtain ⟨k, hk⟩ : ∃ k : G₂, k • f x = y₀ :=
    TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 (by
      rw [hfφ x hxU, hx, Equiv.apply_symm_apply])
  have hFk := hF (k, ⟨0, h0⟩)
  have hFy : (fun p : G₂ × W ↦ p.1 • f (s p.2)) (k, ⟨0, h0⟩) = y₀ := by
    simp only [hs0, hk]
  -- The lift of `φ⁻¹` is `s` after the second component of the local inverse of `F`.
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
  · have hfy := hf.contMDiffAt (hU.mem_nhds (hsU (L y).2.property))
    have hd (u) := mfderiv_comp_apply (I' := I₁) (g := f) (f := fun y ↦ s (L y).2) y
      (hfy.mdifferentiableAt (by simp)) ((hh hy).mdifferentiableAt (by simp)) u
    have hγ := h₂.eval₂_mfderiv_smul (γ := fun y ↦ (L y).1) (a := fun y ↦ f (s (L y).2))
      ((contMDiffAt_fst.comp y (hL hy)).mdifferentiableAt (by simp))
      ((hfy.comp y (hh hy)).mdifferentiableAt (by simp)) v w
    have hid : (fun y ↦ (L y).1 • f (s (L y).2)) =ᶠ[𝓝 y] id :=
      eventually_of_mem (hLopen.mem_nhds hy) fun _ ↦ hLy
    rw [← hfσ.apply (hsU (L y).2.property)]
    refine (congrArg₂ _ (hd v) (hd w)).symm.trans (hγ.symm.trans ?_)
    rw [hid.mfderiv_eq, mfderiv_id, hLy hy]
    rfl
  · rw [Equiv.eq_symm_apply, ← hfφ _ (hsU (L y).2.property)]
    exact TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.2 ⟨_, hLy hy⟩

omit [FiniteDimensional ℝ EG₂] [FiniteDimensional ℝ E₂] [IsManifold I₂ ∞ P₂]
  [ContMDiffSMul J₂ I₂ ∞ G₂ P₂] in
/-- Near a point `x` with a lift `f` there are arbitrarily small neighbourhoods of `0` in a slice at
`x` that the transition `t` to a slice at `f x` maps injectively: `f (s v) = γ v • s₂ (t v)`. -/
private theorem exists_transition_injOn {V V₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {W : Opens V} (h0 : (0 : V) ∈ W) {τ : W → P₂}
    (hF : IsLocalDiffeomorph (J₂.prod 𝓘(ℝ, V)) I₂ ∞ fun p : G₂ × W ↦ p.1 • τ p.2)
    {s₂ : V₂ → P₂} {U₂ : Set V₂} (hU₂ : IsOpen U₂) (h02 : (0 : V₂) ∈ U₂)
    (hloc : IsLocalDiffeomorphOn (J₂.prod 𝓘(ℝ, V₂)) I₂ ∞ (fun p : G₂ × V₂ ↦ p.1 • s₂ p.2)
      (univ ×ˢ U₂)) (hs₂ : s₂ 0 = τ ⟨0, h0⟩) :
    ∃ O ∈ 𝓝 (⟨0, h0⟩ : W), ∃ (γ : W → G₂) (t : W → V₂),
      InjOn t O ∧ ∀ v ∈ O, t v ∈ U₂ ∧ γ v • s₂ (t v) = τ v := by
  have : IsTopologicalGroup G₂ := topologicalGroup_of_lieGroup J₂ ∞
  obtain ⟨γ, t, hγ, ht, hγ0, ht0, hγt⟩ := exists_contMDiffAt_smul_slice_eq
    (hloc ⟨((1 : G₂), 0), mem_univ _, h02⟩) (contMDiff_of_contMDiff_smul_slice hF.contMDiff _)
      ((one_smul _ _).trans hs₂)
  obtain ⟨N, hN, hinj⟩ := (hF (1, ⟨0, h0⟩)).exists_mem_nhds_injOn
  -- `(γ v' (γ v)⁻¹, v)` and `(1, v')` are close to `(1, 0)` when `v` and `v'` are close to `0`.
  have h1 : Tendsto (fun p : W × W ↦ (γ p.2 * (γ p.1)⁻¹, p.1)) (𝓝 (⟨0, h0⟩, ⟨0, h0⟩))
      (𝓝 (1, ⟨0, h0⟩)) := by
    have hγ1 := hγ.continuousAt.tendsto.comp (continuous_fst.tendsto ((⟨0, h0⟩, ⟨0, h0⟩) : W × W))
    have hγ2 := hγ.continuousAt.tendsto.comp (continuous_snd.tendsto ((⟨0, h0⟩, ⟨0, h0⟩) : W × W))
    simpa [hγ0] using (hγ2.mul hγ1.inv).prodMk_nhds (continuous_fst.tendsto _)
  have h2 : Tendsto (fun p : W × W ↦ ((1 : G₂), p.2)) (𝓝 (⟨0, h0⟩, ⟨0, h0⟩))
      (𝓝 (1, ⟨0, h0⟩)) := (continuous_const.prodMk continuous_snd).tendsto _
  obtain ⟨O, hO, h0O, hON⟩ := exists_nhds_square (inter_mem (h1 hN) (h2 hN))
  refine ⟨O ∩ {v | t v ∈ U₂ ∧ γ v • s₂ (t v) = τ v}, inter_mem (hO.mem_nhds h0O)
    ((ht.continuousAt.eventually (hU₂.mem_nhds (by rwa [ht0]))).and hγt), γ, t,
    fun v hv v' hv' htv ↦ ?_, fun v hv ↦ hv.2⟩
  have hvv' := hON (mk_mem_prod hv.1 hv'.1)
  refine (Prod.ext_iff.1 (hinj hvv'.1 hvv'.2 ?_)).2
  simp only [one_smul]
  rw [← hv.2.2, ← hv'.2.2, htv, smul_smul, inv_mul_cancel_right]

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
  obtain ⟨_, ⟨⟨a, v⟩, ⟨-, hvB⟩, rfl⟩, hfree⟩ := hdense.inter_open_nonempty _
    ((hslice.isLocalHomeomorphOn.mono (prod_mono_right fun _ h ↦ (hB h).1)).isOpen_image
      (isOpen_univ.prod hBo)) ⟨_, mem_image_of_mem _ (mk_mem_prod (mem_univ 1) h0B)⟩
  refine ⟨v, (hB hvB).1, (hB hvB).2, ?_⟩
  rw [mem_ofPred_eq] at hfree
  beta_reduce at hfree
  rw [stabilizer_smul_eq_stabilizer_map_conj] at hfree
  exact (Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj a).injective).1 hfree

/-- **Symplectic maps do not decrease orbifold isotropy.** Let `σ₁` and `σ₂` be transversely
symplectic forms for proper actions of `G₁` and `G₂`, with orbit spaces of the same dimension
`dim Pᵢ - dim Gᵢ`, and suppose that the points of `P₁` with trivial stabilizer are dense, that is,
that the orbifold `P₁ / G₁` is effective. If a symplectic map of orbit spaces sends the class of `x`
to the class of `y`, the stabilizer of `y` has at least as many elements as that of `x`.

A slice at `x` maps injectively to a slice at `y`, and a generic orbit of `G₁` near `x` meets the
slice at `x` in as many points as `x` has stabilizers. -/
theorem natCard_stabilizer_le [ProperSMul G₂ P₂] [I₂.Boundaryless]
    (h₁ : σ₁.IsTransverselySymplectic J₁ G₁) (h₂ : σ₂.IsTransverselySymplectic J₂ G₂)
    (hdim : finrank ℝ E₁ + finrank ℝ EG₂ = finrank ℝ E₂ + finrank ℝ EG₁)
    (hdense : Dense {x : P₁ | stabilizer G₁ x = ⊥})
    {φ : Quotient (orbitRel G₁ P₁) → Quotient (orbitRel G₂ P₂)}
    (hφ : IsOrbitSpaceSymplecticMap σ₁ σ₂ φ) {x : P₁} {y : P₂}
    (hxy : φ (Quotient.mk _ x) = Quotient.mk _ y) :
    Nat.card (stabilizer G₁ x) ≤ Nat.card (stabilizer G₂ y) := by
  have : T2Space G₁ := J₁.t2Space_of_lieGroup ∞
  have : T2Space P₁ := t2Space_of_properSMul_of_t1Group (G := G₁)
  have : T2Space G₂ := J₂.t2Space_of_lieGroup ∞
  have : T2Space P₂ := t2Space_of_properSMul_of_t1Group (G := G₂)
  obtain ⟨U, hU, hxU, f, hf, hfσ, hfφ⟩ := hφ x
  -- The stabilizers of `y` and of `f x`, on the same orbit, are conjugate.
  obtain ⟨g, hg⟩ : ∃ g : G₂, g • f x = y :=
    MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq.1 ((hfφ x hxU).trans hxy)
  rw [← Nat.card_congr (stabilizerEquivStabilizer hg.symm).toEquiv]
  obtain ⟨V, ρ, s, W, hρc, hρ0, h0, hs0, hsU, hρs, hslice, -, hF⟩ :=
    exists_slice_comp h₁ h₂ hdim hU hf hfσ hxU
  obtain ⟨V₂, ρ₂, s₂, U₂, -, -, hU₂, h02, hs₂, -, -, hloc, -, hiff⟩ :=
    ProperSMul.exists_slice_of_isotropy_eq_bot J₂ (h₂.isotropy_eq_bot (f x))
  obtain ⟨O, hO, γ, t, htO, ht⟩ := exists_transition_injOn h0 hF hU₂ h02 hloc
    (τ := fun v ↦ f (s v)) (hs₂.trans (congrArg f hs0.symm))
  have : Finite (stabilizer G₁ x) :=
    (ProperSMul.finite_stabilizer_of_isotropy_eq_bot J₁ (h₁.isotropy_eq_bot x)).to_subtype
  have : Finite (stabilizer G₂ (f x)) :=
    (ProperSMul.finite_stabilizer_of_isotropy_eq_bot J₂ (h₂.isotropy_eq_bot (f x))).to_subtype
  obtain ⟨v, hv, hvO, hvfree⟩ := exists_stabilizer_eq_bot_mem_slice hdense h0 hslice hρc hρ0 hO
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
    obtain ⟨h1U, h1⟩ := ht _ (hwO 1)
    obtain ⟨hkU, hk⟩ := ht _ (hwO k)
    obtain ⟨hκ, hκt⟩ := (hiff ((γ (w k))⁻¹ * a * γ (w 1)) _ h1U _ hkU).1 (by
      rw [mul_smul, mul_smul, h1, ha, ← hk, inv_smul_smul])
    exact ⟨_, hκt⟩
  choose κ hκ using hκ
  -- Distinct stabilizers of `x` give distinct translates, so distinct stabilizers of `f x`.
  refine Nat.card_le_card_of_injective κ fun k k' hkk' ↦ Subtype.ext (inv_mul_eq_one.1 ?_)
  have hwk : w k = w k' := htO (hwO k) (hwO k') (by rw [← hκ k, ← hκ k', hkk'])
  rw [← Subgroup.mem_bot, ← hvfree, mem_stabilizer_iff, mul_smul, ← hsw k', ← hwk, hsw k,
    inv_smul_smul]

end IsOrbitSpaceSymplecticMap

end Proper

end TauCeti.SmoothTwoForm
