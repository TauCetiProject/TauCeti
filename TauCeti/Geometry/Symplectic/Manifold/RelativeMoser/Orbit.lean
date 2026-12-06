/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Slice.Prescribed
public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Equivariant
import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.GroupAction.HomogeneousOrbit
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# Equivariant symplectic neighbourhoods of orbits of compact group actions

Let a compact Lie group `G` act smoothly on symplectic manifolds `(M₁, σ₁)` and `(M₂, σ₂)`,
preserving the forms, and let `x₁ ∈ M₁` and `x₂ ∈ M₂` be points with the same stabilizer `K`. This
file proves that a neighbourhood of the orbit `G • x₁` is determined, up to equivariant
symplectomorphism, by linear data at the single point `x₁`
(`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq`): every linear
symplectic isomorphism `A : T_{x₁} M₁ ≃ T_{x₂} M₂` which sends each orbit direction `ξ_{M₁}(x₁)` to
`ξ_{M₂}(x₂)` and intertwines the tangent representations of `K` is the differential at `x₁` of a
`G`-equivariant partial diffeomorphism `Φ` from a `G`-invariant neighbourhood of `x₁` into `M₂`,
with `Φ x₁ = x₂` and `Φ^* σ₂ = σ₁`. This is the comparison step of the local normal form of
Marle and of Guillemin and Sternberg: once a model of the orbit has the same symplectic linear
data at one point, it is equivariantly symplectomorphic to the actual neighbourhood.

The proof has two steps.

* **The tubular comparison.** A linear slice `L : Z → T_{x₁} M₁`, an injective `K`-equivariant
  map from a smooth representation `Z` of `K` onto a complement of the orbit tangent space, is the
  differential of a `G`-equivariant tube `Φ₁ : G ×_K V ≅ G • ι₁(V)` around the orbit of `x₁`
  (`TauCeti.BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq`). Since `A`
  matches the orbit directions and the actions of `K`, the composite `A ∘ L` is a linear slice at
  `x₂`, which gives a tube `Φ₂` around the orbit of `x₂`. At `y₀ = [1, 0]` the differential of
  `Φ₂` is `A` composed with that of `Φ₁`, so the two pulled back forms `Φ₁^* σ₁` and `Φ₂^* σ₂` on
  the balanced product agree at `y₀`.
* **Moser's argument along the orbit.** Two closed invariant forms which agree at a point `y`,
  one of them nondegenerate there, agree and are nondegenerate along the whole orbit `G • y`, the
  image of the smooth embedding of `G ⧸ G_y`. The equivariant relative Moser theorem along a
  compact embedded submanifold then gives an equivariant diffeomorphism `Θ`, fixing the orbit with
  identity differential there, which pulls one form back to the other near the orbit
  (`TauCeti.SmoothTwoForm.exists_equivariant_diffeomorph_fix_orbit_eventually_mpullback_eq`).
  The required map is `Φ = Φ₂ ∘ Θ ∘ Φ₁⁻¹`, restricted to the image of an invariant open
  neighbourhood of the orbit in the balanced product.

The linear slice `L` is taken as data, as in the tube theorem: the smooth representation `Z` of
`K` and the map `L` are those of a chosen model, such as the slice `𝔪* × V` of the local normal
form. Compactness of `G` is used for the invariant neighbourhoods and the averaging in Moser's
argument.

## Main results

* `TauCeti.SmoothTwoForm.exists_equivariant_diffeomorph_fix_orbit_eventually_mpullback_eq`: the
  equivariant relative Moser theorem along an orbit.
* `TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq`: orbits with the same
  stabilizer and linear symplectic data have equivariantly symplectomorphic neighbourhoods, by a
  map with the prescribed differential.

## References

* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
* V. Guillemin and S. Sternberg, *A normal form for the moment map*, in *Differential Geometric
  Methods in Mathematical Physics* (S. Sternberg, ed.), Reidel, 1984, 161–175.
* L. Bates and E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J.
  Math. 181 (1997), 201–229, §2.
* J.-P. Ortega and T. S. Ratiu, *Momentum Maps and Hamiltonian Reduction*, Progress in
  Mathematics 222, Birkhäuser, 2004, Section 7.2.
-/

public section

noncomputable section

open Function Set Manifold MulAction Module Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [LieGroup I ∞ G] [CompactSpace G]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
  [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold J ∞ Y] [T2Space Y]
  [MulAction G Y] [ContMDiffSMul I J ∞ G Y]
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
  [MulAction G M₁] [ContMDiffSMul I I₁ ∞ G M₁]
  {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  [MulAction G M₂] [ContMDiffSMul I I₂ ∞ G M₂]

/-! ### Moser's argument along an orbit -/

variable (G I) in
include I in
/-- **The equivariant relative Moser theorem along an orbit.** Let a compact Lie group `G` act
smoothly on a boundaryless second-countable Hausdorff manifold `Y`, preserving closed two-forms
`σ₀` and `σ₁`, and let `y` be a point at which `σ₀` is nondegenerate and `σ₀` and `σ₁` agree as
bilinear forms on `T_y Y`. Then there is a diffeomorphism `Θ` of `Y` which commutes with the
action, fixes every point of the orbit `G • y`, moves only the points of a compact set and pulls
`σ₁` back to `σ₀` on a neighbourhood of the orbit. Its differential at every point of the orbit is
the identity. -/
theorem exists_equivariant_diffeomorph_fix_orbit_eventually_mpullback_eq
    [SecondCountableTopology Y] {σ₀ σ₁ : SmoothTwoForm J Y} (h₀ : σ₀.IsClosed)
    (h₁ : σ₁.IsClosed) (hG₀ : ∀ a : G, mpullback J J (a • ·) σ₀.val = σ₀.val)
    (hG₁ : ∀ a : G, mpullback J J (a • ·) σ₁.val = σ₁.val) {y : Y}
    (hnd : (σ₀.bilinFormAt y).Nondegenerate) (heq : σ₁.val y = σ₀.val y) :
    ∃ Θ : Y ≃ₘ⟮J, J⟯ Y, (∀ a : G, Θ (a • y) = a • y) ∧
      (∃ C, IsCompact C ∧ ∀ x ∉ C, Θ x = x) ∧
      (∀ᶠ x in 𝓝ˢ (orbit G y), (SmoothForm.mpullback Θ Θ.contMDiff σ₁).val x = σ₀.val x) ∧
      (∀ a : G, mfderiv J J Θ (a • y) = ContinuousLinearMap.id ℝ (TangentSpace J (a • y))) ∧
      ∀ (a : G) (x : Y), Θ (a • x) = a • Θ x := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G Y := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
  have : ProperSMul G Y := properSMul_of_compactSpace G Y
  -- The orbit is the image of the smooth embedding `[a] ↦ a • y` of `G ⧸ G_y`.
  have hcl : IsClosed (stabilizer G y : Set G) := isClosed_stabilizer (continuous_id.smul
    continuous_const)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hcl
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hcl
  set f := SmoothEmbedding.ofIsSmoothEmbedding _
    (isSmoothEmbedding_ofQuotientStabilizer (I := I) (I' := J) hcl) with hf
  have hfa (a : G) : f a = a • y := by simp [hf]
  have hfq (q : G ⧸ stabilizer G y) : ∃ a : G, f q = a • y := by
    induction q using QuotientGroup.induction_on with
    | H a => exact ⟨a, hfa a⟩
  have hrange : range f = orbit G y := by
    ext x
    exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ (hfq q).elim fun a ha ↦ ha ▸ mem_orbit y a,
      fun ⟨a, ha⟩ ↦ ⟨a, (hfa a).trans ha⟩⟩
  -- By invariance, the forms agree and `σ₀` is nondegenerate along the whole orbit.
  have heq' (a : G) : σ₁.val (a • y) = σ₀.val (a • y) :=
    sub_eq_zero.1 (RoughForm.apply_smul_eq_zero_of_mpullback_inv_smul_eq
      (γ := σ₁.val - σ₀.val) (g := a) (x := y) (by rw [map_sub, hG₀, hG₁]) (sub_eq_zero.2 heq))
  have hnd' (a : G) : (σ₀.bilinFormAt (a • y)).Nondegenerate := by
    have hinv : SmoothForm.mpullback (fun x : Y ↦ a⁻¹ • x)
        (ContMDiffSMul.contMDiff_const_smul (I := I) a⁻¹) σ₀ = σ₀ :=
      Subtype.ext ((SmoothForm.coe_mpullback _ _ _).trans (hG₀ a⁻¹))
    have h := ((Diffeomorph.smul I J ∞ a⁻¹).isLocalDiffeomorph.isInvertible_mfderiv
      (by simp) (a • y))
    have h' := nondegenerate_bilinFormAt_mpullback_iff
      (ContMDiffSMul.contMDiff_const_smul (I := I) a⁻¹) σ₀ ⟨h.injective, h.surjective⟩
    rw [hinv] at h'
    exact h'.2 (by rwa [inv_smul_smul])
  obtain ⟨Θ, hΘf, hΘC, hΘ, hΘ1, hΘG⟩ :=
    exists_equivariant_diffeomorph_fix_embedding_eventually_mpullback_eq G I f
      (fun a q ↦ (hfq q).elim fun b hb ↦ ⟨((a * b : G) : G ⧸ stabilizer G y), by
        rw [hfa, hb, mul_smul]⟩) h₀ h₁ hG₀ hG₁
      (fun q ↦ (hfq q).elim fun a ha ↦ ha ▸ hnd' a) (fun q ↦ (hfq q).elim fun a ha ↦ ha ▸ heq' a)
  refine ⟨Θ, fun a ↦ hfa a ▸ hΘf a, hΘC, hrange ▸ hΘ, fun a ↦ ?_, hΘG⟩
  have h := hΘ1 a
  rw [hfa] at h
  exact h

/-! ### Comparing two equivariant maps from a common model -/

omit [FiniteDimensional ℝ E₁] [I₁.Boundaryless] [T2Space M₁] [FiniteDimensional ℝ E₂]
  [I₂.Boundaryless] [T2Space M₂] in
include I in
/-- **The Moser step on a common model.** Let `f₁ : Y → M₁` and `f₂ : Y → M₂` be smooth
equivariant maps into symplectic `G`-manifolds whose pullbacks of the invariant forms agree at `y`,
with `f₁` a local diffeomorphism there. Then an equivariant diffeomorphism of `Y` fixing the orbit
of `y`, with identity differential along it, pulls `f₂^* σ₂` back to `f₁^* σ₁` near the orbit. -/
private theorem exists_diffeomorph_mpullback_mpullback_eq [SecondCountableTopology Y]
    {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂} (hσ₁ : σ₁.IsClosed)
    (hσ₂ : σ₂.IsClosed)
    (hG₁ : ∀ g : G, SmoothForm.mpullback (fun x : M₁ ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ₁ = σ₁)
    (hG₂ : ∀ g : G, SmoothForm.mpullback (fun x : M₂ ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ₂ = σ₂)
    {f₁ : Y → M₁} {f₂ : Y → M₂} (hf₁ : ContMDiff J I₁ ∞ f₁) (hf₂ : ContMDiff J I₂ ∞ f₂)
    (hf₁G : ∀ (g : G) (y : Y), f₁ (g • y) = g • f₁ y)
    (hf₂G : ∀ (g : G) (y : Y), f₂ (g • y) = g • f₂ y) {y : Y}
    (hy : Bijective (mfderiv J I₁ f₁ y)) (hnd : (σ₁.bilinFormAt (f₁ y)).Nondegenerate)
    (heq : ∀ a b : TangentSpace J y,
      σ₂.eval₂ (f₂ y) (mfderiv J I₂ f₂ y a) (mfderiv J I₂ f₂ y b) =
        σ₁.eval₂ (f₁ y) (mfderiv J I₁ f₁ y a) (mfderiv J I₁ f₁ y b)) :
    ∃ Θ : Y ≃ₘ⟮J, J⟯ Y, (∀ a : G, Θ (a • y) = a • y) ∧
      (∀ᶠ x in 𝓝ˢ (orbit G y), (SmoothForm.mpullback Θ Θ.contMDiff
        (SmoothForm.mpullback f₂ hf₂ σ₂)).val x = (SmoothForm.mpullback f₁ hf₁ σ₁).val x) ∧
      (∀ a : G, mfderiv J J Θ (a • y) = ContinuousLinearMap.id ℝ (TangentSpace J (a • y))) ∧
      ∀ (a : G) (x : Y), Θ (a • x) = a • Θ x := by
  have := ContMDiffSMul.contMDiffConstSMul I (I' := J) (G := G) (M := Y) (n := ∞)
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I₁) (G := G) (M := M₁) (n := ∞)
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I₂) (G := G) (M := M₂) (n := ∞)
  obtain ⟨Θ, hΘy, -, hΘ, hΘ1, hΘG⟩ :=
    exists_equivariant_diffeomorph_fix_orbit_eventually_mpullback_eq G I (hσ₁.mpullback f₁ hf₁)
    (hσ₂.mpullback f₂ hf₂)
    (fun g ↦ SmoothForm.mpullback_smul_mpullback_of_map_smul hf₁ (hf₁G g)
      ((SmoothForm.coe_mpullback _ _ _).symm.trans (congrArg Subtype.val (hG₁ g))))
    (fun g ↦ SmoothForm.mpullback_smul_mpullback_of_map_smul hf₂ (hf₂G g)
      ((SmoothForm.coe_mpullback _ _ _).symm.trans (congrArg Subtype.val (hG₂ g))))
    ((nondegenerate_bilinFormAt_mpullback_iff hf₁ σ₁ hy).2 hnd)
    (SmoothBundleForm.apply_eq_of_eval₂_eq fun a b ↦ by
      rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback]
      exact heq a b)
  exact ⟨Θ, hΘy, hΘ, hΘ1, hΘG⟩

omit [FiniteDimensional ℝ E] [TopologicalSpace G] [I.Boundaryless] [LieGroup I ∞ G]
  [CompactSpace G] [FiniteDimensional ℝ EY] [IsManifold J ∞ Y] [J.Boundaryless] [T2Space Y]
  [ContMDiffSMul I J ∞ G Y]
  [FiniteDimensional ℝ E₁] [I₁.Boundaryless] [T2Space M₁] [ContMDiffSMul I I₁ ∞ G M₁]
  [FiniteDimensional ℝ E₂] [I₂.Boundaryless] [T2Space M₂] [ContMDiffSMul I I₂ ∞ G M₂] in
/-- **Gluing along a common model.** Let `Φ₁` and `Ψ` be partial diffeomorphisms from `Y` into
`M₁` and `M₂`, equivariant on an invariant open set `W` of both sources, along which `Ψ^* σ₂` and
`Φ₁^* σ₁` agree. Then `Ψ ∘ Φ₁⁻¹`, restricted to `Φ₁(W)`, is an equivariant partial diffeomorphism
pulling `σ₂` back to `σ₁`, whose differential at `Φ₁ y` is `dΨ_y ∘ (dΦ₁_y)⁻¹`. -/
private theorem exists_partialDiffeomorph_symm_trans {σ₁ : SmoothTwoForm I₁ M₁}
    {σ₂ : SmoothTwoForm I₂ M₂} (Φ₁ : PartialDiffeomorph J I₁ Y M₁ ∞)
    (Ψ : PartialDiffeomorph J I₂ Y M₂ ∞) {W : Set Y} (hW : IsOpen W)
    (hW₁ : W ⊆ Φ₁.source) (hWΨ : W ⊆ Ψ.source)
    (hWG : ∀ (g : G), ∀ y ∈ W, g • y ∈ W ∧ Φ₁ (g • y) = g • Φ₁ y ∧ Ψ (g • y) = g • Ψ y)
    (hσ : ∀ y ∈ W, ∀ a b : TangentSpace J y,
      σ₂.eval₂ (Ψ y) (mfderiv J I₂ Ψ y a) (mfderiv J I₂ Ψ y b) =
        σ₁.eval₂ (Φ₁ y) (mfderiv J I₁ Φ₁ y a) (mfderiv J I₁ Φ₁ y b))
    {y₀ : Y} (hy₀ : y₀ ∈ W) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞, Φ₁ y₀ ∈ Φ.source ∧ Φ (Φ₁ y₀) = Ψ y₀ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace I₁ x,
        σ₂.eval₂ (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) = σ₁.eval₂ x v w) ∧
      ∀ a : TangentSpace J y₀,
        mfderiv I₁ I₂ Φ (Φ₁ y₀) (mfderiv J I₁ Φ₁ y₀ a) = mfderiv J I₂ Ψ y₀ a := by
  set S := Φ₁.target ∩ Φ₁.symm ⁻¹' W
  have hS : IsOpen S :=
    Φ₁.symm.contMDiffOn.continuousOn.isOpen_inter_preimage Φ₁.open_target hW
  have hsource : ((Φ₁.symm.trans Ψ).restrOpen S hS).source = S := by
    rw [PartialDiffeomorph.restrOpen_source, PartialDiffeomorph.trans_source]
    exact inter_eq_right.2 fun x hx ↦ ⟨hx.1, hWΨ hx.2⟩
  -- Every point of `S` is `Φ₁ y` for a unique `y ∈ W`.
  have hmem {y} (hy : y ∈ W) : Φ₁ y ∈ S := by
    have hl : Φ₁.symm (Φ₁ y) = y := Φ₁.left_inv (hW₁ hy)
    exact ⟨Φ₁.map_source (hW₁ hy), by rw [mem_preimage, hl]; exact hy⟩
  have hval {y} (hy : y ∈ W) : (Φ₁.symm.trans Ψ).restrOpen S hS (Φ₁ y) = Ψ y := by
    have hl : Φ₁.symm (Φ₁ y) = y := Φ₁.left_inv (hW₁ hy)
    rw [PartialDiffeomorph.coe_restrOpen, PartialDiffeomorph.coe_trans, comp_apply, hl]
  have hd {y} (hy : y ∈ W) (a : TangentSpace J y) :
      mfderiv I₁ I₂ ((Φ₁.symm.trans Ψ).restrOpen S hS) (Φ₁ y) (mfderiv J I₁ Φ₁ y a) =
        mfderiv J I₂ Ψ y a := by
    rw [PartialDiffeomorph.coe_restrOpen]
    exact PartialDiffeomorph.mfderiv_symm_trans_apply_mfderiv_apply Φ₁ Ψ (by simp) (hW₁ hy)
      (hWΨ hy) a
  refine ⟨(Φ₁.symm.trans Ψ).restrOpen S hS, by rw [hsource]; exact hmem hy₀, hval hy₀, ?_, ?_,
    hd hy₀⟩
  · intro g x hx
    rw [hsource] at hx ⊢
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ W, Φ₁ y = x := ⟨Φ₁.symm x, hx.2, Φ₁.right_inv hx.1⟩
    obtain ⟨hgy, hΦ₁g, hΨg⟩ := hWG g y hy
    rw [← hΦ₁g, hval hy, hval hgy, hΨg]
    exact ⟨hmem hgy, rfl⟩
  · intro x hx v w
    rw [hsource] at hx
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ W, Φ₁ y = x := ⟨Φ₁.symm x, hx.2, Φ₁.right_inv hx.1⟩
    have hsurj := (Φ₁.isInvertible_mfderiv (by simp) (hW₁ hy)).surjective
    obtain ⟨a, rfl⟩ := hsurj v
    obtain ⟨b, rfl⟩ := hsurj w
    rw [hd hy, hd hy, hval hy]
    exact hσ y hy a b

omit [FiniteDimensional ℝ E₁] [I₁.Boundaryless] [T2Space M₁] [FiniteDimensional ℝ E₂]
  [I₂.Boundaryless] [T2Space M₂] in
include I in
/-- **Two equivariant charts with the same symplectic first-order data along an orbit.** Let
`Φ₁ : Y → M₁` and `Φ₂ : Y → M₂` be smooth equivariant maps which are partial diffeomorphisms near
the orbit of `y₀`, and whose pullbacks of the invariant forms agree at `y₀`. Then the two images
of the orbit have equivariantly symplectomorphic neighbourhoods, by a map sending `Φ₁ y₀` to
`Φ₂ y₀` with differential `dΦ₂ ∘ dΦ₁⁻¹` there. -/
private theorem exists_partialDiffeomorph_of_eval₂_eq [SecondCountableTopology Y]
    {σ₁ : SmoothTwoForm I₁ M₁} {σ₂ : SmoothTwoForm I₂ M₂} (hσ₁ : σ₁.IsClosed)
    (hσ₂ : σ₂.IsClosed)
    (hG₁ : ∀ g : G, SmoothForm.mpullback (fun x : M₁ ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ₁ = σ₁)
    (hG₂ : ∀ g : G, SmoothForm.mpullback (fun x : M₂ ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ₂ = σ₂)
    (Φ₁ : PartialDiffeomorph J I₁ Y M₁ ∞) (Φ₂ : PartialDiffeomorph J I₂ Y M₂ ∞)
    (hΦ₁ : ContMDiff J I₁ ∞ Φ₁) (hΦ₂ : ContMDiff J I₂ ∞ Φ₂)
    (hΦ₁G : ∀ (g : G) (y : Y), Φ₁ (g • y) = g • Φ₁ y)
    (hΦ₂G : ∀ (g : G) (y : Y), Φ₂ (g • y) = g • Φ₂ y) {y₀ : Y}
    (h₁ : ∀ g : G, g • y₀ ∈ Φ₁.source) (h₂ : ∀ g : G, g • y₀ ∈ Φ₂.source)
    (hnd : (σ₁.bilinFormAt (Φ₁ y₀)).Nondegenerate)
    (heq : ∀ a b : TangentSpace J y₀,
      σ₂.eval₂ (Φ₂ y₀) (mfderiv J I₂ Φ₂ y₀ a) (mfderiv J I₂ Φ₂ y₀ b) =
        σ₁.eval₂ (Φ₁ y₀) (mfderiv J I₁ Φ₁ y₀ a) (mfderiv J I₁ Φ₁ y₀ b)) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞, Φ₁ y₀ ∈ Φ.source ∧ Φ (Φ₁ y₀) = Φ₂ y₀ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace I₁ x,
        σ₂.eval₂ (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) = σ₁.eval₂ x v w) ∧
      ∀ a : TangentSpace J y₀,
        mfderiv I₁ I₂ Φ (Φ₁ y₀) (mfderiv J I₁ Φ₁ y₀ a) = mfderiv J I₂ Φ₂ y₀ a := by
  have : ContinuousSMul G Y := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
  have hy₀ : y₀ ∈ Φ₁.source := by simpa using h₁ 1
  have hinv := Φ₁.isInvertible_mfderiv (by simp) hy₀
  -- Moser's argument on `Y` compares `Φ₁^* σ₁` and `Φ₂^* σ₂` near the orbit of `y₀`.
  obtain ⟨Θ, hΘy, hΘ, hΘ1, hΘG⟩ := exists_diffeomorph_mpullback_mpullback_eq (I := I) hσ₁ hσ₂ hG₁
    hG₂ hΦ₁ hΦ₂ hΦ₁G hΦ₂G ⟨hinv.injective, hinv.surjective⟩ hnd heq
  obtain ⟨U, hU, hOU, hUeq⟩ := mem_nhdsSet_iff_exists.1 hΘ
  set W := (⟨U ∩ Φ₁.source ∩ Θ ⁻¹' Φ₂.source, (hU.inter Φ₁.open_source).inter
    (Φ₂.open_source.preimage Θ.continuous)⟩ : Opens Y).invariantCore G
  have hW {y} (hy : y ∈ W) : y ∈ U ∧ y ∈ Φ₁.source ∧ Θ y ∈ Φ₂.source := by
    have h := Opens.invariantCore_le G _ hy
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hy₀W : y₀ ∈ W := Opens.mem_invariantCore.2 fun g ↦
    ⟨⟨hOU (mem_orbit y₀ g), h₁ g⟩, by rw [mem_preimage, hΘy]; exact h₂ g⟩
  -- On `W` the comparison map is `Ψ = Φ₂ ∘ Θ`.
  set Ψ := Θ.toPartialDiffeomorph.trans Φ₂ with hΨ
  have hΨc : ⇑Ψ = Φ₂ ∘ Θ := by
    rw [hΨ, PartialDiffeomorph.coe_trans, Diffeomorph.coe_toPartialDiffeomorph]
  have hΨd (y : Y) (u : TangentSpace J y) : mfderiv J I₂ Ψ y u =
      mfderiv J I₂ Φ₂ (Θ y) (mfderiv J J Θ y u) := by
    rw [hΨc]
    exact mfderiv_comp_apply y (hΦ₂.mdifferentiableAt (by simp)) (Θ.mdifferentiable (by simp) y) u
  have hWΨ : (W : Set Y) ⊆ Ψ.source := fun y hy ↦ by
    rw [hΨ, PartialDiffeomorph.trans_source]
    exact ⟨by simp, by rw [mem_preimage, Diffeomorph.coe_toPartialDiffeomorph]; exact (hW hy).2.2⟩
  have hσ (y) (hy : y ∈ W) (a b : TangentSpace J y) :
      σ₂.eval₂ (Ψ y) (mfderiv J I₂ Ψ y a) (mfderiv J I₂ Ψ y b) =
        σ₁.eval₂ (Φ₁ y) (mfderiv J I₁ Φ₁ y a) (mfderiv J I₁ Φ₁ y b) := by
    have h : (SmoothForm.mpullback Θ Θ.contMDiff (SmoothForm.mpullback Φ₂ hΦ₂ σ₂)).eval₂ y a b =
        (SmoothForm.mpullback Φ₁ hΦ₁ σ₁).eval₂ y a b := by
      rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, hUeq (hW hy).1]
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback] at h
    rw [hΨd y, hΨd y, hΨc]
    exact h
  obtain ⟨Φ, hx, hΦx, hΦG, hΦσ, hΦd⟩ := exists_partialDiffeomorph_symm_trans Φ₁ Ψ W.isOpen
    (fun y hy ↦ (hW hy).2.1) hWΨ (fun g y hy ↦ ⟨Opens.smul_mem_invariantCore hy g, hΦ₁G g y,
      by rw [hΨc, comp_apply, comp_apply, hΘG, hΦ₂G]⟩) hσ hy₀W
  have hΘ₀ : Θ y₀ = y₀ := by simpa using hΘy 1
  refine ⟨Φ, hx, by rw [hΦx, hΨc, comp_apply, hΘ₀], hΦG, hΦσ, fun a ↦ ?_⟩
  have h1 := hΘ1 1
  rw [one_smul] at h1
  rw [hΦd, hΨd y₀, h1, hΘ₀]
  rfl


/-! ### Orbits with the same linear data -/

variable {K : Subgroup G} [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [DistribMulAction K EZ] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EZ) ∞ K EZ]

omit [I.Boundaryless] [CompactSpace G] [I₁.Boundaryless] [T2Space M₁] [I₂.Boundaryless]
  [T2Space M₂] [IsClosed (K : Set G)] [FiniteDimensional ℝ EZ] in
/-- A linear slice `L` at `x₁` composed with a linear isomorphism `A` matching the orbit directions
and the tangent representations of `K` is a linear slice at `x₂`. -/
private theorem isCompl_orbitTangent_comp {x₁ : M₁} {x₂ : M₂}
    {L : EZ →L[ℝ] TangentSpace I₁ x₁}
    (hLc : IsCompl ((InfinitesimalAction.fundamental I G I₁ M₁).orbitTangent x₁)
      (LinearMap.range L.toLinearMap))
    (hL : ∀ (k : K) (z : EZ), L (k • z) = mfderiv I₁ I₁ (fun y : M₁ ↦ (k : G) • y) x₁ (L z))
    (A : TangentSpace I₁ x₁ ≃L[ℝ] TangentSpace I₂ x₂)
    (hAK : ∀ (k : K) (v : TangentSpace I₁ x₁),
      A (mfderiv I₁ I₁ (fun y : M₁ ↦ (k : G) • y) x₁ v) =
        mfderiv I₂ I₂ (fun y : M₂ ↦ (k : G) • y) x₂ (A v))
    (hAG : ∀ ξ : GroupLieAlgebra I G, A (InfinitesimalAction.fundamental I G I₁ M₁ ξ x₁) =
      InfinitesimalAction.fundamental I G I₂ M₂ ξ x₂) :
    (InfinitesimalAction.fundamental I G I₂ M₂).isotropy x₂ =
        (InfinitesimalAction.fundamental I G I₁ M₁).isotropy x₁ ∧
      IsCompl ((InfinitesimalAction.fundamental I G I₂ M₂).orbitTangent x₂)
        (LinearMap.range ((A : TangentSpace I₁ x₁ →L[ℝ] TangentSpace I₂ x₂).comp L).toLinearMap) ∧
      ∀ (k : K) (z : EZ), (A : TangentSpace I₁ x₁ →L[ℝ] TangentSpace I₂ x₂).comp L (k • z) =
        mfderiv I₂ I₂ (fun y : M₂ ↦ (k : G) • y) x₂
          ((A : TangentSpace I₁ x₁ →L[ℝ] TangentSpace I₂ x₂).comp L z) := by
  refine ⟨?_, ?_, fun k z ↦ (congrArg A (hL k z)).trans (hAK k (L z))⟩
  · ext ξ
    simp only [InfinitesimalAction.mem_isotropy_iff, ← hAG, A.map_eq_zero_iff]
  · have horb : (InfinitesimalAction.fundamental I G I₂ M₂).orbitTangent x₂ =
        ((InfinitesimalAction.fundamental I G I₁ M₁).orbitTangent x₁).map
          A.toLinearEquiv.toLinearMap := by
      ext v
      simp only [InfinitesimalAction.mem_orbitTangent_iff, Submodule.mem_map, ← hAG]
      exact ⟨fun ⟨Z, hZ⟩ ↦ ⟨_, ⟨Z, rfl⟩, hZ⟩, fun ⟨_, ⟨Z, hZ⟩, h⟩ ↦ ⟨Z, hZ ▸ h⟩⟩
    have hr : LinearMap.range
          ((A : TangentSpace I₁ x₁ →L[ℝ] TangentSpace I₂ x₂).comp L).toLinearMap =
        (LinearMap.range L.toLinearMap).map A.toLinearEquiv.toLinearMap :=
      LinearMap.range_comp _ _
    rw [horb, hr]
    exact Submodule.isCompl_map A.toLinearEquiv hLc

omit [I.Boundaryless] [FiniteDimensional ℝ F] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G] in
variable (I K F EZ) in
include I F in
/-- The balanced product `G ×_K EZ` of a compact Lie group is Hausdorff and second countable. -/
private theorem t2Space_secondCountableTopology_balancedProduct :
    T2Space (BalancedProduct K K.RightTranslation EZ) ∧
      SecondCountableTopology (BalancedProduct K K.RightTranslation EZ) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology K.RightTranslation :=
    ChartedSpace.secondCountable_of_sigmaCompact H G
  have : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, F) ∞
  have : ContinuousSMul K EZ := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, EZ)) ∞
  exact ⟨t2Space_quotient_mulAction_of_properSMul, ContinuousConstSMul.secondCountableTopology⟩

omit [IsClosed (K : Set G)] in
/-- **Orbits with the same linear symplectic data have equivariantly symplectomorphic
neighbourhoods.** Let a compact Lie group `G` act smoothly on boundaryless Hausdorff manifolds
`M₁` and `M₂`, preserving closed two-forms `σ₁` and `σ₂`. Let `x₁ ∈ M₁` and `x₂ ∈ M₂` have the same
stabilizer `K`, with a Lie group structure of dimension `dim 𝔤_{x₁}`, let `σ₁` be nondegenerate
at `x₁`, and let
`L : Z → T_{x₁} M₁` be a linear slice at `x₁`: an injective linear map from a smooth
representation `Z` of `K`, intertwining the action of `K` on `Z` with its tangent representation,
whose range is a complement of the orbit tangent space `𝔤 · x₁`. Let
`A : T_{x₁} M₁ ≃ T_{x₂} M₂` be a linear isomorphism which sends `ξ_{M₁}(x₁)` to `ξ_{M₂}(x₂)`
for every `ξ ∈ 𝔤`, intertwines the tangent representations of `K`, and pulls `σ₂` back to `σ₁`.
Then there is a `G`-equivariant partial diffeomorphism `Φ` from a `G`-invariant neighbourhood of
`x₁` into `M₂`, with `Φ x₁ = x₂`, which pulls `σ₂` back to `σ₁` and whose differential at `x₁`
is `A`. -/
theorem exists_equivariant_partialDiffeomorph_mfderiv_eq {σ₁ : SmoothTwoForm I₁ M₁}
    {σ₂ : SmoothTwoForm I₂ M₂} (hσ₁ : σ₁.IsClosed) (hσ₂ : σ₂.IsClosed)
    (hG₁ : ∀ g : G, SmoothForm.mpullback (fun x : M₁ ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ₁ = σ₁)
    (hG₂ : ∀ g : G, SmoothForm.mpullback (fun x : M₂ ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ₂ = σ₂)
    {x₁ : M₁} {x₂ : M₂} (hnd : (σ₁.bilinFormAt x₁).Nondegenerate)
    (hK₁ : (K : Set G) = stabilizer G x₁) (hK₂ : (K : Set G) = stabilizer G x₂)
    (hF : finrank ℝ F = finrank ℝ ((InfinitesimalAction.fundamental I G I₁ M₁).isotropy x₁))
    (L : EZ →L[ℝ] TangentSpace I₁ x₁) (hLinj : Injective L)
    (hLc : IsCompl ((InfinitesimalAction.fundamental I G I₁ M₁).orbitTangent x₁)
      (LinearMap.range L.toLinearMap))
    (hL : ∀ (k : K) (z : EZ), L (k • z) = mfderiv I₁ I₁ (fun y : M₁ ↦ (k : G) • y) x₁ (L z))
    (A : TangentSpace I₁ x₁ ≃L[ℝ] TangentSpace I₂ x₂)
    (hAK : ∀ (k : K) (v : TangentSpace I₁ x₁),
      A (mfderiv I₁ I₁ (fun y : M₁ ↦ (k : G) • y) x₁ v) =
        mfderiv I₂ I₂ (fun y : M₂ ↦ (k : G) • y) x₂ (A v))
    (hAG : ∀ ξ : GroupLieAlgebra I G, A (InfinitesimalAction.fundamental I G I₁ M₁ ξ x₁) =
      InfinitesimalAction.fundamental I G I₂ M₂ ξ x₂)
    (hA : ∀ v w : TangentSpace I₁ x₁, σ₂.eval₂ x₂ (A v) (A w) = σ₁.eval₂ x₁ v w) :
    ∃ Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞, x₁ ∈ Φ.source ∧ Φ x₁ = x₂ ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      (∀ x ∈ Φ.source, ∀ v w : TangentSpace I₁ x,
        σ₂.eval₂ (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) = σ₁.eval₂ x v w) ∧
      ∀ v : TangentSpace I₁ x₁, mfderiv I₁ I₂ Φ x₁ v = A v := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M₁ := ContMDiffSMul.continuousSMul (I := I) (I' := I₁) ∞
  have : ContinuousSMul G M₂ := ContMDiffSMul.continuousSMul (I := I) (I' := I₂) ∞
  have : ProperSMul G M₁ := properSMul_of_compactSpace G M₁
  have : ProperSMul G M₂ := properSMul_of_compactSpace G M₂
  have : IsClosed (K : Set G) := hK₁ ▸ isClosed_stabilizer (continuous_id.smul continuous_const)
  -- Tubes `G ×_K V ≅ G • ι(V)` around both orbits, with the linear slices `L` and `A ∘ L`.
  obtain ⟨hiso, hL₂c, hL₂⟩ := isCompl_orbitTangent_comp hLc hL A hAK hAG
  obtain ⟨ι₁, V₁, Φ₁, hι₁, hι₁0, -, -, h0V₁, -, hΦ₁, hs₁, -, -, hd₁⟩ :=
    BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq hK₁ hF L hLinj hLc
      hL
  obtain ⟨ι₂, V₂, Φ₂, hι₂, hι₂0, -, -, h0V₂, -, hΦ₂, hs₂, -, -, hd₂⟩ :=
    BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq hK₂ (hiso ▸ hF) _
      (A.injective.comp hLinj) hL₂c hL₂
  -- Compare them on the balanced product `Y = G ×_K EZ`, along the orbit of `y₀ = [1, 0]`.
  let _ := BalancedProduct.rightTranslationChartedSpace K EZ I 𝓘(ℝ, EZ) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := EZ) (I := I)
    (IZ := 𝓘(ℝ, EZ)) (F := F)
  have := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := EZ) (I := I)
    (IZ := 𝓘(ℝ, EZ)) (F := F)
  obtain ⟨_, _⟩ := t2Space_secondCountableTopology_balancedProduct I K F EZ
  set y₀ : BalancedProduct K K.RightTranslation EZ :=
    BalancedProduct.mk K (K.toRightTranslation 1) 0 with hy₀
  have hx₁ : Φ₁ y₀ = x₁ := by rw [hΦ₁, BalancedProduct.liftRightTranslation_mk_one, hι₁0]
  have hx₂ : Φ₂ y₀ = x₂ := by rw [hΦ₂, BalancedProduct.liftRightTranslation_mk_one, hι₂0]
  have h₁ (g : G) : g • y₀ ∈ Φ₁.source := hs₁ ▸ ⟨g, 0, h0V₁, by simp [hy₀]⟩
  have h₂ (g : G) : g • y₀ ∈ Φ₂.source := hs₂ ▸ ⟨g, 0, h0V₂, by simp [hy₀]⟩
  -- The tubes have differentials `ξ_M(x₁) + L z` and `ξ_M(x₂) + A (L z)` on `dq (ξ, z)`, so
  -- `dΦ₂ = A ∘ dΦ₁` at `y₀`.
  have hq := BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K) (Z := EZ) (I := I)
    (IZ := 𝓘(ℝ, EZ)) (F := F)
  have hdA (a : TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) y₀) :
      mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) I₂ Φ₂ y₀ a =
        A (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) I₁ Φ₁ y₀ a) := by
    obtain ⟨p, rfl⟩ := hq.surjective_mfderiv (by simp) (K.toRightTranslation 1, 0) a
    exact (hd₂ p.1 p.2).trans (((congrArg₂ (· + ·) (hAG _).symm rfl).trans
      (map_add A _ _).symm).trans (congrArg A (hd₁ p.1 p.2).symm))
  obtain ⟨Φ, hx, hΦx, hΦG, hΦσ, hΦd⟩ := exists_partialDiffeomorph_of_eval₂_eq (I := I) hσ₁ hσ₂ hG₁
    hG₂ Φ₁ Φ₂ (by rw [hΦ₁]; exact BalancedProduct.contMDiff_liftRightTranslation hι₁)
    (by rw [hΦ₂]; exact BalancedProduct.contMDiff_liftRightTranslation hι₂)
    (by rw [hΦ₁]; exact BalancedProduct.liftRightTranslation_smul ι₁)
    (by rw [hΦ₂]; exact BalancedProduct.liftRightTranslation_smul ι₂) h₁ h₂ (hx₁ ▸ hnd)
    (fun a b ↦ by rw [hdA, hdA, hx₁, hx₂]; exact hA _ _)
  refine ⟨Φ, hx₁ ▸ hx, by rw [← hx₁, hΦx, hx₂], hΦG, hΦσ, ?_⟩
  rw [← hx₁]
  refine fun v ↦ ?_
  obtain ⟨a, rfl⟩ := (Φ₁.isInvertible_mfderiv (by simp) (by simpa using h₁ 1)).surjective v
  rw [hΦd, hdA]
  rfl

end TauCeti.SmoothTwoForm
