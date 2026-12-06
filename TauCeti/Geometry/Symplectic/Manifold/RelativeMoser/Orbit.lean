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
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Geometry.Symplectic.Manifold.PrescribedDerivative.Equivariant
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
  `x₂` (`TauCeti.isCompl_orbitTangent_range_comp`, `TauCeti.comp_smul_eq_mfderiv_smul_comp`),
  which gives a tube `Φ₂` around the orbit of `x₂`. At `y₀ = [1, 0]` the differential of
  `Φ₂` is `A` composed with that of `Φ₁`, so the two pulled back forms `Φ₁^* σ₁` and `Φ₂^* σ₂` on
  the balanced product agree at `y₀`.
* **Moser's argument along the orbit.** Both pulled back forms are invariant, so they agree, and
  `Φ₁^* σ₁` is nondegenerate, along the whole orbit of `y₀`, the image of the smooth embedding of
  the compact manifold `G ⧸ G_{y₀}`. The equivariant Moser correction of a partial diffeomorphism
  along a compact embedded submanifold
  (`TauCeti.SmoothTwoForm.exists_equivariant_diffeomorph_opens_mfderiv_eq_of_eval₂_eq`) turns `Φ₂`
  into an equivariant diffeomorphism `φ` between invariant open neighbourhoods of the orbit in the
  balanced product and of the orbit of `x₂`, with `φ^* σ₂ = Φ₁^* σ₁` and the same value and
  differential as `Φ₂` along the orbit. The required map is `Φ = φ ∘ Φ₁⁻¹`, restricted to the
  image of an invariant open neighbourhood of the orbit in the balanced product.

The linear slice `L` is taken as data, as in the tube theorem: the smooth representation `Z` of
`K` and the map `L` are those of a chosen model, such as the slice `𝔪* × V` of the local normal
form. Compactness of `G` is used for the invariant neighbourhoods and the averaging in Moser's
argument.

The Moser step is also available on its own, for a partial diffeomorphism `Ψ` from a manifold
with a closed invariant form `θ` which carries the forms into each other along a compact orbit
(`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq_of_eval₂_eq`): it is
corrected, without changing it to first order along the orbit, to an equivariant partial
diffeomorphism pulling the forms back into each other on its whole invariant source.

## Main results

* `TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq_of_eval₂_eq`: Moser's
  argument along a compact orbit, for an equivariant partial diffeomorphism matching the forms
  along that orbit.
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

/-! ### Comparing two equivariant maps from a common model -/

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

omit [FiniteDimensional ℝ E₂] [I₂.Boundaryless] [T2Space M₂] in
include I in
/-- **Moser's argument along an orbit.** Let `θ` be a closed invariant two-form on `Y`,
nondegenerate at `y₀`, and let `Ψ` be a partial diffeomorphism from `Y` into a manifold with a
closed invariant two-form `σ₂`, equivariant on its source, whose source contains the orbit of `y₀`
and whose differential carries `σ₂` to `θ` along that orbit. Then an equivariant diffeomorphism
`φ` between invariant open neighbourhoods of the orbits of `y₀` and `Ψ y₀` pulls `σ₂` back to `θ`
and agrees with `Ψ` to first order along the orbit. -/
private theorem exists_equivariant_diffeomorph_opens_of_eval₂_eq [SecondCountableTopology Y]
    {θ : SmoothTwoForm J Y} (hθ : θ.IsClosed)
    (hθG : ∀ g : G, mpullback J J (g • ·) θ.val = θ.val) {σ₂ : SmoothTwoForm I₂ M₂}
    (hσ₂ : σ₂.IsClosed) (hσ₂G : ∀ g : G, mpullback I₂ I₂ (g • ·) σ₂.val = σ₂.val)
    (Ψ : PartialDiffeomorph J I₂ Y M₂ ∞) {y₀ : Y} (hsrc : ∀ g : G, g • y₀ ∈ Ψ.source)
    (hΨG : ∀ (g : G) (y : Y), y ∈ Ψ.source → g • y ∈ Ψ.source → Ψ (g • y) = g • Ψ y)
    (hnd : (θ.bilinFormAt y₀).Nondegenerate)
    (heq : ∀ (g : G) (v w : TangentSpace J (g • y₀)),
      σ₂.eval₂ (Ψ (g • y₀)) (mfderiv J I₂ Ψ (g • y₀) v) (mfderiv J I₂ Ψ (g • y₀) w) =
        θ.eval₂ (g • y₀) v w) :
    ∃ (U₀ : Opens Y) (U₁ : Opens M₂) (φ : U₀ ≃ₘ⟮J, I₂⟯ U₁),
      (∀ g : G, ∃ h : g • y₀ ∈ U₀, (φ ⟨g • y₀, h⟩ : M₂) = Ψ (g • y₀) ∧
        ∀ v, mfderiv J I₂ φ ⟨g • y₀, h⟩ v = mfderiv J I₂ Ψ (g • y₀) v) ∧
      (∀ (a : G) (x : U₀), ∃ h : a • (x : Y) ∈ U₀, (φ ⟨a • (x : Y), h⟩ : M₂) = a • (φ x : M₂)) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : U₁ → M₂) contMDiff_subtypeVal σ₂) =
        SmoothForm.mpullback (Subtype.val : U₀ → Y) contMDiff_subtypeVal θ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G Y := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
  have : ProperSMul G Y := properSMul_of_compactSpace G Y
  have := ContMDiffSMul.contMDiffConstSMul I (I' := J) (G := G) (M := Y) (n := ∞)
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I₂) (G := G) (M := M₂) (n := ∞)
  -- The orbit of `y₀` is the image of the smooth embedding `[a] ↦ a • y₀` of `G ⧸ G_{y₀}`.
  have hcl : IsClosed (stabilizer G y₀ : Set G) :=
    isClosed_stabilizer (continuous_id.smul continuous_const)
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I hcl
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) hcl
  set f := SmoothEmbedding.ofIsSmoothEmbedding _
    (isSmoothEmbedding_ofQuotientStabilizer (I := I) (I' := J) hcl) with hf
  have hfa (a : G) : f a = a • y₀ := by simp [hf]
  have hfq (q : G ⧸ stabilizer G y₀) : ∃ a : G, f q = a • y₀ := by
    induction q using QuotientGroup.induction_on with
    | H a => exact ⟨a, hfa a⟩
  -- By invariance `θ` is nondegenerate along the whole orbit, so Moser's argument applies.
  obtain ⟨U₀, U₁, φ, hφ, hφG, hφσ⟩ := exists_equivariant_diffeomorph_opens_mfderiv_eq_of_eval₂_eq G
    I f (fun a q ↦ (hfq q).elim fun b hb ↦ ⟨((a * b : G) : G ⧸ stabilizer G y₀), by
      rw [hfa, hb, mul_smul]⟩) hθ hθG
    (fun q ↦ (hfq q).elim fun a ha ↦ ha ▸ (nondegenerate_bilinFormAt_smul_iff (g := a)
      (Subtype.ext ((SmoothForm.coe_mpullback _ _ _).trans (hθG a))) y₀).2 hnd)
    hσ₂ hσ₂G Ψ (fun q ↦ (hfq q).elim fun a ha ↦ ha ▸ hsrc a) hΨG
    fun q ↦ (hfq q).elim fun a ha ↦ by
      have h := heq a
      rw [← ha] at h
      exact h
  refine ⟨U₀, U₁, φ, fun g ↦ ?_, hφG, hφσ⟩
  have h := hφ ((g : G) : G ⧸ stabilizer G y₀)
  rw [hfa] at h
  exact h

omit [FiniteDimensional ℝ E₂] [I₂.Boundaryless] [T2Space M₂] in
include I in
/-- **Moser's argument along an orbit, for a partial diffeomorphism.** Let `θ` be a closed
invariant two-form on `Y`, nondegenerate at `y₀`, and let `Ψ` be a partial diffeomorphism from `Y`
into a manifold with a closed invariant two-form `σ₂`, equivariant on its source, whose source
contains the orbit of `y₀` and whose differential carries `σ₂` to `θ` at every point of that orbit.
Then there is a `G`-equivariant partial diffeomorphism `Φ` with invariant source containing the
orbit, which pulls `σ₂` back to `θ` on its whole source and agrees with `Ψ` to first order along
the orbit. -/
theorem exists_equivariant_partialDiffeomorph_mfderiv_eq_of_eval₂_eq [SecondCountableTopology Y]
    {θ : SmoothTwoForm J Y} (hθ : θ.IsClosed)
    (hθG : ∀ g : G, SmoothForm.mpullback (fun y : Y ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) θ = θ) {σ₂ : SmoothTwoForm I₂ M₂}
    (hσ₂ : σ₂.IsClosed) (hσ₂G : ∀ g : G, SmoothForm.mpullback (fun x : M₂ ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ₂ = σ₂)
    (Ψ : PartialDiffeomorph J I₂ Y M₂ ∞) {y₀ : Y} (hsrc : ∀ g : G, g • y₀ ∈ Ψ.source)
    (hΨG : ∀ (g : G) (y : Y), y ∈ Ψ.source → g • y ∈ Ψ.source → Ψ (g • y) = g • Ψ y)
    (hnd : (θ.bilinFormAt y₀).Nondegenerate)
    (heq : ∀ (g : G) (v w : TangentSpace J (g • y₀)),
      σ₂.eval₂ (Ψ (g • y₀)) (mfderiv J I₂ Ψ (g • y₀) v) (mfderiv J I₂ Ψ (g • y₀) w) =
        θ.eval₂ (g • y₀) v w) :
    ∃ Φ : PartialDiffeomorph J I₂ Y M₂ ∞,
      (∀ g : G, g • y₀ ∈ Φ.source ∧ Φ (g • y₀) = Ψ (g • y₀) ∧
        ∀ v, mfderiv J I₂ Φ (g • y₀) v = mfderiv J I₂ Ψ (g • y₀) v) ∧
      (∀ g : G, ∀ y ∈ Φ.source, g • y ∈ Φ.source ∧ Φ (g • y) = g • Φ y) ∧
      ∀ y ∈ Φ.source, ∀ v w : TangentSpace J y,
        σ₂.eval₂ (Φ y) (mfderiv J I₂ Φ y v) (mfderiv J I₂ Φ y w) = θ.eval₂ y v w := by
  obtain ⟨U₀, U₁, φ, hφ, hφG, hφσ⟩ := exists_equivariant_diffeomorph_opens_of_eval₂_eq (I := I) hθ
    (fun g ↦ (SmoothForm.coe_mpullback _ _ _).symm.trans (congrArg Subtype.val (hθG g))) hσ₂
    (fun g ↦ (SmoothForm.coe_mpullback _ _ _).symm.trans (congrArg Subtype.val (hσ₂G g))) Ψ hsrc
    hΨG hnd heq
  -- Read `φ` as a partial diffeomorphism `Φ` of `Y` into `M₂`, with source `U₀`.
  have h0 : y₀ ∈ U₀ := one_smul G y₀ ▸ (hφ 1).1
  set Φ := φ.toPartialDiffeomorph.liftOpens ⟨⟨_, h0⟩⟩ ⟨φ ⟨_, h0⟩⟩
  have hΦs : Φ.source = U₀ := by
    rw [PartialDiffeomorph.liftOpens_source]
    ext y
    exact ⟨fun ⟨z, _, hz⟩ ↦ hz ▸ z.property, fun hy ↦ ⟨⟨y, hy⟩, by simp, rfl⟩⟩
  have hΦ (y : Y) (hy : y ∈ U₀) : Φ y = φ ⟨y, hy⟩ :=
    (PartialDiffeomorph.liftOpens_apply_coe _ _ _ ⟨y, hy⟩).trans
      (by rw [Diffeomorph.coe_toPartialDiffeomorph])
  have hdΦ (y : Y) (hy : y ∈ U₀) (v : TangentSpace J y) :
      mfderiv J I₂ Φ y v = mfderiv J I₂ φ ⟨y, hy⟩ v :=
    (PartialDiffeomorph.mfderiv_liftOpens_apply_coe _ _ _ ⟨y, hy⟩ v).trans
      (by rw [Diffeomorph.coe_toPartialDiffeomorph])
  refine ⟨Φ, fun g ↦ ?_, fun g y hy ↦ ?_, fun y hy v w ↦ ?_⟩
  · obtain ⟨hg, hφg, hdφg⟩ := hφ g
    exact ⟨hΦs ▸ hg, (hΦ _ hg).trans hφg, fun v ↦ (hdΦ _ hg v).trans (hdφg v)⟩
  · rw [hΦs] at hy ⊢
    obtain ⟨hgy, hg⟩ := hφG g ⟨y, hy⟩
    exact ⟨hgy, by rw [hΦ _ hgy, hg, hΦ _ hy]⟩
  · rw [hΦs] at hy
    -- Evaluate `φ^* σ₂ = θ` at `y`, removing the inclusions of `U₀` and `U₁`.
    have h := congrArg (fun τ : SmoothTwoForm J U₀ ↦ τ.eval₂ ⟨y, hy⟩ v w) hφσ
    rw [hdΦ y hy, hdΦ y hy, hΦ y hy]
    exact (eval₂_mpullback_subtype_val _ _ _).symm.trans
      ((SmoothForm.eval₂_mpullback _ _ _ _ _ _).symm.trans
        (h.trans (eval₂_mpullback_subtype_val _ _ _)))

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
  have := ContMDiffSMul.contMDiffConstSMul I (I' := J) (G := G) (M := Y) (n := ∞)
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I₁) (G := G) (M := M₁) (n := ∞)
  have := ContMDiffSMul.contMDiffConstSMul I (I' := I₂) (G := G) (M := M₂) (n := ∞)
  have hinv := Φ₁.isInvertible_mfderiv (by simp) (by simpa using h₁ 1)
  -- Both pulled-back forms on `Y` are invariant, so they agree along the whole orbit of `y₀`.
  have hθG (g : G) := SmoothForm.mpullback_smul_mpullback_of_map_smul hΦ₁ (hΦ₁G g)
    ((SmoothForm.coe_mpullback _ _ _).symm.trans (congrArg Subtype.val (hG₁ g)))
  have hσ₂G (g : G) : mpullback I₂ I₂ (g • ·) σ₂.val = σ₂.val :=
    (SmoothForm.coe_mpullback _ _ _).symm.trans (congrArg Subtype.val (hG₂ g))
  have hθ₂G (g : G) := SmoothForm.mpullback_smul_mpullback_of_map_smul hΦ₂ (hΦ₂G g) (hσ₂G g)
  have heqg (g : G) : (SmoothForm.mpullback Φ₂ hΦ₂ σ₂).val (g • y₀) =
      (SmoothForm.mpullback Φ₁ hΦ₁ σ₁).val (g • y₀) :=
    sub_eq_zero.1 (RoughForm.apply_smul_eq_zero_of_mpullback_inv_smul_eq (g := g) (x := y₀)
      (γ := (SmoothForm.mpullback Φ₂ hΦ₂ σ₂).val - (SmoothForm.mpullback Φ₁ hΦ₁ σ₁).val)
      (by rw [map_sub, hθG, hθ₂G]) (sub_eq_zero.2 (SmoothBundleForm.apply_eq_of_eval₂_eq
        fun a b ↦ by rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback]; exact heq a b)))
  -- Moser's argument on `Y` corrects `Φ₂` to `Ψ` with `Ψ^* σ₂ = Φ₁^* σ₁`.
  obtain ⟨Ψ, hΨ0, hΨG, hΨσ⟩ := exists_equivariant_partialDiffeomorph_mfderiv_eq_of_eval₂_eq (I := I)
    (hσ₁.mpullback Φ₁ hΦ₁) (fun g ↦ Subtype.ext ((SmoothForm.coe_mpullback _ _ _).trans (hθG g)))
    hσ₂ hG₂ Φ₂ h₂ (fun a x _ _ ↦ hΦ₂G a x)
    ((nondegenerate_bilinFormAt_mpullback_iff hΦ₁ σ₁ ⟨hinv.injective, hinv.surjective⟩).2 hnd)
    fun g v w ↦ by
      rw [← SmoothForm.eval₂_mpullback (⇑Φ₂) hΦ₂, SmoothBundleForm.eval₂_apply,
        SmoothBundleForm.eval₂_apply, heqg g]
  -- Glue `Ψ ∘ Φ₁⁻¹` on the invariant core `W` of `Ψ.source ∩ Φ₁.source`.
  set W := (⟨Ψ.source ∩ Φ₁.source, Ψ.open_source.inter Φ₁.open_source⟩ : Opens Y).invariantCore G
  have hW {y} (hy : y ∈ W) : y ∈ Ψ.source ∧ y ∈ Φ₁.source := Opens.invariantCore_le G _ hy
  have hy₀W : y₀ ∈ W := Opens.mem_invariantCore.2 fun g ↦ ⟨(hΨ0 g).1, h₁ g⟩
  obtain ⟨Φ, hx, hΦx, hΦG, hΦσ, hΦd⟩ := exists_partialDiffeomorph_symm_trans (σ₁ := σ₁)
    (σ₂ := σ₂) Φ₁ Ψ W.isOpen (fun y hy ↦ (hW hy).2) (fun y hy ↦ (hW hy).1)
    (fun g y hy ↦ ⟨Opens.smul_mem_invariantCore hy g, hΦ₁G g y, (hΨG g y (hW hy).1).2⟩)
    (fun y hy a b ↦ (hΨσ y (hW hy).1 a b).trans (SmoothForm.eval₂_mpullback _ _ _ _ _ _)) hy₀W
  have h0 := hΨ0 1
  rw [one_smul] at h0
  exact ⟨Φ, hx, hΦx.trans h0.2.1, hΦG, hΦσ, fun a ↦ (hΦd a).trans (h0.2.2 a)⟩

/-! ### Orbits with the same linear data -/

variable {K : Subgroup G} [IsClosed (K : Set G)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F K]
  [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
  [DistribMulAction K EZ] [ContMDiffSMul 𝓘(ℝ, F) 𝓘(ℝ, EZ) ∞ K EZ]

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
  obtain ⟨ι₁, V₁, Φ₁, hι₁, hι₁0, -, -, h0V₁, -, hΦ₁, hs₁, -, -, hd₁⟩ :=
    BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq hK₁ hF L hLinj hLc
      hL
  obtain ⟨ι₂, V₂, Φ₂, hι₂, hι₂0, -, -, h0V₂, -, hΦ₂, hs₂, -, -, hd₂⟩ :=
    BalancedProduct.exists_partialDiffeomorph_liftRightTranslation_mfderiv_eq hK₂
      (isotropy_fundamental_eq_of_apply_fundamental_eq (A := A.toContinuousLinearMap) A.injective
        hAG ▸ hF) _ (A.injective.comp hLinj)
      (isCompl_orbitTangent_range_comp hLc hAG)
      (comp_smul_eq_mfderiv_smul_comp (A := A.toContinuousLinearMap) hL hAK)
  -- Compare them on the balanced product `Y = G ×_K EZ`, along the orbit of `y₀ = [1, 0]`.
  let _ := BalancedProduct.rightTranslationChartedSpace K EZ I 𝓘(ℝ, EZ) F
  have := BalancedProduct.isManifold_rightTranslation (K := K) (Z := EZ) (I := I)
    (IZ := 𝓘(ℝ, EZ)) (F := F)
  have := BalancedProduct.contMDiffSMul_rightTranslation (K := K) (Z := EZ) (I := I)
    (IZ := 𝓘(ℝ, EZ)) (F := F)
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  have : ContinuousSMul K EZ := ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, EZ)) ∞
  set y₀ : BalancedProduct K K.RightTranslation EZ :=
    BalancedProduct.mk K (K.toRightTranslation 1) 0 with hy₀
  have hx₁ : Φ₁ y₀ = x₁ := by rw [hΦ₁, BalancedProduct.liftRightTranslation_mk_one, hι₁0]
  have hx₂ : Φ₂ y₀ = x₂ := by rw [hΦ₂, BalancedProduct.liftRightTranslation_mk_one, hι₂0]
  have h₁ (g : G) : g • y₀ ∈ Φ₁.source := hs₁ ▸ ⟨g, 0, h0V₁, by simp [hy₀]⟩
  have h₂ (g : G) : g • y₀ ∈ Φ₂.source := hs₂ ▸ ⟨g, 0, h0V₂, by simp [hy₀]⟩
  -- On `dq (ξ, z)` the tubes have differentials `ξ_M(x₁) + L z` and `ξ_M(x₂) + A (L z)`.
  have hq := BalancedProduct.isSubmersion_quotientMk_rightTranslation (K := K) (Z := EZ) (I := I)
    (IZ := 𝓘(ℝ, EZ)) (F := F)
  have hdA (a : TangentSpace 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) y₀) :
      mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) I₂ Φ₂ y₀ a =
        A (mfderiv 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × EZ)) I₁ Φ₁ y₀ a) := by
    obtain ⟨⟨ξ, z⟩, rfl⟩ := hq.surjective_mfderiv (by simp) (K.toRightTranslation 1, 0) a
    have h : InfinitesimalAction.fundamental I G I₂ M₂ ξ x₂ + A (L z) =
        A (InfinitesimalAction.fundamental I G I₁ M₁ ξ x₁ + L z) := by rw [map_add, hAG ξ]
    exact (hd₂ ξ z).trans (h.trans (congrArg A (hd₁ ξ z).symm))
  obtain ⟨Φ, hx, hΦx, hΦG, hΦσ, hΦd⟩ := exists_partialDiffeomorph_of_eval₂_eq (I := I) hσ₁ hσ₂ hG₁
    hG₂ Φ₁ Φ₂ (by rw [hΦ₁]; exact BalancedProduct.contMDiff_liftRightTranslation hι₁)
    (by rw [hΦ₂]; exact BalancedProduct.contMDiff_liftRightTranslation hι₂)
    (by rw [hΦ₁]; exact BalancedProduct.liftRightTranslation_smul ι₁)
    (by rw [hΦ₂]; exact BalancedProduct.liftRightTranslation_smul ι₂) h₁ h₂ (hx₁ ▸ hnd)
    (fun a b ↦ by rw [hdA, hdA, hx₁, hx₂]; exact hA _ _)
  rw [← hx₁]
  refine ⟨Φ, hx, by rw [hΦx, hx₂], hΦG, hΦσ, fun v ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (Φ₁.isInvertible_mfderiv (by simp) (by simpa using h₁ 1)).surjective v
  exact (hΦd a).trans (hdA a)

end TauCeti.SmoothTwoForm
