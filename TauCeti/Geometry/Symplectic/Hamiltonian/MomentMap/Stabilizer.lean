/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.LocallyFree
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Level
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
import TauCeti.Geometry.Manifold.GroupAction.IdentityPrinciple
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Critical
import TauCeti.Geometry.Symplectic.Manifold.Invariants
import TauCeti.Geometry.Symplectic.WeightDecomposition.Torus
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# Stabilizers of a symplectic toric manifold are subtori

Let a compact commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ : M → 𝔤*`, and suppose that `dim M = 2 dim G`. So `(M, σ, μ)` is a symplectic
toric manifold; the results below only use `dim M ≤ 2 dim G`. This file proves that the
stabilizer `G_x` of every point is the image of the isotropy algebra `𝔤_x = {ξ | ξ_M(x) = 0}`
under the exponential map
(`TauCeti.SmoothTwoForm.IsMomentMap.coe_stabilizer_eq_image_mulInvariantExp`). In particular it
is connected (`TauCeti.SmoothTwoForm.IsMomentMap.isConnected_stabilizer`): the stabilizers of a
symplectic toric manifold are subtori of `G`. Consequently an equivariant map `φ` into `M` whose
differential at `y` is injective, such as a symplectic map, has `G_y = G_{φ y}`
(`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_of_map_smul`): both are the exponential of the
same isotropy algebra. The case `𝔤_x = 0` is the freeness of the action at
locally free points (`TauCeti.SmoothTwoForm.IsMomentMap.stabilizer_eq_bot_of_isotropy_eq_bot`).

The argument is linear algebra on `T_x M`, where `n = dim G`, `2n = dim M` and `k = dim 𝔤_x`.

* **Weights.** The compact commutative group `G_x` acts on `(T_x M, σ_x)` by the differentials
  `ρ(g) = dg_x`. By the weight decomposition
  (`TauCeti.SymplecticForm.exists_isDarbouxBasis_forall_apply_eq`) there are a Darboux basis
  `(q₁, p₁, …, qₙ, pₙ)` and continuous characters `χⱼ : G_x → S¹` such that `ρ(g)` rotates each
  plane `span(qⱼ, pⱼ)` by `χⱼ(g)`. The action is effective and `G_x` is compact, so an element of
  `G_x` with `dg_x = 1` is `1` (`TauCeti.eq_one_of_mfderiv_eq_id`): the representation `ρ` is
  faithful, and an element of `G_x` is determined by its characters `χⱼ(g)`.
* **At most `k` weights are nontrivial.** Let `s` be the set of indices `j` with `χⱼ ≠ 1`. The orbit
  tangent space `W = 𝔤 · x` has dimension `n - k`, is isotropic, and is fixed by `G_x`, since `G`
  is commutative. A fixed vector has no component in the planes `span(qⱼ, pⱼ)`, `j ∈ s`, so these
  planes lie in the symplectic complement `W^σ` and meet `W` only in `0`. Counting dimensions in
  `W ⊕ ⨁_{j ∈ s} span(qⱼ, pⱼ) ⊆ W^σ` gives `(n - k) + 2 |s| ≤ 2n - (n - k)`, that is `|s| ≤ k`
  (`TauCeti.SymplecticForm.IsDarbouxBasis.finrank_add_card_le`).
* **Connectedness.** By the closed-subgroup theorem `G_x` is a compact Lie group, whose Lie
  algebra is `𝔤_x` (`TauCeti.Lie.lieSubalgebraOfSubgroup_stabilizer`), and it acts faithfully on
  `(T_x M, σ_x)` fixing the isotropic subspace `W`, with `dim M ≤ 2 (dim W + dim G_x)`. So the
  nontrivial characters `χⱼ` map `G_x` bijectively onto a torus
  (`TauCeti.SymplecticForm.exists_isDarbouxBasis_bijective_pi`), and `G_x` is connected
  (`ContinuousMonoidHom.connectedSpace_of_bijective_pi`).
* **Exponentials.** A closed connected commutative subgroup is the exponential image of its Lie
  algebra (`TauCeti.Lie.image_lieExp_lieSubalgebraOfSubgroup_of_isPreconnected`), so
  `G_x = exp(𝔤_x)`.

This is the subtorus part of the face and isotropy dictionary of a symplectic toric manifold.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `card_le_finrank_isotropy`: in a weight decomposition of `(T_x M, σ_x)` for `G_x`, at most
  `dim 𝔤_x` characters are nontrivial.
* `exists_mem_isotropy_mulInvariantExp_eq_of_mem_stabilizer`: every element of `G_x` is `exp ξ`
  for some `ξ ∈ 𝔤_x`.
* `coe_stabilizer_eq_image_mulInvariantExp`: `G_x = exp(𝔤_x)`.
* `isConnected_stabilizer`: the stabilizers of a symplectic toric manifold are connected.
* `stabilizer_eq_of_map_smul`: an equivariant map with injective differential at `y` into a
  symplectic toric manifold does not change the stabilizer of `y`.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 27–29.
-/

public section

noncomputable section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

/-! ### The weights of the isotropy representation -/

section Toric

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [I'.Boundaryless] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] in
/-- The differentials `dg_x` of the stabilizer of `x` in the commutative group `G` fix the orbit
tangent space `𝔤 · x` pointwise. -/
private theorem tangentRepresentation_apply_of_mem_orbitTangent {x : M}
    (hd : ∀ g ∈ MulAction.stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
    (g : MulAction.stabilizer G x) {w : E'}
    (hw : w ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent x) :
    (tangentRepresentation hd g : E' →L[ℝ] E') w = w := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  obtain ⟨ξ, rfl⟩ := (InfinitesimalAction.mem_orbitTangent_iff _ x).1 hw
  simp only [InfinitesimalAction.fundamental_apply, tangentRepresentation_fundamentalVectorField,
    Lie.adjointContinuousLinearMap_eq_id, ContinuousLinearMap.id_apply]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space M] in
/-- **At most `dim 𝔤_x` weights are nontrivial.** On a symplectic toric manifold, let the
differentials `dg_x` of the stabilizer of `x` rotate every plane `span(qⱼ, pⱼ)` of a Darboux basis
of `(T_x M, σ_x)` by a character `χⱼ`. If every `χⱼ`, `j ∈ s`, is nontrivial, then
`|s| ≤ dim 𝔤_x`. -/
theorem card_le_finrank_isotropy
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M}
    (hd : ∀ g ∈ MulAction.stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x)
    {n : ℕ} {b : Basis (Fin n × Fin 2) ℝ E'} {χ : Fin n → MulAction.stabilizer G x →ₜ* Circle}
    (hb : (hσ.isNondegenerate.symplecticFormAt x).IsDarbouxBasis b)
    (hrot : ∀ g k, (tangentRepresentation hd g : E' →L[ℝ] E') (b (k, 0)) =
      (χ k g : ℂ).re • b (k, 0) + (χ k g : ℂ).im • b (k, 1) ∧
      (tangentRepresentation hd g : E' →L[ℝ] E') (b (k, 1)) =
        -(χ k g : ℂ).im • b (k, 0) + (χ k g : ℂ).re • b (k, 1))
    {s : Finset (Fin n)} (hs : ∀ k ∈ s, ∃ g, (χ k g : ℂ) ≠ 1) :
    s.card ≤ finrank ℝ ((InfinitesimalAction.fundamental I G I' M).isotropy x) := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  set a := InfinitesimalAction.fundamental I G I' M
  -- The orbit tangent space `W` is isotropic and fixed by the stabilizer.
  have hW := h.isIsotropic_orbitTangent hσ.isNondegenerate
    (h.momentCocycle_eq_zero_of_isLieAbelian hσ.isClosed x) (x := x)
  have hcard := hb.finrank_add_card_le (fun g ↦ (tangentRepresentation hd g : E' →L[ℝ] E'))
    (fun k g ↦ χ k g) hrot (W := a.orbitTangent x) hW
    (fun g _ hw ↦ tangentRepresentation_apply_of_mem_orbitTangent hd g hw) hs
  -- `dim W = dim G - dim 𝔤_x` and `dim M ≤ 2 dim G`.
  have hW' := a.finrank_orbitTangent_add_finrank_isotropy x
  rw [finrank_tangentSpace (I := I) (1 : G)] at hW'
  have hn := finrank_eq_card_basis b
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hn
  omega

/-! ### Stabilizers are subtori -/

/-- **Stabilizers of a symplectic toric manifold are exponentials of isotropy algebras.** Let a
compact commutative Lie group `G` act smoothly and effectively on a compact connected symplectic
manifold `(M, σ)` without boundary, preserving `σ`, with moment map `μ`, and with
`dim M ≤ 2 dim G`. Every element `g` of the stabilizer of `x` is `exp ξ` for some `ξ` in the
isotropy algebra `𝔤_x`. -/
theorem exists_mem_isotropy_mulInvariantExp_eq_of_mem_stabilizer [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M} {g : G} (hg : g ∈ MulAction.stabilizer G x) :
    ∃ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, mulInvariantExp ξ = g := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : ContMDiffConstSMul I' ∞ G M := ⟨ContMDiffSMul.contMDiff_const_smul (I := I)⟩
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hGx : IsClosed (MulAction.stabilizer G x : Set G) :=
    isClosed_stabilizer (continuous_id.smul continuous_const)
  have : CompactSpace (MulAction.stabilizer G x) := isCompact_iff_compactSpace.1 hGx.isCompact
  have hd : ∀ g ∈ MulAction.stabilizer G x, MDifferentiableAt I' I' (fun y : M ↦ g • y) x :=
    fun g _ ↦ ContMDiffSMul.mdifferentiable_const_smul (I := I) (n := ∞) (by simp) g x
  -- `G_x` is a compact Lie group of dimension `dim 𝔤_x`.
  let dG := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hGx
  have := dG.finiteDimensional
  let _ := dG.chartedSpace
  have := dG.lieGroup
  have hF :
      finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I) (MulAction.stabilizer G x)).toSubmodule =
        finrank ℝ ((InfinitesimalAction.fundamental I G I' M).isotropy x) :=
    Lie.finrank_lieSubalgebraOfSubgroup_stabilizer (I' := I')
      (BoundarylessManifold.isInteriorPoint (M := G)) x
  -- `G_x` acts faithfully on `(T_x M, σ_x)`, fixing the isotropic orbit tangent space `𝔤 · x`.
  have hinj : Function.Injective (tangentRepresentation hd) :=
    (injective_iff_map_eq_one _).2 fun g hg ↦ Subtype.ext <|
      eq_one_of_mfderiv_eq_id I' I g.property (by
        rwa [tangentRepresentation_apply, ContinuousLinearMap.one_def] at hg)
  have hW := h.isIsotropic_orbitTangent hσ.isNondegenerate
    (h.momentCocycle_eq_zero_of_isLieAbelian hσ.isClosed x) (x := x)
  have hW' := (InfinitesimalAction.fundamental I G I' M).finrank_orbitTangent_add_finrank_isotropy x
  rw [finrank_tangentSpace (I := I) (1 : G)] at hW'
  -- By the weights of a faithful representation of complexity zero, `G_x` is connected.
  let ωx : SymplecticForm E' := hσ.isNondegenerate.symplecticFormAt x
  obtain ⟨_, _, χ, s, -, -, -, -, hbij⟩ := ωx.exists_isDarbouxBasis_bijective_pi
      𝓘(ℝ, (Lie.lieSubalgebraOfSubgroup (I := I) (MulAction.stabilizer G x)).toSubmodule)
      (tangentRepresentation hd) (continuous_tangentRepresentation I hd) hinj
      (fun g u v ↦
        hσ.isNondegenerate.symplecticFormAt_tangentRepresentation (fun g _ ↦ hG g) hd g u v)
      (W := (InfinitesimalAction.fundamental I G I' M).orbitTangent x) hW
      (fun g _ hw ↦ tangentRepresentation_apply_of_mem_orbitTangent hd g hw) (by
        -- `rfl`: `𝔤 · x` is the same subspace whether read in `T_x M` or in the model space `E'`.
        rw [hF]; exact hdim.trans_eq (by rw [← hW']; rfl))
  have : ConnectedSpace (MulAction.stabilizer G x) :=
    ContinuousMonoidHom.connectedSpace_of_bijective_pi (ψ := fun k : s ↦ χ k) hbij
  -- So `G_x` is the exponential image of its Lie algebra, which is `𝔤_x`.
  obtain ⟨X, hX, rfl⟩ := (Lie.image_lieExp_lieSubalgebraOfSubgroup_of_isPreconnected (I := I) hGx
    (isPreconnected_iff_preconnectedSpace.2 inferInstance)).symm.subset hg
  rw [SetLike.mem_coe, Lie.lieSubalgebraOfSubgroup_stabilizer (I' := I')
    (BoundarylessManifold.isInteriorPoint (M := G)) x, LieSubalgebra.mem_comap,
    LieEquiv.coe_toLieHom, leftInvariantDerivationLieEquivGroupLieAlgebra_apply] at hX
  exact ⟨_, hX, (lieExp_eq_mulInvariantExp X).symm⟩

/-- **Stabilizers of a symplectic toric manifold are subtori.** Let a compact commutative Lie group
`G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. The stabilizer of `x` is
the image of the isotropy algebra `𝔤_x` under the exponential map. -/
theorem coe_stabilizer_eq_image_mulInvariantExp [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (x : M) :
    (MulAction.stabilizer G x : Set G) =
      mulInvariantExp ''
        ((InfinitesimalAction.fundamental I G I' M).isotropy x : Set (GroupLieAlgebra I G)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  ext g
  refine ⟨fun hg ↦ h.exists_mem_isotropy_mulInvariantExp_eq_of_mem_stabilizer hσ hG hdim hg, ?_⟩
  rintro ⟨ξ, hξ, rfl⟩
  exact mulInvariantExp_mem_stabilizer ⟨ξ, hξ⟩

/-- **Stabilizers of a symplectic toric manifold are connected.** Let a compact commutative Lie
group `G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. The stabilizer of every
point is connected. -/
theorem isConnected_stabilizer [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (x : M) :
    IsConnected (MulAction.stabilizer G x : Set G) := by
  rw [h.coe_stabilizer_eq_image_mulInvariantExp hσ hG hdim x]
  -- The isotropy algebra is a linear subspace of `𝔤`, which is the model space `E`.
  let S : Submodule ℝ E := ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule
  exact (S.convex.isConnected ⟨0, S.zero_mem⟩).image _
    contMDiff_mulInvariantExp.continuous.continuousOn

/-- **Equivariant immersions into a symplectic toric manifold preserve stabilizers.** Let a compact
commutative Lie group `G` act smoothly and effectively on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. Let
`φ : X → M` be a `G`-equivariant map from a manifold with a smooth `G`-action, differentiable at
`y` with injective differential there, such as a symplectic map out of a nondegenerate form. Then
`y` and `φ y` have the same stabilizer. -/
theorem stabilizer_eq_of_map_smul [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {F HX : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace HX] {J : ModelWithCorners ℝ F HX}
    {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold J ∞ X] [MulAction G X]
    [ContMDiffSMul I J ∞ G X] {φ : X → M} {y : X}
    (hφ : MDifferentiableAt J I' φ y) (hφy : ∀ g : G, φ (g • y) = g • φ y)
    (hinj : Function.Injective (mfderiv J I' φ y)) :
    MulAction.stabilizer G y = MulAction.stabilizer G (φ y) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · rw [MulAction.mem_stabilizer_iff] at hg ⊢
    rw [← hφy, hg]
  -- An element of the stabilizer of `φ y` is `exp ξ` with `ξ_M(φ y) = 0`, so `ξ_X(y) = 0`.
  obtain ⟨ξ, hξ, rfl⟩ := h.exists_mem_isotropy_mulInvariantExp_eq_of_mem_stabilizer hσ hG hdim hg
  rw [← isotropy_fundamental_eq_of_map_smul hφ hφy hinj] at hξ
  exact mulInvariantExp_mem_stabilizer ⟨ξ, hξ⟩

end Toric

end IsMomentMap

end SmoothTwoForm

end TauCeti
