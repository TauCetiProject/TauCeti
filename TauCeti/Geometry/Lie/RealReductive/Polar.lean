/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Analysis.Calculus.ContDiff.Star
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Topology

/-!
# The global Cartan decomposition of a real reductive group

Let `θ` be a Cartan involution of a real Lie group `G` (`TauCeti.Lie.CartanInvolution`), `K = G^θ`
its fixed subgroup and `𝔭` the `-1`-eigenspace of `dθ` in the Lie algebra of `G`. This file proves
the **global Cartan decomposition**: `(k, X) ↦ k * exp X` is

* a bijection from `K × 𝔭` onto `G`, that is, every `g : G` is `k * exp X` for a unique `k` with
  `θ k = k` and a unique `X` with `dθ X = -X` (`TauCeti.Lie.cartan_polar_decomposition`);
* a homeomorphism (`TauCeti.Lie.CartanInvolution.cartanHomeomorph`);
* a diffeomorphism (`TauCeti.Lie.CartanInvolution.cartanDiffeomorph`), for any smooth structure on
  `K` for which the inclusion `K → G` is a smooth embedding, such as the one of the
  closed-subgroup theorem (`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`).

It follows that elements of `𝔭` with commuting exponentials commute
(`TauCeti.Lie.CartanInvolution.lie_eq_zero_of_commute_lieExp`).

As `K` is compact, `G` has finitely many connected components
(`TauCeti.Lie.CartanInvolution.finite_quotient_connectedComponentOfOne`).

The homeomorphism is the Cartan decomposition `K × 𝔭_H ≃ₜ G` of the matrix-cover model, read through
the identification of `𝔭` with `𝔭_H` by the differential of the covering homomorphism
(`TauCeti.FiniteCartanMatrixModel.cartanPEquiv`). For the smoothness of the inverse, the
`𝔭`-coordinate of `g` is a linear function of the symmetric coordinate `log √(π(g)ᵀ π(g))` of
`π(g) ∈ GL(N, ℝ)`, which is smooth, and `k = g * exp (-X)`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 3.
-/

public section

noncomputable section

open Manifold Matrix.GeneralLinearGroup

open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

namespace CartanInvolution

variable (D : CartanInvolution I G)

/-- **The global Cartan decomposition**: `(k, X) ↦ k * exp X` is a homeomorphism from `K × 𝔭`
onto `G`. -/
def cartanHomeomorph : D.fixedSubgroup × D.differential.cartanP ≃ₜ G :=
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  ((Homeomorph.setCongr (congrArg _ D.fixedSubgroup_eq_compactSubgroup)).prodCongr
    (FiniteCartanMatrixModel.cartanPEquiv D.map_θ).toContinuousLinearEquiv.toHomeomorph).trans
      D.model.cartanHomeomorph

/-- The Cartan decomposition sends `(k, X)` to `k * exp X`. -/
@[simp]
theorem cartanHomeomorph_apply (p : D.fixedSubgroup × D.differential.cartanP) :
    D.cartanHomeomorph p = p.1 * lieExp (p.2 : LeftInvariantDerivation I G) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  exact (D.model.cartanHomeomorph_apply _).trans
    (congrArg _ (FiniteCartanMatrixModel.coverExp_cartanPEquiv D.map_θ p.2))

omit [T2Space G] in
include D in
/-- A Lie group with a Cartan involution is σ-compact, since it is homeomorphic to `K × 𝔭`. -/
theorem sigmaCompactSpace : SigmaCompactSpace G := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  rw [← isSigmaCompact_univ_iff, ← D.cartanHomeomorph.surjective.range_eq]
  exact isSigmaCompact_range D.cartanHomeomorph.continuous

omit [T2Space G] in
include D in
/-- A Lie group with a Cartan involution is second countable, since it is σ-compact. -/
theorem secondCountableTopology : SecondCountableTopology G :=
  have := D.sigmaCompactSpace
  have := I.secondCountableTopology
  ChartedSpace.secondCountable_of_sigmaCompact H G

omit [T2Space G] in
include D in
/-- **A real reductive group has finitely many connected components**: the quotient of `G` by its
identity component is finite. -/
theorem finite_quotient_connectedComponentOfOne [IsTopologicalGroup G] :
    Finite (G ⧸ Subgroup.connectedComponentOfOne G) := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  have := I.locallyPathConnectedSpace_of_chartedSpace G
  -- By the Cartan decomposition `G = K exp 𝔭`, every component meets the compact subgroup `K`.
  have hsurj : Function.Surjective fun k : D.fixedSubgroup ↦
      (k : G ⧸ Subgroup.connectedComponentOfOne G) := fun x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨⟨k, X⟩, rfl⟩ := D.cartanHomeomorph.surjective g
    refine ⟨k, QuotientGroup.eq.2 ?_⟩
    rw [cartanHomeomorph_apply, inv_mul_cancel_left]
    exact lieExp_mem_connectedComponent_one _
  have := hsurj.compactSpace (QuotientGroup.continuous_mk.comp continuous_subtypeVal)
  exact finite_of_compact_of_discrete

/-- The Cartan involution sends `k * exp X` to `k * (exp X)⁻¹`, for `k ∈ K` and `X ∈ 𝔭`. -/
theorem θ_cartanHomeomorph (p : D.fixedSubgroup × D.differential.cartanP) :
    D.θ (D.cartanHomeomorph p) = p.1 * (lieExp (p.2 : LeftInvariantDerivation I G))⁻¹ := by
  rw [cartanHomeomorph_apply, map_mul, D.mem_fixedSubgroup.1 p.1.property,
    D.θ_lieExp_of_mem_cartanP p.2.property]

/-- The exponential is injective on `𝔭`. -/
theorem injOn_lieExp_cartanP :
    Set.InjOn (lieExp (I := I) (G := G)) D.differential.cartanP := fun X hX Y hY h ↦ by
  have := D.cartanHomeomorph.injective (a₁ := (1, ⟨X, hX⟩)) (a₂ := (1, ⟨Y, hY⟩)) (by simp [h])
  exact congrArg Subtype.val (Prod.ext_iff.1 this).2

/-- The matrix of the `𝔭`-coordinate of `g` is the symmetric coordinate of `π g` in the Cartan
decomposition of `GL(N, ℝ)`. -/
private theorem lieHom_cartanHomeomorph_symm_snd (g : G) :
    D.model.lieHom I ((D.cartanHomeomorph.symm g).2 : LeftInvariantDerivation I G) =
      (((Matrix.GeneralLinearGroup.cartanHomeomorph (Fin D.model.N) ℝ).symm (D.model.toGL g)).2 :
        Matrix (Fin D.model.N) (Fin D.model.N) ℝ) := by
  set p := D.cartanHomeomorph.symm g
  -- `π g = π k * exp (dπ X)`, with `π k` orthogonal and `dπ X` symmetric.
  have hk : (D.model.π p.1 : GL (Fin D.model.N) ℝ) ∈ unitarySubgroup (GL (Fin D.model.N) ℝ) :=
    (D.model.mem_compactSubgroup_iff.1
      (D.fixedSubgroup_eq_compactSubgroup ▸ p.1.property))
  have hX : IsSelfAdjoint (D.model.lieHom I (p.2 : LeftInvariantDerivation I G)) :=
    (Subgroup.mem_hermitianLieSubmodule.1
      ((FiniteCartanMatrixModel.mem_cartanP_lieEquiv_iff D.map_θ).1 p.2.property)).1
  have hg : D.model.toGL g = Matrix.GeneralLinearGroup.cartanHomeomorph (Fin D.model.N) ℝ
      (unitarySubgroupUnitsEquiv ⟨_, hk⟩, ⟨_, selfAdjoint.mem_iff.2 (isSelfAdjoint_iff.1 hX)⟩) := by
    have hmul : D.model.π g =
        D.model.π p.1 * D.model.π (lieExp (p.2 : LeftInvariantDerivation I G)) := by
      rw [← map_mul, ← cartanHomeomorph_apply, Homeomorph.apply_symm_apply]
    refine Units.ext ?_
    rw [Matrix.GeneralLinearGroup.val_cartanHomeomorph_apply, D.model.exp_lieHom,
      FiniteCartanMatrixModel.toGL_apply, hmul, Subgroup.coe_mul, Units.val_mul,
      unitarySubgroupUnitsEquiv_apply_coe]
  rw [hg, Homeomorph.symm_apply_apply]

/-- The `K`-coordinate of `g` is `g * (exp X)⁻¹`, for `X` the `𝔭`-coordinate. -/
theorem coe_cartanHomeomorph_symm_apply_fst (g : G) :
    ((D.cartanHomeomorph.symm g).1 : G) =
      g * (lieExp ((D.cartanHomeomorph.symm g).2 : LeftInvariantDerivation I G))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← cartanHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- The `𝔭`-coordinate of the Cartan decomposition is a smooth function: `dπ` is injective and
linear on `𝔭`, so the coordinate is a linear function of the symmetric coordinate of `π g` in
`GL(N, ℝ)`. -/
theorem contMDiff_cartanHomeomorph_symm_snd :
    ContMDiff I 𝓘(ℝ, D.differential.cartanP) ∞ fun g ↦ (D.cartanHomeomorph.symm g).2 := by
  let L : D.differential.cartanP →ₗ[ℝ] Matrix (Fin D.model.N) (Fin D.model.N) ℝ :=
    (D.model.lieHom I : LeftInvariantDerivation I G →ₗ[ℝ] _) ∘ₗ D.differential.cartanP.subtype
  obtain ⟨R, hR⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2
    (D.model.lieHom_injective.comp Subtype.val_injective))
  have hπ : ContMDiff I 𝓘(ℝ, Matrix (Fin D.model.N) (Fin D.model.N) ℝ) ∞ D.model.toGL :=
    contMDiff_of_continuous_monoidHom _ D.model.toGL.continuous
  refine (R.toContinuousLinearMap.contDiff.contMDiff.comp
    ((selfAdjoint.contDiff_subtype_val ℝ).contMDiff.comp (contMDiff_snd.comp
      ((cartanDiffeomorph (Fin D.model.N) ℝ).symm.contMDiff.comp hπ)))).congr fun g ↦ ?_
  refine (LinearMap.congr_fun hR _).symm.trans (congrArg R ?_)
  exact (D.lieHom_cartanHomeomorph_symm_snd g).trans
    ((Matrix.GeneralLinearGroup.coe_cartanHomeomorph_symm_apply_snd _).trans
      (coe_cartanDiffeomorph_symm_apply_snd _).symm)

/-- `g ↦ g * (exp X)⁻¹`, for `X` the `𝔭`-coordinate of `g`, is smooth. -/
private theorem contMDiff_mul_inv_lieExp :
    ContMDiff I I ∞ fun g ↦
      g * (lieExp ((D.cartanHomeomorph.symm g).2 : LeftInvariantDerivation I G))⁻¹ :=
  contMDiff_id.mul ((contMDiff_lieExp.comp
    (D.differential.cartanP.subtypeL.contDiff.contMDiff.comp
      D.contMDiff_cartanHomeomorph_symm_snd)).inv)

section Smooth

variable {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK D.fixedSubgroup]

/-- `(k, X) ↦ k * exp X` is smooth on `K × 𝔭`. -/
private theorem contMDiff_mul_lieExp
    (hK : ContMDiff IK I ∞ (Subtype.val : D.fixedSubgroup → G)) :
    ContMDiff (IK.prod 𝓘(ℝ, D.differential.cartanP)) I ∞
      fun p : D.fixedSubgroup × D.differential.cartanP ↦
        (p.1 : G) * lieExp (p.2 : LeftInvariantDerivation I G) :=
  (hK.comp contMDiff_fst).mul (contMDiff_lieExp.comp
    (D.differential.cartanP.subtypeL.contDiff.contMDiff.comp contMDiff_snd))

/-- **The smooth global Cartan decomposition**: `(k, X) ↦ k * exp X` is a diffeomorphism from
`K × 𝔭` onto `G`, for any smooth structure on `K` for which the inclusion `K → G` is a smooth
embedding. -/
def cartanDiffeomorph (hK : IsSmoothEmbedding IK I ∞ (Subtype.val : D.fixedSubgroup → G)) :
    (D.fixedSubgroup × D.differential.cartanP)
      ≃ₘ^∞⟮IK.prod 𝓘(ℝ, D.differential.cartanP), I⟯ G where
  toEquiv := D.cartanHomeomorph.toEquiv
  contMDiff_toFun := (D.contMDiff_mul_lieExp hK.contMDiff).congr D.cartanHomeomorph_apply
  contMDiff_invFun :=
    (hK.contMDiff_iff_comp.2 ((D.contMDiff_mul_inv_lieExp).congr
      D.coe_cartanHomeomorph_symm_apply_fst)).prodMk D.contMDiff_cartanHomeomorph_symm_snd

@[simp]
theorem coe_cartanDiffeomorph
    (hK : IsSmoothEmbedding IK I ∞ (Subtype.val : D.fixedSubgroup → G)) :
    ⇑(D.cartanDiffeomorph hK) = D.cartanHomeomorph :=
  (rfl)

@[simp]
theorem coe_cartanDiffeomorph_symm
    (hK : IsSmoothEmbedding IK I ∞ (Subtype.val : D.fixedSubgroup → G)) :
    ⇑(D.cartanDiffeomorph hK).symm = D.cartanHomeomorph.symm :=
  (rfl)

end Smooth

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- If `exp X` and `exp Y` commute, for `X` and `Y` in the `-1`-eigenspace `𝔭` of a Cartan
involution, then `X` and `Y` commute. -/
theorem lie_eq_zero_of_commute_lieExp
    {X Y : LeftInvariantDerivation I G} (hX : X ∈ D.differential.cartanP)
    (hY : Y ∈ D.differential.cartanP) (h : Commute (lieExp (I := I) X) (lieExp (I := I) Y)) :
    ⁅X, Y⁆ = 0 := by
  -- In the matrix model `X` and `Y` are symmetric, and a symmetric matrix commutes with
  -- everything that commutes with its exponential.
  have hXs := Matrix.isHermitian_iff_isSelfAdjoint.2
    (D.mem_cartanP_differential_iff_isSelfAdjoint.1 hX)
  have hYs := Matrix.isHermitian_iff_isSelfAdjoint.2
    (D.mem_cartanP_differential_iff_isSelfAdjoint.1 hY)
  have hexp : Commute (NormedSpace.exp (D.model.lieHom I X))
      (NormedSpace.exp (D.model.lieHom I Y)) := by
    rw [commute_iff_eq, FiniteCartanMatrixModel.exp_lieHom, FiniteCartanMatrixModel.exp_lieHom,
      ← Units.val_mul, ← Units.val_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul, ← map_mul,
      ← map_mul, h.eq]
  have hc : Commute (D.model.lieHom I X) (D.model.lieHom I Y) :=
    (hXs.commute_exp_iff.1 (hYs.commute_exp_iff.1 hexp).symm).symm
  apply D.model.lieHom_injective (I := I)
  rw [LieHom.map_lie, map_zero, LieRing.of_associative_ring_bracket, hc.eq, sub_self]

end CartanInvolution

/-- **The global Cartan (polar) decomposition** `G = K · exp 𝔭` of a real reductive group: for a
Cartan involution `θ`, every `g : G` is `k * exp X` for a unique `k` with `θ k = k` and a unique
`X` in the Lie algebra with `dθ X = -X`. -/
theorem cartan_polar_decomposition (D : CartanInvolution I G) (g : G) :
    ∃! p : {k : G // D.θ k = k} ×
        {X : LeftInvariantDerivation I G //
          lieMap (⟨(D.θ : G →* G), D.contMDiff_θ⟩ : ContMDiffMonoidMorphism I I ∞ G G) X = -X},
      g = (p.1 : G) * lieExp (p.2 : LeftInvariantDerivation I G) := by
  have h (X : LeftInvariantDerivation I G) : X ∈ D.differential.cartanP ↔
      lieMap (⟨(D.θ : G →* G), D.contMDiff_θ⟩ : ContMDiffMonoidMorphism I I ∞ G G) X = -X := by
    rw [LieEquiv.mem_cartanP, D.differential_apply]
  have hbij := (((Equiv.subtypeEquivRight fun _ ↦ D.mem_fixedSubgroup).prodCongr
    (Equiv.subtypeEquivRight h)).symm.trans D.cartanHomeomorph.toEquiv).bijective
  refine (existsUnique_congr fun p ↦ ?_).1 (hbij.existsUnique g)
  rw [eq_comm]
  exact Eq.congr_right (D.cartanHomeomorph_apply _)

end TauCeti.Lie
