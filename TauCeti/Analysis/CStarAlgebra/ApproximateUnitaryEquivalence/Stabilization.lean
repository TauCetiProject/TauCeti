/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnitaryEquivalence.Sequential
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Projection
public import TauCeti.Analysis.Normed.Operator.Compact.Calkin
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation
import TauCeti.Analysis.OperatorIdeal.Family.SymmetricGauge.Compact

/-!
# Stabilization with unitaries of the minimal unitization

Approximate unitary equivalence with unitaries of `B⁺` passes to the stabilization with
unitaries of `(B ⊗min K)⁺`. The multiplier `u ⊗ 1` need not belong to this unitization. Instead
we apply the unitized corner map `b ↦ b ⊗ p` to each implementing unitary. It acts as
desired on elementary tensors supported in the corner of `p`. Taking finite-rank projections
converging strongly to the identity exhausts the compact operators in norm by compression
(`IsCompactOperator.tendsto_starProjection_comp_comp`).

The same argument applies to any second factor admitting a net of projections whose
compressions converge pointwise in norm. We use the finite-set formulation of approximate
unitary equivalence as in Rørdam, *Classification of nuclear, simple C*-algebras*,
Definition 1.1.15, with the implementing unitaries in the minimal unitization.
-/

public section

open Filter Topology
open scoped TensorProduct CStarAlgebra

namespace TauCeti.ApproximatelyUnitarilyEquivalent

open CStarTensorProduct MinTensorProduct Unitization

variable {A B D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] {φ ψ : A →⋆ₙₐ[ℂ] B}

private theorem tendsto_conj_tmulProjection {ι : Type*} {l : Filter ι}
    {u : ι → unitary (Unitization ℂ B)} {p : ι → D} (hp : ∀ i, IsStarProjection (p i))
    {b c : B} (hu : Tendsto (fun i ↦ (u i : Unitization ℂ B) * b * star (u i : Unitization ℂ B))
      l (𝓝 (c : Unitization ℂ B))) (d : D)
    (hd : Tendsto (fun i ↦ p i * d * p i) l (𝓝 d)) :
    let w i := starMap (tmulProjection (A := B) (hp i)) (u i)
    Tendsto (fun i ↦ w i * (of (minCStarTensorNorm B D) (b ⊗ₜ d) : MinTensorProduct B D) *
      star (w i)) l (𝓝 (inr (of (minCStarTensorNorm B D) (c ⊗ₜ d)))) := by
  intro w
  have hb : Tendsto (fun i ↦ (u i : Unitization ℂ B).conjStar b) l (𝓝 c) := by
    rw [(isometry_inr (𝕜 := ℂ)).isUniformInducing.isInducing.tendsto_nhds_iff]
    simpa only [Function.comp_def, inr_conjStar] using hu
  let e i := p i * d * p i
  have he : Tendsto (fun i ↦ inr (of (minCStarTensorNorm B D) (b ⊗ₜ e i)) :
      ι → Unitization ℂ (MinTensorProduct B D)) l (𝓝 (inr (of _ (b ⊗ₜ d)))) :=
    isometry_inr.continuous.continuousAt.tendsto.comp
      ((continuous_of_tmul.tendsto (b, d)).comp (tendsto_const_nhds.prodMk_nhds hd))
  -- On the compressed tensor conjugation acts on the first factor alone.
  have hc : Tendsto (fun i ↦ w i * inr (of _ (b ⊗ₜ e i)) * star (w i)) l
      (𝓝 (inr (of (minCStarTensorNorm B D) (c ⊗ₜ d)))) := by
    refine ((isometry_inr (𝕜 := ℂ)).continuous.continuousAt.tendsto.comp
      ((continuous_of_tmul.tendsto (c, d)).comp (hb.prodMk_nhds hd))).congr fun i ↦ ?_
    have hl : p i * e i = e i := by simp only [e, ← mul_assoc, (hp i).isIdempotentElem.eq]
    have hr : e i * p i = e i := by rw [mul_assoc (p i * d), (hp i).isIdempotentElem.eq]
    simp only [Function.comp_apply, w, ← inr_conjStar,
      (hp i).conjStar_starMap_tmulProjection _ b hl hr, e]
  -- Unitary conjugation preserves the compression error.
  refine hc.congr_dist ?_
  have hw (i) : w i ∈ unitary _ := Unitary.map_mem _ (u i).property
  refine (tendsto_iff_dist_tendsto_zero.mp he).congr fun i ↦ ?_
  simpa only [Unitary.conjStarAlgAut_apply] using
    ((StarAlgEquiv.isometry (Unitary.conjStarAlgAut ℂ _ ⟨w i, hw i⟩)).dist_eq
      (inr (of _ (b ⊗ₜ e i))) (inr (of _ (b ⊗ₜ d)))).symm

private theorem of_tendsto_unitization_minTensor {ι : Type*} {l : Filter ι} [l.NeBot]
    {p : ι → D} (hp : ∀ i, IsStarProjection (p i))
    (hd : ∀ d, Tendsto (fun i ↦ p i * d * p i) l (𝓝 d))
    (u : ι → unitary (Unitization ℂ B))
    (hu : ∀ a, Tendsto (fun i ↦ (u i : Unitization ℂ B) * φ a * star (u i : Unitization ℂ B))
      l (𝓝 (ψ a : Unitization ℂ B))) :
    ApproximatelyUnitarilyEquivalent
      ((inrNonUnitalStarAlgHom ℂ _).comp (MinTensorProduct.map φ (.id ℂ D)))
      ((inrNonUnitalStarAlgHom ℂ _).comp (MinTensorProduct.map ψ (.id ℂ D))) := by
  let w (i : ι) : unitary (Unitization ℂ (MinTensorProduct B D)) :=
    Unitary.map (StarMonoidHom.ofClass (starMap (tmulProjection (A := B) (hp i)))) (u i)
  let f := (inrNonUnitalStarAlgHom ℂ _).comp (MinTensorProduct.map φ (.id ℂ D))
  let g := (inrNonUnitalStarAlgHom ℂ _).comp (MinTensorProduct.map ψ (.id ℂ D))
  refine of_tendsto (l := l) w ?_
  let F i := (Unitary.conjStarAlgAut ℂ _ (w i)).toNonUnitalStarAlgHom.comp f
  suffices ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 (g x)) by
    simpa only [F, f, g, NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
      Unitary.conjStarAlgAut_apply] using this
  refine NonUnitalStarAlgHom.tendsto_of_tmul ?_
  intro a d
  simp only [F, f, g, NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_id, id_eq,
    StarAlgEquiv.toNonUnitalStarAlgHom_apply, Unitary.conjStarAlgAut_apply,
    map_of_tmul, inrNonUnitalStarAlgHom_apply]
  exact tendsto_conj_tmulProjection hp (hu a) d (hd d)

/-- Tensoring with the identity preserves approximate unitary equivalence in the minimal
unitization whenever the second factor admits norm approximation by projection corners. -/
theorem unitization_minTensor_of_tendsto
    (h : ApproximatelyUnitarilyEquivalent ((inrNonUnitalStarAlgHom ℂ B).comp φ)
      ((inrNonUnitalStarAlgHom ℂ B).comp ψ))
    {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → D} (hp : ∀ i, IsStarProjection (p i))
    (hd : ∀ d, Tendsto (fun i ↦ p i * d * p i) l (𝓝 d)) :
    ApproximatelyUnitarilyEquivalent
      ((inrNonUnitalStarAlgHom ℂ _).comp (MinTensorProduct.map φ (.id ℂ D)))
      ((inrNonUnitalStarAlgHom ℂ _).comp (MinTensorProduct.map ψ (.id ℂ D))) := by
  classical
  obtain ⟨u, hu⟩ := h.exists_unitary_net
  simp only [NonUnitalStarAlgHom.comp_apply, inrNonUnitalStarAlgHom_apply] at hu
  exact of_tendsto_unitization_minTensor (l := atTop ×ˢ l) (p := p ∘ Prod.snd)
    (fun i ↦ hp i.2) (fun d ↦ (hd d).comp tendsto_snd) (u ∘ Prod.fst)
    (fun a ↦ (hu a).comp tendsto_fst)

/-- Stabilization by the compact operators on any complex Hilbert space preserves
approximate unitary equivalence with unitaries in the minimal unitization. -/
theorem unitization_stabilization
    (h : ApproximatelyUnitarilyEquivalent ((inrNonUnitalStarAlgHom ℂ B).comp φ)
      ((inrNonUnitalStarAlgHom ℂ B).comp ψ))
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    ApproximatelyUnitarilyEquivalent
      ((inrNonUnitalStarAlgHom ℂ _).comp
        (MinTensorProduct.map φ (.id ℂ (compactOperatorIdeal ℂ H))))
      ((inrNonUnitalStarAlgHom ℂ _).comp
        (MinTensorProduct.map ψ (.id ℂ (compactOperatorIdeal ℂ H)))) := by
  classical
  refine h.unitization_minTensor_of_tendsto (l := atTop)
    (fun s : Finset H ↦ (Submodule.span ℂ (s : Set H)).isStarProjection_compactStarProjection
      inferInstance) fun d ↦ ?_
  rw [tendsto_subtype_rng]
  simp only [MulMemClass.coe_mul,
    Submodule.coe_compactStarProjection, ContinuousLinearMap.mul_def]
  exact (mem_compactOperatorIdeal.mp d.property).tendsto_starProjection_comp_comp
    tendsto_starProjection_span_finset_atTop tendsto_starProjection_span_finset_atTop

end TauCeti.ApproximatelyUnitarilyEquivalent
