/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnitaryEquivalence.Asymptotic
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Multiplier

/-!
# Stabilization of approximate and asymptotic unitary equivalence

Both equivalences are preserved by taking minimal tensor products of maps. In particular,
tensoring with the identity of the compact operators preserves both relations, with
implementing unitaries in the multiplier algebra of the stabilization. No separability or
nondegeneracy is required. For unital targets one may use target unitaries throughout.

The implementing unitaries are elementary tensors. For approximate equivalence the two
nets have independent indices, whereas for asymptotic equivalence we take the tensor product
at the same time along the two paths. For nonunital targets we use the canonical map
from the tensor product of multipliers to the multipliers of the tensor product.

The equivalences are those of Rørdam, *Classification of nuclear, simple C*-algebras*,
Definition 1.1.15, and its path analogue as in Phillips, *A classification theorem for
nuclear purely infinite simple C*-algebras*.
-/

public section

open Filter Topology
open scoped TensorProduct
open scoped CStarAlgebra

namespace TauCeti

open CStarTensorProduct MinTensorProduct

variable {A B D E : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra D]

section Unital

variable [CStarAlgebra B] [CStarAlgebra E] {φ ψ : A →⋆ₙₐ[ℂ] B} {ρ σ : D →⋆ₙₐ[ℂ] E}

private theorem tendsto_conj_unitaryTmul {ι : Type*} {l : Filter ι}
    {u : ι → unitary B} {v : ι → unitary E}
    (hu : ∀ a, Tendsto (fun i ↦ (u i : B) * φ a * star (u i : B)) l (𝓝 (ψ a)))
    (hv : ∀ d, Tendsto (fun i ↦ (v i : E) * ρ d * star (v i : E)) l (𝓝 (σ d)))
    (x : MinTensorProduct A D) :
    Tendsto (fun i ↦ (unitaryTmul (minCStarTensorNorm B E) (u i, v i) : MinTensorProduct B E) *
      MinTensorProduct.map φ ρ x *
      star (unitaryTmul (minCStarTensorNorm B E) (u i, v i) : MinTensorProduct B E))
      l (𝓝 (MinTensorProduct.map ψ σ x)) := by
  let w i := unitaryTmul (minCStarTensorNorm B E) (u i, v i)
  let f i := (Unitary.conjStarAlgAut ℂ _ (w i)).toNonUnitalStarAlgHom.comp
    (MinTensorProduct.map φ ρ)
  suffices Tendsto (fun i ↦ f i x) l (𝓝 (MinTensorProduct.map ψ σ x)) by
    simpa only [f, w, NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
      Unitary.conjStarAlgAut_apply] using this
  refine NonUnitalStarAlgHom.tendsto_of_tmul ?_ x
  intro a d
  simp only [f, w, NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
    Unitary.conjStarAlgAut_apply, Prod.coe_unitaryTmul, map_of_tmul, ← map_star, ← map_mul,
    TensorProduct.star_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  exact (continuous_of_tmul.tendsto (ψ a, σ d)).comp ((hu a).prodMk_nhds (hv d))

/-- Minimal tensor products preserve approximate unitary equivalence in unital targets. -/
theorem ApproximatelyUnitarilyEquivalent.minTensor
    (h : ApproximatelyUnitarilyEquivalent φ ψ) (k : ApproximatelyUnitarilyEquivalent ρ σ) :
    ApproximatelyUnitarilyEquivalent (MinTensorProduct.map φ ρ) (MinTensorProduct.map ψ σ) := by
  classical
  obtain ⟨u, hu⟩ := h.exists_unitary_net
  obtain ⟨v, hv⟩ := k.exists_unitary_net
  exact .of_tendsto (l := atTop ×ˢ atTop) (fun i ↦
    unitaryTmul (minCStarTensorNorm B E) (u i.1, v i.2))
    (tendsto_conj_unitaryTmul (u := u ∘ Prod.fst) (v := v ∘ Prod.snd)
      (fun a ↦ (hu a).comp tendsto_fst) (fun d ↦ (hv d).comp tendsto_snd))

/-- Minimal tensor products preserve asymptotic unitary equivalence in unital targets. -/
theorem AsymptoticallyUnitarilyEquivalent.minTensor
    (h : AsymptoticallyUnitarilyEquivalent φ ψ) (k : AsymptoticallyUnitarilyEquivalent ρ σ) :
    AsymptoticallyUnitarilyEquivalent (MinTensorProduct.map φ ρ) (MinTensorProduct.map ψ σ) := by
  obtain ⟨u, hu⟩ := (asymptoticallyUnitarilyEquivalent_def _ _).mp h
  obtain ⟨v, hv⟩ := (asymptoticallyUnitarilyEquivalent_def _ _).mp k
  exact (asymptoticallyUnitarilyEquivalent_def _ _).mpr
    ⟨(unitaryTmul (minCStarTensorNorm B E)).comp (u.prodMk v), tendsto_conj_unitaryTmul hu hv⟩

end Unital

section Multiplier

variable [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra E]
  {φ ψ : A →⋆ₙₐ[ℂ] B} {ρ σ : D →⋆ₙₐ[ℂ] E}

/-- Minimal tensor products preserve approximate unitary equivalence by multipliers.
Take the second equivalence to be reflexivity on the identity of the compact operators
to obtain stabilization. -/
theorem MultiplierApproximatelyUnitarilyEquivalent.minTensor
    (h : MultiplierApproximatelyUnitarilyEquivalent φ ψ)
    (k : MultiplierApproximatelyUnitarilyEquivalent ρ σ) :
    MultiplierApproximatelyUnitarilyEquivalent
      (MinTensorProduct.map φ ρ) (MinTensorProduct.map ψ σ) := by
  rw [multiplierApproximatelyUnitarilyEquivalent_iff_coeHom] at h k ⊢
  have h' := h.minTensor k
  rw [map_comp, map_comp] at h'
  exact h'.postcomp_of_comp_eq (multiplierMap B E).toNonUnitalStarAlgHom
    (NonUnitalStarAlgHom.ext fun x ↦ by simp)

/-- Minimal tensor products preserve asymptotic unitary equivalence by multipliers,
in particular under stabilization by the compact operators. -/
theorem MultiplierAsymptoticallyUnitarilyEquivalent.minTensor
    (h : MultiplierAsymptoticallyUnitarilyEquivalent φ ψ)
    (k : MultiplierAsymptoticallyUnitarilyEquivalent ρ σ) :
    MultiplierAsymptoticallyUnitarilyEquivalent
      (MinTensorProduct.map φ ρ) (MinTensorProduct.map ψ σ) := by
  rw [multiplierAsymptoticallyUnitarilyEquivalent_iff_coeHom] at h k ⊢
  have h' := h.minTensor k
  rw [map_comp, map_comp] at h'
  exact h'.postcomp_of_comp_eq (multiplierMap B E)
    (NonUnitalStarAlgHom.ext fun x ↦ by simp)

end Multiplier

end TauCeti
