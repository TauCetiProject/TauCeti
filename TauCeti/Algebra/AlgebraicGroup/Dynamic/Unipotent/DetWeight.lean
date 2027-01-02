/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ExteriorPower
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.AdjointDet
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints

/-!
# The determinant weight of `Lie U(λ)` for a diagonalizable subgroup

Let `π : H →ₐc[k] k[X]` present a homomorphism `D(X) → G = Spec H` over a field `k` from a
diagonalizable group, for instance a split torus `S` in `G`, and let `λ = π.cocharacter ψ` be a
cocharacter of `G` through `D(X)`, with dynamic parabolic `P = P(λ)` and dynamic unipotent subgroup
`U = U(λ)`. The Lie algebra of `U` is the sum of the weight spaces `𝔤_χ` with `⟨χ, ψ⟩ > 0`, and a
point `t` of `D(X)` acts on `𝔤_χ` by `χ(t)`. So the determinant of `Ad(t)` on `Lie U` is the value
at `t` of the character

`π.unipotentDetWeight ψ = ∏ χ with ⟨χ, ψ⟩ > 0, χ ^ dim 𝔤_χ`,

which is `2ρ_P` in additive notation. The multiplicities are the dimensions of the weight spaces
`𝔤_χ` of the Lie algebra, not the dimensions of root groups: for a multipliable root `a` the root
group `U_a` contains `U_{2a}`, while `𝔤_a` and `𝔤_{2a}` are different summands. For the quasi-split
group `SU₃`, where `𝔤_a` has dimension `2` and `𝔤_{2a}` has dimension `1`, the character is `4a`.

## Main definitions

* `BialgHom.unipotentDetWeight π ψ`: the character `2ρ_P` of `D(X)`, for `P = P(π.cocharacter ψ)`.

## Main results

* `BialgHom.unipotentAdjointDet_mapDomain`: the determinant of `Ad(t)` on `Lie U(λ)` is the value
  of `2ρ_P` at `t`.
* `BialgHom.unipotentAdjointDet_pointsHom_cocharacter`: at the value `μ(u)` of a cocharacter `μ` of
  `D(X)` it is `u ^ ⟨2ρ_P, μ⟩`.
* `BialgHom.pairing_unipotentDetWeight`: `⟨2ρ_P, μ⟩ = ∑ χ with ⟨χ, ψ⟩ > 0, dim 𝔤_χ * ⟨χ, μ⟩`.
* `BialgHom.apply_unipotentDetWeight_comp_of_mem_weylGroup`: the Weyl group carries `2ρ_P` to
  `2ρ_{wP}`.
* `BialgHom.unipotentDetWeight_inv`: the opposite parabolic has the inverse character, if opposite
  weights have the same multiplicity.
* `BialgHom.unipotentDetWeight_eq_pow_of_subset_pair`: the case of a multipliable root.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TauCeti TauCeti.Cocharacter WithConv

universe u

namespace BialgHom

section Character

variable {k H X : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] [CommGroup X]
  (π : H →ₐc[k] MonoidAlgebra k X) (ψ : X →* Multiplicative ℤ)

attribute [local instance] Derivation.adjointComodule

/-- The **determinant weight of `Lie U(λ)`** for the cocharacter `λ` of `ψ`: the product of the
characters `χ` of `D(X)` with `⟨χ, ψ⟩ > 0`, each with multiplicity the dimension of the adjoint
weight space `𝔤_χ`. In additive notation this is the character `2ρ_P` for `P = P(λ)`. -/
noncomputable def unipotentDetWeight : X :=
  DiagonalizableGroup.detWeight π.toCoalgHom
    (⨆ χ ∈ {χ | 0 < DiagonalizableGroup.pairing χ ψ}, Derivation.adjointWeightSpace π χ)

/-- The defining formula of `unipotentDetWeight`: it is the determinant weight of the sum of the
adjoint weight spaces of the characters that pair positively with `ψ`. -/
theorem unipotentDetWeight_def : π.unipotentDetWeight ψ =
    DiagonalizableGroup.detWeight π.toCoalgHom
      (⨆ χ ∈ {χ | 0 < DiagonalizableGroup.pairing χ ψ}, Derivation.adjointWeightSpace π χ) :=
  (rfl)

/-- `unipotentDetWeight` as a product over the characters that pair positively with `ψ`. -/
theorem unipotentDetWeight_eq_finprod : π.unipotentDetWeight ψ =
    ∏ᶠ χ ∈ {χ | 0 < DiagonalizableGroup.pairing χ ψ},
      χ ^ Module.finrank k (Derivation.adjointWeightSpace π χ) := by
  have h := funext (Derivation.adjointWeightSpace_eq_weightSpace π)
  rw [unipotentDetWeight_def, h]
  exact DiagonalizableGroup.detWeight_biSup_weightSpace _ π.toCoalgHom _

/-- `unipotentDetWeight` is the product over any finite set of characters that pair positively with
`ψ`, if the set contains all those with nonzero weight space. -/
theorem unipotentDetWeight_eq_prod {s : Finset X}
    (h₁ : ∀ χ ∈ Derivation.nontrivialAdjointWeights π,
      0 < DiagonalizableGroup.pairing χ ψ → χ ∈ s)
    (h₂ : ∀ χ ∈ s, 0 < DiagonalizableGroup.pairing χ ψ) :
    π.unipotentDetWeight ψ =
      ∏ χ ∈ s, χ ^ Module.finrank k (Derivation.adjointWeightSpace π χ) := by
  rw [unipotentDetWeight_eq_finprod]
  refine finprod_mem_eq_prod_of_subset _ (fun χ hχ ↦ h₁ χ ?_ hχ.1) h₂
  exact Derivation.mem_nontrivialAdjointWeights.mpr ⟨fun h ↦ hχ.2 (by simp [h]),
    Derivation.mulSupport_pow_finrank_adjointWeightSpace_subset π (fun χ ↦ χ) hχ.2⟩

/-- `2ρ_P` is trivial if no weight pairs positively with `ψ`. -/
theorem unipotentDetWeight_eq_one
    (h : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ ≤ 0) :
    π.unipotentDetWeight ψ = 1 := by
  simpa using π.unipotentDetWeight_eq_prod ψ (s := ∅) (fun χ hχ h' ↦ ((h χ hχ).not_gt h').elim)
    (by simp)

/-- For the trivial cocharacter, `P(λ) = G` and `2ρ_P` is trivial. -/
@[simp]
theorem unipotentDetWeight_one : π.unipotentDetWeight 1 = 1 :=
  π.unipotentDetWeight_eq_one 1 (by simp)

/-- **The pairing of `2ρ_P` with a cocharacter** `μ` of `D(X)` is the sum of the integers
`dim 𝔤_χ * ⟨χ, μ⟩` over the characters `χ` with `⟨χ, ψ⟩ > 0`. -/
theorem pairing_unipotentDetWeight (μ : X →* Multiplicative ℤ) :
    DiagonalizableGroup.pairing (π.unipotentDetWeight ψ) μ =
      ∑ᶠ χ ∈ {χ | 0 < DiagonalizableGroup.pairing χ ψ},
        Module.finrank k (Derivation.adjointWeightSpace π χ) * DiagonalizableGroup.pairing χ μ := by
  have hs : ({χ | 0 < DiagonalizableGroup.pairing χ ψ} ∩
      {χ | Derivation.adjointWeightSpace π χ ≠ ⊥}).Finite :=
    (Derivation.finite_setOf_adjointWeightSpace_ne_bot π).inter_of_right _
  rw [π.unipotentDetWeight_eq_prod ψ (s := hs.toFinset)
      (fun χ hχ h ↦ hs.mem_toFinset.mpr ⟨h, (Derivation.mem_nontrivialAdjointWeights.mp hχ).2⟩)
      (fun χ hχ ↦ (hs.mem_toFinset.mp hχ).1),
    DiagonalizableGroup.pairing_prod_left,
    finsum_mem_eq_sum_of_subset (t := hs.toFinset) _ _ (by simp)]
  · simp only [← zpow_natCast, DiagonalizableGroup.pairing_zpow_left]
  · exact fun χ hχ ↦ hs.mem_toFinset.mpr ⟨hχ.1, fun h ↦ hχ.2 (by
      simp [Submodule.finrank_eq_zero.mpr h])⟩

/-- **Automorphisms of the character group that preserve the multiplicities** carry the character
`2ρ_P` for `ψ ∘ w` to the one for `ψ`. -/
theorem apply_unipotentDetWeight_comp (w : MulAut X)
    (hw : ∀ χ, Module.finrank k (Derivation.adjointWeightSpace π (w χ)) =
      Module.finrank k (Derivation.adjointWeightSpace π χ)) :
    w (π.unipotentDetWeight (ψ.comp w.toMonoidHom)) = π.unipotentDetWeight ψ := by
  rw [unipotentDetWeight_eq_finprod, unipotentDetWeight_eq_finprod, MulEquiv.map_finprod]
  refine (finprod_congr fun χ ↦ ?_).trans (finprod_comp_equiv w.toEquiv)
  simp [MulEquiv.map_finprod, DiagonalizableGroup.pairing_def, hw]

/-- **The Weyl group acts on the characters `2ρ_P`**: the automorphism `w` of the character group
carries the character for `ψ ∘ w` to the character for `ψ`. -/
theorem apply_unipotentDetWeight_comp_of_mem_weylGroup (hπ : Function.Surjective π) {w : MulAut X}
    (hw : w ∈ π.weylGroup hπ) :
    w (π.unipotentDetWeight (ψ.comp w.toMonoidHom)) = π.unipotentDetWeight ψ :=
  π.apply_unipotentDetWeight_comp ψ w (π.finrank_adjointWeightSpace_apply_of_mem_weylGroup hπ hw)

/-- **The opposite parabolic has the inverse character**: `2ρ_{P⁻} = -2ρ_P`, if opposite weights
have the same multiplicity, as they do in a reductive group. -/
theorem unipotentDetWeight_inv (h : ∀ χ, Module.finrank k (Derivation.adjointWeightSpace π χ⁻¹) =
      Module.finrank k (Derivation.adjointWeightSpace π χ)) :
    π.unipotentDetWeight ψ⁻¹ = (π.unipotentDetWeight ψ)⁻¹ := by
  have hψ : ψ.comp (MulEquiv.inv X : MulAut X).toMonoidHom = ψ⁻¹ := by ext χ; simp
  rw [← π.apply_unipotentDetWeight_comp ψ (MulEquiv.inv X) h, hψ, MulEquiv.inv_apply, inv_inv]

/-- **The case of a multipliable root.** If the only weights that pair positively with `ψ` are `a`
and `a ^ 2`, then `2ρ_P` is `a ^ (dim 𝔤_a + 2 * dim 𝔤_{2a})`. For the quasi-split group `SU₃` the
dimensions are `2` and `1`, and the exponent is `4`. -/
theorem unipotentDetWeight_eq_pow_of_subset_pair {a : X}
    (ha : 0 < DiagonalizableGroup.pairing a ψ)
    (h : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 < DiagonalizableGroup.pairing χ ψ →
      χ = a ∨ χ = a ^ 2) :
    π.unipotentDetWeight ψ = a ^ (Module.finrank k (Derivation.adjointWeightSpace π a) +
      2 * Module.finrank k (Derivation.adjointWeightSpace π (a ^ 2))) := by
  classical
  have ha₂ : DiagonalizableGroup.pairing (a ^ 2) ψ = 2 * DiagonalizableGroup.pairing a ψ := by
    rw [pow_two, DiagonalizableGroup.pairing_mul_left, two_mul]
  have hne : a ≠ a ^ 2 := fun h' ↦ by
    rw [← h'] at ha₂
    lia
  rw [π.unipotentDetWeight_eq_prod ψ (s := {a, a ^ 2}) (by simpa using h) (by simp [ha, ha₂]),
    Finset.prod_pair hne, pow_add, pow_mul]

end Character

section AdjointDet

variable {k H : Type u} {X : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)] [CommGroup X]
  (π : H →ₐc[k] MonoidAlgebra k X) (ψ : X →* Multiplicative ℤ)

attribute [local instance] Derivation.adjointComodule

/-- **The determinant of a torus point on the Lie algebra of `U(λ)`.** The image in `G` of a
rational point `t` of `D(X)` lies in `P(λ)` and acts on `Lie U(λ)` with determinant
`2ρ_P(t) = ∏ χ with ⟨χ, ψ⟩ > 0, χ(t) ^ dim 𝔤_χ`. -/
theorem unipotentAdjointDet_mapDomain (t : WithConv (MonoidAlgebra k X →ₐ[k] k)) :
    (π.cocharacter ψ).unipotentAdjointDet
        ⟨π.mapDomain t, levi_le_parabolic (π.mapDomain_mem_levi_cocharacter ψ t)⟩ =
      DiagonalizableGroup.charOfPoint t.ofConv (π.unipotentDetWeight ψ) := by
  let D := ⨆ χ ∈ {χ | 0 < DiagonalizableGroup.pairing χ ψ}, Derivation.adjointWeightSpace π χ
  let e : D ≃ₗ[k] (π.cocharacter ψ).unipotentDefiningHopfIdeal.lieSubalgebra (B := k) :=
    (Derivation.cotangentLinearEquiv.submoduleMap D).trans
      (.ofEq _ _ (π.lieSubalgebra_unipotentDefiningHopfIdeal_cocharacter_toSubmodule ψ).symm)
  -- The second equivalence is the identity on the underlying derivations.
  have he (d : D) : (e d : Derivation k H (Bialgebra.CounitAlgebra k H k)) =
      Derivation.cotangentLinearEquiv (d : Module.Dual k (Bialgebra.CotangentSpace k H)) :=
    Derivation.cotangentLinearEquiv.submoduleMap_apply D d
  have hD : D = ⨆ χ, D ⊓ DiagonalizableGroup.weightSpace _ π.toCoalgHom χ := by
    refine le_antisymm (iSup₂_le fun χ hχ ↦ ?_) (iSup_le fun _ ↦ inf_le_left)
    exact le_iSup_of_le χ (le_inf (le_biSup (Derivation.adjointWeightSpace π) hχ)
      (Derivation.adjointWeightSpace_eq_weightSpace π χ).le)
  let f := (π.cocharacter ψ).unipotentDefiningHopfIdeal.stabilizerAdjointRepresentation (B := k)
    ⟨π.mapDomain t, (π.cocharacter ψ).parabolic_le_stabilizer_unipotentDefiningHopfIdeal
      (levi_le_parabolic (π.mapDomain_mem_levi_cocharacter ψ t))⟩
  have hdet : (Units.coeHom k).comp (DiagonalizableGroup.charOfPoint t.ofConv)
      (DiagonalizableGroup.detWeight π.toCoalgHom D) =
        (DiagonalizableGroup.charOfPoint t.ofConv (π.unipotentDetWeight ψ) : k) := by
    rw [MonoidHom.comp_apply, Units.coeHom_apply, unipotentDetWeight_def]
  refine Units.ext ?_
  rw [unipotentAdjointDet_apply, HopfIdeal.val_stabilizerAdjointDet_apply,
    LinearMap.projectiveDet_eq_det, ← LinearMap.det_conj f e.symm, ← hdet]
  refine DiagonalizableGroup.det_eq_map_detWeight hD _ _ fun χ v hv ↦ ?_
  rw [← Derivation.adjointWeightSpace_eq_weightSpace] at hv
  refine e.injective (Subtype.ext ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_symm, f, HopfIdeal.coe_stabilizerAdjointRepresentation_apply, he]
  have h := Derivation.cotangentLinearEquiv_basePointsRepresentation (π.mapDomain t)
    (v : Module.Dual k (Bialgebra.CotangentSpace k H))
  rw [Derivation.basePointsRepresentation_mapDomain_of_mem_adjointWeightSpace π t hv] at h
  simpa [Units.smul_def] using h.symm

/-- **The determinant on `Lie U(λ)` along a cocharacter.** For a cocharacter `μ` of `D(X)` and a
unit `u`, the point `μ(u)` acts on `Lie U(λ)` with determinant `u ^ ⟨2ρ_P, μ⟩`. -/
theorem unipotentAdjointDet_pointsHom_cocharacter (μ : X →* Multiplicative ℤ) (u : kˣ)
    (h : pointsHom k (π.cocharacter μ) u ∈ parabolic k (π.cocharacter ψ)) :
    (π.cocharacter ψ).unipotentAdjointDet ⟨pointsHom k (π.cocharacter μ) u, h⟩ =
      u ^ DiagonalizableGroup.pairing (π.unipotentDetWeight ψ) μ := by
  have hpt := π.pointsHom_cocharacter μ u
  simp only [hpt, unipotentAdjointDet_mapDomain]
  rw [← DiagonalizableGroup.pointsMulEquiv_apply,
    DiagonalizableGroup.pointsMulEquiv_cocharPoints_symm_zpowersHom]

end AdjointDet

end BialgHom
