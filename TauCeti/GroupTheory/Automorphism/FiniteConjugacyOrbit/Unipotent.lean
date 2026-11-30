/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
public import TauCeti.RepresentationTheory.Transvection

/-!
# Abelianization unipotent representations

For a group `G` and a commutative ring `k`, the abelianization map `a : G → k ⊗ G^{ab}`,
`γ ↦ 1 ⊗ [γ]`, gives the abelianization unipotent representation
`TauCeti.abelianizationShearRep k G`: the shear representation `TauCeti.shearRep k a`,
`γ ↦ ((v, t) ↦ (v + t • a γ, t))`, on `(k ⊗ G^{ab}) × k`.

Every automorphism `α` of `G` is matched by the induced linear automorphism `β` of `k ⊗ G^{ab}`,
with `a ∘ α = β ∘ a`, so conjugation by `β × 1` carries the representation to its twist by `α`.
Hence the conjugacy class of the abelianization unipotent representation is fixed by every
automorphism of `G`, and it has finite conjugacy orbit under every group of automorphisms. When
`k ⊗ G^{ab} ≠ 0` it does not split, and if moreover `k` is a field of characteristic zero its
image is infinite.

## Main definitions

* `TauCeti.abelianizationToTensor`: the abelianization map `G → k ⊗ G^{ab}`.
* `TauCeti.abelianizationShearRep`: the abelianization unipotent representation.
* `TauCeti.abelianizationTensorAut`: the linear automorphism of `k ⊗ G^{ab}` induced by an
  automorphism of `G`.

## Main results

* `TauCeti.hasFiniteConjugacyOrbitUnder_abelianizationShearRep`: the class of the
  abelianization unipotent representation is fixed by all automorphisms, so its orbit is finite.
* `TauCeti.not_exists_abelianizationShearRep_fixed`: for `k ⊗ G^{ab} ≠ 0` it does not split.
* `TauCeti.infinite_range_abelianizationShearRep`: for `k ⊗ G^{ab} ≠ 0` and a field `k` of
  characteristic zero its image is infinite.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), Example 10.1.6(3) and Remark 10.2.7.
-/

public section

namespace TauCeti

open MonoidHom _root_.MulAction TensorProduct

section Abelianization

variable (k G : Type*) [CommRing k] [Group G]

/-- The abelianization map `G → k ⊗ G^{ab}`, `γ ↦ 1 ⊗ [γ]`. -/
def abelianizationToTensor :
    G →* Multiplicative (k ⊗[ℤ] Additive (Group.Abelianization G)) where
  toFun γ := Multiplicative.ofAdd ((1 : k) ⊗ₜ Additive.ofMul (Group.Abelianization.of γ))
  map_one' := by simp
  map_mul' x y := by simp [TensorProduct.tmul_add]

@[simp]
theorem toAdd_abelianizationToTensor (γ : G) :
    Multiplicative.toAdd (abelianizationToTensor k G γ) =
      (1 : k) ⊗ₜ Additive.ofMul (Group.Abelianization.of γ) :=
  (rfl)

/-- **The abelianization unipotent representation** `U_G(γ)(v, t) = (v + t a(γ), t)` on
`(k ⊗ G^{ab}) × k`, for the abelianization map `a`. -/
noncomputable abbrev abelianizationShearRep :
    G →* (((k ⊗[ℤ] Additive (Group.Abelianization G)) × k) ≃ₗ[k]
      ((k ⊗[ℤ] Additive (Group.Abelianization G)) × k)) :=
  shearRep k (abelianizationToTensor k G)

/-- The linear automorphism of `k ⊗ G^{ab}` induced by an automorphism of `G`. -/
noncomputable def abelianizationTensorAut (α : MulAut G) :
    (k ⊗[ℤ] Additive (Group.Abelianization G)) ≃ₗ[k] (k ⊗[ℤ] Additive (Group.Abelianization G)) :=
  (MulEquiv.toAdditive α.abelianizationCongr).toIntLinearEquiv.baseChange ℤ k _ _

@[simp]
theorem abelianizationTensorAut_tmul (α : MulAut G) (r : k)
    (x : Additive (Group.Abelianization G)) :
    abelianizationTensorAut k G α (r ⊗ₜ x) =
      r ⊗ₜ Additive.ofMul (α.abelianizationCongr x.toMul) :=
  (rfl)

/-- Every automorphism of `G` is matched on `k ⊗ G^{ab}` by the induced linear automorphism. -/
theorem abelianizationTensorAut_toAdd_abelianizationToTensor (α : MulAut G) (γ : G) :
    abelianizationTensorAut k G α (Multiplicative.toAdd (abelianizationToTensor k G γ)) =
      Multiplicative.toAdd (abelianizationToTensor k G (α γ)) := by
  simp

/-- **The conjugacy class of the abelianization unipotent representation is fixed by every
automorphism of `G`.** -/
theorem smul_conjugacyClass_abelianizationShearRep (α : MulAut G) :
    α • (abelianizationShearRep k G).conjugacyClass =
      (abelianizationShearRep k G).conjugacyClass := by
  rw [ConjugacyClass.smul_conjugacyClass, conjugacyClass_eq_iff]
  exact ⟨_, shearRep_comp_eq_conj _ α.symm _
    fun γ ↦ (abelianizationTensorAut_toAdd_abelianizationToTensor k G α.symm γ).symm⟩

/-- The abelianization unipotent representation has finite conjugacy orbit under every group of
automorphisms. -/
theorem hasFiniteConjugacyOrbitUnder_abelianizationShearRep (H : Subgroup (MulAut G)) :
    HasFiniteConjugacyOrbitUnder H (abelianizationShearRep k G) := by
  have htop : stabilizer H (abelianizationShearRep k G).conjugacyClass = ⊤ :=
    eq_top_iff.2 fun φ _ ↦ mem_stabilizer_iff.2 <| by
      rw [Subgroup.smul_def]
      exact smul_conjugacyClass_abelianizationShearRep k G φ
  rw [hasFiniteConjugacyOrbitUnder_iff_finiteIndex, htop]
  infer_instance

/-- For `k ⊗ G^{ab} ≠ 0` the abelianization map is nonzero, since its values `1 ⊗ [γ]` span. -/
theorem abelianizationToTensor_ne_one [Nontrivial (k ⊗[ℤ] Additive (Group.Abelianization G))] :
    abelianizationToTensor k G ≠ 1 := by
  intro h
  obtain ⟨z, hz⟩ := exists_ne (0 : k ⊗[ℤ] Additive (Group.Abelianization G))
  refine hz ?_
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨γ, hγ⟩ := Group.Abelianization.surjective_of G x.toMul
    have h1 := congrArg Multiplicative.toAdd (DFunLike.congr_fun h γ)
    rw [toAdd_abelianizationToTensor, hγ, ofMul_toMul] at h1
    simpa [TensorProduct.smul_tmul'] using congrArg (r • ·) h1
  | add y z hy hz => rw [hy, hz, add_zero]

/-- **The abelianization unipotent representation does not split** when `k ⊗ G^{ab} ≠ 0`: no
vector `(v₀, 1)` is fixed. -/
theorem not_exists_abelianizationShearRep_fixed
    [Nontrivial (k ⊗[ℤ] Additive (Group.Abelianization G))] :
    ¬∃ v₀, ∀ γ, abelianizationShearRep k G γ (v₀, 1) = (v₀, 1) := by
  rw [exists_shearRep_fixed_iff]
  exact abelianizationToTensor_ne_one k G

end Abelianization

/-- **The abelianization unipotent representation has infinite image** when `k ⊗ G^{ab} ≠ 0`
and `k` is a field of characteristic zero. -/
theorem infinite_range_abelianizationShearRep (k G : Type*) [Field k] [CharZero k] [Group G]
    [Nontrivial (k ⊗[ℤ] Additive (Group.Abelianization G))] :
    (Set.range (abelianizationShearRep k G)).Infinite :=
  have := HasUniqueDiv.of_isTorsionFree k (k ⊗[ℤ] Additive (Group.Abelianization G))
  infinite_range_shearRep _ (abelianizationToTensor_ne_one k G)

end TauCeti
