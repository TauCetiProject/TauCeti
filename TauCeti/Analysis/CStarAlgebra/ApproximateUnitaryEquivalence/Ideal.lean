/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnitaryEquivalence.KOne
public import TauCeti.Analysis.CStarAlgebra.ApproximateUnitaryEquivalence.KZero
public import TauCeti.Analysis.CStarAlgebra.ApproximateUnitaryEquivalence.Multiplier
public import TauCeti.Analysis.CStarAlgebra.Pullback.Basic
import TauCeti.Analysis.CStarAlgebra.Multiplier.Corona.Basic
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.ExponentialMap.Exact
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.Split

/-!
# Approximate unitary equivalence in an ambient algebra and K-theory of ideals

Suppose two maps into a closed ideal `B` of a unital C⋆-algebra `D` are approximately unitarily
equivalent using unitaries of `D`. They induce the same maps into K₀ and K₁ of *the ideal*.
In particular, taking `D` to be the multiplier algebra proves invariance under approximate
unitary equivalence with multiplier unitaries, in the sense of Rørdam, *Classification of
nuclear, simple C*-algebras*, Definition 1.1.15.

The inclusion into `D` need not induce injections on K-theory. Instead use the pullback
`P = D ×_{D/B} D`. The inclusion `b ↦ (b, 0)` is the kernel of the second projection,
which has the diagonal section. Thus it induces injections by split exactness. The diagonal
also carries implementing unitaries to unitaries acting on that copy of `B`, with exactly
the original error. We use the unitization of `P` so that the argument only requires the
nonunital pullback API.
-/

public section

open scoped CStarAlgebra MultiplierAlgebra

namespace TauCeti

variable {A B : Type*} [NonUnitalCStarAlgebra A]

namespace ApproximatelyUnitarilyEquivalent

open CStarPullback

variable {D Q : Type*} [CStarAlgebra D] [NonUnitalCStarAlgebra Q]
  {π : D →⋆ₙₐ[ℂ] Q}

/-- In the self-pullback of `π`, the inclusion into the first factor preserves approximate
unitary equivalence in the ambient algebra, with unitaries of the pullback's unitization. -/
theorem unitization_inl [NonUnitalNonAssocSemiring B] [Module ℂ B] [StarAddMonoid B]
    {φ ψ : A →⋆ₙₐ[ℂ] B} {ι : B →⋆ₙₐ[ℂ] D}
    (h : ApproximatelyUnitarilyEquivalent (ι.comp φ) (ι.comp ψ))
    (h₀ : π.comp ι = 0) :
    ApproximatelyUnitarilyEquivalent
      ((Unitization.inrNonUnitalStarAlgHom ℂ _).comp ((inl π ι h₀).comp φ))
      ((Unitization.inrNonUnitalStarAlgHom ℂ _).comp ((inl π ι h₀).comp ψ)) := by
  rw [← unitization_iff, approximatelyUnitarilyEquivalent_def] at h
  rw [approximatelyUnitarilyEquivalent_def]
  intro F ε hε
  obtain ⟨w, hw⟩ := h F ε hε
  let Δ := lift π π (.id ℂ D) (.id ℂ D) rfl
  let v := Unitary.map (StarMonoidHom.ofClass (Unitization.starMap Δ)) w
  refine ⟨v, fun a ha ↦ ?_⟩
  simp only [NonUnitalStarAlgHom.comp_apply, Unitization.inrNonUnitalStarAlgHom_apply,
    ← Unitization.inr_conjStar, ← Unitization.inr_sub, Unitization.norm_inr] at hw ⊢
  -- Both conjugation and the error can now be computed coordinatewise in the pullback.
  rw [CStarPullback.norm_eq, fst_sub, snd_sub, fst_inl_apply, snd_inl_apply]
  have hf : (v.val.conjStar (inl π ι h₀ (φ a))).fst =
      w.val.conjStar (ι (φ a)) := by
    rw [← fstHom_apply, Unitization.map_conjStar, fstHom_apply, fst_inl_apply]
    have hΔ : (NonUnitalStarAlgHom.ofClass (fstHom π π) :
        CStarPullback π π →⋆ₙₐ[ℂ] D).comp Δ = .id ℂ D :=
      fstHom_comp_lift (φ := π) (ψ := π) (.id ℂ D) (.id ℂ D) rfl
    have hv : v.val = Unitization.starMap Δ w := Unitary.coe_map _ _
    have hproj : Unitization.starMap (NonUnitalStarAlgHom.ofClass (fstHom π π) :
        CStarPullback π π →⋆ₙₐ[ℂ] D) v.val = w := by
      rw [hv, ← StarAlgHom.comp_apply, ← Unitization.starMap_comp, hΔ, Unitization.starMap_id]
      rfl
    rw [hproj]
  have hs : (v.val.conjStar (inl π ι h₀ (φ a))).snd = 0 := by
    rw [← sndHom_apply, Unitization.map_conjStar, sndHom_apply, snd_inl_apply,
      Unitization.conjStar_zero]
  rw [hf, hs, sub_zero, norm_zero]
  exact max_lt (hw a ha) hε

/-- Equality on K₀ of an ideal follows from approximate unitary equivalence in the ambient
unital algebra, with no splitting assumption on the original extension. -/
theorem unitizationKZero_map_eq_of_exact [NonUnitalRing B] [StarRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
    {φ ψ : A →⋆ₙₐ[ℂ] B} {ι : B →⋆ₙₐ[ℂ] D}
    (h : ApproximatelyUnitarilyEquivalent (ι.comp φ) (ι.comp ψ))
    (hι : Function.Injective ι) (he : Function.Exact ι π) :
    UnitizationKZero.map φ = UnitizationKZero.map ψ := by
  have h₀ : π.comp ι = 0 := NonUnitalStarAlgHom.ext he.apply_apply_eq_zero
  have hinj := UnitizationKZero.map_injective_of_exact_of_comp_eq_id
    (inl_injective π h₀ hι) (exact_inl_sndHom π h₀ he)
    (sndHom_comp_lift (φ := π) (ψ := π) (.id ℂ D) (.id ℂ D) rfl)
  have heq := (h.unitization_inl h₀).unitizationKZero_map_eq_of_unitization
  rw [UnitizationKZero.map_comp, UnitizationKZero.map_comp] at heq
  exact (AddMonoidHom.cancel_left hinj).mp heq

/-- Equality on K₁ of an ideal follows from approximate unitary equivalence in the ambient
unital algebra, with no splitting assumption on the original extension. -/
theorem unitizationKOne_map_eq_of_exact [NonUnitalCStarAlgebra B]
    {φ ψ : A →⋆ₙₐ[ℂ] B} {ι : B →⋆ₙₐ[ℂ] D}
    (h : ApproximatelyUnitarilyEquivalent (ι.comp φ) (ι.comp ψ))
    (hι : Function.Injective ι) (he : Function.Exact ι π) :
    UnitizationKOne.map φ = UnitizationKOne.map ψ := by
  have h₀ : π.comp ι = 0 := NonUnitalStarAlgHom.ext he.apply_apply_eq_zero
  have hinj := UnitizationKOne.map_injective_of_exact_of_comp_eq_id
    (inl_injective π h₀ hι) (exact_inl_sndHom π h₀ he)
    (sndHom_comp_lift (φ := π) (ψ := π) (.id ℂ D) (.id ℂ D) rfl)
  have heq := (h.unitization_inl h₀).unitizationKOne_map_eq_of_unitization
  rw [UnitizationKOne.map_comp, UnitizationKOne.map_comp] at heq
  exact (MonoidHom.cancel_left hinj).mp heq

end ApproximatelyUnitarilyEquivalent

namespace MultiplierApproximatelyUnitarilyEquivalent

variable [NonUnitalCStarAlgebra B] {φ ψ : A →⋆ₙₐ[ℂ] B}

/-- Approximate unitary equivalence with multiplier unitaries preserves the operator K₀-map. -/
theorem unitizationKZero_map_eq (h : MultiplierApproximatelyUnitarilyEquivalent φ ψ) :
    UnitizationKZero.map φ = UnitizationKZero.map ψ :=
  ApproximatelyUnitarilyEquivalent.unitizationKZero_map_eq_of_exact
    ((multiplierApproximatelyUnitarilyEquivalent_iff_coeHom _ _).mp h)
    DoubleCentralizer.coe_injective (CoronaAlgebra.exact_coeHom_mkStarAlgHom B)

/-- Approximate unitary equivalence with multiplier unitaries preserves the operator K₁-map. -/
theorem unitizationKOne_map_eq (h : MultiplierApproximatelyUnitarilyEquivalent φ ψ) :
    UnitizationKOne.map φ = UnitizationKOne.map ψ :=
  ApproximatelyUnitarilyEquivalent.unitizationKOne_map_eq_of_exact
    ((multiplierApproximatelyUnitarilyEquivalent_iff_coeHom _ _).mp h)
    DoubleCentralizer.coe_injective (CoronaAlgebra.exact_coeHom_mkStarAlgHom B)

end MultiplierApproximatelyUnitarilyEquivalent

end TauCeti
