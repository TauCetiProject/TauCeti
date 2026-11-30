/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.Space
public import Mathlib.Algebra.Order.Star.Unitization
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import TauCeti.Analysis.CStarAlgebra.State.Unitization
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic

/-!
# Restriction and extension of states

Every state of a C⋆-subalgebra extends to a state of the ambient C⋆-algebra, with or without
units. Functoriality and norm bounds of restriction are in
`TauCeti.Analysis.CStarAlgebra.State.Space`.

* `TauCeti.mem_extremePoints_stateSpace_of_pullbackFunctional_inr`: a state of the unitization
  restricting to a pure state of `A` is pure, and
  `TauCeti.pullbackFunctional_inr_mem_extremePoints_stateSpace`: a pure state of the unitization
  restricting to a state of `A` restricts to a pure state.
* `TauCeti.isExtreme_stateSpace_inter_preimage_pullbackFunctional`: the states of `B` restricting
  along a star homomorphism `f : A → B` to a pure state of `A` form a face of the state space of
  `B`. When `B` is unital this face is weak-* compact, by
  `TauCeti.isCompact_stateSpace_inter_preimage`.
* `TauCeti.surjOn_pullbackFunctional_stateSpace`: along an injective star homomorphism
  `f : A → B`, restriction of states maps the state space of `B` onto the state space of `A`.
  `TauCeti.surjOn_pullbackFunctional_extremePoints_stateSpace`: every pure state of `A` is the
  restriction of a pure state of `B`. Neither `A`, `B` nor `f` need be unital.
* `StarSubalgebra.exists_mem_stateSpace_forall_apply_coe_eq`,
  `NonUnitalStarSubalgebra.exists_mem_stateSpace_forall_apply_coe_eq` and their pure-state
  versions: every (pure) state of a closed star subalgebra `S` of `A` is the restriction of a
  (pure) state of `A`. For a nonunital subalgebra neither `S` nor `A` need be unital.

For unital `A` and `B` and a unital `f`, the extension is a norm-preserving Hahn–Banach extension
of the state along `f`, by `LinearIsometry.exists_extension_norm_eq`, which is a state because it
takes the value `1` at the unit, by `TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one`. The
extension applies because an injective star homomorphism of C⋆-algebras is isometric. A pure state
`φ` of `A` has a pure extension because restriction is a continuous affine map sending the weak-*
compact state space of `B` onto that of `A`, so by Mathlib's `surjOn_extremePoints_image`
(a consequence of the Krein–Milman lemma) every extreme point of the image is the image of an
extreme point. An extension of a state need not be pure, multiplicative or unique.

The general case passes through the unitizations. A state `φ` of `A` is the restriction of the
state `λ + a ↦ λ + φ a` of `Unitization ℂ A`
(`PositiveContinuousLinearMap.unitization`), which is pure when `φ` is, since the states of the
unitization restricting to `φ` form a face with one point. Extend it along the injective unital
star homomorphism `Unitization.starMap f` and restrict the extension to `B`. The restriction is a
state: it is positive with norm at most `1`, and its norm is at least `‖φ‖ = 1` because restricting
it further to `A` gives `φ` and restriction does not increase norms. It is pure when the extension
is, because a convex decomposition of it extends to one of the extension.

Pure states are the extreme points `extremePoints ℝ (stateSpace A)` of the state space.

Along a star homomorphism `f : B → A` of possibly nonunital C⋆-algebras, a positive functional `γ`
of `A` with `‖γ‖ ≤ ‖τ‖` restricting to a positive functional `τ` of `B` satisfies
`γ(a) = lim_e γ(f(e) a f(e))` along every increasing approximate unit `e` of `B`
(`PositiveContinuousLinearMap.tendsto_apply_map_mul_mul_map`, with
`PositiveContinuousLinearMap.norm_eq_of_apply_map_eq` for `‖γ‖ = ‖τ‖`), by the approximate unit
estimate `PositiveContinuousLinearMap.norm_apply_sub_apply_mul_mul_le`. Such an extension is
therefore unique when the range of `f` absorbs `f(b) a f(b)`
(`PositiveContinuousLinearMap.eq_of_apply_map_eq`), and every positive functional extends along an
injective `f` to one of the same norm (`PositiveContinuousLinearMap.exists_apply_map_eq`): a state
extends by `TauCeti.surjOn_pullbackFunctional_stateSpace`, and a nonzero `τ` is reduced to the
state `τ / ‖τ‖`.

For the ideal `A` of `Unitization ℂ A` this extension is the unitization extension `τ⁺¹`
(`PositiveContinuousLinearMap.eq_unitization_of_apply_inr_eq`), and
`τ⁺¹(x) = lim_e τ⁺¹(e x e)` along every increasing approximate unit `e` of `A`
(`PositiveContinuousLinearMap.tendsto_unitization_apply_inr_mul_mul_inr`).

## References

* B. Blackadar, *Operator Algebras*, II.6.3.1 and II.6.3.2.
-/

public section

open Set WeakDual
open scoped ComplexOrder

namespace TauCeti

section Compact

variable {A B F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

/-- The states of `B` restricting along `f` to a given functional `φ` of `A` form a weak-* compact
set. -/
theorem isCompact_stateSpace_inter_preimage (f : F) (φ : WeakDual ℂ A) :
    IsCompact (stateSpace B ∩
      (PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional ⁻¹' {φ}) :=
  isCompact_stateSpace.inter_right <| isClosed_singleton.preimage
    (PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional.continuous

end Compact

section Face

variable {A B F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

/-- **The extensions of a pure state form a face.** Along a star homomorphism `f : A → B` of
C⋆-algebras, the states of `B` restricting to a pure state `φ` of `A` form an extreme subset of the
state space of `B`. Neither `A`, `B` nor `f` need be unital. -/
theorem isExtreme_stateSpace_inter_preimage_pullbackFunctional (f : F) {φ : WeakDual ℂ A}
    (hφ : φ ∈ extremePoints ℝ (stateSpace A)) :
    IsExtreme ℝ (stateSpace B)
      (stateSpace B ∩
        (PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional ⁻¹' {φ}) := by
  refine ⟨inter_subset_left, fun ψ₁ hψ₁ ψ₂ hψ₂ ψ hψ hseg => ⟨hψ₁, ?_⟩⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  have hcomb :
      a • (PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional ψ₁ +
          b • (PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional ψ₂ =
        φ := by
    rw [← (hψ.2 : (PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional
      (a • ψ₁ + b • ψ₂) = φ)]
    exact DFunLike.ext _ _ fun x => by simp
  have hle₁ := norm_toStrongDual_pullbackFunctional_le_one f hψ₁
  have hle₂ := norm_toStrongDual_pullbackFunctional_le_one f hψ₂
  -- the norms of the restrictions average to at least `‖φ‖ = 1`, so both are `1`
  have h1 : 1 ≤
      a * ‖toStrongDual
        ((PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional ψ₁)‖ +
      b * ‖toStrongDual
        ((PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional ψ₂)‖ := by
    have hsplit : toStrongDual φ =
        (a : ℂ) • toStrongDual
          ((PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional ψ₁) +
        (b : ℂ) • toStrongDual
          ((PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional ψ₂) := by
      rw [← hcomb]
      exact ContinuousLinearMap.ext fun x => by simp
    calc (1 : ℝ) = ‖toStrongDual φ‖ := (norm_toStrongDual_of_mem_stateSpace hφ.1).symm
      _ ≤ _ := hsplit ▸ norm_add_le _ _
      _ = _ := by simp [norm_smul, abs_of_pos ha, abs_of_pos hb]
  exact hφ.2 ((pullbackFunctional_mem_stateSpace_iff f hψ₁).2 (by nlinarith))
    ((pullbackFunctional_mem_stateSpace_iff f hψ₂).2 (by nlinarith)) ⟨a, b, ha, hb, hab, hcomb⟩

end Face

section Unitization

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A state of `Unitization ℂ A` is determined by its restriction to `A`: it takes the value
`λ + ψ a` at `λ + a`. The restriction need not be a state (it may have norm less than one), so
this is not a case of `PositiveContinuousLinearMap.eq_unitization_of_mem_stateSpace`. -/
private theorem injOn_pullbackFunctional_inr_stateSpace_aux :
    InjOn (PositiveContinuousLinearMap.ofClass (Unitization.inrNonUnitalStarAlgHom ℂ A) :
        A →L[ℂ] Unitization ℂ A).pullbackFunctional
      (stateSpace (Unitization ℂ A)) := by
  have key {ψ : WeakDual ℂ (Unitization ℂ A)} (hψ : ψ ∈ stateSpace (Unitization ℂ A))
      (x : Unitization ℂ A) :
      ψ x = x.fst +
        (PositiveContinuousLinearMap.ofClass (Unitization.inrNonUnitalStarAlgHom ℂ A) :
          A →L[ℂ] Unitization ℂ A).pullbackFunctional ψ x.snd := by
    have hinl : (Unitization.inl x.fst : Unitization ℂ A) = x.fst • 1 := by ext <;> simp
    conv_lhs => rw [← Unitization.inl_fst_add_inr_snd_eq x, hinl]
    simp [map_one_of_mem_stateSpace hψ]
  intro ψ₁ hψ₁ ψ₂ hψ₂ h
  exact DFunLike.ext _ _ fun x => by rw [key hψ₁, key hψ₂, h]

/-- A state of `Unitization ℂ A` restricting to a pure state of `A` is pure. -/
theorem mem_extremePoints_stateSpace_of_pullbackFunctional_inr {φ : WeakDual ℂ A}
    (hφ : φ ∈ extremePoints ℝ (stateSpace A)) {ψ : WeakDual ℂ (Unitization ℂ A)}
    (hψ : ψ ∈ stateSpace (Unitization ℂ A))
    (h : (PositiveContinuousLinearMap.ofClass (Unitization.inrNonUnitalStarAlgHom ℂ A) :
        A →L[ℂ] Unitization ℂ A).pullbackFunctional ψ = φ) :
    ψ ∈ extremePoints ℝ (stateSpace (Unitization ℂ A)) := by
  have hface := isExtreme_stateSpace_inter_preimage_pullbackFunctional
    (B := Unitization ℂ A) (Unitization.inrNonUnitalStarAlgHom ℂ A) hφ
  -- the face of states restricting to `φ` is the single point `ψ`
  have hE : stateSpace (Unitization ℂ A) ∩
      (PositiveContinuousLinearMap.ofClass (Unitization.inrNonUnitalStarAlgHom ℂ A) :
        A →L[ℂ] Unitization ℂ A).pullbackFunctional ⁻¹' {φ} = {ψ} :=
    Subset.antisymm (fun χ ⟨hχ, hχφ⟩ =>
      injOn_pullbackFunctional_inr_stateSpace_aux hχ hψ (hχφ.trans h.symm))
      (singleton_subset_iff.2 ⟨hψ, h⟩)
  rw [hE] at hface
  exact hface.mem_extremePoints

/-- A pure state of `Unitization ℂ A` whose restriction to `A` is a state restricts to a pure
state of `A`. -/
theorem pullbackFunctional_inr_mem_extremePoints_stateSpace {ψ : WeakDual ℂ (Unitization ℂ A)}
    (hψ : ψ ∈ extremePoints ℝ (stateSpace (Unitization ℂ A)))
    (hψA : (PositiveContinuousLinearMap.ofClass (Unitization.inrNonUnitalStarAlgHom ℂ A) :
        A →L[ℂ] Unitization ℂ A).pullbackFunctional ψ ∈ stateSpace A) :
    (PositiveContinuousLinearMap.ofClass (Unitization.inrNonUnitalStarAlgHom ℂ A) :
        A →L[ℂ] Unitization ℂ A).pullbackFunctional ψ ∈
      extremePoints ℝ (stateSpace A) := by
  refine ⟨hψA, fun χ₁ hχ₁ χ₂ hχ₂ hseg => ?_⟩
  obtain ⟨χ₁', hχ₁', rfl⟩ := surjOn_pullbackFunctional_inr_stateSpace hχ₁
  obtain ⟨χ₂', hχ₂', rfl⟩ := surjOn_pullbackFunctional_inr_stateSpace hχ₂
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  -- the combination `a χ₁' + b χ₂'` is a state of the unitization restricting as `ψ` does
  have hψ' : a • χ₁' + b • χ₂' = ψ := by
    refine injOn_pullbackFunctional_inr_stateSpace_aux
      (convex_stateSpace hχ₁' hχ₂' ha.le hb.le hab) hψ.1 ?_
    rw [← hcomb]
    exact DFunLike.ext _ _ fun x => by simp
  rw [hψ.2 hχ₁' hχ₂' ⟨a, b, ha, hb, hab, hψ'⟩]

end Unitization

section Unital

variable {A B F : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F A B] [AlgHomClass F ℂ A B] [StarHomClass F A B]

/-- Extension of states along an injective unital star homomorphism of unital C⋆-algebras. -/
private theorem surjOn_pullbackFunctional_stateSpace_of_unital (f : F)
    (hf : Function.Injective f) :
    SurjOn (PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional
      (stateSpace B) (stateSpace A) := by
  intro φ hφ
  let i : A →ₗᵢ[ℂ] B := ⟨(f : A →ₗ[ℂ] B), NonUnitalStarAlgHom.norm_map f hf⟩
  obtain ⟨ψ, hψ, hnorm⟩ := i.exists_extension_norm_eq (toStrongDual φ)
  have hrestrict (a : A) : ψ (f a) = φ a := DFunLike.congr_fun hψ a
  have h1 : ψ 1 = 1 := by
    simpa [map_one f] using (hrestrict 1).trans (map_one_of_mem_stateSpace hφ)
  refine ⟨StrongDual.toWeakDual ψ, mem_stateSpace_iff_norm_eq_one_and_map_one.2
    ⟨hnorm.trans (norm_toStrongDual_of_mem_stateSpace hφ), by simpa⟩,
    DFunLike.ext _ _ fun a => by simpa using hrestrict a⟩

/-- Extension of pure states along an injective unital star homomorphism of unital
C⋆-algebras. -/
private theorem surjOn_pullbackFunctional_extremePoints_stateSpace_of_unital (f : F)
    (hf : Function.Injective f) :
    SurjOn (PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional
      (extremePoints ℝ (stateSpace B)) (extremePoints ℝ (stateSpace A)) := by
  have h := surjOn_extremePoints_image
    (((PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional).restrictScalars
      ℝ).toContinuousAffineMap
    (isCompact_stateSpace (A := B))
  rwa [ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.coe_restrictScalars',
    (surjOn_pullbackFunctional_stateSpace_of_unital f hf).image_eq_of_mapsTo
      (mapsTo_pullbackFunctional_stateSpace f)] at h

end Unital

section Extension

variable {A B F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

/-- Restricting a state of `Unitization ℂ B` to `B` and then along `f` is restricting it along
`Unitization.starMap f` and then to `A`. -/
private theorem pullbackFunctional_pullbackFunctional_inr (f : F)
    (ψ : WeakDual ℂ (Unitization ℂ B)) :
    (PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional
        ((PositiveContinuousLinearMap.ofClass (Unitization.inrNonUnitalStarAlgHom ℂ B) :
          B →L[ℂ] Unitization ℂ B).pullbackFunctional ψ) =
      (PositiveContinuousLinearMap.ofClass (Unitization.inrNonUnitalStarAlgHom ℂ A) :
          A →L[ℂ] Unitization ℂ A).pullbackFunctional
        ((PositiveContinuousLinearMap.ofClass
          (Unitization.starMap (.ofClass f : A →⋆ₙₐ[ℂ] B)) :
          Unitization ℂ A →L[ℂ] Unitization ℂ B).pullbackFunctional ψ) :=
  DFunLike.ext _ _ fun a => by simp

/-- **Extension of states.** Along an injective star homomorphism `f : A → B` of C⋆-algebras,
every state of `A` is the restriction `φ ∘ f` of a state `φ` of `B`. Neither `A`, `B` nor `f` need
be unital. -/
theorem surjOn_pullbackFunctional_stateSpace (f : F) (hf : Function.Injective f) :
    SurjOn (PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional
      (stateSpace B) (stateSpace A) := by
  intro φ hφ
  obtain ⟨φ', hφ', rfl⟩ := surjOn_pullbackFunctional_inr_stateSpace hφ
  obtain ⟨ψ', hψ', rfl⟩ := surjOn_pullbackFunctional_stateSpace_of_unital
    (Unitization.starMap (.ofClass f : A →⋆ₙₐ[ℂ] B)) (Unitization.starMap_injective hf) hφ'
  rw [← pullbackFunctional_pullbackFunctional_inr] at hφ ⊢
  exact ⟨_,
    pullbackFunctional_mem_stateSpace_of_pullbackFunctional_pullbackFunctional_mem_stateSpace f _
      hψ' hφ, rfl⟩

/-- **Extension of pure states.** Along an injective star homomorphism `f : A → B` of C⋆-algebras,
every pure state of `A` is the restriction `φ ∘ f` of a pure state `φ` of `B`. Neither `A`, `B`
nor `f` need be unital. -/
theorem surjOn_pullbackFunctional_extremePoints_stateSpace (f : F) (hf : Function.Injective f) :
    SurjOn (PositiveContinuousLinearMap.ofClass f : A →L[ℂ] B).pullbackFunctional
      (extremePoints ℝ (stateSpace B)) (extremePoints ℝ (stateSpace A)) := by
  intro φ hφ
  obtain ⟨φ', hφ', rfl⟩ := surjOn_pullbackFunctional_inr_stateSpace hφ.1
  obtain ⟨ψ', hψ', rfl⟩ := surjOn_pullbackFunctional_extremePoints_stateSpace_of_unital
    (Unitization.starMap (.ofClass f : A →⋆ₙₐ[ℂ] B)) (Unitization.starMap_injective hf)
    (mem_extremePoints_stateSpace_of_pullbackFunctional_inr hφ hφ' rfl)
  rw [← pullbackFunctional_pullbackFunctional_inr] at hφ ⊢
  exact ⟨_, pullbackFunctional_inr_mem_extremePoints_stateSpace hψ'
    (pullbackFunctional_mem_stateSpace_of_pullbackFunctional_pullbackFunctional_mem_stateSpace f _
      hψ'.1 hφ.1), rfl⟩

end Extension

end TauCeti

namespace StarSubalgebra

open TauCeti

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Extension of states from a C⋆-subalgebra.** Every state of a closed star subalgebra `S` of a
unital C⋆-algebra `A`, containing the unit of `A`, is the restriction of a state of `A`. -/
theorem exists_mem_stateSpace_forall_apply_coe_eq (S : StarSubalgebra ℂ A)
    [IsClosed (S : Set A)] {φ : WeakDual ℂ S} (hφ : φ ∈ stateSpace S) :
    ∃ ψ ∈ stateSpace A, ∀ s : S, ψ s = φ s := by
  obtain ⟨ψ, hψ, rfl⟩ := surjOn_pullbackFunctional_stateSpace S.subtype Subtype.val_injective hφ
  exact ⟨ψ, hψ, fun s => by simp⟩

/-- **Extension of pure states from a C⋆-subalgebra.** Every pure state of a closed star subalgebra
`S` of a unital C⋆-algebra `A`, containing the unit of `A`, is the restriction of a pure state of
`A`. -/
theorem exists_mem_extremePoints_stateSpace_forall_apply_coe_eq (S : StarSubalgebra ℂ A)
    [IsClosed (S : Set A)] {φ : WeakDual ℂ S} (hφ : φ ∈ extremePoints ℝ (stateSpace S)) :
    ∃ ψ ∈ extremePoints ℝ (stateSpace A), ∀ s : S, ψ s = φ s := by
  obtain ⟨ψ, hψ, rfl⟩ :=
    surjOn_pullbackFunctional_extremePoints_stateSpace S.subtype Subtype.val_injective hφ
  exact ⟨ψ, hψ, fun s => by simp⟩

end StarSubalgebra

namespace NonUnitalStarSubalgebra

open TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Extension of states from a nonunital C⋆-subalgebra.** Every state of a closed star
subalgebra `S` of a C⋆-algebra `A` is the restriction of a state of `A`. Neither `S` nor `A` need
be unital. -/
theorem exists_mem_stateSpace_forall_apply_coe_eq (S : NonUnitalStarSubalgebra ℂ A)
    [IsClosed (S : Set A)] {φ : WeakDual ℂ S} (hφ : φ ∈ stateSpace S) :
    ∃ ψ ∈ stateSpace A, ∀ s : S, ψ s = φ s := by
  obtain ⟨ψ, hψ, rfl⟩ := surjOn_pullbackFunctional_stateSpace
    (NonUnitalStarSubalgebraClass.subtype S) Subtype.val_injective hφ
  exact ⟨ψ, hψ, fun s => by simp⟩

/-- **Extension of pure states from a nonunital C⋆-subalgebra.** Every pure state of a closed star
subalgebra `S` of a C⋆-algebra `A` is the restriction of a pure state of `A`. Neither `S` nor `A`
need be unital. -/
theorem exists_mem_extremePoints_stateSpace_forall_apply_coe_eq (S : NonUnitalStarSubalgebra ℂ A)
    [IsClosed (S : Set A)] {φ : WeakDual ℂ S} (hφ : φ ∈ extremePoints ℝ (stateSpace S)) :
    ∃ ψ ∈ extremePoints ℝ (stateSpace A), ∀ s : S, ψ s = φ s := by
  obtain ⟨ψ, hψ, rfl⟩ := surjOn_pullbackFunctional_extremePoints_stateSpace
    (NonUnitalStarSubalgebraClass.subtype S) Subtype.val_injective hφ
  exact ⟨ψ, hψ, fun s => by simp⟩

end NonUnitalStarSubalgebra

open Filter Topology
open scoped NNReal

namespace PositiveContinuousLinearMap

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section Hom

variable {B F : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [FunLike F B A] [NonUnitalAlgHomClass F ℂ B A] [StarHomClass F B A]

omit [StarOrderedRing A] [StarOrderedRing B] in
/-- A positive functional `γ` on `A` with `‖γ‖ ≤ ‖τ‖` that restricts along a star homomorphism
`f : B → A` to a positive functional `τ` of `B` has `‖γ‖ = ‖τ‖`. -/
theorem norm_eq_of_apply_map_eq (f : F) {τ : B →P[ℂ] ℂ} {γ : A →P[ℂ] ℂ}
    (hγ : ‖(γ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : B →L[ℂ] ℂ)‖) (h : ∀ b, γ (f b) = τ b) :
    ‖(γ : A →L[ℂ] ℂ)‖ = ‖(τ : B →L[ℂ] ℂ)‖ := by
  refine le_antisymm hγ (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun b ↦ ?_)
  rw [coe_toContinuousLinearMap, ← h b]
  exact ((γ : A →L[ℂ] ℂ).le_opNorm (f b)).trans
    (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le f b) (norm_nonneg _))

/-- **The extension formula.** If a positive functional `γ` on `A` with `‖γ‖ ≤ ‖τ‖` restricts
along a star homomorphism `f : B → A` to a positive functional `τ` of `B`, then
`γ(a) = lim_e γ(f(e) a f(e))` along every increasing approximate unit `e` of `B`. -/
theorem tendsto_apply_map_mul_mul_map (f : F) {τ : B →P[ℂ] ℂ} {γ : A →P[ℂ] ℂ}
    (hγ : ‖(γ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : B →L[ℂ] ℂ)‖) (h : ∀ b, γ (f b) = τ b) {l : Filter B}
    (hl : l.IsIncreasingApproximateUnit) (a : A) :
    Tendsto (fun e : B ↦ γ (f e * a * f e)) l (𝓝 (γ a)) := by
  have hN := norm_eq_of_apply_map_eq f hγ h
  set N := ‖(τ : B →L[ℂ] ℂ)‖
  have hlim : Tendsto (fun e : B ↦ 2 * Real.sqrt (N * (N - (τ e).re)) * ‖a‖) l (𝓝 0) := by
    have hre : Tendsto (fun e : B ↦ (τ e).re) l (𝓝 N) := by
      simpa [Function.comp_def] using
        (Complex.continuous_re.tendsto _).comp (τ.tendsto_nhds_opNorm hl)
    have := ((((hre.const_sub N).const_mul N).sqrt).const_mul 2).mul_const ‖a‖
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [hl.eventually_nonneg, hl.eventually_norm] with e he he1
  rw [norm_sub_rev, ← hN, ← h e]
  exact norm_apply_sub_apply_mul_mul_le γ (map_nonneg f he)
    ((NonUnitalStarAlgHom.norm_apply_le f e).trans he1) a

/-- **Uniqueness of the extension.** Let `f : B → A` be a star homomorphism whose range absorbs
`f(b) a f(b)` for all `b` and `a` (as for the inclusion of a closed ideal, or of a hereditary
subalgebra). Two positive functionals `γ₁`, `γ₂` on `A` of norm at most `‖τ‖` that restrict along
`f` to the same positive functional `τ` of `B` are equal. -/
theorem eq_of_apply_map_eq (f : F) (hf : ∀ (b : B) (a : A), ∃ c, f c = f b * a * f b)
    {τ : B →P[ℂ] ℂ} {γ₁ γ₂ : A →P[ℂ] ℂ} (hγ₁ : ‖(γ₁ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : B →L[ℂ] ℂ)‖)
    (hγ₂ : ‖(γ₂ : A →L[ℂ] ℂ)‖ ≤ ‖(τ : B →L[ℂ] ℂ)‖) (h₁ : ∀ b, γ₁ (f b) = τ b)
    (h₂ : ∀ b, γ₂ (f b) = τ b) : γ₁ = γ₂ := by
  have hl := CStarAlgebra.increasingApproximateUnit (A := B)
  have := hl.neBot
  refine ext fun a ↦ tendsto_nhds_unique (tendsto_apply_map_mul_mul_map f hγ₁ h₁ hl a) ?_
  refine (tendsto_apply_map_mul_mul_map f hγ₂ h₂ hl a).congr fun e ↦ ?_
  obtain ⟨c, hc⟩ := hf e a
  rw [← hc, h₁, h₂]

/-- A positive functional of norm one on `B` is the restriction, along an injective star
homomorphism `f : B → A`, of a positive functional of norm one on `A`. -/
private theorem exists_apply_map_eq_of_norm_eq_one (f : F) (hf : Function.Injective f)
    {τ : B →P[ℂ] ℂ} (hτ : ‖(τ : B →L[ℂ] ℂ)‖ = 1) :
    ∃ γ : A →P[ℂ] ℂ, ‖(γ : A →L[ℂ] ℂ)‖ = 1 ∧ ∀ b, γ (f b) = τ b := by
  have hτ' : StrongDual.toWeakDual (τ : B →L[ℂ] ℂ) ∈ TauCeti.stateSpace B := by
    rwa [toWeakDual_mem_stateSpace_iff]
  obtain ⟨φ, hφ, hφτ⟩ := TauCeti.surjOn_pullbackFunctional_stateSpace f hf hτ'
  obtain ⟨ω, hω1, hωφ⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
  refine ⟨ofClass ω, hω1, fun b ↦ ?_⟩
  have h1 := DFunLike.congr_fun hφτ b
  have h2 := DFunLike.congr_fun hωφ (f b)
  simp only [ContinuousLinearMap.pullbackFunctional_apply,
    PositiveContinuousLinearMap.coe_toContinuousLinearMap,
    PositiveContinuousLinearMap.coe_ofClass, StrongDual.toWeakDual_apply] at h1 h2
  rw [← h2] at h1
  simpa using h1

/-- **Existence of the extension.** Every positive functional `τ` on `B` is the restriction,
along an injective star homomorphism `f : B → A`, of a positive functional on `A` of the same
norm. -/
theorem exists_apply_map_eq (f : F) (hf : Function.Injective f) (τ : B →P[ℂ] ℂ) :
    ∃ γ : A →P[ℂ] ℂ, ‖(γ : A →L[ℂ] ℂ)‖ = ‖(τ : B →L[ℂ] ℂ)‖ ∧ ∀ b, γ (f b) = τ b := by
  -- for `τ ≠ 0`, extend the state `τ / ‖τ‖` and rescale
  set c := ‖(τ : B →L[ℂ] ℂ)‖₊ with hc
  rcases eq_zero_or_pos c with h0 | hc0
  · have hτ : (τ : B →L[ℂ] ℂ) = 0 := nnNorm_eq_zero.mp h0
    refine ⟨0, by simp [hτ], fun b ↦ ?_⟩
    simpa using (DFunLike.congr_fun hτ b).symm
  obtain ⟨γ, hγ, h⟩ := exists_apply_map_eq_of_norm_eq_one f hf (τ := c⁻¹ • τ) (by
    rw [opNorm_smul, ← coe_nnNorm, ← hc, ← NNReal.coe_mul, inv_mul_cancel₀ hc0.ne',
      NNReal.coe_one])
  refine ⟨c • γ, by rw [opNorm_smul, hγ, mul_one, hc, coe_nnNorm], fun b ↦ ?_⟩
  rw [smul_apply, h, smul_apply, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]

end Hom

section Unitization

/-- **The unitization extension is the extension from `A ⊆ A⁺¹`.** A positive functional of norm
at most `‖τ‖` on `Unitization ℂ A` that restricts to `τ` on `A` is the unitization extension
`τ⁺¹`. -/
theorem eq_unitization_of_apply_inr_eq {τ : A →P[ℂ] ℂ} {γ : Unitization ℂ A →P[ℂ] ℂ}
    (hγ : ‖(γ : Unitization ℂ A →L[ℂ] ℂ)‖ ≤ ‖(τ : A →L[ℂ] ℂ)‖) (h : ∀ a : A, γ a = τ a) :
    γ = τ.unitization :=
  eq_of_apply_map_eq (Unitization.inrNonUnitalStarAlgHom ℂ A)
    (fun b x ↦ ⟨x.fst • b * b + b * x.snd * b, by ext <;> simp [add_mul, smul_mul_assoc]⟩) hγ
    (norm_unitization τ).le (fun a ↦ by rw [Unitization.inrNonUnitalStarAlgHom_apply, h])
    (fun a ↦ by rw [Unitization.inrNonUnitalStarAlgHom_apply, unitization_apply_inr])

/-- **The extension formula for the unitization.** For a positive functional `τ` of `A`,
`τ⁺¹(x) = lim_e τ⁺¹(e x e)` along every increasing approximate unit `e` of `A`; here `e x e` lies
in `A`, where `τ⁺¹` is `τ`. -/
theorem tendsto_unitization_apply_inr_mul_mul_inr (τ : A →P[ℂ] ℂ) {l : Filter A}
    (hl : l.IsIncreasingApproximateUnit) (x : Unitization ℂ A) :
    Tendsto (fun e : A ↦ τ.unitization ((e : Unitization ℂ A) * x * e)) l
      (𝓝 (τ.unitization x)) := by
  simpa only [Unitization.inrNonUnitalStarAlgHom_apply] using
    tendsto_apply_map_mul_mul_map (Unitization.inrNonUnitalStarAlgHom ℂ A) (norm_unitization τ).le
      (fun a ↦ by rw [Unitization.inrNonUnitalStarAlgHom_apply, unitization_apply_inr]) hl x

end Unitization

end PositiveContinuousLinearMap
