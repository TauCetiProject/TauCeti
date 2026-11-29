/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Unitization
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.Nuclear

/-!
# Exactness and the unitization

A C*-algebra `A` is exact (`TauCeti.CStarAlgebra.IsExact`) if and only if its unitization
`Unitization ℂ A` is (`TauCeti.CStarAlgebra.isExact_unitization_iff`).

Both directions rest on the split extension `0 → A → A⁺ → ℂ → 0`. Write `ι : A → A⁺` for the
inclusion and `e : A⁺ → A⁺`, `(r, a) ↦ (r, 0)`, for the idempotent star homomorphism
through `ℂ`. For every C*-algebra `B` and every `x ∈ A⁺ ⊗min B`, the element `x - (e ⊗ 1) x` lies
in the image of `A ⊗min B` (`TauCeti.MinTensorProduct.sub_map_unitizationScalar_mem_range`): on
elementary tensors `a ⊗ b - e(a) ⊗ b = ι(a.snd) ⊗ b`, and the image of `A ⊗min B` is closed. So the
kernel of `e ⊗ 1` is the image of `A ⊗min B`, and `A⁺ ⊗min B` is the sum of this image and the
image of `ℂ ⊗min B`.

* If `A⁺` is exact, an element of the kernel of `A ⊗min B → A ⊗min (B/J)` comes from some
  `v ∈ A⁺ ⊗min J`, and `(e ⊗ 1) v = 0` because `e ∘ ι = 0`, so `v` comes from `A ⊗min J`.
* If `A` is exact, an element `x` of the kernel of `A⁺ ⊗min B → A⁺ ⊗min (B/J)` splits as
  `x - (e ⊗ 1) x`, handled by exactness of `A`, plus `(e ⊗ 1) x`, which factors through
  `ℂ ⊗min B` and is handled by exactness of `ℂ` (`TauCeti.CStarAlgebra.IsNuclear.isExact`).

## Main declarations

* `TauCeti.MinTensorProduct.unitizationScalar`: the star homomorphism `e : A⁺ → A⁺`.

## Main statements

* `TauCeti.MinTensorProduct.sub_map_unitizationScalar_mem_range`: `x - (e ⊗ 1) x` comes from
  `A ⊗min B`.
* `TauCeti.CStarAlgebra.isExact_unitization_iff`: `A⁺` is exact iff `A` is.
-/

public section

noncomputable section

open TensorProduct
open scoped CStarAlgebra ComplexOrder

universe w

namespace TauCeti

namespace MinTensorProduct

open CStarTensorProduct

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

variable (A) in
/-- The star homomorphism `e : A⁺ → A⁺`, `(r, a) ↦ (r, 0)`, of the unitization through `ℂ`. -/
def unitizationScalar : Unitization ℂ A →⋆ₙₐ[ℂ] Unitization ℂ A :=
  (StarAlgHom.ofId ℂ (Unitization ℂ A)).toNonUnitalStarAlgHom.comp
    (Unitization.fstStarAlgHom ℂ A).toNonUnitalStarAlgHom

@[simp]
theorem unitizationScalar_apply (x : Unitization ℂ A) :
    unitizationScalar A x = Unitization.inl x.fst := by
  simp [unitizationScalar, Unitization.fstStarAlgHom_apply, Unitization.algebraMap_eq_inl]

/-- `e` vanishes on `A`. -/
theorem unitizationScalar_comp_inr :
    (unitizationScalar A).comp (Unitization.inrNonUnitalStarAlgHom ℂ A) = 0 :=
  NonUnitalStarAlgHom.ext fun a ↦ by simp

/-- For every `x ∈ A⁺ ⊗min B`, the element `x - (e ⊗ 1) x` comes from `A ⊗min B`. -/
theorem sub_map_unitizationScalar_mem_range (x : MinTensorProduct (Unitization ℂ A) B) :
    x - map (unitizationScalar A) (NonUnitalStarAlgHom.id ℂ B) x ∈
      Set.range (map (Unitization.inrNonUnitalStarAlgHom ℂ A) (NonUnitalStarAlgHom.id ℂ B)) := by
  set R := Set.range (map (Unitization.inrNonUnitalStarAlgHom ℂ A) (NonUnitalStarAlgHom.id ℂ B))
  have hR : IsClosed R := NonUnitalStarAlgHom.isClosed_setRange _
  have hcont : Continuous fun x : MinTensorProduct (Unitization ℂ A) B ↦
      x - map (unitizationScalar A) (NonUnitalStarAlgHom.id ℂ B) x :=
    continuous_id.sub (map_continuous _)
  have hrange : Set.range (of (minCStarTensorNorm (Unitization ℂ A) B)) ⊆
      (fun x ↦ x - map (unitizationScalar A) (NonUnitalStarAlgHom.id ℂ B) x) ⁻¹' R := by
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      refine ⟨of _ (a.snd ⊗ₜ b), ?_⟩
      rw [map_of_tmul]
      dsimp only
      rw [map_of_tmul, ← map_sub]
      simp only [NonUnitalStarAlgHom.coe_id, id_eq, ← TensorProduct.sub_tmul]
      congr 2
      rw [eq_sub_iff_add_eq, unitizationScalar_apply, Unitization.inrNonUnitalStarAlgHom_apply,
        add_comm, Unitization.inl_fst_add_inr_snd_eq]
    | add t t' ht ht' =>
      obtain ⟨u, hu⟩ := ht
      obtain ⟨u', hu'⟩ := ht'
      refine ⟨u + u', ?_⟩
      simp only [map_add, hu, hu']
      abel
  exact closure_minimal hrange (hR.preimage hcont) (denseRange_of x)

end MinTensorProduct

namespace CStarAlgebra

open MinTensorProduct TwoSidedIdeal.Quotient

variable {A : Type*} [NonUnitalCStarAlgebra A]

private theorem id_injective (X : Type*) [NonUnitalCStarAlgebra X] :
    Function.Injective (NonUnitalStarAlgHom.id ℂ X) :=
  fun _ _ h ↦ h

/-- `map φ 1` and `map 1 ψ` commute. -/
private theorem map_id_map_comm {A' B B' : Type*} [NonUnitalCStarAlgebra A']
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B'] (φ : A →⋆ₙₐ[ℂ] A')
    (ψ : B →⋆ₙₐ[ℂ] B') (x : MinTensorProduct A B) :
    map φ (NonUnitalStarAlgHom.id ℂ B') (map (NonUnitalStarAlgHom.id ℂ A) ψ x) =
      map (NonUnitalStarAlgHom.id ℂ A') ψ (map φ (NonUnitalStarAlgHom.id ℂ B) x) := by
  simp only [MinTensorProduct.map_map, NonUnitalStarAlgHom.id_comp, NonUnitalStarAlgHom.comp_id]

/-- **Exactness and the unitization**: `A⁺` is exact if and only if `A` is. -/
theorem isExact_unitization_iff : IsExact.{w} (Unitization ℂ A) ↔ IsExact.{w} A := by
  set ι := Unitization.inrNonUnitalStarAlgHom ℂ A
  have hι : Function.Injective ι := Unitization.inr_injective
  constructor
  · intro hA
    refine isExact_iff.2 fun B _ J _ z hz ↦ ?_
    have h1 : map (NonUnitalStarAlgHom.id ℂ _) (mkStarAlgHom J)
        (map ι (NonUnitalStarAlgHom.id ℂ B) z) = 0 := by
      rw [← map_id_map_comm, hz, map_zero]
    obtain ⟨v, hv⟩ := (hA.exact_map B J _).1 h1
    have hinjJ : Function.Injective
        (map (NonUnitalStarAlgHom.id ℂ (Unitization ℂ A)) J.starAlgHom) :=
      map_injective (id_injective _) J.starAlgHom_injective
    have h2 : map (unitizationScalar A) (NonUnitalStarAlgHom.id ℂ J) v = 0 := by
      refine hinjJ ?_
      rw [map_zero, ← map_id_map_comm, hv, MinTensorProduct.map_map, unitizationScalar_comp_inr,
        MinTensorProduct.map_zero_left, NonUnitalStarAlgHom.zero_apply]
    obtain ⟨w, hw⟩ := sub_map_unitizationScalar_mem_range v
    rw [h2, sub_zero] at hw
    refine ⟨w, map_injective hι (id_injective _) ?_⟩
    rw [map_id_map_comm, hw, hv]
  · intro hA
    refine isExact_iff.2 fun B _ J _ x hx ↦ ?_
    set e := unitizationScalar A
    obtain ⟨z, hz⟩ := sub_map_unitizationScalar_mem_range (B := B) x
    have hqz : map (NonUnitalStarAlgHom.id ℂ A) (mkStarAlgHom J) z = 0 := by
      refine map_injective hι (id_injective _) ?_
      rw [map_zero, map_id_map_comm, hz, map_sub, hx, ← map_id_map_comm, hx, map_zero,
        sub_zero]
    obtain ⟨z', hz'⟩ := (hA.exact_map B J _).1 hqz
    set ε := (Unitization.fstStarAlgHom ℂ A).toNonUnitalStarAlgHom
    set υ := (StarAlgHom.ofId ℂ (Unitization ℂ A)).toNonUnitalStarAlgHom
    have hqw : map (NonUnitalStarAlgHom.id ℂ ℂ) (mkStarAlgHom J)
        (map ε (NonUnitalStarAlgHom.id ℂ B) x) = 0 := by
      rw [← map_id_map_comm, hx, map_zero]
    obtain ⟨w', hw'⟩ := ((IsNuclear.isExact.{w} (A := ℂ)).exact_map B J _).1 hqw
    refine ⟨map ι (NonUnitalStarAlgHom.id ℂ J) z' + map υ (NonUnitalStarAlgHom.id ℂ J) w', ?_⟩
    have he : map e (NonUnitalStarAlgHom.id ℂ B) x =
        map υ (NonUnitalStarAlgHom.id ℂ B) (map ε (NonUnitalStarAlgHom.id ℂ B) x) := by
      rw [MinTensorProduct.map_map, NonUnitalStarAlgHom.id_comp]
      rfl
    rw [map_add, ← map_id_map_comm, ← map_id_map_comm, hz', hw', ← he, hz, sub_add_cancel]

end CStarAlgebra

end TauCeti
