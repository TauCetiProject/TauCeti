/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive

/-!
# Base change of smooth integral models

Let `𝒢` be a smooth affine model over `O` of an affine group `G` over `K`, and let

```
O → K
↓   ↓
B → L
```

be a commutative square of commutative rings. Then `B ⊗[O] O[𝒢]` is the coordinate algebra of a
smooth model over `B` of the base change `G_L`. For a model over the `S`-integers of a number field
`K` and a finite place `v ∉ S`, the square with `B = 𝒪_v` and `L = K_v` gives a smooth model over
`𝒪_v` of the group `G` over the completion `K_v`.

The points of `G_L` with values in `L` are the points of `G` with values in `L`. When `B → L` is
injective, the integral points of the base-changed model correspond to the points of `𝒢` with values
in the image of `B`. If `𝒢` is a reductive group scheme over `O`, then the base-changed model is
reductive, so these points form a hyperspecial subgroup.

## Main declarations

* `TauCeti.IntegralModel.SmoothModel.baseChange`: the base change of a smooth model.
* `TauCeti.IntegralModel.SmoothModel.map_pointsIn_range_eq_integralPoints_baseChange`: its integral
  points.
* `TauCeti.IntegralModel.SmoothModel.isReductive_baseChange`: the base change of a reductive group
  scheme is a reductive model.
* `TauCeti.IntegralModel.SmoothModel.isHyperspecialSubgroup_map_pointsIn_range`: the points of a
  reductive group scheme over `O` with values in a local `O`-algebra `B` are hyperspecial.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.IntegralModel.SmoothModel

universe u

variable {O K : Type u} [CommRing O] [CommRing K] [Algebra O K]
  {H : FiniteTypeCommHopfAlgCat.{u, u} K} (𝒢 : SmoothModel O K H)

section CommRing

variable (B L : Type u) [CommRing B] [CommRing L] [Algebra B L] [Algebra O B] [Algebra O L]
  [IsScalarTower O B L] [Algebra K L] [IsScalarTower O K L]

/-- The base change of a smooth `O`-model of `G` along a commutative square `O → B → L`,
`O → K → L`: the smooth `B`-model of `G_L` with coordinate algebra `B ⊗[O] O[𝒢]`, whose generic
fiber is identified through `L ⊗[B] (B ⊗[O] O[𝒢]) ≅ L ⊗[O] O[𝒢] ≅ L ⊗[K] (K ⊗[O] O[𝒢])`. -/
@[expose] noncomputable def baseChange :
    SmoothModel B L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H) where
  coord := FiniteTypeCommHopfAlgCat.baseChange (K := B) 𝒢.coord
  smooth := inferInstanceAs (Algebra.Smooth B (B ⊗[O] 𝒢.coord))
  genericFiberIso :=
    FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := B) O L 𝒢.coord ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) O L 𝒢.coord).symm ≪≫
        (FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := L)).mapIso 𝒢.genericFiberIso

/-- The coordinate algebra of the base change is the base change of the coordinate algebra. -/
@[simp]
theorem baseChange_coord :
    (𝒢.baseChange B L).coord = FiniteTypeCommHopfAlgCat.baseChange (K := B) 𝒢.coord :=
  (rfl)

/-- On pure tensors, the identification of the generic fiber of the base change is the base change
of that of the original model. -/
@[simp]
theorem baseChange_genericFiberIso_hom_tmul_tmul (s : L) (b : B) (a : 𝒢.coord) :
    FiniteTypeCommHopfAlgCat.toBialgHom (𝒢.baseChange B L).genericFiberIso.hom
        (s ⊗ₜ[B] (b ⊗ₜ[O] a : B ⊗[O] 𝒢.coord)) =
      (b • s) ⊗ₜ[K] FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a) := by
  simp only [baseChange, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    FiniteTypeCommHopfAlgCat.toBialgHom_comp]
  refine (congrArg _ (congrArg _ (FiniteTypeCommHopfAlgCat.baseChangeTowerIso_hom_apply
    O L 𝒢.coord s b a))).trans ((congrArg _
      (FiniteTypeCommHopfAlgCat.baseChangeTowerIso_inv_apply O L 𝒢.coord (b • s) a)).trans ?_)
  exact FiniteTypeCommHopfAlgCat.baseChangeMap_apply_tmul _ _ _

/-- A point `g` of `G` with values in `L`, seen as a point of `G_L`, is integral for the base change
of `𝒢` to `B` exactly when it takes values in the image of `B` on the coordinate algebra of `𝒢`. -/
theorem baseChangePointsMulEquiv_mem_integralPoints_baseChange_iff [FaithfulSMul B L]
    (g : WithConv (H →ₐ[K] L)) :
    AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H) (R := L) g ∈
        (𝒢.baseChange B L).integralPoints ↔
      g ∈ 𝒢.pointsIn (IsScalarTower.toAlgHom O B L).range := by
  have key (b : B) (a : 𝒢.coord) : AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H)
      (R := L) g (FiniteTypeCommHopfAlgCat.toBialgHom (𝒢.baseChange B L).genericFiberIso.hom
        (1 ⊗ₜ[B] (b ⊗ₜ[O] a : B ⊗[O] 𝒢.coord))) =
      algebraMap B L b * g (FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom
        (1 ⊗ₜ[O] a)) := by
    rw [baseChange_genericFiberIso_hom_tmul_tmul, AlgHom.baseChangePointsMulEquiv_apply_tmul,
      smul_eq_mul, Algebra.smul_def, mul_one]
  rw [mem_integralPoints_iff, mem_pointsIn_iff]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h (1 ⊗ₜ[O] a : B ⊗[O] 𝒢.coord)
    exact ⟨c, hc.trans (by rw [key, map_one, one_mul])⟩
  · induction a using TensorProduct.inductionOn with
    | tmul b a =>
      obtain ⟨c, hc⟩ := h a
      exact key b a ▸ mul_mem ⟨b, rfl⟩ ⟨c, hc⟩
    | add a₁ a₂ h₁ h₂ =>
      have h := add_mem h₁ h₂
      rw [← map_add, ← map_add] at h
      exact (congrArg (fun t ↦ AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H) (R := L) g
        (FiniteTypeCommHopfAlgCat.toBialgHom (𝒢.baseChange B L).genericFiberIso.hom t) ∈
          (algebraMap B L).range) (tmul_add (1 : L) a₁ a₂)).mpr h

/-- **The integral points of a base-changed model.** Under the identification of the points of `G`
and of `G_L` with values in `L`, the integral points of the base change of `𝒢` to `B` are the points
of `𝒢` with values in the image of `B`. -/
theorem map_pointsIn_range_eq_integralPoints_baseChange [FaithfulSMul B L] :
    (𝒢.pointsIn (IsScalarTower.toAlgHom O B L).range).map
        (AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H) (R := L)).toMonoidHom =
      (𝒢.baseChange B L).integralPoints := by
  ext g
  obtain ⟨g, rfl⟩ :=
    (AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H) (R := L)).surjective g
  rw [baseChangePointsMulEquiv_mem_integralPoints_baseChange_iff]
  exact Subgroup.mem_map_equiv.trans (by rw [MulEquiv.symm_apply_apply])

end CommRing

section Reductive

variable {𝒢} (B L : Type u) [CommRing B] [IsLocalRing B] [Field L] [Algebra B L] [Algebra O B]
  [Algebra O L] [IsScalarTower O B L] [Algebra K L] [IsScalarTower O K L]

/-- The base change to a local ring of a model which is a reductive group scheme is a reductive
model. -/
theorem isReductive_baseChange (h𝒢 : reductiveCommHopfAlgPropertyOver O 𝒢.coord) :
    (𝒢.baseChange B L).IsReductive :=
  isReductive_of_reductiveCommHopfAlgPropertyOver (𝒢.baseChange_coord B L ▸ h𝒢.baseChange B)

/-- **Points of a reductive group scheme with values in a local ring are hyperspecial.** If the
model `𝒢` of `G` is a reductive group scheme over `O`, and `B` is a local `O`-algebra embedded in a
field `L`, then the points of `𝒢` with values in `B` form a hyperspecial subgroup of `G_L`. -/
theorem isHyperspecialSubgroup_map_pointsIn_range [FaithfulSMul B L]
    (h𝒢 : reductiveCommHopfAlgPropertyOver O 𝒢.coord) :
    IsHyperspecialSubgroup (H := FiniteTypeCommHopfAlgCat.baseChange (K := L) H) B
      ((𝒢.pointsIn (IsScalarTower.toAlgHom O B L).range).map
        (AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H) (R := L)).toMonoidHom) := by
  rw [map_pointsIn_range_eq_integralPoints_baseChange]
  exact (isReductive_baseChange B L h𝒢).isHyperspecialSubgroup

end Reductive

end TauCeti.IntegralModel.SmoothModel
