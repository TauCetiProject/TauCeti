/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
import TauCeti.Algebra.Group.Subgroup.Map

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

For a commutative `L`-algebra `L'`, the points of `G_L` with values in `L'` are the points of `G`
with values in `L'`. For a `B`-subalgebra `C` of `L'`, the points of the base-changed model with
values in `C` correspond to the points of `𝒢` with values in `C`. In particular, when `B → L` is
injective, its integral points correspond to the points of `𝒢` with values in the image of `B`. If
moreover `B` is local, `L` is a field and `𝒢` is a reductive group scheme over `O`, then the
base-changed model is reductive, so these points form a hyperspecial subgroup.

## Main declarations

* `TauCeti.IntegralModel.SmoothModel.baseChange`: the base change of a smooth model, with generic
  fiber identified through `SmoothModel.baseChangeGenericFiberIso`.
* `TauCeti.IntegralModel.SmoothModel.map_pointsIn_restrictScalars_eq_pointsIn_baseChange`: its
  points with values in a `B`-subalgebra of an `L`-algebra.
* `TauCeti.IntegralModel.SmoothModel.map_pointsIn_range_eq_integralPoints_baseChange`: its integral
  points, when `B → L` is injective.
* `TauCeti.IntegralModel.SmoothModel.isReductive_baseChange`: for `B` local and `L` a field, the
  base change of a reductive group scheme is a reductive model.
* `TauCeti.IntegralModel.SmoothModel.isHyperspecialSubgroup_map_pointsIn_range`: the points of a
  reductive group scheme over `O` with values in a local `O`-algebra `B` embedded in a field `L`
  are hyperspecial.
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

/-- The identification `L ⊗[B] (B ⊗[O] O[𝒢]) ≅ L ⊗[O] O[𝒢] ≅ L ⊗[K] (K ⊗[O] O[𝒢]) ≅ L ⊗[K] H` of
the generic fiber of the base change of a smooth model. -/
noncomputable def baseChangeGenericFiberIso :
    FiniteTypeCommHopfAlgCat.baseChange (K := L)
        (FiniteTypeCommHopfAlgCat.baseChange (K := B) 𝒢.coord) ≅
      FiniteTypeCommHopfAlgCat.baseChange (K := L) H :=
  FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := B) O L 𝒢.coord ≪≫
    (FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := K) O L 𝒢.coord).symm ≪≫
      (FiniteTypeCommHopfAlgCat.baseChangeFunctor (K := L)).mapIso 𝒢.genericFiberIso

/-- On pure tensors, the identification of the generic fiber of the base change is the base change
of that of the original model. -/
@[simp]
theorem baseChangeGenericFiberIso_hom_tmul_tmul (s : L) (b : B) (a : 𝒢.coord) :
    FiniteTypeCommHopfAlgCat.toBialgHom (𝒢.baseChangeGenericFiberIso B L).hom
        (s ⊗ₜ[B] (b ⊗ₜ[O] a)) =
      (b • s) ⊗ₜ[K] FiniteTypeCommHopfAlgCat.toBialgHom 𝒢.genericFiberIso.hom (1 ⊗ₜ[O] a) := by
  rw [baseChangeGenericFiberIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    FiniteTypeCommHopfAlgCat.baseChangeFunctor_map, FiniteTypeCommHopfAlgCat.toBialgHom_comp,
    FiniteTypeCommHopfAlgCat.toBialgHom_comp, BialgHom.comp_apply, BialgHom.comp_apply,
    FiniteTypeCommHopfAlgCat.baseChangeTowerIso_hom_apply,
    FiniteTypeCommHopfAlgCat.baseChangeTowerIso_inv_apply,
    FiniteTypeCommHopfAlgCat.baseChangeMap_apply_tmul]

/-- The base change of a smooth `O`-model of `G` along a commutative square `O → B → L`,
`O → K → L`: the smooth `B`-model of `G_L` with coordinate algebra `B ⊗[O] O[𝒢]`, whose generic
fiber is identified through `baseChangeGenericFiberIso`. -/
noncomputable def baseChange :
    SmoothModel B L (FiniteTypeCommHopfAlgCat.baseChange (K := L) H) where
  coord := FiniteTypeCommHopfAlgCat.baseChange (K := B) 𝒢.coord
  smooth := inferInstanceAs (Algebra.Smooth B (B ⊗[O] 𝒢.coord))
  genericFiberIso := 𝒢.baseChangeGenericFiberIso B L

/-- The coordinate algebra of the base change is the base change of the coordinate algebra. -/
@[simp]
theorem baseChange_coord :
    (𝒢.baseChange B L).coord = FiniteTypeCommHopfAlgCat.baseChange (K := B) 𝒢.coord :=
  (rfl)

/-- The generic fiber isomorphism of the base change is `baseChangeGenericFiberIso`, transported
along `baseChange_coord`. -/
@[simp]
theorem baseChange_genericFiberIso :
    (𝒢.baseChange B L).genericFiberIso =
      eqToIso (congrArg (FiniteTypeCommHopfAlgCat.baseChange (K := L)) (𝒢.baseChange_coord B L)) ≪≫
        𝒢.baseChangeGenericFiberIso B L := by
  -- `baseChange_coord` holds by `rfl`, so the transport `eqToHom` is the identity.
  ext1
  exact (Category.id_comp _).symm

section PointsIn

variable {L' : Type*} [CommRing L'] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
  [Algebra B L'] [IsScalarTower B L L'] [Algebra O L'] [IsScalarTower O K L'] [IsScalarTower O B L']
  (C : Subalgebra B L')

/-- For an `L`-algebra `L'` and a `B`-subalgebra `C` of `L'`, a point `g` of `G` with values in
`L'`, seen as a point of `G_L`, takes values in `C` on the coordinate algebra of the base change of
`𝒢` to `B` exactly when it takes values in `C` on the coordinate algebra of `𝒢`. -/
@[simp]
theorem baseChangePointsMulEquiv_mem_pointsIn_baseChange_iff (g : WithConv (H →ₐ[K] L')) :
    AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H) (R := L') g ∈
        (𝒢.baseChange B L).pointsIn C ↔
      g ∈ 𝒢.pointsIn (C.restrictScalars O) := by
  have hs : Algebra.adjoin B (A := B ⊗[O] 𝒢.coord)
      ((fun a : 𝒢.coord ↦ (1 : B) ⊗ₜ[O] a) '' Set.univ) = ⊤ :=
    Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ (Algebra.adjoin_univ _ _)
  rw [mem_pointsIn_iff_of_genericFiberIso_eq _ _ (𝒢.baseChange_coord B L)
    (𝒢.baseChange_genericFiberIso B L) hs, mem_pointsIn_iff]
  refine Set.forall_mem_image.trans <| forall_congr' fun a ↦ ?_
  rw [baseChangeGenericFiberIso_hom_tmul_tmul, AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul,
    one_smul, Subalgebra.mem_restrictScalars]
  simp only [Set.mem_univ, true_implies]

/-- **The points of a base-changed model.** For an `L`-algebra `L'` and a `B`-subalgebra `C` of
`L'`, the points with values in `C` of the base change of `𝒢` to `B` are the points of `𝒢` with
values in `C`, under the identification of the points of `G` and of `G_L` with values in `L'`. -/
theorem map_pointsIn_restrictScalars_eq_pointsIn_baseChange :
    (𝒢.pointsIn (C.restrictScalars O)).map
        (AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H) (R := L')).toMonoidHom =
      (𝒢.baseChange B L).pointsIn C :=
  Subgroup.map_equiv_eq_of_forall_mem_iff _ fun g ↦
    𝒢.baseChangePointsMulEquiv_mem_pointsIn_baseChange_iff B L C g

end PointsIn

/-- **The integral points of a base-changed model.** When `B → L` is injective, the integral points
of the base change of `𝒢` to `B` are the points of `𝒢` with values in the image of `B`, under the
identification of the points of `G` and of `G_L` with values in `L`. -/
theorem map_pointsIn_range_eq_integralPoints_baseChange [FaithfulSMul B L] :
    (𝒢.pointsIn (IsScalarTower.toAlgHom O B L).range).map
        (AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H) (R := L)).toMonoidHom =
      (𝒢.baseChange B L).integralPoints := by
  have h : (⊥ : Subalgebra B L).restrictScalars O = (IsScalarTower.toAlgHom O B L).range := by
    ext x
    simp [Algebra.mem_bot]
  rw [integralPoints_eq_pointsIn_bot, ← map_pointsIn_restrictScalars_eq_pointsIn_baseChange, h]

/-- When `B → L` is injective, a point `g` of `G` with values in `L`, seen as a point of `G_L`, is
integral for the base change of `𝒢` to `B` exactly when it takes values in the image of `B` on the
coordinate algebra of `𝒢`. -/
@[simp]
theorem baseChangePointsMulEquiv_mem_integralPoints_baseChange_iff [FaithfulSMul B L]
    (g : WithConv (H →ₐ[K] L)) :
    AlgHom.baseChangePointsMulEquiv (k := K) (K := L) (A := H) (R := L) g ∈
        (𝒢.baseChange B L).integralPoints ↔
      g ∈ 𝒢.pointsIn (IsScalarTower.toAlgHom O B L).range := by
  rw [← map_pointsIn_range_eq_integralPoints_baseChange]
  exact Subgroup.mem_map_equiv.trans (by rw [MulEquiv.symm_apply_apply])

end CommRing

section Reductive

variable {𝒢} (B L : Type u) [CommRing B] [IsLocalRing B] [Field L] [Algebra B L] [Algebra O B]
  [Algebra O L] [IsScalarTower O B L] [Algebra K L] [IsScalarTower O K L]

/-- For `B` a local ring and `L` a field, the base change to `B` of a model which is a reductive
group scheme is a reductive model. -/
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
