/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear.Basic
public import TauCeti.Algebra.Category.FiniteIsocrystal.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The tensor functor from representations to isocrystals defined by a point

Let `σ` be an automorphism of a field `L` over a commutative ring `E`, let `G` be an affine group
over `E` with coordinate ring `H`, and let `b` be an `L`-valued point of `G`. For a finite
representation `ρ : G → GL(M)`, that is, a finite `H`-comodule `M`, the space `L ⊗[E] M` with the
Frobenius `ρ(b) ∘ (σ ⊗ id)` is a finite isocrystal. This defines the functor
`TauCeti.FiniteIsocrystal.ofPoint σ b`. It is a symmetric monoidal functor, with the usual
comparison `(L ⊗ M) ⊗ (L ⊗ N) ≅ L ⊗ (M ⊗ N)` of extension of scalars.

For `L` the completed maximal unramified extension of `ℚ_p` with its Frobenius `σ`, this is the
isocrystal with `G`-structure defined by `b`.

## Main definitions

* `TauCeti.FiniteIsocrystal.ofPoint σ b`: the functor `M ↦ (L ⊗[E] M, b σ)`.

## Main results

* `TauCeti.FiniteIsocrystal.instMonoidalOfPoint` and `TauCeti.FiniteIsocrystal.instBraidedOfPoint`:
  the functor is symmetric monoidal.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §3.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct WithConv

namespace TauCeti.FiniteIsocrystal

universe u v w x

section Functor

variable {E : Type u} {H : Type v} {L : Type x} [CommRing E] [Semiring H] [HopfAlgebra E H]
  [Field L] [Algebra E L] (σ : L ≃ₐ[E] L) (b : WithConv (H →ₐ[E] L))

/-! ### The functor -/

/-- **The functor from representations to isocrystals defined by a point `b`**: it sends a finite
comodule `M` to `L ⊗[E] M` with the Frobenius `ρ(b) ∘ (σ ⊗ id)`, which is
`TauCeti.Comodule.semilinearEndOfPoint`. -/
noncomputable abbrev ofPoint : FGComoduleCat.{u, v, w} E H ⥤ FiniteIsocrystal.{max x w} σ where
  obj M := of σ (L ⊗[E] M) (Comodule.semilinearEndOfPoint M (σ : L →ₐ[E] L) b)
    (Comodule.semilinearEndOfPoint_bijective σ b)
  map f := ofHom (f.hom.toLinearMap.baseChange L)
    (Comodule.baseChange_semilinearEndOfPoint (σ : L →ₐ[E] L) f.hom b)
  map_id _ := hom_ext (by
    simp only [hom_id, FGComoduleCat.toLinearMap_id, LinearMap.baseChange_id])
  map_comp _ _ := hom_ext (by
    simp only [hom_comp, FGComoduleCat.toLinearMap_comp, LinearMap.baseChange_comp])

variable {σ b}

/-- The Frobenius of the isocrystal of a comodule is the semilinear action of the point. -/
@[simp]
theorem ofPoint_obj_frobenius (M : FGComoduleCat.{u, v, w} E H) :
    ((ofPoint σ b).obj M).frobenius = Comodule.semilinearEndOfPoint M (σ : L →ₐ[E] L) b :=
  (rfl)

/-- On a pure tensor, the Frobenius applies `σ` to the scalar and then acts by the point. -/
theorem ofPoint_obj_frobenius_tmul (M : FGComoduleCat.{u, v, w} E H) (a : L) (m : M) :
    ((ofPoint σ b).obj M).frobenius (a ⊗ₜ[E] m) =
      Comodule.endOfPoint M b.ofConv (σ a ⊗ₜ[E] m) :=
  -- By definition the Frobenius is `semilinearEndOfPoint`; `rw [ofPoint_obj_frobenius]` is
  -- ill-typed here, because the type of the map mentions the object.
  Comodule.semilinearEndOfPoint_tmul (σ : L →ₐ[E] L) b a m

/-- The functor of a point is extension of scalars on linear maps. -/
@[simp]
theorem ofPoint_map_hom {M N : FGComoduleCat.{u, v, w} E H} (f : M ⟶ N) :
    ((ofPoint σ b).map f).hom = f.hom.toLinearMap.baseChange L :=
  (rfl)

end Functor

section Monoidal

variable {E : Type u} {H : Type v} {L : Type u} [CommRing E] [Semiring H] [HopfAlgebra E H]
  [Field L] [Algebra E L] {σ : L ≃ₐ[E] L} {b : WithConv (H →ₐ[E] L)}

/-! ### The monoidal structure -/

variable (σ b) in
/-- The unit comparison `L ≅ L ⊗[E] E` of the functor of a point. -/
private noncomputable def ofPointεIso :
    𝟙_ (FiniteIsocrystal.{u} σ) ≅ (ofPoint σ b).obj (𝟙_ (FGComoduleCat.{u, v, u} E H)) :=
  isoMk (D := 𝟙_ _) (D' := (ofPoint σ b).obj (𝟙_ _)) (AlgebraTensorModule.rid E L L).symm
    fun a ↦ by
      -- The tensor unit carries the trivial coaction, so the point acts trivially on it.
      have h : Comodule.endOfPoint (𝟙_ (FGComoduleCat.{u, v, u} E H)) b.ofConv = LinearMap.id :=
        Comodule.endOfPoint_trivial (V := E) _
      have hr (c : L) : (AlgebraTensorModule.rid E L L).symm c = c ⊗ₜ[E] (1 : E) :=
        AlgebraTensorModule.rid_symm_apply ..
      rw [tensorUnit_frobenius_apply]
      rw [hr, hr, ofPoint_obj_frobenius_tmul, h, LinearMap.id_apply]

private theorem ofPointεIso_hom_hom :
    (ofPointεIso σ b : _ ≅ (ofPoint σ b).obj (𝟙_ (FGComoduleCat.{u, v, u} E H))).hom.hom =
      (AlgebraTensorModule.rid E L L).symm.toLinearMap :=
  isoMk_hom_hom _ _

variable (σ b) in
/-- The tensor comparison `(L ⊗[E] M) ⊗[L] (L ⊗[E] N) ≅ L ⊗[E] (M ⊗[E] N)` of the functor of a
point. -/
private noncomputable def ofPointμIso (M N : FGComoduleCat.{u, v, u} E H) :
    (ofPoint σ b).obj M ⊗ (ofPoint σ b).obj N ≅ (ofPoint σ b).obj (M ⊗ N) :=
  isoMk (D := (ofPoint σ b).obj M ⊗ (ofPoint σ b).obj N) (D' := (ofPoint σ b).obj (M ⊗ N))
    (AlgebraTensorModule.distribBaseChange E L M N).symm
    -- By definition the Frobenius of a tensor product of isocrystals is `TensorProduct.map`.
    (Comodule.distribBaseChange_symm_map_semilinearEndOfPoint (σ : L →ₐ[E] L) b)

private theorem ofPointμIso_hom_hom (M N : FGComoduleCat.{u, v, u} E H) :
    (ofPointμIso σ b M N).hom.hom =
      (AlgebraTensorModule.distribBaseChange E L M N).symm.toLinearMap :=
  isoMk_hom_hom _ _

variable (σ b) in
/-- The unit and tensor comparisons of the functor of a point are those of extension of scalars. -/
private noncomputable def ofPointCoreMonoidal :
    (ofPoint σ b : FGComoduleCat.{u, v, u} E H ⥤ _).CoreMonoidal where
  εIso := ofPointεIso σ b
  μIso := ofPointμIso σ b
  μIso_hom_natural_left f N := hom_ext (by
    rw [← MonoidalCategory.tensorHom_id f N]
    simp only [hom_comp, hom_whiskerRight, ofPointμIso_hom_hom,
      FGComoduleCat.tensorHom_toLinearMap, FGComoduleCat.toLinearMap_id, LinearMap.rTensor_def]
    have h := AlgebraTensorModule.distribBaseChange_symm_comp_map_baseChange (A := L)
      f.hom.toLinearMap (LinearMap.id (R := E) (M := N))
    rw [LinearMap.baseChange_id] at h
    -- `ofPoint_map_hom` does not rewrite under the whiskering; `h` matches the goal because the
    -- map of `ofPoint` on `f` is by definition `f.hom.toLinearMap.baseChange L`.
    exact h)
  μIso_hom_natural_right M f := hom_ext (by
    rw [← MonoidalCategory.id_tensorHom M f]
    simp only [hom_comp, hom_whiskerLeft, ofPointμIso_hom_hom,
      FGComoduleCat.tensorHom_toLinearMap, FGComoduleCat.toLinearMap_id, LinearMap.lTensor_def]
    have h := AlgebraTensorModule.distribBaseChange_symm_comp_map_baseChange (A := L)
      (LinearMap.id (R := E) (M := M)) f.hom.toLinearMap
    rw [LinearMap.baseChange_id] at h
    -- `ofPoint_map_hom` does not rewrite under the whiskering; `h` matches the goal because the
    -- map of `ofPoint` on `f` is by definition `f.hom.toLinearMap.baseChange L`.
    exact h)
  associativity M N P := hom_ext (by
    simp only [hom_comp, hom_whiskerRight, hom_whiskerLeft, ofPointμIso_hom_hom, hom_hom_associator,
      FGComoduleCat.associator_hom_toLinearMap]
    exact TensorProduct.ext_threefold
      AlgebraTensorModule.baseChange_assoc_distribBaseChange_symm_tmul)
  left_unitality M := hom_ext (by
    simp only [hom_comp, hom_whiskerRight, ofPointμIso_hom_hom, hom_hom_leftUnitor,
      ofPointεIso_hom_hom, FGComoduleCat.leftUnitor_hom_toLinearMap]
    refine TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext fun x ↦ ?_))
    simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,
      TensorProduct.lid_tmul, one_smul]
    -- `rTensor_tmul` does not rewrite here, because the module structure on the tensor unit is
    -- that of `L` only up to unfolding. By definition the argument is `(1 ⊗ₜ 1) ⊗ₜ x`.
    exact (AlgebraTensorModule.baseChange_lid_distribBaseChange_symm_one_tmul x).symm)
  right_unitality M := hom_ext (by
    simp only [hom_comp, hom_whiskerLeft, ofPointμIso_hom_hom, hom_hom_rightUnitor,
      ofPointεIso_hom_hom, FGComoduleCat.rightUnitor_hom_toLinearMap]
    refine TensorProduct.ext (LinearMap.ext fun x ↦ LinearMap.ext_ring ?_)
    simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,
      TensorProduct.rid_tmul, one_smul]
    -- `lTensor_tmul` does not rewrite here, because the module structure on the tensor unit is
    -- that of `L` only up to unfolding. By definition the argument is `x ⊗ₜ (1 ⊗ₜ 1)`.
    exact (AlgebraTensorModule.baseChange_rid_distribBaseChange_symm_tmul_one x).symm)

variable (σ b) in
/-- **The functor of a point is monoidal.** -/
@[no_expose]
noncomputable instance instMonoidalOfPoint :
    (ofPoint σ b : FGComoduleCat.{u, v, u} E H ⥤ _).Monoidal :=
  (ofPointCoreMonoidal σ b).toMonoidal

-- `μ`, `ε`, `δ` and `η` of `CoreMonoidal.toMonoidal` are by definition the homs and inverses of
-- `μIso` and `εIso`; the four lemmas below rely on this.

/-- The tensor comparison of the functor of a point is that of extension of scalars. -/
@[simp]
theorem ofPoint_μ_hom (M N : FGComoduleCat.{u, v, u} E H) :
    (Functor.LaxMonoidal.μ (ofPoint σ b) M N).hom =
      (AlgebraTensorModule.distribBaseChange E L M N).symm.toLinearMap :=
  ofPointμIso_hom_hom M N

/-- The unit comparison of the functor of a point is that of extension of scalars. -/
@[simp]
theorem ofPoint_ε_hom :
    (Functor.LaxMonoidal.ε (ofPoint σ b : FGComoduleCat.{u, v, u} E H ⥤ _)).hom =
      (AlgebraTensorModule.rid E L L).symm.toLinearMap :=
  ofPointεIso_hom_hom

/-- The inverse tensor comparison of the functor of a point is that of extension of scalars. -/
@[simp]
theorem ofPoint_δ_hom (M N : FGComoduleCat.{u, v, u} E H) :
    (Functor.OplaxMonoidal.δ (ofPoint σ b) M N).hom =
      (AlgebraTensorModule.distribBaseChange E L M N).toLinearMap :=
  isoMk_inv_hom _ _

/-- The inverse unit comparison of the functor of a point is that of extension of scalars. -/
@[simp]
theorem ofPoint_η_hom :
    (Functor.OplaxMonoidal.η (ofPoint σ b : FGComoduleCat.{u, v, u} E H ⥤ _)).hom =
      (AlgebraTensorModule.rid E L L).toLinearMap :=
  isoMk_inv_hom _ _

end Monoidal

/-- For a commutative coordinate ring, **the functor of a point is braided**, and so it is a
symmetric monoidal functor. -/
noncomputable instance instBraidedOfPoint {E : Type u} {H : Type v} {L : Type u} [CommRing E]
    [CommSemiring H] [HopfAlgebra E H] [Field L] [Algebra E L] (σ : L ≃ₐ[E] L)
    (b : WithConv (H →ₐ[E] L)) : (ofPoint σ b : FGComoduleCat.{u, v, u} E H ⥤ _).Braided where
  braided M N := hom_ext (by
    have hβ : (β_ M N).hom.hom.toLinearMap = (TensorProduct.comm E M N).toLinearMap :=
      TensorProduct.ext' FGComoduleCat.braiding_hom_apply
    rw [hom_comp, hom_comp, hom_hom_braiding, ofPoint_μ_hom, ofPoint_μ_hom, ofPoint_map_hom, hβ]
    exact TensorProduct.ext' AlgebraTensorModule.baseChange_comm_distribBaseChange_symm_tmul)

end TauCeti.FiniteIsocrystal
