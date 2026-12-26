/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Category.FiniteIsocrystal.Monoidal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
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

universe u v

section Hopf

variable {E : Type u} {H : Type v} {L : Type u} [CommRing E] [Semiring H] [HopfAlgebra E H]
  [Field L] [Algebra E L] (σ : L ≃ₐ[E] L) (b : WithConv (H →ₐ[E] L))

/-! ### The Frobenius of a comodule -/

section Frobenius

variable (M : Type*) [AddCommMonoid M] [Module E M] [Comodule E H M]

/-- The Frobenius `ρ(b) ∘ (σ ⊗ id)` on the scalar extension `L ⊗[E] M` of a comodule. -/
noncomputable def pointFrobenius : L ⊗[E] M →ₛₗ[(σ : L →+* L)] L ⊗[E] M :=
  (Comodule.endOfPoint M b.ofConv).comp
    ((LinearMap.id : M →ₗ[E] M).baseChangeₛₗ (τ := (σ : L →+* L)) σ.commutes)

/-- The Frobenius on a pure tensor: `a ⊗ m ↦ ρ(b) (σ a ⊗ m)`. -/
theorem pointFrobenius_tmul (a : L) (m : M) :
    pointFrobenius σ b M (a ⊗ₜ[E] m) = Comodule.endOfPoint M b.ofConv (σ a ⊗ₜ[E] m) :=
  congrArg _ (LinearMap.baseChangeₛₗ_tmul _ _ a m)

/-- The Frobenius as the action of `b` after the extension of `σ`. -/
theorem pointFrobenius_apply (x : L ⊗[E] M) :
    pointFrobenius σ b M x =
      Comodule.pointsAction M b ((σ : L →ₐ[E] L).toLinearMap.rTensor M x) := by
  rw [← LinearEquiv.coe_toLinearMap, Comodule.pointsAction_toLinearMap]
  induction x with
  | tmul a m => exact pointFrobenius_tmul σ b M a m
  | add x y hx hy => simp only [map_add, hx, hy]

theorem pointFrobenius_bijective : Function.Bijective (pointFrobenius σ b M) := by
  rw [funext (pointFrobenius_apply σ b M)]
  exact (Comodule.pointsAction M b).bijective.comp (σ.toLinearEquiv.rTensor M).bijective

variable {M} {N : Type*} [AddCommMonoid N] [Module E N] [Comodule E H N]

/-- The scalar extension of a comodule morphism intertwines the Frobenii. -/
theorem baseChange_pointFrobenius (f : Comodule.Hom E H M N) (x : L ⊗[E] M) :
    f.toLinearMap.baseChange L (pointFrobenius σ b M x) =
      pointFrobenius σ b N (f.toLinearMap.baseChange L x) := by
  induction x with
  | tmul a m =>
    rw [LinearMap.baseChange_tmul, pointFrobenius_tmul, pointFrobenius_tmul]
    exact LinearMap.congr_fun (Comodule.baseChange_comp_endOfPoint f b.ofConv) (σ a ⊗ₜ[E] m)
  | add x y hx hy => simp only [map_add, hx, hy]

attribute [local instance] Comodule.tensor in
/-- The Frobenius of a tensor product of comodules is the tensor product of the Frobenii. -/
theorem distribBaseChange_symm_map_pointFrobenius (x : (L ⊗[E] M) ⊗[L] (L ⊗[E] N)) :
    (AlgebraTensorModule.distribBaseChange E L M N).symm
        (TensorProduct.map (pointFrobenius σ b M) (pointFrobenius σ b N) x) =
      pointFrobenius σ b (M ⊗[E] N)
        ((AlgebraTensorModule.distribBaseChange E L M N).symm x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    induction x with
    | add x x' hx hx' => simp only [add_tmul, map_add, hx, hx']
    | tmul a m =>
      induction y with
      | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
      | tmul c n =>
        rw [TensorProduct.map_tmul, pointFrobenius_tmul, pointFrobenius_tmul,
          Comodule.endOfPoint_tensor_tmul, AlgebraTensorModule.distribBaseChange_symm_tmul,
          pointFrobenius_tmul, map_mul]

end Frobenius

/-! ### The functor -/

/-- **The functor from representations to isocrystals defined by a point `b`**: it sends a finite
comodule `M` to `L ⊗[E] M` with the Frobenius `ρ(b) ∘ (σ ⊗ id)`. -/
noncomputable abbrev ofPoint : FGComoduleCat.{u, v, u} E H ⥤ FiniteIsocrystal.{u} σ where
  obj M := of σ (L ⊗[E] M) (pointFrobenius σ b M) (pointFrobenius_bijective σ b M)
  map f := ofHom (f.hom.toLinearMap.baseChange L) (baseChange_pointFrobenius σ b f.hom)
  map_id _ := hom_ext LinearMap.baseChange_id
  map_comp _ _ := hom_ext (LinearMap.baseChange_comp _ _)

variable {σ b}

/-- The functor of a point is extension of scalars on linear maps. -/
theorem ofPoint_map_hom {M N : FGComoduleCat.{u, v, u} E H} (f : M ⟶ N) :
    ((ofPoint σ b).map f).hom = f.hom.toLinearMap.baseChange L :=
  (rfl)

/-! ### The monoidal structure -/

variable (σ b) in
/-- The unit comparison `L ≅ L ⊗[E] E` of the functor of a point. -/
noncomputable def ofPointεIso :
    𝟙_ (FiniteIsocrystal.{u} σ) ≅ (ofPoint σ b).obj (𝟙_ (FGComoduleCat.{u, v, u} E H)) :=
  isoMk (D := 𝟙_ _) (D' := (ofPoint σ b).obj (𝟙_ _)) (AlgebraTensorModule.rid E L L).symm
    fun a ↦ ((pointFrobenius_tmul σ b (𝟙_ (FGComoduleCat.{u, v, u} E H)) a (1 : E)).trans
      (LinearMap.congr_fun (Comodule.endOfPoint_trivial (V := E) b.ofConv) _)).symm

theorem hom_hom_ofPointεIso :
    (ofPointεIso σ b : _ ≅ (ofPoint σ b).obj (𝟙_ (FGComoduleCat.{u, v, u} E H))).hom.hom =
      (AlgebraTensorModule.rid E L L).symm.toLinearMap :=
  isoMk_hom_hom _ _

variable (σ b) in
/-- The unit and tensor comparisons of the functor of a point are those of extension of scalars. -/
noncomputable def ofPointCoreMonoidal :
    (ofPoint σ b : FGComoduleCat.{u, v, u} E H ⥤ _).CoreMonoidal where
  εIso := ofPointεIso σ b
  μIso M N := isoMk (D := (ofPoint σ b).obj M ⊗ (ofPoint σ b).obj N)
    (D' := (ofPoint σ b).obj (M ⊗ N)) (AlgebraTensorModule.distribBaseChange E L M N).symm
    (distribBaseChange_symm_map_pointFrobenius σ b)
  μIso_hom_natural_left f N := hom_ext (by
    simp only [hom_comp, hom_whiskerRight, isoMk_hom_hom]
    have h := AlgebraTensorModule.distribBaseChange_symm_comp_map_baseChange (A := L)
      f.hom.toLinearMap (LinearMap.id (R := E) (M := N))
    rw [LinearMap.baseChange_id] at h
    exact h)
  μIso_hom_natural_right M f := hom_ext (by
    simp only [hom_comp, hom_whiskerLeft, isoMk_hom_hom]
    have h := AlgebraTensorModule.distribBaseChange_symm_comp_map_baseChange (A := L)
      (LinearMap.id (R := E) (M := M)) f.hom.toLinearMap
    rw [LinearMap.baseChange_id] at h
    exact h)
  associativity M N P := hom_ext (by
    simp only [hom_comp, hom_whiskerRight, hom_whiskerLeft, isoMk_hom_hom, hom_hom_associator,
      FGComoduleCat.associator_hom_toLinearMap]
    exact TensorProduct.ext_threefold
      AlgebraTensorModule.baseChange_assoc_distribBaseChange_symm_tmul)
  left_unitality M := hom_ext (by
    simp only [hom_comp, hom_whiskerRight, isoMk_hom_hom, hom_hom_leftUnitor,
      hom_hom_ofPointεIso, FGComoduleCat.leftUnitor_hom_toLinearMap]
    exact TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext fun x ↦ (one_smul L x).trans
      (AlgebraTensorModule.baseChange_lid_distribBaseChange_symm_one_tmul x).symm)))
  right_unitality M := hom_ext (by
    simp only [hom_comp, hom_whiskerLeft, isoMk_hom_hom, hom_hom_rightUnitor,
      hom_hom_ofPointεIso, FGComoduleCat.rightUnitor_hom_toLinearMap]
    exact TensorProduct.ext (LinearMap.ext fun x ↦ LinearMap.ext_ring ((one_smul L x).trans
      (AlgebraTensorModule.baseChange_rid_distribBaseChange_symm_tmul_one x).symm)))

variable (σ b) in
/-- **The functor of a point is monoidal.** -/
noncomputable instance instMonoidalOfPoint :
    (ofPoint σ b : FGComoduleCat.{u, v, u} E H ⥤ _).Monoidal :=
  (ofPointCoreMonoidal σ b).toMonoidal

/-- The tensor comparison of the functor of a point is that of extension of scalars. -/
@[simp]
theorem hom_μ_ofPoint (M N : FGComoduleCat.{u, v, u} E H) :
    (Functor.LaxMonoidal.μ (ofPoint σ b) M N).hom =
      (AlgebraTensorModule.distribBaseChange E L M N).symm.toLinearMap :=
  isoMk_hom_hom _ _

/-- The unit comparison of the functor of a point is that of extension of scalars. -/
@[simp]
theorem hom_ε_ofPoint :
    (Functor.LaxMonoidal.ε (ofPoint σ b : FGComoduleCat.{u, v, u} E H ⥤ _)).hom =
      (AlgebraTensorModule.rid E L L).symm.toLinearMap :=
  hom_hom_ofPointεIso

end Hopf

/-- For a commutative coordinate ring, **the functor of a point is braided**, and so it is a
symmetric monoidal functor. -/
noncomputable instance instBraidedOfPoint {E : Type u} {H : Type v} {L : Type u} [CommRing E]
    [CommSemiring H] [HopfAlgebra E H] [Field L] [Algebra E L] (σ : L ≃ₐ[E] L)
    (b : WithConv (H →ₐ[E] L)) : (ofPoint σ b : FGComoduleCat.{u, v, u} E H ⥤ _).Braided where
  braided M N := hom_ext (by
    have hβ : (β_ M N).hom.hom.toLinearMap = (TensorProduct.comm E M N).toLinearMap :=
      TensorProduct.ext' FGComoduleCat.braiding_hom_apply
    rw [hom_comp, hom_comp, hom_hom_braiding, hom_μ_ofPoint, hom_μ_ofPoint, ofPoint_map_hom, hβ]
    exact TensorProduct.ext' AlgebraTensorModule.baseChange_comm_distribBaseChange_symm_tmul)

end TauCeti.FiniteIsocrystal
