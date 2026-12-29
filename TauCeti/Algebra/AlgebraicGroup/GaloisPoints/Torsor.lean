/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Cofree
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.ContinuousDescent
public import TauCeti.FieldTheory.Galois.Algebra.Form
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# The torsor of a Galois cocycle

Let `L / k` be a Galois extension, possibly of infinite degree, and let `G` be an affine group over
`k` with coordinate Hopf algebra `H`. A continuous 1-cocycle `c` of `Gal(L/k)` with values in `G(L)`
twists the descent action on the trivial right torsor `G_L` to `x ↦ c_σ σ(x)`. The twisted maps
satisfy `T_σ(xg) = T_σ(x) σ(g)`. Thus the invariants of the twisted action on `L ⊗[k] H` form the
coordinate algebra of a right `G`-torsor over `k`. This torsor becomes trivial over `L`.

The group `G` need not be commutative, smooth or of finite type.

## Main definitions

* `TauCeti.NonabelianH1.Cocycle.torsorTwistedAction`: the action of `Gal(L/k)` on `L ⊗[k] H`
  twisted by a cocycle.
* `TauCeti.NonabelianH1.Cocycle.torsorAlgebra`: its algebra of invariants, the coordinate algebra
  of the torsor of the cocycle, with its coaction of `H`.

## Main results

* `TauCeti.NonabelianH1.Cocycle.productMap_torsorTwistedAction`: on the points in `G(L)` the
  twisted action is
  `x ↦ c_σ σ(x)`.
* `TauCeti.NonabelianH1.Cocycle.isTorsor_torsorAlgebra`: the invariants are a torsor over `k`.
* `TauCeti.NonabelianH1.Cocycle.coact_torsorBaseChangeEquiv`: the trivialization over `L` commutes
  with the coactions.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 3.50.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, III.1.
-/

public section

open scoped TensorProduct AlgEquiv
open WithConv

namespace TauCeti

open ComoduleAlgebra

variable {k L H : Type*} [Field k] [Field L] [Algebra k L] [Semiring H] [_root_.HopfAlgebra k H]

-- The coaction of `H` on the coordinate algebra `L ⊗[k] H` of the trivial torsor `G_L`.
attribute [local instance] ComoduleAlgebra.cofree

namespace NonabelianH1.Cocycle

-- Translation on functions uses the inverse point because pullback reverses composition.
private noncomputable def pull (g : GaloisPoints k H L) : L ⊗[k] H →ₐ[k] L ⊗[k] H :=
  translate (AlgHom.id k L) ((GaloisPoints.equiv k H L).symm g⁻¹)

private theorem pull_mul (g h : GaloisPoints k H L) (x : L ⊗[k] H) :
    pull (g * h) x = pull g (pull h x) := by
  rw [← AlgHom.comp_apply, pull, pull, pull, translate_comp_translate]
  simp only [AlgHom.id_comp, AlgHom.mapValue_id, MonoidHom.id_apply, mul_inv_rev, _root_.map_mul]

private theorem pull_one (x : L ⊗[k] H) :
    pull (1 : GaloisPoints k H L) x = x := by
  rw [pull, inv_one, _root_.map_one, translate_one, Algebra.TensorProduct.map_id, AlgHom.id_apply]

private noncomputable def leftTranslation :
    GaloisPoints k H L →ₜ* (L ⊗[k] H ≃ₐ[L] L ⊗[k] H) where
  toFun g :=
    { toFun := pull g
      invFun := pull g⁻¹
      left_inv := fun x ↦ by rw [← pull_mul, inv_mul_cancel, pull_one]
      right_inv := fun x ↦ by rw [← pull_mul, mul_inv_cancel, pull_one]
      map_mul' := _root_.map_mul (pull g)
      map_add' := _root_.map_add (pull g)
      map_smul' := fun a x ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, _root_.map_mul, pull, translate_algebraMap,
          AlgHom.id_apply] }
  map_one' := AlgEquiv.ext pull_one
  map_mul' g h := AlgEquiv.ext (pull_mul g h)
  continuous_toFun := continuous_of_discreteTopology

private theorem leftTranslation_apply (g : GaloisPoints k H L) (x : L ⊗[k] H) :
    leftTranslation g x = translate (AlgHom.id k L) ((GaloisPoints.equiv k H L).symm g⁻¹) x :=
  -- Evaluation projects the forward function of the equivalence, namely `pull g`.
  (rfl)

private theorem leftTranslation_smul (g : GaloisPoints k H L) (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    leftTranslation g (σ • x) = translate σ.toAlgHom ((GaloisPoints.equiv k H L).symm g⁻¹) x := by
  rw [leftTranslation_apply, ← ScalarAut.algebraTensorProductMap_eq_smul, ← translate_one,
    ← AlgHom.comp_apply, translate_comp_translate, AlgHom.id_comp, _root_.map_one, one_mul]

private theorem leftTranslation_equivariant (σ : L ≃ₐ[k] L) (g : GaloisPoints k H L) :
    leftTranslation (σ • g) = σ • leftTranslation g := by
  apply AlgEquiv.ext
  intro x
  rw [AlgEquiv.scalarConj_smul_apply, leftTranslation_apply g,
    ← ScalarAut.algebraTensorProductMap_eq_smul σ, ← translate_one,
    ← AlgHom.comp_apply, translate_comp_translate, AlgHom.comp_id, mul_one]
  rw [← GaloisPoints.equiv_symm_smul, smul_inv', ← leftTranslation_smul,
    ScalarAut.smul_inv_smul_tensor]

section Integral

variable (c : Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)) [Algebra.IsIntegral k L]

/-- The action of `Gal(L/k)` on the coordinate algebra `L ⊗[k] H` of `G_L`, twisted by
a continuous cocycle `c` with values in `G(L)`. On points it is `x ↦ c_σ σ(x)`. -/
noncomputable def torsorTwistedAction : ContinuousSemilinearAction k L (L ⊗[k] H) :=
  (c.map (.id _) leftTranslation
    (fun σ g ↦ leftTranslation_equivariant σ g)).twistedAction

private theorem torsorTwistedAction_ρ_apply (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    c.torsorTwistedAction.ρ σ x =
      translate σ.toAlgHom ((GaloisPoints.equiv k H L).symm (c σ)⁻¹) x := by
  rw [torsorTwistedAction, twistedAction_ρ_apply]
  have h := Cocycle.map_apply (ContinuousMonoidHom.id (L ≃ₐ[k] L)) leftTranslation
    (fun τ g ↦ leftTranslation_equivariant τ g) c σ
  exact (congrArg (fun e : L ⊗[k] H ≃ₐ[L] L ⊗[k] H ↦ e (σ • x)) h).trans
    (leftTranslation_smul (c σ) σ x)

/-- At a group element where the cocycle is trivial, only the scalar factor changes. -/
theorem torsorTwistedAction_ρ_eq_smul {σ : L ≃ₐ[k] L} (hσ : c σ = 1) (x : L ⊗[k] H) :
    c.torsorTwistedAction.ρ σ x = σ • x := by
  rw [torsorTwistedAction_ρ_apply, hσ, inv_one, _root_.map_one, translate_one,
    ScalarAut.algebraTensorProductMap_eq_smul]

/-- The trivial cocycle gives the ordinary scalar action. -/
@[simp]
theorem one_torsorTwistedAction_ρ (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    (1 : Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)).torsorTwistedAction.ρ σ x = σ • x :=
  torsorTwistedAction_ρ_eq_smul (1 : Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)) (one_apply σ) x

/-- The twisted action on pure tensors is `a ⊗ h ↦ σ a • (c_σ⁻¹ ⊗ id) (Δ h)`. -/
@[simp]
theorem torsorTwistedAction_ρ_tmul (σ : L ≃ₐ[k] L) (a : L) (h : H) :
    c.torsorTwistedAction.ρ σ (a ⊗ₜ h) =
      σ a • Algebra.TensorProduct.map ((GaloisPoints.equiv k H L).symm (c σ)⁻¹).ofConv
        (AlgHom.id k H) (Coalgebra.comul (R := k) h) := by
  rw [torsorTwistedAction_ρ_apply, translate_tmul, AlgHom.translatedAlgHom_apply,
    Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, AlgEquiv.toAlgHom_apply,
    Algebra.algebraMap_self_apply]

/-- **The twisted action on points.** The function `ρ_σ f` has the value `σ (f x)` at the point
`c_σ σ(x)`, for `f` in `L ⊗[k] H` and `x` in `G(L)`. -/
theorem productMap_torsorTwistedAction (σ : L ≃ₐ[k] L) (x : GaloisPoints k H L) (f : L ⊗[k] H) :
    Algebra.TensorProduct.productMap (AlgHom.id k L)
        ((GaloisPoints.equiv k H L).symm (c σ * σ • x)).ofConv
        (c.torsorTwistedAction.ρ σ f) =
      σ (Algebra.TensorProduct.productMap (AlgHom.id k L) ((GaloisPoints.equiv k H L).symm x).ofConv
        f) := by
  rw [torsorTwistedAction_ρ_apply]
  have key := lift_comp_translate (AlgHom.id k L) ((GaloisPoints.equiv k H L).symm (c σ * σ • x))
    σ.toAlgHom ((GaloisPoints.equiv k H L).symm (c σ)⁻¹)
  rw [AlgHom.id_comp, AlgHom.mapValue_id, MonoidHom.id_apply, ← _root_.map_mul,
    inv_mul_cancel_left, GaloisPoints.equiv_symm_smul, AlgHom.mapValue_apply, ofConv_toConv,
    ← Algebra.TensorProduct.productMap_eq_lift, ← Algebra.TensorProduct.productMap_eq_lift] at key
  have he : σ.toAlgHom.comp (Algebra.TensorProduct.productMap (AlgHom.id k L)
      ((GaloisPoints.equiv k H L).symm x).ofConv) =
      Algebra.TensorProduct.productMap σ.toAlgHom
        (σ.toAlgHom.comp ((GaloisPoints.equiv k H L).symm x).ofConv) := by
    rw [Algebra.TensorProduct.comp_productMap, AlgHom.comp_id]
  exact DFunLike.congr_fun (key.trans he.symm) f

/-- The twisted action commutes with the coaction by right translation. -/
theorem coact_torsorTwistedAction (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    Comodule.coact (R := k) (C := H) (c.torsorTwistedAction.ρ σ x) =
      (c.torsorTwistedAction.toRepresentation σ).rTensor H
        (Comodule.coact (R := k) (C := H) x) := by
  have ht : c.torsorTwistedAction.toRepresentation σ = (translate σ.toAlgHom
      ((GaloisPoints.equiv k H L).symm (c σ)⁻¹)).toLinearMap :=
    LinearMap.ext fun y ↦ (c.torsorTwistedAction.toRepresentation_apply σ y).trans
      (c.torsorTwistedAction_ρ_apply σ y)
  rw [ht, torsorTwistedAction_ρ_apply, coact_translate,
    Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id, LinearMap.rTensor_def]

-- The descent lemmas take the invariant subalgebra itself, so keep this name reducible.
/-- The invariants of the twisted action on `L ⊗[k] H`. For a Galois extension these form
the coordinate algebra of a right `G`-torsor over `k`. -/
noncomputable abbrev torsorAlgebra : Subalgebra k (L ⊗[k] H) :=
  c.torsorTwistedAction.invariants

/-- The right coaction of `H` restricted to the twisted invariants. -/
noncomputable instance torsorComoduleAlgebra : ComoduleAlgebra k H c.torsorAlgebra :=
  c.torsorTwistedAction.invariantsComoduleAlgebra c.coact_torsorTwistedAction

/-- The inclusion of the twisted invariants intertwines their coaction with that on `L ⊗[k] H`. -/
theorem map_val_coact_torsorAlgebra (b : c.torsorAlgebra) :
    Algebra.TensorProduct.map c.torsorAlgebra.val (AlgHom.id k H)
        (Comodule.coact (R := k) (C := H) b) =
      Comodule.coact (R := k) (C := H) (b : L ⊗[k] H) :=
  c.torsorTwistedAction.map_val_coact c.coact_torsorTwistedAction b

end Integral

variable {B : Type*} [CommSemiring B] [_root_.HopfAlgebra k B]
  (c : Cocycle (L ≃ₐ[k] L) (GaloisPoints k B L)) [IsGalois k L]

/-- The trivialization over `L` of the torsor of a cocycle is an isomorphism of comodule algebras,
hence of right torsors. -/
theorem coact_torsorBaseChangeEquiv (x : L ⊗[k] c.torsorAlgebra) :
    letI := baseChange L fun r ↦ (coinvariants k B c.torsorAlgebra).algebraMap_mem r
    Comodule.coact (R := k) (C := B) (c.torsorTwistedAction.baseChangeEquiv x) =
      Algebra.TensorProduct.map (c.torsorTwistedAction.baseChangeEquiv.toAlgHom.restrictScalars k)
        (AlgHom.id k B) (Comodule.coact (R := k) (C := B) x) :=
  c.torsorTwistedAction.coact_baseChangeEquiv c.coact_torsorTwistedAction
    (algebraMap_mem_coinvariants_cofree k B L) x

/-- **The torsor of a Galois cocycle.** The invariants of the twisted action are the coordinate
algebra of a right `G`-torsor over `k`. -/
theorem isTorsor_torsorAlgebra : IsTorsor k B k c.torsorAlgebra := by
  let := (algebraMap k B).commSemiringToCommRing
  exact c.torsorTwistedAction.isTorsor_invariants c.coact_torsorTwistedAction
    (isTorsor_cofree k B L)

end NonabelianH1.Cocycle

end TauCeti
