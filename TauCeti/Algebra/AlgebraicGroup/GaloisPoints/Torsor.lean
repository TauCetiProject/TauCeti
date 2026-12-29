/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Cofree
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.ContinuousDescent
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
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
* `TauCeti.NonabelianH1.Cocycle.torsorBaseChangeEquiv`: the trivialization of the torsor over `L`.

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

open scoped TensorProduct
open WithConv

namespace TauCeti

open ComoduleAlgebra

variable {k L H : Type*} [Field k] [Field L] [Algebra k L] [CommSemiring H] [_root_.HopfAlgebra k H]

-- The coaction of `H` on the coordinate algebra `L ⊗[k] H` of the trivial torsor `G_L`.
attribute [local instance] ComoduleAlgebra.cofree

namespace NonabelianH1.Cocycle

variable (c : Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L))

/-- The map `a ⊗ h ↦ σ a • (c_σ⁻¹ ⊗ id) (Δ h)`, the coordinate map of `x ↦ c_σ σ(x)`. -/
private noncomputable def twistedHom (σ : L ≃ₐ[k] L) : L ⊗[k] H →ₐ[k] L ⊗[k] H :=
  translate σ.toAlgHom ((GaloisPoints.equiv k H L).symm (c σ)⁻¹)

/-- Where the cocycle is trivial, the twisted map is the action on the scalar factor. -/
private theorem twistedHom_eq_smul {σ : L ≃ₐ[k] L} (hσ : c σ = 1) (x : L ⊗[k] H) :
    twistedHom c σ x = σ • x := by
  rw [twistedHom, hσ, inv_one, _root_.map_one, translate_one,
    ScalarAut.algebraTensorProductMap_eq_smul]

private theorem twistedHom_one : twistedHom c 1 = AlgHom.id k _ :=
  AlgHom.ext fun x ↦ (twistedHom_eq_smul c c.apply_one x).trans (one_smul (L ≃ₐ[k] L) x)

private theorem twistedHom_mul (σ τ : L ≃ₐ[k] L) :
    twistedHom c (σ * τ) = (twistedHom c σ).comp (twistedHom c τ) := by
  rw [twistedHom, twistedHom, twistedHom, translate_comp_translate,
    ← GaloisPoints.equiv_symm_smul, ← _root_.map_mul, apply_mul, mul_inv_rev, smul_inv']
  -- The underlying algebra homomorphism of a product is composition by definition.
  rfl

/-- The twisted maps, as a homomorphism to the ring automorphisms. -/
private noncomputable def twistedHomAut : (L ≃ₐ[k] L) →* RingAut (L ⊗[k] H) :=
  let f : (L ≃ₐ[k] L) →* (L ⊗[k] H →ₐ[k] L ⊗[k] H) :=
    { toFun := twistedHom c, map_one' := twistedHom_one c, map_mul' := twistedHom_mul c }
  (MulSemiringAction.toRingAut ((L ⊗[k] H) ≃ₐ[k] (L ⊗[k] H)) (L ⊗[k] H)).comp
    ((AlgEquiv.algHomUnitsEquiv k (L ⊗[k] H)).toMonoidHom.comp f.toHomUnits)

private theorem twistedHomAut_apply (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    twistedHomAut c σ x = twistedHom c σ x :=
  (rfl)

section Integral

variable [Algebra.IsIntegral k L]

/-- The action of `Gal(L/k)` on the coordinate algebra `L ⊗[k] H` of `G_L`, twisted by
a continuous cocycle `c` with values in `G(L)`: on points it is `x ↦ c_σ σ(x)`. -/
noncomputable def torsorTwistedAction :
    ContinuousSemilinearAction k L (L ⊗[k] H) where
  ρ := twistedHomAut c
  semilinear σ a x := by
    rw [twistedHomAut_apply, twistedHomAut_apply]
    rw [twistedHom, Algebra.smul_def, _root_.map_mul, translate_algebraMap]
    rw [AlgEquiv.toAlgHom_apply, Algebra.smul_def]
  open_stabilizer x := by
    let S : Subgroup (L ≃ₐ[k] L) := (MulAction.stabilizer (RingAut (L ⊗[k] H)) x).comap
      (twistedHomAut c)
    refine S.isOpen_of_mem_nhds (g := 1) ?_
    have h₁ : IsOpen {σ | c σ = 1} := (isOpen_discrete {1}).preimage c.continuous
    have h₂ := (ContinuousSemilinearAction.standard k L H).open_stabilizer x
    refine Filter.mem_of_superset ((h₁.inter h₂).mem_nhds ⟨c.apply_one, by
      rw [Set.mem_ofPred_eq, _root_.map_one, RingAut.one_apply]⟩) ?_
    rintro σ ⟨h, h'⟩
    exact (twistedHomAut_apply c σ x).trans <| (twistedHom_eq_smul c h x).trans
      ((ContinuousSemilinearAction.standard_ρ_apply σ x).symm.trans h')

private theorem torsorTwistedAction_ρ_apply (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    c.torsorTwistedAction.ρ σ x = twistedHom c σ x :=
  twistedHomAut_apply c σ x

/-- At a group element where the cocycle is trivial, only the scalar factor changes. -/
theorem torsorTwistedAction_ρ_eq_smul {σ : L ≃ₐ[k] L} (hσ : c σ = 1) (x : L ⊗[k] H) :
    c.torsorTwistedAction.ρ σ x = σ • x :=
  (c.torsorTwistedAction_ρ_apply σ x).trans (twistedHom_eq_smul c hσ x)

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
  rw [torsorTwistedAction_ρ_apply, twistedHom, translate_tmul, AlgHom.translatedAlgHom_apply,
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
  rw [torsorTwistedAction_ρ_apply, twistedHom]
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
  have ht : c.torsorTwistedAction.toRepresentation σ = (twistedHom c σ).toLinearMap :=
    LinearMap.ext fun y ↦ (c.torsorTwistedAction.toRepresentation_apply σ y).trans
      (c.torsorTwistedAction_ρ_apply σ y)
  rw [ht, torsorTwistedAction_ρ_apply, twistedHom, coact_translate,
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

variable [IsGalois k L]

/-- The trivialization over `L` of the torsor of a cocycle, `a ⊗ b ↦ a • b`. -/
noncomputable def torsorBaseChangeEquiv : L ⊗[k] c.torsorAlgebra ≃ₐ[L] L ⊗[k] H :=
  c.torsorTwistedAction.baseChangeEquiv

/-- The trivialization is the descent equivalence of the twisted action. -/
theorem torsorBaseChangeEquiv_def :
    c.torsorBaseChangeEquiv = c.torsorTwistedAction.baseChangeEquiv := (rfl)

/-- The trivialization sends `a ⊗ b` to `a • b`. -/
@[simp]
theorem torsorBaseChangeEquiv_tmul (a : L) (b : c.torsorAlgebra) :
    c.torsorBaseChangeEquiv (a ⊗ₜ b) = a • (b : L ⊗[k] H) :=
  c.torsorTwistedAction.baseChangeEquiv_tmul a b

/-- The trivialization over `L` of the torsor of a cocycle is an isomorphism of comodule algebras,
hence of right torsors. -/
theorem coact_torsorBaseChangeEquiv (x : L ⊗[k] c.torsorAlgebra) :
    letI := baseChange L fun r ↦ (coinvariants k H c.torsorAlgebra).algebraMap_mem r
    Comodule.coact (R := k) (C := H) (c.torsorBaseChangeEquiv x) =
      Algebra.TensorProduct.map (c.torsorBaseChangeEquiv.toAlgHom.restrictScalars k)
        (AlgHom.id k H) (Comodule.coact (R := k) (C := H) x) :=
  c.torsorTwistedAction.coact_baseChangeEquiv c.coact_torsorTwistedAction
    (algebraMap_mem_coinvariants_cofree k H L) x

/-- **The torsor of a Galois cocycle.** The invariants of the twisted action are the coordinate
algebra of a right `G`-torsor over `k`. -/
theorem isTorsor_torsorAlgebra {H : Type*} [CommRing H] [_root_.HopfAlgebra k H]
    (c : Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)) : IsTorsor k H k c.torsorAlgebra :=
  c.torsorTwistedAction.isTorsor_invariants c.coact_torsorTwistedAction
    (isTorsor_cofree k H L)

end NonabelianH1.Cocycle

end TauCeti
