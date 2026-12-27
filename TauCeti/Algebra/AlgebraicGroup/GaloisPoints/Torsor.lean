/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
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
  twisted by
  a
  cocycle.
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
attribute [local instance] ComoduleAlgebra.baseChangeSelf

namespace NonabelianH1.Cocycle

variable (c : Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L))

/-- The inclusion of `L` in `L ⊗[k] H`. -/
local notation "ιL" => (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] H)
/-- The inclusion of `H` in `L ⊗[k] H`, the universal point of `G`. -/
local notation "ιH" => (Algebra.TensorProduct.includeRight : H →ₐ[k] L ⊗[k] H)
/-- The inclusion of `L ⊗[k] H` in `(L ⊗[k] H) ⊗[k] H`. -/
local notation "κL" => (Algebra.TensorProduct.includeLeft : L ⊗[k] H →ₐ[k] (L ⊗[k] H) ⊗[k] H)
/-- The inclusion of `H` in `(L ⊗[k] H) ⊗[k] H`. -/
local notation "κH" => (Algebra.TensorProduct.includeRight : H →ₐ[k] (L ⊗[k] H) ⊗[k] H)

/-- The map `a ⊗ h ↦ σ a • (c_σ⁻¹ ⊗ id) (Δ h)`, the coordinate map of `x ↦ c_σ σ(x)`. -/
private noncomputable def twistedHom (σ : L ≃ₐ[k] L) : L ⊗[k] H →ₐ[k] L ⊗[k] H :=
  Algebra.TensorProduct.productMap ((ιL).comp σ.toAlgHom)
    ((GaloisPoints.equiv k H L).symm (c σ)⁻¹).ofConv.translatedAlgHom

private theorem twistedHom_tmul (σ : L ≃ₐ[k] L) (a : L) (h : H) :
    twistedHom c σ (a ⊗ₜ h) =
      σ a • Algebra.TensorProduct.map ((GaloisPoints.equiv k H L).symm (c σ)⁻¹).ofConv
        (AlgHom.id k H) (Coalgebra.comul (R := k) h) := by
  simp [twistedHom, AlgHom.translatedAlgHom_apply, Algebra.smul_def,
    Algebra.TensorProduct.algebraMap_apply]

private theorem twistedHom_comp_includeLeft (σ : L ≃ₐ[k] L) :
    (twistedHom c σ).comp ιL =
      (ιL).comp σ.toAlgHom :=
  Algebra.TensorProduct.productMap_left _ _

/-- The restriction of the twisted map to `H` is the product of the constant point `c_σ⁻¹` and the
universal point in the group of points with values in `L ⊗[k] H`. -/
private theorem mapValue_twistedHom_includeRight (σ : L ≃ₐ[k] L) :
    AlgHom.mapValue (twistedHom c σ) (toConv ιH) =
      AlgHom.mapValue ιL ((GaloisPoints.equiv k H L).symm (c σ)⁻¹) *
        toConv ιH := by
  rw [AlgHom.mapValue_apply, ofConv_toConv, twistedHom,
    Algebra.TensorProduct.productMap_right, AlgHom.toConv_translatedAlgHom,
    AlgHom.mapValue_apply]

/-- Where the cocycle is trivial, the twisted map is the action on the scalar factor. -/
private theorem twistedHom_eq_smul {σ : L ≃ₐ[k] L} (hσ : c σ = 1) (x : L ⊗[k] H) :
    twistedHom c σ x = σ • x := by
  have : twistedHom c σ = Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k H) := by
    refine AlgHom.tensorProduct_ext_of_mapValue ?_ ?_
    · rw [twistedHom_comp_includeLeft, Algebra.TensorProduct.map_comp_includeLeft]
    · rw [mapValue_twistedHom_includeRight, hσ, inv_one, _root_.map_one, _root_.map_one, one_mul,
        AlgHom.mapValue_apply, ofConv_toConv, Algebra.TensorProduct.map_comp_includeRight,
        AlgHom.comp_id]
  rw [this, ScalarAut.algebraTensorProductMap_eq_smul]

private theorem twistedHom_one : twistedHom c 1 = AlgHom.id k _ :=
  AlgHom.ext fun x ↦ (twistedHom_eq_smul c c.apply_one x).trans (one_smul (L ≃ₐ[k] L) x)

private theorem mapValue_comp_twistedHom {B : Type*} [CommSemiring B] [Algebra k B]
    (f : L ⊗[k] H →ₐ[k] B) (σ : L ≃ₐ[k] L) :
    AlgHom.mapValue (f.comp (twistedHom c σ)) (toConv ιH) =
      AlgHom.mapValue (f.comp ιL) ((GaloisPoints.equiv k H L).symm (c σ)⁻¹) *
        AlgHom.mapValue f (toConv ιH) := by
  rw [← AlgHom.mapValue_mapValue, mapValue_twistedHom_includeRight, _root_.map_mul,
    AlgHom.mapValue_mapValue]

private theorem twistedHom_includeLeft (σ : L ≃ₐ[k] L) (a : L) :
    twistedHom c σ (ιL a) = ιL (σ a) :=
  DFunLike.congr_fun (twistedHom_comp_includeLeft c σ) a

private theorem twistedHom_mul (σ τ : L ≃ₐ[k] L) :
    twistedHom c (σ * τ) = (twistedHom c σ).comp (twistedHom c τ) := by
  refine AlgHom.tensorProduct_ext_of_mapValue ?_ ?_
  · ext a
    simp only [AlgHom.comp_apply, twistedHom_includeLeft]
    rfl
  · rw [mapValue_comp_twistedHom, mapValue_twistedHom_includeRight c (σ * τ),
      mapValue_twistedHom_includeRight c σ, twistedHom_comp_includeLeft,
      ← AlgHom.mapValue_mapValue, ← GaloisPoints.equiv_symm_smul, ← mul_assoc, ← _root_.map_mul,
      ← _root_.map_mul, apply_mul, mul_inv_rev, smul_inv']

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
    induction x with
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul b h => rw [TensorProduct.smul_tmul', twistedHom_tmul, twistedHom_tmul, smul_eq_mul,
        _root_.map_mul, mul_smul]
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
        (AlgHom.id k H) (Coalgebra.comul (R := k) h) :=
  (torsorTwistedAction_ρ_apply c σ _).trans (twistedHom_tmul c σ a h)

/-- The evaluation of functions on `G_L` at a point of `G(L)`. -/
private noncomputable def evalHom (x : GaloisPoints k H L) : L ⊗[k] H →ₐ[k] L :=
  Algebra.TensorProduct.productMap (AlgHom.id k L) ((GaloisPoints.equiv k H L).symm x).ofConv

omit [Algebra.IsIntegral k L] in
private theorem evalHom_comp_includeLeft (x : GaloisPoints k H L) :
    (evalHom x).comp ιL = AlgHom.id k L :=
  Algebra.TensorProduct.productMap_left _ _

omit [Algebra.IsIntegral k L] in
private theorem mapValue_evalHom_includeRight (x : GaloisPoints k H L) :
    AlgHom.mapValue (evalHom x) (toConv ιH) = (GaloisPoints.equiv k H L).symm x := by
  rw [AlgHom.mapValue_apply, ofConv_toConv, evalHom,
    Algebra.TensorProduct.productMap_right, toConv_ofConv]

/-- **The twisted action on points.** The function `ρ_σ f` has the value `σ (f x)` at the point
`c_σ σ(x)`, for `f` in `L ⊗[k] H` and `x` in `G(L)`. -/
theorem productMap_torsorTwistedAction (σ : L ≃ₐ[k] L) (x : GaloisPoints k H L) (f : L ⊗[k] H) :
    Algebra.TensorProduct.productMap (AlgHom.id k L)
        ((GaloisPoints.equiv k H L).symm (c σ * σ • x)).ofConv
        (c.torsorTwistedAction.ρ σ f) =
      σ (Algebra.TensorProduct.productMap (AlgHom.id k L) ((GaloisPoints.equiv k H L).symm x).ofConv
        f) := by
  have key : (evalHom (c σ * σ • x)).comp (twistedHom c σ) = σ.toAlgHom.comp (evalHom x) := by
    refine AlgHom.tensorProduct_ext_of_mapValue ?_ ?_
    · ext a
      simp only [AlgHom.comp_apply, twistedHom_includeLeft]
      simp [evalHom]
    · rw [mapValue_comp_twistedHom, evalHom_comp_includeLeft, AlgHom.mapValue_id,
        MonoidHom.id_apply, ← AlgHom.mapValue_mapValue, mapValue_evalHom_includeRight,
        mapValue_evalHom_includeRight, ← _root_.map_mul, inv_mul_cancel_left,
        GaloisPoints.equiv_symm_smul]
  rw [torsorTwistedAction_ρ_apply]
  exact DFunLike.congr_fun key f

omit [Algebra.IsIntegral k L] in
/-- The coaction sends the universal point of `G` to the product of the two universal points. -/
private theorem mapValue_coactAlgHom_includeRight :
    AlgHom.mapValue (coactAlgHom k H (L ⊗[k] H)) (toConv ιH) =
    AlgHom.mapValue κL (toConv ιH) * toConv κH := by
  rw [AlgHom.mapValue_apply, ofConv_toConv, coactAlgHom_comp_includeRight,
    AlgHom.toConv_translatedAlgHom,
    AlgHom.mapValue_apply, ofConv_toConv]

/-- The twisted action commutes with the coaction by right translation. -/
theorem coact_torsorTwistedAction (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    Comodule.coact (R := k) (C := H) (c.torsorTwistedAction.ρ σ x) =
      (c.torsorTwistedAction.toRepresentation σ).rTensor H
        (Comodule.coact (R := k) (C := H) x) := by
  have hm : AlgHom.mapValue (Algebra.TensorProduct.map (twistedHom c σ) (AlgHom.id k H))
      (toConv κH) = toConv κH := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, Algebra.TensorProduct.map_comp_includeRight,
      AlgHom.comp_id]
  have hκ : (Algebra.TensorProduct.map (twistedHom c σ) (AlgHom.id k H)).comp κL =
      (κL).comp (twistedHom c σ) := Algebra.TensorProduct.map_comp_includeLeft _ _
  have h₁ : AlgHom.mapValue ((coactAlgHom k H (L ⊗[k] H)).comp (twistedHom c σ)) (toConv ιH) =
      AlgHom.mapValue ((κL).comp ιL) ((GaloisPoints.equiv k H L).symm (c σ)⁻¹) *
        (AlgHom.mapValue κL (toConv ιH) * toConv κH) := by
    rw [mapValue_comp_twistedHom, coactAlgHom_comp_includeLeft,
      mapValue_coactAlgHom_includeRight]
  have h₂ : AlgHom.mapValue ((Algebra.TensorProduct.map (twistedHom c σ) (AlgHom.id k H)).comp
        (coactAlgHom k H (L ⊗[k] H))) (toConv ιH) =
      AlgHom.mapValue ((κL).comp ιL) ((GaloisPoints.equiv k H L).symm (c σ)⁻¹) *
        AlgHom.mapValue κL (toConv ιH) * toConv κH := by
    rw [← AlgHom.mapValue_mapValue, mapValue_coactAlgHom_includeRight, _root_.map_mul, hm,
      AlgHom.mapValue_mapValue, hκ, mapValue_comp_twistedHom]
  have h₃ (x y z : WithConv (H →ₐ[k] (L ⊗[k] H) ⊗[k] H)) : x * (y * z) = x * y * z :=
    (mul_assoc x y z).symm
  have key : (coactAlgHom k H (L ⊗[k] H)).comp (twistedHom c σ) =
      (Algebra.TensorProduct.map (twistedHom c σ) (AlgHom.id k H)).comp
        (coactAlgHom k H (L ⊗[k] H)) := by
    refine AlgHom.tensorProduct_ext_of_mapValue ?_ (h₁.trans ((h₃ _ _ _).trans h₂.symm))
    have hl (a : L) : coactAlgHom k H (L ⊗[k] H) (ιL a) = κL (ιL a) :=
      DFunLike.congr_fun (coactAlgHom_comp_includeLeft (R := k) (K := H) (S := L)) a
    have hm' (y : L ⊗[k] H) :
        Algebra.TensorProduct.map (twistedHom c σ) (AlgHom.id k H) (κL y) =
          κL (twistedHom c σ y) := DFunLike.congr_fun hκ y
    ext a
    simp only [AlgHom.comp_apply, twistedHom_includeLeft, hl, hm']
  have ht : c.torsorTwistedAction.toRepresentation σ = (twistedHom c σ).toLinearMap :=
    LinearMap.ext fun y ↦ (c.torsorTwistedAction.toRepresentation_apply σ y).trans
      (c.torsorTwistedAction_ρ_apply σ y)
  have h := DFunLike.congr_fun key x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, coactAlgHom_apply, coactAlgHom_apply] at h
  rw [Algebra.TensorProduct.map_apply_eq_map, AlgHom.toLinearMap_id] at h
  rw [ht, torsorTwistedAction_ρ_apply, LinearMap.rTensor_def]
  exact h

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

-- Expose the definition so the descent equivalence is available by reduction.
/-- The trivialization over `L` of the torsor of a cocycle, `a ⊗ b ↦ a • b`. -/
@[expose] noncomputable def torsorBaseChangeEquiv : L ⊗[k] c.torsorAlgebra ≃ₐ[L] L ⊗[k] H :=
  c.torsorTwistedAction.baseChangeEquiv

/-- The trivialization is the descent equivalence of the twisted action. -/
theorem torsorBaseChangeEquiv_eq :
    c.torsorBaseChangeEquiv = c.torsorTwistedAction.baseChangeEquiv := rfl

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
    (algebraMap_mem_coinvariants_baseChange fun r ↦ (coinvariants k H H).algebraMap_mem r) x

/-- **The torsor of a Galois cocycle.** The invariants of the twisted action are the coordinate
algebra of a right `G`-torsor over `k`. -/
theorem isTorsor_torsorAlgebra {H : Type*} [CommRing H] [_root_.HopfAlgebra k H]
    (c : Cocycle (L ≃ₐ[k] L) (GaloisPoints k H L)) : IsTorsor k H k c.torsorAlgebra :=
  c.torsorTwistedAction.isTorsor_invariants c.coact_torsorTwistedAction
    ((isTorsor_self k H).baseChange L)

end NonabelianH1.Cocycle

end TauCeti
