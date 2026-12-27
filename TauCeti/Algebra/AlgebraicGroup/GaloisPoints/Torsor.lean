/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois.ContinuousDescent
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic

/-!
# The torsor of a Galois cocycle

Let `L / k` be a Galois extension, possibly of infinite degree, and let `G` be an affine group over
`k` with coordinate Hopf algebra `H`. A continuous 1-cocycle `c` of `Gal(L/k)` with values in `G(L)`
twists the descent action on the trivial right torsor `G_L` to `x ↦ c_σ σ(x)`. This action commutes
with the right translations, so the algebra of invariants of the twisted action on `L ⊗[k] H` is the
coordinate algebra of a right `G`-torsor over `k`. This torsor becomes trivial over `L`.

The group `G` need not be commutative, smooth or of finite type.

## Main definitions

* `TauCeti.NonabelianH1.Cocycle.twistedAction`: the action of `Gal(L/k)` on `L ⊗[k] H` twisted by a
  cocycle.
* `TauCeti.NonabelianH1.Cocycle.torsorAlgebra`: its algebra of invariants, the coordinate algebra
  of the torsor of the cocycle, with its coaction of `H`.
* `TauCeti.NonabelianH1.Cocycle.torsorBaseChangeEquiv`: the trivialization of the torsor over `L`.

## Main results

* `TauCeti.NonabelianH1.Cocycle.lift_twistedAction`: on the points in `G(L)` the twisted action is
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

variable {k L H : Type*} [Field k] [Field L] [Algebra k L] [CommRing H] [_root_.HopfAlgebra k H]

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
  Algebra.TensorProduct.lift ((ιL).comp σ.toAlgHom)
    ((Algebra.TensorProduct.map ((GaloisPoints.equiv k H L).symm (c σ)⁻¹).ofConv
      (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H)) fun _ _ ↦ .all _ _

private theorem twistedHom_tmul (σ : L ≃ₐ[k] L) (a : L) (h : H) :
    twistedHom c σ (a ⊗ₜ h) =
      σ a • Algebra.TensorProduct.map ((GaloisPoints.equiv k H L).symm (c σ)⁻¹).ofConv
        (AlgHom.id k H) (Coalgebra.comul (R := k) h) := by
  simp [twistedHom, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]

private theorem twistedHom_comp_includeLeft (σ : L ≃ₐ[k] L) :
    (twistedHom c σ).comp ιL =
      (ιL).comp σ.toAlgHom :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

/-- `Algebra.TensorProduct.lift_comp_includeRight` without the restriction of scalars. -/
private theorem lift_comp_includeRight {B : Type*} [CommRing B] [Algebra k B] (f : L →ₐ[k] B)
    (g : H →ₐ[k] B) (h : ∀ x y, Commute (f x) (g y)) :
    (Algebra.TensorProduct.lift f g h).comp ιH = g :=
  Algebra.TensorProduct.lift_comp_includeRight f g h

/-- The restriction of the twisted map to `H` is the product of the constant point `c_σ⁻¹` and the
universal point in the group of points with values in `L ⊗[k] H`. -/
private theorem mapValue_twistedHom_includeRight (σ : L ≃ₐ[k] L) :
    AlgHom.mapValue (twistedHom c σ) (toConv ιH) =
      AlgHom.mapValue ιL ((GaloisPoints.equiv k H L).symm (c σ)⁻¹) *
        toConv ιH := by
  rw [AlgHom.mapValue_apply, ofConv_toConv, twistedHom,
    lift_comp_includeRight, AlgHom.toConv_comp_comulAlgHom,
    Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight,
    AlgHom.comp_id, AlgHom.mapValue_apply]

/-- Two algebra maps out of `L ⊗[k] H` are equal when they agree on `L` and have the same point of
`G`. -/
private theorem algHom_ext_of_mapValue {B : Type*} [CommRing B] [Algebra k B]
    {f g : L ⊗[k] H →ₐ[k] B}
    (hl : f.comp ιL = g.comp ιL)
    (hr : AlgHom.mapValue f (toConv ιH) =
      AlgHom.mapValue g (toConv ιH)) : f = g := by
  rw [AlgHom.mapValue_apply, AlgHom.mapValue_apply] at hr
  exact Algebra.TensorProduct.ext hl (toConv_injective hr)

private theorem twistedHom_one : twistedHom c 1 = AlgHom.id k _ := by
  refine algHom_ext_of_mapValue ?_ ?_
  · rw [twistedHom_comp_includeLeft]
    ext
    simp
  · rw [mapValue_twistedHom_includeRight, apply_one, inv_one, _root_.map_one,
      _root_.map_one, one_mul, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.id_comp]

private theorem twistedHom_mul (σ τ : L ≃ₐ[k] L) :
    twistedHom c (σ * τ) = (twistedHom c σ).comp (twistedHom c τ) := by
  refine algHom_ext_of_mapValue ?_ ?_
  · rw [AlgHom.comp_assoc, twistedHom_comp_includeLeft, twistedHom_comp_includeLeft,
      ← AlgHom.comp_assoc, twistedHom_comp_includeLeft]
    ext
    simp
  · rw [← AlgHom.mapValue_mapValue, mapValue_twistedHom_includeRight c (σ * τ),
      mapValue_twistedHom_includeRight c τ, _root_.map_mul (AlgHom.mapValue (twistedHom c σ)),
      mapValue_twistedHom_includeRight c σ, AlgHom.mapValue_mapValue, twistedHom_comp_includeLeft,
      ← AlgHom.mapValue_mapValue, ← GaloisPoints.equiv_symm_smul, ← mul_assoc, ← _root_.map_mul,
      ← _root_.map_mul, apply_mul, mul_inv_rev, smul_inv']

/-- The twisted maps, as a homomorphism to the ring automorphisms. -/
private noncomputable def twistedHomAut : (L ≃ₐ[k] L) →* RingAut (L ⊗[k] H) where
  toFun σ := (AlgEquiv.algHomUnitsEquiv k (L ⊗[k] H) (MonoidHom.toHomUnits
    { toFun := twistedHom c, map_one' := twistedHom_one c, map_mul' := twistedHom_mul c }
      σ)).toRingEquiv
  map_one' := RingEquiv.ext fun x ↦ by simp
  map_mul' σ τ := RingEquiv.ext fun x ↦ by simp

private theorem twistedHomAut_apply (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    twistedHomAut c σ x = twistedHom c σ x :=
  (rfl)

/-- Where the cocycle is trivial, the twisted map is the action on the scalar factor. -/
private theorem twistedHom_eq_smul {σ : L ≃ₐ[k] L} (hσ : c σ = 1) (x : L ⊗[k] H) :
    twistedHom c σ x = σ • x := by
  have : twistedHom c σ = Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k H) := by
    refine algHom_ext_of_mapValue ?_ ?_
    · rw [twistedHom_comp_includeLeft, Algebra.TensorProduct.map_comp_includeLeft]
    · rw [mapValue_twistedHom_includeRight, hσ, inv_one, _root_.map_one, _root_.map_one, one_mul,
        AlgHom.mapValue_apply, ofConv_toConv, Algebra.TensorProduct.map_comp_includeRight,
        AlgHom.comp_id]
  rw [this, ScalarAut.algebraTensorProductMap_eq_smul]

section Integral

variable [Algebra.IsIntegral k L]

/-- The action of `Gal(L/k)` on the coordinate algebra `L ⊗[k] H` of `G_L`, twisted by a continuous
cocycle `c` with values in `G(L)`: on points it is `x ↦ c_σ σ(x)`. -/
noncomputable def twistedAction :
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
    exact (twistedHom_eq_smul c h x).trans
      ((ContinuousSemilinearAction.standard_ρ_apply σ x).symm.trans h')

/-- The twisted action on pure tensors is `a ⊗ h ↦ σ a • (c_σ⁻¹ ⊗ id) (Δ h)`. -/
@[simp]
theorem twistedAction_ρ_tmul (σ : L ≃ₐ[k] L) (a : L) (h : H) :
    c.twistedAction.ρ σ (a ⊗ₜ h) =
      σ a • Algebra.TensorProduct.map ((GaloisPoints.equiv k H L).symm (c σ)⁻¹).ofConv
        (AlgHom.id k H) (Coalgebra.comul (R := k) h) :=
  twistedHom_tmul c σ a h

private theorem twistedAction_ρ_apply (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    c.twistedAction.ρ σ x = twistedHom c σ x :=
  (rfl)

/-- The evaluation of functions on `G_L` at a point of `G(L)`. -/
private noncomputable def evalHom (x : GaloisPoints k H L) : L ⊗[k] H →ₐ[k] L :=
  Algebra.TensorProduct.lift (AlgHom.id k L) ((GaloisPoints.equiv k H L).symm x).ofConv
    fun _ _ ↦ .all _ _

omit [Algebra.IsIntegral k L] in
private theorem evalHom_comp_includeLeft (x : GaloisPoints k H L) :
    (evalHom x).comp ιL = AlgHom.id k L :=
  Algebra.TensorProduct.lift_comp_includeLeft _ _ _

omit [Algebra.IsIntegral k L] in
private theorem mapValue_evalHom_includeRight (x : GaloisPoints k H L) :
    AlgHom.mapValue (evalHom x) (toConv ιH) = (GaloisPoints.equiv k H L).symm x := by
  rw [AlgHom.mapValue_apply, ofConv_toConv, evalHom, lift_comp_includeRight, toConv_ofConv]

/-- **The twisted action on points.** The function `ρ_σ f` has the value `σ (f x)` at the point
`c_σ σ(x)`, for `f` in `L ⊗[k] H` and `x` in `G(L)`. -/
theorem lift_twistedAction (σ : L ≃ₐ[k] L) (x : GaloisPoints k H L) (f : L ⊗[k] H) :
    Algebra.TensorProduct.lift (AlgHom.id k L)
        ((GaloisPoints.equiv k H L).symm (c σ * σ • x)).ofConv (fun _ _ ↦ .all _ _)
        (c.twistedAction.ρ σ f) =
      σ (Algebra.TensorProduct.lift (AlgHom.id k L) ((GaloisPoints.equiv k H L).symm x).ofConv
        (fun _ _ ↦ .all _ _) f) := by
  have key : (evalHom (c σ * σ • x)).comp (twistedHom c σ) = σ.toAlgHom.comp (evalHom x) := by
    refine algHom_ext_of_mapValue ?_ ?_
    · rw [AlgHom.comp_assoc, twistedHom_comp_includeLeft, ← AlgHom.comp_assoc,
        evalHom_comp_includeLeft, AlgHom.comp_assoc, evalHom_comp_includeLeft, AlgHom.id_comp,
        AlgHom.comp_id]
    · rw [← AlgHom.mapValue_mapValue, mapValue_twistedHom_includeRight, _root_.map_mul,
        AlgHom.mapValue_mapValue, evalHom_comp_includeLeft, AlgHom.mapValue_id, MonoidHom.id_apply,
        ← AlgHom.mapValue_mapValue, mapValue_evalHom_includeRight, mapValue_evalHom_includeRight,
        ← _root_.map_mul, inv_mul_cancel_left, GaloisPoints.equiv_symm_smul]
  exact DFunLike.congr_fun key f

omit [Algebra.IsIntegral k L] in
private theorem coactAlgHom_comp_includeLeft :
    (coactAlgHom k H (L ⊗[k] H)).comp ιL = (κL).comp ιL := by
  ext a
  simp [coact_baseChange, Algebra.TensorProduct.one_def]

omit [Algebra.IsIntegral k L] in
/-- The coaction sends the universal point of `G` to the product of the two universal points. -/
private theorem mapValue_coactAlgHom_includeRight :
    AlgHom.mapValue (coactAlgHom k H (L ⊗[k] H)) (toConv ιH) =
    AlgHom.mapValue κL (toConv ιH) * toConv κH := by
  have : (coactAlgHom k H (L ⊗[k] H)).comp ιH =
      (Algebra.TensorProduct.map ιH (AlgHom.id k H)).comp (Bialgebra.comulAlgHom k H) :=
    AlgHom.ext fun h ↦ by
      simp only [AlgHom.comp_apply, coactAlgHom_apply, coact_baseChange,
        Algebra.TensorProduct.includeRight_apply, baseChangeCoact_tmul_eq_rTensor,
        Comodule.instSelf_coact]
      rfl
  rw [AlgHom.mapValue_apply, ofConv_toConv, this, AlgHom.toConv_comp_comulAlgHom,
    Algebra.TensorProduct.map_comp_includeLeft, Algebra.TensorProduct.map_comp_includeRight,
    AlgHom.comp_id, AlgHom.mapValue_apply, ofConv_toConv]

/-- The twisted action commutes with the coaction by right translation. -/
theorem coact_twistedAction (σ : L ≃ₐ[k] L) (x : L ⊗[k] H) :
    Comodule.coact (R := k) (C := H) (c.twistedAction.ρ σ x) =
      (c.twistedAction.toRepresentation σ).rTensor H (Comodule.coact (R := k) (C := H) x) := by
  have hm : AlgHom.mapValue (Algebra.TensorProduct.map (twistedHom c σ) (AlgHom.id k H))
      (toConv κH) = toConv κH := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, Algebra.TensorProduct.map_comp_includeRight,
      AlgHom.comp_id]
  have hκ : (Algebra.TensorProduct.map (twistedHom c σ) (AlgHom.id k H)).comp κL =
      (κL).comp (twistedHom c σ) := Algebra.TensorProduct.map_comp_includeLeft _ _
  have h₁ : AlgHom.mapValue ((coactAlgHom k H (L ⊗[k] H)).comp (twistedHom c σ)) (toConv ιH) =
      AlgHom.mapValue ((κL).comp ιL) ((GaloisPoints.equiv k H L).symm (c σ)⁻¹) *
        (AlgHom.mapValue κL (toConv ιH) * toConv κH) := by
    rw [← AlgHom.mapValue_mapValue, mapValue_twistedHom_includeRight, _root_.map_mul,
      AlgHom.mapValue_mapValue, coactAlgHom_comp_includeLeft,
      mapValue_coactAlgHom_includeRight]
  have h₂ : AlgHom.mapValue ((Algebra.TensorProduct.map (twistedHom c σ) (AlgHom.id k H)).comp
        (coactAlgHom k H (L ⊗[k] H))) (toConv ιH) =
      AlgHom.mapValue ((κL).comp ιL) ((GaloisPoints.equiv k H L).symm (c σ)⁻¹) *
        AlgHom.mapValue κL (toConv ιH) * toConv κH := by
    rw [← AlgHom.mapValue_mapValue, mapValue_coactAlgHom_includeRight, _root_.map_mul, hm,
      AlgHom.mapValue_mapValue, hκ,
      ← AlgHom.mapValue_mapValue, mapValue_twistedHom_includeRight, _root_.map_mul,
      AlgHom.mapValue_mapValue]
  have h₃ (x y z : WithConv (H →ₐ[k] (L ⊗[k] H) ⊗[k] H)) : x * (y * z) = x * y * z :=
    (mul_assoc x y z).symm
  have key : (coactAlgHom k H (L ⊗[k] H)).comp (twistedHom c σ) =
      (Algebra.TensorProduct.map (twistedHom c σ) (AlgHom.id k H)).comp
        (coactAlgHom k H (L ⊗[k] H)) := by
    refine algHom_ext_of_mapValue ?_ (h₁.trans ((h₃ _ _ _).trans h₂.symm))
    rw [AlgHom.comp_assoc, twistedHom_comp_includeLeft, ← AlgHom.comp_assoc,
      coactAlgHom_comp_includeLeft,
      AlgHom.comp_assoc (Algebra.TensorProduct.map (twistedHom c σ) (AlgHom.id k H)),
      coactAlgHom_comp_includeLeft,
      ← AlgHom.comp_assoc (Algebra.TensorProduct.map (twistedHom c σ) (AlgHom.id k H)), hκ,
      AlgHom.comp_assoc, AlgHom.comp_assoc, twistedHom_comp_includeLeft]
  have ht : c.twistedAction.toRepresentation σ = (twistedHom c σ).toLinearMap :=
    LinearMap.ext fun y ↦ (c.twistedAction.toRepresentation_apply σ y).trans
      (c.twistedAction_ρ_apply σ y)
  have h := DFunLike.congr_fun key x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, coactAlgHom_apply, coactAlgHom_apply] at h
  rw [ht, twistedAction_ρ_apply]
  exact h

/-- The coordinate algebra of the right `G`-torsor over `k` of a continuous cocycle `c` with values
in `G(L)`: the invariants of the twisted action on `L ⊗[k] H`. -/
noncomputable abbrev torsorAlgebra : Subalgebra k (L ⊗[k] H) :=
  c.twistedAction.invariants

/-- The right coaction of `H` on the coordinate algebra of the torsor of a cocycle. -/
noncomputable instance torsorComoduleAlgebra : ComoduleAlgebra k H c.torsorAlgebra :=
  c.twistedAction.invariantsComoduleAlgebra c.coact_twistedAction

/-- The coaction on the torsor of a cocycle is the restriction of the coaction on `L ⊗[k] H`. -/
theorem map_val_coact_torsorAlgebra (b : c.torsorAlgebra) :
    Algebra.TensorProduct.map c.torsorAlgebra.val (AlgHom.id k H)
        (Comodule.coact (R := k) (C := H) b) =
      Comodule.coact (R := k) (C := H) (b : L ⊗[k] H) :=
  c.twistedAction.map_val_coact c.coact_twistedAction b

end Integral

variable [IsGalois k L]

/-- **The torsor of a Galois cocycle.** The invariants of the twisted action are the coordinate
algebra of a right `G`-torsor over `k`. -/
theorem isTorsor_torsorAlgebra : IsTorsor k H k c.torsorAlgebra :=
  c.twistedAction.isTorsor_invariants c.coact_twistedAction ((isTorsor_self k H).baseChange L)

/-- The trivialization over `L` of the torsor of a cocycle, `a ⊗ b ↦ a • b`. -/
noncomputable def torsorBaseChangeEquiv : L ⊗[k] c.torsorAlgebra ≃ₐ[L] L ⊗[k] H :=
  c.twistedAction.baseChangeEquiv

/-- The trivialization sends `a ⊗ b` to `a • b`. -/
@[simp]
theorem torsorBaseChangeEquiv_tmul (a : L) (b : c.torsorAlgebra) :
    c.torsorBaseChangeEquiv (a ⊗ₜ b) = a • (b : L ⊗[k] H) :=
  c.twistedAction.baseChangeEquiv_tmul a b

/-- The trivialization over `L` of the torsor of a cocycle is an isomorphism of comodule algebras,
hence of right torsors. -/
theorem coact_torsorBaseChangeEquiv (x : L ⊗[k] c.torsorAlgebra) :
    letI := baseChange L fun r ↦ (coinvariants k H c.torsorAlgebra).algebraMap_mem r
    Comodule.coact (R := k) (C := H) (c.torsorBaseChangeEquiv x) =
      Algebra.TensorProduct.map (c.torsorBaseChangeEquiv.toAlgHom.restrictScalars k)
        (AlgHom.id k H) (Comodule.coact (R := k) (C := H) x) :=
  c.twistedAction.coact_baseChangeEquiv c.coact_twistedAction
    ((isTorsor_self k H).baseChange L).algebraMap_mem x

end NonabelianH1.Cocycle

end TauCeti
