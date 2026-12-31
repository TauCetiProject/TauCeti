/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Geometry
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.EndOrder
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.MapAlgHom
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.StandardHom

/-!
# The automorphism group scheme of the standard chain

Let `(B, V, O_B, 𝓛)` be an EL datum over a henselian discrete valuation ring `O`, such that the
maximal order `O_B` has a uniformizer. The functor which sends an `O`-algebra `R` to the group of
automorphisms of the standard chain of modules `Λ ↦ R ⊗ Λ` is represented by a smooth affine group
scheme over `O` with irreducible geometric fibres, whose `O`-points are the elements of `GL_B(V)`
which map every lattice of the chain `𝓛` onto itself.

The group scheme is the group of units of the order `E` of endomorphisms of `V` which preserve the
lattices. Endomorphisms of the standard chain commute with extension of scalars, so those over `R`
form the algebra `R ⊗ E`, and the automorphisms are its units.

## Main definitions

* `TauCeti.ELDatum.autHopfAlgebra D`: the coordinate ring of the group scheme.
* `TauCeti.ELDatum.autPointsEquiv hϖ R`: its `R`-points are the automorphisms of the standard chain
  over `R`.
* `TauCeti.ELDatum.autBasePointsEquiv D`: its `O`-points are the `B`-linear automorphisms
  of `V` which map every lattice onto itself.

## Main results

* `TauCeti.ELDatum.standardEndOrderEquiv_map_hom_one_tmul`: the identification of `R ⊗ E` with the
  endomorphisms of the standard chain is natural in `R`.
* `TauCeti.ELDatum.autPointsEquiv_mapValue` and `TauCeti.ELDatum.mapAlgHom_autPointsEquiv`: the
  description of the points is natural in `R`.

The group scheme is a unit group, so the general results on unit groups apply to it:
`TauCeti.UnitGroup.smooth_coordinateHopfAlgebra` says that it is smooth over `O`, and
`TauCeti.UnitGroup.irreducibleSpace_coordinateHopfAlgebra_baseChange_iff` that it is irreducible
after every extension of scalars to a ring with irreducible spectrum.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Theorem 3.11 and
  Proposition A.4.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 21.6.4.
-/

public section

noncomputable section

open IsLocalRing TauCeti.IntegralOrder TensorProduct

universe u

namespace TauCeti.ELDatum

open PeriodicSystem

variable {O V : Type u} {K B : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B]
  [Algebra K B] [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V]
  [Module B V] [IsScalarTower O K V] [IsScalarTower O B V] (D : ELDatum O K B V)
  [IsFractionRing O K]

section PrincipalIdealRing

variable [IsPrincipalIdealRing O]

/-- The coordinate ring of the automorphism group scheme of the standard chain: the Hopf algebra
representing the units of the order of endomorphisms preserving the lattices. The group scheme is
smooth with irreducible geometric fibres, by `TauCeti.UnitGroup.smooth_coordinateHopfAlgebra` and
`TauCeti.UnitGroup.irreducibleSpace_coordinateHopfAlgebra_baseChange_iff`. -/
abbrev autHopfAlgebra : _root_.CommHopfAlgCat.{u} O :=
  UnitGroup.coordinateHopfAlgebra O D.endOrder

/-- The `O`-points of the automorphism group scheme of the standard chain are the `B`-linear
automorphisms of `V` which map every lattice onto itself (`mem_units_endOrder_iff`). -/
def autBasePointsEquiv :
    WithConv (D.autHopfAlgebra →ₐ[O] O) ≃* D.endOrder.toSubmonoid.units :=
  (UnitGroup.basePointsMulEquiv O D.endOrder).trans
    D.endOrder.toSubmonoid.unitsEquivUnitsType.symm

/-- The automorphism of `V` given by an `O`-point of the group scheme is the corresponding unit of
the order of endomorphisms preserving the lattices. -/
@[simp]
theorem val_autBasePointsEquiv (f : WithConv (D.autHopfAlgebra →ₐ[O] O)) :
    (D.autBasePointsEquiv f).val.val = (UnitGroup.basePointsMulEquiv O D.endOrder f).val.val := by
  rw [autBasePointsEquiv, MulEquiv.trans_apply, Submonoid.val_unitsEquivUnitsType_symm_apply_coe]

/-- The unit of the order of endomorphisms preserving the lattices given by the `O`-point which
corresponds to an automorphism `u` of `V` mapping every lattice onto itself is `u`. -/
@[simp]
theorem val_basePointsMulEquiv_autBasePointsEquiv_symm (u : D.endOrder.toSubmonoid.units) :
    (UnitGroup.basePointsMulEquiv O D.endOrder (D.autBasePointsEquiv.symm u)).val.val =
      u.val.val := by
  rw [← val_autBasePointsEquiv, MulEquiv.apply_symm_apply]

end PrincipalIdealRing

variable {D} [IsDomain O] [IsDiscreteValuationRing O] [HenselianRing O (maximalIdeal O)]
  {ϖ : D.normalizer} (hϖ : IsUniformizer D.order ϖ)

section End

variable (R : Type*) [CommRing R] [Algebra O R]

/-- The endomorphism algebra of the standard chain over `R` is the extension of scalars to `R` of
the order of endomorphisms of `V` preserving the lattices. -/
def standardEndOrderEquiv : R ⊗[O] D.endOrder ≃ₐ[R] (D.standard R).Hom (D.standard R) :=
  (Algebra.TensorProduct.congr .refl D.endOrderEquiv).trans (standardEndEquiv hϖ R)

@[simp]
theorem standardEndOrderEquiv_tmul (r : R) (f : D.endOrder) :
    standardEndOrderEquiv hϖ R (r ⊗ₜ f) = r • (D.endOrderToHom f).baseChange R := by
  simp [standardEndOrderEquiv]

@[simp]
theorem standardEndOrderEquiv_symm_baseChange (f : D.endOrder) :
    (standardEndOrderEquiv hϖ R).symm ((D.endOrderToHom f).baseChange R) = 1 ⊗ₜ f :=
  (standardEndOrderEquiv hϖ R).symm_apply_eq.2 (by simp)

/-- The endomorphism of the standard chain given by `r ⊗ f` is `1 ⊗ v ↦ r ⊗ f v`. -/
theorem standardEndOrderEquiv_tmul_hom_one_tmul (r : R) (f : D.endOrder) (Λ : D.Lattice)
    (v : D.latticeSystem.obj Λ) : (standardEndOrderEquiv hϖ R (r ⊗ₜ f)).hom Λ (1 ⊗ₜ[O] v) =
      r ⊗ₜ[O] (D.endOrderToHom f).hom Λ v := by
  rw [standardEndOrderEquiv_tmul, ← Hom.tensorProduct_tmul]
  -- `1 ⊗ₜ v` lies in `(D.standard R).obj Λ` by definition (`baseChange_obj`)
  exact Hom.tensorProduct_tmul_hom_one_tmul R r _ Λ v

variable {R}

/-- The identification of `R ⊗ E` with the endomorphisms of the standard chain is natural in `R`,
where `E` is the order of endomorphisms preserving the lattices: for a homomorphism `g : R → S` of
`O`-algebras, the endomorphism over `S` given by the image of `z ∈ R ⊗ E` is the extension of
scalars along `g` of the endomorphism given by `z`. -/
theorem standardEndOrderEquiv_map_hom_one_tmul {S : Type*} [CommRing S] [Algebra O S]
    (g : R →ₐ[O] S) (z : R ⊗[O] D.endOrder) (Λ : D.Lattice) (v : D.latticeSystem.obj Λ) :
    (standardEndOrderEquiv hϖ S (Algebra.TensorProduct.map g (.id O D.endOrder) z)).hom Λ
        (1 ⊗ₜ[O] v) =
      g.toLinearMap.rTensor (D.latticeSystem.obj Λ)
        ((standardEndOrderEquiv hϖ R z).hom Λ (1 ⊗ₜ[O] v)) := by
  -- The modules of the standard systems are tensor products by definition. Name the vectors
  -- `1 ⊗ₜ v` and the map `g ⊗ id` in terms of the standard systems, so that additivity can be
  -- rewritten.
  obtain ⟨w, hw⟩ : ∃ w : (D.standard R).obj Λ, w = 1 ⊗ₜ[O] v := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w' : (D.standard S).obj Λ, w' = 1 ⊗ₜ[O] v := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : (D.standard R).obj Λ →+ (D.standard S).obj Λ,
      ∀ x, T x = g.toLinearMap.rTensor (D.latticeSystem.obj Λ) x :=
    ⟨(g.toLinearMap.rTensor (D.latticeSystem.obj Λ)).toAddMonoidHom, fun _ ↦ rfl⟩
  suffices h : (standardEndOrderEquiv hϖ S (Algebra.TensorProduct.map g (.id O D.endOrder) z)).hom Λ
      w' = T ((standardEndOrderEquiv hϖ R z).hom Λ w) from hw' ▸ hw ▸ h.trans (hT _)
  induction z with
  | add z z' hz hz' => simp [hz, hz']
  | tmul r f =>
    rw [Algebra.TensorProduct.map_tmul, hT, hw, hw']
    exact (standardEndOrderEquiv_tmul_hom_one_tmul hϖ S (g r) f Λ v).trans
      (congrArg (g.toLinearMap.rTensor (D.latticeSystem.obj Λ))
        (standardEndOrderEquiv_tmul_hom_one_tmul hϖ R r f Λ v)).symm

end End

section Points

variable (R : Type u) [CommRing R] [Algebra O R]

/-- **The group scheme represents the automorphisms of the standard chain.** Its `R`-points, for an
`O`-algebra `R`, are the automorphisms of the standard chain of modules `Λ ↦ R ⊗ Λ`. -/
def autPointsEquiv :
    WithConv (D.autHopfAlgebra →ₐ[O] R) ≃* (D.standard R).Iso (D.standard R) :=
  (UnitGroup.pointsMulEquiv O D.endOrder R).trans <|
    (Units.mapEquiv ((Algebra.TensorProduct.comm O D.endOrder R).toMulEquiv.trans
      (standardEndOrderEquiv hϖ R).toMulEquiv)).trans (Iso.unitsHomEquiv (D.standard R))

/-- The automorphism of the standard chain given by a point is the action of the corresponding unit
of `E ⊗ R`, where `E` is the order of endomorphisms preserving the lattices. -/
theorem autPointsEquiv_equiv_apply (f : WithConv (D.autHopfAlgebra →ₐ[O] R)) (Λ : D.Lattice)
    (m : (D.standard R).obj Λ) : (autPointsEquiv hϖ R f).equiv Λ m =
      (standardEndOrderEquiv hϖ R (Algebra.TensorProduct.comm O D.endOrder R
        (UnitGroup.pointsMulEquiv O D.endOrder R f : D.endOrder ⊗[O] R))).hom Λ m := by
  rw [autPointsEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, Iso.unitsHomEquiv_equiv_apply,
    Units.coe_mapEquiv, MulEquiv.trans_apply]
  simp

/-- The unit of `E ⊗ R` given by the point which corresponds to an automorphism `e` of the standard
chain is `e`, regarded as an element of `R ⊗ E`. Here `E` is the order of endomorphisms preserving
the lattices. -/
@[simp]
theorem val_pointsMulEquiv_autPointsEquiv_symm (e : (D.standard R).Iso (D.standard R)) :
    (UnitGroup.pointsMulEquiv O D.endOrder R ((autPointsEquiv hϖ R).symm e)).val =
      (Algebra.TensorProduct.comm O D.endOrder R).symm
        ((standardEndOrderEquiv hϖ R).symm e.toHom) := by
  simp [autPointsEquiv]

variable {R}

/-- The description of the points of the group scheme is natural: for a homomorphism `g : R → S` of
`O`-algebras, the automorphism over `S` given by the image of a point `f` over `R` is the extension
of scalars along `g` of the automorphism given by `f`. -/
theorem autPointsEquiv_mapValue {S : Type u} [CommRing S] [Algebra O S] (g : R →ₐ[O] S)
    (f : WithConv (D.autHopfAlgebra →ₐ[O] R)) (Λ : D.Lattice) (v : D.latticeSystem.obj Λ) :
    (autPointsEquiv hϖ S (AlgHom.mapValue g f)).equiv Λ (1 ⊗ₜ[O] v) =
      g.toLinearMap.rTensor (D.latticeSystem.obj Λ)
        ((autPointsEquiv hϖ R f).equiv Λ (1 ⊗ₜ[O] v)) := by
  -- the vectors `1 ⊗ₜ v` lie in the modules of the standard systems by definition of these modules
  refine (autPointsEquiv_equiv_apply hϖ S _ Λ _).trans (Eq.trans ?_ <|
    congrArg (g.toLinearMap.rTensor (D.latticeSystem.obj Λ))
      (autPointsEquiv_equiv_apply hϖ R f Λ _).symm)
  rw [UnitGroup.pointsMulEquiv_mapValue, Units.coe_map, MonoidHom.coe_ofClass,
    Algebra.TensorProduct.comm_comp_map_apply]
  exact standardEndOrderEquiv_map_hom_one_tmul hϖ g _ Λ v

/-- The automorphism of the standard chain given by the image of a point `f` under `g : R → S` is
the extension of scalars along `g` of the automorphism given by `f`. -/
theorem mapAlgHom_autPointsEquiv {S : Type u} [CommRing S] [Algebra O S] (g : R →ₐ[O] S)
    (f : WithConv (D.autHopfAlgebra →ₐ[O] R)) :
    (autPointsEquiv hϖ R f).mapAlgHom g = autPointsEquiv hϖ S (AlgHom.mapValue g f) :=
  Iso.ext_baseChange fun Λ v ↦ by
    rw [Iso.mapAlgHom_equiv_toBaseChange]
    -- The vectors lie in the tensor products `S ⊗[O] Λ` by definition of the standard systems
    -- (`baseChange_obj`), so the equations are composed, not rewritten.
    refine (D.latticeSystem.baseChangeMap_apply g Λ _).trans ?_
    rw [toBaseChange_apply, toBaseChange_apply]
    exact (autPointsEquiv_mapValue hϖ g f Λ v).symm

/-- The automorphism of the standard chain over `O` given by an automorphism `u` of `V` mapping
every lattice onto itself is `1 ⊗ v ↦ 1 ⊗ u v`. -/
theorem autPointsEquiv_autBasePointsEquiv_symm (u : D.endOrder.toSubmonoid.units) (Λ : D.Lattice)
    (v : D.latticeSystem.obj Λ) :
    (autPointsEquiv hϖ O (D.autBasePointsEquiv.symm u)).equiv Λ (1 ⊗ₜ[O] v) =
      1 ⊗ₜ[O] (D.endOrderToHom ⟨u.val, u.property.1⟩).hom Λ v := by
  have h : Algebra.TensorProduct.comm O D.endOrder O (UnitGroup.pointsMulEquiv O D.endOrder O
      (D.autBasePointsEquiv.symm u) : D.endOrder ⊗[O] O) = 1 ⊗ₜ ⟨u.val, u.property.1⟩ := by
    rw [← (UnitGroup.basePointsMulEquiv O D.endOrder).symm_apply_apply
        (D.autBasePointsEquiv.symm u),
      UnitGroup.pointsMulEquiv_basePointsMulEquiv_symm]
    refine Eq.trans ?_ <|
      congrArg (1 ⊗ₜ ·) (Subtype.ext (D.val_basePointsMulEquiv_autBasePointsEquiv_symm u))
    simp
  -- the vectors `1 ⊗ₜ v` lie in the modules of the standard system by definition, so the equations
  -- are composed instead of rewritten
  refine (autPointsEquiv_equiv_apply hϖ O _ Λ _).trans ?_
  rw [h]
  exact standardEndOrderEquiv_tmul_hom_one_tmul hϖ O 1 _ Λ v

end Points

end TauCeti.ELDatum
