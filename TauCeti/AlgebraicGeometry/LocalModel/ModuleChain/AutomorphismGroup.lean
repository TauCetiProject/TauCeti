/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Geometry
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.EndOrder
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.StandardHom

/-!
# The automorphism group scheme of the standard chain

Let `(B, V, O_B, 𝓛)` be an EL datum over a henselian discrete valuation ring `O`, such that the
maximal order `O_B` has a uniformizer. The functor which sends an `O`-algebra `R` to the group of
automorphisms of the standard chain of modules `Λ ↦ R ⊗ Λ` is represented by a smooth affine group
scheme over `O` with irreducible geometric fibres, whose group of `O`-points is the stabilizer of
the chain `𝓛` in `GL_B(V)`.

The group scheme is the group of units of the order `E` of endomorphisms of `V` which preserve the
lattices. Endomorphisms of the standard chain commute with extension of scalars, so those over `R`
form the algebra `R ⊗ E`, and the automorphisms are its units.

## Main definitions

* `TauCeti.ELDatum.autHopfAlgebra D`: the coordinate ring of the group scheme.
* `TauCeti.ELDatum.autPointsEquiv hϖ R`: its `R`-points are the automorphisms of the standard chain
  over `R`.
* `TauCeti.ELDatum.autBasePointsEquiv D`: its `O`-points are the stabilizer of the lattices.

## Main results

* `TauCeti.ELDatum.autPointsEquiv_mapValue`: the description of the points is natural in `R`.
* `TauCeti.ELDatum.smooth_autHopfAlgebra`: the group scheme is smooth over `O`.
* `TauCeti.ELDatum.irreducibleSpace_autHopfAlgebra_baseChange_iff`: the group scheme is irreducible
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
representing the units of the order of endomorphisms preserving the lattices. -/
abbrev autHopfAlgebra : _root_.CommHopfAlgCat.{u} O :=
  UnitGroup.coordinateHopfAlgebra O D.endOrder

/-- The automorphism group scheme of the standard chain is smooth. -/
theorem smooth_autHopfAlgebra : Algebra.Smooth O D.autHopfAlgebra :=
  inferInstance

/-- After extension of scalars to `S` the automorphism group scheme of the standard chain is
irreducible exactly when `Spec S` is. In particular its geometric fibres are irreducible. -/
theorem irreducibleSpace_autHopfAlgebra_baseChange_iff (S : Type*) [CommRing S] [Algebra O S] :
    IrreducibleSpace (PrimeSpectrum (S ⊗[O] D.autHopfAlgebra)) ↔
      IrreducibleSpace (PrimeSpectrum S) :=
  UnitGroup.irreducibleSpace_coordinateHopfAlgebra_baseChange_iff O D.endOrder S

/-- The `O`-points of the automorphism group scheme of the standard chain are the `B`-linear
automorphisms of `V` which map every lattice onto itself (`mem_units_endOrder_iff`). -/
def autBasePointsEquiv :
    WithConv (D.autHopfAlgebra →ₐ[O] O) ≃* D.endOrder.toSubmonoid.units :=
  (UnitGroup.basePointsMulEquiv O D.endOrder).trans
    D.endOrder.toSubmonoid.unitsEquivUnitsType.symm

end PrincipalIdealRing

variable {D} [IsDomain O] [IsDiscreteValuationRing O] [HenselianRing O (maximalIdeal O)]
  {ϖ : D.normalizer} (hϖ : IsUniformizer D.order ϖ)

section End

variable (R : Type*) [CommRing R] [Algebra O R]

/-- The endomorphism algebra of the standard chain over `R` is the extension of scalars to `R` of
the order of endomorphisms of `V` preserving the lattices. -/
def standardEndOrderEquiv : R ⊗[O] D.endOrder ≃ₐ[R] (D.standard R).Hom (D.standard R) :=
  (Algebra.TensorProduct.congr .refl D.endOrderEquiv).trans (standardEndEquiv hϖ R)

/-- The endomorphism of the standard chain given by `r ⊗ f` is `1 ⊗ v ↦ r ⊗ f v`. -/
@[simp]
theorem standardEndOrderEquiv_tmul_hom_one_tmul (r : R) (f : D.endOrder) (Λ : D.Lattice)
    (v : D.latticeSystem.obj Λ) : (standardEndOrderEquiv hϖ R (r ⊗ₜ f)).hom Λ (1 ⊗ₜ[O] v) =
      r ⊗ₜ[O] (D.endOrderToHom f).hom Λ v := by
  have h : standardEndOrderEquiv hϖ R (r ⊗ₜ f) = r • (D.endOrderToHom f).baseChange R := by
    simp [standardEndOrderEquiv]
  rw [h]
  -- `(D.standard R).obj Λ` is `R ⊗[O] D.latticeSystem.obj Λ` by definition
  exact (congrArg (r • ·) ((D.endOrderToHom f).baseChange_hom_tmul R Λ 1 v)).trans <|
    (TensorProduct.smul_tmul' r 1 _).trans <| by rw [smul_eq_mul, mul_one]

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
    Units.coe_mapEquiv]
  -- a composite of algebra equivalences is applied in the same way as a multiplicative equivalence
  rfl

variable {R}

private theorem standardEndOrderEquiv_comm_map {S : Type u} [CommRing S] [Algebra O S]
    (g : R →ₐ[O] S) (z : D.endOrder ⊗[O] R) (Λ : D.Lattice) (v : D.latticeSystem.obj Λ) :
    (standardEndOrderEquiv hϖ S (Algebra.TensorProduct.comm O D.endOrder S
        (Algebra.TensorProduct.map (.id O D.endOrder) g z))).hom Λ (1 ⊗ₜ[O] v) =
      g.toLinearMap.rTensor (D.latticeSystem.obj Λ)
        ((standardEndOrderEquiv hϖ R (Algebra.TensorProduct.comm O D.endOrder R z)).hom Λ
          (1 ⊗ₜ[O] v)) := by
  induction z with
  | add z z' hz hz' =>
    simp only [map_add]
    -- the value of a sum of homomorphisms is the sum of the values, by definition
    exact (congr_arg₂ (· + ·) hz hz').trans (map_add (g.toLinearMap.rTensor _) _ _).symm
  | tmul f r =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul,
      Algebra.TensorProduct.comm_tmul]
    exact (standardEndOrderEquiv_tmul_hom_one_tmul hϖ S (g r) f Λ v).trans
      (congrArg (g.toLinearMap.rTensor (D.latticeSystem.obj Λ))
        (standardEndOrderEquiv_tmul_hom_one_tmul hϖ R r f Λ v)).symm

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
  rw [UnitGroup.pointsMulEquiv_mapValue]
  exact standardEndOrderEquiv_comm_map hϖ g _ Λ v

/-- The automorphism of the standard chain over `O` given by an element `u` of the stabilizer of the
lattices is `1 ⊗ v ↦ 1 ⊗ u v`. -/
theorem autPointsEquiv_autBasePointsEquiv_symm (u : D.endOrder.toSubmonoid.units) (Λ : D.Lattice)
    (v : D.latticeSystem.obj Λ) :
    (autPointsEquiv hϖ O (D.autBasePointsEquiv.symm u)).equiv Λ (1 ⊗ₜ[O] v) =
      1 ⊗ₜ[O] (D.endOrderToHom ⟨u.val, u.property.1⟩).hom Λ v := by
  have h : Algebra.TensorProduct.comm O D.endOrder O (UnitGroup.pointsMulEquiv O D.endOrder O
      (D.autBasePointsEquiv.symm u) : D.endOrder ⊗[O] O) = 1 ⊗ₜ ⟨u.val, u.property.1⟩ := by
    rw [autBasePointsEquiv, MulEquiv.symm_trans_apply,
      UnitGroup.pointsMulEquiv_basePointsMulEquiv_symm]
    -- the unit on the left is `f ⊗ₜ 1` for the element `f` of the order underlying `u`
    rfl
  refine (autPointsEquiv_equiv_apply hϖ O _ Λ _).trans ?_
  rw [h]
  exact standardEndOrderEquiv_tmul_hom_one_tmul hϖ O 1 _ Λ v

end Points

end TauCeti.ELDatum
