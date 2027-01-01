/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Similitude
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.AutomorphismGroup
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.EndOrder
public import TauCeti.RingTheory.PicardGroup.LinearMap

/-!
# The automorphism group scheme of the standard polarized chain

An automorphism of a polarized chain of modules `Λ ↦ M_Λ` with values in a line `L` is an
automorphism `u` of the chain with a unit `c`, the similitude factor, such that
`(u m, u n) = c (m, n)`. So the automorphisms are the similitudes of the algebra of endomorphisms of
the chain, with the involution given by the adjoint for the polarization.

Let `D` be a PEL datum over a henselian discrete valuation ring `O`, such that the maximal order
`O_B` has a uniformizer. The endomorphisms of the standard chain `Λ ↦ R ⊗ Λ` are the algebra
`R ⊗ E`, where `E` is the order of `B`-linear endomorphisms of `V` preserving the lattices, and the
adjoint for the standard polarization is the extension of scalars of the involution of `E` given by
the form. It follows that the functor which sends an `O`-algebra `R` to the group of automorphisms
of the standard polarized chain over `R` is represented by an affine group scheme over `O`, the
group scheme of similitudes of `E`. Its `O`-points are the automorphisms `g` of `V` which map every
lattice onto itself and satisfy `(g v, g w) = c (v, w)` for a unit `c` of `O`.

If `2` is invertible in `O`, the group scheme is smooth. This hypothesis cannot be omitted. Let `2`
be a nonzero element of the maximal ideal of `O`, let `B` be the algebra of `2 × 2` matrices over
`K` and `V = K² ⊗ K²`, where `B` acts on the first factor and the form is the product of the
alternating form of the first and of the form `x x' + y y'` of the second. For the multiples of the
lattice `O² ⊗ O²` the group scheme is that of the matrices `g` with `gᵀ g = c`. Its special fibre
has dimension `2`, but the Lie algebra of the special fibre has dimension `3`.

## Main definitions

* `TauCeti.PELDatum.PolarizedModuleChain.Iso.similitudesEquiv`: the automorphisms of a polarized
  chain are the similitudes of its algebra of endomorphisms.
* `TauCeti.PELDatum.polarizedAutHopfAlgebra D`: the coordinate ring of the group scheme.
* `TauCeti.PELDatum.polarizedAutPointsEquiv hϖ R`: its `R`-points are the automorphisms of the
  standard polarized chain over `R`.

The `O`-points are described by `TauCeti.UnitGroup.similitudeBasePointsMulEquiv`: they are the
similitudes of `E`, which are those of `V` that map every lattice onto itself
(`TauCeti.PELDatum.mem_similitudes_endOrderInvolution_iff`).

## Main results

* `TauCeti.PELDatum.smooth_polarizedAutHopfAlgebra`: the group scheme is smooth over `O` if `2` is
  invertible in `O`.
* `TauCeti.PELDatum.polarizedAutPointsEquiv_mapValue_equiv`,
  `TauCeti.PELDatum.mapAlgHom_toIso_polarizedAutPointsEquiv`,
  `TauCeti.PELDatum.polarizedAutPointsEquiv_mapValue_lineEquiv`: the description of the points is
  natural in `R`, on the modules and on the line.
* `TauCeti.PELDatum.polarizedAutPointsEquiv_equiv_eq_similitudeBasePointsMulEquiv`,
  `TauCeti.PELDatum.polarizedAutPointsEquiv_lineEquiv_eq_similitudeBasePointsMulEquiv`: the
  automorphism over `O` given by an `O`-point, in terms of the similitude of `E`.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Theorem 3.16 and Appendix to
  Chapter 3.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 21.6.4.
-/

public section

noncomputable section

open IsLocalRing TauCeti.IntegralOrder TensorProduct

universe u w x

namespace TauCeti.PELDatum

open ELDatum ELDatum.PeriodicSystem

section Similitudes

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] {D : PELDatum O K B V} {R : Type u} [CommRing R]
  [Algebra O R]

namespace PolarizedModuleChain

/-- The automorphisms of a polarized chain of modules are the similitudes of the algebra of its
endomorphisms, with the involution given by the adjoint for the polarization. An automorphism
corresponds to the pair `(u, c)` of its action `u` on the modules and of the unit `c` by which it
acts on the line. -/
def Iso.similitudesEquiv (M : PolarizedModuleChain.{u, w, x} D R) :
    M.Iso M ≃* M.polarization.adjointAlgEquiv.similitudes where
  toFun e := ⟨((PeriodicSystem.Iso.unitsHomEquiv M.toPeriodicSystem).symm e.toIso,
      (Module.Invertible.unitsEquivAut R M.line).symm e.lineEquiv),
    M.polarization.mem_similitudes_adjointAlgEquiv_iff.2 fun Λ m n ↦ by simp⟩
  invFun x :=
    { toIso := PeriodicSystem.Iso.unitsHomEquiv M.toPeriodicSystem x.val.1
      lineEquiv := Module.Invertible.unitsEquivAut R M.line x.val.2
      pairing_equiv Λ m n := by
        simpa using M.polarization.mem_similitudes_adjointAlgEquiv_iff.1 x.property Λ m n }
  left_inv e := Iso.ext (by simp) (by simp)
  right_inv x := Subtype.ext <| by simp
  map_mul' e e' := Subtype.ext <| by simp

@[simp]
theorem Iso.coe_similitudesEquiv (M : PolarizedModuleChain.{u, w, x} D R) (e : M.Iso M) :
    (Iso.similitudesEquiv M e : (M.toPeriodicSystem.Hom M.toPeriodicSystem)ˣ × Rˣ) =
      ((PeriodicSystem.Iso.unitsHomEquiv M.toPeriodicSystem).symm e.toIso,
        (Module.Invertible.unitsEquivAut R M.line).symm e.lineEquiv) :=
  (rfl)

@[simp]
theorem Iso.toIso_similitudesEquiv_symm (M : PolarizedModuleChain.{u, w, x} D R)
    (x : M.polarization.adjointAlgEquiv.similitudes) :
    ((Iso.similitudesEquiv M).symm x).toIso =
      PeriodicSystem.Iso.unitsHomEquiv M.toPeriodicSystem x.val.1 :=
  (rfl)

@[simp]
theorem Iso.lineEquiv_similitudesEquiv_symm (M : PolarizedModuleChain.{u, w, x} D R)
    (x : M.polarization.adjointAlgEquiv.similitudes) :
    ((Iso.similitudesEquiv M).symm x).lineEquiv =
      Module.Invertible.unitsEquivAut R M.line x.val.2 :=
  (rfl)

variable (R) in
/-- The adjoint of an extension of scalars, for the polarization of the standard chain, is the
extension of scalars of the adjoint for the polarization of the system of lattices. -/
theorem adjoint_standard_polarization_baseChange [IsFractionRing O K]
    [∀ Λ : D.Lattice, Module.Projective O Λ.toSubmodule]
    (f : D.latticeSystem.Hom D.latticeSystem) :
    (standard D R).polarization.adjoint (f.baseChange R) =
      (D.latticePolarization.adjoint f).baseChange R :=
  -- The polarization is an extension of scalars by definition (`standard_polarization`).
  ((D.latticePolarization.baseChange R).adjoint_congrLine _ _).trans
    (D.latticePolarization.adjoint_baseChange R f)

end PolarizedModuleChain

end Similitudes

variable {O V : Type u} {K B : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B]
  [Algebra K B] [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V]
  [Module B V] [IsScalarTower O K V] [IsScalarTower O B V] (D : PELDatum O K B V)
  [IsFractionRing O K]

section PrincipalIdealRing

variable [IsDomain O] [IsPrincipalIdealRing O]

/-- The coordinate ring of the **automorphism group scheme of the standard polarized chain**: the
Hopf algebra representing the similitudes of the order of endomorphisms preserving the lattices,
with the involution given by the form.

Its `O`-points are the similitudes of this order, by `UnitGroup.similitudeBasePointsMulEquiv`. By
`mem_similitudes_endOrderInvolution_iff` these are the `B`-linear automorphisms `g` of `V` which map
every lattice onto itself, with a unit `c` of `O` such that `(g v, g w) = c (v, w)`. -/
abbrev polarizedAutHopfAlgebra : _root_.CommHopfAlgCat.{u} O :=
  UnitGroup.similitudeHopfAlgebra D.endOrderInvolution
    D.endOrderInvolution_unop_endOrderInvolution

/-- **The automorphism group scheme of the standard polarized chain is smooth** if `2` is invertible
in `O`. -/
theorem smooth_polarizedAutHopfAlgebra (h2 : IsUnit (2 : O)) :
    Algebra.Smooth O D.polarizedAutHopfAlgebra :=
  UnitGroup.smooth_similitudeHopfAlgebra _ _ h2

end PrincipalIdealRing

variable {D} [IsDomain O] [IsDiscreteValuationRing O] [HenselianRing O (maximalIdeal O)]
  {ϖ : D.normalizer} (hϖ : IsUniformizer D.order ϖ)

open PolarizedModuleChain

/-- The isomorphism of `R ⊗ E` with the endomorphisms of the standard chain, for the order `E` of
endomorphisms preserving the lattices, commutes with the involutions. -/
theorem standardEndOrderEquiv_baseChangeOp_endOrderInvolution (R : Type*) [CommRing R]
    [Algebra O R] (z : R ⊗[O] D.endOrder) :
    standardEndOrderEquiv hϖ R (D.endOrderInvolution.baseChangeOp R z).unop =
      (standard D R).polarization.adjoint (standardEndOrderEquiv hϖ R z) := by
  -- The periodic system of the standard polarized chain is `D.standard R` by definition. Name the
  -- polarization as one of this system, so that the lemmas on the adjoint apply.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.Polarization (D.standard R) R, ψ = (standard D R).polarization :=
    ⟨_, rfl⟩
  have key (f : D.latticeSystem.Hom D.latticeSystem) :
      ψ.adjoint (f.baseChange R) = (D.latticePolarization.adjoint f).baseChange R :=
    hψ ▸ adjoint_standard_polarization_baseChange R f
  suffices h : standardEndOrderEquiv hϖ R (D.endOrderInvolution.baseChangeOp R z).unop =
      ψ.adjoint (standardEndOrderEquiv hϖ R z) from hψ ▸ h
  induction z with
  | add z z' hz hz' => simp [hz, hz']
  | tmul r f => simp [key]

section Points

variable (R : Type u) [CommRing R] [Algebra O R]

/-- **The group scheme represents the automorphisms of the standard polarized chain.** Its
`R`-points, for an `O`-algebra `R`, are the automorphisms of the standard polarized chain
`Λ ↦ R ⊗ Λ`. -/
def polarizedAutPointsEquiv :
    WithConv (D.polarizedAutHopfAlgebra →ₐ[O] R) ≃* (standard D R).Iso (standard D R) :=
  ((UnitGroup.similitudePointsMulEquiv _ _ R).trans <|
    AlgEquiv.similitudesCongr (standardEndOrderEquiv hϖ R) fun z ↦
      (standardEndOrderEquiv_baseChangeOp_endOrderInvolution hϖ R z).trans <|
        congrArg MulOpposite.unop (Polarization.adjointAlgEquiv_apply _ _).symm).trans
    (Iso.similitudesEquiv (standard D R)).symm

/-- The automorphism of the modules given by a point is the action of the first component of the
corresponding similitude `(g, c)` of `R ⊗ E`, where `E` is the order of endomorphisms preserving the
lattices. -/
theorem polarizedAutPointsEquiv_equiv_apply
    (f : WithConv (D.polarizedAutHopfAlgebra →ₐ[O] R)) (Λ : D.Lattice)
    (m : (D.standard R).obj Λ) : (polarizedAutPointsEquiv hϖ R f).equiv Λ m =
      (standardEndOrderEquiv hϖ R
        (UnitGroup.similitudePointsMulEquiv _ _ R f).val.1.val).hom Λ m := by
  -- `D.standard R` is the periodic system of `standard D R` by definition, so the equations are
  -- composed and not rewritten
  refine (PeriodicSystem.Iso.unitsHomEquiv_equiv_apply _ Λ m).trans ?_
  exact congr(($(AlgEquiv.coe_similitudesCongr (standardEndOrderEquiv hϖ R) _ _)).1.val.hom Λ m)

/-- The automorphism of the line given by a point is the multiplication by the multiplier `c` of the
corresponding similitude `(g, c)` of `R ⊗ E`, where `E` is the order of endomorphisms preserving the
lattices. -/
theorem polarizedAutPointsEquiv_lineEquiv_apply
    (f : WithConv (D.polarizedAutHopfAlgebra →ₐ[O] R)) (r : R) :
    (polarizedAutPointsEquiv hϖ R f).lineEquiv r =
      (UnitGroup.similitudePointsMulEquiv _ _ R f).val.2.val * r := by
  -- the line of `standard D R` is `R` by definition, and its scalar action is the multiplication,
  -- so the equations are composed and not rewritten
  refine (Module.Invertible.unitsEquivAut_apply (A := (standard D R).line) _ r).trans ?_
  exact congr(($(AlgEquiv.coe_similitudesCongr (standardEndOrderEquiv hϖ R) _ _)).2.val * r)

/-- The similitude `(g, c)` of `R ⊗ E` given by the point which corresponds to an automorphism `e`
of the standard polarized chain is that of `e` in the algebra of endomorphisms of the chain, read in
`R ⊗ E`. Here `E` is the order of endomorphisms preserving the lattices. -/
private theorem coe_similitudePointsMulEquiv_polarizedAutPointsEquiv_symm
    (e : (standard D R).Iso (standard D R)) :
    (UnitGroup.similitudePointsMulEquiv _ _ R ((polarizedAutPointsEquiv hϖ R).symm e)).val =
      ((Units.mapEquiv (standardEndOrderEquiv hϖ R).toMulEquiv).symm
        (Iso.similitudesEquiv (standard D R) e).val.1,
          (Iso.similitudesEquiv (standard D R) e).val.2) :=
  -- `polarizedAutPointsEquiv` is a composite of isomorphisms by definition, the first of which is
  -- `similitudePointsMulEquiv`. The equations are composed and not rewritten, because the periodic
  -- system of `standard D R` is `D.standard R` by definition.
  (congrArg Subtype.val ((UnitGroup.similitudePointsMulEquiv D.endOrderInvolution
    D.endOrderInvolution_unop_endOrderInvolution R).apply_symm_apply _)).trans <|
      AlgEquiv.coe_similitudesCongr_symm (standardEndOrderEquiv hϖ R) _ _

/-- The unit of `R ⊗ E` given by the point which corresponds to an automorphism `e` of the standard
polarized chain is the action of `e` on the modules, regarded as an element of `R ⊗ E`. Here `E` is
the order of endomorphisms preserving the lattices. -/
-- `↓` because `simp` would otherwise rewrite the inner term by `coe_similitudePointsMulEquiv` first
@[simp↓]
theorem val_fst_similitudePointsMulEquiv_polarizedAutPointsEquiv_symm
    (e : (standard D R).Iso (standard D R)) :
    (UnitGroup.similitudePointsMulEquiv _ _ R ((polarizedAutPointsEquiv hϖ R).symm e)).val.1.val =
      (standardEndOrderEquiv hϖ R).symm e.toIso.toHom := by
  rw [coe_similitudePointsMulEquiv_polarizedAutPointsEquiv_symm]
  -- the periodic system of `standard D R` is `D.standard R` by definition, so the equations on the
  -- unit of `e` are composed and not rewritten
  exact congrArg (standardEndOrderEquiv hϖ R).symm <|
    congr(($(Iso.coe_similitudesEquiv (standard D R) e)).1.val).trans <|
      PeriodicSystem.Iso.val_unitsHomEquiv_symm_apply e.toIso

/-- The multiplier given by the point which corresponds to an automorphism `e` of the standard
polarized chain is the unit by which `e` acts on the line. -/
-- `↓` as for the first component
@[simp↓]
theorem snd_similitudePointsMulEquiv_polarizedAutPointsEquiv_symm
    (e : (standard D R).Iso (standard D R)) :
    (UnitGroup.similitudePointsMulEquiv _ _ R ((polarizedAutPointsEquiv hϖ R).symm e)).val.2 =
      (Module.Invertible.unitsEquivAut R (standard D R).line).symm e.lineEquiv := by
  rw [coe_similitudePointsMulEquiv_polarizedAutPointsEquiv_symm, Iso.coe_similitudesEquiv]

variable {R} {S : Type u} [CommRing S] [Algebra O S] (g : R →ₐ[O] S)
  (f : WithConv (D.polarizedAutHopfAlgebra →ₐ[O] R))

/-- The description of the points is natural on the modules: for a homomorphism `g : R → S` of
`O`-algebras, the automorphism over `S` given by the image of a point `f` over `R` is the extension
of scalars along `g` of the automorphism given by `f`. -/
theorem polarizedAutPointsEquiv_mapValue_equiv (Λ : D.Lattice) (v : D.latticeSystem.obj Λ) :
    (polarizedAutPointsEquiv hϖ S (AlgHom.mapValue g f)).equiv Λ (1 ⊗ₜ[O] v) =
      g.toLinearMap.rTensor (D.latticeSystem.obj Λ)
        ((polarizedAutPointsEquiv hϖ R f).equiv Λ (1 ⊗ₜ[O] v)) := by
  -- the vectors `1 ⊗ₜ v` lie in the modules of the standard systems by definition, so the equations
  -- are composed and not rewritten
  refine (polarizedAutPointsEquiv_equiv_apply hϖ S _ Λ _).trans <| .trans ?_ <|
    congrArg (g.toLinearMap.rTensor (D.latticeSystem.obj Λ))
      (polarizedAutPointsEquiv_equiv_apply hϖ R f Λ _).symm
  rw [UnitGroup.similitudePointsMulEquiv_mapValue, AlgEquiv.coe_similitudesBaseChangeMap,
    Units.coe_map, MonoidHom.coe_ofClass]
  exact standardEndOrderEquiv_map_hom_one_tmul hϖ g _ Λ v

/-- The automorphism of the modules of the standard polarized chain given by the image of a point
`f` under `g : R → S` is the extension of scalars along `g` of the one given by `f`. -/
theorem mapAlgHom_toIso_polarizedAutPointsEquiv :
    PeriodicSystem.Iso.mapAlgHom (P := D.latticeSystem) (Q := D.latticeSystem) g
      (polarizedAutPointsEquiv hϖ R f).toIso =
        (polarizedAutPointsEquiv hϖ S (AlgHom.mapValue g f)).toIso :=
  -- The periodic system of the standard polarized chain is `D.standard` by definition, and its
  -- vectors lie in tensor products by definition (`baseChange_obj`), so the equations are composed,
  -- not rewritten.
  PeriodicSystem.Iso.ext_baseChange fun Λ v ↦ by
    refine (PeriodicSystem.Iso.mapAlgHom_equiv_toBaseChange (P := D.latticeSystem)
      (Q := D.latticeSystem) g (polarizedAutPointsEquiv hϖ R f).toIso Λ v).trans <|
        (D.latticeSystem.baseChangeMap_apply g Λ _).trans ?_
    rw [toBaseChange_apply, toBaseChange_apply]
    exact (polarizedAutPointsEquiv_mapValue_equiv hϖ g f Λ v).symm

/-- The description of the points is natural on the lines: for a homomorphism `g : R → S` of
`O`-algebras, the similitude factor of the image of a point `f` over `R` is the image of that of
`f`. -/
theorem polarizedAutPointsEquiv_mapValue_lineEquiv (r : R) :
    (polarizedAutPointsEquiv hϖ S (AlgHom.mapValue g f)).lineEquiv (g r) =
      g ((polarizedAutPointsEquiv hϖ R f).lineEquiv r) := by
  refine (polarizedAutPointsEquiv_lineEquiv_apply hϖ S _ _).trans <| .trans ?_
    (congrArg g (polarizedAutPointsEquiv_lineEquiv_apply hϖ R f r)).symm
  rw [UnitGroup.similitudePointsMulEquiv_mapValue, AlgEquiv.coe_similitudesBaseChangeMap,
    Units.coe_map, MonoidHom.coe_ofClass, map_mul]

/-- The automorphism of the standard polarized chain over `O` given by an `O`-point is
`1 ⊗ v ↦ 1 ⊗ g v` on the modules, where `(g, c)` is the corresponding similitude of the order of
endomorphisms preserving the lattices. -/
theorem polarizedAutPointsEquiv_equiv_eq_similitudeBasePointsMulEquiv
    (f : WithConv (D.polarizedAutHopfAlgebra →ₐ[O] O)) (Λ : D.Lattice)
    (v : D.latticeSystem.obj Λ) :
    (polarizedAutPointsEquiv hϖ O f).equiv Λ (1 ⊗ₜ[O] v) =
      1 ⊗ₜ[O] (D.endOrderToHom
        (UnitGroup.similitudeBasePointsMulEquiv _ _ f).val.1.val).hom Λ v := by
  have h : (UnitGroup.similitudePointsMulEquiv _ _ O f).val.1.val =
      1 ⊗ₜ[O] (UnitGroup.similitudeBasePointsMulEquiv _ _ f).val.1.val := by
    rw [UnitGroup.coe_similitudeBasePointsMulEquiv, ← Algebra.TensorProduct.lid_symm_apply]
    simp
  -- the vectors `1 ⊗ₜ v` lie in the modules of the standard system by definition, so the equations
  -- are composed instead of rewritten
  refine (polarizedAutPointsEquiv_equiv_apply hϖ O f Λ _).trans ?_
  rw [h]
  exact standardEndOrderEquiv_tmul_hom_one_tmul hϖ O 1 _ Λ v

/-- The automorphism of the standard polarized chain over `O` given by an `O`-point is the
multiplication by `c` on the line, where `(g, c)` is the corresponding similitude of the order of
endomorphisms preserving the lattices. -/
theorem polarizedAutPointsEquiv_lineEquiv_eq_similitudeBasePointsMulEquiv
    (f : WithConv (D.polarizedAutHopfAlgebra →ₐ[O] O)) (r : O) :
    (polarizedAutPointsEquiv hϖ O f).lineEquiv r =
      (UnitGroup.similitudeBasePointsMulEquiv _ _ f).val.2.val * r := by
  rw [UnitGroup.coe_similitudeBasePointsMulEquiv]
  exact polarizedAutPointsEquiv_lineEquiv_apply hϖ O f r

end Points

end TauCeti.PELDatum
