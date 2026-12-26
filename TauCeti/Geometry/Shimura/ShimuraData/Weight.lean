/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Weight
public import TauCeti.Geometry.Shimura.ShimuraData.CenterQuotient
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Central
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# The weight of a pure Shimura datum

For a point `h` of a Shimura datum `(G, X)`, the weight is the cocharacter
`t ↦ h(t⁻¹)` of the real group. By SV1 every adjoint Hodge type has weight zero.
The weight therefore lands in the scheme-theoretic center and is the same for all
members of the conjugacy class, even across different connected components.

`TauCeti.Shimura.PureDatum.weightCocharacter` is this common cocharacter.
Its descent to the rational group is a separate condition, `HasRationalWeight`.
Morphisms preserve the weight, and the adjoint datum has trivial weight.

See J. S. Milne, *Introduction to Shimura Varieties*, §§4–5.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

namespace DeligneTorus.HasShimuraAdjointHodgeTypes

variable {H : CommHopfAlgCat ℝ} {h : H ⟶ CommHopfAlgCat.of ℝ S}

/-- Under SV1 the inverse diagonal acts trivially on the real Lie algebra. -/
theorem adjointRealAction_weight [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ H)]
    (hh : HasShimuraAdjointHodgeTypes h) (r : ℝˣ) :
    adjointRealAction h (weight ℝ r) = 1 := by
  let z := weight ℝ r
  have hz : star (realPointsMulEquiv z) = realPointsMulEquiv z := by
    apply Units.ext
    simp [z]
  have he : (adjointRealAction h z).baseChange ℂ = LinearMap.id := by
    refine Submodule.hom_ext_of_iSup_eq_top hh.isHodgeDecomposition.iSup_eq_top fun p v hv ↦ ?_
    rw [baseChange_adjointRealAction_of_mem_adjointHodgeComponent h z hv, hz, ← zpow_add]
    simp
  ext x : 1
  apply Module.Flat.tensorProduct_mk_injective ℝ _ ℂ
  simpa [z] using LinearMap.congr_fun he (1 ⊗ₜ[ℝ] x)

/-- For a connected real group of finite type, SV1 implies that the composite with the
weight cocharacter of the Deligne torus is scheme-theoretically central. -/
theorem isCentralPoint_weightCocharacter_comp [Algebra.FiniteType ℝ H]
    [ConnectedSpace (PrimeSpectrum H)] (hh : HasShimuraAdjointHodgeTypes h) :
    HopfAlgebra.IsCentralPoint (toConv (weightCocharacter.comp h.hom).toAlgHom) := by
  let t : ℝˣ := Units.mk0 2 two_ne_zero
  refine BialgHom.isCentralPoint_of_basePointsAdjointLieEquiv_eq_self _ t ?_ fun x ↦ ?_
  · intro m n hmn
    exact zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num)
      (by simpa [t] using congrArg Units.val hmn)
  · have hp : Cocharacter.pointsHom ℝ (weightCocharacter.comp h.hom) t =
        BialgHom.mapDomain h.hom (weight ℝ t) := by
      simp only [← pointsHom_weightCocharacter, Cocharacter.pointsHom_apply,
        BialgHom.mapDomain_apply, BialgHom.comp_toAlgHom, AlgHom.comp_assoc]
    rw [hp, ← adjointRealAction_apply, hh.adjointRealAction_weight, one_apply_eq_self]

/-- For a connected real group of finite type, the weight of a homomorphism satisfying
SV1 is constant on its full conjugacy class. -/
theorem comp_weightCocharacter_eq_of_mem_orbit [Algebra.FiniteType ℝ H]
    [ConnectedSpace (PrimeSpectrum H)] (hh : HasShimuraAdjointHodgeTypes h)
    {X : ShimuraData.ConjugacyClass H} {h' : H ⟶ CommHopfAlgCat.of ℝ S}
    (hx : h' ∈ X.orbit) (hy : h ∈ X.orbit) :
    h' ≫ CommHopfAlgCat.ofHom weightCocharacter = h ≫ CommHopfAlgCat.ofHom weightCocharacter := by
  have hxy := (MulAction.orbitRel.Quotient.mem_orbit.mp hx).trans
    (MulAction.orbitRel.Quotient.mem_orbit.mp hy).symm
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hxy)
  dsimp only at hg
  rw [← hg, CommHopfAlgCat.smul_hom_def, Category.assoc, ← CommHopfAlgCat.smul_hom_def]
  -- Test the stabilizer on the universal point of the multiplicative group.
  apply (CommHopfAlgCat.Hom.mem_stabilizer_iff_commute_universal _ g).mpr
  simp only [BialgHom.mapDomain_apply, AlgHom.id_comp, CommHopfAlgCat.hom_comp,
    CommHopfAlgCat.hom_ofHom]
  exact (hh.isCentralPoint_weightCocharacter_comp.commute _).symm

end DeligneTorus.HasShimuraAdjointHodgeTypes

namespace Shimura.PureDatum

noncomputable section

open TauCeti.CommHopfAlgCat

variable (D : PureDatum)

/-- The weight of a Shimura datum, given by restriction of any point to the inverse diagonal. -/
def weightCocharacter : baseChange (K := ℝ) D.G.obj.obj ⟶
    CommHopfAlgCat.of ℝ (LaurentPolynomial ℝ) :=
  (Classical.arbitrary D.Point).val ≫ CommHopfAlgCat.ofHom DeligneTorus.weightCocharacter

/-- The universal Laurent polynomial point of the weight lies in the center. -/
theorem isCentralPoint_weightCocharacter :
    HopfAlgebra.IsCentralPoint (toConv D.weightCocharacter.hom.toAlgHom) := by
  have := (D.G.property.geometricallyConnected.baseChange ℚ ℝ D.G.obj.obj).connectedSpace
  rw [weightCocharacter, CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom]
  exact (D.sv1 _).isCentralPoint_weightCocharacter_comp

variable {D} {E : PureDatum}

/-- Every point of the conjugacy class gives the same weight cocharacter. -/
@[simp]
theorem comp_weightCocharacter (x : D.Point) :
    x.val ≫ CommHopfAlgCat.ofHom DeligneTorus.weightCocharacter = D.weightCocharacter := by
  have := (D.G.property.geometricallyConnected.baseChange ℚ ℝ D.G.obj.obj).connectedSpace
  rw [weightCocharacter]
  exact (D.sv1 _).comp_weightCocharacter_eq_of_mem_orbit x.property
    (Classical.arbitrary D.Point).property

/-- A morphism of Shimura data carries the weight to the weight. -/
@[simp]
theorem Hom.map_weightCocharacter (f : D ⟶ E) :
    baseChangeMap (K := ℝ) f.comap ≫ D.weightCocharacter = E.weightCocharacter := by
  obtain ⟨x⟩ : Nonempty D.Point := inferInstance
  rw [← comp_weightCocharacter x, ← Category.assoc, ← baseChangeFunctor_map,
    ← Hom.coe_mapPoint, comp_weightCocharacter]

variable (D) in
/-- The weight is rational if it is the scalar extension of a cocharacter over `ℚ`. -/
def HasRationalWeight : Prop :=
  ∃ w : D.G.obj.obj →ₐc[ℚ] LaurentPolynomial ℚ,
    w.baseChangeCocharacter ℝ = D.weightCocharacter.hom

/-- The descent condition in terms of the common weight of the datum. -/
theorem hasRationalWeight_def :
    D.HasRationalWeight ↔ ∃ w : D.G.obj.obj →ₐc[ℚ] LaurentPolynomial ℚ,
      w.baseChangeCocharacter ℝ = D.weightCocharacter.hom :=
  (Iff.rfl)

/-- Rationality can be tested on the weight of any one point. -/
theorem hasRationalWeight_iff (x : D.Point) :
    D.HasRationalWeight ↔ ∃ w : D.G.obj.obj →ₐc[ℚ] LaurentPolynomial ℚ,
      w.baseChangeCocharacter ℝ = DeligneTorus.weightCocharacter.comp x.val.hom := by
  rw [hasRationalWeight_def, ← comp_weightCocharacter x, CommHopfAlgCat.hom_comp,
    CommHopfAlgCat.hom_ofHom]

/-- Rationality of the weight passes from the source to the target of a datum morphism. -/
theorem HasRationalWeight.map (h : D.HasRationalWeight) (f : D ⟶ E) : E.HasRationalWeight := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w.comp f.comap.hom, ?_⟩
  rw [BialgHom.baseChangeCocharacter_comp, hw, ← f.map_weightCocharacter,
    CommHopfAlgCat.hom_comp, hom_baseChangeMap]

variable (D)

/-- A datum with trivial center has trivial weight. -/
theorem weightCocharacter_eq_unit_comp_counit
    (h : centerDefiningIdeal D.G.obj.obj = HopfIdeal.augmentation ℚ D.G.obj.obj) :
    D.weightCocharacter = CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom ℝ (LaurentPolynomial ℝ)).comp
        (Bialgebra.counitBialgHom ℝ (baseChange (K := ℝ) D.G.obj.obj))) := by
  have hℝ := (centerDefiningIdeal_baseChange_eq_augmentation_iff (K := ℝ) _).mpr h
  have hw := (centerDefiningIdeal_eq_augmentation_iff_forall_isCentralPoint_eq_one _).mp hℝ
    (CommAlgCat.of ℝ (LaurentPolynomial ℝ)) _ D.isCentralPoint_weightCocharacter
  apply CommHopfAlgCat.hom_ext
  ext a : 1
  exact (congrArg (fun p ↦ p.ofConv a) hw).trans (AlgHom.convOne_apply a)

/-- The adjoint datum has trivial weight. -/
@[simp]
theorem weightCocharacter_adjoint :
    D.adjoint.weightCocharacter = CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom ℝ (LaurentPolynomial ℝ)).comp
        (Bialgebra.counitBialgHom ℝ (baseChange (K := ℝ) D.adjoint.G.obj.obj))) :=
  D.adjoint.weightCocharacter_eq_unit_comp_counit D.centerDefiningIdeal_adjoint

/-- The adjoint datum always has rational weight. -/
@[simp]
theorem hasRationalWeight_adjoint : D.adjoint.HasRationalWeight := by
  refine ⟨(Bialgebra.unitBialgHom ℚ (LaurentPolynomial ℚ)).comp
    (Bialgebra.counitBialgHom ℚ D.adjoint.G.obj.obj), ?_⟩
  rw [weightCocharacter_adjoint, CommHopfAlgCat.hom_ofHom]
  apply BialgHom.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro s x
  suffices s • Coalgebra.counit (R := ℚ) x • (1 : LaurentPolynomial ℝ) =
      Coalgebra.counit (R := ℚ) x • s • (1 : LaurentPolynomial ℝ) by
    simpa [Bialgebra.unitBialgHom, Algebra.algebraMap_eq_smul_one] using this
  exact smul_comm _ _ _

end

end Shimura.PureDatum

end TauCeti
