/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge.Weight
public import TauCeti.Geometry.Shimura.ShimuraData.CenterQuotient
public import TauCeti.Geometry.Shimura.ShimuraData.Product
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange

/-!
# The weight of a pure Shimura datum

For a point `h` of a Shimura datum `(G, X)`, the weight is the cocharacter
`t ↦ h(t⁻¹)` of the real group. By SV1 every adjoint Hodge type has weight zero.
The weight therefore lands in the scheme-theoretic center and is the same for all
members of the conjugacy class, even across different connected components.

`TauCeti.Shimura.PureDatum.weightCocharacter` is this common cocharacter.
Its descent to the rational group is a separate condition, `HasRationalWeight`.
Morphisms preserve the weight, and the rationality of the weight can be tested after a closed
immersion of data. A product has rational weight exactly when both factors
do, and a datum with trivial center (in particular the adjoint datum) has trivial weight.

See J. S. Milne, *Introduction to Shimura Varieties*, §§4–5.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

namespace DeligneTorus

variable {H : CommHopfAlgCat ℝ} {h : H ⟶ CommHopfAlgCat.of ℝ S}

/-- For a connected real group of finite type, the weight of a homomorphism with adjoint
Hodge types of weight zero is constant on its full conjugacy class. -/
theorem comp_weightCocharacter_eq_of_mem_orbit [Algebra.FiniteType ℝ H]
    [ConnectedSpace (PrimeSpectrum H)] (hh : ∀ p q, p + q ≠ 0 → adjointHodgeComponent h p q = ⊥)
    {X : ShimuraData.ConjugacyClass H} {h' : H ⟶ CommHopfAlgCat.of ℝ S}
    (hx : h' ∈ X.orbit) (hy : h ∈ X.orbit) :
    h' ≫ CommHopfAlgCat.ofHom weightCocharacter = h ≫ CommHopfAlgCat.ofHom weightCocharacter := by
  rw [← ShimuraData.ConjugacyClass.mem_orbit_iff.mp hy,
    ShimuraData.ConjugacyClass.orbit_ofHom] at hx
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hx
  rw [← hg, CommHopfAlgCat.smul_hom_def, Category.assoc, ← CommHopfAlgCat.smul_hom_def]
  apply CommHopfAlgCat.smul_hom_of_isCentralPoint
  rw [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom]
  exact isCentralPoint_weightCocharacter_comp hh

end DeligneTorus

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
  apply DeligneTorus.isCentralPoint_weightCocharacter_comp
  exact fun p q hpq ↦ (DeligneTorus.hasShimuraAdjointHodgeTypes_iff _).mp (D.sv1 _) p q (.inl hpq)

variable {D} {E : PureDatum}

/-- Every point of the conjugacy class gives the same weight cocharacter. -/
@[reassoc (attr := simp)]
theorem comp_weightCocharacter (x : D.Point) :
    x.val ≫ CommHopfAlgCat.ofHom DeligneTorus.weightCocharacter = D.weightCocharacter := by
  have := (D.G.property.geometricallyConnected.baseChange ℚ ℝ D.G.obj.obj).connectedSpace
  rw [weightCocharacter]
  refine DeligneTorus.comp_weightCocharacter_eq_of_mem_orbit ?_ x.property
    (Classical.arbitrary D.Point).property
  exact fun p q hpq ↦ (DeligneTorus.hasShimuraAdjointHodgeTypes_iff _).mp (D.sv1 _) p q (.inl hpq)

/-- A morphism of Shimura data carries the weight to the weight. -/
@[reassoc (attr := simp)]
theorem Hom.map_weightCocharacter (f : D ⟶ E) :
    baseChangeMap (K := ℝ) f.comap ≫ D.weightCocharacter = E.weightCocharacter := by
  obtain ⟨x⟩ : Nonempty D.Point := inferInstance
  rw [← comp_weightCocharacter x, ← Category.assoc, ← baseChangeFunctor_map,
    ← Hom.coe_mapPoint, comp_weightCocharacter]

/-- The target of a morphism of Shimura data has trivial weight if the source has. -/
theorem Hom.weightCocharacter_eq_trivialCocharacter (f : D ⟶ E)
    (h : D.weightCocharacter = CommHopfAlgCat.ofHom
      (trivialCocharacter ℝ (baseChange (K := ℝ) D.G.obj.obj))) :
    E.weightCocharacter = CommHopfAlgCat.ofHom
      (trivialCocharacter ℝ (baseChange (K := ℝ) E.G.obj.obj)) := by
  rw [← f.map_weightCocharacter, h]
  apply CommHopfAlgCat.hom_ext
  ext x
  simp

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

/-- **Rationality of the weight can be tested after a closed immersion of data.** -/
theorem hasRationalWeight_iff_of_surjective_comap (f : D ⟶ E)
    (hf : Function.Surjective f.comap.hom) : D.HasRationalWeight ↔ E.HasRationalWeight := by
  refine ⟨fun h ↦ h.map f, fun ⟨w, hw⟩ ↦ ?_⟩
  refine BialgHom.exists_baseChangeCocharacter_eq_of_surjective
    (algebraMap ℚ ℝ).injective hf _ w ?_
  rw [hw, ← f.map_weightCocharacter, CommHopfAlgCat.hom_comp, hom_baseChangeMap]

/-- A product has rational weight exactly when both factors have rational weight. -/
@[simp]
theorem hasRationalWeight_prod_iff :
    (prod D E).HasRationalWeight ↔ D.HasRationalWeight ∧ E.HasRationalWeight := by
  refine ⟨fun h ↦ ⟨h.map (prodFst D E), h.map (prodSnd D E)⟩, ?_⟩
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  let w := CommHopfAlgCat.tensorProductDesc (H := D.G.obj.obj) (K := E.G.obj.obj)
    (CommHopfAlgCat.ofHom u) (CommHopfAlgCat.ofHom v)
  let wℝ : baseChange (K := ℝ) (CommHopfAlgCat.of ℚ (D.G.obj.obj ⊗[ℚ] E.G.obj.obj)) ⟶
      CommHopfAlgCat.of ℝ (LaurentPolynomial ℝ) :=
    CommHopfAlgCat.ofHom (w.hom.baseChangeCocharacter ℝ)
  have h₁ := (prodFst D E).map_weightCocharacter
  have h₂ := (prodSnd D E).map_weightCocharacter
  rw [prodFst_comap] at h₁
  rw [prodSnd_comap] at h₂
  -- The coordinate algebra of the product reduces to the tensor product of the two factors.
  refine ⟨w.hom, congrArg CommHopfAlgCat.Hom.hom
    (baseChange_tensorProduct_hom_ext (f := wℝ) (g := (prod D E).weightCocharacter)
      (Eq.trans ?_ h₁.symm) (Eq.trans ?_ h₂.symm))⟩
  all_goals
    apply CommHopfAlgCat.hom_ext
    dsimp only [wℝ]
    rw [CommHopfAlgCat.hom_comp, hom_baseChangeMap, CommHopfAlgCat.hom_ofHom,
      ← BialgHom.baseChangeCocharacter_comp, ← CommHopfAlgCat.hom_comp]
  · rw [CommHopfAlgCat.includeLeft_tensorProductDesc, CommHopfAlgCat.hom_ofHom, hu]
  · rw [CommHopfAlgCat.includeRight_tensorProductDesc, CommHopfAlgCat.hom_ofHom, hv]

variable (D)

/-- A datum with trivial center has trivial weight. -/
theorem weightCocharacter_eq_trivialCocharacter
    (h : centerDefiningIdeal D.G.obj.obj = HopfIdeal.augmentation ℚ D.G.obj.obj) :
    D.weightCocharacter = CommHopfAlgCat.ofHom
      (trivialCocharacter ℝ (baseChange (K := ℝ) D.G.obj.obj)) := by
  have hℝ := (centerDefiningIdeal_baseChange_eq_augmentation_iff (K := ℝ) _).mpr h
  have hw := (centerDefiningIdeal_eq_augmentation_iff_forall_isCentralPoint_eq_one _).mp hℝ
    (CommAlgCat.of ℝ (LaurentPolynomial ℝ)) _ D.isCentralPoint_weightCocharacter
  apply CommHopfAlgCat.hom_ext
  rw [CommHopfAlgCat.hom_ofHom]
  apply BialgHom.coe_toAlgHom_injective
  apply toConv_injective
  rw [BialgHom.toAlgHom_convOne]
  exact hw

/-- A datum with trivial center has rational weight. -/
theorem hasRationalWeight_of_centerDefiningIdeal_eq_augmentation
    (h : centerDefiningIdeal D.G.obj.obj = HopfIdeal.augmentation ℚ D.G.obj.obj) :
    D.HasRationalWeight := by
  refine ⟨trivialCocharacter ℚ D.G.obj.obj, ?_⟩
  rw [BialgHom.baseChangeCocharacter_trivialCocharacter,
    D.weightCocharacter_eq_trivialCocharacter h, CommHopfAlgCat.hom_ofHom]

/-- The adjoint datum has trivial weight. -/
@[simp]
theorem weightCocharacter_adjoint :
    D.adjoint.weightCocharacter = CommHopfAlgCat.ofHom
      (trivialCocharacter ℝ (baseChange (K := ℝ) D.adjoint.G.obj.obj)) :=
  D.adjoint.weightCocharacter_eq_trivialCocharacter D.centerDefiningIdeal_adjoint

/-- The adjoint datum always has rational weight. -/
@[simp]
theorem hasRationalWeight_adjoint : D.adjoint.HasRationalWeight :=
  D.adjoint.hasRationalWeight_of_centerDefiningIdeal_eq_augmentation D.centerDefiningIdeal_adjoint

end

end Shimura.PureDatum

end TauCeti
