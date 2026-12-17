/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.AffineChart
public import TauCeti.AlgebraicGeometry.MonoidAlgebra.BaseChange

/-!
# The torus action on affine toric charts over an arbitrary commutative ring

For a commutative ring `R` and a cone `σ`, the coordinate ring `R[P_σ]` of the affine toric
chart of `σ` is graded by the character lattice. The grading is the coaction of the split torus
`Spec R[P_0] = Spec R[M]` of the zero cone: the monomial of a character `m` goes to the monomial
of `m` on the torus tensored with the original monomial. The coefficient is kept, so nothing is
reduced and nilpotent coefficients survive.

The counit and coassociativity identities make the coaction an internal action of the torus
bialgebra in the opposite category of commutative `R`-algebras, and Mathlib's monoidal spectrum
functor `AlgebraicGeometry.algSpec` turns it into an internal action of the split torus on the
chart, in schemes over `Spec R`. Restriction to a face is equivariant, which is what lets the
chart actions glue to the toric scheme of a fan. On the zero cone the action is the
multiplication of the torus. Changing coefficients along `R → S` commutes with the coaction.

No rationality, salience or regularity hypothesis is placed on the cone, and none on `R`.

The construction follows the complex-coefficient coaction
`TauCeti.Toric.affineCoordinateRingCoaction` (in
`TauCeti.Geometry.Toric.Algebraic.TorusAction.Coaction`) and its action on the affine toric
scheme, carried over to the coordinate rings `affineChartRing R`.

## Main declarations

* `TauCeti.Toric.affineChartRingCoaction`: the grading coaction `R[P_σ] → R[M] ⊗[R] R[P_σ]`.
* `TauCeti.Toric.affineChartRingCoaction_counit`, `affineChartRingCoaction_coassoc`: the
  coaction laws.
* `TauCeti.Toric.affineChartRingCoaction_comp_face`: face restriction is equivariant.
* `TauCeti.Toric.affineChartRingCoaction_comp_algebraMap`: compatibility with coefficient change.
* `TauCeti.Toric.affineChartModObj`: the internal action of the split torus on the affine chart
  over `Spec R`.
* `TauCeti.Toric.isModHom_faceAffineChartMap`: face chart morphisms are equivariant.
* `TauCeti.Toric.map_specAlgebraMap_comp_affineChartModObj_smul_left`: changing coefficients
  along `R → S` intertwines the actions on the charts over `S` and over `R`.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§1.2–1.3.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §§1.1 and 3.1.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, 6.1.1–6.1.2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite AddMonoidAlgebra
open scoped TensorProduct AlgebraMonoidAlgebra

namespace TauCeti.Toric

/-! ### The grading coaction -/

section Coaction

variable (R : Type*) [CommSemiring R] {N V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)

/-- The coaction of the split torus on the coordinate ring `R[P_σ]` of the affine toric chart of
`σ` over `R`. The first tensor factor is the coordinate ring of the zero-cone chart, the split
torus; a monomial of character `m` goes to the monomial of `m` on the torus tensored with itself
(`affineChartRingCoaction_single`). -/
noncomputable def affineChartRingCoaction (σ : PointedCone ℝ V) :
    affineChartRing R hi σ →ₐ[R]
      affineChartRing R hi (⊥ : PointedCone ℝ V) ⊗[R] affineChartRing R hi σ :=
  (Algebra.TensorProduct.map
    (mapDomainAlgHom R R (AddSubmonoid.inclusion (dualSemigroup_anti hi bot_le)))
    (AlgHom.id R (affineChartRing R hi σ))).comp
      (Bialgebra.comulAlgHom R (affineChartRing R hi σ))

/-- The coaction records the character of a monomial in the torus factor and keeps the monomial,
with its coefficient, in the chart factor. -/
@[simp]
theorem affineChartRingCoaction_single (σ : PointedCone ℝ V) (m : dualSemigroup hi σ) (r : R) :
    affineChartRingCoaction R hi σ (single m r) =
      single (AddSubmonoid.inclusion (dualSemigroup_anti hi bot_le) m) 1 ⊗ₜ[R] single m r := by
  simp [affineChartRingCoaction]

/-- Evaluating the torus factor at the identity of the torus recovers the original function. -/
theorem affineChartRingCoaction_counit (σ : PointedCone ℝ V) :
    ((Algebra.TensorProduct.lid R (affineChartRing R hi σ)).toAlgHom.comp
      (Algebra.TensorProduct.map
        (Bialgebra.counitAlgHom R (affineChartRing R hi (⊥ : PointedCone ℝ V)))
        (AlgHom.id R (affineChartRing R hi σ)))).comp
          (affineChartRingCoaction R hi σ) = AlgHom.id R (affineChartRing R hi σ) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro m
    simp
  · exact Subsingleton.elim _ _

/-- The two ways of coacting twice agree after reassociating the tensor product. This is the
coordinate-ring form of the associativity of the torus action. -/
theorem affineChartRingCoaction_coassoc (σ : PointedCone ℝ V) :
    ((Algebra.TensorProduct.assoc R R R
      (affineChartRing R hi (⊥ : PointedCone ℝ V))
      (affineChartRing R hi (⊥ : PointedCone ℝ V))
      (affineChartRing R hi σ)).toAlgHom.comp
        (Algebra.TensorProduct.map
          (Bialgebra.comulAlgHom R (affineChartRing R hi (⊥ : PointedCone ℝ V)))
          (AlgHom.id R (affineChartRing R hi σ)))).comp
            (affineChartRingCoaction R hi σ) =
      (Algebra.TensorProduct.map
        (AlgHom.id R (affineChartRing R hi (⊥ : PointedCone ℝ V)))
        (affineChartRingCoaction R hi σ)).comp (affineChartRingCoaction R hi σ) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro m
    simp
  · exact Subsingleton.elim _ _

/-- Restriction to a face is equivariant for the coactions: the coactions agree on the
coordinate rings of chart overlaps. -/
theorem affineChartRingCoaction_comp_face {σ τ : PointedCone ℝ V} (hτσ : τ.IsFaceOf σ) :
    (affineChartRingCoaction R hi τ).comp (faceAffineChartRingMap R hi hτσ) =
      (Algebra.TensorProduct.map
        (AlgHom.id R (affineChartRing R hi (⊥ : PointedCone ℝ V)))
        (faceAffineChartRingMap R hi hτσ)).comp (affineChartRingCoaction R hi σ) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro m
    simp only [AlgHom.comp_apply, faceAffineChartRingMap_single, affineChartRingCoaction_single,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    -- Both sides carry the same character, included into the zero-cone dual semigroup.
    exact congrArg (fun x ↦ single x 1 ⊗ₜ[R] _)
      (Subtype.ext (by simp [AddSubmonoid.coe_inclusion]))
  · exact Subsingleton.elim _ _

/-- On the zero cone, the coaction is the comultiplication of the torus bialgebra. -/
@[simp]
theorem affineChartRingCoaction_bot :
    affineChartRingCoaction R hi (⊥ : PointedCone ℝ V) =
      Bialgebra.comulAlgHom R (affineChartRing R hi (⊥ : PointedCone ℝ V)) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro m
    simp only [affineChartRingCoaction_single, Bialgebra.comulAlgHom_apply, comul_single]
    -- The inclusion of the zero-cone dual semigroup into itself is the identity.
    exact congrArg (fun x ↦ single x 1 ⊗ₜ[R] _)
      (Subtype.ext (by simp [AddSubmonoid.coe_inclusion]))
  · exact Subsingleton.elim _ _

/-- Changing coefficients along `R → S` commutes with the coaction. -/
theorem affineChartRingCoaction_comp_algebraMap (S : Type*) [CommSemiring S] [Algebra R S]
    (σ : PointedCone ℝ V) :
    (affineChartRingCoaction S hi σ).toRingHom.comp
        (algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ)) =
      (Algebra.TensorProduct.mapRingHom (algebraMap R S)
        (algebraMap (affineChartRing R hi ⊥) (affineChartRing S hi ⊥))
        (algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ))
        (by ext; simp) (by ext; simp)).comp
          (affineChartRingCoaction R hi σ).toRingHom := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp
  · intro m
    simp

end Coaction

/-! ### The internal action on an affine chart -/

section Scheme

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)

/-- Mathlib's braided spectrum functor over the bundled base `R`, as a lax monoidal functor, so
that it carries internal actions in the opposite category of commutative `R`-algebras to
internal actions in schemes over `Spec R`. -/
noncomputable local instance algSpecLaxMonoidal : (algSpec (.of R)).LaxMonoidal :=
  (braidedAlgSpec (R := .of R)).toLaxBraided.toLaxMonoidal

/-- The coaction as an internal action of the torus bialgebra on the coordinate ring of the
chart, in the opposite category of commutative `R`-algebras. -/
@[instance_reducible]
noncomputable def affineChartRingCoactionModObj (σ : PointedCone ℝ V) :
    ModObj (op (CommAlgCat.of R (affineChartRing R hi (⊥ : PointedCone ℝ V))))
      (op (CommAlgCat.of R (affineChartRing R hi σ))) where
  smul := (CommAlgCat.ofHom (affineChartRingCoaction R hi σ)).op
  one_smul := by
    simp only [selfLeftAction_actionUnitIso]
    rw [← cancel_epi (λ_ (op (CommAlgCat.of R (affineChartRing R hi σ)))).inv,
      Iso.inv_hom_id]
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    exact affineChartRingCoaction_counit R hi σ
  mul_smul := by
    simp only [selfLeftAction_actionAssocIso]
    rw [← cancel_epi (α_
      (op (CommAlgCat.of R (affineChartRing R hi (⊥ : PointedCone ℝ V))))
      (op (CommAlgCat.of R (affineChartRing R hi (⊥ : PointedCone ℝ V))))
      (op (CommAlgCat.of R (affineChartRing R hi σ)))).inv,
      Iso.inv_hom_id_assoc]
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    exact affineChartRingCoaction_coassoc R hi σ

/-- The internal action has the grading coaction as its comorphism. -/
@[simp]
theorem affineChartRingCoactionModObj_smul (σ : PointedCone ℝ V) :
    (affineChartRingCoactionModObj R hi σ).smul =
      (CommAlgCat.ofHom (affineChartRingCoaction R hi σ)).op := (rfl)

/-- Restriction to a face is a morphism of internal torus actions on coordinate rings. -/
theorem isModHom_faceAffineChartRingMap {σ τ : PointedCone ℝ V} (hτσ : τ.IsFaceOf σ) :
    letI := affineChartRingCoactionModObj R hi τ
    letI := affineChartRingCoactionModObj R hi σ
    IsModHom (op (CommAlgCat.of R (affineChartRing R hi (⊥ : PointedCone ℝ V))))
      (CommAlgCat.ofHom (faceAffineChartRingMap R hi hτσ)).op := by
  let := affineChartRingCoactionModObj R hi τ
  let := affineChartRingCoactionModObj R hi σ
  constructor
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  exact affineChartRingCoaction_comp_face R hi hτσ

/-- The split torus acts on the affine toric chart of every cone, in schemes over `Spec R`. The
action is the image of the grading coaction under the monoidal spectrum functor, so its unit and
associativity laws are those of the coaction. -/
noncomputable instance affineChartModObj (σ : PointedCone ℝ V) :
    ModObj ((affineChart R hi (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)))
      ((affineChart R hi σ).asOver (Spec (.of R))) := by
  letI := affineChartRingCoactionModObj R hi σ
  exact (algSpec (.of R)).modObjObj
    (op (CommAlgCat.of R (affineChartRing R hi (⊥ : PointedCone ℝ V))))
    (op (CommAlgCat.of R (affineChartRing R hi σ)))

/-- On underlying schemes, the action on an affine chart is the spectrum of the grading coaction,
with its source identified with the spectrum of the tensor product. -/
@[simp]
theorem affineChartModObj_smul_left (σ : PointedCone ℝ V) :
    γ[(affineChart R hi (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)),
        (affineChart R hi σ).asOver (Spec (.of R))].left =
      (pullbackSpecIso R (affineChartRing R hi (⊥ : PointedCone ℝ V))
        (affineChartRing R hi σ)).hom ≫
      Spec.map (CommRingCat.ofHom (affineChartRingCoaction R hi σ).toRingHom) := by
  let := affineChartRingCoactionModObj R hi σ
  have h := (algSpec (.of R)).modObjObj_smul
    (op (CommAlgCat.of R (affineChartRing R hi (⊥ : PointedCone ℝ V))))
    (op (CommAlgCat.of R (affineChartRing R hi σ)))
  rw [affineChartRingCoactionModObj_smul] at h
  have hl := congrArg (fun f ↦ f.left) h
  simp only [Over.comp_left, algSpec_map_left] at hl
  exact hl

/-- On the zero-cone chart, the split torus acts on itself by multiplication. -/
@[simp]
theorem affineChartModObj_bot :
    affineChartModObj R hi (⊥ : PointedCone ℝ V) =
      ModObj.regular ((affineChart R hi (⊥ : PointedCone ℝ V)).asOver (Spec (.of R))) := by
  apply ModObj.ext
  apply Over.OverMorphism.ext
  rw [affineChartModObj_smul_left, affineChartRingCoaction_bot]
  exact (mul_spec_asOver_spec_left (R := .of R)
    (A := .of (affineChartRing R hi (⊥ : PointedCone ℝ V)))).symm

/-- Face chart morphisms are morphisms over `Spec R`. -/
instance isOver_faceAffineChartMap {σ τ : PointedCone ℝ V} (hτσ : τ.IsFaceOf σ) :
    (faceAffineChartMap R hi hτσ).IsOver (Spec (.of R)) := by
  rw [faceAffineChartMap_def]
  infer_instance

/-- Face chart morphisms are equivariant for the torus actions on the affine charts. -/
instance isModHom_faceAffineChartMap {σ τ : PointedCone ℝ V} (hτσ : τ.IsFaceOf σ) :
    IsModHom ((affineChart R hi (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)))
      ((faceAffineChartMap R hi hτσ).asOver (Spec (.of R))) := by
  simp only [faceAffineChartMap_def]
  let := affineChartRingCoactionModObj R hi τ
  let := affineChartRingCoactionModObj R hi σ
  let := isModHom_faceAffineChartRingMap R hi hτσ
  exact (algSpec (.of R)).modObjObj_isModHom
    (op (CommAlgCat.of R (affineChartRing R hi (⊥ : PointedCone ℝ V))))
    (CommAlgCat.ofHom (faceAffineChartRingMap R hi hτσ)).op

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S]

-- In tensor-product coordinates, the coefficient change of the product of the torus with a chart
-- is the spectrum of the coefficient change of the tensor product.
@[reassoc]
private theorem pullbackSpecIso_inv_comp_map_specAlgebraMap (σ : PointedCone ℝ V) :
    (pullbackSpecIso S (affineChartRing S hi (⊥ : PointedCone ℝ V))
        (affineChartRing S hi σ)).inv ≫
      pullback.map _ _ _ _
        (Spec.algebraMap (affineChartRing R hi ⊥) (affineChartRing S hi ⊥))
        (Spec.algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ))
        (Spec.algebraMap R S)
        (TauCeti.AlgebraicGeometry.isPullback_addMonoidAlgebraSpec R S _).w.symm
        (TauCeti.AlgebraicGeometry.isPullback_addMonoidAlgebraSpec R S _).w.symm =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.mapRingHom (algebraMap R S)
        (algebraMap (affineChartRing R hi ⊥) (affineChartRing S hi ⊥))
        (algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ))
        (by ext; simp) (by ext; simp))) ≫
      (pullbackSpecIso R (affineChartRing R hi (⊥ : PointedCone ℝ V))
        (affineChartRing R hi σ)).inv := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullbackSpecIso_inv_fst_assoc,
      pullbackSpecIso_inv_fst, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply AddMonoidAlgebra.ringHom_ext <;> intro <;> simp
  · simp only [Category.assoc, pullback.lift_snd, pullbackSpecIso_inv_snd_assoc,
      pullbackSpecIso_inv_snd, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply AddMonoidAlgebra.ringHom_ext <;> intro <;> simp

-- The coefficient change of the action domain intertwines the spectra of the coactions.
private theorem map_specAlgebraMap_comp_pullbackSpecIso_hom (σ : PointedCone ℝ V) :
    pullback.map _ _ _ _
        (Spec.algebraMap (affineChartRing R hi ⊥) (affineChartRing S hi ⊥))
        (Spec.algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ))
        (Spec.algebraMap R S)
        (TauCeti.AlgebraicGeometry.isPullback_addMonoidAlgebraSpec R S _).w.symm
        (TauCeti.AlgebraicGeometry.isPullback_addMonoidAlgebraSpec R S _).w.symm ≫
      (pullbackSpecIso R (affineChartRing R hi (⊥ : PointedCone ℝ V))
        (affineChartRing R hi σ)).hom ≫
      Spec.map (CommRingCat.ofHom (affineChartRingCoaction R hi σ).toRingHom) =
    ((pullbackSpecIso S (affineChartRing S hi (⊥ : PointedCone ℝ V))
        (affineChartRing S hi σ)).hom ≫
      Spec.map (CommRingCat.ofHom (affineChartRingCoaction S hi σ).toRingHom)) ≫
      Spec.algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ) := by
  rw [Category.assoc, ← cancel_epi (pullbackSpecIso S _ _).inv, Iso.inv_hom_id_assoc,
    pullbackSpecIso_inv_comp_map_specAlgebraMap_assoc, Iso.inv_hom_id_assoc]
  simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    affineChartRingCoaction_comp_algebraMap]

/-- Changing coefficients along `R → S` intertwines the torus actions on an affine chart: the
coefficient change of the torus and of the chart, followed by the action over `R`, is the action
over `S` followed by the coefficient change of the chart. -/
@[reassoc]
theorem map_specAlgebraMap_comp_affineChartModObj_smul_left (σ : PointedCone ℝ V) :
    pullback.map _ _ _ _
        (Spec.algebraMap (affineChartRing R hi ⊥) (affineChartRing S hi ⊥))
        (Spec.algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ))
        (Spec.algebraMap R S)
        (TauCeti.AlgebraicGeometry.isPullback_addMonoidAlgebraSpec R S _).w.symm
        (TauCeti.AlgebraicGeometry.isPullback_addMonoidAlgebraSpec R S _).w.symm ≫
      γ[(affineChart R hi (⊥ : PointedCone ℝ V)).asOver (Spec (.of R)),
        (affineChart R hi σ).asOver (Spec (.of R))].left =
    γ[(affineChart S hi (⊥ : PointedCone ℝ V)).asOver (Spec (.of S)),
        (affineChart S hi σ).asOver (Spec (.of S))].left ≫
      Spec.algebraMap (affineChartRing R hi σ) (affineChartRing S hi σ) := by
  rw [affineChartModObj_smul_left, affineChartModObj_smul_left]
  -- The chart actions are now spectra of coactions; the remaining square lives on `Spec`s.
  exact map_specAlgebraMap_comp_pullbackSpecIso_hom R hi S σ

end BaseChange

end Scheme

end TauCeti.Toric
