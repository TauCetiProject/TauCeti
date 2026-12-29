/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Trace
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Subcategory
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.PivotalElement
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Rigid
import TauCeti.CategoryTheory.Linear.FullSubcategory

/-!
# The pivotal category of type-1 modules

Let `U_k` be the specialized integral form over a field `k` for which it is a Hopf algebra
(`IsIntegralFormTensorSeparated D k`), at any `q ∈ kˣ`. Let `y` be a coweight with `⟨αᵢ, y⟩ = 2dᵢ`
for every simple root `αᵢ`, for example a representative of `2ρ`
(`TauCeti.CartanDatum.IsTwoRho.pairing_root`). The element `K_(-y)` of `U_k` is group-like, and the
square of the antipode is conjugation by it. So the maps `m ↦ (φ ↦ φ(K_(-y) m))` form a pivotal
structure on the category of finite-dimensional `U_k`-modules.

The category `Rep_q(G)` of finite-dimensional type-1 modules (`TypeOneModuleCat D k`) is a full
monoidal subcategory, closed under right and left duals. So it is rigid, for every Cartan datum, and
for a coweight `y` as above it is pivotal. Its duals and pivotal isomorphisms are those of
finite-dimensional `U_k`-modules.

The right and left traces of `f : M ⟶ M` are the traces of the linear maps `K_(-y) f` and `K_y f`.

The coweight `y` is determined only up to coweights orthogonal to all roots, and it need not exist.
The pivotal structures depend on `y`, so they are not instances. The rigid structures, which do not
depend on `y`, are the instances of `TypeOne.Rigid`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormPivotalCategory`: the pivotal structure on
  finite-dimensional `U_k`-modules.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.pivotalCategory`: the pivotal structure on
  `Rep_q(G)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.dualEquiv_pivotalIsoApp_hom_apply`: the
  pivotal isomorphism sends `m` to `φ ↦ φ(K_(-y) m)`.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.rightTrace_eq_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.leftTrace_eq_smul`: the pivotal traces.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.rightDim_eq_smul`,
  `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.leftDim_eq_smul`: the pivotal dimensions.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, Section 4.7.
* `TauCeti.QuantumGroups.UqSl2.Pivotal`: the rank-one precedent in this library. It constructs the
  pivotal structure of `K⁻¹` on finite-dimensional `UqSl2 q`-modules over `ℂ` and computes its
  traces. The statements and proofs here follow the same pattern.
-/

public noncomputable section

open CategoryTheory MonoidalCategory LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

open BialgebraModule

universe u v w

variable {ι : Type v} {X Y : Type w} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} (k : Type u) [Field k] [Algebra ℤ[T;T⁻¹] k]
  [IsIntegralFormTensorSeparated D k] {y : Y}
  (hy : ∀ i, D.pairing (D.root i) y = 2 * D.symmetrizer i)

/-- If `⟨αᵢ, y⟩ = 2dᵢ` for all `i`, the maps `m ↦ (φ ↦ φ(K_(-y) m))` form a pivotal structure on
finite-dimensional `U_k`-modules. -/
abbrev integralFormPivotalCategory :
    PivotalCategory (FiniteHopfModuleCat k (IntegralFormBaseChange D k)) :=
  -- `FiniteHopfModuleCat.pivotalCategory` is over `FiniteHopfModuleCat.rigidCategory hS`, with a
  -- proof `hS` that the antipode is bijective. The instance on `U_k`-modules is the same
  -- definition for another proof, so the two rigid structures are equal by definition.
  FiniteHopfModuleCat.pivotalCategory (g := specializedKUnitsHom D k (.ofAdd (-y)))
    (antipode_antipode_eq_specializedKUnitsHom_conj D k hy)
    ((val_specializedKUnitsHom D k (-y)).symm ▸ isGroupLikeElem_specializedK D k (-y))

namespace TypeOneModuleCat

variable [DecidableEq X]

/-- **The pivotal structure on `Rep_q(G)`** given by `K_(-y)`, for a coweight `y` with
`⟨αᵢ, y⟩ = 2dᵢ` for all `i`. It is the restriction of `integralFormPivotalCategory`. -/
abbrev pivotalCategory : PivotalCategory (TypeOneModuleCat D k) :=
  letI := integralFormPivotalCategory k hy
  ObjectProperty.fullPivotalSubcategory (FiniteHopfModuleCat.isTypeOne D k)

variable {k}

/-- For the pivotal structure of a coweight `y` with `⟨αᵢ, y⟩ = 2dᵢ` for all `i`, the pivotal
isomorphism of a type-1 module `M` sends `m` to the functional `φ ↦ φ(K_(-y) m)` on the dual
of `M`. -/
theorem dualEquiv_pivotalIsoApp_hom_apply (M : TypeOneModuleCat D k) (m : M.obj)
    (φ : (M.objᘁ : FiniteHopfModuleCat k (IntegralFormBaseChange D k))) :
    letI := pivotalCategory k hy
    dualEquiv k (IntegralFormBaseChange D k)
        (M.objᘁ : FiniteHopfModuleCat k (IntegralFormBaseChange D k))
        ((pivotalIsoApp M).hom.hom.hom.hom m) φ =
      dualEquiv k (IntegralFormBaseChange D k) M.obj φ (specializedK D k (-y) • m) := by
  let := integralFormPivotalCategory k hy
  let := pivotalCategory k hy
  -- The underlying object of `Mᘁᘁ` is by definition the double dual of `M.obj`.
  refine (congrArg (fun f : M.obj ⟶ (M.objᘁ)ᘁ =>
    dualEquiv k (IntegralFormBaseChange D k)
      (M.objᘁ : FiniteHopfModuleCat k (IntegralFormBaseChange D k)) (f.hom.hom m) φ)
    (ObjectProperty.pivotalIsoApp_hom_hom M)).trans ?_
  rw [FiniteHopfModuleCat.pivotalIsoApp_pivotalCategory,
    FiniteHopfModuleCat.dualEquiv_unitEvalIso_hom_apply, val_specializedKUnitsHom]

/-- For the pivotal structure of a coweight `y` with `⟨αᵢ, y⟩ = 2dᵢ` for all `i`, the right trace of
an endomorphism `f` of a type-1 module is the trace of `K_(-y) f`. -/
@[simp]
theorem rightTrace_eq_smul {M : TypeOneModuleCat D k} (f : M ⟶ M) :
    letI := pivotalCategory k hy
    rightTrace f =
      LinearMap.trace k M.obj (Algebra.lsmul k k M.obj (specializedK D k (-y)) ∘ₗ
        f.hom.hom.hom.restrictScalars k) • 𝟙 (𝟙_ (TypeOneModuleCat D k)) := by
  let := integralFormPivotalCategory k hy
  let := pivotalCategory k hy
  refine ObjectProperty.hom_ext _ ((ObjectProperty.rightTrace_hom f).trans
    ((FiniteHopfModuleCat.rightTrace_eq_smul _ _ f.hom).trans ?_))
  simp only [val_specializedKUnitsHom, ObjectProperty.smul_hom,
    ObjectProperty.FullSubcategory.id_hom, ObjectProperty.tensorUnit_obj]

/-- For the pivotal structure of a coweight `y` with `⟨αᵢ, y⟩ = 2dᵢ` for all `i`, the left trace of
an endomorphism `f` of a type-1 module is the trace of `K_y f`. -/
@[simp]
theorem leftTrace_eq_smul {M : TypeOneModuleCat D k} (f : M ⟶ M) :
    letI := pivotalCategory k hy
    leftTrace f =
      LinearMap.trace k M.obj (Algebra.lsmul k k M.obj (specializedK D k y) ∘ₗ
        f.hom.hom.hom.restrictScalars k) • 𝟙 (𝟙_ (TypeOneModuleCat D k)) := by
  let := integralFormPivotalCategory k hy
  let := pivotalCategory k hy
  refine ObjectProperty.hom_ext _ ((ObjectProperty.leftTrace_hom f).trans
    ((FiniteHopfModuleCat.leftTrace_eq_smul _ _ f.hom).trans ?_))
  simp only [val_inv_specializedKUnitsHom, neg_neg, ObjectProperty.smul_hom,
    ObjectProperty.FullSubcategory.id_hom, ObjectProperty.tensorUnit_obj]

/-- For the pivotal structure of a coweight `y` with `⟨αᵢ, y⟩ = 2dᵢ` for all `i`, the right
dimension of a type-1 module is the trace of `K_(-y)`. -/
@[simp]
theorem rightDim_eq_smul (M : TypeOneModuleCat D k) :
    letI := pivotalCategory k hy
    rightDim M = LinearMap.trace k M.obj (Algebra.lsmul k k M.obj (specializedK D k (-y))) •
      𝟙 (𝟙_ (TypeOneModuleCat D k)) := by
  let := pivotalCategory k hy
  rw [← rightTrace_id, rightTrace_eq_smul hy, ObjectProperty.FullSubcategory.id_hom,
    FiniteHopfModuleCat.hom_hom_id, LinearMap.restrictScalars_id, LinearMap.comp_id]

/-- For the pivotal structure of a coweight `y` with `⟨αᵢ, y⟩ = 2dᵢ` for all `i`, the left
dimension of a type-1 module is the trace of `K_y`. -/
@[simp]
theorem leftDim_eq_smul (M : TypeOneModuleCat D k) :
    letI := pivotalCategory k hy
    leftDim M = LinearMap.trace k M.obj (Algebra.lsmul k k M.obj (specializedK D k y)) •
      𝟙 (𝟙_ (TypeOneModuleCat D k)) := by
  let := pivotalCategory k hy
  rw [← leftTrace_id, leftTrace_eq_smul hy, ObjectProperty.FullSubcategory.id_hom,
    FiniteHopfModuleCat.hom_hom_id, LinearMap.restrictScalars_id, LinearMap.comp_id]

end TypeOneModuleCat

end QuantizedEnvelopingAlgebra

end TauCeti
