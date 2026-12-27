/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import TauCeti.Algebra.Category.FiniteIsocrystal.Dual
public import TauCeti.Algebra.Category.PhiNLatticeModule.Monoidal
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.Dual.Lattice

/-!
# The dual of a `(φ, N)`-module with a lattice

Let `M` be a `(φ, N)`-module with a lattice over `(L, σ)`, with lattice `Λ ⊆ B ⊗[L] M`, where `B`
is a field and the fraction field of `A`. Its dual is the dual finite isocrystal
`M^∨ = Dual L M`, with Frobenius `ℓ ↦ σ ∘ ℓ ∘ φ⁻¹`, with the monodromy `-N^∨ : ℓ ↦ -(ℓ ∘ N)`,
which again satisfies `N φ = c φ N`, and with the dual lattice

`Λ^∨ = {y ∈ B ⊗[L] M^∨ | ⟨y, x⟩ ∈ A for all x ∈ Λ}`,

where `⟨-, -⟩ : (B ⊗[L] M^∨) × (B ⊗[L] M) → B` is the scalar extension of evaluation. Under the
isomorphism `B ⊗[L] M^∨ ≃ Dual B (B ⊗[L] M)` this is the integral dual `Submodule.dualLattice`
of `Λ`, so it is a free full lattice, and the pairing identifies it with the `A`-linear dual of
`Λ`.

The evaluation `M^∨ ⊗ M → 𝟙`, `ℓ ⊗ x ↦ ℓ x`, and the coevaluation `𝟙 → M ⊗ M^∨`,
`1 ↦ ∑ eᵢ ⊗ eᵢ^∨`, are morphisms: they intertwine the Frobenii, as for finite isocrystals, and the
monodromies, because the monodromy of the dual is minus the transpose. The evaluation carries
`Λ^∨ Λ` into `A (1 ⊗ 1)` by the definition of `Λ^∨`, and the scalar extension of the coevaluation
sends `1 ⊗ 1` to `∑ fᵢ fᵢ^∨` for an `A`-basis `fᵢ` of `Λ` with dual basis `fᵢ^∨` of `Λ^∨`, which
lies in `Λ Λ^∨`. Hence `M^∨` is a right dual of `M`, and since the category is symmetric
monoidal, `(φ, N)`-modules with a lattice form a rigid category.

For Colmez and Nizioł's filtered `(φ, N)`-modules over `C`, with `A = B_dR⁺` and `B = B_dR`, this
is the dual `(M, Λ)^∨` with the `B_dR⁺`-dual lattice. On the unit isocrystal with the lattice
`A (u ⊗ 1)`, the dual lattice is `A (u⁻¹ ⊗ id)`: for `u = tᵐ` the dual of the lattice `tᵐ B_dR⁺`
is `t⁻ᵐ B_dR⁺`.

## Main definitions

* `TauCeti.PhiNLatticeModule.dual`: the dual `(φ, N)`-module with a lattice.
* `TauCeti.PhiNLatticeModule.latticeDualEquiv`: the lattice of the dual is the `A`-linear dual
  of the lattice.
* The `ExactPairing M (dual M)` instance, whose evaluation and coevaluation are Mathlib's
  `contractLeft` and `coevaluation`, and the `RigidCategory` instance.

## Main results

* `TauCeti.PhiNLatticeModule.mem_lattice_dual_iff`: `y` lies in the dual lattice exactly when
  `⟨y, x⟩ ∈ A` for every `x` in the lattice.
* `TauCeti.PhiNLatticeModule.algebraMap_latticeDualEquiv_apply`: the `A`-linear functional on
  `Λ` attached to `y ∈ Λ^∨` is `x ↦ ⟨y, x⟩`.
* `TauCeti.PhiNLatticeModule.hom_exactPairing_evaluation`,
  `TauCeti.PhiNLatticeModule.hom_exactPairing_coevaluation` and
  `TauCeti.PhiNLatticeModule.rightDual_eq_dual`: the underlying linear maps of `ε_` and `η_` are
  `contractLeft` and `coevaluation`, and `Mᘁ = dual M`.
* `TauCeti.PhiNLatticeModule.lattice_dual_trivialLine`: the dual of the lattice `A (u ⊗ 1)` on
  the unit isocrystal is `A (u⁻¹ ⊗ id)`.

## Implementation notes

The `ExactPairing` and rigid structure follow `TauCeti.FiniteIsocrystal.exactPairing` and
Mathlib's `FGModuleCat.exactPairing`: the evaluation and coevaluation are Mathlib's
`contractLeft` and `coevaluation`. Only the compatibility with the monodromies and the lattices
is proved here; the triangle identities are transferred from
`TauCeti.FiniteIsocrystal.exactPairing` along the faithful monoidal forgetful functor
`TauCeti.PhiNLatticeModule.forgetToFiniteIsocrystal` by Mathlib's `ExactPairing.ofFaithful`.

## References

* P. Colmez and W. Nizioł, *On the cohomology of p-adic analytic spaces, II: The
  `C_st`-conjecture*, Duke Math. J. 174 (2025), §5.3.1.
* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §10.1.
-/

public section

open CategoryTheory Module TensorProduct Submodule
open TensorProduct.AlgebraTensorModule (distribBaseChange tmulBaseChange)
open TauCeti.Module.Dual (baseChangeEvaluation baseChangeEvaluationEquiv
  baseChangeEvaluationEquiv_apply)
open scoped MonoidalCategory

universe u v w

namespace TauCeti

namespace PhiNLatticeModule

variable {E : Type*} [CommRing E] {L : Type u} [Field L] [Algebra E L] {σ : L ≃ₐ[E] L} {c : L}
  {A : Type v} {B : Type w} [CommRing A]

/-! ### The dual object -/

section CommRing

variable [CommRing B] [Algebra A B] [Algebra L B]

/-- The monodromy `-N^∨ : ℓ ↦ -(ℓ ∘ N)` of the dual satisfies `N φ = c φ N` for the dual
Frobenius `ℓ ↦ σ ∘ ℓ ∘ φ⁻¹`. -/
theorem neg_dualMap_monodromy_dualFrobenius (M : PhiNLatticeModule.{u} σ c A B)
    (ℓ : Module.Dual L M) :
    (-M.monodromy.dualMap) (M.dualFrobenius ℓ) =
      c • M.dualFrobenius ((-M.monodromy.dualMap) ℓ) := by
  ext y
  obtain ⟨x, rfl⟩ := M.frobenius_surjective y
  simp [monodromy_frobenius]

end CommRing

variable [Field B] [Algebra A B] [Algebra L B] [IsFractionRing A B]

/-- The dual of a `(φ, N)`-module with a lattice: the dual finite isocrystal `Dual L M`, with the
monodromy `-N^∨ : ℓ ↦ -(ℓ ∘ N)` and the dual lattice, the vectors `y` of `B ⊗[L] Dual L M` with
`⟨y, x⟩ ∈ A` for every `x` in the lattice of `M` (`TauCeti.PhiNLatticeModule.mem_lattice_dual_iff`).
The dual lattice is the image of the integral dual `Submodule.dualLattice` of the lattice of `M`
under the isomorphism `Dual B (B ⊗[L] M) ≃ B ⊗[L] Dual L M`. -/
noncomputable abbrev dual (M : PhiNLatticeModule.{u} σ c A B) : PhiNLatticeModule.{u} σ c A B :=
  haveI : IsDomain A := IsDomain.of_faithfulSMul A B
  haveI := Module.Free.of_equiv (Submodule.equivMapOfInjective
    ((baseChangeEvaluationEquiv (R := L) (A := B) (M := M)).symm.toLinearMap.restrictScalars A)
    (baseChangeEvaluationEquiv (R := L) (A := B) (M := M)).symm.injective
    (M.lattice.dualLattice B))
  of σ c (Module.Dual L M) M.dualFrobenius M.dualFrobenius_bijective (-M.monodromy.dualMap)
    M.neg_dualMap_monodromy_dualFrobenius
    ((M.lattice.dualLattice B).map
      ((baseChangeEvaluationEquiv (R := L) (A := B) (M := M)).symm.toLinearMap.restrictScalars A))

variable (M : PhiNLatticeModule.{u} σ c A B)

/-- The finite isocrystal underlying the dual is the dual finite isocrystal. -/
@[simp]
theorem toFiniteIsocrystal_dual : (dual M).toFiniteIsocrystal = M.toFiniteIsocrystal.dual :=
  (rfl)

/-- The Frobenius of the dual is `ℓ ↦ σ ∘ ℓ ∘ φ⁻¹`. -/
@[simp]
theorem dual_frobenius : (dual M).frobenius = M.dualFrobenius := (rfl)

/-- The monodromy of the dual is minus the transpose of the monodromy. -/
theorem dual_monodromy : (dual M).monodromy = -M.monodromy.dualMap := (rfl)

/-- The monodromy of the dual sends `ℓ` to `-(ℓ ∘ N)`. -/
@[simp]
theorem dual_monodromy_apply_apply (ℓ : Module.Dual L M) (x : M) :
    (dual M).monodromy ℓ x = -ℓ (M.monodromy x) := (rfl)

/-- The lattice of the dual is the integral dual of the lattice, transported along
`Dual B (B ⊗[L] M) ≃ B ⊗[L] Dual L M`. -/
theorem lattice_dual : (dual M).lattice = (M.lattice.dualLattice B).map
    ((baseChangeEvaluationEquiv (R := L) (A := B) (M := M)).symm.toLinearMap.restrictScalars A) :=
  (rfl)

/-- **The dual lattice.** A vector `y` of `B ⊗[L] Dual L M` lies in the lattice of the dual
exactly when its scalar-extended pairing with every vector of the lattice of `M` lies in `A`. -/
theorem mem_lattice_dual_iff (y : B ⊗[L] Module.Dual L M) :
    y ∈ (dual M).lattice ↔ ∀ x ∈ M.lattice, baseChangeEvaluation y x ∈ (1 : Submodule A B) := by
  rw [lattice_dual, ← mem_dualLattice]
  refine ⟨fun ⟨φ, hφ, hy⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · rw [← hy]
    simpa [← baseChangeEvaluationEquiv_apply] using hφ
  · simp [← baseChangeEvaluationEquiv_apply]

/-- The integral dual of the lattice is carried onto the lattice of the dual by
`Dual B (B ⊗[L] M) ≃ B ⊗[L] Dual L M`. -/
private noncomputable def dualLatticeEquiv : M.lattice.dualLattice B ≃ₗ[A] (dual M).lattice :=
  Submodule.equivMapOfInjective
    ((baseChangeEvaluationEquiv (R := L) (A := B) (M := M)).symm.toLinearMap.restrictScalars A)
    (baseChangeEvaluationEquiv (R := L) (A := B) (M := M)).symm.injective _

/-- `dualLatticeEquiv` is `Submodule.equivMapOfInjective`, stated at the subtype
`(dual M).lattice`, where the general lemma does not rewrite. -/
private theorem coe_dualLatticeEquiv_apply (φ : M.lattice.dualLattice B) :
    (dualLatticeEquiv M φ : B ⊗[L] Module.Dual L M) =
      (baseChangeEvaluationEquiv (R := L) (A := B) (M := M)).symm φ :=
  Submodule.coe_equivMapOfInjective_apply ..

/-- The lattice of the dual is the `A`-linear dual of the lattice: `y` is sent to the functional
`x ↦ ⟨y, x⟩` (`TauCeti.PhiNLatticeModule.algebraMap_latticeDualEquiv_apply`). -/
noncomputable def latticeDualEquiv : (dual M).lattice ≃ₗ[A] Module.Dual A M.lattice :=
  (dualLatticeEquiv M).symm.trans (M.lattice.dualLatticePairing B).toPerfPair

/-- The functional attached to a vector `y` of the dual lattice is the pairing `x ↦ ⟨y, x⟩`. -/
@[simp]
theorem algebraMap_latticeDualEquiv_apply (y : (dual M).lattice) (x : M.lattice) :
    algebraMap A B (latticeDualEquiv M y x) =
      baseChangeEvaluation (y : B ⊗[L] Module.Dual L M) x := by
  obtain ⟨φ, rfl⟩ := (dualLatticeEquiv M).surjective y
  rw [latticeDualEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearMap.toPerfPair_apply, algebraMap_dualLatticePairing, coe_dualLatticeEquiv_apply,
    ← baseChangeEvaluationEquiv_apply]
  simp

/-! ### Evaluation and coevaluation -/

/-- The scalar extension of the evaluation `ℓ ⊗ x ↦ ℓ x` carries the lattice of `M^∨ ⊗ M` into
the unit lattice `A (1 ⊗ 1)`. -/
theorem baseChange_contractLeft_mem_lattice_tensorUnit {z : B ⊗[L] (Module.Dual L M ⊗[L] M)}
    (hz : z ∈ (dual M ⊗ M).lattice) :
    (contractLeft L M).baseChange B z ∈ (𝟙_ (PhiNLatticeModule.{u} σ c A B)).lattice := by
  rw [lattice_tensorObj_eq_map₂] at hz
  refine mem_comap.1 ((map₂_le (r := comap
    (((contractLeft L M).baseChange B).restrictScalars A) _)).2 (fun y hy x hx => ?_) hz)
  obtain ⟨a, ha⟩ := mem_one.mp ((mem_lattice_dual_iff M y).1 hy x hx)
  rw [mem_comap, lattice_tensorUnit, mem_span_singleton]
  refine ⟨a, ?_⟩
  simp only [LinearMap.restrictScalars₁₂_apply_apply, LinearMap.restrictScalars_apply,
    TauCeti.Module.Dual.baseChange_contractLeft_tmulBaseChange, ← ha, smul_tmul',
    Algebra.smul_def, mul_one]

/-- The scalar extension of the coevaluation sends `1 ⊗ 1` into the lattice of `M ⊗ M^∨`: for an
`A`-basis `fᵢ` of the lattice of `M`, it is `∑ fᵢ fᵢ^∨`, with `fᵢ^∨` the dual basis. -/
theorem one_tmul_coevaluation_mem_lattice_tensorObj :
    (1 : B) ⊗ₜ[L] coevaluation L M 1 ∈ (M ⊗ dual M).lattice := by
  classical
  have : IsDomain A := IsDomain.of_faithfulSMul A B
  let b := Module.Free.chooseBasis A M.lattice
  let f := b.extendOfIsFullLattice B
  rw [coevaluation_apply_one_eq_coevaluationTensor,
    ← TauCeti.Module.Dual.distribBaseChange_symm_lTensor_coevaluationTensor (A := B),
    f.coevaluationTensor_eq_sum, map_sum, map_sum]
  refine sum_mem fun i _ => ?_
  rw [LinearMap.lTensor_tmul]
  refine distribBaseChange_symm_tmul_mem_lattice_tensorObj ?_ ?_
  · rw [Module.Basis.extendOfIsFullLattice_apply]
    exact (b i).property
  · refine mem_map_of_mem ?_
    rw [← Module.Basis.coe_dualBasis, ← Module.Basis.dualLatticeOfIsFullLattice_apply (K := B) b i]
    exact (b.dualLatticeOfIsFullLattice B i).property

/-- The dual `M^∨` is a right dual of `M`: the evaluation `M^∨ ⊗ M ⟶ 𝟙`, `ℓ ⊗ x ↦ ℓ x`, and the
coevaluation `𝟙 ⟶ M ⊗ M^∨`, `1 ↦ ∑ eᵢ ⊗ eᵢ^∨`, are morphisms. The triangle identities are
transferred from `TauCeti.FiniteIsocrystal.exactPairing` along the faithful monoidal functor
`TauCeti.PhiNLatticeModule.forgetToFiniteIsocrystal`. -/
noncomputable instance exactPairing : ExactPairing M (dual M) :=
  letI : ExactPairing (forgetToFiniteIsocrystal.obj M) (forgetToFiniteIsocrystal.obj (dual M)) :=
    FiniteIsocrystal.exactPairing M.toFiniteIsocrystal
  .ofFaithful forgetToFiniteIsocrystal
    (ofHom (contractLeft L M)
      (ε_ M.toFiniteIsocrystal M.toFiniteIsocrystal.dual).hom_frobenius
      (fun t => by
        induction t using TensorProduct.inductionOn with
        | tmul ℓ x =>
          rw [tensorObj_monodromy_tmul, map_add]
          -- Restate the goal with `ℓ` typed as a functional on `M`, so that `contractLeft_apply`
          -- applies.
          have (ℓ : Module.Dual L M) : contractLeft L M ((-M.monodromy.dualMap) ℓ ⊗ₜ[L] x) +
              contractLeft L M (ℓ ⊗ₜ[L] M.monodromy x) = 0 := by simp
          exact this ℓ
        | add t t' ht ht' => simp_all)
      (fun _ hz => baseChange_contractLeft_mem_lattice_tensorUnit M hz))
    (ofHom (coevaluation L M)
      (η_ M.toFiniteIsocrystal M.toFiniteIsocrystal.dual).hom_frobenius
      (fun a => by
        have h := congr($(LinearMap.rTensor_comp_coevaluation M.monodromy) a)
        simp only [LinearMap.comp_apply] at h
        simp [tensorObj_monodromy, LinearMap.lTensor_neg, h])
      (fun x hx => by
        rw [lattice_tensorUnit] at hx
        obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
        rw [LinearMap.map_smul_of_tower, LinearMap.baseChange_tmul]
        exact smul_mem _ a (one_tmul_coevaluation_mem_lattice_tensorObj M)))
    -- The comparison maps of `forgetToFiniteIsocrystal` are identities, so both side conditions
    -- reduce to the (co)evaluation of the underlying finite isocrystal.
    (by
      ext1
      simp only [forgetToFiniteIsocrystal_δ, forgetToFiniteIsocrystal_ε]
      exact FiniteIsocrystal.hom_exactPairing_evaluation _)
    (by
      ext1
      simp only [forgetToFiniteIsocrystal_η, forgetToFiniteIsocrystal_μ]
      exact FiniteIsocrystal.hom_exactPairing_coevaluation _)

/-- The underlying linear map of the evaluation `ε_ M M^∨` is `ℓ ⊗ x ↦ ℓ x`. -/
@[simp]
theorem hom_exactPairing_evaluation : (ε_ M (dual M)).hom = contractLeft L M := (rfl)

/-- The underlying linear map of the coevaluation `η_ M M^∨` is `1 ↦ ∑ eᵢ ⊗ eᵢ^∨`. -/
@[simp]
theorem hom_exactPairing_coevaluation : (η_ M (dual M)).hom = coevaluation L M := (rfl)

noncomputable instance : HasRightDual M := ⟨dual M⟩

/-- The right dual `Mᘁ` of a `(φ, N)`-module with a lattice is its dual `M^∨`. -/
@[simp]
theorem rightDual_eq_dual : Mᘁ = dual M := (rfl)

noncomputable instance : RightRigidCategory (PhiNLatticeModule.{u} σ c A B) where

/-- `(φ, N)`-modules with a lattice form a rigid category: since the category is symmetric
monoidal, the right dual `M^∨` is also a left dual. -/
noncomputable instance : RigidCategory (PhiNLatticeModule.{u} σ c A B) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-! ### The dual of a rank-one lattice -/

/-- On the unit isocrystal, the dual of the lattice `A (u ⊗ 1)` is `A (u⁻¹ ⊗ id)`. For
`A = B_dR⁺`, `B = B_dR` and `u = tᵐ`, the dual of the lattice `tᵐ B_dR⁺` is `t⁻ᵐ B_dR⁺`. -/
theorem lattice_dual_trivialLine (u : Bˣ) :
    (dual (trivialLine σ c A u)).lattice =
      span A {((u⁻¹ : Bˣ) : B) ⊗ₜ[L] (LinearMap.id : Module.Dual L L)} := by
  -- Every vector `y` of `B ⊗[L] Dual L L` is `⟨y, 1 ⊗ 1⟩ ⊗ id`.
  have hy (y : B ⊗[L] Module.Dual L L) :
      baseChangeEvaluation y ((1 : B) ⊗ₜ[L] (1 : L)) ⊗ₜ[L] LinearMap.id = y := by
    induction y using TensorProduct.inductionOn with
    | tmul b ℓ =>
      have hℓ : ℓ 1 • LinearMap.id = ℓ := by ext; simp
      simp [TauCeti.Module.Dual.baseChangeEvaluation_tmul, mul_comm b, ← Algebra.smul_def,
        smul_tmul, hℓ]
    | add y y' hy hy' => rw [map_add, LinearMap.add_apply, add_tmul, hy, hy']
  ext y
  rw [mem_lattice_dual_iff, lattice_trivialLine, mem_span_singleton]
  have hu : ((u : B) ⊗ₜ[L] (1 : L) : B ⊗[L] L) = (u : B) • ((1 : B) ⊗ₜ[L] (1 : L)) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := mem_one.mp (h _ (subset_span rfl))
    refine ⟨a, ?_⟩
    rw [hu, map_smul, smul_eq_mul] at ha
    conv_rhs => rw [← hy y]
    simp [smul_tmul', Algebra.smul_def, ha, mul_right_comm (u : B), u.ne_zero]
  · rintro ⟨a, rfl⟩ x hx
    obtain ⟨b, rfl⟩ := mem_span_singleton.mp hx
    refine mem_one.mpr ⟨b * a, ?_⟩
    simp [Algebra.smul_def, mul_comm]

end PhiNLatticeModule

end TauCeti
