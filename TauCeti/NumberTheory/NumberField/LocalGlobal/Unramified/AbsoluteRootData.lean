/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.BaseChange
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.NumberField.LocalGlobal.Unramified.Embedding

/-!
# Inertia acts trivially on the root datum at almost all places

Let `G` be a reductive group over a number field `F`, with an absolute root datum `D`. For a finite
place `v` of `F` and an embedding `φ` over `F` of the algebraic closure of `F` in that of the
completion `F_v`, the absolute Galois group of `F_v` acts on the root datum `D.baseChange φ` of
`G_{F_v}`. This file shows that the inertia subgroup acts trivially if `v` is unramified in a finite
extension of `F` over which the torus of `D` splits. So for all but finitely many `v` it acts
trivially, for every `φ`.

This holds for the action on the characters of the torus, and hence for the action on the based root
datum and its dual, which defines the action on the dual group.

## Main results

* `TauCeti.AbsoluteRootData.torusGaloisAction_baseChange_eq_one_of_mem_inertiaSubgroup`: inertia at
  a place unramified in a splitting field acts trivially.
* `TauCeti.AbsoluteRootData.eventually_inertiaSubgroup_le_ker_torusGaloisAction` and
  `TauCeti.AbsoluteRootData.eventually_inertiaSubgroup_le_ker_galoisAction`: inertia acts trivially
  at almost all places.

## References

* A. Borel, *Automorphic L-functions*, §§8 and 10.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.AbsoluteRootData

universe u

variable {F : Type u} [Field F] [NumberField F] {H : FiniteTypeCommHopfAlgCat.{u, u} F}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)

/-- **Inertia acts trivially at the places unramified in a splitting field.** Let `E` be a finite
extension of `F` over which the torus of `D` splits, and let `v` be a finite place of `F` which is
unramified in `E`. Then the inertia subgroup at `v` acts trivially on the root datum of the torus
of `G_{F_v}`. -/
theorem torusGaloisAction_baseChange_eq_one_of_mem_inertiaSubgroup {E : Type u} [Field E]
    [NumberField E] [Algebra F E]
    (hE : splitTorusCommHopfAlgProperty E (FiniteTypeCommHopfAlgCat.baseChange (K := E)
      (FiniteTypeCommHopfAlgCat.quotient H D.torus)))
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ NumberField.ramifiedSupport F E)
    (φ : AlgebraicClosure F →ₐ[F] AlgebraicClosure (v.adicCompletion F))
    {σ : Field.absoluteGaloisGroup (v.adicCompletion F)}
    (hσ : σ ∈ inertiaSubgroup (v.adicCompletion F)) :
    (D.baseChange φ).torusGaloisAction σ = 1 := by
  rw [torusGaloisAction_baseChange_apply]
  let i : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ : Algebra E (AlgebraicClosure F) := i.toRingHom.toAlgebra
  have : IsScalarTower F E (AlgebraicClosure F) := .of_algebraMap_eq fun a ↦ (i.commutes a).symm
  refine D.torusGaloisAction_eq_one_of_split hE fun a ↦ ?_
  -- The splitting field embeds in an unramified extension of `F_v`, which `σ` fixes.
  obtain ⟨M, hM⟩ :=
    (φ.comp i).exists_finiteUnramifiedSubextension_of_notMem_ramifiedSupport hv
  have h : φ (Field.absoluteGaloisGroup.toAlgEquiv (Field.absoluteGaloisGroup.toAlgEquiv.symm
      (φ.restrictAbsoluteGaloisGroup σ)) (i a)) = φ (i a) := by
    rw [MulEquiv.apply_symm_apply, φ.restrictAbsoluteGaloisGroup_commutes,
      Field.absoluteGaloisGroup.toRingEquiv_apply]
    -- `mem_inertiaSubgroup_iff` states the action of `σ` without `toAlgEquiv`, which is the
    -- identity by definition.
    exact mem_inertiaSubgroup_iff.mp hσ _ (M.le_maximalUnramifiedExtension (hM a))
  -- The structure map of the algebra structure just defined is `i`.
  have hi : algebraMap E (AlgebraicClosure F) a = i a := rfl
  simpa [hi, Field.absoluteGaloisGroup.smul_def] using φ.injective h

/-- **Inertia acts trivially on the characters of the torus at almost all places**, for every
embedding of the algebraic closures. -/
theorem eventually_inertiaSubgroup_le_ker_torusGaloisAction :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ φ : AlgebraicClosure F →ₐ[F] AlgebraicClosure (v.adicCompletion F),
        inertiaSubgroup (v.adicCompletion F) ≤ (D.baseChange φ).torusGaloisAction.ker := by
  have : NumberField D.splittingField := .of_module_finite F D.splittingField
  filter_upwards [(NumberField.ramifiedSupport F
    D.splittingField).finite_toSet.compl_mem_cofinite] with v hv φ σ hσ
  exact D.torusGaloisAction_baseChange_eq_one_of_mem_inertiaSubgroup D.split hv φ hσ

/-- **Inertia acts trivially on the based root datum at almost all places**, for every embedding of
the algebraic closures. -/
theorem eventually_inertiaSubgroup_le_ker_galoisAction :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ φ : AlgebraicClosure F →ₐ[F] AlgebraicClosure (v.adicCompletion F),
        inertiaSubgroup (v.adicCompletion F) ≤ (D.baseChange φ).galoisAction.ker :=
  D.eventually_inertiaSubgroup_le_ker_torusGaloisAction.mono fun _ hv φ ↦
    (hv φ).trans (D.baseChange φ).ker_torusGaloisAction_le_ker_galoisAction

end TauCeti.AbsoluteRootData
