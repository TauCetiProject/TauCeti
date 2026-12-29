/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.OrthogonalDecomposition.Ext
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Coset

/-!
# The decomposition of `Rep_q(G)` by the cosets of the root lattice

Let `k` be a field and `q ∈ kˣ`, and let `Rep_q(G)` be the category of finite-dimensional type-1
modules over the specialized integral form of a Cartan datum with weight lattice `X`. Let `f` be a
homomorphism from `X` to an abelian group `T` that vanishes on the simple roots. Then `Rep_q(G)` is
the direct sum of its full subcategories of modules with weights in the fibres of `f`: there are no
nonzero morphisms between modules in different subcategories, and every module is a finite direct
sum of modules in them. Hence the `Ext` groups between modules in different subcategories vanish.

If `f` is the projection `D.rootCoset` of `X` onto its quotient by the root lattice, this is the
decomposition of `Rep_q(G)` by the cosets of the root lattice.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.isOrthogonalDecomposition_hasWeightsIn`: the
  decomposition of `Rep_q(G)` for a homomorphism `f` that vanishes on the simple roots.
* `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.ext_eq_zero_of_hasWeightsIn` and
  `TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat.ext_eq_zero_of_rootCoset_ne`: the vanishing
  of `Ext` between modules with weights in different fibres of such an `f`, and in different cosets
  of the root lattice.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open CategoryTheory LaurentPolynomial Abelian

namespace TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat

universe u v w x e

variable {ι : Type v} {X Y : Type w} {T : Type x} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup T] [DecidableEq ι] [DecidableEq X] {D : CartanDatum ι X Y} {k : Type u} [Field k]
  [Algebra ℤ[T;T⁻¹] k]

/-- **`Rep_q(G)` is the direct sum of its full subcategories of modules with weights in the fibres
of `f`**, for a homomorphism `f` from the weight lattice to an abelian group that vanishes on the
simple roots. -/
theorem isOrthogonalDecomposition_hasWeightsIn {f : X →+ T} (hf : ∀ i, f (D.root i) = 0) :
    IsOrthogonalDecomposition fun t : T =>
      (HasWeightsIn (f ⁻¹' {t}) : ObjectProperty (TypeOneModuleCat D k)).ι where
  full _ := inferInstance
  faithful _ := inferInstance
  hom_eq_zero {_ _} hst {M N} g :=
    M.property.hom_eq_zero N.property ((Set.disjoint_singleton.mpr hst).preimage f) g
  exists_sum_eq_id M := by
    classical
    let U := IntegralFormBaseChange D k
    let P := toralDegreeSubmodule k M.obj f hf
    let _ : DirectSum.Decomposition P :=
      (M.property.isInternal_toralDegreeSubmodule hf).chooseDecomposition
    have hfin (t : T) : Module.Finite k (P t) :=
      inferInstanceAs (Module.Finite k ((P t).restrictScalars k))
    -- Only finitely many of the submodules `P t` are nonzero.
    have : IsNoetherian U M.obj := isNoetherian_of_tower k inferInstance
    have hS : {t | P t ≠ ⊥}.Finite :=
      WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_toralDegreeSubmodule hf)
    let N (t : T) : TypeOneModuleCat D k :=
      ⟨FiniteHopfModuleCat.of (P t), M.property.submodule (P t)⟩
    have hN (t : T) : HasWeightsIn (f ⁻¹' {t}) (N t) := hasWeightsIn_iff.mpr fun μ hμ =>
      by_contra fun h => hμ (toralWeightSpace_toralDegreeSubmodule_eq_bot hf h)
    -- The inclusions `i t` of the submodules `P t` and the projections `p t` onto them.
    let i (t : T) : N t ⟶ M := ObjectProperty.homMk (ObjectProperty.homMk (HopfModuleCat.ofHom
      (P t).subtype))
    let p (t : T) : M ⟶ N t := ObjectProperty.homMk (ObjectProperty.homMk (HopfModuleCat.ofHom
      (DirectSum.component U T (fun t => P t) t ∘ₗ
        (DirectSum.decomposeLinearEquiv P).toLinearMap)))
    -- By definition, `i t` and `p t` are these linear maps on elements.
    have hi (t : T) (m : P t) : (i t).hom.hom.hom m = (m : M.obj) := rfl
    have hp (t : T) (m : M.obj) : (p t).hom.hom.hom m = DirectSum.decompose P m t := rfl
    refine ⟨fun t => ⟨N t, hN t⟩, i, p, hS.toFinset, fun t => ?_, ?_⟩
    · refine ObjectProperty.hom_ext _ (FiniteHopfModuleCat.hom_ext (LinearMap.ext fun m => ?_))
      rw [ObjectProperty.FullSubcategory.comp_hom, FiniteHopfModuleCat.hom_hom_comp,
        LinearMap.comp_apply, hi, hp]
      exact Subtype.ext (DirectSum.decompose_of_mem_same P m.property)
    · refine ((FiniteHopfModuleCat.isTypeOne D k).ι ⋙
        FiniteHopfModuleCat.toHopfModuleCat k _).map_injective
          (HopfModuleCat.hom_ext (LinearMap.ext fun m => ?_))
      rw [Functor.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
      simp only [Functor.comp_map, ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.FullSubcategory.id_hom, FiniteHopfModuleCat.hom_hom_id,
        FiniteHopfModuleCat.hom_hom_comp, LinearMap.comp_apply, LinearMap.id_apply, hi, hp]
      refine (Finset.sum_subset (fun t ht => hS.mem_toFinset.mpr fun h => ?_)
        fun t _ ht => ?_).symm.trans (DirectSum.sum_support_decompose P m)
      · exact DFinsupp.mem_support_iff.mp ht
          (Subtype.ext ((Submodule.eq_bot_iff _).mp h _ (DirectSum.decompose P m t).property))
      · rw [DFinsupp.notMem_support_iff.mp ht, Submodule.coe_zero]

/-- **The `Ext` groups between type-1 modules with weights in different fibres of `f` vanish**, for
a homomorphism `f` from the weight lattice to an abelian group that vanishes on the simple roots. -/
theorem ext_eq_zero_of_hasWeightsIn [HasExt.{e} (TypeOneModuleCat D k)] {f : X →+ T}
    (hf : ∀ i, f (D.root i) = 0) {s t : T} (hst : s ≠ t) {M N : TypeOneModuleCat D k}
    (hM : HasWeightsIn (f ⁻¹' {s}) M) (hN : HasWeightsIn (f ⁻¹' {t}) N) {n : ℕ} (a : Ext M N n) :
    a = 0 :=
  (isOrthogonalDecomposition_hasWeightsIn hf).ext_eq_zero hst (X := ⟨M, hM⟩) (Y := ⟨N, hN⟩) a

/-- **The `Ext` groups between type-1 modules with weights in different cosets of the root lattice
vanish.** -/
theorem ext_eq_zero_of_rootCoset_ne [HasExt.{e} (TypeOneModuleCat D k)]
    {c c' : X ⧸ Submodule.span ℤ (Set.range D.root)} (hc : c ≠ c') {M N : TypeOneModuleCat D k}
    (hM : HasWeightsIn (D.rootCoset ⁻¹' {c}) M) (hN : HasWeightsIn (D.rootCoset ⁻¹' {c'}) N)
    {n : ℕ} (a : Ext M N n) : a = 0 :=
  ext_eq_zero_of_hasWeightsIn D.rootCoset_root hc hM hN a

end TauCeti.QuantizedEnvelopingAlgebra.TypeOneModuleCat
