/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
import TauCeti.Algebra.Homology.Linear

/-!
# Singular homology and the mod-`m` coefficient sequence

The first map of the coefficient sequence `0 ⟶ ℤ ⟶ ℤ ⟶ ℤ/m ⟶ 0`
(`TauCeti.zmodCoefficientSequence`) is multiplication by `m`, so it induces multiplication by `m`
on integral singular homology `Hₙ(X; ℤ)`
(`TopCat.singularHomologyFunctor_map_zmodCoefficientSequence_f_app`). This identifies the maps
`Hₙ(X; ℤ) ⟶ Hₙ(X; ℤ)` in the coefficient long exact sequence of
`TauCeti.AlgebraicTopology.Singular.Coefficients.Bockstein`; for `m = 2` see
`TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo`.

In the same way, coefficients killed by `m`, such as `ℤ/m`, give singular homology killed by `m`
(`TopCat.zsmul_eq_zero_singularHomology_of_forall_zsmul_eq_zero`): multiplication by `m` on the
coefficients, which is zero, induces multiplication by `m` on homology.
-/

public section

open CategoryTheory AlgebraicTopology

universe u

namespace TopCat

/-- The coefficient map `ℤ ⟶ ℤ` of the mod-`m` coefficient sequence induces multiplication by `m`
on integral singular homology. -/
theorem singularHomologyFunctor_map_zmodCoefficientSequence_f_app (X : TopCat.{u}) (m n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).map
        (TauCeti.zmodCoefficientSequence.{u} m).f).app X).hom =
      LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) m := by
  -- Mathlib's `singularHomologyFunctor` is by definition singular chains followed by homology, and
  -- the first coefficient map is multiplication by `m` (`TauCeti.zmodCoefficientSequence_f`)
  change (HomologicalComplex.homologyMap (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).map
    ((m : ℤ) • 𝟙 (ModuleCat.of ℤ (ULift.{u} ℤ)))).app X) n).hom =
      LinearMap.lsmul ℤ ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X).homology n) m
  ext x
  simp [HomologicalComplex.homologyMap_smul, Nat.cast_smul_eq_nsmul, NatTrans.app_nsmul]

/-- **Coefficients killed by `m` give homology killed by `m`.** If `m • a = 0` for every element `a`
of the abelian group `M`, for instance `M = ℤ/m`, then `m • x = 0` for every class `x` of the
singular homology `Hₙ(X; M)`. -/
theorem zsmul_eq_zero_singularHomology_of_forall_zsmul_eq_zero {M : Type u} [AddCommGroup M]
    {m : ℤ} (hM : ∀ a : M, m • a = 0) (X : TopCat.{u}) (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ M)).obj X) :
    m • x = 0 := by
  have h : m • 𝟙 (ModuleCat.of ℤ M) = 0 := by
    ext a
    exact hM a
  -- Mathlib's `singularHomologyFunctor` is by definition singular chains followed by homology
  suffices hy : ∀ y : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ M)).obj X).homology n, m • y = 0 from hy x
  intro y
  -- singular chains are additive in the coefficients, so `m` acts on homology through `m • 𝟙 M`
  have key : m • 𝟙 ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ M)).obj X).homology n) = 0 := by
    rw [← HomologicalComplex.homologyMap_id, ← HomologicalComplex.homologyMap_smul,
      ← NatTrans.id_app, ← NatTrans.app_zsmul, ← CategoryTheory.Functor.map_id,
      ← Functor.map_zsmul, h, Functor.map_zero, NatTrans.app_zero,
      HomologicalComplex.homologyMap_zero]
  simpa using congrArg (fun f ↦ f.hom y) key

end TopCat
