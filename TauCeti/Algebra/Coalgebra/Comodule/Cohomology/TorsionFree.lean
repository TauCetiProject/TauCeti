/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Torsion-free first cohomology of a comodule

Let `M` be a flat comodule over a flat bialgebra `H` over a Dedekind domain `R`. If the first
Hochschild cohomology `H¹(H, M)` is torsion-free, then the cokernel of the first Hochschild
differential `m ↦ coact m - m ⊗ 1` is flat. So the kernel of this differential, which is the module
of invariants, commutes with every change of coefficients.

## Main results

* `TauCeti.Comodule.Cohomology.flat_quotient_range_hochschildDifferential_zero`: the cokernel of the
  first differential is flat.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §4.18.
-/

public section

open scoped TensorProduct

universe u v w

namespace TauCeti.Comodule.Cohomology

variable (R : Type u) [CommRing R] (H : Type v) [Semiring H] [Bialgebra R H]
  (M : Type (max v w)) [AddCommGroup M] [Module R M] [Comodule R H M]

/-- Over a Dedekind domain, if the first Hochschild cohomology of a flat comodule over a flat
bialgebra is torsion-free, then the cokernel of the first Hochschild differential
`m ↦ coact m - m ⊗ 1` is flat. -/
theorem flat_quotient_range_hochschildDifferential_zero [IsDedekindDomain R] [Module.Flat R H]
    [Module.Flat R M] [Module.IsTorsionFree R (cohomology.{u, v, w} R H M 1)] :
    Module.Flat R (hochschildCochains.{u, v, max v w} R H M 1 ⧸
      LinearMap.range (hochschildDifferential.{u, v, max v w} R H M 0)) := by
  suffices Module.IsTorsionFree R (hochschildCochains.{u, v, max v w} R H M 1 ⧸
      LinearMap.range (hochschildDifferential.{u, v, max v w} R H M 0)) from inferInstance
  let K := hochschildComplex.{u, v, max v w} R H M
  have hn : (ComplexShape.up ℕ).next 1 = 2 := by simp
  have hp : (ComplexShape.up ℕ).prev 1 = 0 := by simp
  have hd (n : ℕ) (y : hochschildCochains.{u, v, max v w} R H M n) :
      (K.d n (n + 1)).hom y = hochschildDifferential.{u, v, max v w} R H M n y := by
    rw [hochschildComplex_d]
    -- The terms of the complex are the cochain modules by definition (`hochschildComplex_X`).
    rfl
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun r q hq ↦ or_iff_not_imp_left.mpr fun hr ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨x, hx⟩ := hq
  -- The differential of `y` is killed by `r`, so `y` is a cocycle.
  let S := CategoryTheory.ShortComplex.mk (K.d 0 1) (K.d 1 2) (K.d_comp_d 0 1 2)
  have : Module.IsTorsionFree R S.X₃ :=
    inferInstanceAs (Module.IsTorsionFree R (hochschildCochains.{u, v, max v w} R H M 2))
  have hy := CategoryTheory.ShortComplex.mem_ker_g_of_smul_mem_range_f (S := S) (x := y)
    (r := r) (.of_ne_zero hr) ⟨x, (hd 0 x).trans hx⟩
  let z : LinearMap.ker (K.d 1 2).hom := ⟨y, hy⟩
  -- The class of `y` is killed by `r`, so it is zero and `y` is a coboundary.
  let c := K.moduleCatHomologyClass hn (LinearMap.ker (K.d 1 2).hom).subtype fun z ↦ z.property
  have hz : r • c z = 0 := by
    rw [← map_smul]
    exact (K.moduleCatHomologyClass_eq_zero_iff hn _ _ hp (r • z)).mpr ⟨x, (hd 0 x).trans hx⟩
  obtain ⟨x', hx'⟩ := (K.moduleCatHomologyClass_eq_zero_iff hn _ _ hp z).mp
    ((smul_eq_zero.mp hz).resolve_left hr)
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x', (hd 0 x').symm.trans hx'⟩

end TauCeti.Comodule.Cohomology
