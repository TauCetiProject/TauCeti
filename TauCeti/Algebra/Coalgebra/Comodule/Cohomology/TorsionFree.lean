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
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Torsion-free first cohomology of a comodule

Let `M` be a flat comodule over a flat bialgebra `H` over a commutative ring `R`. If the first
Hochschild cohomology `H¹(H, M)` is torsion-free, then the cokernel of the first Hochschild
differential `m ↦ coact m - m ⊗ 1` is torsion-free. Over a Dedekind domain, a torsion-free module
is flat. For a flat cokernel, the kernel of this differential, which is the module of invariants,
commutes with every change of coefficients.

## Main results

* `TauCeti.Comodule.Cohomology.isTorsionFree_quotient_range_hochschildDifferential_zero`: the
  cokernel of the first differential is torsion-free, over any commutative ring.
* `TauCeti.Comodule.flat_quotient_range_coactSubTmulOne`: over a Dedekind domain, the cokernel of
  `m ↦ coact m - m ⊗ 1` is flat.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §4.18.
-/

public section

open scoped TensorProduct

universe u v w

namespace TauCeti.Comodule.Cohomology

variable (R : Type u) [CommRing R] (H : Type v) [Semiring H] [Bialgebra R H]
  (M : Type (max v w)) [AddCommGroup M] [Module R M] [Comodule R H M]

/-- If the first Hochschild cohomology of a flat comodule over a flat bialgebra is torsion-free,
then the cokernel of the first Hochschild differential `m ↦ coact m - m ⊗ 1` is torsion-free. The
ring `R` is an arbitrary commutative ring. -/
theorem isTorsionFree_quotient_range_hochschildDifferential_zero [Module.Flat R H]
    [Module.Flat R M] [Module.IsTorsionFree R (cohomology.{u, v, w} R H M 1)] :
    Module.IsTorsionFree R (hochschildCochains.{u, v, max v w} R H M 1 ⧸
      LinearMap.range (hochschildDifferential.{u, v, max v w} R H M 0)) := by
  let K := hochschildComplex.{u, v, max v w} R H M
  have hn : (ComplexShape.up ℕ).next 1 = 2 := by simp
  have hp : (ComplexShape.up ℕ).prev 1 = 0 := by simp
  have hd (n : ℕ) (y : hochschildCochains.{u, v, max v w} R H M n) :
      (K.d n (n + 1)).hom y = hochschildDifferential.{u, v, max v w} R H M n y := by
    rw [hochschildComplex_d]
    -- The terms of the complex are the cochain modules by definition (`hochschildComplex_X`).
    rfl
  refine Submodule.isTorsionFree_quotient_iff.mpr fun r y hr hq ↦ ?_
  obtain ⟨x, hx⟩ := hq
  -- The differential of `y` is killed by `r`, so `y` is a cocycle.
  let S := K.sc' 0 1 2
  -- `S.X₃` is the term of degree 2 of the complex (`ShortComplex.sc'`), which is the module of
  -- cochains of degree 2 (`hochschildComplex_X`).
  have : Module.IsTorsionFree R S.X₃ :=
    inferInstanceAs (Module.IsTorsionFree R (hochschildCochains.{u, v, max v w} R H M 2))
  have hy := CategoryTheory.ShortComplex.mem_ker_g_of_smul_mem_range_f (S := S) (x := y)
    (r := r) hr ⟨x, (hd 0 x).trans hx⟩
  let z : LinearMap.ker (K.d 1 2).hom := ⟨y, hy⟩
  -- The class of `y` is killed by `r`, so it is zero and `y` is a coboundary.
  let c := K.moduleCatKerHomologyClass hn
  have hz : r • c z = 0 := by
    rw [← map_smul]
    exact (K.exact_inclusion_moduleCatKerHomologyClass hn hp (r • z)).mpr
      ⟨⟨r • y, x, (hd 0 x).trans hx⟩, rfl⟩
  have : Module.IsTorsionFree R (K.homology 1) :=
    inferInstanceAs (Module.IsTorsionFree R (cohomology.{u, v, w} R H M 1))
  obtain ⟨w, hw⟩ := (K.exact_inclusion_moduleCatKerHomologyClass hn hp z).mp
    (hr.smul_eq_zero_iff_right.mp hz)
  obtain ⟨x', hx'⟩ := w.property
  exact ⟨x', (hd 0 x').symm.trans (hx'.trans (congrArg Subtype.val hw))⟩

end TauCeti.Comodule.Cohomology

namespace TauCeti.Comodule

/-- Let `M` be a flat comodule over a flat bialgebra `H` over a Dedekind domain. If `H¹(H, M)` is
torsion-free, then the cokernel of `m ↦ coact m - m ⊗ 1` is flat. For a comodule algebra, this
instance is an argument of
`TauCeti.ComoduleAlgebra.coinvariantsScalarExtensionEquivOfFlatCokernel`. -/
instance flat_quotient_range_coactSubTmulOne (R : Type u) (H : Type v) (M : Type (max v w))
    [CommRing R] [IsDedekindDomain R] [Semiring H] [Bialgebra R H] [AddCommGroup M] [Module R M]
    [Comodule R H M] [Module.Flat R H] [Module.Flat R M]
    [Module.IsTorsionFree R (Cohomology.cohomology.{u, v, w} R H M 1)] :
    Module.Flat R ((M ⊗[R] H) ⧸ LinearMap.range (coactSubTmulOne R H M)) := by
  rw [← hochschildDifferential_zero_eq_coactSubTmulOne.{u, v, max v w} R H M]
  have := Cohomology.isTorsionFree_quotient_range_hochschildDifferential_zero.{u, v, w} R H M
  -- The module `hochschildCochains R H M 1` is `M ⊗[R] H` by definition.
  exact inferInstanceAs (Module.Flat R (hochschildCochains.{u, v, max v w} R H M 1 ⧸
    LinearMap.range (hochschildDifferential.{u, v, max v w} R H M 0)))

end TauCeti.Comodule
