/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import TauCeti.Algebra.Homology.ModuleCat.BaseChange.Canonical

import TauCeti.Algebra.Homology.ModuleCat.Exact
import TauCeti.Algebra.Homology.ModuleCat.FlatCycles
import TauCeti.RingTheory.Flat.Extensions

/-!
# Homology of a complex of modules whose next cokernel is flat

Let `R` be a commutative ring, with no reducedness or Noetherian hypothesis, and `K` a complex of
`R`-modules. Fix a degree `i` with previous degree `i'` and next degree `j`, and suppose that
`K.X j` and the cokernel `K.X j ⧸ range d` of the differential `d : K.X i → K.X j` are flat. Then:

* the base-change comparison from `S ⊗_R H_i(K)` to `H_i(S ⊗_R K)` is bijective for every
  `R`-algebra `S` (`HomologicalComplex.homologyBaseChange_bijective_of_flat_quotient`);
* if moreover `K.X i` is flat and the differential into degree `i` is zero, `H_i(K)` is flat
  (`HomologicalComplex.flat_homology_prev_of_flat_quotient`).

These are `LinearMap.homologyBaseChange_bijective` and `LinearMap.flat_homology` for a complex in
`ModuleCat R`, whose base change is taken with `ModuleCat.extendScalars`, after identifying
homology with kernels modulo images (`HomologicalComplex.homologyLinearEquiv`,
`HomologicalComplex.homologyExtendScalarsLinearEquiv`). Both Grauert's theorem
(`TauCeti.Algebra.Homology.ModuleCat.Grauert`) and fibre vanishing
(`TauCeti.Algebra.Homology.ModuleCat.FiberVanishing`) apply them, once they have shown that the
cokernel is flat.

The cokernel is flat for a bounded-above cochain complex whose terms and homology are flat in all
degrees `> i`, so the comparison in degree `i` is bijective
(`CochainComplex.homologyBaseChange_bijective_of_flat_homology_of_isStrictlyLE`). Boundedness cannot
be dropped: over `ℤ ⧸ 4`, the complex with all terms `ℤ ⧸ 4` and all differentials multiplication
by `2` is acyclic, and its base change to `ℤ ⧸ 2` has zero differentials.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, III.12.8–III.12.11.
* D. Mumford, *Abelian Varieties*, Tata Institute, 1970, §5.
-/

public section

noncomputable section

open CategoryTheory Limits Module TensorProduct

universe u v w

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{w} R) c)

variable {i' i j : ι} (hi' : c.prev i = i') (hij : c.next i = j)

include hi' hij

/-- **Homology commutes with base change when the next cokernel is flat.** If `K.X j` and the
cokernel `K.X j ⧸ range d` of the differential `d : K.X i → K.X j` are flat, then for every
`R`-algebra `S` the homology base-change comparison in degree `i` is bijective. -/
theorem homologyBaseChange_bijective_of_flat_quotient [Module.Flat R (K.X j)]
    [Module.Flat R (K.X j ⧸ LinearMap.range (K.d i j).hom)] (S : Type v) [CommRing S]
    [Algebra R S] :
    Function.Bijective (K.homologyBaseChange hi' hij S) :=
  (K.homologyBaseChange_bijective_iff hi' hij S).2
    (LinearMap.homologyBaseChange_bijective S K.hom_d_comp_hom_d)

/-- **Homology is flat when it is a kernel and the next cokernel is flat.** If `K.X i`, `K.X j`
and the cokernel `K.X j ⧸ range d` of the differential `d : K.X i → K.X j` are flat and the
differential into degree `i` is zero, then the homology of `K` in degree `i`, the kernel of `d`, is
flat. -/
theorem flat_homology_prev_of_flat_quotient (hd : K.d i' i = 0) [Module.Flat R (K.X i)]
    [Module.Flat R (K.X j)] [Module.Flat R (K.X j ⧸ LinearMap.range (K.d i j).hom)] :
    Module.Flat R (K.homology i) := by
  let e := K.homologyLinearEquiv hi' hij
  -- The homology in degree `i` sits in `0 → H_i → K.X i → range d → 0`, where `range d` is flat as
  -- a submodule of the flat module `K.X j` with flat quotient.
  have := (LinearMap.range (K.d i j).hom).flat_of_flat_quotient
  have : Module.Flat R (K.X i ⧸ LinearMap.range (K.d i' i).hom) :=
    Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot _ (by simp [hd]))
  have := LinearMap.flat_homology (K.hom_d_comp_hom_d (i := i') (j := i) (k := j))
  exact Module.Flat.of_linearEquiv e

end HomologicalComplex

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- **Homology commutes with base change when the later homology is flat.** Let `K` be a
bounded-above cochain complex of `R`-modules whose terms and homology are flat in all degrees `> i`.
Then for every `R`-algebra `S` the homology base-change comparison in degree `i` is bijective.
Nothing is assumed about the terms and the homology in degrees `≤ i`. -/
theorem homologyBaseChange_bijective_of_flat_homology_of_isStrictlyLE
    (K : CochainComplex (ModuleCat.{w} R) ℤ) (n : ℤ) [K.IsStrictlyLE n] {i' i j : ℤ}
    (hi' : (ComplexShape.up ℤ).prev i = i') (hij : (ComplexShape.up ℤ).next i = j)
    (hX : ∀ k, i < k → Module.Flat R (K.X k)) (hH : ∀ k, i < k → Module.Flat R (K.homology k))
    (S : Type v) [CommRing S] [Algebra R S] :
    Function.Bijective (K.homologyBaseChange hi' hij S) := by
  obtain rfl : i + 1 = j := by simpa using hij
  have := hX (i + 1) (by omega)
  have := K.flat_opcycles_of_flat_homology_of_isStrictlyLE n (i + 1) (fun k hk ↦ hX k (by omega))
    fun k hk ↦ hH k (by omega)
  have : Module.Flat R (K.X (i + 1) ⧸ LinearMap.range (K.d i (i + 1)).hom) :=
    .of_linearEquiv ((K.moduleCat_exact_d_pOpcycles (by simp)).linearEquivOfSurjective
      (K.moduleCat_pOpcycles_surjective (i + 1)))
  exact K.homologyBaseChange_bijective_of_flat_quotient hi' hij S

end CochainComplex
