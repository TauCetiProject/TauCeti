/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Semicontinuity
public import TauCeti.LinearAlgebra.TensorProduct.Homology

import TauCeti.RingTheory.Flat.Extensions

/-!
# Homology of a complex of modules whose next cokernel is flat

Let `R` be a commutative ring, with no reducedness or Noetherian hypothesis, and `K` a complex of
`R`-modules. Fix a degree `i` with previous degree `i'` and next degree `j`, and suppose that
`K.X j` and the cokernel `K.X j ⧸ range d` of the differential `d : K.X i → K.X j` are flat. Then:

* the formation of the homology in degree `i` commutes with every base change: for every
  `R`-algebra `S`, `S ⊗_R H_i(K) ≅ H_i(S ⊗_R K)`
  (`HomologicalComplex.nonempty_linearEquiv_tensor_homology_prev_of_flat_quotient`);
* if moreover `K.X i` is flat and the differential into degree `i` is zero, `H_i(K)` is flat
  (`HomologicalComplex.flat_homology_prev_of_flat_quotient`).

These are `LinearMap.homologyBaseChange_bijective` and `LinearMap.flat_homology` for a complex in
`ModuleCat R`, whose base change is taken with `ModuleCat.extendScalars`, after identifying
homology with kernels modulo images (`HomologicalComplex.nonempty_linearEquiv_homology`,
`HomologicalComplex.nonempty_linearEquiv_homology_extendScalars`). Both Grauert's theorem
(`TauCeti.Algebra.Homology.ModuleCat.Grauert`) and fibre vanishing
(`TauCeti.Algebra.Homology.ModuleCat.FiberVanishing`) apply them, once they have shown that the
cokernel is flat.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, III.12.8–III.12.11.
* D. Mumford, *Abelian Varieties*, Tata Institute, 1970, §5.
-/

public section

noncomputable section

open CategoryTheory Limits Module TensorProduct

universe u

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c)

variable {i' i j : ι} (hi' : c.prev i = i') (hij : c.next i = j)

include hi' hij

/-- **Homology commutes with base change when the next cokernel is flat.** If `K.X j` and the
cokernel `K.X j ⧸ range d` of the differential `d : K.X i → K.X j` are flat, then for every
`R`-algebra `S` the homology of `S ⊗_R K` in degree `i` is `S ⊗_R H_i(K)`. -/
theorem nonempty_linearEquiv_tensor_homology_prev_of_flat_quotient [Module.Flat R (K.X j)]
    [Module.Flat R (K.X j ⧸ LinearMap.range (K.d i j).hom)] (S : Type u) [CommRing S]
    [Algebra R S] :
    Nonempty (S ⊗[R] K.homology i ≃ₗ[S]
      (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj K).homology i) := by
  obtain ⟨e⟩ := K.nonempty_linearEquiv_homology hi' hij
  obtain ⟨e'⟩ := K.nonempty_linearEquiv_homology_extendScalars S hi' hij
  exact ⟨LinearEquiv.baseChange R S _ _ e ≪≫ₗ LinearEquiv.ofBijective _
    (LinearMap.homologyBaseChange_bijective S K.hom_d_comp_hom_d) ≪≫ₗ e'.symm⟩

/-- **Homology is flat when it is a kernel and the next cokernel is flat.** If `K.X i`, `K.X j`
and the cokernel `K.X j ⧸ range d` of the differential `d : K.X i → K.X j` are flat and the
differential into degree `i` is zero, then the homology of `K` in degree `i`, the kernel of `d`, is
flat. -/
theorem flat_homology_prev_of_flat_quotient (hd : K.d i' i = 0) [Module.Flat R (K.X i)]
    [Module.Flat R (K.X j)] [Module.Flat R (K.X j ⧸ LinearMap.range (K.d i j).hom)] :
    Module.Flat R (K.homology i) := by
  obtain ⟨e⟩ := K.nonempty_linearEquiv_homology hi' hij
  -- The homology in degree `i` sits in `0 → H_i → K.X i → range d → 0`, where `range d` is flat as
  -- a submodule of the flat module `K.X j` with flat quotient.
  have := (LinearMap.range (K.d i j).hom).flat_of_flat_quotient
  have : Module.Flat R (K.X i ⧸ LinearMap.range (K.d i' i).hom) :=
    Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot _ (by simp [hd]))
  have := LinearMap.flat_homology (K.hom_d_comp_hom_d (i := i') (j := i) (k := j))
  exact Module.Flat.of_linearEquiv e

end HomologicalComplex
