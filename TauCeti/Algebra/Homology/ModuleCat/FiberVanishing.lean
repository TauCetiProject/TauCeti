/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Semicontinuity
public import TauCeti.RingTheory.Spectrum.Prime.FiberVanishing

import TauCeti.RingTheory.Flat.Extensions

/-!
# Homology of a complex of modules vanishing on every fibre

Let `R` be a commutative ring and `K` a complex of `R`-modules, and fix a degree `j` with previous
degree `i` and next degree `k`. Suppose that `K.X j` is finite and `K.X k` finite projective, and
that the homology in degree `j` of the fibre `κ(p) ⊗_R K` vanishes at every prime `p` of `R`.
Then, with no reducedness or Noetherian hypothesis on `R`:

* for every `R`-algebra `S`, the homology of `S ⊗_R K` in degree `j` vanishes
  (`HomologicalComplex.subsingleton_homology_extendScalars_of_forall_subsingleton`); in
  particular so does `H_j(K)` (`HomologicalComplex.subsingleton_homology_of_forall_subsingleton`);
* the homology in the previous degree `i` commutes with every base change when `K.X j` is flat:
  `S ⊗_R H_i(K) ≅ H_i(S ⊗_R K)`
  (`HomologicalComplex.nonempty_linearEquiv_tensor_homology_prev_of_forall_subsingleton`); if
  moreover `K.X i` is flat and the differential into degree `i` is zero, `H_i(K)` is flat
  (`HomologicalComplex.flat_homology_prev_of_forall_subsingleton`).

This is the vanishing case of the theorem on cohomology and base change, for complexes in
`ModuleCat R` whose base change is taken with `ModuleCat.extendScalars`, as for the finite
projective complex computing the cohomology of every base change of a flat family of coherent
sheaves (`TauCeti.AlgebraicGeometry.exists_finite_projective_complex_cohomology_pullback`). It is
`LinearMap.subsingleton_homology_baseChange_of_forall_subsingleton_fiber_homology` and
`LinearMap.flat_quotient_range_of_forall_subsingleton_fiber_homology` after identifying homology
with kernels modulo images (`HomologicalComplex.nonempty_linearEquiv_homology`,
`HomologicalComplex.nonempty_linearEquiv_homology_extendScalars`).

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

variable {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)
  (h : ∀ p : PrimeSpectrum R, Subsingleton
    ((((ModuleCat.extendScalars (algebraMap R p.asIdeal.ResidueField)).mapHomologicalComplex
      c).obj K).homology j))

include hi hk h

/-- The vanishing of the fibre homology in the kernel modulo image form. -/
lemma subsingleton_fiber_homology_of_forall_subsingleton (p : PrimeSpectrum R) :
    Subsingleton ((LinearMap.ker ((K.d j k).hom.baseChange p.asIdeal.ResidueField)).map
      (LinearMap.range ((K.d i j).hom.baseChange p.asIdeal.ResidueField)).mkQ) := by
  obtain ⟨e⟩ := K.nonempty_linearEquiv_homology_extendScalars p.asIdeal.ResidueField hi hk
  have := h p
  exact e.symm.toEquiv.subsingleton

/-- **Fibre vanishing: homology vanishes after every base change.** If `K.X j` is finite and
`K.X k` finite projective, and the homology of the fibres `κ(p) ⊗_R K` in degree `j` vanishes at
every prime `p`, then for every `R`-algebra `S` the homology of `S ⊗_R K` in degree `j`
vanishes. -/
theorem subsingleton_homology_extendScalars_of_forall_subsingleton [Module.Finite R (K.X j)]
    [Module.Finite R (K.X k)] [Module.Projective R (K.X k)] (S : Type u) [CommRing S]
    [Algebra R S] :
    Subsingleton ((((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj
      K).homology j) := by
  obtain ⟨e⟩ := K.nonempty_linearEquiv_homology_extendScalars S hi hk
  have := LinearMap.subsingleton_homology_baseChange_of_forall_subsingleton_fiber_homology
    (K.subsingleton_fiber_homology_of_forall_subsingleton hi hk h) K.hom_d_comp_hom_d S
  exact e.toEquiv.subsingleton

/-- **Fibre vanishing: homology vanishes.** If `K.X j` is finite and `K.X k` finite projective,
and the homology of the fibres `κ(p) ⊗_R K` in degree `j` vanishes at every prime `p`, then the
homology of `K` in degree `j` vanishes. -/
theorem subsingleton_homology_of_forall_subsingleton [Module.Finite R (K.X j)]
    [Module.Finite R (K.X k)] [Module.Projective R (K.X k)] : Subsingleton (K.homology j) := by
  obtain ⟨e⟩ := K.nonempty_linearEquiv_homology hi hk
  have := LinearMap.subsingleton_homology_of_forall_subsingleton_fiber_homology
    (K.subsingleton_fiber_homology_of_forall_subsingleton hi hk h) K.hom_d_comp_hom_d
  exact e.toEquiv.subsingleton

/-- **Fibre vanishing: the previous homology commutes with base change.** If `K.X j` is finite and
flat and `K.X k` finite projective, and the homology of the fibres `κ(p) ⊗_R K` in degree `j`
vanishes at every prime `p`, then for every `R`-algebra `S` the homology of `S ⊗_R K` in the
degree `i` before `j` is `S ⊗_R H_i(K)`. No finiteness is needed in degree `i` or below. -/
theorem nonempty_linearEquiv_tensor_homology_prev_of_forall_subsingleton {i' : ι}
    (hi' : c.prev i = i') (hij : c.next i = j) [Module.Finite R (K.X j)] [Module.Flat R (K.X j)]
    [Module.Finite R (K.X k)] [Module.Projective R (K.X k)]
    (S : Type u) [CommRing S] [Algebra R S] :
    Nonempty (S ⊗[R] K.homology i ≃ₗ[S]
      (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj K).homology i) := by
  obtain ⟨e⟩ := K.nonempty_linearEquiv_homology hi' hij
  obtain ⟨e'⟩ := K.nonempty_linearEquiv_homology_extendScalars S hi' hij
  have := LinearMap.flat_quotient_range_of_forall_subsingleton_fiber_homology
    (K.subsingleton_fiber_homology_of_forall_subsingleton hi hk h) K.hom_d_comp_hom_d
  exact ⟨LinearEquiv.baseChange R S _ _ e ≪≫ₗ LinearEquiv.ofBijective _
    (LinearMap.homologyBaseChange_bijective S K.hom_d_comp_hom_d) ≪≫ₗ e'.symm⟩

/-- **Fibre vanishing: the previous homology is flat when it is a kernel.** If `K.X j` is finite
and `K.X k` finite projective, the homology of the fibres `κ(p) ⊗_R K` in degree `j` vanishes at
every prime `p`, `K.X i`, `K.X j` are flat and the differential into degree `i` is zero, then the
homology of `K` in degree `i`, the kernel of `d : K.X i → K.X j`, is flat. -/
theorem flat_homology_prev_of_forall_subsingleton {i' : ι} (hi' : c.prev i = i')
    (hij : c.next i = j) (hd : K.d i' i = 0) [Module.Flat R (K.X i)] [Module.Finite R (K.X j)]
    [Module.Flat R (K.X j)] [Module.Finite R (K.X k)] [Module.Projective R (K.X k)] :
    Module.Flat R (K.homology i) := by
  obtain ⟨e⟩ := K.nonempty_linearEquiv_homology hi' hij
  have := LinearMap.flat_quotient_range_of_forall_subsingleton_fiber_homology
    (K.subsingleton_fiber_homology_of_forall_subsingleton hi hk h) K.hom_d_comp_hom_d
  -- The homology in degree `i` sits in `0 → H_i → K.X i → range d → 0`, where `range d` is flat as
  -- a submodule of the flat module `K.X j` with flat quotient.
  have := (LinearMap.range (K.d i j).hom).flat_of_flat_quotient
  have : Module.Flat R (K.X i ⧸ LinearMap.range (K.d i' i).hom) :=
    Module.Flat.of_linearEquiv (Submodule.quotEquivOfEqBot _ (by simp [hd]))
  have := LinearMap.flat_homology (K.hom_d_comp_hom_d (i := i') (j := i) (k := j))
  exact Module.Flat.of_linearEquiv e

end HomologicalComplex
