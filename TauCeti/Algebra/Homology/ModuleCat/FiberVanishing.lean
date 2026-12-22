/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.FlatQuotient
public import TauCeti.RingTheory.LocalProperties.Fiber.Homology

import TauCeti.Algebra.Module.Projective.Schanuel

/-!
# Homology of a complex of modules vanishing on every fibre

Let `R` be a commutative ring and `K` a complex of `R`-modules, and fix a degree `j` with previous
degree `i` and next degree `k`. Suppose that `K.X j` is finite and `K.X k` flat, and that the
homology in degree `j` of the fibre `κ(m) ⊗_R K` vanishes at every maximal ideal `m` of `R`.
Then, with no reducedness or Noetherian hypothesis on `R`:

* for every `R`-algebra `S`, the homology of `S ⊗_R K` in degree `j` vanishes
  (`HomologicalComplex.subsingleton_homology_extendScalars_of_forall_subsingleton`); in
  particular so does `H_j(K)` (`HomologicalComplex.subsingleton_homology_of_forall_subsingleton`);
* if `K.X k` is projective, the cokernels of the differentials into and out of degree `j` are
  projective (`HomologicalComplex.projective_quotient_range_of_forall_subsingleton`,
  `HomologicalComplex.projective_quotient_range_right_of_forall_subsingleton`);
* the homology in the previous degree `i` commutes with every base change when `K.X j` is flat:
  the canonical comparison `S ⊗_R H_i(K) → H_i(S ⊗_R K)` is bijective
  (`HomologicalComplex.homologyBaseChange_bijective_prev_of_forall_subsingleton`); if
  moreover `K.X i` is flat and the differential into degree `i` is zero, `H_i(K)` is flat
  (`HomologicalComplex.flat_homology_prev_of_forall_subsingleton`).

If fibre homology vanishes in the two degrees adjacent to `j` and the nearby terms satisfy
the stated finiteness and projectivity hypotheses, `H_j(K)` is finite projective
(`HomologicalComplex.finite_projective_homology_of_adjacent_subsingleton`).

This is the vanishing case of the theorem on cohomology and base change, for complexes in
`ModuleCat R` whose base change is taken with `ModuleCat.extendScalars`, as for the finite
projective complex computing the cohomology of every base change of a flat family of coherent
sheaves (`TauCeti.AlgebraicGeometry.exists_finite_projective_complex_cohomology_pullback`). It is
`LinearMap.subsingleton_homology_baseChange_of_forall_subsingleton_fiber_homology` and
`LinearMap.projective_quotient_range_of_forall_subsingleton_fiber_homology` and
`LinearMap.projective_quotient_range_right_of_forall_subsingleton_fiber_homology` after identifying
homology with kernels modulo images (`HomologicalComplex.homologyLinearEquiv`,
`HomologicalComplex.homologyExtendScalarsLinearEquiv`); the statements in the previous
degree then follow from `LinearMap.flat_quotient_range_of_forall_subsingleton_fiber_homology`,
`HomologicalComplex.homologyBaseChange_bijective_of_flat_quotient` and
`HomologicalComplex.flat_homology_prev_of_flat_quotient`.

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
  (h : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
    ((((ModuleCat.extendScalars (algebraMap R I.ResidueField)).mapHomologicalComplex
      c).obj K).homology j))

include hi hk h

/-- The vanishing of the fibre homology in the kernel modulo image form. -/
private lemma subsingleton_fiber_homology_of_forall_subsingleton (I : Ideal R) [I.IsMaximal] :
    Subsingleton ((LinearMap.ker ((K.d j k).hom.baseChange I.ResidueField)).map
      (LinearMap.range ((K.d i j).hom.baseChange I.ResidueField)).mkQ) := by
  let e := K.homologyExtendScalarsLinearEquiv I.ResidueField hi hk
  have := h I
  exact e.symm.toEquiv.subsingleton

/-- **Fibre vanishing: homology vanishes after every base change.** If `K.X j` is finite and
`K.X k` flat, and the homology of the fibres `κ(m) ⊗_R K` in degree `j` vanishes at every maximal
ideal `m`, then for every `R`-algebra `S` the homology of `S ⊗_R K` in degree `j` vanishes. -/
theorem subsingleton_homology_extendScalars_of_forall_subsingleton [Module.Finite R (K.X j)]
    [Module.Flat R (K.X k)] (S : Type u) [CommRing S] [Algebra R S] :
    Subsingleton ((((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex c).obj
      K).homology j) := by
  let e := K.homologyExtendScalarsLinearEquiv S hi hk
  have := LinearMap.subsingleton_homology_baseChange_of_forall_subsingleton_fiber_homology
    (K.subsingleton_fiber_homology_of_forall_subsingleton hi hk h) K.hom_d_comp_hom_d S
  exact e.toEquiv.subsingleton

/-- **Fibre vanishing: homology vanishes.** If `K.X j` is finite and `K.X k` flat, and the
homology of the fibres `κ(m) ⊗_R K` in degree `j` vanishes at every maximal ideal `m`, then the
homology of `K` in degree `j` vanishes. -/
theorem subsingleton_homology_of_forall_subsingleton [Module.Finite R (K.X j)]
    [Module.Flat R (K.X k)] : Subsingleton (K.homology j) := by
  let e := K.homologyLinearEquiv hi hk
  have := LinearMap.subsingleton_homology_of_forall_subsingleton_fiber_homology
    (K.subsingleton_fiber_homology_of_forall_subsingleton hi hk h) K.hom_d_comp_hom_d
  exact e.toEquiv.subsingleton

/-- If the term in degree `j` is finite, the term in degree `k` is projective, and
homology in degree `j` vanishes at all maximal fibres, the incoming cokernel is projective. -/
theorem projective_quotient_range_of_forall_subsingleton [Module.Finite R (K.X j)]
    [Module.Projective R (K.X k)] :
    Module.Projective R (K.X j ⧸ LinearMap.range (K.d i j).hom) :=
  LinearMap.projective_quotient_range_of_forall_subsingleton_fiber_homology
    (K.subsingleton_fiber_homology_of_forall_subsingleton hi hk h) K.hom_d_comp_hom_d

/-- If the term in degree `j` is finite, the term in degree `k` is projective, and
homology in degree `j` vanishes at all maximal fibres, the outgoing cokernel is projective. -/
theorem projective_quotient_range_right_of_forall_subsingleton [Module.Finite R (K.X j)]
    [Module.Projective R (K.X k)] :
    Module.Projective R (K.X k ⧸ LinearMap.range (K.d j k).hom) :=
  LinearMap.projective_quotient_range_right_of_forall_subsingleton_fiber_homology
    (K.subsingleton_fiber_homology_of_forall_subsingleton hi hk h) K.hom_d_comp_hom_d

/-- **Fibre vanishing: the previous homology commutes with base change.** If `K.X j` is finite and
flat, `K.X k` is flat, and the homology of the fibres `κ(m) ⊗_R K` in degree `j` vanishes at
every maximal ideal `m`, then for every `R`-algebra `S` the canonical comparison in the degree
`i` before `j` is bijective. No finiteness is needed in degree `i` or below. -/
theorem homologyBaseChange_bijective_prev_of_forall_subsingleton {i' : ι}
    (hi' : c.prev i = i') (hij : c.next i = j) [Module.Finite R (K.X j)] [Module.Flat R (K.X j)]
    [Module.Flat R (K.X k)] (S : Type u) [CommRing S] [Algebra R S] :
    Function.Bijective (K.homologyBaseChange hi' hij S) := by
  have := LinearMap.flat_quotient_range_of_forall_subsingleton_fiber_homology
    (K.subsingleton_fiber_homology_of_forall_subsingleton hi hk h) K.hom_d_comp_hom_d
  exact K.homologyBaseChange_bijective_of_flat_quotient hi' hij S

/-- **Fibre vanishing: the previous homology is flat when it is a kernel.** If `K.X j` is finite,
the homology of the fibres `κ(m) ⊗_R K` in degree `j` vanishes at every maximal ideal `m`,
`K.X i`, `K.X j` and `K.X k` are flat and the differential into degree `i` is zero, then the
homology of `K` in degree `i`, the kernel of `d : K.X i → K.X j`, is flat. -/
theorem flat_homology_prev_of_forall_subsingleton {i' : ι} (hi' : c.prev i = i')
    (hij : c.next i = j) (hd : K.d i' i = 0) [Module.Flat R (K.X i)] [Module.Finite R (K.X j)]
    [Module.Flat R (K.X j)] [Module.Flat R (K.X k)] :
    Module.Flat R (K.homology i) := by
  have := LinearMap.flat_quotient_range_of_forall_subsingleton_fiber_homology
    (K.subsingleton_fiber_homology_of_forall_subsingleton hi hk h) K.hom_d_comp_hom_d
  exact K.flat_homology_prev_of_flat_quotient hi' hij hd

end HomologicalComplex

namespace HomologicalComplex

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u} R) c)

/-- The degree-`j` homology is finite projective when homology vanishes at all maximal fibres
in degrees `i` and `k` immediately before and after `j`. The terms in degrees `i, j, k` are
finite, and those in degrees `j, k, k'` are projective. -/
theorem finite_projective_homology_of_adjacent_subsingleton {i j k k' : ι}
    (hij : c.next i = j) (hi : c.prev j = i)
    (hk : c.next j = k) (hjk : c.prev k = j) (hk' : c.next k = k')
    [Module.Finite R (K.X i)] [Module.Finite R (K.X j)] [Module.Finite R (K.X k)]
    [Module.Projective R (K.X j)] [Module.Projective R (K.X k)] [Module.Projective R (K.X k')]
    (hl : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
      ((((ModuleCat.extendScalars (algebraMap R I.ResidueField)).mapHomologicalComplex c).obj
        K).homology i))
    (hr : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
      ((((ModuleCat.extendScalars (algebraMap R I.ResidueField)).mapHomologicalComplex c).obj
        K).homology k)) :
    Module.Finite R (K.homology j) ∧ Module.Projective R (K.homology j) := by
  let f := (K.d i j).hom
  let g := (K.d j k).hom
  have hfg : g ∘ₗ f = 0 := K.hom_d_comp_hom_d
  have : Module.Projective R (K.X j ⧸ LinearMap.range f) :=
    K.projective_quotient_range_right_of_forall_subsingleton rfl hij hl
  have : Module.Projective R (K.X k ⧸ LinearMap.range g) :=
    K.projective_quotient_range_of_forall_subsingleton hjk hk' hr
  have : Module.Projective R (LinearMap.range g) := by
    rw [← Submodule.ker_mkQ (LinearMap.range g)]
    exact (LinearMap.range g).mkQ.projective_ker_of_surjective
      (LinearMap.range g).mkQ_surjective
  have : Module.FinitePresentation R (LinearMap.range g) :=
    Module.finitePresentation_of_projective R _
  have hproj : Module.Projective R ((LinearMap.ker g).map (LinearMap.range f).mkQ) := by
    rw [← LinearMap.ker_quotientRangeToRange hfg]
    exact (LinearMap.quotientRangeToRange hfg).projective_ker_of_surjective
      (LinearMap.quotientRangeToRange_surjective hfg)
  let e := K.homologyLinearEquiv hi hk
  have hfin := LinearMap.finite_homology hfg
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

end HomologicalComplex
