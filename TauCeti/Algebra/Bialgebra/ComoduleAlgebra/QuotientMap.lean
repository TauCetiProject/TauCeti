/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.GeometricallyReductive.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Stable.Core
import TauCeti.RingTheory.TensorProduct.Basic
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.BaseChange.Coinvariants
import TauCeti.RingTheory.Spectrum.Prime.Basic
import TauCeti.RingTheory.Spectrum.Prime.TensorProduct

/-!
# The topology of the affine quotient by a geometrically reductive group

Let `H` be a commutative geometrically reductive bialgebra over a field `k` and `A` a commutative
`H`-comodule algebra with coinvariants `A₀`: an action of the geometrically reductive affine monoid
`G = Spec H` on `X = Spec A`, with affine quotient `π : X → X // G = Spec A₀`. This file proves that
the topology of `X // G` is the quotient topology of `X`, also after every base change
`Spec B → Spec A₀`, and that each open neighbourhood with stable complement of a stable closed
subset contains a neighbourhood that one invariant function defines. There is no finiteness
hypothesis on `A` or `H`.

A subset `Z` of `X` is *stable* when the action `X × G → X` maps `Z × G` into `Z`. An open subset
`U` has a stable complement when each point `(x, g)` with `x · g ∈ U` satisfies `x ∈ U`. For a
group, both conditions say that the preimages of the subset under the action and under the
projection agree.

## Main results

* `TauCeti.ComoduleAlgebra.isQuotientMap_comap_coinvariants`: `Spec A → Spec A₀` is a quotient map.
* `TauCeti.ComoduleAlgebra.isQuotientMap_comap_algebraMap_baseChange`: so is
  `Spec (B ⊗[A₀] A) → Spec B` for every commutative `A₀`-algebra `B`.
* `TauCeti.ComoduleAlgebra.exists_subset_basicOpen_subset`: between a stable closed subset and an
  open neighbourhood with stable complement there is a basic open set `D(f)` with `f ∈ A₀`.
* `TauCeti.ComoduleAlgebra.exists_notMem_asIdeal_basicOpen_subset`: the case of a closed orbit.

The coinvariants of the localization of `A` at such an `f` are the localization of `A₀` at `f`
(`TauCeti.ComoduleAlgebra.isLocalization_away_coinvariants`), so `D(f) // G` is the basic open
subset of `X // G` that `f` defines.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 0, Definition 0.6 and Chapter 1, §2, Theorem 1.1.
* C. S. Seshadri, *Geometric reductivity over arbitrary base*, Adv. Math. **26** (1977), 225–274,
  Theorem 3.
* G. Böckle, M. Harris, C. Khare, J. A. Thorne, arXiv:1609.03491v2, §3, Proposition 3.10.
-/

public section

open scoped TensorProduct
open PrimeSpectrum

namespace TauCeti.ComoduleAlgebra

universe u v w

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [Bialgebra k H] {A : Type w} [CommRing A]
  [Algebra k A] [ComoduleAlgebra k H A]

/-- **The affine quotient by a geometrically reductive group has the quotient topology**: a subset
of `Spec A^{co H}` is closed exactly when its preimage in `Spec A` is closed. -/
theorem isQuotientMap_comap_coinvariants (hH : Bialgebra.IsGeometricallyReductive k H) :
    Topology.IsQuotientMap (comap (algebraMap (coinvariants k H A) A)) := by
  refine Topology.isQuotientMap_iff_isClosed.2 ⟨hH.comap_surjective_coinvariants, fun s ↦
    ⟨fun hs ↦ hs.preimage (continuous_comap _), fun hs ↦ ?_⟩⟩
  have h : (coactAlgHom k H A : A →+* A ⊗[k] H).comp (algebraMap (coinvariants k H A) A) =
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] H).comp
        (algebraMap (coinvariants k H A) A) := by
    have e := congrArg
      (fun φ : coinvariants k H A →ₐ[k] A ⊗[k] H ↦ (φ : coinvariants k H A →+* A ⊗[k] H))
      ((range_le_coinvariants_iff (H := H) (coinvariants k H A).val).mp (Subalgebra.range_val _).le)
    have hv : ((coinvariants k H A).val : coinvariants k H A →+* A) =
        algebraMap (coinvariants k H A) A :=
      RingHom.ext fun a ↦ by
        rw [RingHom.coe_coe, Subalgebra.coe_val, Subalgebra.algebraMap_apply]
    simpa only [AlgHom.comp_toRingHom, Algebra.TensorProduct.toRingHom_includeLeft, hv] using e
  -- The preimage of `s` is closed and stable, so it is the zero locus of a stable ideal.
  have hZ := zeroLocus_stableCore_vanishingIdeal (R := k) (H := H) hs (by
    rw [← Set.preimage_comp, ← Set.preimage_comp, ← comap_comp, ← comap_comp, h])
  rw [← Set.image_preimage_eq s (hH.comap_surjective_coinvariants), ← hZ,
    hH.image_comap_zeroLocus (coact_mem_map_includeLeft_stableCore _)]
  exact isClosed_zeroLocus _

/-- **The affine quotient by a geometrically reductive group has the quotient topology after every
base change**: for each commutative algebra `B` over the coinvariants `A₀` of `A`, the map
`Spec (B ⊗[A₀] A) → Spec B` is a quotient map. -/
theorem isQuotientMap_comap_algebraMap_baseChange (B : Type*) [CommRing B]
    [Algebra (coinvariants k H A) B] (hH : Bialgebra.IsGeometricallyReductive k H) :
    Topology.IsQuotientMap (comap (algebraMap B (B ⊗[coinvariants k H A] A))) := by
  -- `B` is a quotient of a polynomial ring `P` over `A₀`, and `P` is flat over `A₀`.
  let P := MvPolynomial B (coinvariants k H A)
  let π : P →ₐ[coinvariants k H A] B := MvPolynomial.aeval id
  have hπ : Function.Surjective π := fun b ↦ ⟨MvPolynomial.X b, MvPolynomial.aeval_X _ _⟩
  refine π.isQuotientMap_comap_algebraMap_tensorProduct_of_surjective hπ ?_
  let := baseChange (R := k) (H := H) (A := A) P algebraMap_coinvariants_mem
  -- So `P` is the ring of invariants of `P ⊗ A`.
  let e := coinvariantsBaseChangeEquivOfFlat (R := k) (H := H) (A := A) P
  have h : algebraMap P (P ⊗[coinvariants k H A] A) =
      (algebraMap (coinvariants k H (P ⊗[coinvariants k H A] A)) _).comp (e : P →+* _) :=
    RingHom.ext fun b ↦ by
      rw [RingHom.comp_apply, Subalgebra.algebraMap_apply, RingHom.coe_coe,
        coe_coinvariantsBaseChangeEquivOfFlat, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self_apply]
  rw [h, comap_comp]
  exact (isHomeomorph_comap_of_bijective e.bijective).isQuotientMap.comp
    (isQuotientMap_comap_coinvariants hH)

/-- **Invariant functions separate a stable closed subset from the complement of an open
neighbourhood with stable complement.** Let `Z` be a stable closed subset of `Spec A`, and let `U`
be an open subset that contains `Z` and has a stable complement. Then there is an invariant `f`
with `Z ⊆ D(f) ⊆ U`. For the action of `𝔾ₘ` on `k[x, y]` with weights `1` and `-1`, the origin `Z`
and `U = D(xy - 1)`, the invariant `f = 1 - xy` has this property. -/
theorem exists_subset_basicOpen_subset (hH : Bialgebra.IsGeometricallyReductive k H)
    {Z U : Set (PrimeSpectrum A)} (hZ : IsClosed Z)
    (hZG : comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] H) ⁻¹' Z ⊆
      comap (coactAlgHom k H A : A →+* A ⊗[k] H) ⁻¹' Z)
    (hU : IsOpen U)
    (hUG : comap (coactAlgHom k H A : A →+* A ⊗[k] H) ⁻¹' U ⊆
      comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] H) ⁻¹' U)
    (hZU : Z ⊆ U) :
    ∃ f : coinvariants k H A, Z ⊆ (basicOpen (f : A) : Set (PrimeSpectrum A)) ∧
      (basicOpen (f : A) : Set (PrimeSpectrum A)) ⊆ U := by
  have hI := zeroLocus_stableCore_vanishingIdeal hZ hZG
  have hJ := zeroLocus_stableCore_vanishingIdeal (R := k) (H := H) hU.isClosed_compl
    (by simpa only [Set.preimage_compl, Set.compl_subset_compl] using hUG)
  have hIJ : stableCore k H (vanishingIdeal Z) ⊔ stableCore k H (vanishingIdeal Uᶜ) = ⊤ := by
    rw [← disjoint_zeroLocus_iff_sup_eq_top, hI, hJ]
    exact Set.disjoint_compl_right_iff_subset.2 hZU
  have h1 := hH.comap_sup_le_radical (coact_mem_map_includeLeft_stableCore (vanishingIdeal Z))
    (coact_mem_map_includeLeft_stableCore (vanishingIdeal Uᶜ))
  rw [hIJ, Ideal.comap_top, top_le_iff, Ideal.radical_eq_top] at h1
  -- Write `1 = g + f` with invariants `g` and `f` that vanish on `Z` and on the complement of `U`.
  obtain ⟨g, hg, f, hf, hgf⟩ := Submodule.mem_sup.1
    (h1.ge (Submodule.mem_top : (1 : coinvariants k H A) ∈ _))
  refine ⟨f, fun p hp ↦ SetLike.mem_coe.2 <| (mem_basicOpen _ _).2 fun hfp ↦
    p.isPrime.one_notMem ?_, fun p hp ↦ ?_⟩
  · have h := p.asIdeal.add_mem
      (SetLike.mem_coe.1 ((mem_zeroLocus _ _).1 (hI.symm.subset hp) (Ideal.mem_comap.1 hg))) hfp
    rwa [Subalgebra.algebraMap_apply, ← Subalgebra.coe_add, hgf, OneMemClass.coe_one] at h
  · by_contra hpU
    refine (mem_basicOpen _ _).1 (SetLike.mem_coe.1 hp) ?_
    rw [← Subalgebra.algebraMap_apply]
    exact SetLike.mem_coe.1 ((mem_zeroLocus _ _).1 (hJ.symm.subset hpU) (Ideal.mem_comap.1 hf))

/-- **Invariant neighbourhoods of a closed orbit.** Let `x` be a point of `Spec A` whose orbit, the
image of `{x} × G` under the action, is closed. For every invariant open subset `U` that contains
`x`, there is an invariant `f` with `f(x) ≠ 0` and `D(f) ⊆ U`. -/
theorem exists_notMem_asIdeal_basicOpen_subset
    (hH : Bialgebra.IsGeometricallyReductive k H) {x : PrimeSpectrum A}
    (hx : IsClosed (comap (coactAlgHom k H A : A →+* A ⊗[k] H) ''
      (comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] H) ⁻¹' {x})))
    {U : Set (PrimeSpectrum A)} (hU : IsOpen U)
    (hUG : comap (coactAlgHom k H A : A →+* A ⊗[k] H) ⁻¹' U =
      comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[k] H) ⁻¹' U) (hxU : x ∈ U) :
    ∃ f : coinvariants k H A, (f : A) ∉ x.asIdeal ∧
      (basicOpen (f : A) : Set (PrimeSpectrum A)) ⊆ U := by
  obtain ⟨f, hf, hfU⟩ := exists_subset_basicOpen_subset hH (isClosed_zeroLocus _)
    (preimage_comap_includeLeft_zeroLocus_subset (coact_mem_map_includeLeft_stableCore x.asIdeal))
    hU hUG.subset (by
      rw [zeroLocus_stableCore_asIdeal, hx.closure_eq, Set.image_subset_iff, hUG]
      exact Set.preimage_mono (Set.singleton_subset_iff.2 hxU))
  have hx : x ∈ zeroLocus (stableCore k H x.asIdeal : Set A) :=
    (mem_zeroLocus _ _).2 (SetLike.coe_subset_coe.2 (stableCore_le x.asIdeal))
  exact ⟨f, (mem_basicOpen _ _).1 (SetLike.mem_coe.1 (hf hx)), hfU⟩

end TauCeti.ComoduleAlgebra
