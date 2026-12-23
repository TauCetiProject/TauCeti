/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Subcomodule.Core
import Mathlib.RingTheory.Ideal.GoingDown
import TauCeti.Topology.Generalizing

/-!
# The largest stable ideal contained in an ideal

Let `A` be a commutative comodule algebra over a bialgebra `H`: for commutative `H`, an action of
the affine monoid `G = Spec H` on the affine scheme `X = Spec A`. An ideal `I` of `A` is *stable*
when the coaction maps it into `I ⊗ H`. For flat `H`, the ideal of all `a` whose coaction lies in
`I ⊗ H` is the largest stable ideal contained in `I`. It is the **stable core** of `I`.

Geometrically, the zero locus of the stable core is the closure of `V(I) · G`, the image of
`V(I) × G` under the action. So for flat `H` a closed subset of `X` which the action maps into
itself is the zero locus of a stable ideal. The vanishing ideal of such a subset need not be stable:
for `H = k[ℤ/p]` over a field `k` of characteristic `p` and `A = k[x]/(xᵖ - 1)`, graded by the
exponent of `x`, it is the nilradical `(x - 1)` for the subset `X`, and its stable core is zero.

The definition and its universal property hold for every comodule algebra `A`, with left ideals in
place of ideals. The statements on zero loci need `A` and `H` commutative.

## Main definitions

* `TauCeti.ComoduleAlgebra.stableCore`: the stable core of an ideal.

## Main results

* `TauCeti.ComoduleAlgebra.coact_mem_map_includeLeft_stableCore`: the stable core is stable.
* `TauCeti.ComoduleAlgebra.le_stableCore_iff`: a stable ideal lies in it exactly when it lies in
  `I`.
* `TauCeti.ComoduleAlgebra.zeroLocus_stableCore`: its zero locus is the closure of `V(I) · G`.
* `TauCeti.ComoduleAlgebra.zeroLocus_stableCore_vanishingIdeal`: a stable closed subset is the zero
  locus of the stable core of its vanishing ideal.
* `TauCeti.ComoduleAlgebra.zeroLocus_stableCore_asIdeal`: for flat `H`, the zero locus of the stable
  core of a prime ideal is the closure of the orbit of the corresponding point.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 1, §2.
-/

public section

open scoped TensorProduct

namespace TauCeti.Algebra.TensorProduct

/-- The ring homomorphism underlying the algebra homomorphism `includeLeft` is
`includeLeftRingHom`. -/
theorem toRingHom_includeLeft {R S A B : Type*} [CommSemiring R] [CommSemiring S] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] [Algebra S A] [SMulCommClass R S A] :
    ((Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[R] B) : A →+* A ⊗[R] B) =
      Algebra.TensorProduct.includeLeftRingHom :=
  RingHom.ext fun a ↦ by
    rw [RingHom.coe_coe, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeLeftRingHom_apply]

/-- The structure map of `A ⊗[R] B` as an `A`-algebra is `includeLeftRingHom`. -/
theorem algebraMap_eq_includeLeftRingHom {R A B : Type*} [CommSemiring R] [CommSemiring A]
    [Semiring B] [Algebra R A] [Algebra R B] :
    algebraMap A (A ⊗[R] B) = Algebra.TensorProduct.includeLeftRingHom := by
  rw [Algebra.TensorProduct.algebraMap_def, Algebra.algebraMap_self, RingHom.comp_id]

end TauCeti.Algebra.TensorProduct

namespace TauCeti.ComoduleAlgebra

section Ideal

variable (R H : Type*) {A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A]
  [Algebra R A] [ComoduleAlgebra R H A]

/-- The **stable core** of a left ideal `I` of a comodule algebra: the ideal of all elements whose
coaction lies in `I ⊗ H`. It is contained in `I` and contains every stable ideal in `I`. For flat
`H` it is itself stable (`TauCeti.ComoduleAlgebra.coact_mem_map_includeLeft_stableCore`), hence the
largest stable ideal contained in `I`. -/
noncomputable def stableCore (I : Ideal A) : Ideal A :=
  (I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)).comap
    (coactAlgHom R H A : A →+* A ⊗[R] H)

variable {R H}

/-- An element lies in the stable core of `I` exactly when its coaction lies in `I ⊗ H`. -/
@[simp]
theorem mem_stableCore {I : Ideal A} {a : A} :
    a ∈ stableCore R H I ↔ Comodule.coact (R := R) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) := by
  rw [stableCore, Ideal.mem_comap, RingHom.coe_coe, coactAlgHom_apply]

/-- The stable core is monotone in the ideal. -/
@[gcongr]
theorem stableCore_mono {I J : Ideal A} (h : I ≤ J) :
    stableCore R H I ≤ stableCore R H J := by
  rw [stableCore, stableCore]
  exact Ideal.comap_mono (Ideal.map_mono h)

/-- The stable core of an ideal is contained in the ideal. -/
theorem stableCore_le (I : Ideal A) : stableCore R H I ≤ I := by
  -- The counit gives a retraction `ψ : A ⊗[R] H → A` of the coaction, `a ⊗ h ↦ ε(h) • a`.
  let ψ : A ⊗[R] H →ₐ[R] A := (Algebra.TensorProduct.rid R R A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id R A) (Bialgebra.counitAlgHom R H))
  have hψ (a : A) : ψ (Comodule.coact (R := R) (C := H) a) = a := by
    have h : ψ.toLinearMap =
        (TensorProduct.rid R A).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := H)).lTensor A :=
      TensorProduct.ext' fun x y ↦ by simp [ψ]
    rw [← AlgHom.toLinearMap_apply, h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact Comodule.rid_lTensor_counit_coact a
  have hI : I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) ≤
      I.comap (ψ : A ⊗[R] H →+* A) := by
    refine Ideal.map_le_iff_le_comap.2 fun x hx ↦ ?_
    rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.coe_coe]
    simpa [ψ] using hx
  intro a ha
  have h := hI (mem_stableCore.1 ha)
  rwa [Ideal.mem_comap, RingHom.coe_coe, hψ] at h

/-- **Universal property of the stable core**: a stable ideal is contained in the stable core of `I`
exactly when it is contained in `I`. -/
theorem le_stableCore_iff {I J : Ideal A} (hJ : ∀ a ∈ J, Comodule.coact (R := R) (C := H) a ∈
      J.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)) :
    J ≤ stableCore R H I ↔ J ≤ I :=
  ⟨fun h ↦ h.trans (stableCore_le I), fun h a ha ↦ mem_stableCore.2 (Ideal.map_mono h (hJ a ha))⟩

/-- A stable ideal is its own stable core. -/
theorem stableCore_eq_self {I : Ideal A} (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)) :
    stableCore R H I = I :=
  le_antisymm (stableCore_le I) ((le_stableCore_iff hI).2 le_rfl)

end Ideal

section Flat

variable {R H A : Type*} [CommRing R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]
  [ComoduleAlgebra R H A] [Module.Flat R H]

/-- The submodule underlying the stable core of an ideal is the largest subcomodule contained in
the ideal. -/
theorem restrictScalars_stableCore (I : Ideal A) :
    (stableCore R H I).restrictScalars R =
      (Subcomodule.core (I.restrictScalars R) : Subcomodule R H A).toSubmodule := by
  ext a
  simp only [Submodule.restrictScalars_mem, mem_stableCore, Subcomodule.mem_toSubmodule,
    Subcomodule.mem_core_iff_coact_mem_range]
  rw [← LinearMap.rTensor_def,
    Algebra.TensorProduct.toRingHom_includeLeft, ← Ideal.map_includeLeft_eq,
    Submodule.restrictScalars_mem]

/-- **The stable core is stable**: the coaction maps it into the ideal that it generates in
`A ⊗[R] H`. -/
theorem coact_mem_map_includeLeft_stableCore (I : Ideal A) :
    ∀ a ∈ stableCore R H I, Comodule.coact (R := R) (C := H) a ∈
      (stableCore R H I).map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) := by
  intro a ha
  have hm : a ∈ (Subcomodule.core (I.restrictScalars R) : Subcomodule R H A) := by
    rwa [← Subcomodule.mem_toSubmodule, ← restrictScalars_stableCore, Submodule.restrictScalars_mem]
  have h := Subcomodule.coact_mem _ hm
  rw [Algebra.TensorProduct.toRingHom_includeLeft]
  rwa [← Subcomodule.toSubmodule_carrier, ← restrictScalars_stableCore, ← LinearMap.rTensor_def,
    ← Ideal.map_includeLeft_eq, Submodule.restrictScalars_mem] at h

end Flat

section Preimage

open PrimeSpectrum

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H] [CommSemiring A]
  [Algebra R A] [ComoduleAlgebra R H A]

/-- The zero locus of a stable ideal is stable under the action: if the projection
`Spec (A ⊗[R] H) → Spec A` maps a point into it, then so does the action. -/
theorem preimage_comap_includeLeft_zeroLocus_subset {I : Ideal A}
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H)) :
    comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H) ⁻¹' zeroLocus I ⊆
      comap (coactAlgHom R H A : A →+* A ⊗[R] H) ⁻¹' zeroLocus I := by
  intro p hp
  rw [Set.mem_preimage, mem_zeroLocus]
  intro a ha
  simp only [Algebra.TensorProduct.toRingHom_includeLeft] at hI
  rw [Set.mem_preimage, mem_zeroLocus, SetLike.coe_subset_coe, comap_asIdeal,
    ← Ideal.map_le_iff_le_comap] at hp
  rw [SetLike.mem_coe, comap_asIdeal, Ideal.mem_comap, RingHom.coe_coe, coactAlgHom_apply]
  exact hp (hI a ha)

end Preimage

section ZeroLocus

open PrimeSpectrum

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H] [CommRing A]
  [Algebra R A] [ComoduleAlgebra R H A]

/-- **The zero locus of the stable core** of `I` is the closure of the image of `V(I) × G` under the
action. -/
theorem zeroLocus_stableCore (I : Ideal A) :
    zeroLocus (stableCore R H I : Set A) =
      closure (comap (coactAlgHom R H A : A →+* A ⊗[R] H) ''
        (comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H) ⁻¹' zeroLocus I)) := by
  have h : comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H) ⁻¹' zeroLocus I =
      zeroLocus ((I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) :
        Ideal (A ⊗[R] H)) : Set (A ⊗[R] H)) := by
    rw [Algebra.TensorProduct.toRingHom_includeLeft, preimage_comap_zeroLocus,
      ← zeroLocus_span (Algebra.TensorProduct.includeLeftRingHom '' _), ← Ideal.map_span,
      Ideal.span_eq]
  rw [h, closure_image_comap_zeroLocus, stableCore]

/-- **A stable closed subset is the zero locus of the stable core** of its vanishing ideal.
Stability is a condition on points: the action maps `Z × G` into `Z`. For flat `H` the stable core
is a stable ideal. -/
theorem zeroLocus_stableCore_vanishingIdeal {Z : Set (PrimeSpectrum A)}
    (hZ : IsClosed Z)
    (hZG : comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H) ⁻¹' Z ⊆
      comap (coactAlgHom R H A : A →+* A ⊗[R] H) ⁻¹' Z) :
    zeroLocus (stableCore R H (vanishingIdeal Z) : Set A) = Z := by
  have h : zeroLocus (vanishingIdeal Z : Set A) = Z := by
    rw [zeroLocus_vanishingIdeal_eq_closure, hZ.closure_eq]
  refine Set.Subset.antisymm ?_
    (h.symm.subset.trans (zeroLocus_anti_mono (SetLike.coe_subset_coe.2 (stableCore_le _))))
  rw [zeroLocus_stableCore, h]
  exact closure_minimal (Set.image_subset_iff.2 hZG) hZ

end ZeroLocus

section OrbitClosure

open PrimeSpectrum

variable {R H A : Type*} [CommRing R] [CommSemiring H] [Bialgebra R H] [CommRing A] [Algebra R A]
  [ComoduleAlgebra R H A]

/-- **Orbit closures.** For flat `H`, the zero locus of the stable core of the prime ideal of a
point `x` is the closure of the orbit of `x`, the image of `{x} × G` under the action. The point `x`
need not be closed. -/
theorem zeroLocus_stableCore_asIdeal [Module.Flat R H] (x : PrimeSpectrum A) :
    zeroLocus (stableCore R H x.asIdeal : Set A) =
      closure (comap (coactAlgHom R H A : A →+* A ⊗[R] H) ''
        (comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H) ⁻¹' {x})) := by
  -- `A ⊗[R] H` is flat over `A`, so going down holds and the projection is generalizing.
  have hg : GeneralizingMap
      (comap (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H)) := by
    rw [← Algebra.TensorProduct.algebraMap_eq_includeLeftRingHom (R := R)]
    exact Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.1 inferInstance
  rw [zeroLocus_stableCore, ← PrimeSpectrum.closure_singleton,
    hg.preimage_closure_singleton (continuous_comap _), closure_image_closure (continuous_comap _)]

end OrbitClosure

end TauCeti.ComoduleAlgebra
