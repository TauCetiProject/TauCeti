/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Capacity.HoferZehnder
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Codisc
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Cotangent
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift

/-!
# Descent of the capacity of the unit codisc bundle along finite coverings

Let `ρ : M → N` be a smooth local diffeomorphism which is a local isometry for continuous
Riemannian metrics on `M` and `N`, for instance a covering map with the lifted metric. Its
cotangent map `ρ̂ : T*M → T*N`, `(x, p) ↦ (ρ x, p ∘ (dρ_x)⁻¹)`
(`TauCeti.CotangentBundle.cotangentMap`), is a local symplectomorphism for the canonical
symplectic forms, it pulls the unit codisc bundle `D*N` back to `D*M`
(`TauCeti.CotangentBundle.preimage_cotangentMap_codiscBundle`), and it is cocompact when `ρ` is
(`TauCeti.CotangentBundle.tendsto_cotangentMap_cocompact`). So if `ρ` is surjective and cocompact
(for instance, a finite covering of a compact manifold), capacities do not decrease under
pullback along `ρ̂` (`TauCeti.SmoothTwoForm.IsNondegenerate.le_contractibleHZCapacity_preimage`),
and

`c°_HZ(D*N) ≤ c°_HZ(D*M)`

(`TauCeti.CotangentBundle.contractibleHZCapacity_codiscBundle_le`): finiteness of the capacity of
the unit codisc bundle of a finite cover gives finiteness downstairs (Barraud–Damian–Humilière–
Oancea, Remark 6.2).

## Main results

* `TauCeti.CotangentBundle.contractibleHZCapacity_codiscBundle_le`: the capacity of the unit codisc
  bundle does not increase under descent along a surjective cocompact local isometry, such as a
  finite Riemannian covering.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Remark 6.2.
* H. Hofer, E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  Section 4.1.
-/

public section

noncomputable section

open Bundle Filter Function
open scoped ContDiff Manifold

namespace TauCeti

namespace CotangentBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 0 F (fun y : N ↦ TangentSpace J y)] {ρ : M → N}

/-- **Descent of the capacity of the unit codisc bundle along finite coverings.** Let
`ρ : M → N` be a smooth local diffeomorphism which preserves the norms of tangent vectors for
continuous Riemannian metrics on `M` and `N`, which is surjective, and under which preimages of
compact sets lie in compact sets; for instance, a covering map of a compact manifold onto `N`,
with the lifted metric on `M`. Then `c°_HZ(D*N) ≤ c°_HZ(D*M)`: an admissible Hamiltonian for
`D*N` pulls back, along the cotangent map of `ρ`, to an admissible Hamiltonian for `D*M` with the
same maximum. In particular `c°_HZ(D*M) < ∞` implies `c°_HZ(D*N) < ∞`. -/
theorem contractibleHZCapacity_codiscBundle_le (hρ : IsLocalDiffeomorph I J ∞ ρ)
    (hnorm : ∀ x (v : TangentSpace I x), ‖mfderiv I J ρ x v‖ = ‖v‖)
    (hcpt : Tendsto ρ (cocompact M) (cocompact N)) (hsurj : Surjective ρ) :
    (symplecticForm J N).contractibleHZCapacity (codiscBundle J N) (codiscBundle J N) ≤
      (symplecticForm I M).contractibleHZCapacity (codiscBundle I M) (codiscBundle I M) := by
  have hd := hρ.isInvertible_mfderiv (by simp)
  have h := isSymplectic_symplecticForm.isNondegenerate.le_contractibleHZCapacity_preimage
    hρ.isLocalDiffeomorph_cotangentMap
    (mpullback_cotangentMap_symplecticForm hd hρ.contMDiff_cotangentMap)
    (tendsto_cotangentMap_cocompact hd hnorm hcpt) ((cotangentMap_surjective_iff hd).2 hsurj)
    (codiscBundle J N) (codiscBundle J N)
  rwa [preimage_cotangentMap_codiscBundle hd hnorm] at h

end CotangentBundle

end TauCeti
