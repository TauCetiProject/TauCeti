/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Orbit
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Stable.Orbit

/-!
# Orbit maps of unipotent groups have closed image

Let `G = Spec H` be a unipotent affine group over a field `k`, and let `A` be a commutative right
`H`-comodule algebra. So `G` acts on `X = Spec A`. We show that the orbit map `A → H` of a
rational point `q : A → k` of `X` has closed image on prime spectra. There is no finiteness
condition on `H` or `A`, and they need not be reduced.

The proof has two steps.

* The orbit closure `Z` of `q`, the closed subscheme cut out by the kernel of the orbit map,
  contains no smaller nonempty stable closed subscheme. A stable ideal that is larger than this
  kernel has nonzero image in `H`. This image is a subrepresentation of the regular representation,
  so it contains `1`, because `G` is unipotent. Hence the ideal contains `1`.
* So for every point `p` of `Z` the closure of the orbit of `p` is `Z`. Both orbits then contain the
  generic points of `Z`, so the orbit of `p` meets the orbit of `q`. The orbit of `q` is stable
  under translation, so it contains `p`. This step also works over every commutative ring, with
  the zero locus of the stable core of `p` in place of its orbit closure, see
  `TauCeti.ComoduleAlgebra.mem_range_comap_orbitAlgHom_of_zeroLocus_stableCore_eq`.

## Main results

* `TauCeti.unipotentCommHopfAlgProperty.eq_ker_orbitAlgHom_of_ker_le`: a proper stable ideal that
  contains the kernel of an orbit map is equal to it. Here `A` need not be commutative.
* `TauCeti.unipotentCommHopfAlgProperty.range_comap_orbitAlgHom`: the image of an orbit map on prime
  spectra is the zero locus of its kernel.

The statement about the orbit in the scheme `X` is
`TauCeti.unipotentCommHopfAlgProperty.hasClosedOrbit`, in
`TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.UnipotentOrbit`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 17.64, p. 374. Milne takes an algebraically closed
  field, a unipotent group variety and an affine scheme of finite type. He applies the fixed vector
  to the functions that vanish on the boundary of the orbit. The first step above uses a fixed
  vector in the same way, for an arbitrary stable ideal. The second step replaces the boundary by a
  comparison of generic points, and needs no finiteness.
-/

public section

open scoped TensorProduct

namespace TauCeti.unipotentCommHopfAlgProperty

open ComoduleAlgebra

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

/-- **The orbit closure of a rational point under a unipotent group has no proper nonempty stable
closed subscheme**: a proper stable ideal that contains the kernel of the orbit map `A → H` of
`q : A → k` is equal to this kernel. The comodule algebra `A` need not be commutative, and then the
statement is about left ideals. -/
theorem eq_ker_orbitAlgHom_of_ker_le {A : Type*} [Ring A] [Algebra k A] [ComoduleAlgebra k H A]
    {q : A →ₐ[k] k} {J : Ideal A}
    (hJ : ∀ a ∈ J, Comodule.coact (R := k) (C := H) a ∈
      J.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] H)) (hJ_ne : J ≠ ⊤)
    (hle : RingHom.ker (orbitAlgHom H q : A →+* H) ≤ J) :
    J = RingHom.ker (orbitAlgHom H q : A →+* H) := by
  let W := (J.toSubcomodule hJ).map (Comodule.matrixCoefficientHom (C := H) q.toLinearMap)
  have hmem (x : H) : x ∈ W ↔ ∃ a ∈ J, orbitAlgHom H q a = x := by
    simp [W, Subcomodule.mem_map, orbitAlgHom_apply]
  have hW : W = ⊥ := by
    by_contra h
    obtain ⟨a, ha, ha1⟩ := (hmem 1).mp (hH.one_mem_of_ne_bot h)
    have h1 : 1 - a ∈ J := hle (by simp [RingHom.mem_ker, ha1])
    exact hJ_ne ((Ideal.eq_top_iff_one J).mpr (by simpa using J.add_mem h1 ha))
  refine le_antisymm (fun a ha ↦ ?_) hle
  simpa [hW, RingHom.mem_ker] using (hmem _).mpr ⟨a, ha, rfl⟩

/-- **The image of the orbit map of a unipotent group is the zero locus of its kernel**: the map
`Spec H → Spec A` given by the orbit map `A → H` of `q : A → k` has closed image. No finiteness
condition on `H` or `A` is needed. -/
theorem range_comap_orbitAlgHom {A : Type*} [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
    (q : A →ₐ[k] k) :
    Set.range (PrimeSpectrum.comap (orbitAlgHom H q : A →+* H)) =
      PrimeSpectrum.zeroLocus (RingHom.ker (orbitAlgHom H q : A →+* H) : Set A) := by
  refine (subset_closure.trans (PrimeSpectrum.closure_range_comap _).le).antisymm fun p hp ↦ ?_
  have hJ := fun a (ha : a ∈ RingHom.ker (orbitAlgHom H q : A →+* H)) ↦
    (orbitAlgHom H q).coact_mem_map_includeLeft_ker (coact_orbitAlgHom q) ha
  have hcore := hH.eq_ker_orbitAlgHom_of_ker_le (coact_mem_map_includeLeft_stableCore _)
    (stableCore_eq_top_iff.not.mpr p.isPrime.ne_top)
    ((le_stableCore_iff hJ).mpr ((PrimeSpectrum.mem_zeroLocus _ _).mp hp))
  exact mem_range_comap_orbitAlgHom_of_zeroLocus_stableCore_eq (by rw [hcore])

end TauCeti.unipotentCommHopfAlgProperty
