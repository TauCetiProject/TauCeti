/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.Algebra.Coalgebra.Comodule.Algebra.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice

/-!
# Stable ideals of graded algebras with a coaction

Let `C` be a flat coalgebra over a commutative ring `R`, with an algebra structure, and let `A` be a
graded `R`-algebra with a coaction of `C` that preserves the grading. Neither the coaction nor the
comultiplication of `C` need be multiplicative. The largest homogeneous ideal contained in a stable
left ideal of `A`, for instance in the kernel of an algebra map that intertwines the coactions, is
stable.

For comodule algebras over a bialgebra with a grading that the coaction preserves, see
`TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Grading.Equivariant`.

## Main results

* `Ideal.coact_mem_map_includeLeft_homogeneousCore`: the homogeneous core of a stable ideal is
  stable.
-/

public section

open scoped TensorProduct
open DirectSum

namespace TauCeti

variable {ι R C A : Type*} [CommRing R] [Semiring C] [Algebra R C] [Coalgebra R C]
  [Module.Flat R C] [Semiring A] [Algebra R A] [Comodule R C A] [DecidableEq ι] [AddMonoid ι]
  {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

/-- **The homogeneous core of a stable ideal is stable.** If `C` is flat and the coaction of `A`
preserves the grading `𝒜`, the largest homogeneous ideal of `A` contained in a stable left ideal `I`
is stable under the coaction. The coaction need not be multiplicative. For the kernel of an
equivariant map see `AlgHom.coact_mem_map_includeLeft_ker`. -/
theorem _root_.Ideal.coact_mem_map_includeLeft_homogeneousCore (I : Ideal A)
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := C) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] C))
    (h𝒜 : ∀ i, ∀ x ∈ 𝒜 i, Comodule.coact (R := R) (C := C) x ∈ decomposeTensor 𝒜 C i)
    {a : A} (ha : a ∈ (I.homogeneousCore 𝒜).toIdeal) :
    Comodule.coact (R := R) (C := C) a ∈
      (I.homogeneousCore 𝒜).toIdeal.map
        (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] C) := by
  simp only [decomposeTensor_apply, LinearMap.rTensor_def] at h𝒜
  -- The core is the sum of the subcomodules `𝒜 i ∩ I`.
  let J := I.toSubcomodule hI
  let N (i : ι) : Subcomodule R C A := .ofSubmodule (𝒜 i) (h𝒜 i)
  let K (i : ι) := (J.comap (N i).subtype).map (N i).subtype
  have hK {i : ι} {x : A} : x ∈ K i ↔ x ∈ 𝒜 i ∧ x ∈ I := by
    simp [K, J, N, Subcomodule.mem_map, and_comm]
  refine (⨆ i, K i).coact_mem_map_includeLeft_of_toSubmodule_eq ?_ ha
  rw [Subcomodule.iSup_toSubmodule]
  refine le_antisymm (iSup_le fun i x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨hxi, hxI⟩ := hK.1 (Subcomodule.mem_toSubmodule.1 hx)
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨i, hxi⟩ hxI
  · classical
    rw [← sum_support_decompose 𝒜 x]
    exact sum_mem fun i _ ↦ Submodule.mem_iSup_of_mem i <| Subcomodule.mem_toSubmodule.2 <| hK.2
      ⟨(decompose 𝒜 x i).property,
        Ideal.toIdeal_homogeneousCore_le 𝒜 _ (HomogeneousIdeal.isHomogeneous _ i hx)⟩

end TauCeti
