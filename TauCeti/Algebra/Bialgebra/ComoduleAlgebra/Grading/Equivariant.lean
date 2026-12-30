/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Quotient
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.RingTheory.GradedAlgebra.Homogenization

/-!
# Graded comodule algebras

Let `A` be an `H`-comodule algebra with a grading `𝒜` that the coaction preserves: the coaction
sends `𝒜 i` into the image of `𝒜 i ⊗ H` in `A ⊗ H`, which is `DirectSum.decomposeTensor 𝒜 H i`.
For the coordinate ring of an affine scheme with an action of an affine group, a grading by an
abelian group is an action of a diagonalizable group that commutes with the given action. The
example to keep in mind is the symmetric algebra of a comodule, with its grading by `ℕ`
(`TauCeti.ComoduleAlgebra.symmetricAlgebra_coact_mem_decomposeTensor`).

The homogeneous components of an invariant of `A` are then invariant, and the coaction of the
quotient of `A` by a homogeneous stable ideal preserves the induced grading. For flat `H`, the
largest homogeneous ideal contained in a stable ideal is such an ideal
(`Ideal.coact_mem_map_includeLeft_homogeneousCore`, in
`TauCeti.Algebra.Coalgebra.Comodule.Algebra.Grading`).

An equivariant algebra map `φ : A → B`, which need not be compatible with any grading of `B`,
reflects invariance of the elements of `𝒜 i` if it is injective on `𝒜 i`
(`TauCeti.Comodule.Hom.mem_fixedSubcomodule_of_injOn`). Hence if `𝒜` is a grading by `ℕ` and `φ` is
surjective, is injective on each `𝒜 i` and takes the value `1` at an element of degree one, then `φ`
maps the invariants of `A` onto those of `B`: the proof homogenizes a preimage. The statements on
`φ` require `H` to be flat.

## Main results

* `TauCeti.ComoduleAlgebra.isHomogeneous_coinvariants`: homogeneous components of invariants are
  invariant.
* `TauCeti.ComoduleAlgebra.quotient_coact_mem_decomposeTensor`: the coaction of a quotient
  preserves the image of a piece that the coaction preserves.
* `AlgHom.coinvariantsMap_surjective_of_mem_one`: lifting invariants by homogenization.
-/

public section

open scoped TensorProduct
open DirectSum

namespace TauCeti.ComoduleAlgebra

section Invariants

variable {ι R H A : Type*} [DecidableEq ι] [CommSemiring R] [Semiring H] [Bialgebra R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A] {𝒜 : ι → Submodule R A} [Decomposition 𝒜]

/-- **Homogeneous components of invariants are invariant**, if the coaction preserves the
decomposition of the comodule algebra. So the invariants of a graded comodule algebra are a graded
subalgebra. -/
theorem isHomogeneous_coinvariants
    (h𝒜 : ∀ i, ∀ x ∈ 𝒜 i, Comodule.coact (R := R) (C := H) x ∈ decomposeTensor 𝒜 H i) :
    SetLike.IsHomogeneous 𝒜 (coinvariants R H A) := fun i _ hx ↦
  mem_coinvariants_iff_mem_fixedSubcomodule.2 <| Comodule.decompose_mem_fixedSubcomodule 𝒜 h𝒜
    (mem_coinvariants_iff_mem_fixedSubcomodule.1 hx) i

end Invariants

section Quotient

variable {ι R H A : Type*} [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A] {𝒜 : ι → Submodule R A}

/-- **Quotients of graded comodule algebras.** If the coaction of `A` preserves the piece
`𝒜 i`, the coaction of the quotient of `A` by a stable ideal preserves the image of `𝒜 i`. If `𝒜` is
a grading and the ideal is homogeneous, these images grade the quotient
(`HomogeneousIdeal.quotientGrading`). -/
theorem quotient_coact_mem_decomposeTensor {i : ι}
    (h𝒜 : ∀ x ∈ 𝒜 i, Comodule.coact (R := R) (C := H) x ∈ decomposeTensor 𝒜 H i)
    (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (S := A ⊗[R] H) (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H))
    {x : A ⧸ I} (hx : x ∈ GradedAlgebra.quotientPiece 𝒜 I i) :
    letI := quotient I hI
    Comodule.coact (R := R) (C := H) x ∈
      decomposeTensor (GradedAlgebra.quotientPiece 𝒜 I) H i := by
  let := quotient I hI
  simp only [decomposeTensor_apply, LinearMap.rTensor_def] at h𝒜 ⊢
  let N : Subcomodule R H A := .ofSubmodule (𝒜 i) h𝒜
  let q := (Ideal.Quotient.mkₐ R I).toComoduleHom (quotient_coact_mk I hI)
  have hN : (N.map q).toSubmodule = GradedAlgebra.quotientPiece 𝒜 I i := by
    rw [Subcomodule.map_toSubmodule, Subcomodule.toSubmodule_carrier,
      Subcomodule.ofSubmodule_carrier, GradedAlgebra.quotientPiece_def]
    exact congrArg (Submodule.map · (𝒜 i)) (AlgHom.toComoduleHom_toLinearMap _ _)
  rw [← hN]
  exact (N.map q).coact_mem (Subcomodule.mem_toSubmodule.1 (hN ▸ hx))

end Quotient

section Map

variable {R H A B : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Module.Flat R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A]
  [Semiring B] [Algebra R B] [ComoduleAlgebra R H B] (φ : A →ₐ[R] B)
  (hφ : ∀ a : A, Comodule.coact (R := R) (C := H) (φ a) =
    Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
include hφ

/-- **Homogenizing invariants.** Let `H` be flat, let the coaction of `A` preserve a grading `𝒜` by
degrees in `ℕ`, and let `φ : A → B` be a surjective equivariant algebra map that is injective on
each `𝒜 i`. If `φ t = 1` for some `t` of degree one, then `φ` maps the invariants of `A` onto those
of `B`. -/
theorem _root_.AlgHom.coinvariantsMap_surjective_of_mem_one {𝒜 : ℕ → Submodule R A}
    [GradedAlgebra 𝒜]
    (h𝒜 : ∀ i, ∀ x ∈ 𝒜 i, Comodule.coact (R := R) (C := H) x ∈ decomposeTensor 𝒜 H i)
    (hi : ∀ i, Set.InjOn φ (𝒜 i)) {t : A} (ht : t ∈ 𝒜 1) (hφt : φ t = 1)
    (hs : Function.Surjective φ) : Function.Surjective (coinvariantsMap φ hφ) := fun b ↦ by
  obtain ⟨a, ha⟩ := hs b
  -- Multiply the components of `a` by powers of `t` to obtain a homogeneous preimage `p`.
  obtain ⟨n, p, hp, hφp⟩ := GradedAlgebra.exists_mem_grade_and_forall_map_eq_of_mem_one 𝒜 ht a
  have hpb : φ p = b := (hφp (φ : A →+* B) hφt).trans ha
  -- Since `φ` is injective on `𝒜 n`, it reflects the invariance of `p`.
  have hpinv := (φ.toComoduleHom hφ).mem_fixedSubcomodule_of_injOn (p := 𝒜 n) (m := p)
    (by simpa [Set.InjOn] using hi n) (by simpa only [decomposeTensor_apply] using h𝒜 n p hp)
    (by simpa [hpb] using mem_coinvariants_iff_mem_fixedSubcomodule.1 b.property)
  exact ⟨⟨p, mem_coinvariants_iff_mem_fixedSubcomodule.2 hpinv⟩,
    Subtype.ext ((coe_coinvariantsMap φ hφ _).trans hpb)⟩

end Map

end TauCeti.ComoduleAlgebra
