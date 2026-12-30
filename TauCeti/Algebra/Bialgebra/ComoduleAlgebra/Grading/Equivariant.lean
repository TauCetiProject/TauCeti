/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Quotient
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced
import TauCeti.Algebra.Coalgebra.Subcomodule.Lattice
import TauCeti.Algebra.TensorProduct.MapLinear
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
quotient of `A` by a homogeneous stable ideal preserves the induced grading. The largest homogeneous
ideal contained in a stable ideal, for instance in the kernel of an equivariant algebra map, is
stable. An equivariant algebra map `φ : A → B`, which need not be compatible with any grading of
`B`, reflects invariance of the elements of `𝒜 i` if it is injective on `𝒜 i`. Hence if `𝒜` is a
grading by `ℕ` and `φ` is surjective, is injective on each `𝒜 i` and takes the value `1` at an
element of degree one, then `φ` maps the invariants of `A` onto those of `B`: the proof homogenizes
a preimage. The statements on homogeneous cores and on `φ` require `H` to be flat.

## Main results

* `TauCeti.ComoduleAlgebra.isHomogeneous_coinvariants`: homogeneous components of invariants are
  invariant.
* `TauCeti.ComoduleAlgebra.quotient_coact_mem_decomposeTensor`: the coaction of a quotient
  preserves the image of a piece that the coaction preserves.
* `Ideal.coact_mem_map_includeLeft_homogeneousCore`: the homogeneous core of a stable ideal is
  stable.
* `AlgHom.mem_coinvariants_of_map_mem_coinvariants`: an equivariant map that is injective on a piece
  reflects invariance of the elements of that piece.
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

variable {ι R H A B : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Module.Flat R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A] {𝒜 : ι → Submodule R A}
  [Semiring B] [Algebra R B] [ComoduleAlgebra R H B] (φ : A →ₐ[R] B)
  (hφ : ∀ a : A, Comodule.coact (R := R) (C := H) (φ a) =
    Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
include hφ

/-- Let `H` be flat, let `φ : A → B` be an equivariant algebra map that is injective on `𝒜 i`, and
let `a` be an element whose coaction lies in the image of `𝒜 i ⊗ H`, so that `a ∈ 𝒜 i`. If `φ a` is
invariant, then so is `a`. The map `φ` need not be injective on `A`; for an injective map see
`TauCeti.Comodule.Hom.mem_fixedSubcomodule_iff_of_injective`. -/
theorem _root_.AlgHom.mem_coinvariants_of_map_mem_coinvariants {i : ι} (hi : Set.InjOn φ (𝒜 i))
    {a : A} (h𝒜 : Comodule.coact (R := R) (C := H) a ∈ decomposeTensor 𝒜 H i)
    (haφ : φ a ∈ coinvariants R H B) : a ∈ coinvariants R H A := by
  rw [decomposeTensor_apply] at h𝒜
  obtain ⟨t, ht⟩ := h𝒜
  -- The counit projection of `𝒜 i ⊗ H` takes values in `𝒜 i`, and it sends `coact a` to `a`.
  have ha : a ∈ 𝒜 i := by
    have e := LinearMap.congr_fun (Comodule.cofreeCounit_comp_rTensor (C := H) (𝒜 i).subtype) t
    simp only [LinearMap.comp_apply, ht, Comodule.cofreeCounit_def, LinearEquiv.coe_toLinearMap,
      Comodule.rid_lTensor_counit_coact] at e
    exact e ▸ Subtype.property _
  -- By flatness, `φ ⊗ id` is injective on `𝒜 i ⊗ H`, and it identifies `t` with `a ⊗ 1`.
  have ht' : t = ⟨a, ha⟩ ⊗ₜ[R] 1 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (φ.toLinearMap ∘ₗ (𝒜 i).subtype)
      fun x y h ↦ Subtype.ext (hi x.property y.property h)
    rw [LinearMap.rTensor_comp_apply, ht, LinearMap.rTensor_tmul]
    simpa [Algebra.TensorProduct.map_apply_eq_map, LinearMap.rTensor_def] using
      (hφ a).symm.trans (mem_coinvariants.1 haφ)
  rw [mem_coinvariants, ← ht, ht', LinearMap.rTensor_tmul, Submodule.subtype_apply]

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
  exact ⟨⟨p, φ.mem_coinvariants_of_map_mem_coinvariants hφ (hi n) (h𝒜 n p hp)
    (hpb ▸ b.property)⟩, Subtype.ext ((coe_coinvariantsMap φ hφ _).trans hpb)⟩

end Map

section HomogeneousCore

variable {ι R H A : Type*} [CommRing R] [Semiring H] [Algebra R H] [Coalgebra R H]
  [Module.Flat R H] [Semiring A] [Algebra R A] [Comodule R H A] [DecidableEq ι] [AddMonoid ι]
  {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

/-- **The homogeneous core of a stable ideal is stable.** If `H` is flat and the coaction of `A`
preserves the grading `𝒜`, the largest homogeneous ideal of `A` contained in a stable left ideal `I`
is stable under the coaction. The coaction need not be multiplicative. For the kernel of an
equivariant map see `AlgHom.coact_mem_map_includeLeft_ker`. -/
theorem _root_.Ideal.coact_mem_map_includeLeft_homogeneousCore (I : Ideal A)
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H))
    (h𝒜 : ∀ i, ∀ x ∈ 𝒜 i, Comodule.coact (R := R) (C := H) x ∈ decomposeTensor 𝒜 H i)
    {a : A} (ha : a ∈ (I.homogeneousCore 𝒜).toIdeal) :
    Comodule.coact (R := R) (C := H) a ∈
      (I.homogeneousCore 𝒜).toIdeal.map
        (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) := by
  simp only [decomposeTensor_apply, LinearMap.rTensor_def] at h𝒜
  -- The core is the sum of the subcomodules `𝒜 i ∩ I`.
  let J := I.toSubcomodule hI
  let N (i : ι) : Subcomodule R H A := .ofSubmodule (𝒜 i) (h𝒜 i)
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

end HomogeneousCore

end TauCeti.ComoduleAlgebra
