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
import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.RingTheory.GradedAlgebra.DecomposeTensor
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
quotient of `A` by a homogeneous stable ideal preserves the induced grading. For an equivariant
algebra map `φ : A → B` that need not be compatible with any grading of `B`, the largest homogeneous
ideal contained in the kernel of `φ` is stable, and `φ` reflects invariance of the elements of `𝒜 i`
if it is injective on `𝒜 i`. Hence if `𝒜` is a grading by `ℕ` and `φ` is surjective, is injective on
each `𝒜 i` and takes the value `1` at an element of degree one, then `φ` maps the invariants of `A`
onto those of `B`: the proof homogenizes a preimage. The statements on `φ` require `H` to be flat.

## Main results

* `TauCeti.ComoduleAlgebra.isHomogeneous_coinvariants`: homogeneous components of invariants are
  invariant.
* `TauCeti.ComoduleAlgebra.quotient_coact_mem_decomposeTensor`: the coaction of a quotient
  preserves the images of the pieces.
* `AlgHom.coact_mem_map_includeLeft_homogeneousCore_ker`: the homogeneous core of the kernel of an
  equivariant algebra map is stable.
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
    SetLike.IsHomogeneous 𝒜 (coinvariants R H A) := fun i x hx ↦ by
  rw [← SetLike.mem_coe, SetLike.mem_coe, mem_coinvariants_iff_mem_fixedSubcomodule] at hx ⊢
  exact Comodule.decompose_mem_fixedSubcomodule 𝒜 h𝒜 hx i

end Invariants

section Quotient

variable {ι R H A : Type*} [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A] {𝒜 : ι → Submodule R A}

/-- **Quotients of graded comodule algebras.** If the coaction of `A` preserves the family `𝒜`, the
coaction of the quotient of `A` by a stable ideal preserves the images of the `𝒜 i`. If the ideal is
homogeneous, these images grade the quotient (`HomogeneousIdeal.quotientGrading`). -/
theorem quotient_coact_mem_decomposeTensor
    (h𝒜 : ∀ i, ∀ x ∈ 𝒜 i, Comodule.coact (R := R) (C := H) x ∈ decomposeTensor 𝒜 H i)
    (I : Ideal A) [I.IsTwoSided]
    (hI : ∀ a ∈ I, Comodule.coact (R := R) (C := H) a ∈
      I.map (S := A ⊗[R] H) (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H))
    {i : ι} {x : A ⧸ I} (hx : x ∈ GradedAlgebra.quotientPiece 𝒜 I i) :
    letI := quotient I hI
    Comodule.coact (R := R) (C := H) x ∈
      decomposeTensor (GradedAlgebra.quotientPiece 𝒜 I) H i := by
  let := quotient I hI
  obtain ⟨a, ha, rfl⟩ := (GradedAlgebra.mem_quotientPiece_iff 𝒜 I).1 hx
  obtain ⟨z, hz⟩ := decomposeTensor_apply (ℳ := 𝒜) (N := H) ▸ h𝒜 i a ha
  rw [quotient_coact_mk, ← hz]
  clear hz
  induction z using TensorProduct.inductionOn with
  | tmul a h =>
    rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, Algebra.TensorProduct.map_tmul,
      Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
    exact DirectSum.tmul_mem_decomposeTensor (GradedAlgebra.mk_mem_quotientPiece 𝒜 I a.property) h
  | add y z hy hz => simpa only [map_add] using add_mem hy hz

end Quotient

section Map

variable {ι R H A B : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Module.Flat R H]
  [Semiring A] [Algebra R A] [ComoduleAlgebra R H A] {𝒜 : ι → Submodule R A}
  [Semiring B] [Algebra R B] [ComoduleAlgebra R H B] (φ : A →ₐ[R] B)
  (hφ : ∀ a : A, Comodule.coact (R := R) (C := H) (φ a) =
    Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
include hφ

/-- Let `φ : A → B` be an equivariant algebra map that is injective on `𝒜 i`, and let `a ∈ 𝒜 i`
have its coaction in the image of `𝒜 i ⊗ H`. If `φ a` is invariant, then so is `a`. The map `φ` need
not be injective on `A`; for an injective map see
`TauCeti.Comodule.Hom.mem_fixedSubcomodule_iff_of_injective`. -/
theorem _root_.AlgHom.mem_coinvariants_of_map_mem_coinvariants {i : ι} (hi : Set.InjOn φ (𝒜 i))
    {a : A} (ha : a ∈ 𝒜 i)
    (hcoact : Comodule.coact (R := R) (C := H) a ∈ decomposeTensor 𝒜 H i)
    (haφ : φ a ∈ coinvariants R H B) : a ∈ coinvariants R H A := by
  rw [decomposeTensor_apply] at hcoact
  obtain ⟨z, hz⟩ := hcoact
  have hinj : Function.Injective (φ.toLinearMap ∘ₗ (𝒜 i).subtype) := hi.injective
  have hza : z = (⟨a, ha⟩ : 𝒜 i) ⊗ₜ[R] 1 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := H) _ hinj
    rw [LinearMap.rTensor_comp_apply, hz]
    rw [mem_coinvariants, hφ, Algebra.TensorProduct.map_apply_eq_map] at haφ
    simpa [LinearMap.rTensor_def] using haφ
  rw [mem_coinvariants, ← hz, hza, LinearMap.rTensor_tmul, Submodule.subtype_apply]

/-- **Homogenizing invariants.** Let the coaction of `A` preserve a grading `𝒜` by degrees in `ℕ`,
and let `φ : A → B` be a surjective equivariant algebra map that is injective on each `𝒜 i`. If
`φ t = 1` for some `t` of degree one, then `φ` maps the invariants of `A` onto those of `B`. The
proof multiplies the components of a preimage by powers of `t` to make it homogeneous. -/
theorem _root_.AlgHom.coinvariantsMap_surjective_of_mem_one {𝒜 : ℕ → Submodule R A}
    [GradedAlgebra 𝒜]
    (h𝒜 : ∀ i, ∀ x ∈ 𝒜 i, Comodule.coact (R := R) (C := H) x ∈ decomposeTensor 𝒜 H i)
    (hi : ∀ i, Set.InjOn φ (𝒜 i)) {t : A} (ht : t ∈ 𝒜 1) (hφt : φ t = 1)
    (hs : Function.Surjective φ) : Function.Surjective (coinvariantsMap φ hφ) := fun b ↦ by
  obtain ⟨a, ha⟩ := hs b
  obtain ⟨n, p, hp, hφp⟩ := GradedAlgebra.exists_mem_grade_and_forall_map_eq_of_mem_one 𝒜 ht a
  have hpb : φ p = b := (hφp (φ : A →+* B) hφt).trans ha
  exact ⟨⟨p, φ.mem_coinvariants_of_map_mem_coinvariants hφ (hi n) hp (h𝒜 n p hp)
    (hpb ▸ b.property)⟩, Subtype.ext ((coe_coinvariantsMap φ hφ _).trans hpb)⟩

end Map

section HomogeneousCore

variable {ι R H A B : Type*} [CommRing R] [Semiring H] [Bialgebra R H] [Module.Flat R H]
  [Semiring A] [Algebra R A] [Comodule R H A] [Semiring B] [Algebra R B] [Comodule R H B]
  [DecidableEq ι] [AddMonoid ι] {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

/-- **The homogeneous core of the kernel of an equivariant map is stable.** Let the coaction of `A`
preserve the grading `𝒜`, and let `φ : A → B` be an equivariant algebra map. The largest homogeneous
ideal of `A` contained in the kernel of `φ` is stable under the coaction. The coactions need not be
multiplicative. -/
theorem _root_.AlgHom.coact_mem_map_includeLeft_homogeneousCore_ker (φ : A →ₐ[R] B)
    (hφ : ∀ a : A, Comodule.coact (R := R) (C := H) (φ a) =
      Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))
    (h𝒜 : ∀ i, ∀ x ∈ 𝒜 i, Comodule.coact (R := R) (C := H) x ∈ decomposeTensor 𝒜 H i)
    {a : A} (ha : a ∈ ((RingHom.ker (φ : A →+* B)).homogeneousCore 𝒜).toIdeal) :
    Comodule.coact (R := R) (C := H) a ∈
      ((RingHom.ker (φ : A →+* B)).homogeneousCore 𝒜).toIdeal.map
        (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) := by
  classical
  let : AddCommGroup H := Module.addCommMonoidToAddCommGroup R
  let : Ring A := Algebra.semiringToRing R
  let : Ring B := Algebra.semiringToRing R
  set J := (RingHom.ker (φ : A →+* B)).homogeneousCore 𝒜
  rw [← sum_support_decompose 𝒜 a, map_sum]
  refine sum_mem fun i _ ↦ ?_
  have hai : φ (decompose 𝒜 a i) = 0 :=
    Ideal.toIdeal_homogeneousCore_le 𝒜 _ (J.isHomogeneous i ha)
  obtain ⟨z, hz⟩ := decomposeTensor_apply (ℳ := 𝒜) (N := H) ▸ h𝒜 i _ (decompose 𝒜 a i).property
  have h0 : (φ.toLinearMap ∘ₗ (𝒜 i).subtype).rTensor H z = 0 := by
    have h := hφ (decompose 𝒜 a i)
    rw [hai, map_zero, Algebra.TensorProduct.map_apply_eq_map, ← hz] at h
    rw [LinearMap.rTensor_comp_apply]
    simpa [LinearMap.rTensor_def] using h.symm
  -- By flatness, the coaction of the component comes from `(𝒜 i ∩ ker φ) ⊗ H`.
  obtain ⟨w, rfl⟩ := (Module.Flat.rTensor_exact H (LinearMap.exact_subtype_ker_map _) z).1 h0
  rw [← hz]
  clear hz h0
  induction w using TensorProduct.inductionOn with
  | tmul x h =>
    have hx : ((x : 𝒜 i) : A) ∈ J.toIdeal :=
      Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨i, (x : 𝒜 i).property⟩ x.property
    have h1 := Ideal.mul_mem_left _ ((1 : A) ⊗ₜ[R] h) (Ideal.mem_map_of_mem
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H) hx)
    simpa using h1
  | add y z hy hz => simpa only [map_add] using add_mem hy hz

end HomogeneousCore

end TauCeti.ComoduleAlgebra
