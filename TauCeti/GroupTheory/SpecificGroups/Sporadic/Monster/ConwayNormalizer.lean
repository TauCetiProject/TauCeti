/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Monster.ConwayAut
public import TauCeti.InformationTheory.Coding.Binary.CodeLoop.DiagonalExtension.StandardAut
public import TauCeti.RepresentationTheory.InvariantForm.Normalizer
import TauCeti.InformationTheory.Coding.Binary.CodeLoop.DiagonalExtension.Twist

/-!
# The group of shape `2^{1+24}.Co₁` on the module `4096_x`

Conway's group `Q_x`, the diagonal extension of the Parker loop, is an extraspecial group of order
`2 ^ 25`, and its monomial representation `ρ` on the functions on the extended binary Golay code
is the module `4096_x`: a faithful absolutely irreducible representation of degree `2 ^ 12`, over
any field `k` of characteristic not two, preserving the standard bilinear form
`∑ c, f₁ c * f₂ c`. The automorphisms of `Q_x` that induce on its quotient by the centre, the
Leech lattice modulo two, the action of an element of the first Conway group form the group
`TauCeti.BinaryGolay.conwayAut` of shape `2^24.Co₁`.

This file studies the group `TauCeti.BinaryGolay.conwayNormalizer` of the invertible operators
`T` on `4096_x` that preserve the standard bilinear form, normalize the image of `Q_x`, and induce
on `Q_x` an automorphism `α` above `Co₁`, the one with `ρ (α g) = T ρ(g) T⁻¹`. Throughout, `k` is
a field of characteristic not two.

* Every automorphism of `Q_x` above `Co₁` is induced by such an operator
  (`TauCeti.BinaryGolay.conwayNormalizerAutHom_surjective`). Every automorphism of `Q_x` is
  induced by a similitude of the form; that the similitude can be taken to be an isometry uses
  that `Co₁` is perfect.
* The operator is determined up to a sign (`TauCeti.BinaryGolay.ker_conwayNormalizerAutHom`), so
  the group is a double cover of the group of the automorphisms above `Co₁`, of order
  `2 ^ 25 * |Co₁|` (`TauCeti.BinaryGolay.natCard_conwayNormalizer`).
* The group maps onto `Co₁` (`TauCeti.BinaryGolay.conwayNormalizerHom`,
  `TauCeti.BinaryGolay.conwayNormalizerHom_surjective`), and the kernel is the image of `Q_x`
  (`TauCeti.BinaryGolay.ker_conwayNormalizerHom`): the operator `-1` is the image of the central
  element `x_{-1}`. Hence the group is an extension of `Co₁` by the extraspecial group `Q_x`, a
  group of shape `2^{1+24}.Co₁`.
* The group contains the operators of the standard automorphisms of the Parker loop
  (`TauCeti.BinaryGolay.asGroupHom_standardAutRepresentation_mem_conwayNormalizer`), which lie
  above the coordinate permutations in `Co₁`.

In Conway's construction of the Monster, the centralizer `2^{1+24}.Co₁` of an involution acts on
the tensor product of `4096_x` with the `24`-dimensional space of the Leech lattice, an element
acting through an operator of the group of this file paired with an isometry of the Leech lattice
above the same element of `Co₁`; the two signs cancel. That construction is not carried out in
this file.

## Main definitions

* `TauCeti.BinaryGolay.conwayNormalizer`: the group of the isometries of `4096_x` normalizing the
  image of `Q_x` above `Co₁`.
* `TauCeti.BinaryGolay.conwayNormalizerAutHom`: the homomorphism from that group to the group of
  the automorphisms of `Q_x` above `Co₁`.
* `TauCeti.BinaryGolay.conwayNormalizerHom`: the homomorphism from that group to `Co₁`.

## Main results

* `TauCeti.BinaryGolay.conwayNormalizerAutHom_surjective`: every automorphism of `Q_x` above
  `Co₁` is induced by an isometry of `4096_x`.
* `TauCeti.BinaryGolay.ker_conwayNormalizerAutHom`: the isometries inducing the trivial
  automorphism are `1` and `-1`.
* `TauCeti.BinaryGolay.natCard_conwayNormalizer`: the group has order `2 ^ 25 * |Co₁|`.
* `TauCeti.BinaryGolay.conwayNormalizerHom_surjective`,
  `TauCeti.BinaryGolay.ker_conwayNormalizerHom`: the homomorphism to `Co₁` is onto, with kernel
  the image of `Q_x`.
* `TauCeti.BinaryGolay.conwayNormalizerHom_standardAutRepresentation`: the operator of a standard
  automorphism of the loop lies above the coordinate permutation in `Co₁`.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math.
  **79** (1985), 513–540.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  §2.1.
-/

public section

namespace TauCeti.BinaryGolay

open BinaryCode CodeLoop DiagonalExtension Sporadic Matrix

variable (k : Type*) [Field k] [NeZero (2 : k)] (θ : LoopFactorSet code)

/-- **The group of shape `2^{1+24}.Co₁` on the module `4096_x`**: the invertible operators on the
functions on the extended binary Golay code that preserve the standard bilinear form, normalize
the image of Conway's group `Q_x` under its monomial representation, and induce on `Q_x` an
automorphism above the first Conway group (`TauCeti.BinaryGolay.mem_conwayNormalizer_iff`). -/
noncomputable def conwayNormalizer : Subgroup ((code → k) →ₗ[k] (code → k))ˣ :=
  letI := Fintype.ofFinite code
  (representation k θ).isometryNormalizer
    (representation_injective k θ) (dotProductBilin k k) (conwayAut θ)

/-- The group `TauCeti.BinaryGolay.conwayNormalizer` is the group of the isometries of the
standard bilinear form that normalize the image of the monomial representation of `Q_x` above the
group of the automorphisms of `Q_x` above `Co₁`. -/
theorem conwayNormalizer_def :
    conwayNormalizer k θ =
      letI := Fintype.ofFinite code
      (representation k θ).isometryNormalizer
        (representation_injective k θ) (dotProductBilin k k) (conwayAut θ) :=
  (rfl)

variable {k θ}

/-- An invertible operator `T` on `4096_x` lies in the group `2^{1+24}.Co₁` exactly when it
preserves the standard bilinear form and intertwines the monomial representation `ρ` of `Q_x`
with its twist `ρ ∘ α` by an automorphism `α` of `Q_x` above `Co₁`. -/
theorem mem_conwayNormalizer_iff {T : ((code → k) →ₗ[k] (code → k))ˣ} :
    T ∈ conwayNormalizer k θ ↔
      letI := Fintype.ofFinite code
      (∀ f₁ f₂ : code → k, (T : (code → k) →ₗ[k] (code → k)) f₁ ⬝ᵥ
        (T : (code → k) →ₗ[k] (code → k)) f₂ = f₁ ⬝ᵥ f₂) ∧
      ∃ α ∈ conwayAut θ, ∀ g, representation k θ (α g) *
        (T : (code → k) →ₗ[k] (code → k)) =
          (T : (code → k) →ₗ[k] (code → k)) * representation k θ g := by
  rw [conwayNormalizer_def, Representation.mem_isometryNormalizer_iff, BilinForm.isIsometry_iff]
  rfl

/-! ### The automorphism of `Q_x` induced by an operator -/

variable (k θ) in
/-- **The automorphism of `Q_x` induced by an operator of the group `2^{1+24}.Co₁`**: the
homomorphism to the group of the automorphisms of `Q_x` above `Co₁` sending an operator `T` to
the automorphism `α` with `ρ (α g) = T ρ(g) T⁻¹`, for the monomial representation `ρ` of `Q_x`
(`TauCeti.BinaryGolay.conwayNormalizerAutHom_eq_iff`). -/
noncomputable def conwayNormalizerAutHom : conwayNormalizer k θ →* conwayAut θ :=
  letI := Fintype.ofFinite code
  (representation k θ).isometryNormalizerHom
    (representation_injective k θ) (dotProductBilin k k) (conwayAut θ)

/-- The automorphism of `Q_x` induced by an operator `T` of the group `2^{1+24}.Co₁` is the
unique automorphism `α` such that `T` intertwines the monomial representation `ρ` with
`ρ ∘ α`. -/
theorem conwayNormalizerAutHom_eq_iff {T : conwayNormalizer k θ} {α : conwayAut θ} :
    conwayNormalizerAutHom k θ T = α ↔
      ∀ g, representation k θ ((α : MulAut (DiagonalExtension θ)) g) *
        ((T : ((code → k) →ₗ[k] (code → k))ˣ) : (code → k) →ₗ[k] (code → k)) =
          ((T : ((code → k) →ₗ[k] (code → k))ˣ) : (code → k) →ₗ[k] (code → k)) *
            representation k θ g :=
  Representation.isometryNormalizerHom_eq_iff

/-- The automorphism `α` of `Q_x` induced by an operator `T` of the group `2^{1+24}.Co₁`
satisfies `ρ (α g) T = T ρ(g)`, for the monomial representation `ρ` of `Q_x`. -/
@[simp]
theorem representation_conwayNormalizerAutHom_apply_mul (T : conwayNormalizer k θ)
    (g : DiagonalExtension θ) :
    representation k θ
        ((conwayNormalizerAutHom k θ T : MulAut (DiagonalExtension θ)) g) *
        ((T : ((code → k) →ₗ[k] (code → k))ˣ) : (code → k) →ₗ[k] (code → k)) =
      ((T : ((code → k) →ₗ[k] (code → k))ˣ) : (code → k) →ₗ[k] (code → k)) *
        representation k θ g :=
  conwayNormalizerAutHom_eq_iff.mp rfl g

variable (k θ) in
/-- **Every automorphism of `Q_x` above `Co₁` is induced by an isometry of `4096_x`**: the
homomorphism `TauCeti.BinaryGolay.conwayNormalizerAutHom` is onto the group of the automorphisms
of `Q_x` above `Co₁`. Every automorphism of `Q_x` is induced by a similitude of the standard
bilinear form; the similitude can be taken to be an isometry because `Co₁` is perfect. -/
theorem conwayNormalizerAutHom_surjective :
    Function.Surjective (conwayNormalizerAutHom k θ) :=
  letI := Fintype.ofFinite code
  (Representation.isInvariantForm_iff.mpr <|
    representation_dotProduct_representation k θ).isometryNormalizerHom_surjective
      (dotProductBilin_isPerfPair k code).nondegenerate.1.ne_zero
      (isAbsolutelyIrreducible_representation k θ)
      (fun α _ ↦ normalizerHom_representation_surjective k θ α)
      (conwayAut_le_commutator_sup_range_conj θ)

variable (k θ) in
/-- **An operator of the group `2^{1+24}.Co₁` is determined up to a sign by the automorphism of
`Q_x` it induces**: the operators of the group inducing the trivial automorphism are `1` and
`-1`. -/
theorem ker_conwayNormalizerAutHom :
    (conwayNormalizerAutHom k θ).ker =
      (Subgroup.zpowers (-1 : ((code → k) →ₗ[k] (code → k))ˣ)).subgroupOf
        (conwayNormalizer k θ) :=
  letI := Fintype.ofFinite code
  (Representation.isInvariantForm_iff.mpr <|
    representation_dotProduct_representation k θ).ker_isometryNormalizerHom
      (dotProductBilin_isPerfPair k code).nondegenerate.1.ne_zero
      (isAbsolutelyIrreducible_representation k θ)

variable (k θ) in
/-- **The group of shape `2^{1+24}.Co₁` on `4096_x` has order `2 ^ 25 * |Co₁|`**, which is
`139511839126336328171520000`: it is a double cover of the group of the automorphisms of `Q_x`
above `Co₁`, of order `2 ^ 24 * |Co₁|`. -/
theorem natCard_conwayNormalizer :
    Nat.card (conwayNormalizer k θ) = 139511839126336328171520000 :=
  letI := Fintype.ofFinite code
  ((Representation.isInvariantForm_iff.mpr <|
    representation_dotProduct_representation k θ).natCard_isometryNormalizer
      (dotProductBilin_isPerfPair k code).nondegenerate.1.ne_zero
      (isAbsolutelyIrreducible_representation k θ)
      (fun α _ ↦ normalizerHom_representation_surjective k θ α)
      (conwayAut_le_commutator_sup_range_conj θ)).trans (by rw [natCard_conwayAut])

/-! ### The operators of `Q_x` -/

variable (k) in
/-- The operators of Conway's group `Q_x` on `4096_x` lie in the group `2^{1+24}.Co₁`. -/
theorem asGroupHom_representation_mem_conwayNormalizer (g : DiagonalExtension θ) :
    (representation k θ).asGroupHom g ∈ conwayNormalizer k θ :=
  letI := Fintype.ofFinite code
  (Representation.isInvariantForm_iff.mpr <|
    representation_dotProduct_representation k θ).asGroupHom_mem_isometryNormalizer
      (conj_mem_conwayAut θ g)

variable (k) in
/-- The operator of an element `g` of `Q_x` induces on `Q_x` the conjugation by `g`. -/
@[simp]
theorem conwayNormalizerAutHom_asGroupHom_representation (g : DiagonalExtension θ) :
    conwayNormalizerAutHom k θ ⟨_, asGroupHom_representation_mem_conwayNormalizer k g⟩ =
      ⟨MulAut.conj g, conj_mem_conwayAut θ g⟩ :=
  letI := Fintype.ofFinite code
  (Representation.isInvariantForm_iff.mpr <|
    representation_dotProduct_representation k θ).isometryNormalizerHom_asGroupHom
      (conj_mem_conwayAut θ g)

/-! ### The homomorphism onto `Co₁` -/

variable (k θ) in
/-- **The homomorphism from the group `2^{1+24}.Co₁` on `4096_x` to `Co₁`**: an operator `T` is
sent to the element of `Co₁` below the automorphism of `Q_x` induced by `T`. -/
noncomputable def conwayNormalizerHom : conwayNormalizer k θ →* Co1 :=
  (conwayAutHom θ).comp (conwayNormalizerAutHom k θ)

/-- The element of `Co₁` below an operator of the group `2^{1+24}.Co₁` is the element below the
automorphism of `Q_x` induced by the operator. -/
theorem conwayNormalizerHom_apply (T : conwayNormalizer k θ) :
    conwayNormalizerHom k θ T = conwayAutHom θ (conwayNormalizerAutHom k θ T) :=
  (rfl)

variable (k θ) in
/-- **Every element of `Co₁` is below an operator of the group `2^{1+24}.Co₁` on `4096_x`.** -/
theorem conwayNormalizerHom_surjective : Function.Surjective (conwayNormalizerHom k θ) :=
  (conwayAutHom_surjective θ).comp (conwayNormalizerAutHom_surjective k θ)

variable (k θ) in
/-- **The kernel of the homomorphism to `Co₁` is the image of `Q_x`**: an operator of the group
`2^{1+24}.Co₁` on `4096_x` is above the identity of `Co₁` exactly when it is the operator of an
element of `Q_x`. Such an operator induces an inner automorphism of `Q_x`, so it is the operator
of an element of `Q_x` up to a sign, and `-1` is the operator of the central element `x_{-1}`. -/
theorem ker_conwayNormalizerHom :
    (conwayNormalizerHom k θ).ker =
      (representation k θ).asGroupHom.range.subgroupOf
        (conwayNormalizer k θ) := by
  let _ : Fintype code := Fintype.ofFinite code
  have hz : representation k θ (ofLoop (-1)) = -1 :=
    LinearMap.ext fun f ↦ representation_ofLoop_neg_one k θ f
  ext T
  exact conwayAutHom_eq_one_iff.trans
    ((Representation.isInvariantForm_iff.mpr <|
    representation_dotProduct_representation k θ).isometryNormalizerHom_mem_range_conj_iff
        (dotProductBilin_isPerfPair k code).nondegenerate.1.ne_zero
        (isAbsolutelyIrreducible_representation k θ) hz)

/-! ### The operators of the standard automorphisms -/

variable (k) in
/-- **The operators of the standard automorphisms of the Parker loop lie in the group
`2^{1+24}.Co₁`**: Conway's elements `x_π` act on `4096_x` by isometries normalizing the image of
`Q_x`. -/
theorem asGroupHom_standardAutRepresentation_mem_conwayNormalizer (p : standardAut θ) :
    (standardAutRepresentation k θ).asGroupHom p ∈ conwayNormalizer k θ :=
  letI := Fintype.ofFinite code
  mem_conwayNormalizer_iff.mpr
    ⟨standardAutRepresentation_dotProduct_standardAutRepresentation k p, _,
      toMulAut_mem_conwayAut p, fun g ↦ (standardAutRepresentation_mul_representation k p g).symm⟩

variable (k) in
/-- The operator of a standard automorphism `p` of the Parker loop induces on `Q_x` the
automorphism given by `p`. -/
@[simp]
theorem conwayNormalizerAutHom_standardAutRepresentation (p : standardAut θ) :
    conwayNormalizerAutHom k θ
        ⟨_, asGroupHom_standardAutRepresentation_mem_conwayNormalizer k p⟩ =
      ⟨_, toMulAut_mem_conwayAut p⟩ :=
  conwayNormalizerAutHom_eq_iff.mpr
    fun g ↦ (standardAutRepresentation_mul_representation k p g).symm

variable (k) in
/-- The element of `Co₁` below the operator of a standard automorphism of the Parker loop above
the coordinate permutation `σ` is the coordinate permutation `π_σ`. -/
theorem conwayNormalizerHom_standardAutRepresentation (p : standardAut θ) :
    conwayNormalizerHom k θ ⟨_, asGroupHom_standardAutRepresentation_mem_conwayNormalizer k p⟩ =
      (Co0.coordPermHom ((AdditiveCode.permutationAutToAddSubgroupMulEquiv
        BinaryGolay.code).symm p.val.2) : Co1) := by
  rw [conwayNormalizerHom_apply, conwayNormalizerAutHom_standardAutRepresentation,
    conwayAutHom_toMulAut]

end TauCeti.BinaryGolay
