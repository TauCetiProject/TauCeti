/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Enriques.NumericalLattice
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Graph
public import TauCeti.LinearAlgebra.IntegralLattice.PrimitiveEmbedding

/-!
# The K3 lattice and its Enriques involution

The second integral cohomology of a K3 surface, with its cup product, is the even unimodular
lattice `Λ = U³ ⊕ E₈(-1)²` of signature `(3, 19)`. This file builds the model

```text
Λ = U₀ ⊕ (U₁ ⊕ E₈(-1)) ⊕ (U₂ ⊕ E₈(-1)) = U ⊕ M ⊕ M,    M = U ⊕ E₈(-1),
```

(`TauCeti.IntegralLattice.k3Lattice`), where `M` is the Enriques lattice
`TauCeti.IntegralLattice.enriquesNumericalLattice`, together with the integral involution

```text
ι(u, m, m') = (-u, m', m)
```

(`TauCeti.IntegralLattice.k3EnriquesInvolution`). An involution of a K3 surface whose quotient is
an Enriques surface acts on `H²(X, ℤ)` in this way for a suitable marking.

The invariant vectors of `ι` are the `(0, m, m)` and the anti-invariant ones the `(u, m, -m)`.
Since `(m, m)² = 2 m²`, the invariant sublattice is the rescaling `S = M(2) = U(2) ⊕ E₈(-2)`, of
signature `(1, 9)`, and the anti-invariant sublattice is `T = U ⊕ M(2)`, of signature `(2, 10)`.
Both embeddings are primitive (`TauCeti.IntegralLattice.IsPrimitiveEmbedding`): a lattice vector
of the form `(0, m, m)` or `(u, m, -m)` already has `u` and `m` integral. Their discriminant groups
have order `2¹⁰`.

Over `ℚ` the two eigenspaces split `Λ`: `x = (x + ι x) / 2 + (x - ι x) / 2`
(`TauCeti.IntegralLattice.k3EnriquesEigenEquiv`), and this rational splitting is an isometry from
the orthogonal sum `S ⊕ T`. Integrally `S ⊕ T` is a proper sublattice of `Λ`
(`TauCeti.IntegralLattice.orthogonalSum_carrier_lt_transport_k3Lattice_carrier`): `(0, m, 0)` has
invariant part `(0, m/2, m/2)`. Transported along the splitting, `Λ` is an even unimodular
overlattice of `S ⊕ T` meeting each factor exactly in `S` and in `T`, so it is the lattice glued
from `S` and `T` along an anti-isometry of their discriminant forms
(`TauCeti.IntegralLattice.exists_transport_k3Lattice_eq_glueAlongDiscriminant`). In this form the
extension criterion `TauCeti.IntegralLattice.Isometry.existsUnique_glueAlongDiscriminant_iff`
applies to pairs of isometries of `S` and `T`, deciding which of them extend to `Λ`.

## Main definitions

* `TauCeti.IntegralLattice.k3Lattice`: the K3 lattice `U ⊕ M ⊕ M` with `M = U ⊕ E₈(-1)`.
* `TauCeti.IntegralLattice.k3EnriquesInvolution`: the integral involution `ι`.
* `TauCeti.IntegralLattice.k3EnriquesInvariantMap`: the embedding `m ↦ (0, m, m)` of `S = M(2)`.
* `TauCeti.IntegralLattice.k3EnriquesAntiInvariantMap`: the embedding `(u, m) ↦ (u, m, -m)` of
  `T = U ⊕ M(2)`.
* `TauCeti.IntegralLattice.k3EnriquesEigenEquiv`: the rational splitting `S_ℚ × T_ℚ ≃ Λ_ℚ`.

## Main results

* `TauCeti.IntegralLattice.isEven_k3Lattice`, `TauCeti.IntegralLattice.isUnimodular_k3Lattice`,
  `TauCeti.IntegralLattice.signature_k3Lattice`: `Λ` is even, unimodular, of signature `(3, 19)`.
* `TauCeti.IntegralLattice.orderOf_k3EnriquesInvolution`: `ι` has order two.
* `TauCeti.IntegralLattice.isPrimitiveEmbedding_k3EnriquesInvariantMap` and
  `TauCeti.IntegralLattice.isPrimitiveEmbedding_k3EnriquesAntiInvariantMap`: both eigenlattice
  embeddings are primitive.
* `TauCeti.IntegralLattice.k3EnriquesInvolution_apply_eq_self_iff` and
  `TauCeti.IntegralLattice.k3EnriquesInvolution_apply_eq_neg_iff`: their images are exactly the
  rational eigenspaces of `ι`, and
  `TauCeti.IntegralLattice.mem_carrier_and_k3EnriquesInvolution_apply_eq_self_iff` and
  `TauCeti.IntegralLattice.mem_carrier_and_k3EnriquesInvolution_apply_eq_neg_iff` identify the
  integral eigenlattices with `S` and `T`.
* `TauCeti.IntegralLattice.two_smul_k3EnriquesInvariantMap_k3EnriquesEigenEquiv_symm` and
  `TauCeti.IntegralLattice.two_smul_k3EnriquesAntiInvariantMap_k3EnriquesEigenEquiv_symm`: the
  eigenspace projections are `(1 + ι) / 2` and `(1 - ι) / 2`.
* `TauCeti.IntegralLattice.signature_smul_two_enriquesNumericalLattice` and
  `TauCeti.IntegralLattice.natCard_discriminantGroup_smul_two_enriquesNumericalLattice`, with
  their analogues for `T`: `S` and `T` have signatures `(1, 9)` and `(2, 10)` and discriminant
  groups of order `2¹⁰`.
* `TauCeti.IntegralLattice.orthogonalSum_carrier_lt_transport_k3Lattice_carrier`: `S ⊕ T` is a
  proper sublattice of `Λ`.
* `TauCeti.IntegralLattice.exists_transport_k3Lattice_eq_glueAlongDiscriminant`: `Λ` is the
  lattice glued from `S` and `T`.

## References

* D. Huybrechts, *Lectures on K3 surfaces*, Chapter 14, §0.3(vii) and §2.2.
* V. Gritsenko and K. Hulek, *Moduli of polarized Enriques surfaces*, §2.
-/

public section

open Module

namespace TauCeti.IntegralLattice

/-! ## The K3 lattice -/

/-- **The K3 lattice** `Λ = U ⊕ (U ⊕ E₈(-1)) ⊕ (U ⊕ E₈(-1))`, isometric to `U³ ⊕ E₈(-1)²`: the
orthogonal sum of the hyperbolic plane and two copies of the Enriques lattice
`enriquesNumericalLattice = U ⊕ E₈(-1)`. It is even, unimodular and of signature `(3, 19)`. -/
noncomputable def k3Lattice : IntegralLattice
    ((Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :=
  hyperbolicPlane.orthogonalSum (enriquesNumericalLattice.orthogonalSum enriquesNumericalLattice)

/-- The K3 lattice is the orthogonal sum `U ⊕ M ⊕ M` of the hyperbolic plane and two copies of
`M = U ⊕ E₈(-1)`. -/
theorem k3Lattice_def :
    k3Lattice = hyperbolicPlane.orthogonalSum
      (enriquesNumericalLattice.orthogonalSum enriquesNumericalLattice) :=
  (rfl)

/-- The carrier of the K3 lattice is `U ⊕ M ⊕ M`, coordinatewise. -/
@[simp]
theorem mem_k3Lattice_carrier_iff
    (x : (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    x ∈ k3Lattice.carrier ↔ x.1 ∈ hyperbolicPlane.carrier ∧
      x.2.1 ∈ enriquesNumericalLattice.carrier ∧ x.2.2 ∈ enriquesNumericalLattice.carrier := by
  rw [k3Lattice_def, orthogonalSum_carrier, Submodule.mem_prod, orthogonalSum_carrier,
    Submodule.mem_prod]

/-- The form of the K3 lattice is the sum of the forms of its three orthogonal summands. -/
@[simp]
theorem k3Lattice_form_apply
    (x y : (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    k3Lattice.form x y = hyperbolicPlane.form x.1 y.1 +
      (enriquesNumericalLattice.form x.2.1 y.2.1 + enriquesNumericalLattice.form x.2.2 y.2.2) := by
  rw [k3Lattice_def, orthogonalSum_form, LinearMap.BilinForm.prod_apply, orthogonalSum_form,
    LinearMap.BilinForm.prod_apply]

/-- The K3 lattice is even. -/
theorem isEven_k3Lattice : k3Lattice.IsEven := by
  rw [k3Lattice_def, isEven_orthogonalSum_iff, isEven_orthogonalSum_iff]
  exact ⟨isEven_hyperbolicPlane, isEven_enriquesNumericalLattice, isEven_enriquesNumericalLattice⟩

/-- The K3 lattice is unimodular. -/
theorem isUnimodular_k3Lattice : k3Lattice.IsUnimodular := by
  rw [k3Lattice_def, isUnimodular_orthogonalSum_iff, isUnimodular_orthogonalSum_iff]
  exact ⟨isUnimodular_hyperbolicPlane, isUnimodular_enriquesNumericalLattice,
    isUnimodular_enriquesNumericalLattice⟩

/-- The K3 lattice is nondegenerate. -/
instance instIsNondegenerateK3Lattice : k3Lattice.IsNondegenerate :=
  ⟨isUnimodular_k3Lattice.nondegenerate⟩

/-- The K3 lattice has signature `(3, 0, 19)`: positive index three and negative index
nineteen. -/
theorem signature_k3Lattice : k3Lattice.signature = (3, 0, 19) := by
  have hU := hyperbolicPlane_signature
  have hM := signature_enriquesNumericalLattice
  simp only [signature, Prod.mk.injEq] at hU hM
  simp [k3Lattice_def, signature_orthogonalSum, hU, hM]

/-- The K3 lattice has rank `22`. -/
theorem finrank_k3Lattice : finrank ℤ k3Lattice = 22 := by
  simp [finrank_carrier]

/-! ## The Enriques involution -/

/-- **The Enriques involution** `ι(u, m, m') = (-u, m', m)` of the K3 lattice `U ⊕ M ⊕ M`: minus
the identity on the first hyperbolic plane, and the exchange of the two copies of
`M = U ⊕ E₈(-1)`. -/
noncomputable def k3EnriquesInvolution : Isometry k3Lattice k3Lattice :=
  (Isometry.neg hyperbolicPlane).orthogonalSum (Isometry.orthogonalSumComm _ _)

/-- The Enriques involution negates the first coordinate and swaps the other two. -/
@[simp]
theorem k3EnriquesInvolution_apply
    (x : (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    k3EnriquesInvolution x = (-x.1, x.2.2, x.2.1) :=
  (Isometry.orthogonalSum_apply _ _ x).trans
    (by rw [Isometry.neg_apply, Isometry.orthogonalSumComm_apply])

/-- The Enriques involution is an involution. -/
theorem k3EnriquesInvolution_k3EnriquesInvolution
    (x : (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    k3EnriquesInvolution (k3EnriquesInvolution x) = x := by
  simp

/-- The Enriques involution squares to the identity in the orthogonal group of `Λ`. -/
@[simp]
theorem k3EnriquesInvolution_mul_self : k3EnriquesInvolution * k3EnriquesInvolution = 1 :=
  Isometry.ext fun x ↦ by rw [Isometry.mul_apply, Isometry.one_apply,
    k3EnriquesInvolution_k3EnriquesInvolution]

/-- The Enriques involution has order exactly two. -/
theorem orderOf_k3EnriquesInvolution : orderOf k3EnriquesInvolution = 2 := by
  refine orderOf_eq_prime (by rw [sq, k3EnriquesInvolution_mul_self]) fun h ↦ ?_
  have := congrArg (fun g : Isometry k3Lattice k3Lattice ↦ (g (1, 0, 0)).1 0) h
  norm_num at this

/-! ## The invariant and anti-invariant lattices -/

/-- The embedding `m ↦ (0, m, m)` of the invariant lattice `S = M(2) = U(2) ⊕ E₈(-2)` into the
K3 lattice, onto the diagonal of `M ⊕ M`. -/
noncomputable def k3EnriquesInvariantMap : ((Fin 2 → ℚ) × (Fin 8 → ℚ)) →ₗ[ℚ]
    (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ))) :=
  (0 : ((Fin 2 → ℚ) × (Fin 8 → ℚ)) →ₗ[ℚ] Fin 2 → ℚ).prod (LinearMap.id.prod LinearMap.id)

/-- The invariant embedding is `m ↦ (0, m, m)`. -/
@[simp]
theorem k3EnriquesInvariantMap_apply (m : (Fin 2 → ℚ) × (Fin 8 → ℚ)) :
    k3EnriquesInvariantMap m = (0, m, m) :=
  (rfl)

/-- The embedding `(u, m) ↦ (u, m, -m)` of the anti-invariant lattice
`T = U ⊕ M(2) = U ⊕ U(2) ⊕ E₈(-2)` into the K3 lattice, onto the first hyperbolic plane plus the
antidiagonal of `M ⊕ M`. -/
noncomputable def k3EnriquesAntiInvariantMap :
    ((Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ))) →ₗ[ℚ]
      (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ))) :=
  (LinearMap.fst ℚ _ _).prod ((LinearMap.snd ℚ _ _).prod (-LinearMap.snd ℚ _ _))

/-- The anti-invariant embedding is `(u, m) ↦ (u, m, -m)`. -/
@[simp]
theorem k3EnriquesAntiInvariantMap_apply (t : (Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ))) :
    k3EnriquesAntiInvariantMap t = (t.1, t.2, -t.2) :=
  (rfl)

/-- Vectors in the image of the invariant embedding are fixed by the Enriques involution. -/
theorem k3EnriquesInvolution_k3EnriquesInvariantMap (m : (Fin 2 → ℚ) × (Fin 8 → ℚ)) :
    k3EnriquesInvolution (k3EnriquesInvariantMap m) = k3EnriquesInvariantMap m := by
  simp

/-- Vectors in the image of the anti-invariant embedding are negated by the Enriques
involution. -/
theorem k3EnriquesInvolution_k3EnriquesAntiInvariantMap
    (t : (Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ))) :
    k3EnriquesInvolution (k3EnriquesAntiInvariantMap t) = -k3EnriquesAntiInvariantMap t := by
  simp

/-- The rational fixed vectors of the Enriques involution are exactly the image of the invariant
embedding. -/
theorem k3EnriquesInvolution_apply_eq_self_iff
    (x : (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    k3EnriquesInvolution x = x ↔ x ∈ LinearMap.range k3EnriquesInvariantMap := by
  obtain ⟨u, m, m'⟩ := x
  simp only [k3EnriquesInvolution_apply, LinearMap.mem_range, k3EnriquesInvariantMap_apply,
    Prod.mk.injEq, neg_eq_self]
  constructor
  · rintro ⟨rfl, rfl, -⟩
    exact ⟨m', rfl, rfl, rfl⟩
  · rintro ⟨m'', rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

/-- The rational vectors negated by the Enriques involution are exactly the image of the
anti-invariant embedding. -/
theorem k3EnriquesInvolution_apply_eq_neg_iff
    (x : (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    k3EnriquesInvolution x = -x ↔ x ∈ LinearMap.range k3EnriquesAntiInvariantMap := by
  obtain ⟨u, m, m'⟩ := x
  simp only [k3EnriquesInvolution_apply, LinearMap.mem_range, k3EnriquesAntiInvariantMap_apply,
    Prod.neg_mk, Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨(u, m), rfl, rfl, by simp [h]⟩
  · rintro ⟨t, rfl, rfl, rfl⟩
    exact ⟨rfl, (neg_neg t.2).symm⟩

/-- The invariant and anti-invariant embeddings have orthogonal images. -/
theorem k3Lattice_form_k3EnriquesInvariantMap_k3EnriquesAntiInvariantMap
    (m : (Fin 2 → ℚ) × (Fin 8 → ℚ)) (t : (Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ))) :
    k3Lattice.form (k3EnriquesInvariantMap m) (k3EnriquesAntiInvariantMap t) = 0 := by
  simp only [k3EnriquesInvariantMap_apply, k3EnriquesAntiInvariantMap_apply, k3Lattice_form_apply,
    map_zero, LinearMap.zero_apply, map_neg, add_neg_cancel, zero_add]

/-- The invariant embedding `m ↦ (0, m, m)` is a primitive embedding of
`S = M(2) = 2 • (U ⊕ E₈(-1))` into the K3 lattice. -/
theorem isPrimitiveEmbedding_k3EnriquesInvariantMap :
    IsPrimitiveEmbedding ((2 : ℤ) • enriquesNumericalLattice) k3Lattice k3EnriquesInvariantMap := by
  refine (isPrimitiveEmbedding_iff_forall_apply_mem_carrier_iff _ ?_ ?_).mpr fun m ↦ ?_
  · intro m m' h
    simpa using congrArg (fun x ↦ x.2.1) h
  · intro m m'
    simp only [k3EnriquesInvariantMap_apply, k3Lattice_form_apply, map_zero, zero_add, smul_form,
      LinearMap.smul_apply]
    norm_num [two_mul]
  · simp [smul_carrier]

/-- The anti-invariant embedding `(u, m) ↦ (u, m, -m)` is a primitive embedding of
`T = U ⊕ M(2)` into the K3 lattice. -/
theorem isPrimitiveEmbedding_k3EnriquesAntiInvariantMap :
    IsPrimitiveEmbedding (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))
      k3Lattice k3EnriquesAntiInvariantMap := by
  refine (isPrimitiveEmbedding_iff_forall_apply_mem_carrier_iff _ ?_ ?_).mpr fun t ↦ ?_
  · intro t t' h
    exact Prod.ext (congrArg (fun x ↦ x.1) h) (congrArg (fun x ↦ x.2.1) h)
  · intro t t'
    simp only [k3EnriquesAntiInvariantMap_apply, k3Lattice_form_apply, map_neg,
      LinearMap.neg_apply, neg_neg, orthogonalSum_form, LinearMap.BilinForm.prod_apply,
      smul_form, LinearMap.smul_apply]
    norm_num [two_mul]
  · simp [smul_carrier]

/-- **The invariant lattice of the Enriques involution is `U(2) ⊕ E₈(-2)`.** The lattice vectors
fixed by the Enriques involution are exactly the `(0, m, m)` with `m` in `M = U ⊕ E₈(-1)`, the
image of `S = M(2)` under the invariant embedding. -/
theorem mem_carrier_and_k3EnriquesInvolution_apply_eq_self_iff
    (x : (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    x ∈ k3Lattice.carrier ∧ k3EnriquesInvolution x = x ↔
      ∃ m ∈ enriquesNumericalLattice.carrier, k3EnriquesInvariantMap m = x := by
  rw [k3EnriquesInvolution_apply_eq_self_iff]
  constructor
  · rintro ⟨hx, m, rfl⟩
    exact ⟨m, (isPrimitiveEmbedding_k3EnriquesInvariantMap.apply_mem_carrier_iff m).mp hx, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨(isPrimitiveEmbedding_k3EnriquesInvariantMap.apply_mem_carrier_iff m).mpr hm, m, rfl⟩

/-- **The anti-invariant lattice of the Enriques involution is `U ⊕ U(2) ⊕ E₈(-2)`.** The lattice
vectors negated by the Enriques involution are exactly the `(u, m, -m)` with `u` in `U` and `m` in
`M = U ⊕ E₈(-1)`, the image of `T = U ⊕ M(2)` under the anti-invariant embedding. -/
theorem mem_carrier_and_k3EnriquesInvolution_apply_eq_neg_iff
    (x : (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    x ∈ k3Lattice.carrier ∧ k3EnriquesInvolution x = -x ↔
      ∃ t ∈ hyperbolicPlane.carrier.prod enriquesNumericalLattice.carrier,
        k3EnriquesAntiInvariantMap t = x := by
  rw [k3EnriquesInvolution_apply_eq_neg_iff]
  have h := isPrimitiveEmbedding_k3EnriquesAntiInvariantMap.apply_mem_carrier_iff
  simp only [orthogonalSum_carrier, smul_carrier] at h
  constructor
  · rintro ⟨hx, t, rfl⟩
    exact ⟨t, (h t).mp hx, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(h t).mpr ht, t, rfl⟩

/-- The difference between a K3 lattice vector and its image under the Enriques involution
comes from the anti-invariant lattice. -/
theorem exists_k3EnriquesAntiInvariantMap_eq_sub_k3EnriquesInvolution (c : k3Lattice) :
    ∃ t : hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice),
      k3EnriquesAntiInvariantMap t = (c : _) - k3EnriquesInvolution c := by
  have hmem : (c : _) - k3EnriquesInvolution c ∈ k3Lattice.carrier :=
    sub_mem c.property (k3EnriquesInvolution.apply_mem_carrier_iff _ |>.mpr c.property)
  have heig : k3EnriquesInvolution ((c : _) - k3EnriquesInvolution c) =
      -((c : _) - k3EnriquesInvolution c) := by
    simp [map_sub, neg_sub]
  obtain ⟨t, ht, he⟩ :=
    (mem_carrier_and_k3EnriquesInvolution_apply_eq_neg_iff _).mp ⟨hmem, heig⟩
  exact ⟨⟨t, by simpa [orthogonalSum_carrier, smul_carrier] using ht⟩, he⟩

/-- The invariant lattice `S = U(2) ⊕ E₈(-2)` has signature `(1, 0, 9)`. -/
theorem signature_smul_two_enriquesNumericalLattice :
    ((2 : ℤ) • enriquesNumericalLattice).signature = (1, 0, 9) := by
  rw [signature_smul_of_pos two_pos, signature_enriquesNumericalLattice]

/-- The anti-invariant lattice `T = U ⊕ U(2) ⊕ E₈(-2)` has signature `(2, 0, 10)`. -/
theorem signature_hyperbolicPlane_orthogonalSum_smul_two_enriquesNumericalLattice :
    (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice)).signature =
      (2, 0, 10) := by
  have hU := hyperbolicPlane_signature
  have hS := signature_smul_two_enriquesNumericalLattice
  simp only [signature, Prod.mk.injEq] at hU hS
  simp [signature_orthogonalSum, hU, hS]

/-- The discriminant group of the invariant lattice `S = U(2) ⊕ E₈(-2)` has order `2¹⁰`. -/
theorem natCard_discriminantGroup_smul_two_enriquesNumericalLattice :
    Nat.card ((2 : ℤ) • enriquesNumericalLattice).DiscriminantGroup = 2 ^ 10 := by
  rw [natCard_discriminantGroup, discriminant_smul,
    (isUnimodular_iff_discriminant_eq_one _).mp isUnimodular_enriquesNumericalLattice]
  simp [finrank_carrier]

/-- The discriminant group of the anti-invariant lattice `T = U ⊕ U(2) ⊕ E₈(-2)` has order
`2¹⁰`. -/
theorem natCard_discriminantGroup_hyperbolicPlane_orthogonalSum_smul_two_enriquesNumericalLattice :
    Nat.card (hyperbolicPlane.orthogonalSum
      ((2 : ℤ) • enriquesNumericalLattice)).DiscriminantGroup = 2 ^ 10 := by
  rw [natCard_discriminantGroup, discriminant_orthogonalSum, hyperbolicPlane_discriminant,
    one_mul, ← natCard_discriminantGroup,
    natCard_discriminantGroup_smul_two_enriquesNumericalLattice]

/-! ## The rational eigenspace splitting -/

/-- **The rational eigenspace splitting** `S_ℚ × T_ℚ ≃ Λ_ℚ`, `(m, (u, m')) ↦ (u, m + m', m - m')`,
the sum of the invariant and anti-invariant embeddings. Its inverse sends `x` to its two
eigencomponents `(x + ι x) / 2` and `(x - ι x) / 2`. -/
noncomputable def k3EnriquesEigenEquiv :
    (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) ≃ₗ[ℚ]
      (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ))) where
  toFun p := (p.2.1, p.1 + p.2.2, p.1 - p.2.2)
  map_add' p q := Prod.ext rfl (Prod.ext (add_add_add_comm ..) (add_sub_add_comm ..))
  map_smul' c p := by simp [smul_add, smul_sub]
  invFun x := ((2 : ℚ)⁻¹ • (x.2.1 + x.2.2), x.1, (2 : ℚ)⁻¹ • (x.2.1 - x.2.2))
  left_inv p := Prod.ext (by dsimp only; module) (Prod.ext rfl (by dsimp only; module))
  right_inv x := Prod.ext rfl (Prod.ext (by dsimp only; module) (by dsimp only; module))

/-- The splitting sends `(m, (u, m'))` to `(u, m + m', m - m')`. -/
@[simp]
theorem k3EnriquesEigenEquiv_apply
    (p : ((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    k3EnriquesEigenEquiv p = (p.2.1, p.1 + p.2.2, p.1 - p.2.2) :=
  (rfl)

/-- The splitting is the sum of the invariant and anti-invariant embeddings. -/
theorem k3EnriquesEigenEquiv_eq_add
    (p : ((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    k3EnriquesEigenEquiv p = k3EnriquesInvariantMap p.1 + k3EnriquesAntiInvariantMap p.2 := by
  simp [sub_eq_add_neg]

/-- The inverse splitting: `(u, m, m') ↦ ((m + m') / 2, (u, (m - m') / 2))`. -/
@[simp]
theorem k3EnriquesEigenEquiv_symm_apply
    (x : (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    k3EnriquesEigenEquiv.symm x =
      ((2 : ℚ)⁻¹ • (x.2.1 + x.2.2), x.1, (2 : ℚ)⁻¹ • (x.2.1 - x.2.2)) :=
  (rfl)

/-- The two eigencomponents of a vector add up to the vector. -/
theorem k3EnriquesInvariantMap_add_k3EnriquesAntiInvariantMap_k3EnriquesEigenEquiv_symm
    (x : (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    k3EnriquesInvariantMap (k3EnriquesEigenEquiv.symm x).1 +
      k3EnriquesAntiInvariantMap (k3EnriquesEigenEquiv.symm x).2 = x := by
  rw [← k3EnriquesEigenEquiv_eq_add, LinearEquiv.apply_symm_apply]

/-- The inverse splitting sends an invariant vector `(0, m, m)` to `(m, 0)`. -/
theorem k3EnriquesEigenEquiv_symm_k3EnriquesInvariantMap (m : (Fin 2 → ℚ) × (Fin 8 → ℚ)) :
    k3EnriquesEigenEquiv.symm (k3EnriquesInvariantMap m) = (m, 0) := by
  rw [LinearEquiv.symm_apply_eq, k3EnriquesEigenEquiv_eq_add, map_zero, add_zero]

/-- The inverse splitting sends an anti-invariant vector `(u, m, -m)` to `(0, (u, m))`. -/
theorem k3EnriquesEigenEquiv_symm_k3EnriquesAntiInvariantMap
    (t : (Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ))) :
    k3EnriquesEigenEquiv.symm (k3EnriquesAntiInvariantMap t) = (0, t) := by
  rw [LinearEquiv.symm_apply_eq, k3EnriquesEigenEquiv_eq_add, map_zero, zero_add]

/-- The splitting sends `(m, 0)` to the invariant vector `(0, m, m)`. -/
theorem k3EnriquesEigenEquiv_mk_zero (m : (Fin 2 → ℚ) × (Fin 8 → ℚ)) :
    k3EnriquesEigenEquiv (m, 0) = k3EnriquesInvariantMap m := by
  rw [k3EnriquesEigenEquiv_eq_add, map_zero, add_zero]

/-- The splitting sends `(0, t)` to the anti-invariant vector `(u, m, -m)`, `t = (u, m)`. -/
theorem k3EnriquesEigenEquiv_zero_mk (t : (Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ))) :
    k3EnriquesEigenEquiv (0, t) = k3EnriquesAntiInvariantMap t := by
  rw [k3EnriquesEigenEquiv_eq_add, map_zero, zero_add]

/-- In the rational splitting the Enriques involution is `(m, t) ↦ (m, -t)`: the identity on the
invariant eigenspace and minus the identity on the anti-invariant one. -/
theorem k3EnriquesInvolution_k3EnriquesEigenEquiv
    (p : ((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    k3EnriquesInvolution (k3EnriquesEigenEquiv p) = k3EnriquesEigenEquiv (p.1, -p.2) := by
  rw [k3EnriquesEigenEquiv_eq_add, k3EnriquesEigenEquiv_eq_add, map_add,
    k3EnriquesInvolution_k3EnriquesInvariantMap, k3EnriquesInvolution_k3EnriquesAntiInvariantMap,
    map_neg]

/-- The invariant projection is `(1 + ι) / 2`. -/
theorem two_smul_k3EnriquesInvariantMap_k3EnriquesEigenEquiv_symm
    (x : (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    (2 : ℚ) • k3EnriquesInvariantMap (k3EnriquesEigenEquiv.symm x).1 =
      x + k3EnriquesInvolution x := by
  obtain ⟨u, m, m'⟩ := x
  simp only [k3EnriquesEigenEquiv_symm_apply, k3EnriquesInvariantMap_apply,
    k3EnriquesInvolution_apply, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_neg_cancel]
  exact Prod.ext rfl (Prod.ext (by module) (by module))

/-- The anti-invariant projection is `(1 - ι) / 2`. -/
theorem two_smul_k3EnriquesAntiInvariantMap_k3EnriquesEigenEquiv_symm
    (x : (Fin 2 → ℚ) × (((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    (2 : ℚ) • k3EnriquesAntiInvariantMap (k3EnriquesEigenEquiv.symm x).2 =
      x - k3EnriquesInvolution x := by
  obtain ⟨u, m, m'⟩ := x
  simp only [k3EnriquesEigenEquiv_symm_apply, k3EnriquesAntiInvariantMap_apply,
    k3EnriquesInvolution_apply, Prod.smul_mk, Prod.mk_sub_mk]
  exact Prod.ext (by module) (Prod.ext (by module) (by module))

/-- The rational splitting carries the rational form of the orthogonal sum `S ⊕ T` of the
invariant and anti-invariant lattices to the rational form of the K3 lattice:
`Λ_ℚ = S_ℚ ⊥ T_ℚ`. It is not a lattice isometry, since `S ⊕ T` is a proper sublattice of the
transported K3 lattice (`orthogonalSum_carrier_lt_transport_k3Lattice_carrier`). -/
theorem k3Lattice_form_k3EnriquesEigenEquiv
    (p q : ((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    k3Lattice.form (k3EnriquesEigenEquiv p) (k3EnriquesEigenEquiv q) =
      (((2 : ℤ) • enriquesNumericalLattice).orthogonalSum
        (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))).form p q := by
  simp only [k3EnriquesEigenEquiv_apply, k3Lattice_form_apply, orthogonalSum_form,
    LinearMap.BilinForm.prod_apply, smul_form, LinearMap.smul_apply, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply]
  rw [enriquesNumericalLattice.isSymm.eq p.2.2 q.1, enriquesNumericalLattice.isSymm.eq p.1 q.2.2]
  simp only [Int.cast_ofNat]
  ring

/-! ## The K3 lattice as a glued lattice -/

/-- A vector of `S_ℚ × T_ℚ` lies in the K3 lattice transported along the rational splitting
exactly when its image under the splitting lies in the K3 lattice. -/
theorem mem_transport_k3Lattice_carrier_iff
    (p : ((Fin 2 → ℚ) × (Fin 8 → ℚ)) × ((Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))) :
    p ∈ (k3Lattice.transport k3EnriquesEigenEquiv.symm).carrier ↔
      k3EnriquesEigenEquiv p ∈ k3Lattice.carrier := by
  rw [← (k3Lattice.transportIsometry _).symm.apply_mem_carrier_iff, transportIsometry_symm_apply,
    LinearEquiv.symm_symm]

/-- **`S ⊕ T` is a proper sublattice of `Λ`.** Transported along the rational splitting, the K3
lattice contains the orthogonal sum of its invariant lattice `S = M(2)` and anti-invariant lattice
`T = U ⊕ M(2)`, and strictly: the lattice vector `(0, (e, 0), 0)`, with `e` the first basis vector
of `U`, has invariant component `((e, 0) / 2)`, which does not lie in `S`. -/
theorem orthogonalSum_carrier_lt_transport_k3Lattice_carrier :
    (((2 : ℤ) • enriquesNumericalLattice).orthogonalSum
      (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))).carrier <
      (k3Lattice.transport k3EnriquesEigenEquiv.symm).carrier := by
  refine lt_iff_le_and_exists_mem_notMem.mpr ⟨fun p hp ↦ ?_, ?_⟩
  · rw [orthogonalSum_carrier, Submodule.mem_prod, orthogonalSum_carrier, Submodule.mem_prod,
      smul_carrier] at hp
    obtain ⟨hs, hu, ht⟩ := hp
    rw [mem_transport_k3Lattice_carrier_iff, k3EnriquesEigenEquiv_apply, mem_k3Lattice_carrier_iff]
    exact ⟨hu, Submodule.add_mem _ hs ht, Submodule.sub_mem _ hs ht⟩
  · refine ⟨k3EnriquesEigenEquiv.symm (0, (Pi.single 0 1, 0), 0), ?_, fun h ↦ ?_⟩
    · rw [mem_transport_k3Lattice_carrier_iff, LinearEquiv.apply_symm_apply,
        mem_k3Lattice_carrier_iff]
      exact ⟨zero_mem _, (mem_enriquesNumericalLattice_carrier_iff _).mpr
        ⟨fun i ↦ ⟨(Pi.single 0 1 : Fin 2 → ℤ) i, by fin_cases i <;> simp⟩, zero_mem _⟩,
        zero_mem _⟩
    -- The first coordinate of the invariant component is `1 / 2`.
    rw [orthogonalSum_carrier, Submodule.mem_prod, smul_carrier,
      mem_enriquesNumericalLattice_carrier_iff] at h
    obtain ⟨z, hz⟩ := h.1.1 0
    have h2z : 2 * z = 1 := by
      rw [← Int.cast_inj (α := ℚ), Int.cast_mul, hz]
      norm_num
    omega

/-- **The K3 lattice is glued from its two eigenlattices.** Transported along the rational
splitting `Λ_ℚ ≃ S_ℚ × T_ℚ`, the K3 lattice is the lattice glued from `S = U(2) ⊕ E₈(-2)` and
`T = U ⊕ U(2) ⊕ E₈(-2)` along an isometry `γ` from the discriminant form of `S` to the negative of
that of `T`. -/
theorem exists_transport_k3Lattice_eq_glueAlongDiscriminant :
    ∃ γ : FiniteQuadraticModule.Isometry
      (((2 : ℤ) • enriquesNumericalLattice).discriminantQuadraticModule
        (isEven_enriquesNumericalLattice.smul 2))
      (discriminantQuadraticModule
        (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))
        ((isEven_orthogonalSum_iff _ _).mpr
          ⟨isEven_hyperbolicPlane, isEven_enriquesNumericalLattice.smul 2⟩)).neg,
      k3Lattice.transport k3EnriquesEigenEquiv.symm =
        ((2 : ℤ) • enriquesNumericalLattice).glueAlongDiscriminant
          (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice)) _ _ γ := by
  refine exists_eq_glueAlongDiscriminant _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · refine LinearMap.ext₂ fun p q ↦ ?_
    rw [transport_form, LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_symm, k3Lattice_form_k3EnriquesEigenEquiv]
  · exact orthogonalSum_carrier_lt_transport_k3Lattice_carrier.le
  · exact (k3Lattice.transportIsometry _).isEven_iff.mp isEven_k3Lattice
  · exact (k3Lattice.transportIsometry _).isUnimodular_iff.mp isUnimodular_k3Lattice
  · intro m hm
    simp only [mem_transport_k3Lattice_carrier_iff, k3EnriquesEigenEquiv_apply,
      mem_k3Lattice_carrier_iff, Prod.snd_zero, add_zero] at hm
    rw [smul_carrier]
    exact hm.2.1
  · intro t ht
    simp only [mem_transport_k3Lattice_carrier_iff, k3EnriquesEigenEquiv_apply,
      mem_k3Lattice_carrier_iff, zero_add] at ht
    rw [orthogonalSum_carrier, Submodule.mem_prod, smul_carrier]
    exact ⟨ht.1, ht.2.1⟩

end TauCeti.IntegralLattice
