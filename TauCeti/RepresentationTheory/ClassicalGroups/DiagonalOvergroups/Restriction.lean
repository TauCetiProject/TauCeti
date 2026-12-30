/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DiagonalOvergroups.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basic
public import TauCeti.RepresentationTheory.Tensor.External
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.CentralCharacter
import TauCeti.RepresentationTheory.Subrepresentation.ProportionalOperators

/-!
# Restriction of external tensor products to overgroups of the diagonal

Let `ρ` and `σ` be representations of `GL ι R` on `V` and `W`. The external tensor product
`ρ.externalTensor σ` is a representation of `GL ι R × GL ι R` on `V ⊗ W`, and its restriction to
the diagonal is the tensor product `ρ.tprod σ`. This file describes its restriction to the two
subgroups `TauCeti.DiagonalOvergroups.scalarDiagonal`, of the pairs `(u g, g)` with `u` a scalar
matrix, and `TauCeti.DiagonalOvergroups.determinantEqual`, of the pairs with equal determinant. The
two behave in opposite ways.

* When the scalar matrices act on `ρ` by scalars, as they do for a finite-dimensional irreducible
  representation over an algebraically closed field, the scalar-diagonal subgroup acts through the
  diagonal up to scalars. So it has the same invariant subspaces of `V ⊗ W` as the diagonal, and the
  same spaces of intertwining maps: the decomposition of `V ⊗ W` is that of the tensor product, with
  the central character of `ρ` recorded on every summand.
* Over an algebraically closed field, the determinant-equal subgroup and the center generate
  `GL × GL`. So every finite-dimensional irreducible representation of `GL × GL` stays irreducible
  on the determinant-equal subgroup. So does `ρ.externalTensor σ` for irreducible `ρ` and `σ`, even
  when only `ρ` is finite-dimensional.

## Main definitions

* `Representation.scalarDiagonalSubrepresentationOrderIso`: the subspaces of `V ⊗ W` that are
  invariant under the scalar-diagonal subgroup are those that are invariant under the diagonal.
* `Representation.scalarDiagonalIntertwiningMapLinearEquiv`: the corresponding identification of
  spaces of intertwining maps.

## Main results

* `Representation.externalTensor_comp_scalarDiagonalMap`: the pair `(u g, g)` acts on `V ⊗ W` as
  `g` does on the tensor product, times the scalar by which `u` acts on `V`.
* `Representation.externalTensor_comp_scalarDiagonalMap_of_weightSpace_ne_bot`: for an irreducible
  `ρ` with a weight `l`, this scalar is `u ^ ∑ i, l i`.
* `Representation.isIrreducible_externalTensor_comp_scalarDiagonal_iff`: the external tensor
  product is irreducible on the scalar-diagonal subgroup exactly when the tensor product is
  irreducible.
* `Representation.isIrreducible_comp_determinantEqual_iff`: a finite-dimensional representation of
  `GL × GL` is irreducible on the determinant-equal subgroup exactly when it is irreducible.
* `Representation.isIrreducible_externalTensor_comp_determinantEqual`: the external tensor product
  of irreducible representations, the first one finite-dimensional, is irreducible on the
  determinant-equal subgroup.
-/

public section

open Matrix TauCeti TauCeti.DiagonalOvergroups
open scoped TensorProduct

namespace Representation

section Scalar

variable {ι R k U V W : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommSemiring k]
  [AddCommMonoid U] [Module k U] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  (ρ : Representation k (GL ι R) V) (σ : Representation k (GL ι R) W)

/-- Along the diagonal, the external tensor product restricts to the tensor product. -/
@[simp]
theorem externalTensor_comp_diagonalMap :
    (ρ.externalTensor σ).comp (diagonalMap ι R) = ρ.tprod σ :=
  MonoidHom.ext fun g ↦ by simp

/-- If the scalar matrix `u` acts on `ρ` by the scalar `c`, then the pair `(u g, g)` acts on the
external tensor product by `c` times the action of `g` on the tensor product. -/
theorem externalTensor_scalar_mul {u : Rˣ} {c : k}
    (hc : ∀ v, ρ (GeneralLinearGroup.scalar ι u) v = c • v) (g : GL ι R) :
    ρ.externalTensor σ (GeneralLinearGroup.scalar ι u * g, g) = c • ρ.tprod σ g :=
  TensorProduct.ext' fun v w ↦ by simp [hc, TensorProduct.smul_tmul']

/-- **The external tensor product on the scalar-diagonal subgroup.** If the scalar matrices act on
`ρ` through the character `χ`, then the pair `(u g, g)` acts on the external tensor product by
`χ u` times the action of `g` on the tensor product. -/
theorem externalTensor_comp_scalarDiagonalMap {χ : Rˣ →* kˣ}
    (hρ : ∀ u v, ρ (GeneralLinearGroup.scalar ι u) v = (χ u : k) • v) :
    (ρ.externalTensor σ).comp (scalarDiagonalMap ι R) =
      charTwist (χ.comp (MonoidHom.snd _ _)) ((ρ.tprod σ).comp (MonoidHom.fst _ _)) :=
  MonoidHom.ext fun p ↦ by
    simpa using ρ.externalTensor_scalar_mul σ (hρ p.2) p.1

/-- **The scalar-diagonal subgroup and the diagonal have the same invariant subspaces.** If every
scalar matrix acts on `ρ` by a scalar, then a subspace of `V ⊗ W` is invariant under the pairs
`(u g, g)` acting by the external tensor product exactly when it is invariant under the tensor
product. The correspondence keeps the underlying subspace. -/
noncomputable def scalarDiagonalSubrepresentationOrderIso
    (hρ : ∀ u, ∃ c : k, ∀ v, ρ (GeneralLinearGroup.scalar ι u) v = c • v) :
    Subrepresentation ((ρ.externalTensor σ).comp (scalarDiagonal ι R).subtype) ≃o
      Subrepresentation (ρ.tprod σ) :=
  subrepresentationOrderIsoOfSMul _ _
    (fun ⟨p, hp⟩ ↦ by
      obtain ⟨u, hu⟩ := mem_scalarDiagonal_iff.1 hp
      obtain ⟨c, hc⟩ := hρ u
      refine ⟨p.2, c, ?_⟩
      rw [← externalTensor_scalar_mul ρ σ hc, hu, MonoidHom.comp_apply, Subgroup.subtype_apply])
    fun g ↦ ⟨⟨(g, g), diagonal_le_scalarDiagonal ι R (mem_diagonal_iff.2 rfl)⟩, 1, by simp⟩

@[simp]
theorem toSubmodule_scalarDiagonalSubrepresentationOrderIso
    (hρ : ∀ u, ∃ c : k, ∀ v, ρ (GeneralLinearGroup.scalar ι u) v = c • v)
    (S : Subrepresentation ((ρ.externalTensor σ).comp (scalarDiagonal ι R).subtype)) :
    (scalarDiagonalSubrepresentationOrderIso ρ σ hρ S).toSubmodule = S.toSubmodule :=
  toSubmodule_subrepresentationOrderIsoOfSMul ..

@[simp]
theorem toSubmodule_scalarDiagonalSubrepresentationOrderIso_symm
    (hρ : ∀ u, ∃ c : k, ∀ v, ρ (GeneralLinearGroup.scalar ι u) v = c • v)
    (S : Subrepresentation (ρ.tprod σ)) :
    ((scalarDiagonalSubrepresentationOrderIso ρ σ hρ).symm S).toSubmodule = S.toSubmodule :=
  toSubmodule_subrepresentationOrderIsoOfSMul_symm ..

/-- **The scalar-diagonal subgroup and the diagonal have the same multiplicities.** Suppose that the
scalar matrices act on `ρ` through the character `χ`. For a representation `τ` of `GL`, let the pair
`(u g, g)` act on the carrier of `τ` by `χ u • τ g`. The intertwining maps from this representation
to the external tensor product are the intertwining maps from `τ` to the tensor product. The
correspondence keeps the underlying linear map. -/
def scalarDiagonalIntertwiningMapLinearEquiv (τ : Representation k (GL ι R) U) {χ : Rˣ →* kˣ}
    (hρ : ∀ u v, ρ (GeneralLinearGroup.scalar ι u) v = (χ u : k) • v) :
    IntertwiningMap (charTwist (χ.comp (MonoidHom.snd _ _)) (τ.comp (MonoidHom.fst _ _)))
        ((ρ.externalTensor σ).comp (scalarDiagonalMap ι R)) ≃ₗ[k]
      IntertwiningMap τ (ρ.tprod σ) where
  toFun f := ⟨f.toLinearMap, fun g ↦ by
    simpa using f.isIntertwining' (g, 1)⟩
  invFun f := ⟨f.toLinearMap, fun p ↦ by
    rw [externalTensor_comp_scalarDiagonalMap ρ σ hρ, comp_charTwist_eq_charTwist_comp_iff]
    exact f.isIntertwining' p.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_scalarDiagonalIntertwiningMapLinearEquiv (τ : Representation k (GL ι R) U)
    {χ : Rˣ →* kˣ} (hρ : ∀ u v, ρ (GeneralLinearGroup.scalar ι u) v = (χ u : k) • v)
    (f : IntertwiningMap (charTwist (χ.comp (MonoidHom.snd _ _)) (τ.comp (MonoidHom.fst _ _)))
      ((ρ.externalTensor σ).comp (scalarDiagonalMap ι R))) :
    ⇑(scalarDiagonalIntertwiningMapLinearEquiv ρ σ τ hρ f) = ⇑f :=
  (rfl)

@[simp]
theorem coe_scalarDiagonalIntertwiningMapLinearEquiv_symm (τ : Representation k (GL ι R) U)
    {χ : Rˣ →* kˣ} (hρ : ∀ u v, ρ (GeneralLinearGroup.scalar ι u) v = (χ u : k) • v)
    (f : IntertwiningMap τ (ρ.tprod σ)) :
    ⇑((scalarDiagonalIntertwiningMapLinearEquiv ρ σ τ hρ).symm f) = ⇑f :=
  (rfl)

end Scalar

section Weight

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {n : ℕ} (ρ : Representation K (GL (Fin n) K) V) (σ : Representation K (GL (Fin n) K) W)

/-- **The central character on the scalar-diagonal subgroup.** Let `ρ` be irreducible with a weight
`l`, for instance its highest weight. The pair `(u g, g)` acts on the external tensor product by
`u ^ ∑ i, l i` times the action of `g` on the tensor product. -/
theorem externalTensor_comp_scalarDiagonalMap_of_weightSpace_ne_bot [ρ.IsIrreducible]
    {l : Fin n → ℤ} (hl : weightSpace ρ l ≠ ⊥) :
    (ρ.externalTensor σ).comp (scalarDiagonalMap (Fin n) K) =
      charTwist ((zpowGroupHom (∑ i, l i)).comp (MonoidHom.snd _ _))
        ((ρ.tprod σ).comp (MonoidHom.fst _ _)) :=
  externalTensor_comp_scalarDiagonalMap ρ σ fun u v ↦ by
    simpa using apply_scalar_eq_zpow_smul_of_weightSpace_ne_bot hl u v

end Weight

section Irreducible

variable {ι k V W : Type*} [Fintype ι] [DecidableEq ι] [Field k] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W]

/-- Over an algebraically closed field, a scalar matrix acts on a finite-dimensional irreducible
representation of `GL` by a scalar. -/
private theorem exists_forall_apply_scalar_eq_smul {R : Type*} [CommRing R]
    (ρ : Representation k (GL ι R) V) [ρ.IsIrreducible] (u : Rˣ) :
    ∃ c : k, ∀ v, ρ (GeneralLinearGroup.scalar ι u) v = c • v :=
  IsIrreducible.exists_forall_apply_eq_smul_of_mem_center <|
    Submonoid.mem_center_iff.2 fun g ↦ (GeneralLinearGroup.scalar_commute u g).symm

/-- **Irreducibility on the scalar-diagonal subgroup.** Let `ρ` be a finite-dimensional irreducible
representation of `GL` over an algebraically closed field. The external tensor product of `ρ` and
`σ` is irreducible on the pairs that differ by a scalar matrix exactly when the tensor product of
`ρ` and `σ` is irreducible. -/
theorem isIrreducible_externalTensor_comp_scalarDiagonal_iff {R : Type*} [CommRing R]
    (ρ : Representation k (GL ι R) V) (σ : Representation k (GL ι R) W) [ρ.IsIrreducible] :
    Representation.IsIrreducible ((ρ.externalTensor σ).comp (scalarDiagonal ι R).subtype) ↔
      (ρ.tprod σ).IsIrreducible :=
  (scalarDiagonalSubrepresentationOrderIso ρ σ
    ρ.exists_forall_apply_scalar_eq_smul).isSimpleOrder_iff

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- **Irreducibility on the determinant-equal subgroup.** Over algebraically closed fields, a
finite-dimensional representation of `GL × GL` is irreducible on the pairs with equal determinant
exactly when it is irreducible. -/
@[simp]
theorem isIrreducible_comp_determinantEqual_iff
    (τ : Representation k (GL ι K × GL ι K) V) :
    Representation.IsIrreducible (τ.comp (determinantEqual ι K).subtype) ↔ τ.IsIrreducible :=
  τ.isIrreducible_comp_iff_of_range_sup_center_eq_top <| by
    rw [Subgroup.range_subtype, determinantEqual_sup_center]

/-- **The external tensor product of irreducible representations is irreducible on the pairs with
equal determinant**, over algebraically closed fields, when the first factor is
finite-dimensional. No rationality is assumed. -/
theorem isIrreducible_externalTensor_comp_determinantEqual
    (ρ : Representation k (GL ι K) V) (σ : Representation k (GL ι K) W)
    [hρ : ρ.IsIrreducible] [hσ : σ.IsIrreducible] :
    Representation.IsIrreducible ((ρ.externalTensor σ).comp (determinantEqual ι K).subtype) := by
  refine (isIrreducible_iff_of_smul ((ρ.externalTensor σ).comp (determinantEqual ι K).subtype)
    (ρ.externalTensor σ) (fun q ↦ ⟨q, 1, by simp⟩) fun p ↦ ?_).2
      (isIrreducible_externalTensor ρ σ hρ hσ)
  obtain ⟨q, hq, z, rfl⟩ := exists_mem_determinantEqual_mul_eq p
  obtain ⟨c, hc⟩ := ρ.exists_forall_apply_scalar_eq_smul z
  refine ⟨⟨q, hq⟩, c, TensorProduct.ext' fun v w ↦ ?_⟩
  simp [mul_apply_eq_comp, hc, TensorProduct.smul_tmul']

end Irreducible

end Representation
