/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DiagonalOvergroups
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Basic
public import TauCeti.RepresentationTheory.Tensor.External
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.CentralCharacter
import TauCeti.RepresentationTheory.Irreducible.CentralRestriction
import TauCeti.RepresentationTheory.Subrepresentation.ProportionalOperators

/-!
# Restriction of external tensor products to overgroups of the diagonal

Let `ρ` and `σ` be representations of `GL ι R` on `V` and `W`. The external tensor product
`ρ.externalTensor σ` is a representation of `GL ι R × GL ι R` on `V ⊗ W`, and its restriction to
the diagonal is the tensor product `ρ.tprod σ` (`Representation.externalTensor_comp_diag`). This
file describes its restriction to the two subgroups `TauCeti.DiagonalOvergroups.scalarDiagonal`, of
the pairs `(u g, g)` with `u` a scalar matrix, and `TauCeti.DiagonalOvergroups.determinantEqual`, of
the pairs with equal determinant. The two behave in opposite ways.

* When the scalar matrices act on `ρ` by scalars, as they do for a finite-dimensional irreducible
  representation over an algebraically closed field, the scalar-diagonal subgroup acts through the
  diagonal up to scalars. So it has the same invariant subspaces of `V ⊗ W` as the diagonal. If the
  scalar matrices act on `ρ` through a character `χ`, it also has the same spaces of intertwining
  maps from a representation of `GL` once that representation is twisted by `χ`: the decomposition
  of `V ⊗ W` is that of the tensor product, with the character `χ` recorded on every summand.
* When every unit of the ring `R` of matrix entries has a root of degree the matrix size, for
  instance when `R` is an algebraically closed field, or when the rank is zero, the
  determinant-equal subgroup and the center generate `GL × GL`. So, for coefficients in
  an algebraically closed field, every finite-dimensional irreducible representation of `GL × GL`
  stays irreducible on the determinant-equal subgroup. So does `ρ.externalTensor σ` for irreducible
  `ρ` and `σ`, even when only `ρ` is finite-dimensional.

## Main definitions

* `Representation.scalarDiagonalSubrepresentationOrderIso`: the subspaces of `V ⊗ W` that are
  invariant under the scalar-diagonal subgroup are those that are invariant under the diagonal.
* `Representation.scalarDiagonalIntertwiningMapLinearEquiv`: if the scalar matrices act on `ρ`
  through `χ`, the intertwining maps of representations of `GL × Rˣ` from the twist of `τ` by `χ` to
  the external tensor product, pulled back along `(g, u) ↦ (u g, g)`, are the intertwining maps from
  `τ` to the tensor product.

## Main results

* `Representation.externalTensor_comp_scalarDiagonalMap`: the pair `(u g, g)` acts on `V ⊗ W` as
  `g` does on the tensor product, times the scalar by which `u` acts on `V`.
* `Representation.externalTensor_comp_scalarDiagonalMap_of_weightSpace_ne_bot`: for an irreducible
  `ρ` with a weight `l`, this scalar is `u ^ ∑ i, l i`.
* `Representation.isIrreducible_externalTensor_comp_scalarDiagonal_iff`: the external tensor
  product is irreducible on the scalar-diagonal subgroup exactly when the tensor product is
  irreducible.
* `Representation.isIrreducible_comp_determinantEqual_iff`: a finite-dimensional representation of
  `GL × GL` is irreducible on the determinant-equal subgroup exactly when it is irreducible. The
  version `Representation.isIrreducible_comp_determinantEqual_iff_of_roots` only asks that, in
  positive rank, every unit of the ring `R` of matrix entries has a root of degree the matrix size.
* `Representation.isIrreducible_externalTensor_comp_determinantEqual`: the external tensor product
  of irreducible representations, the first one finite-dimensional, is irreducible on the
  determinant-equal subgroup. The version
  `Representation.isIrreducible_externalTensor_comp_determinantEqual_of_roots` has the same weaker
  hypothesis on `Rˣ`.
-/

public section

open Matrix TauCeti TauCeti.DiagonalOvergroups
open scoped TensorProduct

namespace Representation

section Scalar

variable {ι R k U V W : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] [CommSemiring k]
  [AddCommMonoid U] [Module k U] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  (ρ : Representation k (GL ι R) V) (σ : Representation k (GL ι R) W)

/-- **The external tensor product on the scalar-diagonal subgroup.** If the scalar matrices act on
`ρ` through the character `χ`, then the pair `(u g, g)` acts on the external tensor product by
`χ u` times the action of `g` on the tensor product. -/
theorem externalTensor_comp_scalarDiagonalMap {χ : Rˣ →* kˣ}
    (hρ : ∀ u v, ρ (GeneralLinearGroup.scalar ι u) v = (χ u : k) • v) :
    (ρ.externalTensor σ).comp (scalarDiagonalMap ι R) =
      charTwist (χ.comp (MonoidHom.snd _ _)) ((ρ.tprod σ).comp (MonoidHom.fst _ _)) :=
  MonoidHom.ext fun p ↦ by
    simpa using ρ.externalTensor_mul_left_eq_smul σ (hρ p.2) p.1 p.1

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
      rw [← externalTensor_comp_diag, MonoidHom.comp_apply, MonoidHom.comp_apply,
        Subgroup.subtype_apply, MonoidHom.prod_apply, MonoidHom.id_apply,
        ← externalTensor_mul_left_eq_smul ρ σ hc, hu])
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
scalar matrices act on `ρ` through the character `χ`. For a representation `τ` of `GL`, let `(g, u)`
in `GL × Rˣ` act on the carrier of `τ` by `χ u • τ g`, and on `V ⊗ W` by the action of the pair
`(u g, g)` on the external tensor product. The intertwining maps from the first representation of
`GL × Rˣ` to the second are the intertwining maps from `τ` to the tensor product. The correspondence
keeps the underlying linear map.

In positive rank `GL × Rˣ` is the scalar-diagonal subgroup, by
`TauCeti.DiagonalOvergroups.scalarDiagonalEquiv`, so this compares representations of that subgroup.
In rank zero the action on `τ` need not factor through the subgroup, which is trivial. -/
noncomputable def scalarDiagonalIntertwiningMapLinearEquiv (τ : Representation k (GL ι R) U)
    {χ : Rˣ →* kˣ} (hρ : ∀ u v, ρ (GeneralLinearGroup.scalar ι u) v = (χ u : k) • v) :
    IntertwiningMap (charTwist (χ.comp (MonoidHom.snd _ _)) (τ.comp (MonoidHom.fst _ _)))
        ((ρ.externalTensor σ).comp (scalarDiagonalMap ι R)) ≃ₗ[k]
      IntertwiningMap τ (ρ.tprod σ) :=
  (Equiv.intertwiningMapCongr (.refl _)
      (.ofEq (externalTensor_comp_scalarDiagonalMap ρ σ hρ))).trans <|
    (IntertwiningMap.charTwistLinearEquiv (χ.comp (MonoidHom.snd _ _))).symm.trans
      (IntertwiningMap.resLinearEquivOfSurjective (ρ := τ) (σ := ρ.tprod σ)
        (MonoidHom.fst (GL ι R) Rˣ) Prod.fst_surjective).symm

@[simp]
theorem coe_scalarDiagonalIntertwiningMapLinearEquiv (τ : Representation k (GL ι R) U)
    {χ : Rˣ →* kˣ} (hρ : ∀ u v, ρ (GeneralLinearGroup.scalar ι u) v = (χ u : k) • v)
    (f : IntertwiningMap (charTwist (χ.comp (MonoidHom.snd _ _)) (τ.comp (MonoidHom.fst _ _)))
      ((ρ.externalTensor σ).comp (scalarDiagonalMap ι R))) :
    ⇑(scalarDiagonalIntertwiningMapLinearEquiv ρ σ τ hρ f) = ⇑f :=
  (IntertwiningMap.coe_resLinearEquivOfSurjective_symm_apply _ _ _).trans <|
    (IntertwiningMap.coe_charTwistLinearEquiv_symm _ _).trans <|
      funext fun _ ↦ (Equiv.intertwiningMapCongr_apply _ _ _ _).trans (Equiv.ofEq_apply _ _)

@[simp]
theorem coe_scalarDiagonalIntertwiningMapLinearEquiv_symm (τ : Representation k (GL ι R) U)
    {χ : Rˣ →* kˣ} (hρ : ∀ u v, ρ (GeneralLinearGroup.scalar ι u) v = (χ u : k) • v)
    (f : IntertwiningMap τ (ρ.tprod σ)) :
    ⇑((scalarDiagonalIntertwiningMapLinearEquiv ρ σ τ hρ).symm f) = ⇑f := by
  obtain ⟨g, rfl⟩ := (scalarDiagonalIntertwiningMapLinearEquiv ρ σ τ hρ).surjective f
  rw [LinearEquiv.symm_apply_apply, coe_scalarDiagonalIntertwiningMapLinearEquiv]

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

/-- **Irreducibility on the scalar-diagonal subgroup.** Let `ρ` be a finite-dimensional irreducible
representation of `GL` over an algebraically closed field. The external tensor product of `ρ` and
`σ` is irreducible on the pairs that differ by a scalar matrix exactly when the tensor product of
`ρ` and `σ` is irreducible. -/
@[simp]
theorem isIrreducible_externalTensor_comp_scalarDiagonal_iff {R : Type*} [CommSemiring R]
    (ρ : Representation k (GL ι R) V) (σ : Representation k (GL ι R) W) [ρ.IsIrreducible] :
    Representation.IsIrreducible ((ρ.externalTensor σ).comp (scalarDiagonal ι R).subtype) ↔
      (ρ.tprod σ).IsIrreducible :=
  (scalarDiagonalSubrepresentationOrderIso ρ σ fun u ↦
    IsIrreducible.exists_forall_apply_eq_smul_of_mem_center
      (scalar_mem_center u)).isSimpleOrder_iff

section Roots

variable {R : Type*} [CommRing R] (hR : Nonempty ι → ∀ u : Rˣ, ∃ z : Rˣ, z ^ Fintype.card ι = u)

include hR

/-- **Irreducibility on the determinant-equal subgroup.** Let `R` be a commutative ring in which, in
positive rank, every unit has a root of degree the matrix size. A finite-dimensional representation
of `GL ι R × GL ι R` over an algebraically closed field is irreducible on the pairs with equal
determinant exactly when it is irreducible. -/
theorem isIrreducible_comp_determinantEqual_iff_of_roots
    (τ : Representation k (GL ι R × GL ι R) V) :
    Representation.IsIrreducible (τ.comp (determinantEqual ι R).subtype) ↔ τ.IsIrreducible := by
  refine τ.isIrreducible_comp_iff_of_forall_exists_mem_center _ fun p ↦ ?_
  obtain ⟨q, hq, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 <|
    (determinantEqual_sup_center_of_roots ι R hR).ge (Subgroup.mem_top p)
  exact ⟨z, hz, ⟨q, hq⟩, Subgroup.mem_center_iff.1 hz q⟩

/-- **The external tensor product of irreducible representations is irreducible on the pairs with
equal determinant**, when the rank is zero or every unit of the ring `R` of matrix entries has a
root of degree the matrix size. The representations are over an algebraically closed field, and the
first one is finite-dimensional. -/
theorem isIrreducible_externalTensor_comp_determinantEqual_of_roots
    (ρ : Representation k (GL ι R) V) (σ : Representation k (GL ι R) W)
    [hρ : ρ.IsIrreducible] [hσ : σ.IsIrreducible] :
    Representation.IsIrreducible ((ρ.externalTensor σ).comp (determinantEqual ι R).subtype) := by
  refine (isIrreducible_iff_of_smul ((ρ.externalTensor σ).comp (determinantEqual ι R).subtype)
    (ρ.externalTensor σ) (fun q ↦ ⟨q, 1, by simp⟩) fun p ↦ ?_).2
      (isIrreducible_externalTensor ρ σ hρ hσ)
  obtain ⟨q, hq, z, rfl⟩ := exists_mem_determinantEqual_mul_eq_of_roots hR p
  obtain ⟨c, hc⟩ := hρ.exists_forall_apply_eq_smul_of_mem_center (scalar_mem_center z)
  refine ⟨⟨q, hq⟩, c, ?_⟩
  rw [Prod.mul_def, mul_one, ← GeneralLinearGroup.scalar_commute,
    externalTensor_mul_left_eq_smul ρ σ hc, MonoidHom.comp_apply, Subgroup.subtype_apply]

end Roots

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- **Irreducibility on the determinant-equal subgroup.** Over algebraically closed fields, a
finite-dimensional representation of `GL × GL` is irreducible on the pairs with equal determinant
exactly when it is irreducible. -/
@[simp]
theorem isIrreducible_comp_determinantEqual_iff
    (τ : Representation k (GL ι K × GL ι K) V) :
    Representation.IsIrreducible (τ.comp (determinantEqual ι K).subtype) ↔ τ.IsIrreducible :=
  isIrreducible_comp_determinantEqual_iff_of_roots
    (fun _ ↦ IsRootableBy.surjective_pow Kˣ ℕ Fintype.card_ne_zero) τ

/-- **The external tensor product of irreducible representations is irreducible on the pairs with
equal determinant**, over algebraically closed fields, when the first factor is
finite-dimensional. No rationality is assumed. -/
theorem isIrreducible_externalTensor_comp_determinantEqual
    (ρ : Representation k (GL ι K) V) (σ : Representation k (GL ι K) W)
    [ρ.IsIrreducible] [σ.IsIrreducible] :
    Representation.IsIrreducible ((ρ.externalTensor σ).comp (determinantEqual ι K).subtype) :=
  isIrreducible_externalTensor_comp_determinantEqual_of_roots
    (fun _ ↦ IsRootableBy.surjective_pow Kˣ ℕ Fintype.card_ne_zero) ρ σ

end Irreducible

end Representation
