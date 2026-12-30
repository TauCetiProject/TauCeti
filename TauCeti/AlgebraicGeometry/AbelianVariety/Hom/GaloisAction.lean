/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.FieldMap
public import Mathlib.RepresentationTheory.Invariants
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Descent
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# The Galois action on homomorphisms of abelian varieties

Let `A` and `B` be abelian varieties over a field `K` and `L / K` a field extension. The
automorphisms of `L` over `K` act on the group `Hom(A_L, B_L)` by transport
(`AbelianVariety.homMapField`). Since this group is finitely generated and each homomorphism
has transports that depend only on a finite extension of `K` in `L`, there is a finite extension `E`
of `K` in `L` such that every automorphism that fixes `E` acts trivially. So the action is
continuous, and it factors through a finite group. If `L / K` is normal, its invariants are the
homomorphisms defined over `K`.

## Main definitions

* `AbelianVariety.homGaloisRep`: the representation of `Gal(L/K)` on the lattice `Hom(A_L, B_L)`.

## Main results

* `AbelianVariety.mem_invariants_homGaloisRep_iff`: for `L / K` normal, the invariants are the
  homomorphisms defined over `K`.
* `AbelianVariety.isOpen_ker_homGaloisRep`: its kernel is open for the Krull topology.
* `AbelianVariety.finiteIndex_ker_homGaloisRep`: its kernel has finite index.
* `AbelianVariety.isOfFinOrder_homGaloisRep`: every automorphism acts with finite order.

## References

* A. Silverberg, *Fields of definition for homomorphisms of abelian varieties*, J. Pure Appl.
  Algebra 77 (1992), 253–262.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K] (A B : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]

/-- **The Galois representation on the lattice of homomorphisms.** An automorphism `σ` of `L` over
`K` acts on `Hom(A_L, B_L)`, written additively, by transport along `σ`. -/
noncomputable def homGaloisRep :
    Representation ℤ (L ≃ₐ[K] L) (Additive (A.baseChange L ⟶ B.baseChange L)) where
  toFun σ := (homMapField σ.toAlgHom).toAdditive.toIntLinearMap
  map_one' := LinearMap.ext fun f ↦ Additive.toMul.injective (homMapField_algHom_id f.toMul)
  map_mul' σ τ := LinearMap.ext fun f ↦ Additive.toMul.injective
    (homMapField_homMapField σ.toAlgHom τ.toAlgHom f.toMul).symm

variable {A B L}

/-- An automorphism `σ` acts on `f` by transport along `σ`. -/
@[simp]
theorem homGaloisRep_apply (σ : L ≃ₐ[K] L) (f : Additive (A.baseChange L ⟶ B.baseChange L)) :
    homGaloisRep A B L σ f = .ofMul (homMapField σ.toAlgHom f.toMul) :=
  (rfl)

/-- **The invariants of the Galois representation on homomorphisms are the homomorphisms defined
over the ground field**, for a normal extension `L / K`. -/
theorem mem_invariants_homGaloisRep_iff [Normal K L]
    {f : Additive (A.baseChange L ⟶ B.baseChange L)} :
    f ∈ (homGaloisRep A B L).invariants ↔ ∃ g : A ⟶ B, Hom.baseChange g L = f.toMul := by
  rw [exists_hom_baseChange_eq_iff_of_normal, Representation.mem_invariants]
  refine forall_congr' fun σ ↦ ?_
  rw [homGaloisRep_apply]
  exact Additive.toMul.injective.eq_iff.symm

/-- The automorphisms fixing a suitable finite extension of `K` in `L` act trivially on
`Hom(A_L, B_L)`, since they fix a finite set of generators. -/
private theorem exists_finiteDimensional_fixingSubgroup_le_ker_homGaloisRep :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      E.fixingSubgroup ≤ (homGaloisRep A B L).ker := by
  choose E hE h using fun f : A.baseChange L ⟶ B.baseChange L ↦
    exists_finiteDimensional_forall_homMapField_eq f
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := Additive (A.baseChange L ⟶ B.baseChange L))
  refine ⟨⨆ f : s, E f.val.toMul, inferInstance, fun σ hσ ↦ ?_⟩
  rw [MonoidHom.mem_ker]
  refine LinearMap.ext_on hs fun f hf ↦ ?_
  rw [homGaloisRep_apply, h f.toMul L σ.toAlgHom (AlgHom.id K L) fun x hx ↦
    hσ ⟨x, le_iSup (fun f : s ↦ E f.val.toMul) ⟨f, hf⟩ hx⟩]
  simp

/-- **The Galois action on homomorphisms is continuous**: its kernel is open for the Krull topology.
The extension `L / K` is arbitrary. -/
theorem isOpen_ker_homGaloisRep :
    IsOpen ((homGaloisRep A B L).ker : Set (L ≃ₐ[K] L)) := by
  obtain ⟨E, _, hE⟩ := exists_finiteDimensional_fixingSubgroup_le_ker_homGaloisRep (A := A)
    (B := B) (L := L)
  exact Subgroup.isOpen_mono hE E.fixingSubgroup_isOpen

/-- **The Galois action on homomorphisms factors through a finite group**: its kernel has finite
index. -/
instance finiteIndex_ker_homGaloisRep :
    (homGaloisRep A B L).ker.FiniteIndex := by
  obtain ⟨E, _, hE⟩ := exists_finiteDimensional_fixingSubgroup_le_ker_homGaloisRep (A := A)
    (B := B) (L := L)
  exact Subgroup.finiteIndex_of_le hE

/-- Every automorphism of `L` over `K` acts on `Hom(A_L, B_L)` with finite order, even if it has
infinite order itself. -/
theorem isOfFinOrder_homGaloisRep (σ : L ≃ₐ[K] L) :
    IsOfFinOrder (homGaloisRep A B L σ) :=
  MonoidHom.isOfFinOrder_of_finite_range _ (MonoidHom.finite_range_of_le_ker _ le_rfl) σ

end TauCeti.AlgebraicGeometry.AbelianVariety
