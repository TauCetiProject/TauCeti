/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.RootDatum.Realization

/-!
# The direct sum of two realizations of a root datum

Let `D` and `D'` be realizations of the same root pairing `P` over `ℤ`, with the same table of
Chevalley constants and the same basis of the cocharacter lattice. Their direct sum is the direct
sum of the two representations, with the direct sum of the two lattices, the two weight bases side
by side and the weights of both.

The weight lattice of the direct sum is the sum of the two weight lattices. So the weights of the
direct sum generate the character lattice `X` exactly when the weights of both realizations together
do. This is how a realization whose weights generate `X` is assembled from realizations whose
weights do not.

## Main definitions

* `RootPairing.ChevalleyConstants.Realization.prod`: the direct sum of two realizations.

## Main results

* `RootPairing.ChevalleyConstants.Realization.weightLattice_prod`: the weight lattice of the direct
  sum is the sum of the weight lattices.
* `RootPairing.ChevalleyConstants.Realization.weightLattice_prod_eq_top_iff`: the weights of the
  direct sum generate `X` exactly when the weights of both realizations together do.
-/

public section

open Module TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace RootPairing.ChevalleyConstants.Realization

variable {ι X Y J : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {c : P.ChevalleyConstants} {bY : Basis J ℤ Y}
  (D D' : Realization c bY)

section Basis

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] {A : AddSubgroup V} {B : AddSubgroup W}
  {m n : ℕ}

/-- The two bases side by side, as a basis of the direct sum of the two lattices. -/
private noncomputable abbrev prodBasis (b : Basis (Fin m) ℤ A) (b' : Basis (Fin n) ℤ B) :
    Basis (Fin (m + n)) ℤ (A.prod B) :=
  ((b.prod b').map (A.prodEquiv B).symm.toIntLinearEquiv).reindex finSumFinEquiv

private theorem coe_prodEquiv_symm_apply (p : A × B) :
    (((A.prodEquiv B).symm p : A.prod B) : V × W) = (↑p.1, ↑p.2) :=
  rfl

private theorem coe_prodBasis_castAdd (b : Basis (Fin m) ℤ A) (b' : Basis (Fin n) ℤ B)
    (a : Fin m) : (prodBasis b b' (Fin.castAdd n a) : V × W) = (↑(b a), 0) := by
  simp [coe_prodEquiv_symm_apply]

private theorem coe_prodBasis_natAdd (b : Basis (Fin m) ℤ A) (b' : Basis (Fin n) ℤ B)
    (a : Fin n) : (prodBasis b b' (Fin.natAdd m a) : V × W) = (0, ↑(b' a)) := by
  simp [coe_prodEquiv_symm_apply]

end Basis

/-- The **direct sum** of two realizations: the direct sum of the representations, with the direct
sum of the lattices, the two weight bases side by side and the weights of both.

The body is exposed because the types of the other fields depend on the representation space and
on the rank. -/
@[expose] noncomputable def prod : Realization c bY where
  carrier := D.carrier × D'.carrier
  representation := (LinearMap.prodMapAlgHom ℚ D.carrier D'.carrier).comp
    (D.representation.prod D'.representation)
  lattice := D.lattice.prod D'.lattice
  representation_mem_lattice u hu m hm :=
    ⟨D.representation_mem_lattice u hu m.1 hm.1, D'.representation_mem_lattice u hu m.2 hm.2⟩
  span_lattice_eq_top := by
    rw [AddSubgroup.coe_prod,
      Submodule.span_prod_eq (R := ℚ) D.lattice.zero_mem D'.lattice.zero_mem,
      D.span_lattice_eq_top, D'.span_lattice_eq_top, Submodule.prod_top]
  dim := D.dim + D'.dim
  basis := ((D.basis.prod D'.basis).map
    (D.lattice.prodEquiv D'.lattice).symm.toIntLinearEquiv).reindex finSumFinEquiv
  weight := Fin.append D.weight D'.weight
  representation_cartan_basis y a := by
    refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) a
    · simpa [coe_prodEquiv_symm_apply, -UniversalEnvelopingAlgebra.ι_apply] using
        D.representation_cartan_basis y a
    · simpa [coe_prodEquiv_symm_apply, -UniversalEnvelopingAlgebra.ι_apply] using
        D'.representation_cartan_basis y a

/-- The enveloping algebra acts on the direct sum componentwise. -/
@[simp]
theorem prod_representation_apply
    (u : _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c))
    (v : (D.prod D').carrier) :
    (D.prod D').representation u v = (D.representation u v.1, D'.representation u v.2) :=
  (rfl)

/-- A vector lies in the lattice of the direct sum when its components lie in the two lattices. -/
@[simp]
theorem mem_prod_lattice {v : (D.prod D').carrier} :
    v ∈ (D.prod D').lattice ↔ v.1 ∈ D.lattice ∧ v.2 ∈ D'.lattice :=
  AddSubgroup.mem_prod

/-- The first basis vectors of the direct sum are those of the first realization. -/
@[simp]
theorem coe_prod_basis_castAdd (a : Fin D.dim) :
    ((D.prod D').basis (Fin.castAdd D'.dim a) : (D.prod D').carrier) = (↑(D.basis a), 0) :=
  coe_prodBasis_castAdd D.basis D'.basis a

/-- The last basis vectors of the direct sum are those of the second realization. -/
@[simp]
theorem coe_prod_basis_natAdd (a : Fin D'.dim) :
    ((D.prod D').basis (Fin.natAdd D.dim a) : (D.prod D').carrier) = (0, ↑(D'.basis a)) :=
  coe_prodBasis_natAdd D.basis D'.basis a

/-- The first weights of the direct sum are those of the first realization. -/
@[simp]
theorem prod_weight_castAdd (a : Fin D.dim) :
    (D.prod D').weight (Fin.castAdd D'.dim a) = D.weight a :=
  Fin.append_left _ _ a

/-- The last weights of the direct sum are those of the second realization. -/
@[simp]
theorem prod_weight_natAdd (a : Fin D'.dim) :
    (D.prod D').weight (Fin.natAdd D.dim a) = D'.weight a :=
  Fin.append_right _ _ a

/-- **The weight lattice of a direct sum** is the sum of the weight lattices. -/
@[simp]
theorem weightLattice_prod : (D.prod D').weightLattice = D.weightLattice ⊔ D'.weightLattice := by
  rw [weightLattice_def, weightLattice_def, weightLattice_def, ← Submodule.span_union]
  congr 1
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) a
    · exact Or.inl ⟨a, (prod_weight_castAdd D D' a).symm⟩
    · exact Or.inr ⟨a, (prod_weight_natAdd D D' a).symm⟩
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨Fin.castAdd _ a, prod_weight_castAdd D D' a⟩
    · exact ⟨Fin.natAdd _ a, prod_weight_natAdd D D' a⟩

/-- **The weights of a direct sum generate `X`** exactly when the weights of both realizations
together do. -/
theorem weightLattice_prod_eq_top_iff :
    (D.prod D').weightLattice = ⊤ ↔
      Submodule.span ℤ (Set.range D.weight ∪ Set.range D'.weight) = ⊤ := by
  rw [weightLattice_prod, weightLattice_def, weightLattice_def, Submodule.span_union]

end RootPairing.ChevalleyConstants.Realization
