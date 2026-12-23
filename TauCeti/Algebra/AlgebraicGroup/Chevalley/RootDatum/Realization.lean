/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.Lie.Chevalley.Reductive
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Weight.Basis
public import TauCeti.LinearAlgebra.RootSystem.CharacterCoordinates
import TauCeti.Algebra.Lie.Chevalley.BaseChange
import TauCeti.LinearAlgebra.Span.Basic

/-!
# Realizations of a root datum on a lattice with a weight basis

Let `P` be a finite root pairing over `ℤ` between the lattices `X` and `Y`, with a table `c` of
Chevalley constants, and let `bY` be a basis of `Y`. The table gives the Chevalley Lie algebra
`ℚ ⊗ RootPairing.ChevalleyLieAlgebra c`, which has a root vector for every root and a Cartan vector
for every element of the full cocharacter lattice `Y`, including the central directions.

A **realization** of `P`, `c` and `bY` is a representation of this Lie algebra over `ℚ`, given as a
representation of the enveloping algebra, with an admissible lattice in it: a lattice which spans
the representation, is stable under the Kostant form of all root vectors and of the Cartan vectors
of `bY`, and has a finite basis of weight vectors with weights in `X`. These are the inputs of the
Chevalley construction of a split reductive group scheme over `ℤ` with the root datum `P`.

`TauCeti.DynkinType.ChevalleyDatum` is the analogous structure for the Lie algebra of one Dynkin
type, which is semisimple, and for the Kostant form of its simple root generators.

A realization need not be faithful. Its **weight lattice** is the subgroup of `X` which its weights
generate, and a realization whose weight lattice is all of `X` is faithful.

## Main definitions

* `RootPairing.ChevalleyConstants.Realization`: a realization of a root datum with a table of
  Chevalley constants and a basis of the cocharacters.
* `RootPairing.ChevalleyConstants.Realization.weightLattice`: the subgroup of `X` which the weights
  generate.

## Main results

* `RootPairing.ChevalleyConstants.Realization.isNilpotent_representation_root`: every root vector
  acts nilpotently.
* `RootPairing.ChevalleyConstants.Realization.representation_root_ne_zero`: if the weights generate
  `X`, then every root vector acts by a nonzero operator.
* `RootPairing.ChevalleyConstants.Realization.injective_representation_ι`: if the weights generate
  `X`, then the Lie algebra acts faithfully.
* `RootPairing.ChevalleyConstants.Realization.isSl2Triple_representation_root`: the operators of a
  root vector and of the opposite root vector then belong to an `sl₂` triple.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapters 2 and 3.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

open Module TauCeti TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace RootPairing.ChevalleyConstants

open ChevalleyLieAlgebra (cartan)

variable {ι X Y J : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y}

/-- A **realization** of a root pairing `P` over `ℤ` with a table `c` of Chevalley constants and a
basis `bY` of the cocharacter lattice: a representation over `ℚ` of the enveloping algebra of the
Chevalley Lie algebra of `c`, a lattice which spans it and is stable under the Kostant form of all
root vectors and of the Cartan vectors of `bY`, and a basis of this lattice by weight vectors with
weights in `X`. -/
structure Realization (c : P.ChevalleyConstants) (bY : Basis J ℤ Y) where
  /-- The rational representation space. -/
  carrier : Type
  [instAddCommGroup : AddCommGroup carrier]
  [instModule : Module ℚ carrier]
  /-- The representation of the enveloping algebra of the Chevalley Lie algebra. -/
  representation :
    _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[ℚ]
      Module.End ℚ carrier
  /-- The admissible lattice. -/
  lattice : AddSubgroup carrier
  /-- The lattice is stable under the Kostant form of the full cocharacter lattice. -/
  representation_mem_lattice :
    ∀ u ∈ kostantForm (fun i : ι ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)
        (fun j : J ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j)),
      ∀ m ∈ lattice, representation u m ∈ lattice
  /-- The lattice spans the representation space over `ℚ`. -/
  span_lattice_eq_top : Submodule.span ℚ (lattice : Set carrier) = ⊤
  /-- The rank of the lattice. -/
  dim : ℕ
  /-- The weight basis of the lattice. -/
  basis : Basis (Fin dim) ℤ lattice
  /-- The weight of each basis vector. -/
  weight : Fin dim → X
  /-- The Cartan vector of `y` multiplies a basis vector by the pairing of its weight with `y`. -/
  representation_cartan_basis (y : Y) (a : Fin dim) :
    representation (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] cartan c y))
      (basis a : carrier) = P.toLinearMap (weight a) y • (basis a : carrier)

namespace Realization

variable {c : P.ChevalleyConstants} {bY : Basis J ℤ Y} (D : Realization c bY)

attribute [instance] instAddCommGroup instModule

local notation "ιU" => _root_.UniversalEnvelopingAlgebra.ι ℚ
local notation "E" => (fun i : ι ↦ (1 : ℚ) ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i)
local notation "H" => (fun j : J ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (bY j))

/-! ## The weights -/

/-- The basis vectors are weight vectors for the Cartan vectors of `bY`, and their weights are the
coordinates of the weights in `X`. -/
theorem isCartanWeightVector_basis (a : Fin D.dim) :
    IsCartanWeightVector H D.representation (P.characterCoordinates bY (D.weight a))
      (D.basis a : D.carrier) :=
  (isCartanWeightVector_iff _ _).2 fun j ↦ by
    rw [D.representation_cartan_basis, characterCoordinates_apply, Int.cast_smul_eq_zsmul]

variable (bY) in
/-- The Cartan vectors of `bY` act on the root vector of a root by the coordinates of the root. -/
theorem cartan_basis_lie_root (i : ι) (j : J) :
    ⁅H j, E i⁆ = (P.characterCoordinates bY (P.root i) j : ℚ) • E i := by
  simp [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]

/-- The weight basis of the lattice spans the representation space over `ℚ`. -/
theorem span_range_basis_eq_top :
    Submodule.span ℚ (Set.range fun a ↦ (D.basis a : D.carrier)) = ⊤ := by
  have h := Submodule.span_range_eq_span_range_comp_of_span_eq_top (S := ℚ) D.basis.span_eq
    D.lattice.subtype.toIntLinearMap
  rw [AddMonoidHom.coe_toIntLinearMap, AddSubgroup.coe_subtype, Subtype.range_coe,
    D.span_lattice_eq_top] at h
  exact h.symm

/-- **The root vectors act nilpotently.** A root vector raises the weights by a nonzero root, and
the representation space is spanned by finitely many weight vectors. -/
theorem isNilpotent_representation_root (i : ι) : IsNilpotent (D.representation (ιU (E i))) :=
  isNilpotent_of_isCartanWeightVector _ D.representation D.isCartanWeightVector_basis
    D.span_range_basis_eq_top (cartan_basis_lie_root bY i)
    ((LinearEquiv.map_ne_zero_iff _).2 (P.ne_zero i))

/-- The **weight lattice** of a realization: the subgroup of `X` which its weights generate. The
weights of `D` generate `X` when `D.weightLattice = ⊤`. -/
def weightLattice : Submodule ℤ X :=
  Submodule.span ℤ (Set.range D.weight)

/-- The weight lattice is the integral span of the weights. -/
theorem weightLattice_def : D.weightLattice = Submodule.span ℤ (Set.range D.weight) :=
  (rfl)

/-- Every weight lies in the weight lattice. -/
theorem weight_mem_weightLattice (a : Fin D.dim) : D.weight a ∈ D.weightLattice :=
  Submodule.subset_span ⟨a, rfl⟩

/-- The weights generate `X` exactly when their coordinates generate `J → ℤ`. -/
theorem span_range_characterCoordinates_weight_eq_top_iff :
    Submodule.span ℤ (Set.range fun a ↦ P.characterCoordinates bY (D.weight a)) = ⊤ ↔
      D.weightLattice = ⊤ := by
  have h : Submodule.span ℤ (Set.range fun a ↦ P.characterCoordinates bY (D.weight a)) =
      D.weightLattice.map (P.characterCoordinates bY).toLinearMap := by
    rw [weightLattice_def, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [h, Submodule.map_eq_top_iff]

/-- An element of `ℚ ⊗ Y` acts on a basis vector by its pairing with the weight. -/
theorem representation_baseChange_cartan_basis (z : ℚ ⊗[ℤ] Y) (a : Fin D.dim) :
    D.representation (ιU ((cartan c).baseChange ℚ z)) (D.basis a : D.carrier) =
      Module.Dual.baseChange ℚ (P.toLinearMap (D.weight a)) z • (D.basis a : D.carrier) := by
  induction z using TensorProduct.inductionOn with
  | tmul q y =>
    have h : q ⊗ₜ[ℤ] cartan c y = q • ((1 : ℚ) ⊗ₜ[ℤ] cartan c y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.baseChange_tmul, h, map_smul, map_smul, LinearMap.smul_apply,
      D.representation_cartan_basis, Module.Dual.baseChange_apply_tmul, ← Int.cast_smul_eq_zsmul ℚ,
      smul_smul, zsmul_eq_mul, mul_comm]
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw, add_smul]

variable {D}

/-- If the weights generate `X`, then an element of `ℚ ⊗ Y` which pairs to zero with every weight
is zero. -/
theorem eq_zero_of_forall_baseChange_weight_eq_zero (hD : D.weightLattice = ⊤) {z : ℚ ⊗[ℤ] Y}
    (hz : ∀ a, Module.Dual.baseChange ℚ (P.toLinearMap (D.weight a)) z = 0) : z = 0 := by
  have h (x : X) : Module.Dual.baseChange ℚ (P.toLinearMap x) z = 0 := by
    have hx : x ∈ D.weightLattice := hD ▸ Submodule.mem_top
    rw [weightLattice_def] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hz a
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul n x _ hx => simp [hx]
  refine (bY.baseChange ℚ).ext_elem fun j ↦ ?_
  -- The coordinate at `j` is the pairing with the element of `X` dual to `bY j`.
  have hcoord : bY.coord j =
      P.toLinearMap ((P.characterCoordinates bY).symm fun k ↦ bY.coord j (bY k)) :=
    bY.ext fun k ↦ by rw [toLinearMap_characterCoordinates_symm_apply]
  have hrepr (w : ℚ ⊗[ℤ] Y) :
      (bY.baseChange ℚ).repr w j = Module.Dual.baseChange ℚ (bY.coord j) w := by
    induction w using TensorProduct.inductionOn with
    | tmul q y => simp [Basis.baseChange_repr_tmul]
    | add w w' hw hw' => simp [hw, hw']
  rw [hrepr, hcoord, h, map_zero, zero_apply]

/-- If the weights generate `X`, then every nonzero cocharacter has a nonzero pairing with one of
them. -/
theorem exists_toLinearMap_weight_ne_zero (hD : D.weightLattice = ⊤) {y : Y} (hy : y ≠ 0) :
    ∃ a, P.toLinearMap (D.weight a) y ≠ 0 := by
  by_contra! h
  refine hy ((LinearMap.IsPerfPair.bijective_right P.toLinearMap).injective ?_)
  have hle : D.weightLattice ≤ LinearMap.ker (P.toLinearMap.flip y) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 h)
  rw [map_zero, ← LinearMap.ker_eq_top, ← top_le_iff, ← hD]
  exact hle

/-! ## Faithfulness -/

section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The operators of opposite root vectors have the operator of the coroot as their commutator. -/
theorem lie_representation_root_reflectionPerm (i : ι) :
    ⁅D.representation (ιU (E i)), D.representation (ιU (E (P.reflectionPerm i i)))⁆ =
      D.representation (ιU ((1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot i))) := by
  rw [lie_map_ι, ChevalleyLieAlgebra.tmul_root_lie_tmul_root_reflectionPerm]

/-- If the weights generate `X`, then every coroot acts by a nonzero operator. -/
theorem representation_cartan_coroot_ne_zero (hD : D.weightLattice = ⊤) (i : ι) :
    D.representation (ιU ((1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot i))) ≠ 0 := by
  intro h
  have hi : P.coroot i ≠ 0 := P.flip.ne_zero i
  obtain ⟨a, ha⟩ := exists_toLinearMap_weight_ne_zero hD hi
  refine smul_ne_zero (Int.cast_ne_zero.2 ha : (_ : ℚ) ≠ 0)
    (fun h0 ↦ D.basis.ne_zero a (Subtype.ext h0)) ?_
  rw [Int.cast_smul_eq_zsmul, ← D.representation_cartan_basis, h, LinearMap.zero_apply]

/-- **The root vectors act by nonzero operators** if the weights generate `X`. -/
theorem representation_root_ne_zero (hD : D.weightLattice = ⊤) (i : ι) :
    D.representation (ιU (E i)) ≠ 0 := fun h ↦
  representation_cartan_coroot_ne_zero hD i <| by
    rw [← lie_representation_root_reflectionPerm, h, zero_lie]

/-- **The `sl₂` triple of a root.** If the weights generate `X`, then the operators of the coroot,
of the root vector and of the opposite root vector form an `sl₂` triple. -/
theorem isSl2Triple_representation_root (hD : D.weightLattice = ⊤) (i : ι) :
    IsSl2Triple (D.representation (ιU ((1 : ℚ) ⊗ₜ[ℤ] cartan c (P.coroot i))))
      (D.representation (ιU (E i))) (D.representation (ιU (E (P.reflectionPerm i i)))) where
  h_ne_zero := representation_cartan_coroot_ne_zero hD i
  lie_e_f := lie_representation_root_reflectionPerm i
  lie_h_e_nsmul := by
    rw [lie_map_ι, ChevalleyLieAlgebra.tmul_cartan_coroot_lie_tmul_root, map_nsmul, map_nsmul]
  lie_h_f_nsmul := by
    rw [lie_map_ι, ChevalleyLieAlgebra.tmul_cartan_coroot_lie_tmul_root_reflectionPerm, map_neg,
      map_neg, map_nsmul, map_nsmul]

end

/-- If an element of the Lie algebra acts by zero, then its part in `ℚ ⊗ Y` and its part in every
root line act by zero on every basis vector: these parts send a basis vector to vectors of pairwise
distinct weights. -/
private theorem parts_apply_eq_zero {z : ℚ ⊗[ℤ] Y} {f : ι →₀ ℚ}
    (h : D.representation (ιU ((ChevalleyLieAlgebra.baseChangeEquiv c ℚ).symm (z, f))) = 0)
    (a : Fin D.dim) :
    Module.Dual.baseChange ℚ (P.toLinearMap (D.weight a)) z • (D.basis a : D.carrier) = 0 ∧
      ∀ i, f i • D.representation (ιU (E i)) (D.basis a : D.carrier) = 0 := by
  classical
  let := Fintype.ofFinite ι
  -- The weights `μ` and `μ + α` for the roots `α`, indexed by `Option ι`, are pairwise distinct.
  let ν : Option ι → X := fun o ↦ D.weight a + o.elim 0 P.root
  have hν : Function.Injective fun o ↦ P.characterCoordinates bY (ν o) := by
    refine (P.characterCoordinates bY).injective.comp ((add_right_injective _).comp ?_)
    rintro (_ | i) (_ | j) hij
    · rfl
    · exact (P.ne_zero j hij.symm).elim
    · exact (P.ne_zero i hij).elim
    · exact congrArg some (P.root.injective hij)
  let w : Option ι → D.carrier := fun o ↦ o.elim
    (Module.Dual.baseChange ℚ (P.toLinearMap (D.weight a)) z • (D.basis a : D.carrier))
    fun i ↦ f i • D.representation (ιU (E i)) (D.basis a : D.carrier)
  have hw (o : Option ι) :
      w o ∈ jointWeightSpace H D.representation (P.characterCoordinates bY (ν o)) := by
    rw [mem_jointWeightSpace_iff]
    rcases o with _ | i
    · simpa [w, ν] using (D.isCartanWeightVector_basis a).smul _
    · have hi := (D.isCartanWeightVector_basis a).pow_rootVector E
        (cartan_basis_lie_root bY i) 1
      rw [pow_one, one_smul, ← map_add] at hi
      exact hi.smul _
  have hsum : ∑ o, w o = 0 := by
    have h0 := congr($h (D.basis a : D.carrier))
    rw [ChevalleyLieAlgebra.baseChangeEquiv_symm_apply, map_add, map_add, LinearMap.add_apply,
      representation_baseChange_cartan_basis,
      Finsupp.sum_fintype f (fun i q ↦ q ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i) fun _ ↦
        TensorProduct.zero_tmul _ _, map_sum, map_sum, LinearMap.sum_apply,
      LinearMap.zero_apply] at h0
    rw [Fintype.sum_option]
    refine (congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ ↦ ?_)).trans h0
    have hi : f i ⊗ₜ[ℤ] ChevalleyLieAlgebra.root c i = f i • E i := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hi, map_smul, map_smul, LinearMap.smul_apply]
    rfl
  have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
    ((iSupIndep_jointWeightSpace H D.representation).comp hν) Finset.univ w
    (fun o _ ↦ hw o) hsum
  exact ⟨hzero none (Finset.mem_univ _), fun i ↦ hzero (some i) (Finset.mem_univ _)⟩

/-- **A realization whose weights generate `X` is faithful** on the Chevalley Lie algebra over `ℚ`,
with its full Cartan subalgebra `ℚ ⊗ Y`. -/
theorem injective_representation_ι (hD : D.weightLattice = ⊤) :
    Function.Injective fun x : ℚ ⊗[ℤ] ChevalleyLieAlgebra c ↦ D.representation (ιU x) := by
  intro x y hxy
  obtain ⟨⟨z, f⟩, hzf⟩ := (ChevalleyLieAlgebra.baseChangeEquiv c ℚ).symm.surjective (x - y)
  have h := parts_apply_eq_zero (D := D) (z := z) (f := f)
    (by rw [hzf, map_sub, map_sub, sub_eq_zero]; exact hxy)
  have hz : z = 0 := eq_zero_of_forall_baseChange_weight_eq_zero hD fun a ↦
    (smul_eq_zero.1 (h a).1).resolve_right fun h0 ↦ D.basis.ne_zero a (Subtype.ext h0)
  have hf : f = 0 := by
    ext i
    refine (smul_eq_zero.1 (?_ : f i • D.representation (ιU (E i)) = 0)).resolve_right
      (representation_root_ne_zero hD i)
    exact LinearMap.ext_on_range D.span_range_basis_eq_top fun a ↦ (h a).2 i
  rw [← sub_eq_zero, ← hzf, hz, hf, Prod.mk_zero_zero, map_zero]

end Realization

end RootPairing.ChevalleyConstants
