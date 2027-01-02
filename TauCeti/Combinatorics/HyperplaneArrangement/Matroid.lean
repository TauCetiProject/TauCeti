/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.HyperplaneArrangement.Geometric
public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Basic
public import TauCeti.Combinatorics.Matroid.Linear.Basic
import TauCeti.Combinatorics.HyperplaneArrangement.Whitney
import TauCeti.Combinatorics.Matroid.Flat.Interval

/-!
# The matroid of the normals of a central hyperplane arrangement

Let `A` be a hyperplane arrangement in `d → K`, over a field `K`, and let `M` be the linear matroid
of its normals: the matroid on the index type of `A` whose independent sets index the linearly
independent families of normals. If `A` is central, then the hyperplanes that contain the
intersection of the hyperplanes indexed by a finite set `B` are those indexed by the closure of `B`
in `M`. Hence the intersection poset of `A` is isomorphic to the lattice of flats of `M`, for any
index type. If moreover the index type is finite, then the characteristic polynomials of `A` and `M`
agree up to a power of the variable: `χ_A(q) = q^(n - r) χ_M(q)`, where `n` is the dimension of the
space and `r` the dimension of the span of the normals. This transfers results on the characteristic
polynomial of a matroid to finite central arrangements.

## Main definitions

* `TauCeti.Arrangement.matroidFlatOrderIso`: for a central arrangement, the order isomorphism from
  the intersection poset to the lattice of flats of the matroid of the normals, sending `X` to the
  set of indices of the hyperplanes that contain `X`.

## Main results

* `TauCeti.Arrangement.flat_subset_hyperplane_iff_mem_closure`: if the hyperplane `H_i` meets the
  intersection of those indexed by `B`, then `H_i` contains that intersection exactly when `i` is in
  the closure of `B` in `M`.
* `TauCeti.Arrangement.eRk_matroidFlatOrderIso_apply`: the isomorphism takes codimension to rank.
* `TauCeti.Arrangement.charPoly_eq_X_pow_mul_characteristicPolynomial`: `χ_A = q^(n - r) χ_M` for a
  finite central arrangement.

## References

* R. P. Stanley, *An introduction to hyperplane arrangements*, in *Geometric combinatorics*,
  IAS/Park City Math. Ser. 13, Amer. Math. Soc., 2007, Proposition 3.6 (the isomorphism of the
  intersection poset with the lattice of flats) and equation (26) (the characteristic polynomial).
-/

public section

open Finset Module OrderDual Polynomial Submodule

namespace TauCeti.Arrangement

variable {K ι d : Type*} [Field K] [Fintype d] {A : Arrangement K ι d} {M : Matroid ι}

/-- If the hyperplane `H_i` meets the flat of `B`, then it contains that flat exactly when `i` is in
the closure of `B` in the matroid of the normals. -/
theorem flat_subset_hyperplane_iff_mem_closure (hM : M.IsLinearMatroid K A.normal) {B : Finset ι}
    {i : ι} (h : (A.flat B ∩ A.hyperplane i).Nonempty) :
    A.flat B ⊆ A.hyperplane i ↔ i ∈ M.closure B := by
  rw [hM.mem_closure_iff, flat_subset_hyperplane_iff_normal_mem_span h]

/-- In a central arrangement, the hyperplanes containing the flat of `B` are those indexed by the
closure of `B` in the matroid of the normals. -/
private theorem setOf_flat_subset_hyperplane_eq_closure (hA : A.IsCentral)
    (hM : M.IsLinearMatroid K A.normal) (B : Finset ι) :
    {i | A.flat B ⊆ A.hyperplane i} = M.closure B := by
  classical
  ext i
  refine flat_subset_hyperplane_iff_mem_closure hM ?_
  rw [Set.inter_comm, ← flat_insert]
  exact hA.nonempty_flat _

/-- The order embedding of the intersection poset of a central arrangement into the lattice of flats
of the matroid of its normals that underlies `matroidFlatOrderIso`. -/
private noncomputable def matroidFlatOrderEmbedding (hA : A.IsCentral)
    (hM : M.IsLinearMatroid K A.normal) : A.IntersectionPoset ↪o M.Flat :=
  OrderEmbedding.ofMapLEIff
    (fun X ↦ ⟨{i | ofDual X.val ⊆ A.hyperplane i}, by
      obtain ⟨B, hB⟩ := IntersectionPoset.exists_flat_eq X
      rw [← hB, setOf_flat_subset_hyperplane_eq_closure hA hM]
      exact M.isFlat_closure B⟩)
    fun _ _ ↦ IntersectionPoset.le_iff_forall_subset_hyperplane.symm

/-- The underlying set of the image of `X` under `matroidFlatOrderEmbedding` consists of the indices
of the hyperplanes that contain `X`. -/
private theorem coe_matroidFlatOrderEmbedding_apply (hA : A.IsCentral)
    (hM : M.IsLinearMatroid K A.normal) (X : A.IntersectionPoset) :
    (matroidFlatOrderEmbedding hA hM X : Set ι) = {i | ofDual X.val ⊆ A.hyperplane i} := by
  simp only [matroidFlatOrderEmbedding, OrderEmbedding.coe_ofMapLEIff, Matroid.Flat.coe_mk]

/-- Every flat of the matroid of the normals is the image of the flat of a basis of it. -/
private theorem matroidFlatOrderEmbedding_surjective (hA : A.IsCentral)
    (hM : M.IsLinearMatroid K A.normal) :
    Function.Surjective (matroidFlatOrderEmbedding hA hM) := by
  intro F
  obtain ⟨I, hI⟩ := M.exists_isBasis' F
  have hfin : I.Finite := (hM.indep_iff.1 hI.indep).finite
  refine ⟨IntersectionPoset.ofFlat A hfin.toFinset (hA.nonempty_flat _), SetLike.coe_injective ?_⟩
  rw [coe_matroidFlatOrderEmbedding_apply, IntersectionPoset.val_ofFlat, ofDual_toDual,
    setOf_flat_subset_hyperplane_eq_closure hA hM, hfin.coe_toFinset]
  rw [hI.closure_eq_closure, F.isFlat.closure]

/-- The intersection poset of a central arrangement is isomorphic to the lattice of flats of the
matroid of its normals: an element `X` corresponds to the set of indices of the hyperplanes that
contain `X`. -/
noncomputable def matroidFlatOrderIso (hA : A.IsCentral) (hM : M.IsLinearMatroid K A.normal) :
    A.IntersectionPoset ≃o M.Flat :=
  OrderIso.ofSurjective _ (matroidFlatOrderEmbedding_surjective hA hM)

/-- The underlying set of the flat of the matroid corresponding to `X` consists of the indices of
the hyperplanes that contain `X`. -/
@[simp]
theorem coe_matroidFlatOrderIso_apply (hA : A.IsCentral) (hM : M.IsLinearMatroid K A.normal)
    (X : A.IntersectionPoset) :
    (matroidFlatOrderIso hA hM X : Set ι) = {i | ofDual X.val ⊆ A.hyperplane i} := by
  rw [matroidFlatOrderIso, OrderIso.ofSurjective_apply, coe_matroidFlatOrderEmbedding_apply]

/-- An index is in the flat of the matroid corresponding to `X` exactly when its hyperplane
contains `X`. -/
@[simp]
theorem mem_matroidFlatOrderIso_apply (hA : A.IsCentral) (hM : M.IsLinearMatroid K A.normal)
    {X : A.IntersectionPoset} {i : ι} :
    i ∈ matroidFlatOrderIso hA hM X ↔ ofDual X.val ⊆ A.hyperplane i := by
  rw [← SetLike.mem_coe, coe_matroidFlatOrderIso_apply, Set.mem_ofPred_eq]

/-- The flat of `B` corresponds to the closure of `B` in the matroid of the normals. -/
@[simp]
theorem matroidFlatOrderIso_ofFlat (hA : A.IsCentral) (hM : M.IsLinearMatroid K A.normal)
    {B : Finset ι} (hB : (A.flat B).Nonempty) :
    matroidFlatOrderIso hA hM (IntersectionPoset.ofFlat A B hB) = Matroid.Flat.closure M B := by
  apply SetLike.coe_injective
  rw [coe_matroidFlatOrderIso_apply, IntersectionPoset.val_ofFlat, ofDual_toDual,
    setOf_flat_subset_hyperplane_eq_closure hA hM, Matroid.Flat.coe_closure]

/-- The hyperplane `H_i` corresponds to the closure of `{i}` in the matroid of the normals. -/
@[simp]
theorem matroidFlatOrderIso_hyperplaneFlat (hA : A.IsCentral) (hM : M.IsLinearMatroid K A.normal)
    (i : ι) :
    matroidFlatOrderIso hA hM (hyperplaneFlat A i) = Matroid.Flat.closure M {i} := by
  classical
  rw [hyperplaneFlat_def, matroidFlatOrderIso_ofFlat, coe_singleton]

/-- The whole space corresponds to the least flat of the matroid of the normals. -/
@[simp]
theorem matroidFlatOrderIso_space (hA : A.IsCentral) (hM : M.IsLinearMatroid K A.normal) :
    matroidFlatOrderIso hA hM (IntersectionPoset.space A) = ⊥ := by
  rw [← IntersectionPoset.bot_eq_space, OrderIso.map_bot]

/-- A flat `F` of the matroid of the normals corresponds to the intersection of the hyperplanes
indexed by `F`. -/
@[simp]
theorem val_matroidFlatOrderIso_symm_apply (hA : A.IsCentral) (hM : M.IsLinearMatroid K A.normal)
    (F : M.Flat) :
    ((matroidFlatOrderIso hA hM).symm F).val = toDual (⋂ i ∈ F, A.hyperplane i) := by
  obtain ⟨X, rfl⟩ := (matroidFlatOrderIso hA hM).surjective F
  simp only [OrderIso.symm_apply_apply, mem_matroidFlatOrderIso_apply,
    IntersectionPoset.iInter_hyperplane_eq, toDual_ofDual]

/-- The rank of the flat of the matroid corresponding to `X` is the codimension of `X`. -/
@[simp↓] -- `↓`: otherwise `coe_matroidFlatOrderIso_apply` would rewrite the argument first.
theorem eRk_matroidFlatOrderIso_apply (hA : A.IsCentral) (hM : M.IsLinearMatroid K A.normal)
    (X : A.IntersectionPoset) :
    M.eRk (matroidFlatOrderIso hA hM X : Set ι) = IntersectionPoset.codim X := by
  rw [Matroid.Flat.eRk_eq_height, Order.height_orderIso, height_eq_codim]

/-! ### The characteristic polynomial -/

/-- The characteristic polynomial of a finite central arrangement in a space of dimension `n` is
`q^(n - r)` times the characteristic polynomial of the matroid of its normals, where `r` is the
dimension of the span of the normals. -/
theorem charPoly_eq_X_pow_mul_characteristicPolynomial [Finite ι] (hA : A.IsCentral)
    (hM : M.IsLinearMatroid K A.normal) :
    A.charPoly = X ^ (Fintype.card d - finrank K (span K (Set.range A.normal))) *
      M.characteristicPolynomial := by
  classical
  have := Fintype.ofFinite ι
  have hground : M.ground_finite.toFinset.powerset = univ := by
    ext B
    simp [hM.ground_eq]
  rw [charPoly_eq_sum, filter_true_of_mem fun B _ ↦ hA.nonempty_flat B,
    M.characteristicPolynomial_eq_sum, hground, mul_sum]
  refine sum_congr rfl fun B _ ↦ ?_
  have hB := finrank_vectorSpan_flat_add_finrank_span_normal (hA.nonempty_flat B)
  have hle : finrank K (span K (A.normal '' B)) ≤ finrank K (span K (Set.range A.normal)) :=
    Submodule.finrank_mono (span_mono (Set.image_subset_range _ _))
  have hn : finrank K (span K (Set.range A.normal)) ≤ Fintype.card d :=
    (Submodule.finrank_le _).trans_eq (finrank_fintype_fun_eq_card K)
  rw [hM.eRk_eq_finrank, hM.eRank_eq_finrank, ENat.toNat_natCast, ENat.toNat_natCast,
    mul_left_comm, ← pow_add]
  congr 2
  omega

end TauCeti.Arrangement
