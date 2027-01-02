/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.OrbitType.Basic
public import TauCeti.LinearAlgebra.Matrix.SimilarityClass
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.End.OrbitType.Charpoly
import TauCeti.LinearAlgebra.End.OrbitType.Realization
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.Logic.Equiv.Basic

/-!
# The classification of similarity classes by their orbit types

The orbit type of an endomorphism of a finite-dimensional vector space over a field `K` assigns a
partition `Φ f` to each monic irreducible polynomial `f` over `K`. It is invariant under similarity,
so it is defined on similarity classes, and there it is a complete invariant: the similarity classes
of square matrices of all sizes correspond to the families `Φ` with all but finitely many `Φ f`
empty. The matrices in the class of `Φ` have `∑ f, |Φ f| * deg f` rows, so fixing this number gives
the conjugacy classes of the endomorphisms of one vector space, or of the matrices of one size.

These are the conjugacy classes of the monoids of all endomorphisms and of all matrices, invertible
or not; two elements are conjugate exactly when an invertible element conjugates one into the other.
The classification of the same classes by invariant factors is `TauCeti.conjClassesMatrixEquiv`.

## Main definitions

* `TauCeti.SimilarityClass.orbitType`: the orbit type of a similarity class.
* `TauCeti.SimilarityClass.orbitTypeEquiv`: similarity classes of all sizes correspond to families
  of partitions, all but finitely many of them empty.
* `TauCeti.SimilarityClass.orbitTypeEquivOfDim`: the classes of `n × n` matrices correspond to the
  families with `∑ f, |Φ f| * deg f = n`.
* `TauCeti.conjClassesEndEquivPartitionFamily`: the same for the conjugacy classes of the
  endomorphisms of a vector space.
* `TauCeti.conjClassesMatrixEquivPartitionFamily`: the same for the conjugacy classes of square
  matrices.

## Main results

* `TauCeti.SimilarityClass.orbitType_injective`: the orbit type is a complete invariant.
* `TauCeti.SimilarityClass.finsum_orbitType_fst_mul_natDegree`,
  `TauCeti.SimilarityClass.charpoly_eq_finprod_orbitType`: the size and the characteristic
  polynomial of the matrices in a class, from the orbit type.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §1.10, pp. 90–91.
* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447, §1.
* The correspondence follows the proof of `numConjClasses_eq_card_types` in
  `EnumerativeCombinatorics/FiniteFieldMatrix/OrbitType.lean` (C. Defant), which constructs it for
  the `n × n` matrices over a finite field, of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0.
-/

public section

open Module TauCeti.Polynomial

namespace TauCeti

variable {K : Type*} [Field K]

namespace SimilarityClass

/-- **The orbit type of a similarity class**: the common orbit type of the endomorphisms in the
class (`Module.End.orbitType_similarityClass_ofEnd`). -/
noncomputable def orbitType (c : SimilarityClass K) (f : MonicIrreducible K) :
    Σ m : ℕ, m.Partition :=
  c.rep.orbitType f

/-- The orbit type of the chosen representative of a similarity class is the orbit type of the
class. -/
@[simp]
theorem orbitType_rep (c : SimilarityClass K) : c.rep.orbitType = c.orbitType :=
  (rfl)

/-- The orbit type of the class of `g` is the orbit type of `g`. -/
@[simp]
theorem _root_.Module.End.orbitType_similarityClass_ofEnd {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (g : End K V) : (ofEnd g).orbitType = g.orbitType :=
  End.orbitType_eq_orbitType_iff.2 (ofEnd_eq_iff.1 (ofEnd_rep (ofEnd g)))

/-- The orbit type of the class of a matrix `A` is the orbit type of the endomorphism `v ↦ A v`. -/
@[simp]
theorem _root_.Matrix.orbitType_similarityClass_mk {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    orbitType ⟨n, .mk A⟩ = End.orbitType (Matrix.toLin' A) := by
  rw [← ofEnd_toLin', End.orbitType_similarityClass_ofEnd]

/-- **The orbit type is a complete invariant**: similarity classes with the same orbit type are
equal. -/
theorem orbitType_injective : Function.Injective (orbitType (K := K)) := fun c d h ↦ by
  rw [← ofEnd_rep c, ← ofEnd_rep d] at h ⊢
  rwa [End.orbitType_similarityClass_ofEnd, End.orbitType_similarityClass_ofEnd,
    End.orbitType_eq_orbitType_iff, ← ofEnd_eq_iff] at h

/-- Two similarity classes have the same orbit type exactly when they are equal. -/
@[simp]
theorem orbitType_inj {c d : SimilarityClass K} : c.orbitType = d.orbitType ↔ c = d :=
  orbitType_injective.eq_iff

/-- The orbit type of a similarity class is nonempty at only finitely many monic irreducible
polynomials. -/
theorem finite_setOf_orbitType_fst_ne_zero (c : SimilarityClass K) :
    {f | (c.orbitType f).1 ≠ 0}.Finite :=
  c.rep.finite_setOf_orbitType_fst_ne_zero

/-- The numbers partitioned by the orbit type of a similarity class, weighted by the degrees of the
monic irreducible polynomials, add up to the size of the matrices in the class. -/
theorem finsum_orbitType_fst_mul_natDegree (c : SimilarityClass K) :
    ∑ᶠ f : MonicIrreducible K, (c.orbitType f).1 * f.val.natDegree = c.dim := by
  rw [← ofEnd_rep c, End.orbitType_similarityClass_ofEnd, dim_ofEnd,
    ← c.rep.finsum_natDegree_mul_orbitType_fst]
  simp_rw [mul_comm]

/-- The characteristic polynomial of a similarity class is the product of `f ^ |Φ f|` over the monic
irreducible polynomials `f`, where `|Φ f|` is the number partitioned by the orbit type at `f`. -/
theorem charpoly_eq_finprod_orbitType (c : SimilarityClass K) :
    c.charpoly = ∏ᶠ f : MonicIrreducible K, f.val ^ (c.orbitType f).1 := by
  rw [← ofEnd_rep c, charpoly_ofEnd, End.orbitType_similarityClass_ofEnd,
    End.charpoly_eq_finprod_orbitType]

variable (K) in
/-- **The classification of similarity classes by orbit types.** The similarity classes of square
matrices of all sizes over a field `K` correspond to the families of partitions, indexed by the
monic irreducible polynomials over `K`, of which all but finitely many are empty. A class goes to
its orbit type. -/
noncomputable def orbitTypeEquiv : SimilarityClass K ≃
    {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition // {f | (Φ f).1 ≠ 0}.Finite} :=
  Equiv.ofBijective (fun c ↦ ⟨c.orbitType, c.finite_setOf_orbitType_fst_ne_zero⟩)
    ⟨fun _ _ h ↦ orbitType_injective (congrArg Subtype.val h), fun ⟨Φ, hΦ⟩ ↦
      have ⟨g, hg⟩ := (End.exists_orbitType_eq_iff
        (V := Fin (∑ᶠ f : MonicIrreducible K, f.val.natDegree * (Φ f).1) → K)).2
          ⟨hΦ, (finrank_fin_fun K).symm⟩
      ⟨ofEnd g, Subtype.ext (g.orbitType_similarityClass_ofEnd.trans hg)⟩⟩

/-- The family of partitions corresponding to a similarity class is its orbit type. -/
@[simp]
theorem coe_orbitTypeEquiv_apply (c : SimilarityClass K) :
    (orbitTypeEquiv K c).val = c.orbitType :=
  (rfl)

/-- The similarity class corresponding to a family of partitions has this family as its orbit
type. -/
@[simp]
theorem orbitType_orbitTypeEquiv_symm
    (Φ : {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition // {f | (Φ f).1 ≠ 0}.Finite}) :
    ((orbitTypeEquiv K).symm Φ).orbitType = Φ.val := by
  rw [← coe_orbitTypeEquiv_apply, Equiv.apply_symm_apply]

/-- The similarity class corresponding to a family `Φ` of partitions has size
`∑ f, |Φ f| * deg f`. -/
@[simp]
theorem dim_orbitTypeEquiv_symm
    (Φ : {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition // {f | (Φ f).1 ≠ 0}.Finite}) :
    ((orbitTypeEquiv K).symm Φ).dim = ∑ᶠ f : MonicIrreducible K, (Φ.val f).1 * f.val.natDegree := by
  rw [← finsum_orbitType_fst_mul_natDegree, orbitType_orbitTypeEquiv_symm]

variable (K) in
/-- **The classification of similarity classes of a given size.** The similarity classes of
`n × n` matrices over a field `K` correspond to the families `Φ` of partitions, indexed by the monic
irreducible polynomials over `K`, with all but finitely many `Φ f` empty and
`∑ f, |Φ f| * deg f = n`. A class goes to its orbit type. -/
noncomputable def orbitTypeEquivOfDim (n : ℕ) : {c : SimilarityClass K // c.dim = n} ≃
    {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition //
      {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = n} :=
  ((orbitTypeEquiv K).subtypeEquiv fun c ↦ by
    rw [coe_orbitTypeEquiv_apply, finsum_orbitType_fst_mul_natDegree]).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ fun Φ : MonicIrreducible K → Σ m : ℕ, m.Partition ↦
      ∑ᶠ f, (Φ f).1 * f.val.natDegree = n)

/-- The family of partitions corresponding to a similarity class of size `n` is its orbit type. -/
@[simp]
theorem coe_orbitTypeEquivOfDim_apply {n : ℕ} (c : {c : SimilarityClass K // c.dim = n}) :
    (orbitTypeEquivOfDim K n c).val = c.val.orbitType :=
  (rfl)

/-- The similarity class of size `n` corresponding to a family of partitions has this family as its
orbit type. -/
@[simp]
theorem orbitType_orbitTypeEquivOfDim_symm {n : ℕ}
    (Φ : {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition //
      {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = n}) :
    ((orbitTypeEquivOfDim K n).symm Φ).val.orbitType = Φ.val := by
  rw [← coe_orbitTypeEquivOfDim_apply, Equiv.apply_symm_apply]

end SimilarityClass

variable (K) in
/-- **The classification of endomorphisms up to conjugation.** The conjugacy classes of the
endomorphisms of a finite-dimensional vector space `V` over a field `K` correspond to the families
`Φ` of partitions, indexed by the monic irreducible polynomials over `K`, with all but finitely many
`Φ f` empty and `∑ f, |Φ f| * deg f = dim V`. The class of `g` goes to the orbit type of `g`
(`Module.End.coe_conjClassesEndEquivPartitionFamily_mk`). -/
noncomputable def conjClassesEndEquivPartitionFamily (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : ConjClasses (End K V) ≃
      {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition //
        {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = finrank K V} :=
  (LinearMap.toMatrixAlgEquiv (finBasis K V)).toMulEquiv.conjClassesEquiv.trans <|
    (Equiv.sigmaSubtype (finrank K V)).symm.trans <|
      SimilarityClass.orbitTypeEquivOfDim K (finrank K V)

/-- The family of partitions corresponding to the conjugacy class of `g` is the orbit type
of `g`. -/
@[simp]
theorem _root_.Module.End.coe_conjClassesEndEquivPartitionFamily_mk {V : Type*} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (g : End K V) :
    (conjClassesEndEquivPartitionFamily K V (.mk g)).val = g.orbitType := by
  rw [← g.orbitType_similarityClass_ofEnd,
    SimilarityClass.ofEnd_eq_mk_toMatrix (finBasis K V), ← LinearMap.toMatrixAlgEquiv_eq_toMatrix]
  simp [conjClassesEndEquivPartitionFamily]

/-- The conjugacy class corresponding to a family `Φ` of partitions is the class of `g` exactly when
`g` has the orbit type `Φ`. -/
@[simp]
theorem conjClassesEndEquivPartitionFamily_symm_eq_mk_iff {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {g : End K V}
    {Φ : {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition //
      {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = finrank K V}} :
    (conjClassesEndEquivPartitionFamily K V).symm Φ = .mk g ↔ g.orbitType = Φ.val := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, g.coe_conjClassesEndEquivPartitionFamily_mk, eq_comm]

variable (K) in
/-- **The classification of square matrices up to conjugation.** The conjugacy classes of square
matrices over a field `K` with rows and columns indexed by `n` correspond to the families `Φ` of
partitions, indexed by the monic irreducible polynomials over `K`, with all but finitely many `Φ f`
empty and `∑ f, |Φ f| * deg f` the size of `n`. The class of `A` goes to the orbit type of the
endomorphism `v ↦ A v` (`Matrix.coe_conjClassesMatrixEquivPartitionFamily_mk`). -/
noncomputable def conjClassesMatrixEquivPartitionFamily (n : Type*) [Fintype n] [DecidableEq n] :
    ConjClasses (Matrix n n K) ≃
      {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition //
        {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = Fintype.card n} :=
  (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] _).toMulEquiv.conjClassesEquiv.trans <|
    (conjClassesEndEquivPartitionFamily K (n → K)).trans <|
      Equiv.subtypeEquivRight fun _ ↦ by rw [finrank_fintype_fun_eq_card]

/-- The family of partitions corresponding to the conjugacy class of a matrix `A` is the orbit type
of the endomorphism `v ↦ A v`. -/
@[simp]
theorem _root_.Matrix.coe_conjClassesMatrixEquivPartitionFamily_mk {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n K) :
    (conjClassesMatrixEquivPartitionFamily K n (.mk A)).val = End.orbitType (Matrix.toLin' A) := by
  rw [← End.orbitType_eq_of_apply_eq (g := Matrix.toLinAlgEquiv' A) (h := Matrix.toLin' A)
    (.refl K _) fun v ↦ by simp]
  simp [conjClassesMatrixEquivPartitionFamily]

/-- The conjugacy class corresponding to a family `Φ` of partitions is the class of the matrix `A`
exactly when the endomorphism `v ↦ A v` has the orbit type `Φ`. -/
@[simp]
theorem conjClassesMatrixEquivPartitionFamily_symm_eq_mk_iff {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n K}
    {Φ : {Φ : MonicIrreducible K → Σ m : ℕ, m.Partition //
      {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = Fintype.card n}} :
    (conjClassesMatrixEquivPartitionFamily K n).symm Φ = .mk A ↔
      End.orbitType (Matrix.toLin' A) = Φ.val := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, A.coe_conjClassesMatrixEquivPartitionFamily_mk,
    eq_comm]

end TauCeti
