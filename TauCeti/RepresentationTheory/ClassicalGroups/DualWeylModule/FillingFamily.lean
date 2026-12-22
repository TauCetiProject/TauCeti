/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.BaseChange
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.LinearDual
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.RowDegree
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Families of fillings whose bideterminants form a basis

Let `μ` be a Young diagram with at most `n` rows. A family `I : ι → filling` of fillings of `μ`
by the rows of the `N × n` matrix of variables is a **bideterminant basis family**
(`TauCeti.DualWeylModule.IsBideterminantBasis`) if the bideterminants of the fillings `I k`,
for `k : ι`, are linearly independent over `ℤ` and span the dual Weyl lattice `∇_ℤ(μ)`. The
semistandard tableaux are such a family
(`TauCeti.DualWeylModule.isBideterminantBasis_ssytFilling`). This file shows that the basis
property, the character and the weight multiplicities do not depend on the family used.

* Over every commutative ring `R` the bideterminants of a bideterminant basis family form an
  `R`-basis of `∇_R(μ)` (`TauCeti.DualWeylModule.IsBideterminantBasis.basis`): this is the base
  change of the `ℤ`-basis along `∇_R(μ) ≅ R ⊗ ∇_ℤ(μ)`. So the condition over `ℤ` is the same as
  the condition over every commutative ring
  (`TauCeti.DualWeylModule.isBideterminantBasis_iff_forall`).
* Two bideterminant basis families differ by a matrix with integer entries and an inverse with
  integer entries, which expresses one family in the other over every commutative ring
  (`TauCeti.DualWeylModule.IsBideterminantBasis.exists_int_matrix`).
* The bideterminant of every filling `T` is a weight vector for the diagonal torus, of weight
  the content of `T` (`TauCeti.DualWeylModule.fillingWeight`,
  `TauCeti.DualWeylModule.mvPolynomialMulLeft_diagonal_bideterminant_filling`). Computing the
  trace of the action of `diagonal u` in two bases shows that the content generating function of
  every bideterminant basis family is the Schur polynomial
  (`TauCeti.DualWeylModule.IsBideterminantBasis.sum_prod_pow_fillingWeight`), which gives Weyl's
  character formula for the family
  (`TauCeti.DualWeylModule.IsBideterminantBasis.sum_prod_pow_fillingWeight_mul_det`). Comparing
  coefficients, the contents of the fillings of the family are those of the semistandard
  tableaux, with multiplicities
  (`TauCeti.DualWeylModule.IsBideterminantBasis.card_filter_fillingWeight_eq`). Over a
  commutative ring the character identity is a trace comparison; the weight multiplicities then
  give it over every commutative semiring.

## Main definitions

* `TauCeti.DualWeylModule.IsBideterminantBasis`: the bideterminants of a family of fillings form a
  `ℤ`-basis of the dual Weyl lattice.
* `TauCeti.DualWeylModule.IsBideterminantBasis.basis`: the `R`-basis of `∇_R(μ)` they give over a
  commutative ring `R`.

## References

* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129-165.
-/

public section

open MvPolynomial Finset
open scoped TensorProduct

namespace TauCeti

namespace DualWeylModule

variable {N n : ℕ} {μ : YoungDiagram}

/-! ### Bideterminant basis families -/

/-- A family `I : ι → filling` of fillings of the Young diagram `μ` by the rows of the `N × n`
matrix of variables is a **bideterminant basis family** if the bideterminants of the fillings
`I k`, for `k : ι`, are linearly independent over `ℤ` and span the dual Weyl lattice `∇_ℤ(μ)`. By
`TauCeti.DualWeylModule.isBideterminantBasis_iff_forall` this is the same as asking for this over
every commutative ring. -/
def IsBideterminantBasis (hμ : μ.colLen 0 ≤ n) {ι : Type*}
    (I : ι → ∀ i j : ℕ, (i, j) ∈ μ → Fin N) : Prop :=
  LinearIndependent ℤ (fun x => bideterminant ℤ μ hμ (I x)) ∧
    Submodule.span ℤ (Set.range fun x => bideterminant ℤ μ hμ (I x)) =
      dualWeylModule ℤ N fun s : Fin n => μ.rowLen s

/-- The defining condition of `TauCeti.DualWeylModule.IsBideterminantBasis`: the bideterminants
are linearly independent over `ℤ` and span the dual Weyl lattice. -/
theorem isBideterminantBasis_iff {hμ : μ.colLen 0 ≤ n} {ι : Type*}
    {I : ι → ∀ i j : ℕ, (i, j) ∈ μ → Fin N} :
    IsBideterminantBasis hμ I ↔ LinearIndependent ℤ (fun x => bideterminant ℤ μ hμ (I x)) ∧
      Submodule.span ℤ (Set.range fun x => bideterminant ℤ μ hμ (I x)) =
        dualWeylModule ℤ N fun s : Fin n => μ.rowLen s :=
  Iff.rfl

variable (N) in
/-- **The semistandard tableaux are a bideterminant basis family.** -/
theorem isBideterminantBasis_ssytFilling (hμ : μ.colLen 0 ≤ n) :
    IsBideterminantBasis hμ fun T : BoundedSSYT N μ => ssytFilling T :=
  ⟨linearIndependent_bideterminant_ssytFilling ℤ N μ hμ, span_bideterminant_ssytFilling_eq ℤ N hμ⟩

namespace IsBideterminantBasis

variable {hμ : μ.colLen 0 ≤ n} {ι : Type*} {I : ι → ∀ i j : ℕ, (i, j) ∈ μ → Fin N}

/-- The `ℤ`-basis of the dual Weyl lattice formed by the bideterminants of a bideterminant basis
family. -/
private noncomputable def intBasis (h : IsBideterminantBasis hμ I) :
    Module.Basis ι ℤ (dualWeylModule ℤ N fun s : Fin n => μ.rowLen s) :=
  Module.Basis.ofSpanEq h.1 h.2

/-- **A bideterminant basis family gives a basis over every commutative ring**: over a
commutative ring `R`, the bideterminants of the fillings `I k`, for `k : ι`, form an `R`-basis
of the dual Weyl module `∇_R(μ)`, the base change of the `ℤ`-basis of `∇_ℤ(μ)`. -/
noncomputable def basis (h : IsBideterminantBasis hμ I) (R : Type*) [CommRing R] :
    Module.Basis ι R (dualWeylModule R N fun s : Fin n => μ.rowLen s) :=
  (isBaseChange_baseChangeMap ℤ R N hμ).basis h.intBasis

/-- The basis vector of `TauCeti.DualWeylModule.IsBideterminantBasis.basis` at `x` is the
bideterminant of `I x`. -/
@[simp]
theorem coe_basis (h : IsBideterminantBasis hμ I) (R : Type*) [CommRing R] (x : ι) :
    (h.basis R x : MvPolynomial (Fin N × Fin n) R) = bideterminant R μ hμ (I x) := by
  rw [basis, IsBaseChange.basis_apply, coe_baseChangeMap_apply, intBasis,
    Module.Basis.coe_ofSpanEq, algebraMap_int_eq, map_bideterminant]

/-- Coefficient extension sends each family basis vector to the corresponding basis vector. -/
@[simp]
theorem baseChangeMap_basis (h : IsBideterminantBasis hμ I) (R S : Type*)
    [CommRing R] [CommRing S] [Algebra R S] (x : ι) :
    baseChangeMap R S N (fun s : Fin n => μ.rowLen s) (h.basis R x) = h.basis S x := by
  apply Subtype.ext
  simp only [coe_baseChangeMap_apply, coe_basis, map_bideterminant]

/-- The inverse tensor comparison sends a family basis vector to its pure tensor over the
original ring. -/
@[simp]
theorem baseChangeEquiv_symm_basis (h : IsBideterminantBasis hμ I) (R S : Type*)
    [CommRing R] [CommRing S] [Algebra R S] (x : ι) :
    (baseChangeEquiv R S N hμ).symm (h.basis S x) = 1 ⊗ₜ[R] h.basis R x := by
  apply (baseChangeEquiv R S N hμ).injective
  simp only [LinearEquiv.apply_symm_apply, baseChangeEquiv_tmul, one_smul,
    h.baseChangeMap_basis]

/-- Over every commutative ring, the bideterminants of a bideterminant basis family are linearly
independent. -/
theorem linearIndependent (h : IsBideterminantBasis hμ I) (R : Type*) [CommRing R] :
    LinearIndependent R fun x => bideterminant R μ hμ (I x) := by
  simpa only [coe_basis] using (h.basis R).linearIndependent_coe_basis

/-- Over every commutative ring, the bideterminants of a bideterminant basis family span the
dual Weyl module. -/
theorem span_eq (h : IsBideterminantBasis hμ I) (R : Type*) [CommRing R] :
    Submodule.span R (Set.range fun x => bideterminant R μ hμ (I x)) =
      dualWeylModule R N fun s : Fin n => μ.rowLen s := by
  simpa only [coe_basis] using (h.basis R).span_range_coe

/-- A bideterminant basis family is indexed by a set in bijection with the semistandard
tableaux. -/
theorem nonempty_equivBoundedSSYT (h : IsBideterminantBasis hμ I) :
    Nonempty (ι ≃ BoundedSSYT N μ) :=
  ⟨h.intBasis.indexEquiv (standardBasis ℤ N hμ)⟩

/-- A bideterminant basis family has as many members as there are semistandard tableaux. -/
theorem card_eq [Fintype ι] (h : IsBideterminantBasis hμ I) :
    Fintype.card ι = Fintype.card (BoundedSSYT N μ) :=
  Fintype.card_congr h.nonempty_equivBoundedSSYT.some

/-- Over every commutative ring, the bideterminants of a bideterminant basis family `I'` are the
combinations of those of `I` with the integer transition matrix. -/
private theorem sum_toMatrix_smul [Fintype ι] {ι' : Type*}
    {I' : ι' → ∀ i j : ℕ, (i, j) ∈ μ → Fin N} (h : IsBideterminantBasis hμ I) (R : Type*)
    [CommRing R] (h' : IsBideterminantBasis hμ I') (x' : ι') :
    bideterminant R μ hμ (I' x') =
      ∑ x, h.intBasis.toMatrix h'.intBasis x x' • bideterminant R μ hμ (I x) := by
  have h₀ := congrArg Subtype.val ((h.basis R).sum_repr (h'.basis R x')).symm
  rw [h'.coe_basis R x', Submodule.coe_sum] at h₀
  rw [h₀]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [SetLike.val_smul, h.coe_basis R x, basis, basis, IsBaseChange.basis_apply,
    IsBaseChange.basis_repr_comp_apply, Module.Basis.toMatrix_apply, algebraMap_smul]

/-- **Two bideterminant basis families differ by a unimodular integer matrix.** For two
bideterminant basis families `I` and `I'` there are integer matrices `A` and `B`, inverse to each
other, such that over every commutative ring `R` the bideterminant of `I' x'` is the integer
combination `∑ x, A x x' • b_{I x}` and the bideterminant of `I x` is `∑ x', B x' x • b_{I' x'}`. -/
theorem exists_int_matrix [Fintype ι] [DecidableEq ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {I' : ι' → ∀ i j : ℕ, (i, j) ∈ μ → Fin N} (h : IsBideterminantBasis hμ I)
    (h' : IsBideterminantBasis hμ I') :
    ∃ (A : Matrix ι ι' ℤ) (B : Matrix ι' ι ℤ), A * B = 1 ∧ B * A = 1 ∧
      (∀ (R : Type*) [CommRing R] (x' : ι'),
        bideterminant R μ hμ (I' x') = ∑ x, A x x' • bideterminant R μ hμ (I x)) ∧
      ∀ (R : Type*) [CommRing R] (x : ι),
        bideterminant R μ hμ (I x) = ∑ x', B x' x • bideterminant R μ hμ (I' x') :=
  ⟨h.intBasis.toMatrix h'.intBasis, h'.intBasis.toMatrix h.intBasis,
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    fun R _ => h.sum_toMatrix_smul R h', fun R _ => h'.sum_toMatrix_smul R h⟩

/-! ### The character -/

/-- In the basis of a bideterminant basis family the trace of `diagonal u` is the content
generating function of the family. -/
private theorem trace_mulLeftMap_diagonal [Fintype ι] (h : IsBideterminantBasis hμ I) {R : Type*}
    [CommRing R] (u : Fin N → R) :
    LinearMap.trace R _ (mulLeftMap (d := fun s : Fin n => μ.rowLen s) (Matrix.diagonal u)) =
      ∑ x, ∏ a, u a ^ fillingWeight (I x) a := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R (h.basis R), Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : mulLeftMap (d := fun s : Fin n => μ.rowLen s) (Matrix.diagonal u) (h.basis R x) =
      (∏ a, u a ^ fillingWeight (I x) a) • h.basis R x :=
    Subtype.ext <| by
      rw [SetLike.val_smul, coe_mulLeftMap_apply, h.coe_basis R x,
        mvPolynomialMulLeft_diagonal_bideterminant_filling]
  simp [LinearMap.toMatrix_apply, hx]

/-- Over a commutative ring, the content generating functions of two bideterminant basis families
agree, both being the trace of `diagonal u`. -/
private theorem sum_prod_pow_fillingWeight_eq_of_commRing [Fintype ι] {ι' : Type*} [Fintype ι']
    {I' : ι' → ∀ i j : ℕ, (i, j) ∈ μ → Fin N} (h : IsBideterminantBasis hμ I)
    (h' : IsBideterminantBasis hμ I') {R : Type*} [CommRing R] (u : Fin N → R) :
    ∑ x, ∏ a, u a ^ fillingWeight (I x) a = ∑ x', ∏ a, u a ^ fillingWeight (I' x') a := by
  rw [← h.trace_mulLeftMap_diagonal, h'.trace_mulLeftMap_diagonal]

/-- **A bideterminant basis family has the contents of the semistandard tableaux.** For every
`w : Fin N → ℕ`, a bideterminant basis family has as many members of content `w` as there are
semistandard tableaux of shape `μ` in `N` letters of weight `w`. -/
theorem card_filter_fillingWeight_eq [Fintype ι] (h : IsBideterminantBasis hμ I)
    (w : Fin N → ℕ) :
    #{x | fillingWeight (I x) = w} = #{T : BoundedSSYT N μ | ⇑(BoundedSSYT.weight T) = w} := by
  classical
  have hcoeff := congrArg (·.coeff (Finsupp.equivFunOnFinite.symm w))
    (h.sum_prod_pow_fillingWeight_eq_of_commRing (isBideterminantBasis_ssytFilling N hμ)
      (R := MvPolynomial (Fin N) ℤ) X)
  have hind : ∀ k : Fin N → ℕ, (Finsupp.equivFunOnFinite.symm w =
      Finsupp.indicator univ fun i _ => k i) ↔ k = w := fun k => by
    simp only [Finsupp.ext_iff, Finsupp.coe_equivFunOnFinite_symm, Finsupp.indicator_apply,
      mem_univ, dite_true, funext_iff, eq_comm (a := w _)]
  simp only [coeff_sum, coeff_prod_X_pow, hind, fillingWeight_ssytFilling, Finset.sum_boole,
    Nat.cast_inj] at hcoeff
  exact hcoeff

/-- **The character of a bideterminant basis family is the Schur polynomial.** For every
bideterminant basis family `I` and every `u : Fin N → R` over a commutative semiring `R`, the sum
over the family of the content monomials `∏ a, u a ^ fillingWeight (I x) a` is the Schur
polynomial of `μ` in `N` variables at `u`. -/
theorem sum_prod_pow_fillingWeight [Fintype ι] (h : IsBideterminantBasis hμ I) {R : Type*}
    [CommSemiring R] (u : Fin N → R) :
    ∑ x, ∏ a, u a ^ fillingWeight (I x) a = eval u (diagramSchurPoly N R μ) := by
  classical
  let e : ∀ w : Fin N → ℕ, {x // fillingWeight (I x) = w} ≃
      {T : BoundedSSYT N μ // ⇑(BoundedSSYT.weight T) = w} := fun w =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, h.card_filter_fillingWeight_eq w])
  rw [eval_diagramSchurPoly]
  refine Fintype.sum_equiv (((Equiv.sigmaFiberEquiv fun x => fillingWeight (I x)).symm.trans
    (Equiv.sigmaCongrRight e)).trans
      (Equiv.sigmaFiberEquiv fun T : BoundedSSYT N μ => ⇑(BoundedSSYT.weight T))) _ _ fun x =>
    -- the image of `x` is the tableau `e (fillingWeight (I x)) ⟨x, rfl⟩`
    congrArg (fun w : Fin N → ℕ => ∏ a, u a ^ w a) (e (fillingWeight (I x)) ⟨x, rfl⟩).property.symm

/-- **Weyl's character formula for a bideterminant basis family.** For a Young diagram `μ` with at
most `N` rows, a bideterminant basis family `I` and `u : Fin N → R`, the content generating
function of `I` times the alternant `det (u a ^ (N - 1 - b))` is the alternant
`det (u a ^ (μ.rowLen b + N - 1 - b))`. -/
theorem sum_prod_pow_fillingWeight_mul_det [Fintype ι] (h : IsBideterminantBasis hμ I)
    (hN : μ.colLen 0 ≤ N) {R : Type*} [CommRing R] (u : Fin N → R) :
    (∑ x, ∏ a, u a ^ fillingWeight (I x) a) *
        (Matrix.of fun a b : Fin N => u a ^ (N - 1 - (b : ℕ))).det =
      (Matrix.of fun a b : Fin N => u a ^ (μ.rowLen b + (N - 1 - b))).det := by
  rw [h.sum_prod_pow_fillingWeight, ← trace_schurMatrix_diagonal μ u]
  exact trace_schurMatrix_diagonal_mul_det μ hN u

end IsBideterminantBasis

/-- The basis of the semistandard filling family is the standard bideterminant basis. -/
@[simp]
theorem basis_ssytFilling (R : Type*) [CommRing R] (hμ : μ.colLen 0 ≤ n) :
    (isBideterminantBasis_ssytFilling N hμ).basis R = standardBasis R N hμ := by
  ext T : 1
  apply Subtype.ext
  simp only [IsBideterminantBasis.coe_basis, coe_standardBasis]

/-- **The bideterminant basis condition over every ring.** A family of fillings is a
bideterminant basis family, a condition over `ℤ`, if and only if over every commutative ring `R`
its bideterminants are linearly independent and span the dual Weyl module `∇_R(μ)`. -/
theorem isBideterminantBasis_iff_forall {hμ : μ.colLen 0 ≤ n} {ι : Type*}
    {I : ι → ∀ i j : ℕ, (i, j) ∈ μ → Fin N} :
    IsBideterminantBasis hμ I ↔ ∀ (R : Type) [CommRing R],
      LinearIndependent R (fun x => bideterminant R μ hμ (I x)) ∧
        Submodule.span R (Set.range fun x => bideterminant R μ hμ (I x)) =
          dualWeylModule R N fun s : Fin n => μ.rowLen s :=
  ⟨fun h R _ => ⟨h.linearIndependent R, h.span_eq R⟩, fun h => h ℤ⟩

end DualWeylModule

end TauCeti
