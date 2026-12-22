/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.BaseChange
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
import TauCeti.RingTheory.MvPolynomial.MultiHomogeneous.Basic

/-!
# Families of fillings whose bideterminants form a basis

Let `μ` be a Young diagram with at most `n` rows and `x` the `N × n` matrix of variables. A family
`I : ι → filling` of fillings of `μ` by the rows of `x` is a **bideterminant basis family**
(`TauCeti.DualWeylModule.IsBideterminantBasis`) if the bideterminants of the `I x` are linearly
independent over `ℤ` and span the dual Weyl lattice `∇_ℤ(μ)`. The semistandard tableaux are such
a family (`TauCeti.DualWeylModule.isBideterminantBasis_ssytFilling`), and this file shows that
no statement about the dual Weyl module depends on which family is used.

* Over every commutative ring `R` the bideterminants of a bideterminant basis family form an
  `R`-basis of `∇_R(μ)` (`TauCeti.DualWeylModule.IsBideterminantBasis.basis`): this is the base
  change of the `ℤ`-basis along `∇_R(μ) ≅ R ⊗ ∇_ℤ(μ)`. So the condition over `ℤ` is the same as
  the condition over every commutative ring
  (`TauCeti.DualWeylModule.isBideterminantBasis_iff_forall`).
* Two bideterminant basis families differ by a matrix with integer entries and an inverse with
  integer entries, which expresses one family in the other over every commutative ring
  (`TauCeti.DualWeylModule.IsBideterminantBasis.exists_int_matrix`).
* The bideterminant of every filling `T` is a weight vector for the diagonal torus, of weight
  the content of `T` (`TauCeti.DualWeylModule.fillingWeight`). Computing the trace of the action
  of `diagonal u` in two bases shows that the content generating function of every bideterminant
  basis family is the Schur polynomial
  (`TauCeti.DualWeylModule.IsBideterminantBasis.sum_prod_pow_fillingWeight`), which gives Weyl's
  character formula for the family
  (`TauCeti.DualWeylModule.IsBideterminantBasis.sum_prod_pow_fillingWeight_mul_det`). Comparing
  coefficients, the contents of the fillings of the family are those of the semistandard
  tableaux, with multiplicities
  (`TauCeti.DualWeylModule.IsBideterminantBasis.card_filter_fillingWeight_eq`).

## Main definitions

* `TauCeti.DualWeylModule.fillingWeight`: the content of a filling, the number of its cells
  holding each row.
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

/-! ### The content of a filling -/

section Weight

/-- The **content** of a filling `T` of the Young diagram `μ` by the rows of the `N × n` matrix of
variables: at the row `a`, the number of cells of `μ` that `T` fills with `a`, counted column by
column. -/
def fillingWeight (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (a : Fin N) : ℕ :=
  ∑ j ∈ range (μ.rowLen 0), (univ.filter fun i : Fin (μ.colLen j) =>
    T i j (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt) = a).card

variable (R : Type*) [CommRing R]

/-- **Bideterminants are weight vectors.** The bideterminant of a filling `T` has degree
`fillingWeight T a` in the row `a`. -/
theorem isWeightedHomogeneous_bideterminant_fillingWeight (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (a : Fin N) :
    IsWeightedHomogeneous (rowWeight a) (bideterminant R μ hμ T) (fillingWeight T a) := by
  rw [bideterminant_eq_prod_range R μ hμ T le_rfl, fillingWeight]
  exact IsWeightedHomogeneous.prod _ _ _ fun j _ => by
    rw [columnMinor_def]
    exact isWeightedHomogeneous_mvPolynomialMinor R a _ _

/-- **The torus acts on bideterminants by their content.** Replacing the matrix of variables `x`
by `diagonal t * x` multiplies the bideterminant of a filling `T` by `∏ a, t a ^ c_a`,
`c_a = fillingWeight T a`. -/
theorem mvPolynomialMulLeft_diagonal_bideterminant_filling (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) (t : Fin N → R) :
    Matrix.mvPolynomialMulLeft (Matrix.diagonal t) (bideterminant R μ hμ T) =
      (∏ a, t a ^ fillingWeight T a) • bideterminant R μ hμ T := by
  rw [Matrix.mvPolynomialMulLeft_diagonal]
  refine IsMultiHomogeneous.rescale_eq_prod_pow_smul
    (isMultiHomogeneous_iff_forall_isWeightedHomogeneous.mpr fun a => ?_) t
  rw [← funext (rowWeight_apply (n := n) a)]
  exact isWeightedHomogeneous_bideterminant_fillingWeight R hμ T a

/-- The content of the filling of a semistandard tableau is the weight of the tableau. -/
@[simp]
theorem fillingWeight_ssytFilling (T : BoundedSSYT N μ) :
    fillingWeight (ssytFilling T) = ⇑(BoundedSSYT.weight T) := by
  funext a
  have hne := (linearIndependent_bideterminant_ssytFilling ℤ N μ le_rfl).ne_zero T
  rw [BoundedSSYT.weight_apply]
  exact (isWeightedHomogeneous_bideterminant_fillingWeight ℤ le_rfl _ a).inj_right hne
    (isWeightedHomogeneous_bideterminant le_rfl T a)

end Weight

/-! ### Bideterminant basis families -/

/-- A family `I : ι → filling` of fillings of the Young diagram `μ` by the rows of the `N × n`
matrix of variables is a **bideterminant basis family** if the bideterminants of the `I x` are
linearly independent over `ℤ` and span the dual Weyl lattice `∇_ℤ(μ)`. By
`TauCeti.DualWeylModule.isBideterminantBasis_iff_forall` this is the same as asking for this over
every commutative ring. -/
def IsBideterminantBasis (hμ : μ.colLen 0 ≤ n) {ι : Type*}
    (I : ι → ∀ i j : ℕ, (i, j) ∈ μ → Fin N) : Prop :=
  LinearIndependent ℤ (fun x => bideterminant ℤ μ hμ (I x)) ∧
    Submodule.span ℤ (Set.range fun x => bideterminant ℤ μ hμ (I x)) =
      dualWeylModule ℤ N fun s : Fin n => μ.rowLen s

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
  (Module.Basis.span h.1).map (LinearEquiv.ofEq _ _ h.2)

/-- **A bideterminant basis family gives a basis over every commutative ring**: over a
commutative ring `R`, the bideterminants of the `I x` form an `R`-basis of the dual Weyl module
`∇_R(μ)`, the base change of the `ℤ`-basis of `∇_ℤ(μ)`. -/
noncomputable def basis (h : IsBideterminantBasis hμ I) (R : Type*) [CommRing R] :
    Module.Basis ι R (dualWeylModule R N fun s : Fin n => μ.rowLen s) :=
  (h.intBasis.baseChange R).map (baseChangeEquiv ℤ R N hμ)

/-- The basis vector of `TauCeti.DualWeylModule.IsBideterminantBasis.basis` at `x` is the
bideterminant of `I x`. -/
@[simp]
theorem coe_basis (h : IsBideterminantBasis hμ I) (R : Type*) [CommRing R] (x : ι) :
    (h.basis R x : MvPolynomial (Fin N × Fin n) R) = bideterminant R μ hμ (I x) := by
  simp [basis, intBasis, Module.Basis.span_apply, map_bideterminant]

/-- Over every commutative ring, the bideterminants of a bideterminant basis family are linearly
independent. -/
theorem linearIndependent (h : IsBideterminantBasis hμ I) (R : Type*) [CommRing R] :
    LinearIndependent R fun x => bideterminant R μ hμ (I x) := by
  have := (h.basis R).linearIndependent.map' _ (Submodule.ker_subtype _)
  simpa [Function.comp_def] using this

/-- Over every commutative ring, the bideterminants of a bideterminant basis family span the
dual Weyl module. -/
theorem span_eq (h : IsBideterminantBasis hμ I) (R : Type*) [CommRing R] :
    Submodule.span R (Set.range fun x => bideterminant R μ hμ (I x)) =
      dualWeylModule R N fun s : Fin n => μ.rowLen s := by
  have h₁ : (Set.range fun x => bideterminant R μ hμ (I x)) =
      (dualWeylModule R N fun s : Fin n => μ.rowLen s).subtype '' Set.range (h.basis R) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun x => (h.coe_basis R x).symm)
  rw [h₁, Submodule.span_image, (h.basis R).span_eq, Submodule.map_subtype_top]

/-- A bideterminant basis family is indexed by a set in bijection with the semistandard
tableaux. -/
noncomputable def equivBoundedSSYT (h : IsBideterminantBasis hμ I) : ι ≃ BoundedSSYT N μ :=
  h.intBasis.indexEquiv (standardBasis ℤ N hμ)

/-- A bideterminant basis family has as many members as there are semistandard tableaux. -/
theorem card_eq [Fintype ι] (h : IsBideterminantBasis hμ I) :
    Fintype.card ι = Fintype.card (BoundedSSYT N μ) :=
  Fintype.card_congr h.equivBoundedSSYT

/-- Over every commutative ring, the bideterminants of a bideterminant basis family `I'` are the
combinations of those of `I` with the integer transition matrix. -/
private theorem sum_toMatrix_smul [Fintype ι] {ι' : Type*}
    {I' : ι' → ∀ i j : ℕ, (i, j) ∈ μ → Fin N} (h : IsBideterminantBasis hμ I) (R : Type*)
    [CommRing R] (h' : IsBideterminantBasis hμ I') (x' : ι') :
    bideterminant R μ hμ (I' x') =
      ∑ x, h.intBasis.toMatrix h'.intBasis x x' • bideterminant R μ hμ (I x) := by
  have h₀ := congrArg (fun f : dualWeylModule ℤ N (fun s : Fin n => μ.rowLen s) =>
    map (Int.castRingHom R) (f : MvPolynomial (Fin N × Fin n) ℤ))
    (h.intBasis.sum_toMatrix_smul_self h'.intBasis x')
  simpa [intBasis, Module.Basis.span_apply, map_bideterminant, Submodule.coe_sum,
    map_sum, map_zsmul] using h₀.symm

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

/-- The action of `diagonal u` on the dual Weyl module, `f ↦ f(diagonal u * x)`. -/
private noncomputable def diagonalEnd (R : Type*) [CommRing R] (n : ℕ) (μ : YoungDiagram)
    (u : Fin N → R) :
    Module.End R (dualWeylModule R N fun s : Fin n => μ.rowLen s) :=
  (Matrix.mvPolynomialMulLeft (Matrix.diagonal u)).toLinearMap.restrict fun _ hf =>
    mvPolynomialMulLeft_mem_dualWeylModule _ hf

/-- In the basis of a bideterminant basis family the trace of `diagonal u` is the content
generating function of the family. -/
private theorem trace_diagonalEnd [Fintype ι] (h : IsBideterminantBasis hμ I) {R : Type*}
    [CommRing R] (u : Fin N → R) :
    LinearMap.trace R _ (diagonalEnd R n μ u) = ∑ x, ∏ a, u a ^ fillingWeight (I x) a := by
  classical
  rw [LinearMap.trace_eq_matrix_trace R (h.basis R), Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : diagonalEnd R n μ u (h.basis R x) =
      (∏ a, u a ^ fillingWeight (I x) a) • h.basis R x :=
    Subtype.ext <| by
      rw [SetLike.val_smul, h.coe_basis R x]
      change Matrix.mvPolynomialMulLeft (Matrix.diagonal u)
        (h.basis R x : MvPolynomial (Fin N × Fin n) R) = _
      rw [h.coe_basis R x, mvPolynomialMulLeft_diagonal_bideterminant_filling]
  simp [LinearMap.toMatrix_apply, hx]

/-- **The character of a bideterminant basis family is the Schur polynomial.** For every
bideterminant basis family `I` and every `u : Fin N → R` over a commutative ring `R`, the sum over
the family of the content monomials `∏ a, u a ^ fillingWeight (I x) a` is the Schur polynomial of
`μ` in `N` variables at `u`. -/
theorem sum_prod_pow_fillingWeight [Fintype ι] (h : IsBideterminantBasis hμ I) {R : Type*}
    [CommRing R] (u : Fin N → R) :
    ∑ x, ∏ a, u a ^ fillingWeight (I x) a = eval u (diagramSchurPoly N R μ) := by
  rw [← h.trace_diagonalEnd, (isBideterminantBasis_ssytFilling N hμ).trace_diagonalEnd,
    eval_diagramSchurPoly]
  simp only [fillingWeight_ssytFilling]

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

/-- **A bideterminant basis family has the contents of the semistandard tableaux.** For every
`w : Fin N → ℕ`, a bideterminant basis family has as many members of content `w` as there are
semistandard tableaux of shape `μ` in `N` letters of weight `w`. -/
theorem card_filter_fillingWeight_eq [Fintype ι] (h : IsBideterminantBasis hμ I)
    (w : Fin N → ℕ) :
    #{x | fillingWeight (I x) = w} = #{T : BoundedSSYT N μ | ⇑(BoundedSSYT.weight T) = w} := by
  classical
  have key := (h.sum_prod_pow_fillingWeight (R := MvPolynomial (Fin N) ℤ) X).trans
    ((isBideterminantBasis_ssytFilling N hμ).sum_prod_pow_fillingWeight X).symm
  have hmon : ∀ k : Fin N → ℕ, ∏ a, (X a : MvPolynomial (Fin N) ℤ) ^ k a =
      monomial (Finsupp.equivFunOnFinite.symm k) 1 := fun k => by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    rfl
  have hcoeff := congrArg (·.coeff (Finsupp.equivFunOnFinite.symm w)) key
  simp only [hmon, coeff_sum, coeff_monomial, fillingWeight_ssytFilling] at hcoeff
  simp only [Finset.sum_boole, EmbeddingLike.apply_eq_iff_eq, eq_comm (a := w),
    Nat.cast_inj] at hcoeff
  exact hcoeff

end IsBideterminantBasis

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
