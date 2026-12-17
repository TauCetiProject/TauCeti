/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import TauCeti.Analysis.CStarAlgebra.Category.HilbertModule
import TauCeti.Analysis.CStarAlgebra.Category.Order
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable
public import TauCeti.CategoryTheory.Dagger.Mat

/-!
# Finite matrices over a C*-category

For a C*-category `C`, the additive envelope `Mat_ C`, whose objects are finite families of
objects of `C` and whose morphisms are matrices of morphisms, is again a C*-category with the
conjugate-transpose dagger. Its endomorphism algebras `End M` are the *finite linking algebras*
of the families `M.X : M.ι → C`: the C*-algebras of matrices `(a i j)` with `a i j : M.X i ⟶ M.X j`,
multiplied as matrices of arrows.

The norm of a matrix `f : M ⟶ N` is its norm as an operator on columns. For each object `Z` of
`C`, the columns over `Z`, families `v` with `v i : Z ⟶ M.X i`, form the finite direct sum of the
right Hilbert `End Z`-modules `Z ⟶ M.X i`. The matrix `f` acts on them by composition,
`v ↦ (j ↦ ∑ i, v i ≫ f i j)`, as an adjointable operator whose adjoint is the action of
`dagger f`. The norm of `f` is the supremum over all `Z` of these operator norms. It dominates
the norms of the entries of `f` (`CategoryTheory.Mat_.norm_apply_le_norm`) and is at most their
sum (`CategoryTheory.Mat_.norm_le_sum_norm_apply`).

The embedding `Mat_.embedding C` of `C` as one-by-one matrices is a faithful linear dagger
functor, so it is isometric (`CategoryTheory.Functor.norm_map`). More generally the `(i, j)` corner
of a linking algebra recovers the Hom space of `C`: a matrix unit `Mat_.single i j f` has the norm
of its entry `f` (`CategoryTheory.Mat_.norm_single`), and an endomorphism `a` of `M.X i` is positive
exactly when the diagonal matrix unit carrying it is positive in `End M`
(`CategoryTheory.Mat_.single_nonneg_iff`). Positivity in a linking algebra is matrix positivity:
an element of `End M` is positive exactly when it acts as a positive operator on the columns over
every object (`CategoryTheory.Mat_.nonneg_iff_forall_columnRep_nonneg`). Since `Mat_ C` has finite
biproducts, it has finite orthogonal sums
(`TauCeti.CStarCategory.hasFiniteOrthogonalBiproducts_iff`).

## Main declarations

* `CategoryTheory.Mat_.Columns` and `CategoryTheory.Mat_.columnRep`: the Hilbert modules of columns
  over an object and the action of matrices on them by adjointable operators.
* `CategoryTheory.Mat_.instNorm`: the norm of a matrix, the supremum of its operator norms on
  columns (`CategoryTheory.Mat_.norm_def`).
* `CategoryTheory.Mat_.instCStarCategory`: `Mat_ C` is a C*-category.
* `CategoryTheory.Mat_.norm_apply_le_norm` and `CategoryTheory.Mat_.norm_le_sum_norm_apply`: the
  norm of a matrix lies between the largest norm of an entry and the sum of the norms of its
  entries.
* `CategoryTheory.Mat_.norm_single` and `CategoryTheory.Mat_.single_nonneg_iff`: corners of
  linking algebras recover the Hom norms and the positive cones of `C`.
* `CategoryTheory.Mat_.apply_self_nonneg`: the diagonal entries of a positive matrix are positive.
* `CategoryTheory.Mat_.nonneg_iff_forall_columnRep_nonneg`: positivity in a linking algebra is
  positivity of the action on columns.

## Implementation notes

The construction generalizes Mathlib's `CStarMatrix` (`Mathlib.Analysis.CStarAlgebra.CStarMatrix`),
whose norm is the operator norm of the action on `C⋆ᵐᵒᵈ(A, n → A)`, and follows its plan: the
action on columns (`CStarMatrix.toCLM`), the norm as an operator norm (`CStarMatrix.norm_def`), the
adjoint by the conjugate transpose (`CStarMatrix.inner_toCLM_conjTranspose_left`), the entry bound
(`CStarMatrix.norm_entry_le_norm`), injectivity of the action (`CStarMatrix.toCLM_injective`) and
completeness by comparison with the norms of the entries. Here the supremum defining the norm runs
over every object `Z`, so that the action on columns is functorial in the matrix: composition is
then contractive, and the C*-identity `‖f†f‖ = ‖f‖²` follows from the C*-identity of adjointable
operators. Positivity of `f†f` in `End M`, which gives the C*-category
structure through `TauCeti.CStarCategory.ofSpectrumNonneg`, comes from the norm characterization
of positivity in a unital C*-algebra (`IsSelfAdjoint.nonneg_iff_norm_algebraMap_sub_le`):
`‖t - f†f‖ ≤ t` for `t = ‖f†f‖` holds in each column representation, where `f†f` acts as the
positive operator `T*T`.

## References

* P. Ghez, R. Lima, J. E. Roberts, *W*-categories*, Pacific J. Math. 120 (1985), 79–109.
* P. D. Mitchener, *C*-categories*, Proc. London Math. Soc. 84 (2002), 375–404.
-/

public section

noncomputable section

open TauCeti WithCStarModule
open scoped WithCStarModule ComplexOrder

universe v u

namespace CategoryTheory.Mat_

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]

section Columns

attribute [local instance] CStarCategory.normedAddCommGroup CStarCategory.normedSpace
  CStarCategory.completeSpace

/-- The columns over `Z` of a family `M`: the finite direct sum of the right Hilbert
`End Z`-modules `Z ⟶ M.X i`, on which matrices `M ⟶ N` act by composition. -/
abbrev Columns (Z : C) (M : Mat_ C) : Type v :=
  C⋆ᵐᵒᵈ((End Z)ᵐᵒᵖ, Π i : M.ι, Z ⟶ M.X i)

/-- The action of a matrix `f : M ⟶ N` on columns, `v ↦ (j ↦ ∑ i, v i ≫ f i j)`. -/
private def colLinearMap (Z : C) {M N : Mat_ C} (f : M ⟶ N) : Columns Z M →ₗ[ℂ] Columns Z N where
  toFun v := (equiv _ _).symm fun j => ∑ i, v i ≫ f i j
  map_add' v w := by
    ext j
    simp [Finset.sum_add_distrib]
  map_smul' c v := by
    ext j
    simp [Finset.smul_sum]

omit [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [CStarCategory C] in
private theorem colLinearMap_apply (Z : C) {M N : Mat_ C} (f : M ⟶ N) (v : Columns Z M)
    (j : N.ι) : colLinearMap Z f v j = ∑ i, v i ≫ f i j := (rfl)

/-- The action of a matrix on columns is bounded by the sum of the norms of its entries. -/
private theorem norm_colLinearMap_le (Z : C) {M N : Mat_ C} (f : M ⟶ N) (v : Columns Z M) :
    ‖colLinearMap Z f v‖ ≤ (∑ i, ∑ j, ‖f i j‖) * ‖v‖ := by
  calc ‖colLinearMap Z f v‖ ≤ ∑ j, ‖colLinearMap Z f v j‖ := pi_norm_le_sum_norm _
    _ ≤ ∑ j, ∑ i, ‖v‖ * ‖f i j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [colLinearMap_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (CStarCategory.norm_comp_le _ _).trans <| mul_le_mul_of_nonneg_right
          (WithCStarModule.norm_apply_le_norm v i) (CStarCategory.norm_nonneg _)
    _ = (∑ i, ∑ j, ‖f i j‖) * ‖v‖ := by
        rw [Finset.sum_comm, Finset.sum_mul]
        simp_rw [Finset.sum_mul, mul_comm ‖v‖]

/-- The action of a matrix on columns, as a continuous linear map. -/
private def colCLM (Z : C) {M N : Mat_ C} (f : M ⟶ N) : Columns Z M →L[ℂ] Columns Z N :=
  (colLinearMap Z f).mkContinuous _ (norm_colLinearMap_le Z f)

/-- The action `v ↦ (j ↦ ∑ i, v i ≫ f i j)` of a matrix `f : M ⟶ N` on the columns over `Z`, as an
adjointable operator whose adjoint is the action of the conjugate-transpose matrix
(`CategoryTheory.Mat_.adjoint_columnRep`). -/
def columnRep (Z : C) {M N : Mat_ C} (f : M ⟶ N) :
    AdjointableMap (End Z)ᵐᵒᵖ (Columns Z M) (Columns Z N) where
  toContinuousLinearMap := colCLM Z f
  adjoint' := colCLM Z (dagger f)
  inner_map_eq' v w := by
    simp only [colCLM, LinearMap.mkContinuous_apply, pi_inner, colLinearMap_apply,
      CStarModule.inner_sum_left, CStarModule.inner_sum_right, dagger_apply,
      CStarCategory.inner_comp_left]
    exact Finset.sum_comm

/-- The entries of the action of a matrix on a column. -/
@[simp] theorem columnRep_apply (Z : C) {M N : Mat_ C} (f : M ⟶ N) (v : Columns Z M)
    (j : N.ι) : columnRep Z f v j = ∑ i, v i ≫ f i j := (rfl)

/-- The adjoint of the action of a matrix on columns is the action of its conjugate transpose. -/
@[simp] theorem adjoint_columnRep (Z : C) {M N : Mat_ C} (f : M ⟶ N) :
    (columnRep Z f).adjoint = columnRep Z (dagger f) :=
  AdjointableMap.ext fun _ => AdjointableMap.adjoint_mk_apply ..

/-- The action on columns is functorial: a composite acts by the composite of the actions. -/
@[simp] theorem columnRep_comp (Z : C) {M N P : Mat_ C} (f : M ⟶ N) (g : N ⟶ P) :
    columnRep Z (f ≫ g) = (columnRep Z g).comp (columnRep Z f) := by
  ext v k
  simp only [AdjointableMap.comp_apply, columnRep_apply, comp_apply, Preadditive.comp_sum,
    Preadditive.sum_comp, Category.assoc]
  exact Finset.sum_comm

/-- The action on columns is additive in the matrix. -/
@[simp] theorem columnRep_add (Z : C) {M N : Mat_ C} (f g : M ⟶ N) :
    columnRep Z (f + g) = columnRep Z f + columnRep Z g := by
  ext v j
  simp [columnRep_apply, Finset.sum_add_distrib]

/-- The action on columns is complex linear in the matrix. -/
@[simp] theorem columnRep_smul (Z : C) {M N : Mat_ C} (c : ℂ) (f : M ⟶ N) :
    columnRep Z (c • f) = c • columnRep Z f := by
  ext v j
  simp [columnRep_apply, Finset.smul_sum]

/-- The action on columns commutes with subtraction of matrices. -/
@[simp] theorem columnRep_sub (Z : C) {M N : Mat_ C} (f g : M ⟶ N) :
    columnRep Z (f - g) = columnRep Z f - columnRep Z g :=
  eq_sub_of_add_eq (by rw [← columnRep_add, sub_add_cancel])

/-- The zero matrix acts as zero on columns. -/
@[simp] theorem columnRep_zero (Z : C) {M N : Mat_ C} : columnRep Z (0 : M ⟶ N) = 0 := by
  simpa using columnRep_add Z (0 : M ⟶ N) 0

/-- The action on columns commutes with negation of matrices. -/
@[simp] theorem columnRep_neg (Z : C) {M N : Mat_ C} (f : M ⟶ N) :
    columnRep Z (-f) = -columnRep Z f := by
  simpa using columnRep_sub Z 0 f

/-- The action on columns commutes with finite sums of matrices. -/
@[simp] theorem columnRep_sum (Z : C) {M N : Mat_ C} {κ : Type*} (s : Finset κ)
    (f : κ → (M ⟶ N)) : columnRep Z (∑ k ∈ s, f k) = ∑ k ∈ s, columnRep Z (f k) :=
  map_sum (AddMonoidHom.mk' (columnRep Z) (columnRep_add Z)) f s

/-- The identity matrix acts as the identity on columns. -/
@[simp] theorem columnRep_id (Z : C) (M : Mat_ C) :
    columnRep Z (𝟙 M) = AdjointableMap.id _ _ := by
  ext v j
  rw [columnRep_apply, Finset.sum_eq_single j (fun i _ hij => by rw [id_apply_of_ne _ _ _ hij,
    Limits.comp_zero]) (by simp)]
  simp

private theorem norm_columnRep_le (Z : C) {M N : Mat_ C} (f : M ⟶ N) :
    ‖columnRep Z f‖ ≤ ∑ i, ∑ j, ‖f i j‖ :=
  (colLinearMap Z f).mkContinuous_norm_le
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => CStarCategory.norm_nonneg _)
    (norm_colLinearMap_le Z f)

/-- The column over `M.X i` with identity in position `i` and zeros elsewhere is sent by a matrix
to its `i`-th row. -/
private theorem columnRep_single_id_apply {M N : Mat_ C} [DecidableEq M.ι] (f : M ⟶ N) (i : M.ι)
    (j : N.ι) :
    columnRep (M.X i) f ((equiv _ _).symm (Pi.single i (𝟙 (M.X i)))) j = f i j := by
  rw [columnRep_apply, Finset.sum_eq_single i (fun k _ hki => by simp [Pi.single_eq_of_ne hki])
    (by simp)]
  simp

private theorem norm_apply_le_norm_columnRep {M N : Mat_ C} (f : M ⟶ N) (i : M.ι) (j : N.ι) :
    ‖f i j‖ ≤ ‖columnRep (M.X i) f‖ := by
  classical
  calc ‖f i j‖ = ‖columnRep (M.X i) f ((equiv _ _).symm (Pi.single i (𝟙 (M.X i)))) j‖ := by
        rw [columnRep_single_id_apply]
    _ ≤ ‖columnRep (M.X i) f ((equiv _ _).symm (Pi.single i (𝟙 (M.X i))))‖ :=
        WithCStarModule.norm_apply_le_norm _ _
    _ ≤ ‖columnRep (M.X i) f‖ * ‖(equiv (End (M.X i))ᵐᵒᵖ (Π k, M.X i ⟶ M.X k)).symm
          (Pi.single i (𝟙 (M.X i)))‖ := AdjointableMap.le_opNorm _ _
    _ ≤ ‖columnRep (M.X i) f‖ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [WithCStarModule.norm_single]
        exact CStarCategory.norm_id_le_one _
    _ = ‖columnRep (M.X i) f‖ := mul_one _

/-- The norm of a matrix: the supremum over all objects `Z` of the operator norms of its action
on columns over `Z`. -/
instance instNorm (M N : Mat_ C) : Norm (M ⟶ N) where
  norm f := ⨆ Z : C, ‖columnRep Z f‖

/-- The norm of a matrix is the supremum over all objects `Z` of the operator norms of its
action on columns over `Z`. -/
theorem norm_def {M N : Mat_ C} (f : M ⟶ N) : ‖f‖ = ⨆ Z : C, ‖columnRep Z f‖ := (rfl)

private theorem bddAbove_norm_columnRep {M N : Mat_ C} (f : M ⟶ N) :
    BddAbove (Set.range fun Z : C => ‖columnRep Z f‖) :=
  ⟨_, Set.forall_mem_range.2 fun Z => norm_columnRep_le Z f⟩

/-- The operator norm of the action of a matrix on the columns over any object is at most its
norm. -/
theorem norm_columnRep_le_norm (Z : C) {M N : Mat_ C} (f : M ⟶ N) :
    ‖columnRep Z f‖ ≤ ‖f‖ :=
  le_ciSup (bddAbove_norm_columnRep f) Z

/-- A nonnegative bound on the operator norms of the actions of a matrix on columns bounds its
norm. -/
theorem norm_le_of_forall_norm_columnRep_le {M N : Mat_ C} {f : M ⟶ N} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ Z, ‖columnRep Z f‖ ≤ c) : ‖f‖ ≤ c :=
  Real.iSup_le h hc

private theorem norm_nonneg' {M N : Mat_ C} (f : M ⟶ N) : 0 ≤ ‖f‖ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

/-- The norm of a matrix dominates the norm of each of its entries. -/
theorem norm_apply_le_norm {M N : Mat_ C} (f : M ⟶ N) (i : M.ι) (j : N.ι) : ‖f i j‖ ≤ ‖f‖ :=
  (norm_apply_le_norm_columnRep f i j).trans (norm_columnRep_le_norm _ f)

/-- The norm of a matrix is at most the sum of the norms of its entries. -/
theorem norm_le_sum_norm_apply {M N : Mat_ C} (f : M ⟶ N) : ‖f‖ ≤ ∑ i, ∑ j, ‖f i j‖ :=
  norm_le_of_forall_norm_columnRep_le
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => CStarCategory.norm_nonneg _)
    fun Z => norm_columnRep_le Z f

/-- The normed space axioms for matrices. -/
private theorem normedSpaceCore (M N : Mat_ C) : NormedSpace.Core ℂ (M ⟶ N) where
  norm_nonneg := norm_nonneg'
  norm_smul c f := by
    simp only [norm_def, columnRep_smul, norm_smul]
    exact (Real.mul_iSup_of_nonneg (norm_nonneg c) _).symm
  norm_triangle f g := norm_le_of_forall_norm_columnRep_le
    (add_nonneg (norm_nonneg' f) (norm_nonneg' g)) fun Z => by
      rw [columnRep_add]
      exact (norm_add_le _ _).trans
        (add_le_add (norm_columnRep_le_norm Z f) (norm_columnRep_le_norm Z g))
  norm_eq_zero_iff f := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · ext i j
      exact CStarCategory.norm_eq_zero.1 <|
        le_antisymm (h ▸ norm_apply_le_norm f i j) (CStarCategory.norm_nonneg _)
    · subst h
      exact le_antisymm (norm_le_of_forall_norm_columnRep_le le_rfl fun Z => by simp)
        (norm_nonneg' _)

private theorem norm_comp_le {M N P : Mat_ C} (f : M ⟶ N) (g : N ⟶ P) :
    ‖f ≫ g‖ ≤ ‖f‖ * ‖g‖ :=
  norm_le_of_forall_norm_columnRep_le (mul_nonneg (norm_nonneg' f) (norm_nonneg' g)) fun Z => by
    rw [columnRep_comp, mul_comm]
    exact (AdjointableMap.opNorm_comp_le _ _).trans <| mul_le_mul (norm_columnRep_le_norm Z g)
      (norm_columnRep_le_norm Z f) (norm_nonneg _) (norm_nonneg' g)

/-- The C*-inequality: the action of `f†f` on columns over `Z` is `T*T` for the action `T` of
`f`, whose norm is `‖T‖²`. -/
private theorem norm_mul_self_le {M N : Mat_ C} (f : M ⟶ N) : ‖f‖ * ‖f‖ ≤ ‖f ≫ dagger f‖ := by
  have h : ‖f‖ ≤ √‖f ≫ dagger f‖ :=
    norm_le_of_forall_norm_columnRep_le (Real.sqrt_nonneg _) fun Z => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← AdjointableMap.norm_adjoint_comp_self, adjoint_columnRep, ← columnRep_comp]
    exact norm_columnRep_le_norm Z _
  rw [← sq]
  exact (Real.le_sqrt (norm_nonneg' f) (norm_nonneg' _)).1 h

/-- Matrices are complete: the norm of a matrix is equivalent to the supremum norm of its
entries, and the Hom spaces of `C` are complete. -/
private theorem completeSpace (M N : Mat_ C) :
    letI := NormedAddCommGroup.ofCore (normedSpaceCore M N)
    CompleteSpace (M ⟶ N) := by
  let := NormedAddCommGroup.ofCore (normedSpaceCore M N)
  let e : (M ⟶ N) →+ (Π i j, M.X i ⟶ N.X j) :=
    AddMonoidHom.mk' (fun f i j => f i j) fun _ _ => rfl
  have hlip := AddMonoidHomClass.lipschitz_of_bound e 1 fun f => by
    rw [one_mul]
    exact pi_norm_le_iff_of_nonneg (norm_nonneg' f) |>.2 fun i =>
      pi_norm_le_iff_of_nonneg (norm_nonneg' f) |>.2 fun j => norm_apply_le_norm f i j
  have hanti : AntilipschitzWith (Fintype.card M.ι * Fintype.card N.ι) e :=
    AddMonoidHomClass.antilipschitz_of_bound e fun f => by
      refine (norm_le_sum_norm_apply f).trans ?_
      have hle : ∀ i j, ‖f i j‖ ≤ ‖e f‖ := fun i j =>
        (norm_le_pi_norm (e f i) j).trans (norm_le_pi_norm (e f) i)
      calc ∑ i, ∑ j, ‖f i j‖ ≤ ∑ _i : M.ι, ∑ _j : N.ι, ‖e f‖ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
        _ = _ := by simp [mul_assoc]
  exact (completeSpace_congr (e := ⟨e, fun g i j => g i j, fun _ => rfl, fun _ => rfl⟩)
    (hanti.isUniformEmbedding hlip.uniformContinuous)).2 inferInstance

/-- If a square matrix `x` acts as a positive operator on the columns over every object, then
`‖t - x‖ ≤ t` for `t = ‖x‖`: this holds in each column representation, since a positive operator
of norm at most `t` has spectrum in `[0, t]`. -/
private theorem norm_smul_id_sub_le {M : Mat_ C} {x : M ⟶ M} (hx : ∀ Z, 0 ≤ columnRep Z x) :
    ‖(‖x‖ : ℂ) • 𝟙 M - x‖ ≤ ‖x‖ := by
  refine norm_le_of_forall_norm_columnRep_le (norm_nonneg' x) fun Z => ?_
  have key := ((hx Z).isSelfAdjoint.nonneg_iff_norm_algebraMap_sub_le
    (norm_columnRep_le_norm Z x)).1 (hx Z)
  rw [columnRep_sub, columnRep_smul, columnRep_id]
  simpa [Algebra.algebraMap_eq_smul_one, AdjointableMap.one_def] using key

/-- A matrix is determined by its actions on the columns over all objects. -/
theorem columnRep_injective {M N : Mat_ C} :
    Function.Injective fun (f : M ⟶ N) (Z : C) => columnRep Z f := by
  intro f g h
  refine sub_eq_zero.1 (((normedSpaceCore M N).norm_eq_zero_iff _).1
    (le_antisymm ?_ (norm_nonneg' _)))
  refine norm_le_of_forall_norm_columnRep_le le_rfl fun Z => ?_
  have hZ : columnRep Z f = columnRep Z g := congrFun h Z
  rw [columnRep_sub, hZ, sub_self, norm_zero]

/-- An element of the linking algebra `End M` is self-adjoint exactly when its action on the
columns over every object is self-adjoint. -/
theorem isSelfAdjoint_iff_forall_columnRep {M : Mat_ C} (a : End M) :
    IsSelfAdjoint a ↔ ∀ Z : C, IsSelfAdjoint (columnRep Z a.asHom) := by
  simp only [IsSelfAdjoint, AdjointableMap.star_eq_adjoint, adjoint_columnRep]
  exact ⟨fun h Z => by rw [← End.star_asHom, h],
    fun h => End.ext (columnRep_injective (funext h))⟩

/-- The action of `f†f` on columns is the positive operator `T*T` for the action `T` of `f`. -/
private theorem columnRep_comp_dagger_nonneg (Z : C) {M N : Mat_ C} (f : M ⟶ N) :
    0 ≤ columnRep Z (f ≫ dagger f) := by
  rw [columnRep_comp, ← adjoint_columnRep]
  exact AdjointableMap.adjoint_comp_self_nonneg _

/-- A square matrix `x` acting as a positive operator on the columns over every object has
nonnegative spectrum in `End M`: in the C*-algebra `End M`, the self-adjoint `x` satisfies
`‖t - x‖ ≤ t` for `t = ‖x‖` (`norm_smul_id_sub_le`), so it is positive. -/
private theorem spectrum_nonneg_of_forall_columnRep_nonneg {M : Mat_ C} {x : M ⟶ M}
    (hx : ∀ Z, 0 ≤ columnRep Z x) {z : ℂ} (hz : z ∈ spectrum ℂ (End.of x)) : 0 ≤ z := by
  let _ : CStarAlgebra (End M) := End.cstarAlgebraOf (normedSpaceCore M M) (completeSpace M M)
    norm_comp_le norm_mul_self_le
  let _ : PartialOrder (End M) := CStarAlgebra.spectralOrder (End M)
  have _ : StarOrderedRing (End M) := CStarAlgebra.spectralOrderedRing (End M)
  have hsa : IsSelfAdjoint (End.of x) :=
    (isSelfAdjoint_iff_forall_columnRep _).2 fun Z => (hx Z).isSelfAdjoint
  have hEq : algebraMap ℝ (End M) ‖End.of x‖ - End.of x = End.of ((‖x‖ : ℂ) • 𝟙 M - x) := by
    ext
    simp [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, End.norm_of]
  refine spectrum_nonneg_of_nonneg ((hsa.nonneg_iff_norm_algebraMap_sub_le le_rfl).2 ?_) hz
  rw [hEq, End.norm_of, End.norm_of]
  exact norm_smul_id_sub_le hx

end Columns

/-- The matrix category of a C*-category is a C*-category, with the conjugate-transpose dagger
and the operator norms of matrices acting on columns. -/
instance instCStarCategory : CStarCategory (Mat_ C) :=
  CStarCategory.ofSpectrumNonneg normedSpaceCore completeSpace norm_comp_le norm_mul_self_le
    fun f _ hz => (Complex.nonneg_iff.1 (spectrum_nonneg_of_forall_columnRep_nonneg
      (columnRep_comp_dagger_nonneg · f) hz)).1

/-! ### Corners and positivity in linking algebras -/

section Corner

attribute [local instance] CStarCategory.normedAddCommGroup CStarCategory.normedSpace
  CStarCategory.completeSpace

variable {M N : Mat_ C}

/-- A matrix unit has the norm of its entry: the `(i, j)` corner of `M ⟶ N` is isometric to the
Hom space `M.X i ⟶ N.X j`. -/
@[simp] theorem norm_single [DecidableEq M.ι] [DecidableEq N.ι] (i : M.ι) (j : N.ι)
    (f : M.X i ⟶ N.X j) : ‖single i j f‖ = ‖f‖ := by
  refine le_antisymm ((norm_le_sum_norm_apply _).trans_eq ?_) ?_
  · refine (Finset.sum_eq_single i (fun k _ hk => Finset.sum_eq_zero fun l _ => by
      rw [single_apply_of_row_ne hk, CStarCategory.norm_zero]) (by simp)).trans ?_
    refine (Finset.sum_eq_single j (fun l _ hl => by
      rw [single_apply_of_col_ne _ hl, CStarCategory.norm_zero]) (by simp)).trans ?_
    simp
  · simpa using norm_apply_le_norm (single i j f) i j

/-- The diagonal entries of a positive element of the linking algebra `End M` are positive. -/
theorem apply_self_nonneg {a : End M} (ha : 0 ≤ a) (i : M.ι) : 0 ≤ End.of (a.asHom i i) := by
  obtain ⟨Y, g, rfl⟩ := End.nonneg_iff.1 ha
  have h : End.of ((g ≫ dagger g) i i) = ∑ k, End.of (g i k ≫ dagger (g i k)) := by
    ext
    simp [End.sum_asHom]
  rw [h]
  exact Finset.sum_nonneg fun k _ => End.self_comp_dagger_nonneg _

/-- An endomorphism `a` of `M.X i` is positive exactly when the diagonal matrix unit carrying it
is positive in the linking algebra `End M`. -/
theorem single_nonneg_iff [DecidableEq M.ι] {i : M.ι} {a : End (M.X i)} :
    0 ≤ End.of (single i i a.asHom) ↔ 0 ≤ a := by
  refine ⟨fun h => by simpa using apply_self_nonneg h i, fun h => ?_⟩
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h
  simpa using End.self_comp_dagger_nonneg (single i i b.asHom)

/-- Matrix positivity: an element `a` of the linking algebra `End M` is positive exactly when its
action on the columns over every object `Z` is a positive operator. -/
theorem nonneg_iff_forall_columnRep_nonneg (a : End M) :
    0 ≤ a ↔ ∀ Z : C, 0 ≤ columnRep Z a.asHom := by
  refine ⟨fun ha Z => ?_, fun h => ?_⟩
  · obtain ⟨Y, g, rfl⟩ := End.nonneg_iff.1 ha
    exact columnRep_comp_dagger_nonneg Z g
  have hsa : IsSelfAdjoint a :=
    (isSelfAdjoint_iff_forall_columnRep a).2 fun Z => (h Z).isSelfAdjoint
  exact (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℂ) a hsa.isStarNormal).2
    fun _ => spectrum_nonneg_of_forall_columnRep_nonneg h

end Corner

end CategoryTheory.Mat_
