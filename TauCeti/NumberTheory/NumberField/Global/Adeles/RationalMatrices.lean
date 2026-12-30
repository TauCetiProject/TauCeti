/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Annihilator
public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
import TauCeti.Data.Matrix.Countable
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.Topology.Instances.Matrix.Prod

/-!
# Rational matrices in adelic matrices

Let `K` be a number field, `𝔸 = 𝔸[K]` its adele ring, `F × Ô` the fundamental domain
`TauCeti.GlobalNumberFields.adeleFundamentalDomain` of `K` in `𝔸`, and `ψ = adeleAddChar K` the
standard additive character. This file proves for the rational matrices `M_{m×n}(K)` inside
`M_{m×n}(𝔸)` what `FundamentalDomain.lean`, `Discrete.lean` and `Annihilator.lean` prove for `K`
and `K^ι`:

* the matrices with every entry in `F × Ô` form a measurable, relatively compact fundamental
  domain for `M_{m×n}(K)`, whose measure for the product of the measures on `𝔸` is the
  `(#m #n)`-th power of that of `F × Ô`, so it is one for the self-dual normalization of `Ô`;
* a compact set of adelic matrices contains only finitely many rational matrices;
* the group `GLₘ(K)` is discrete in `GLₘ(𝔸)`;
* for the trace pairing, `ψ (tr (a x)) = 1` for every rational `n × m` matrix `a` exactly when
  `x` is rational, and for every adelic `a` exactly when `x = 0`; so `a ↦ (x ↦ ψ (tr (a x)))` is
  injective on rational matrices.

## Main definitions

* `TauCeti.GlobalNumberFields.principalMatrixSubgroup`: the diagonal copy of `M_{m×n}(K)` in
  `M_{m×n}(𝔸)`.
* `TauCeti.GlobalNumberFields.principalMatrixProdSubgroup`: the copy of `M_{m×n}(K)` in the
  adelic matrices given by their archimedean and finite components, `M_{m×n}(K_∞) × M_{m×n}(𝔸_f)`.
* `TauCeti.GlobalNumberFields.matrixProdTracePairing`: the trace pairing
  `x ↦ (tr(R x_∞), tr(R x_f))` of a rational matrix `R` with such a pair of components.

## Main results

* `TauCeti.GlobalNumberFields.isAddFundamentalDomain_matrix_adeleFundamentalDomain`,
  `TauCeti.GlobalNumberFields.measure_matrix_adeleFundamentalDomain`,
  `TauCeti.GlobalNumberFields.isCompact_closure_matrix_adeleFundamentalDomain`: the fundamental
  domain of `M_{m×n}(K)` in `M_{m×n}(𝔸)`.
* `TauCeti.GlobalNumberFields.finite_setOf_map_mem_of_isCompact`: finitely many rational matrices
  in a compact set.
* `TauCeti.GlobalNumberFields.finite_setOf_map_mem_of_isCompact_prod`: the same, for compact sets
  of archimedean and finite-adelic components.
* `TauCeti.GlobalNumberFields.forall_adeleAddChar_trace_map_mul_eq_one_iff`,
  `TauCeti.GlobalNumberFields.forall_adeleAddChar_trace_mul_eq_one_iff`,
  `TauCeti.GlobalNumberFields.adeleAddChar_trace_map_mul_injective`: self-duality of
  `M_{m×n}(K)` for the trace pairing.
* `TauCeti.GlobalNumberFields.mem_principalMatrixProdSubgroup_iff_forall_adeleAddChar_eq_one`:
  the same self-duality for adelic matrices given by their archimedean and finite components,
  through the trace pairing `TauCeti.GlobalNumberFields.matrixProdTracePairing`.
* `TauCeti.GlobalNumberFields.trace_map_mul_eq_prodEquiv`: the trace pairing of a rational matrix
  with an adelic matrix has components `tr(L x_∞)` and `tr(L x_f)`.

The statements follow `New.isCovolOneLattice_ratMatrices`, `New.finite_setOf_map_toAdele_mem`
(`src/Lib/Adelic/Adeles/AdditiveCharacter.lean`) and `New.isDualFamily_ratMatrices`
(`src/Lib/Adelic/Adeles/StrongApproximation.lean`) of leanprover-community/riemann-hypothesis at
bc0e48a9c6 (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean), stated there for totally complex fields on their own
adele ring; here they hold for every number field and are deduced entrywise from the scalar and
vector forms.
-/

public section

noncomputable section

open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] {m n : Type*}

/-- The diagonal copy of the matrices over `K` inside the adelic matrices. -/
def principalMatrixSubgroup (m n : Type*) : AddSubgroup (Matrix m n 𝔸[K]) :=
  ((algebraMap K 𝔸[K]).toAddMonoidHom.mapMatrix).range

/-- The principal matrix subgroup consists of the entrywise images of rational matrices. -/
@[simp]
theorem mem_principalMatrixSubgroup {M : Matrix m n 𝔸[K]} :
    M ∈ principalMatrixSubgroup K m n ↔ ∃ T : Matrix m n K, T.map (algebraMap K 𝔸[K]) = M :=
  (Iff.rfl)

/-- For finite index types, there are countably many rational matrices. -/
instance countable_principalMatrixSubgroup [Finite m] [Finite n] :
    Countable (principalMatrixSubgroup K m n) :=
  ((Set.countable_range fun T : Matrix m n K ↦ T.map (algebraMap K 𝔸[K])).mono
    fun _ h ↦ (mem_principalMatrixSubgroup K).1 h).to_subtype

/-- The matrices `(q, q)` with `q ∈ M_{ι × κ}(K)`, embedded in the adelic matrices given by their
archimedean and finite components. -/
def principalMatrixProdSubgroup (ι κ : Type*) :
    AddSubgroup (Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K]) :=
  ((algebraMap K (InfiniteAdeleRing K)).toAddMonoidHom.mapMatrix.prod
    (algebraMap K 𝔸ᶠ[K]).toAddMonoidHom.mapMatrix).range

/-- The adelic matrices in `TauCeti.GlobalNumberFields.principalMatrixProdSubgroup` are those whose
two components are the images of one matrix over `K`. -/
@[simp]
theorem mem_principalMatrixProdSubgroup {ι κ : Type*}
    {M : Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K]} :
    M ∈ principalMatrixProdSubgroup K ι κ ↔
      ∃ q : Matrix ι κ K, (q.map (algebraMap K _), q.map (algebraMap K _)) = M :=
  Iff.rfl

/-- The group `GLₙ(K)` is discrete in `GLₙ(𝔸)`. -/
instance discreteTopology_range_generalLinearGroupMap [Fintype m] [DecidableEq m] :
    DiscreteTopology (GeneralLinearGroup.map (n := m) (algebraMap K 𝔸[K])).range := by
  have hmem (γ : (GeneralLinearGroup.map (n := m) (algebraMap K 𝔸[K])).range) (i j : m) :
      (γ : GL m 𝔸[K]) i j ∈ AdeleRing.principalSubgroup (𝓞 K) K := by
    obtain ⟨_, γ, rfl⟩ := γ
    exact ⟨γ i j, rfl⟩
  refine .of_continuous_injective
    (f := fun γ i j ↦ (⟨_, hmem γ i j⟩ : AdeleRing.principalSubgroup (𝓞 K) K)) ?_ fun γ δ h ↦ ?_
  · exact continuous_pi fun i ↦ continuous_pi fun j ↦
      ((Units.continuous_val.comp continuous_subtypeVal).matrix_elem i j).subtype_mk _
  · exact Subtype.ext (GeneralLinearGroup.ext fun i j ↦
      congrArg Subtype.val (congrFun (congrFun h i) j))

/-! ### The fundamental domain -/

/-- Every adelic matrix has exactly one translate by a rational matrix with all entries in
`F × Ô`. -/
theorem existsUnique_sub_map_mem_matrix_adeleFundamentalDomain (a : Matrix m n 𝔸[K]) :
    ∃! x : Matrix m n K,
      ∀ i j, (a - x.map (algebraMap K 𝔸[K])) i j ∈ adeleFundamentalDomain K := by
  simp only [Matrix.sub_apply, map_apply]
  choose x hx hxu using fun i j ↦ existsUnique_sub_algebraMap_mem_adeleFundamentalDomain K (a i j)
  -- the entries of `Matrix.of x` are those of `x` by definition
  exact ⟨.of x, hx, fun x' hx' ↦ ext fun i j ↦ hxu i j (x' i j) (hx' i j)⟩

/-- **`M_{m×n}(F × Ô)` is a fundamental domain for `M_{m×n}(K)` acting on `M_{m×n}(𝔸)`**, for
every measure. -/
theorem isAddFundamentalDomain_matrix_adeleFundamentalDomain [Countable m] [Countable n]
    (μ : Measure (Matrix m n 𝔸[K])) :
    IsAddFundamentalDomain (principalMatrixSubgroup K m n)
      {M : Matrix m n 𝔸[K] | ∀ i j, M i j ∈ adeleFundamentalDomain K} μ := by
  refine .of_existsUnique_sub (algebraMap K 𝔸[K]).toAddMonoidHom.mapMatrix
    (fun _ ↦ mem_principalMatrixSubgroup K) ?_ fun a ↦ ?_
  · simp only [Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i ↦ .iInter fun j ↦
      measurableSet_preimage Matrix.measurable_apply
        (measurableSet_adeleFundamentalDomain K)).nullMeasurableSet
  · simpa only [AddMonoidHom.mapMatrix_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, Set.mem_ofPred_eq] using
      existsUnique_sub_map_mem_matrix_adeleFundamentalDomain K a

/-- The fundamental domain `M_{m×n}(F × Ô)` is relatively compact. -/
theorem isCompact_closure_matrix_adeleFundamentalDomain :
    IsCompact (closure {M : Matrix m n 𝔸[K] | ∀ i j, M i j ∈ adeleFundamentalDomain K}) := by
  -- the closure lies in the matrices with every entry in the compact closure of `F × Ô`
  have hC : IsCompact (Matrix.of '' Set.univ.pi fun _ : m ↦ Set.univ.pi fun _ : n ↦
      closure (adeleFundamentalDomain K)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_closure_adeleFundamentalDomain K).image (continuous_matrixOf.mpr continuous_id)
  refine hC.of_isClosed_subset isClosed_closure (closure_minimal (fun M hM ↦ ?_) hC.isClosed)
  -- `of.symm M` has the entries of `M`, and `hM` is entrywise membership
  exact ⟨of.symm M, fun i _ j _ ↦ subset_closure (hM i j), of.apply_symm_apply M⟩

open Classical in
/-- **The measure of `M_{m×n}(F × Ô)`** for the product of the measures on the entries is the
`(#m #n)`-th power of that of `F × Ô`. -/
theorem measure_matrix_adeleFundamentalDomain [Fintype m] [Fintype n] (μ : Measure 𝔸ᶠ[K])
    [SigmaFinite μ] :
    (Measure.pi fun _ : m ↦ Measure.pi fun _ : n ↦
        (volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm).prod μ).map
        (Matrix.ofMeasurableEquiv m n 𝔸[K])
        {M : Matrix m n 𝔸[K] | ∀ i j, M i j ∈ adeleFundamentalDomain K} =
      ((2 : ℝ≥0∞)⁻¹ ^ InfinitePlace.nrComplexPlaces K * NNReal.sqrt ‖discr K‖₊ *
        μ (FiniteAdeleRing.integralAdeles (𝓞 K) K)) ^ (Fintype.card m * Fintype.card n) := by
  have h : Matrix.ofMeasurableEquiv m n 𝔸[K] ⁻¹'
      {M : Matrix m n 𝔸[K] | ∀ i j, M i j ∈ adeleFundamentalDomain K} =
      Set.univ.pi fun _ : m ↦ Set.univ.pi fun _ : n ↦ adeleFundamentalDomain K := by
    ext; simp
  rw [MeasurableEquiv.map_apply, h, Measure.pi_pi, measure_pi_adeleFundamentalDomain,
    Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm (Fintype.card n)]

open Classical in
/-- **`M_{m×n}(K)` has covolume one in `M_{m×n}(𝔸)`** for the normalization
`μ(Ô) = 2^{r₂} / √|d_K|` of the measure on the finite adeles. -/
theorem measure_matrix_adeleFundamentalDomain_eq_one [Fintype m] [Fintype n]
    (μ : Measure 𝔸ᶠ[K]) [SigmaFinite μ]
    (hμ : μ (FiniteAdeleRing.integralAdeles (𝓞 K) K) =
      2 ^ InfinitePlace.nrComplexPlaces K / NNReal.sqrt ‖discr K‖₊) :
    (Measure.pi fun _ : m ↦ Measure.pi fun _ : n ↦
        (volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm).prod μ).map
        (Matrix.ofMeasurableEquiv m n 𝔸[K])
        {M : Matrix m n 𝔸[K] | ∀ i j, M i j ∈ adeleFundamentalDomain K} = 1 := by
  rw [measure_matrix_adeleFundamentalDomain, ← measure_adeleFundamentalDomain,
    measure_adeleFundamentalDomain_eq_one K μ hμ, one_pow]

variable {K}

/-- **A compact set of adelic matrices contains finitely many rational matrices.** -/
theorem finite_setOf_map_mem_of_isCompact [Finite m] [Finite n] {s : Set (Matrix m n 𝔸[K])}
    (hs : IsCompact s) : {x : Matrix m n K | x.map (algebraMap K 𝔸[K]) ∈ s}.Finite :=
  (Set.Finite.pi' fun i ↦ Set.Finite.pi' fun j ↦ finite_preimage_algebraMap_of_isCompact
    (hs.image (continuous_id.matrix_elem i j))).subset
    -- the `(i, j)` entry of `x.map (algebraMap K 𝔸[K])` is `algebraMap K 𝔸[K] (x i j)`
    fun _ hx _ _ ↦ ⟨_, hx, rfl⟩

/-- **Finitely many rational matrices lie in a compact set, by components.** The rational
matrices whose archimedean image lies in a compact `D₁` and whose finite-adelic image lies in a
compact `D₂` form a finite set. -/
theorem finite_setOf_map_mem_of_isCompact_prod [Finite m] [Finite n]
    {D₁ : Set (Matrix m n (InfiniteAdeleRing K))} {D₂ : Set (Matrix m n 𝔸ᶠ[K])}
    (hD₁ : IsCompact D₁) (hD₂ : IsCompact D₂) :
    {x : Matrix m n K | x.map (algebraMap K (InfiniteAdeleRing K)) ∈ D₁ ∧
      x.map (algebraMap K 𝔸ᶠ[K]) ∈ D₂}.Finite :=
  (finite_setOf_map_mem_of_isCompact
    ((hD₁.prod hD₂).image (Matrix.prodHomeomorph m n _ _).symm.continuous)).subset
      fun _ hx ↦ ⟨(_, _), hx, Matrix.ext fun _ _ ↦ Prod.ext (by simp) (by simp)⟩

/-! ### Self-duality for the trace pairing -/

/-- **`M_{m×n}(K)` is its own annihilator for the trace pairing**: an adelic `m × n` matrix `x`
satisfies `ψ (tr (a x)) = 1` for every `n × m` matrix `a` over `K` exactly when every entry of
`x` lies in `K`. -/
theorem forall_adeleAddChar_trace_map_mul_eq_one_iff [Fintype m] [Fintype n]
    (x : Matrix m n 𝔸[K]) :
    (∀ a : Matrix n m K, adeleAddChar K (a.map (algebraMap K 𝔸[K]) * x).trace = 1) ↔
      ∀ i j, x i j ∈ Set.range (algebraMap K 𝔸[K]) := by
  have key (a : Matrix n m K) : (a.map (algebraMap K 𝔸[K]) * x).trace =
      ∑ p : n × m, algebraMap K 𝔸[K] (a p.1 p.2) * x p.2 p.1 := by
    simp [trace, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [key]
  have h := forall_adeleAddChar_sum_mul_eq_one_iff fun p : n × m ↦ x p.2 p.1
  -- `Matrix.of fun i j ↦ ξ (i, j)` and `fun p ↦ a p.1 p.2` uncurry and curry by definition
  exact ⟨fun hx i j ↦ h.mp (fun ξ ↦ hx (.of fun i j ↦ ξ (i, j))) (j, i),
    fun hx a ↦ h.mpr (fun p ↦ hx p.2 p.1) fun p ↦ a p.1 p.2⟩

/-- **The trace pairing on adelic matrices is nondegenerate**: an adelic `m × n` matrix `x`
satisfies `ψ (tr (a x)) = 1` for every adelic `n × m` matrix `a` exactly when `x = 0`. -/
theorem forall_adeleAddChar_trace_mul_eq_one_iff [Fintype m] [Fintype n]
    (x : Matrix m n 𝔸[K]) :
    (∀ a : Matrix n m 𝔸[K], adeleAddChar K (a * x).trace = 1) ↔ x = 0 := by
  classical
  refine ⟨fun h ↦ ext fun j i ↦ by_contra fun hne ↦ isPrimitive_adeleAddChar hne ?_,
    fun h a ↦ by rw [h, Matrix.mul_zero, trace_zero, AddChar.map_zero_eq_one]⟩
  refine DFunLike.ext _ _ fun u ↦ ?_
  simpa [mul_comm u, trace_single_mul] using h (single i j u)

/-- **Rational matrices are determined by their trace characters**: the map sending an `n × m`
matrix `a` over `K` to the character `x ↦ ψ (tr (a x))` of `M_{m×n}(𝔸)` is injective. -/
theorem adeleAddChar_trace_map_mul_injective [Fintype m] [Fintype n] :
    Function.Injective fun (a : Matrix n m K) (x : Matrix m n 𝔸[K]) ↦
      adeleAddChar K (a.map (algebraMap K 𝔸[K]) * x).trace := by
  classical
  intro a a' h
  replace h (x : Matrix m n 𝔸[K]) : adeleAddChar K (a.map (algebraMap K 𝔸[K]) * x).trace =
      adeleAddChar K (a'.map (algebraMap K 𝔸[K]) * x).trace := congrFun h x
  -- `(a - a')` pairs trivially with every adelic matrix, so it vanishes
  have h0 : (a - a').map (algebraMap K 𝔸[K]) = 0 := by
    refine (forall_adeleAddChar_trace_mul_eq_one_iff _).mp fun x ↦ ?_
    rw [trace_mul_comm, Matrix.map_sub _ (map_sub _), Matrix.sub_mul, trace_sub,
      AddChar.map_sub_eq_div, h x, div_self']
  rw [← sub_eq_zero]
  exact Matrix.map_injective (AdeleRing.algebraMap_injective (𝓞 K) K)
    (h0.trans (Matrix.map_zero _ (map_zero _)).symm)

/-- Splitting the entrywise image of a rational matrix in the adelic matrices into its
archimedean and finite components. -/
theorem prodEquiv_map_algebraMap (A : Matrix m n K) :
    Matrix.prodEquiv m n (InfiniteAdeleRing K) 𝔸ᶠ[K] (A.map (algebraMap K 𝔸[K])) =
      (A.map (algebraMap K (InfiniteAdeleRing K)), A.map (algebraMap K 𝔸ᶠ[K])) :=
  Prod.ext (Matrix.ext fun i j ↦ by simp [AdeleRing.algebraMap_fst_def])
    (Matrix.ext fun i j ↦ by simp [AdeleRing.algebraMap_snd_def])

/-! ### The trace pairing on adelic matrices by components -/

section Prod

variable [Fintype m] [Fintype n]

/-- The pairing `x ↦ (tr(R x_∞), tr(R x_f))` of a rational `n × m` matrix `R` with an adelic
`m × n` matrix given by its components. -/
def matrixProdTracePairing (R : Matrix n m K) :
    Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K] →+ 𝔸[K] :=
  AddMonoidHom.mk' (fun x ↦ ((R.map (algebraMap K _) * x.1).trace,
    (R.map (algebraMap K _) * x.2).trace)) fun x y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, trace_add]
      refine Prod.ext ?_ ?_ <;> simp only [AdeleRing.fst_add, AdeleRing.snd_add]

/-- The pairing of `R` with `x` has components `tr(R x_∞)` and `tr(R x_f)`. -/
@[simp]
theorem matrixProdTracePairing_apply (R : Matrix n m K)
    (x : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) :
    matrixProdTracePairing R x =
      ((R.map (algebraMap K _) * x.1).trace, (R.map (algebraMap K _) * x.2).trace) :=
  (rfl)

/-- The pairing with a multiple `c R` of `R`, for `c ∈ K`, is `c` times the pairing with `R`. -/
theorem matrixProdTracePairing_smul (c : K) (R : Matrix n m K)
    (x : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) :
    matrixProdTracePairing (c • R) x = algebraMap K 𝔸[K] c * matrixProdTracePairing R x := by
  refine Prod.ext ?_ ?_ <;>
  simp [AdeleRing.fst_mul, AdeleRing.snd_mul, AdeleRing.algebraMap_fst_def,
    AdeleRing.algebraMap_snd_def, Matrix.map_smul' _ _ _ (map_mul _), Algebra.smul_def]

/-- The pairing of `R` with `S x`, for a rational matrix `S`, is the pairing of `R S` with `x`. -/
theorem matrixProdTracePairing_map_mul {l : Type*} [Fintype l] (R : Matrix n m K)
    (S : Matrix m l K) (x : Matrix l n (InfiniteAdeleRing K) × Matrix l n 𝔸ᶠ[K]) :
    matrixProdTracePairing R (S.map (algebraMap K _) * x.1, S.map (algebraMap K _) * x.2) =
      matrixProdTracePairing (R * S) x := by
  simp only [matrixProdTracePairing_apply, Matrix.map_mul, Matrix.mul_assoc]

/-- The pairing of `R` with `x S`, for a rational matrix `S`, is the pairing of `S R` with `x`. -/
theorem matrixProdTracePairing_mul_map {l : Type*} [Fintype l] (R : Matrix n m K)
    (S : Matrix l n K) (x : Matrix m l (InfiniteAdeleRing K) × Matrix m l 𝔸ᶠ[K]) :
    matrixProdTracePairing R (x.1 * S.map (algebraMap K _), x.2 * S.map (algebraMap K _)) =
      matrixProdTracePairing (S * R) x := by
  simp only [matrixProdTracePairing_apply, Matrix.map_mul, Matrix.mul_assoc,
    Matrix.trace_mul_comm (S.map _)]

/-- The pairing with a fixed rational matrix is continuous. -/
@[fun_prop]
theorem continuous_matrixProdTracePairing (R : Matrix n m K) :
    Continuous (matrixProdTracePairing R) :=
  (((continuous_const.matrix_mul continuous_fst).matrix_trace).prodMk
    (continuous_const.matrix_mul continuous_snd).matrix_trace).congr
    fun x ↦ (matrixProdTracePairing_apply R x).symm

/-- The pairing with the zero matrix is zero. -/
@[simp]
theorem matrixProdTracePairing_zero : matrixProdTracePairing (0 : Matrix n m K) = 0 := by
  refine AddMonoidHom.ext fun x ↦ ?_
  simp only [matrixProdTracePairing_apply, Matrix.map_zero _ (map_zero _), Matrix.zero_mul,
    trace_zero, zero_apply, ← Prod.zero_eq_mk]

/-- The pairing is additive in the rational matrix. -/
theorem matrixProdTracePairing_add (R S : Matrix n m K)
    (x : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) :
    matrixProdTracePairing (R + S) x = matrixProdTracePairing R x + matrixProdTracePairing S x := by
  refine Prod.ext ?_ ?_ <;>
    simp [Matrix.map_add _ (map_add _), Matrix.add_mul, trace_add, AdeleRing.fst_add,
      AdeleRing.snd_add]

/-- The pairing is odd in the rational matrix. -/
theorem matrixProdTracePairing_neg (R : Matrix n m K)
    (x : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) :
    matrixProdTracePairing (-R) x = -matrixProdTracePairing R x := by
  rw [matrixProdTracePairing_apply, matrixProdTracePairing_apply,
    Matrix.map_neg _ (map_neg _), Matrix.map_neg _ (map_neg _), Matrix.neg_mul, Matrix.neg_mul,
    trace_neg, trace_neg, Prod.neg_mk]

/-- On a rational matrix `q`, embedded diagonally, the pairing with `R` is the image of
`tr(R q)`. -/
theorem matrixProdTracePairing_map_algebraMap (R : Matrix n m K) (q : Matrix m n K) :
    matrixProdTracePairing R (q.map (algebraMap K _), q.map (algebraMap K _)) =
      algebraMap K 𝔸[K] (R * q).trace := by
  refine Prod.ext ?_ ?_ <;>
    simp [trace, Matrix.mul_apply, AdeleRing.algebraMap_fst_def, AdeleRing.algebraMap_snd_def]

/-- The pairing with the block diagonal matrix `0 ⊕ R` is the pairing of `R` with the last diagonal
block. -/
theorem matrixProdTracePairing_fromBlocks_zero_zero_zero {l k : Type*} [Fintype l] [Fintype k]
    (R : Matrix n m K)
    (x : Matrix (l ⊕ m) (k ⊕ n) (InfiniteAdeleRing K) × Matrix (l ⊕ m) (k ⊕ n) 𝔸ᶠ[K]) :
    matrixProdTracePairing (fromBlocks 0 0 0 R) x =
      matrixProdTracePairing R (x.1.toBlocks₂₂, x.2.toBlocks₂₂) := by
  refine Prod.ext ?_ ?_ <;> simp [trace, Matrix.mul_apply, toBlocks₂₂]

/-- **Self-duality by components.** The rational matrices are the adelic matrices, given by their
archimedean and finite components, on which every trace pairing with a rational matrix is trivial
under `ψ`. -/
theorem mem_principalMatrixProdSubgroup_iff_forall_adeleAddChar_eq_one
    (x : Matrix m n (InfiniteAdeleRing K) × Matrix m n 𝔸ᶠ[K]) :
    x ∈ principalMatrixProdSubgroup K m n ↔
      ∀ R : Matrix n m K, adeleAddChar K (matrixProdTracePairing R x) = 1 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [mem_principalMatrixProdSubgroup]
    rintro ⟨q, rfl⟩ R
    exact (congrArg _ (matrixProdTracePairing_map_algebraMap R q)).trans
      (adeleAddChar_algebraMap _)
  -- read `x` as a matrix over `𝔸[K]` and use self-duality of `M_{m×n}(K)` there
  let X : Matrix m n 𝔸[K] := Matrix.of fun i j ↦ (x.1 i j, x.2 i j)
  have hpair (R : Matrix n m K) :
      (R.map (algebraMap K 𝔸[K]) * X).trace = matrixProdTracePairing R x := by
    refine Prod.ext ?_ ?_ <;>
      simp [X, trace, Matrix.mul_apply, AdeleRing.algebraMap_fst_def,
        AdeleRing.algebraMap_snd_def]
  have hX := (forall_adeleAddChar_trace_map_mul_eq_one_iff X).mp fun R ↦ by rw [hpair, h R]
  choose q hq using hX
  refine (mem_principalMatrixProdSubgroup K).mpr
    ⟨Matrix.of q, Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)⟩
  · simpa [AdeleRing.algebraMap_fst_def, X] using congrArg Prod.fst (hq i j)
  · simpa [AdeleRing.algebraMap_snd_def, X] using congrArg Prod.snd (hq i j)

end Prod

/-- The trace pairing of a rational `n × m` matrix `L` with an adelic `m × n` matrix `x` has
archimedean and finite components `tr(L x_∞)` and `tr(L x_f)`. -/
theorem trace_map_mul_eq_prodEquiv [Fintype m] [Fintype n] (L : Matrix n m K)
    (x : Matrix m n 𝔸[K]) :
    (L.map (algebraMap K 𝔸[K]) * x).trace =
      ((L.map (algebraMap K _) * (Matrix.prodEquiv m n (InfiniteAdeleRing K) 𝔸ᶠ[K] x).1).trace,
        (L.map (algebraMap K _) * (Matrix.prodEquiv m n (InfiniteAdeleRing K) 𝔸ᶠ[K] x).2).trace) :=
  Prod.ext (by simp [Matrix.trace, Matrix.mul_apply, AdeleRing.fst_sum, AdeleRing.fst_mul,
      AdeleRing.algebraMap_fst_def])
    (by simp [Matrix.trace, Matrix.mul_apply, AdeleRing.snd_sum, AdeleRing.snd_mul,
      AdeleRing.algebraMap_snd_def])

end TauCeti.GlobalNumberFields
