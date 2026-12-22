/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Combinatorics.Additive.FreeIntegers
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Multiplier
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.FieldTheory.IsAlgClosed.InfiniteDegree
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Evaluation
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Expansion

/-!
# Matrix coefficients of free weights are dense

Let `k` be an ultrametric normed field, `X` a compact space, `Φ` a finite set of places and
`z : X → ∏ τ : Φ, GL_N(k)` continuous. This file shows that every continuous function `X → k` that
factors through `z` is a uniform limit of linear combinations of matrix coefficients
`γ ↦ prodSchurRep μ e (z γ) T U` of the representations of `∏ τ : Φ, GL_N` whose highest weights
are *free*, provided that the entries of `z` lie in a subfield `L` over which `k` has rank at least
`N`. This holds for a finite extension `L` of `ℚ_[p]` in an algebraically closed `k`.

A Young diagram `μ` with at most `N` rows is free up to `B` when its beta-numbers
`μ.rowLen j + (N - 1 - j)`, `j < N`, have no small relations: a sum of at most `B` of them, taken
with multiplicity, together with the number of its terms, determines the multiplicities
(`TauCeti.HasNoSmallRelations`). The determinant exponents `e` can be prescribed, and so can the
bound `B`.

These results approximate a `p`-adic function of one weight by functions whose weights are in
general position.

## Main results

* `ContinuousMap.evalMulLeft_mem_span_prodSchurMatrix`: a dual Weyl vector of shape `μ`, evaluated
  along `γ ↦ z γ * y`, is a linear combination of entries of `γ ↦ prodSchurMatrix μ (z γ)`.
* `ContinuousMap.mem_topologicalClosure_span_prodSchurMatrix`: density of the entries of the Schur
  matrices of free shapes.
* `ContinuousMap.mem_topologicalClosure_span_prodSchurRep`: density of the matrix coefficients of
  free weights, with prescribed determinant exponents.
* `ContinuousMap.mem_topologicalClosure_span_prodSchurRep_of_isAlgClosed`: the case of matrices
  over a finite extension of `ℚ_[p]` in an algebraically closed field.

## References

Adapted from `New.mem_uniformClosure_weylRep_coeff` and `New.mem_uniformClosure_nablaEval` in
`src/Lib/GaloisRep/WeightCongruence.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0), with
the bound `(N + 1) ^ 2` made a parameter and the determinant exponents prescribed.
-/

public section

open TauCeti TauCeti.DualWeylModule MvPolynomial

namespace ContinuousMap

variable {X k Φ : Type*} [TopologicalSpace X] {N n : ℕ} [Fintype Φ]

section Span

variable [CommRing k] [TopologicalSpace k] [IsTopologicalRing k] [DecidableEq Φ]

/-- **Evaluated dual Weyl vectors are combinations of matrix coefficients.** If `F` lies in the
multi-place dual Weyl module of the shapes `μ`, then the function `γ ↦ F (z γ * y)` is a linear
combination of entries of `γ ↦ prodSchurMatrix μ (z γ)`. -/
theorem evalMulLeft_mem_span_prodSchurMatrix (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (y : Φ → Matrix (Fin N) (Fin n) k) {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n)
    {F : MvPolynomial (Σ _ : Φ, Fin N × Fin n) k}
    (hF : F ∈ multiDualWeylModule k (fun _ ↦ N) fun τ (s : Fin n) ↦ (μ τ).rowLen s) :
    z.evalMulLeft y F ∈ Submodule.span k {ψ : C(X, k) |
      ∃ T U : ∀ τ, BoundedSSYT N (μ τ), ∀ γ, ψ γ = prodSchurMatrix μ (z γ) T U} := by
  have hspan := multiDualWeylModule_le_span_prod_rename_bideterminant_ssytFilling
    (fun _ : Φ ↦ N) (fun _ ↦ n) μ hμ hF
  suffices h : Submodule.span k (Set.range fun T : ∀ τ : Φ, BoundedSSYT N (μ τ) ↦
      ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant k (μ τ) (hμ τ) (ssytFilling (T τ)))) ≤
      (Submodule.span k {ψ : C(X, k) | ∃ T U : ∀ τ, BoundedSSYT N (μ τ),
        ∀ γ, ψ γ = prodSchurMatrix μ (z γ) T U}).comap (z.evalMulLeft y).toLinearMap from h hspan
  refine Submodule.span_le.2 ?_
  rintro _ ⟨T, rfl⟩
  let c (U : ∀ τ, BoundedSSYT N (μ τ)) : C(X, k) := ⟨fun γ ↦ prodSchurMatrix μ (z γ) T U,
    ((continuous_prodSchurMatrix μ).comp z.continuous).matrix_elem T U⟩
  -- the bideterminant expansion of the row substitution by `z γ`, evaluated at `y`
  have hc : z.evalMulLeft y (∏ τ : Φ, rename (Sigma.mk τ)
      (bideterminant k (μ τ) (hμ τ) (ssytFilling (T τ)))) =
        ∑ U, MvPolynomial.eval (fun p : Σ _ : Φ, Fin N × Fin n ↦ y p.1 p.2.1 p.2.2)
          (∏ τ : Φ, rename (Sigma.mk τ)
            (bideterminant k (μ τ) (hμ τ) (ssytFilling (U τ)))) • c U := by
    ext γ
    rw [evalMulLeft_apply, prodMvPolynomialMulLeft_prod_rename_bideterminant, map_sum]
    simp only [smul_eval, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, coe_mk, c, mul_comm]
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, hc]
  exact Submodule.sum_mem _ fun U _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, U, fun _ ↦ rfl⟩)

end Span

section RapidWeights

/-- The weakly decreasing row lengths `d` whose beta-numbers `d j + (N - 1 - j)` decrease by a
factor of more than `B` at each step. -/
private def rapidWeights (B N : ℕ) : Set (Fin N → ℕ) :=
  {d | Antitone d ∧ ∀ i j : Fin N, i < j → B * (d j + (N - 1 - j)) < d i + (N - 1 - i)}

/-- Raising the first row length by one keeps the beta-numbers rapidly decreasing. -/
private theorem add_single_mem_rapidWeights {B : ℕ} [NeZero N] {d : Fin N → ℕ}
    (hd : d ∈ rapidWeights B N) : d + Pi.single 0 1 ∈ rapidWeights B N := by
  have hle (i : Fin N) : d i ≤ (d + Pi.single 0 1 : Fin N → ℕ) i := Nat.le_add_right _ _
  have heq {i j : Fin N} (hij : i < j) : (d + Pi.single 0 1 : Fin N → ℕ) j = d j := by
    simp [((Fin.zero_le i).trans_lt hij).ne']
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact (heq hij).trans_le ((hd.1 hij.le).trans (hle i))
  · rw [heq hij]
    exact (hd.2 i j hij).trans_le (Nat.add_le_add_right (hle i) _)

/-- The powers `(B * (N + 1) + 1) ^ (N - i)` are row lengths with rapidly decreasing
beta-numbers. -/
private theorem rapidWeights_nonempty (B N : ℕ) : (rapidWeights B N).Nonempty := by
  let c := B * (N + 1) + 1
  have hc : 1 ≤ c := Nat.le_add_left _ _
  refine ⟨fun i ↦ c ^ (N - (i : ℕ)), fun i j hij ↦ Nat.pow_le_pow_right hc (by grind),
    fun i j hij ↦ ?_⟩
  have hpow : 1 ≤ c ^ (N - (j : ℕ)) := Nat.one_le_pow _ _ hc
  calc B * (c ^ (N - (j : ℕ)) + (N - 1 - j))
      ≤ B * (c ^ (N - (j : ℕ)) + N * c ^ (N - (j : ℕ))) := by
        gcongr
        exact (by grind : N - 1 - (j : ℕ) ≤ N).trans (Nat.le_mul_of_pos_right N hpow)
    _ = B * (N + 1) * c ^ (N - (j : ℕ)) := by ring
    _ < c * c ^ (N - (j : ℕ)) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpow
    _ = c ^ (N - (j : ℕ) + 1) := (pow_succ' _ _).symm
    _ ≤ c ^ (N - (i : ℕ)) := Nat.pow_le_pow_right hc (by grind)
    _ ≤ c ^ (N - (i : ℕ)) + (N - 1 - i) := Nat.le_add_right _ _

/-- Row lengths with rapidly decreasing beta-numbers are those of a free Young diagram. -/
private theorem exists_rowLen_eq_of_mem_rapidWeights {B : ℕ} {d : Fin N → ℕ}
    (hd : d ∈ rapidWeights B N) :
    ∃ μ : YoungDiagram, (μ.colLen 0 ≤ N ∧
      HasNoSmallRelations B fun j : Fin N ↦ (μ.betaNumber N j : ℤ)) ∧
        ∀ i : Fin N, μ.rowLen i = d i := by
  refine ⟨YoungDiagram.ofRowLensFin d hd.1, ⟨YoungDiagram.colLen_zero_ofRowLensFin_le d hd.1,
    hasNoSmallRelations_of_rapid_decrease (fun _ ↦ Int.natCast_nonneg _) fun i j hij ↦ ?_⟩,
    YoungDiagram.rowLen_ofRowLensFin d hd.1⟩
  simp only [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofRowLensFin]
  exact_mod_cast hd.2 i j hij

end RapidWeights

section Zero

variable [CommRing k] [TopologicalSpace k] [IsTopologicalRing k]

/-- For matrices of size `0`, a function that factors through `z` is constant, and the coefficient
of the empty shapes is `1`. -/
private theorem mem_span_prodSchurMatrix_of_factorsThrough
    (z : C(X, Φ → Matrix (Fin 0) (Fin 0) k)) (B : ℕ) {φ : C(X, k)}
    (hφ : Function.FactorsThrough φ z) :
    φ ∈ Submodule.span k {ψ : C(X, k) | ∃ μ : Φ → YoungDiagram,
      (∀ τ, (μ τ).colLen 0 ≤ 0 ∧
        HasNoSmallRelations B fun j : Fin 0 ↦ ((μ τ).betaNumber 0 j : ℤ)) ∧
      ∃ T U : ∀ τ, BoundedSSYT 0 (μ τ), ∀ γ, ψ γ = prodSchurMatrix μ (z γ) T U} := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨a⟩⟩
  · rw [Subsingleton.elim φ 0]
    exact Submodule.zero_mem _
  have hconst : φ = φ a • (1 : C(X, k)) := by
    ext γ
    simp [hφ (Subsingleton.elim (z γ) (z a))]
  rw [hconst]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun _ ↦ ⊥, fun _ ↦ ⟨by simp,
    hasNoSmallRelations_iff.2 fun _ _ _ _ _ ↦ Subsingleton.elim _ _⟩, default, default,
    fun γ ↦ ?_⟩)
  rw [Subsingleton.elim (z γ) fun _ ↦ 1, prodSchurMatrix_one, Matrix.one_apply_eq, one_apply]

end Zero

section Density

variable [CompactSpace X] [NormedField k] [IsUltrametricDist k]

/-- **The Schur matrices of free shapes have dense entries.** Let `z` be a continuous family of
invertible matrices over a compact space, with entries in a subfield `L` of the ultrametric field
`k` such that `k` has rank at least `N` over `L`. Then every continuous `φ` that factors through
`z` is a uniform limit of linear combinations of entries of `γ ↦ prodSchurMatrix μ (z γ)`, for
shapes `μ τ` with at most `N` rows whose beta-numbers have no small relations up to `B`. -/
theorem mem_topologicalClosure_span_prodSchurMatrix (z : C(X, Φ → Matrix (Fin N) (Fin N) k))
    (hz : ∀ γ τ, IsUnit (z γ τ)) {L : Subfield k} (hL : ∀ γ τ i j, z γ τ i j ∈ L)
    (hrank : N ≤ Module.rank L k) (B : ℕ) {φ : C(X, k)} (hφ : Function.FactorsThrough φ z) :
    φ ∈ (Submodule.span k {ψ : C(X, k) | ∃ μ : Φ → YoungDiagram,
      (∀ τ, (μ τ).colLen 0 ≤ N ∧
        HasNoSmallRelations B fun j : Fin N ↦ ((μ τ).betaNumber N j : ℤ)) ∧
      ∃ T U : ∀ τ, BoundedSSYT N (μ τ),
        ∀ γ, ψ γ = prodSchurMatrix μ (z γ) T U}).topologicalClosure := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Submodule.le_topologicalClosure _ (mem_span_prodSchurMatrix_of_factorsThrough z B hφ)
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hrank
  -- the lower triangular matrix with the entry `v b` at each place `s ≤ b` of row `b`
  let y : Matrix (Fin N) (Fin N) k := Matrix.of fun b s ↦ if s ≤ b then v b else 0
  have hy : y.IsLowerTriangular := fun b s (hbs : b < s) ↦ by simp [y, hbs]
  obtain ⟨d, hd⟩ := rapidWeights_nonempty B N
  obtain ⟨μ, hμ, hμd⟩ := exists_rowLen_eq_of_mem_rapidWeights hd
  refine Submodule.topologicalClosure_mono (fun f hf ↦ ?_)
    (mem_topologicalClosure_evalMulLeftSubmodule_of_isUnit z (fun _ ↦ y)
      (D := {d | ∀ τ, d τ ∈ rapidWeights B N}) (fun d hd τ σ ↦ ?_) hL hv
      (fun _ b ↦ by simp [y]) φ (fun _ _ h ↦ hφ h) hz (d := fun _ ↦ d) (fun _ ↦ hd)
      (w := ∏ τ : Φ, rename (Sigma.mk τ)
        (bideterminant k μ hμ.1 (ssytFilling (BoundedSSYT.highestWeight μ hμ.1)))) ?_ ?_)
  · -- the evaluated dual Weyl vectors are combinations of entries of Schur matrices
    obtain ⟨F, hF, rfl⟩ := mem_evalMulLeftSubmodule.1 hf
    refine (iSup₂_le fun d hd G hG ↦ ?_ : _ ≤ (Submodule.span k _).comap
      (z.evalMulLeft fun _ ↦ y).toLinearMap) hF
    choose ν hν hνd using fun τ ↦ exists_rowLen_eq_of_mem_rapidWeights (hd τ)
    obtain rfl : (fun τ (s : Fin N) ↦ (ν τ).rowLen s) = d := funext₂ hνd
    refine Submodule.span_mono ?_ (evalMulLeft_mem_span_prodSchurMatrix z _ (fun τ ↦ (hν τ).1) hG)
    rintro ψ ⟨T, U, h⟩
    exact ⟨ν, hν, T, U, h⟩
  · rcases eq_or_ne σ τ with rfl | hστ
    · simpa using add_single_mem_rapidWeights (hd σ)
    · simpa [Pi.single_eq_of_ne hστ] using hd σ
  · simpa only [hμd] using prod_rename_bideterminant_mem_multiDualWeylModule (R := k)
      (N := fun _ : Φ ↦ N) (n := fun _ ↦ N) (fun _ ↦ μ) (fun _ ↦ hμ.1)
      fun _ ↦ ssytFilling (BoundedSSYT.highestWeight μ hμ.1)
  · -- the highest-weight bideterminants at `y` are products of powers of the entries of `v`
    have h : evalVector μ hμ.1 y (BoundedSSYT.highestWeight μ hμ.1) ≠ 0 := by
      rw [evalVector_apply_highestWeight_of_isLowerTriangular hμ.1 hy]
      exact Finset.prod_ne_zero_iff.2 fun a _ ↦ pow_ne_zero _ (by simp [y, hv.ne_zero])
    rw [evalVector_apply] at h
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun τ _ ↦ by
      simpa only [eval_rename, Function.comp_def] using h

/-- **Matrix coefficients of free weights are dense.** Let `z` be a continuous family of elements
of `∏ τ : Φ, GL_N(k)` over a compact space, with entries in a subfield `L` of the ultrametric field
`k` such that `k` has rank at least `N` over `L`. For all determinant exponents `e` and every bound
`B`, every continuous `φ` that factors through `z` is a uniform limit of linear combinations of
matrix coefficients `γ ↦ prodSchurRep μ e (z γ) T U`, for shapes `μ τ` with at most `N` rows whose
beta-numbers have no small relations up to `B`. -/
theorem mem_topologicalClosure_span_prodSchurRep [DecidableEq Φ]
    [∀ ν : YoungDiagram, DecidableEq (BoundedSSYT N ν)] (z : C(X, Φ → Matrix.GeneralLinearGroup
      (Fin N) k)) {L : Subfield k} (hL : ∀ γ τ i j, z γ τ i j ∈ L) (hrank : N ≤ Module.rank L k)
    (B : ℕ) (e : Φ → ℤ) {φ : C(X, k)} (hφ : Function.FactorsThrough φ z) :
    φ ∈ (Submodule.span k {ψ : C(X, k) | ∃ μ : Φ → YoungDiagram,
      (∀ τ, (μ τ).colLen 0 ≤ N ∧
        HasNoSmallRelations B fun j : Fin N ↦ ((μ τ).betaNumber N j : ℤ)) ∧
      ∃ T U : ∀ τ, BoundedSSYT N (μ τ),
        ∀ γ, ψ γ = (prodSchurRep μ e (z γ)).val T U}).topologicalClosure := by
  let zM : C(X, Φ → Matrix (Fin N) (Fin N) k) := ⟨fun γ τ ↦ (z γ τ).val,
    continuous_pi fun τ ↦ Units.continuous_val.comp ((continuous_apply τ).comp z.continuous)⟩
  -- the determinant twist and its inverse, as continuous functions
  let u (γ : X) : kˣ := ∏ τ, Matrix.GeneralLinearGroup.det (z γ τ) ^ e τ
  have hu : Continuous u := continuous_finsetProd _ fun τ _ ↦
    (Matrix.GeneralLinearGroup.continuous_det.comp
      ((continuous_apply τ).comp z.continuous)).zpow (e τ)
  let δ : C(X, k) := ⟨fun γ ↦ (u γ).val, Units.continuous_val.comp hu⟩
  let δ' : C(X, k) := ⟨fun γ ↦ (u γ)⁻¹.val, Units.continuous_val.comp hu.inv⟩
  -- approximate `δ⁻¹ * φ` by entries of Schur matrices, and multiply by `δ`
  have hφ' : Function.FactorsThrough (δ' * φ) zM := fun a b hab ↦ by
    have h : z a = z b := funext fun τ ↦ Units.ext (congrFun hab τ)
    simp [δ', u, h, hφ h]
  have hmem := mem_topologicalClosure_span_prodSchurMatrix zM (fun γ τ ↦ (z γ τ).isUnit) hL
    hrank B hφ'
  have hδ : δ * (δ' * φ) = φ := by
    ext γ
    simp [δ, δ']
  rw [← hδ]
  refine map_mem_closure (continuous_const_mul δ) hmem fun f hf ↦ ?_
  refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span k _).comap (LinearMap.mulLeft k δ)) hf
  rintro ψ ⟨μ, hμ, T, U, hψ⟩
  refine Submodule.subset_span ⟨μ, hμ, T, U, fun γ ↦ ?_⟩
  simp [hψ, δ, u, zM, coe_prodSchurRep_apply, Units.coe_prod]

/-- **Density of free weights over a finite extension of `ℚ_[p]`.** Let `k` be an algebraically
closed ultrametric field containing `ℚ_[p]`, and `z` a continuous family of elements of
`∏ τ : Φ, GL_N(k)` over a compact space, with entries in one finite extension `L` of `ℚ_[p]`. For
all determinant exponents `e` and every bound `B`, every continuous `φ` that factors through `z` is
a uniform limit of linear combinations of matrix coefficients `γ ↦ prodSchurRep μ e (z γ) T U`, for
shapes `μ τ` with at most `N` rows whose beta-numbers have no small relations up to `B`. -/
theorem mem_topologicalClosure_span_prodSchurRep_of_isAlgClosed [DecidableEq Φ]
    [∀ ν : YoungDiagram, DecidableEq (BoundedSSYT N ν)] {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] k]
    [IsAlgClosed k] (z : C(X, Φ → Matrix.GeneralLinearGroup (Fin N) k))
    (L : IntermediateField ℚ_[p] k) [FiniteDimensional ℚ_[p] L] (hL : ∀ γ τ i j, z γ τ i j ∈ L)
    (B : ℕ) (e : Φ → ℤ) {φ : C(X, k)} (hφ : Function.FactorsThrough φ z) :
    φ ∈ (Submodule.span k {ψ : C(X, k) | ∃ μ : Φ → YoungDiagram,
      (∀ τ, (μ τ).colLen 0 ≤ N ∧
        HasNoSmallRelations B fun j : Fin N ↦ ((μ τ).betaNumber N j : ℤ)) ∧
      ∃ T U : ∀ τ, BoundedSSYT N (μ τ),
        ∀ γ, ψ γ = (prodSchurRep μ e (z γ)).val T U}).topologicalClosure := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hrank : Cardinal.aleph0 ≤ Module.rank L k :=
    (Padic.mulValuation (p := p)).aleph0_le_rank_of_isAlgClosed (x := (p : ℚ_[p]))
      ((Valuation.ne_zero_iff _).2 hp) (by simp [Padic.mulValuation_toFun, hp])
  exact mem_topologicalClosure_span_prodSchurRep z (L := L.toSubfield) hL
    ((Cardinal.natCast_lt_aleph0 (n := N)).le.trans hrank) B e hφ

end Density

end ContinuousMap
