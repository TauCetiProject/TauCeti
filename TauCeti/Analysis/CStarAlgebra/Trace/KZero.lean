/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Trace.Bounded
public import TauCeti.Analysis.CStarAlgebra.Trace.Matrix.Projection
public import TauCeti.Analysis.CStarAlgebra.TracePairing.Basic

/-!
# The pairing of a densely defined trace with the projection `K₀`-group

Let `τ : B → [0,∞]` be a trace on a C⋆-algebra `B` (`TauCeti.IsTrace`). For a rectangular matrix
`v` over `B`, the diagonal entries of `vᴴ v` and `v vᴴ` are `Σₖ vₖᵢ⋆vₖᵢ` and `Σᵢ vₖᵢvₖᵢ⋆`, sums of
positive elements, so additivity of `τ` on `B₊` and the trace identity give
`Σᵢ τ((vᴴ v)ᵢᵢ) = Σᵢ,ₖ τ(vₖᵢ⋆vₖᵢ) = Σₖ τ((v vᴴ)ₖₖ)`. Hence the amplified trace
`τ_n(p) = Σᵢ τ(pᵢᵢ) ∈ [0,∞]` takes the same value on Murray–von Neumann equivalent matrix
projections of any sizes, and it is additive under block sum: it is an additive map
`V(B) →+ [0,∞]` on the projection monoid (`TauCeti.IsTrace.projectionMonoidHom`). No linearity,
finiteness or continuity of `τ` enters.

If `τ` is densely defined, every projection of `M_n(B)` has finite amplified trace (Thomsen [WTK],
Lemma 4.11, `TauCeti.IsTrace.matrixTrace_lt_top_of_isStarProjection`), so the real parts form an
additive map `V(B) →+ ℝ` and extend to the **trace homomorphism**
`τ_* : K₀(B) →+ ℝ` on the projection `K₀`-group (`TauCeti.IsTrace.kZeroPairing`), with
`τ_*([e] - [f]) = τ_n(e) - τ_m(f)` (Thomsen [WTK], formula (4.1)). For unital `B` the projection
`K₀`-group is the operator `K₀`-group. The homomorphism is positive on classes of projections,
and strictly positive on nonzero projections when `τ` is faithful. It extends the pairing
`TauCeti.PositiveTracialFunctional.kZeroPairing` of positive tracial functionals: a trace that is
finite on `B₊` has the pairing of its positive tracial functional. It is natural,
`(τ ∘ φ)_* = τ_* ∘ φ_*` for a star homomorphism `φ` along which `τ ∘ φ` is densely defined, and
additive and positively homogeneous in `τ`.

## Main definitions

* `TauCeti.IsTrace.projectionMonoidHom`: the additive map `V(B) →+ [0,∞]`, `[p] ↦ τ_n(p)`.
* `TauCeti.IsTrace.kZeroPairing`: the trace homomorphism `τ_* : K₀(B) →+ ℝ` of a densely defined
  trace.

## Main statements

* `TauCeti.IsTrace.sum_map_eq_of_isMurrayVonNeumannEquivalent`: `τ_n(p) = τ_m(q)` for equivalent
  matrix projections `p` and `q`.
* `TauCeti.IsTrace.kZeroPairing_of_mk`: `τ_* [p] = τ_n(p)`.
* `TauCeti.IsTrace.kZeroPairing_of_mk_pos`: `0 < τ_* [p]` for a faithful `τ` and `p ≠ 0`.
* `TauCeti.IsTrace.kZeroPairing_eq_kZeroPairing_toPositiveTracialFunctional`: a bounded trace has
  the pairing of its positive tracial functional.
* `TauCeti.IsTrace.kZeroPairing_comp`: naturality, `(τ ∘ φ)_* = τ_* ∘ φ_*`.
* `TauCeti.IsTrace.kZeroPairing_add`, `TauCeti.IsTrace.kZeroPairing_const_mul`:
  `(τ + σ)_* = τ_* + σ_*` and `(c τ)_* = c τ_*`.

## References

* Klaus Thomsen, *On weights, traces and K-theory*, arXiv:2211.03172, version of 15 March 2024:
  §4, formula (4.1) and Lemma 4.11.
* B. Blackadar, *K-Theory for Operator Algebras*, 2nd ed., Cambridge University Press (1998),
  §6.9.
-/

public section

open Matrix Algebra
open scoped ENNReal NNReal

namespace TauCeti

variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ σ : B → ℝ≥0∞} {m n : Type*} [Fintype m] [Fintype n]

namespace IsTrace

/-! ### The amplified trace on the projection monoid -/

/-- **The trace identity for rectangular matrices**: for a trace `τ` and a matrix `v` over `B`,
`Σᵢ τ((vᴴ v)ᵢᵢ) = Σₖ τ((v vᴴ)ₖₖ)`. -/
theorem sum_map_conjTranspose_mul_self (hτ : IsTrace τ) (v : Matrix n m B) :
    ∑ i, τ ((vᴴ * v) i i) = ∑ k, τ ((v * vᴴ) k k) := by
  simp only [Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ hτ.map_sum_of_nonneg _ fun k _ ↦ star_mul_self_nonneg (v k i),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hτ.map_sum_of_nonneg _ fun i _ ↦ mul_star_self_nonneg (v k i)]
  exact Finset.sum_congr rfl fun i _ ↦ hτ.map_star_mul_self _

/-- A trace has the same amplified trace `τ_n(p) = Σᵢ τ(pᵢᵢ)` on Murray–von Neumann equivalent
matrix projections of any sizes. -/
theorem sum_map_eq_of_isMurrayVonNeumannEquivalent (hτ : IsTrace τ) {p : Matrix m m B}
    {q : Matrix n n B} (h : IsMurrayVonNeumannEquivalent p q) :
    ∑ i, τ (p i i) = ∑ k, τ (q k k) := by
  obtain ⟨-, -, v, rfl, rfl⟩ := h
  exact hτ.sum_map_conjTranspose_mul_self v

/-- The amplified trace `[p] ↦ τ_n(p) = Σᵢ τ(pᵢᵢ)` of a trace, as an additive map on the projection
monoid `V(B)`. -/
noncomputable def projectionMonoidHom (hτ : IsTrace τ) : ProjectionMonoid B →+ ℝ≥0∞ where
  toFun := ProjectionMonoid.lift (fun p _ ↦ ∑ i, τ (p i i))
    fun _ _ h ↦ hτ.sum_map_eq_of_isMurrayVonNeumannEquivalent h
  map_zero' := by
    rw [← ProjectionMonoid.mk_zero (m := Fin 0), ProjectionMonoid.lift_mk]
    simp
  map_add' x y := by
    induction x using ProjectionMonoid.ind with | mk k p hp => ?_
    induction y using ProjectionMonoid.ind with | mk l q hq => ?_
    rw [← ProjectionMonoid.mk_fromBlocks, ProjectionMonoid.lift_mk, ProjectionMonoid.lift_mk,
      ProjectionMonoid.lift_mk_of_equiv _ _ _ finSumFinEquiv]
    rw [← hτ.sum_map_eq_of_isMurrayVonNeumannEquivalent
      ((hp.fromBlocks_zero₁₂_zero₂₁ hq).isMurrayVonNeumannEquivalent_reindex finSumFinEquiv)]
    simp [Fintype.sum_sum_type]

/-- The amplified trace sends the class of a matrix projection `p` to `τ_n(p) = Σᵢ τ(pᵢᵢ)`. -/
theorem projectionMonoidHom_mk (hτ : IsTrace τ) {p : Matrix m m B} (hp : IsStarProjection p) :
    hτ.projectionMonoidHom (ProjectionMonoid.mk p hp) = ∑ i, τ (p i i) := by
  rw [projectionMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    ProjectionMonoid.lift_mk_of_equiv _ _ hp (Fintype.equivFin m)]
  exact (hτ.sum_map_eq_of_isMurrayVonNeumannEquivalent
    (hp.isMurrayVonNeumannEquivalent_reindex _)).symm

/-- For a densely defined trace, every matrix projection `p` over `B` has finite amplified trace
`τ_n(p) = Σᵢ τ(pᵢᵢ)` (Thomsen [WTK], Lemma 4.11). -/
theorem sum_map_lt_top_of_isStarProjection (hτ : IsTrace τ) (hd : IsDenselyDefined τ)
    {p : Matrix m m B} (hp : IsStarProjection p) : ∑ i, τ (p i i) < ∞ := by
  simpa [matrixTrace_apply, CStarMatrix.ofMatrix_apply] using
    hτ.matrixTrace_lt_top_of_isStarProjection hd (CStarMatrix.isStarProjection_ofMatrix_iff.2 hp)

/-- For a densely defined trace, the amplified trace of every class in `V(B)` is finite. -/
theorem projectionMonoidHom_lt_top (hτ : IsTrace τ) (hd : IsDenselyDefined τ)
    (x : ProjectionMonoid B) : hτ.projectionMonoidHom x < ∞ := by
  induction x using ProjectionMonoid.ind with
  | mk k p hp =>
    rw [projectionMonoidHom_mk]
    exact hτ.sum_map_lt_top_of_isStarProjection hd hp

/-! ### The trace homomorphism -/

/-- The amplified trace of a densely defined trace, as a real-valued additive map on `V(B)`. -/
private noncomputable def projectionMonoidHomReal (hτ : IsTrace τ) (hd : IsDenselyDefined τ) :
    ProjectionMonoid B →+ ℝ where
  toFun x := (hτ.projectionMonoidHom x).toReal
  map_zero' := by simp
  map_add' x y := by
    rw [map_add, ENNReal.toReal_add (hτ.projectionMonoidHom_lt_top hd x).ne
      (hτ.projectionMonoidHom_lt_top hd y).ne]

/-- The **trace homomorphism** `τ_* : K₀(B) →+ ℝ` of a densely defined trace on the projection
`K₀`-group, induced by the amplified trace `τ_n(p) = Σᵢ τ(pᵢᵢ)`, which is finite on projections
(Thomsen [WTK], formula (4.1) and Lemma 4.11). -/
noncomputable def kZeroPairing (hτ : IsTrace τ) (hd : IsDenselyDefined τ) :
    ProjectionKZero B →+ ℝ :=
  GrothendieckAddGroup.lift (hτ.projectionMonoidHomReal hd)

-- Not `@[simp]`: the simp normal form of `Algebra.GrothendieckAddGroup.of x` is
-- `AddLocalization.addMonoidOf ⊤ x`, as for `TauCeti.ProjectionKZero.map_of_mk`.
/-- The trace homomorphism sends the class of a matrix projection `p` to the amplified trace
`τ_n(p) = Σᵢ τ(pᵢᵢ)`, which is finite. -/
theorem kZeroPairing_of_mk (hτ : IsTrace τ) (hd : IsDenselyDefined τ) {p : Matrix m m B}
    (hp : IsStarProjection p) :
    hτ.kZeroPairing hd (GrothendieckAddGroup.of (ProjectionMonoid.mk p hp)) =
      (∑ i, τ (p i i)).toReal := by
  rw [kZeroPairing, GrothendieckAddGroup.lift_of]
  exact congrArg ENNReal.toReal (hτ.projectionMonoidHom_mk hp)

/-- **Positivity.** The trace homomorphism is nonnegative on classes of projections. -/
theorem kZeroPairing_of_mk_nonneg (hτ : IsTrace τ) (hd : IsDenselyDefined τ) {p : Matrix m m B}
    (hp : IsStarProjection p) :
    0 ≤ hτ.kZeroPairing hd (GrothendieckAddGroup.of (ProjectionMonoid.mk p hp)) := by
  rw [kZeroPairing_of_mk]
  exact ENNReal.toReal_nonneg

/-- **Faithfulness.** For a faithful densely defined trace, the trace homomorphism is strictly
positive on the class of every nonzero matrix projection. -/
theorem kZeroPairing_of_mk_pos (hτ : IsTrace τ) (hd : IsDenselyDefined τ) (hf : IsFaithful τ)
    {p : Matrix m m B} (hp : IsStarProjection p) (hp₀ : p ≠ 0) :
    0 < hτ.kZeroPairing hd (GrothendieckAddGroup.of (ProjectionMonoid.mk p hp)) := by
  rw [kZeroPairing_of_mk]
  refine ENNReal.toReal_pos (fun h ↦ hp₀ ?_) (hτ.sum_map_lt_top_of_isStarProjection hd hp).ne
  -- `τ_n` is faithful on `M_n(B) = CStarMatrix n n B`, where the projection `p` is positive.
  exact CStarMatrix.ofMatrix.injective <|
    hf.matrixTrace.eq_zero (CStarMatrix.isStarProjection_ofMatrix_iff.2 hp).nonneg <| by
      simpa [matrixTrace_apply, CStarMatrix.ofMatrix_apply] using h

/-- Over a unital C⋆-algebra, the identity matrix of size `k` pairs to `k τ(1)`. -/
theorem kZeroPairing_of_mk_one {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {τ : B → ℝ≥0∞} (hτ : IsTrace τ) (hd : IsDenselyDefined τ) (k : ℕ) :
    hτ.kZeroPairing hd (GrothendieckAddGroup.of
      (ProjectionMonoid.mk (1 : Matrix (Fin k) (Fin k) B) (.one _))) = k * (τ 1).toReal := by
  rw [kZeroPairing_of_mk]
  simp

/-! ### Comparisons -/

/-- **Bounded traces.** A trace that is finite on `B₊` has the trace homomorphism of its positive
tracial functional `TauCeti.IsTrace.toPositiveTracialFunctional`. -/
theorem kZeroPairing_eq_kZeroPairing_toPositiveTracialFunctional (hτ : IsTrace τ)
    (hfin : ∀ x : B, 0 ≤ x → τ x < ∞) :
    hτ.kZeroPairing (isDenselyDefined_of_lt_top hfin) =
      (hτ.toPositiveTracialFunctional hfin).kZeroPairing := by
  refine GrothendieckAddGroup.addHom_ext fun x ↦ ?_
  induction x using ProjectionMonoid.ind with
  | mk k p hp =>
    rw [kZeroPairing_of_mk, PositiveTracialFunctional.kZeroPairing_of_mk,
      ENNReal.toReal_sum fun i _ ↦ (hfin _ (hp.diag_nonneg i)).ne, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hτ.toPositiveTracialFunctional_apply_of_nonneg hfin (hp.diag_nonneg i),
        Complex.ofReal_re]

/-- **Naturality.** For a star homomorphism `φ : A → B` and a densely defined trace `τ` on `B`
whose pullback `τ ∘ φ` is densely defined, the trace homomorphism of `τ ∘ φ` is that of `τ`
composed with `φ_* : K₀(A) → K₀(B)`. -/
theorem kZeroPairing_comp {F : Type*} [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B]
    [StarHomClass F A B] (hτ : IsTrace τ) (hd : IsDenselyDefined τ) (φ : F)
    (hdφ : IsDenselyDefined (τ ∘ φ)) :
    (hτ.comp φ).kZeroPairing hdφ =
      (hτ.kZeroPairing hd).comp (ProjectionKZero.map (NonUnitalStarRingHom.ofClass φ)) := by
  refine GrothendieckAddGroup.addHom_ext fun x ↦ ?_
  induction x using ProjectionMonoid.ind with
  | mk k p hp =>
    rw [AddMonoidHom.comp_apply, ProjectionKZero.map_of_mk, kZeroPairing_of_mk,
      kZeroPairing_of_mk]
    simp only [Function.comp_apply, Matrix.map_apply, NonUnitalStarRingHom.coe_ofClass]

/-- **Additivity in the trace.** If `τ + σ` is densely defined, then so are `τ` and `σ`, and
`(τ + σ)_* = τ_* + σ_*`. -/
theorem kZeroPairing_add (hτ : IsTrace τ) (hσ : IsTrace σ) (hd : IsDenselyDefined (τ + σ)) :
    (hτ.add hσ).kZeroPairing hd =
      hτ.kZeroPairing hd.of_add_left + hσ.kZeroPairing hd.of_add_right := by
  refine GrothendieckAddGroup.addHom_ext fun x ↦ ?_
  induction x using ProjectionMonoid.ind with
  | mk k p hp =>
    rw [add_apply, kZeroPairing_of_mk, kZeroPairing_of_mk, kZeroPairing_of_mk,
      ← ENNReal.toReal_add (hτ.sum_map_lt_top_of_isStarProjection hd.of_add_left hp).ne
        (hσ.sum_map_lt_top_of_isStarProjection hd.of_add_right hp).ne]
    simp only [Pi.add_apply, Finset.sum_add_distrib]

/-- **Homogeneity in the trace.** For a densely defined trace `τ` and `c ∈ [0, ∞)`, the trace
`c τ` is densely defined and `(c τ)_* = c τ_*`. -/
theorem kZeroPairing_const_mul (hτ : IsTrace τ) (hd : IsDenselyDefined τ) (c : ℝ≥0) :
    (hτ.const_mul c).kZeroPairing (hd.const_mul c) = (c : ℝ) • hτ.kZeroPairing hd := by
  refine GrothendieckAddGroup.addHom_ext fun x ↦ ?_
  induction x using ProjectionMonoid.ind with
  | mk k p hp =>
    rw [AddMonoidHom.smul_apply, kZeroPairing_of_mk, kZeroPairing_of_mk, ← Finset.mul_sum,
      ENNReal.toReal_mul, ENNReal.coe_toReal, smul_eq_mul]

end IsTrace

end TauCeti
