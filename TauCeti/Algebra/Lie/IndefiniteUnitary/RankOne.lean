/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Matrix
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.Algebra.Lie.IndefiniteUnitary.Cartan
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Dual.Basic

/-!
# Restricted roots of `𝔰𝔲(1, n)`

On `𝔰𝔲(1, r + 1) = TauCeti.specialIndefiniteUnitaryLieAlgebra Unit (Option r)` (isomorphic to
`𝔰𝔲(r + 1, 1)` by negating the form), with the Cartan involution `θ X = -Xᴴ`, take the index `0` of
`Unit` and the index `0' = none` of `Option r`, and let `𝔞 = ℝH` for `H = E_(0, 0') + E_(0', 0)`
(`TauCeti.rankOneSuCartan`). It is maximal abelian in `𝔭`
(`TauCeti.isMaximalAbelianInP_rankOneSuCartan`).

Let `λ` be the functional on `𝔞` with `λ(H) = 1` (`TauCeti.rankOneSuRestrictedRoot`). Reading
`[H, X] = dX` entrywise, the entries of `X` outside the rows and columns `0`, `0'` vanish for
`d ≠ 0`; the entries in the rows and columns `j : r` force `d² = 1` unless they vanish; and the
`2 × 2` block on `{0, 0'}` forces `d² = 4` unless it vanishes. So:

* for `d = ±1`, `𝔤_{dλ}` is the image of the real-linear injection
  `TauCeti.rankOneSuRootMap d : (r → ℂ) → 𝔰𝔲(1, r + 1)` sending `z` to the matrix with
  `X_(0, j) = z_j`, `X_(0', j) = d z_j`, `X_(j, 0) = conj z_j`, `X_(j, 0') = -d conj z_j`, so
  **`m_{±λ} = 2(n - 1)`** for `n = r + 1`;
* for `d = ±2`, `𝔤_{dλ}` is the line through
  `i(E_(0, 0) - c E_(0, 0') + c E_(0', 0) - E_(0', 0'))`, `c = d / 2`
  (`TauCeti.rankOneSuDoubleRootVector`), so **`m_{±2λ} = 1`**;
* **`Σ = {±λ, ±2λ}`** for nonempty `r` (`TauCeti.restrictedRoots_rankOneSuCartan`).

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra LieAlgebra.Orthogonal Matrix Module Submodule ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {r : Type*} [Fintype r] [DecidableEq r]

/-- The entries of an element of `𝔲(1, r + 1)`: `X_(0, 0)` and `X_(0', 0')` are imaginary,
`X_(0, 0') = conj X_(0', 0)`, `X_(j, 0) = conj X_(0, j)`, `X_(j, 0') = -conj X_(0', j)`. -/
private theorem apply_of_mem_rankOneSu {X : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℂ}
    (hX : X ∈ indefiniteUnitaryLieAlgebra Unit (Option r)) :
    star (X (.inl ()) (.inl ())) = -X (.inl ()) (.inl ()) ∧
      star (X (.inr none) (.inr none)) = -X (.inr none) (.inr none) ∧
      X (.inl ()) (.inr none) = star (X (.inr none) (.inl ())) ∧
      (∀ j : r, X (.inr (some j)) (.inl ()) = star (X (.inl ()) (.inr (some j)))) ∧
      (∀ j : r, X (.inr (some j)) (.inr none) = -star (X (.inr none) (.inr (some j)))) := by
  have h := mem_indefiniteUnitaryLieAlgebra_iff_forall.mp hX
  refine ⟨by simpa [indefiniteDiagonal] using h (.inl ()) (.inl ()),
    by simpa [indefiniteDiagonal, neg_eq_iff_eq_neg] using h (.inr none) (.inr none), ?_,
    fun j ↦ ?_, fun j ↦ ?_⟩
  · have := h (.inr none) (.inl ())
    simp only [indefiniteDiagonal, diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr, mul_one,
      neg_mul, one_mul, neg_neg] at this
    rw [← this, star_star]
  · have := h (.inl ()) (.inr (some j))
    simp only [indefiniteDiagonal, diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr, mul_neg,
      mul_one, one_mul, neg_inj] at this
    rw [← this, star_star]
  · have := h (.inr none) (.inr (some j))
    simp only [indefiniteDiagonal, diagonal_apply_eq, Sum.elim_inr, mul_neg, mul_one, neg_mul,
      one_mul, neg_neg] at this
    rw [← this, star_neg, star_star, neg_neg]

variable (r) in
/-- `H = E_(0, 0') + E_(0', 0)` in `𝔰𝔲(1, r + 1)`. -/
noncomputable def rankOneSuElement : specialIndefiniteUnitaryLieAlgebra Unit (Option r) :=
  ⟨single (.inl ()) (.inr none) 1 + single (.inr none) (.inl ()) 1, by
    refine mem_specialIndefiniteUnitaryLieAlgebra_iff.mpr
      ⟨mem_indefiniteUnitaryLieAlgebra_iff_forall.mpr fun a b ↦ ?_, ?_⟩
    · simp only [Matrix.add_apply, single_apply, indefiniteDiagonal, diagonal_apply_eq]
      rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;> simp
    · simp [trace, Fintype.sum_sum_type]⟩

/-- `rankOneSuElement` is `E_(0, 0') + E_(0', 0)`. -/
@[simp]
theorem coe_rankOneSuElement :
    (rankOneSuElement r : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℂ) =
      single (.inl ()) (.inr none) 1 + single (.inr none) (.inl ()) 1 :=
  (rfl)

variable (r) in
/-- `𝔞 = ℝH` in `𝔰𝔲(1, r + 1)`, `H = E_(0, 0') + E_(0', 0)`. -/
noncomputable def rankOneSuCartan :
    Submodule ℝ (specialIndefiniteUnitaryLieAlgebra Unit (Option r)) :=
  ℝ ∙ rankOneSuElement r

/-- `𝔞` is the line through `H`. -/
theorem rankOneSuCartan_eq_span : rankOneSuCartan r = ℝ ∙ rankOneSuElement r :=
  (rfl)

/-- `H` as an element of `𝔞`. -/
noncomputable def rankOneSuCartanElement : rankOneSuCartan r :=
  ⟨rankOneSuElement r, mem_span_singleton_self _⟩

/-- `rankOneSuCartanElement` is `H`. -/
@[simp]
theorem coe_rankOneSuCartanElement :
    (rankOneSuCartanElement : rankOneSuCartan r) = rankOneSuElement r :=
  (rfl)

/-- `H ≠ 0`. -/
theorem rankOneSuElement_ne_zero : rankOneSuElement r ≠ 0 := fun h ↦ by
  simpa using congrFun (congrFun (congrArg Subtype.val h) (.inl ())) (.inr none)

variable (r) in
/-- The functional `λ` on `𝔞 = ℝH` with `λ(H) = 1`, the coordinate along `H`; it is a restricted
root when `r` is nonempty. -/
noncomputable def rankOneSuRestrictedRoot : Dual ℝ (rankOneSuCartan r) :=
  (LinearEquiv.coord ℝ _ (rankOneSuElement r) rankOneSuElement_ne_zero).toLinearMap ∘ₗ
    (LinearEquiv.ofEq _ _ rankOneSuCartan_eq_span).toLinearMap

/-- `λ` is the coordinate along `H`. -/
theorem rankOneSuRestrictedRoot_eq_coord :
    rankOneSuRestrictedRoot r =
      (LinearEquiv.coord ℝ _ (rankOneSuElement r) rankOneSuElement_ne_zero).toLinearMap ∘ₗ
        (LinearEquiv.ofEq _ _ rankOneSuCartan_eq_span).toLinearMap :=
  (rfl)

/-- `H` as an element of `ℝ ∙ H` is `H` as an element of `𝔞`, transported along
`rankOneSuCartan_eq_span`. -/
private theorem ofEq_rankOneSuCartanElement :
    LinearEquiv.ofEq _ _ rankOneSuCartan_eq_span (rankOneSuCartanElement (r := r)) =
      ⟨rankOneSuElement r, mem_span_singleton_self _⟩ :=
  Subtype.ext (LinearEquiv.coe_ofEq_apply _ _)

/-- `λ(H) = 1`. -/
@[simp]
theorem rankOneSuRestrictedRoot_rankOneSuCartanElement :
    rankOneSuRestrictedRoot r rankOneSuCartanElement = 1 := by
  rw [rankOneSuRestrictedRoot_eq_coord, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, ofEq_rankOneSuCartanElement, LinearEquiv.coord_self]

/-- Every element of `𝔞` is `λ(x) H`. -/
theorem eq_rankOneSuRestrictedRoot_smul (x : rankOneSuCartan r) :
    x = rankOneSuRestrictedRoot r x • rankOneSuCartanElement := by
  refine Subtype.ext ?_
  rw [SetLike.val_smul, coe_rankOneSuCartanElement, rankOneSuRestrictedRoot_eq_coord,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coord_apply_smul, LinearEquiv.coe_ofEq_apply]

/-- `𝔞` is spanned by `H`. -/
theorem span_rankOneSuCartanElement :
    span ℝ {(rankOneSuCartanElement : rankOneSuCartan r)} = ⊤ :=
  eq_top_iff'.2 fun x ↦ mem_span_singleton.2 ⟨_, (eq_rankOneSuRestrictedRoot_smul x).symm⟩

/-- A functional on `𝔞` is `μ(H) λ`. -/
theorem eq_apply_smul_rankOneSuRestrictedRoot (μ : Dual ℝ (rankOneSuCartan r)) :
    μ = μ rankOneSuCartanElement • rankOneSuRestrictedRoot r :=
  Dual.eq_apply_smul_of_apply_eq_one span_rankOneSuCartanElement
    rankOneSuRestrictedRoot_rankOneSuCartanElement μ

/-- A functional on `𝔞` is `c λ` exactly when `μ(H) = c`. -/
theorem eq_smul_rankOneSuRestrictedRoot_iff (μ : Dual ℝ (rankOneSuCartan r)) (c : ℝ) :
    μ = c • rankOneSuRestrictedRoot r ↔ μ rankOneSuCartanElement = c :=
  Dual.eq_smul_iff_of_apply_eq_one span_rankOneSuCartanElement
    rankOneSuRestrictedRoot_rankOneSuCartanElement μ c

/-- Membership in `𝔤_μ` is the single eigenvector equation `[H, X] = μ(H) X`. -/
theorem mem_restrictedRootSpace_rankOneSuCartan_iff {μ : Dual ℝ (rankOneSuCartan r)}
    {X : specialIndefiniteUnitaryLieAlgebra Unit (Option r)} :
    X ∈ (rankOneSuCartan r).restrictedRootSpace μ ↔
      ⁅rankOneSuElement r, X⁆ = μ rankOneSuCartanElement • X :=
  mem_restrictedRootSpace_span_singleton_iff

/-- The entries of `[H, X]`. -/
theorem coe_lie_rankOneSuElement_apply (X : specialIndefiniteUnitaryLieAlgebra Unit (Option r))
    (a b : Unit ⊕ Option r) :
    ((⁅rankOneSuElement r, X⁆ : specialIndefiniteUnitaryLieAlgebra Unit (Option r)) :
        Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℂ) a b =
      (if a = .inl () then X.val (.inr none) b
        else 0) +
        (if a = .inr none then X.val (.inl ()) b
          else 0) -
        ((if b = .inr none then X.val a (.inl ())
          else 0) +
          if b = .inl () then X.val a (.inr none)
            else 0) := by
  simp [Ring.lie_def, Matrix.add_mul, Matrix.mul_add, single_mul_apply, mul_single_apply]

/-- If `[H, X] = dX`, the entries of `X` satisfy `X_(0', j) = d X_(0, j)`, `X_(0, j) = d X_(0', j)`,
`d X_(i, j) = 0` for `i, j : r`, and four linear equations on the block `{0, 0'}`. -/
private theorem apply_of_lie_rankOneSuElement_eq_smul {d : ℝ}
    {X : specialIndefiniteUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSuElement r, X⁆ = d • X) :
    (∀ j : r, X.val (.inr none) (.inr (some j)) = d * X.val (.inl ()) (.inr (some j))) ∧
    (∀ j : r, X.val (.inl ()) (.inr (some j)) = d * X.val (.inr none) (.inr (some j))) ∧
    (∀ i j : r, d * X.val (.inr (some i)) (.inr (some j)) = 0) ∧
    X.val (.inr none) (.inl ()) - X.val (.inl ()) (.inr none) = d * X.val (.inl ()) (.inl ()) ∧
    X.val (.inr none) (.inr none) - X.val (.inl ()) (.inl ()) = d * X.val (.inl ()) (.inr none) ∧
    X.val (.inl ()) (.inl ()) - X.val (.inr none) (.inr none) = d * X.val (.inr none) (.inl ()) ∧
    X.val (.inl ()) (.inr none) - X.val (.inr none) (.inl ()) =
      d * X.val (.inr none) (.inr none) := by
  have h (a b : Unit ⊕ Option r) := congrArg (fun Y : specialIndefiniteUnitaryLieAlgebra Unit
    (Option r) ↦ (Y : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℂ) a b) hX
  simp only [coe_lie_rankOneSuElement_apply, SetLike.val_smul, Matrix.smul_apply,
    Complex.real_smul] at h
  refine ⟨fun j ↦ by simpa using h (.inl ()) (.inr (some j)),
    fun j ↦ by simpa using h (.inr none) (.inr (some j)),
    fun i j ↦ by simpa using (h (.inr (some i)) (.inr (some j))).symm,
    by simpa using h (.inl ()) (.inl ()), by simpa using h (.inl ()) (.inr none),
    by simpa using h (.inr none) (.inl ()), by simpa using h (.inr none) (.inr none)⟩

/-! ### The root spaces `𝔤_{±λ}` -/

variable (r) in
/-- The matrix with `X_(0, j) = z_j`, `X_(0', j) = c z_j`, `X_(j, 0) = conj z_j`,
`X_(j, 0') = -c conj z_j` and zeros elsewhere. -/
def rankOneSuRootMatrix (c : ℝ) (z : r → ℂ) : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℂ :=
  fun a b ↦ match a, b with
    | .inl _, .inr (some j) => z j
    | .inr none, .inr (some j) => c * z j
    | .inr (some j), .inl _ => conj (z j)
    | .inr (some j), .inr none => -(c * conj (z j))
    | _, _ => 0

section

omit [Fintype r] [DecidableEq r]

/-- The `(0, j)` entry of `rankOneSuRootMatrix c z` is `z_j`. -/
@[simp]
theorem rankOneSuRootMatrix_inl_inr_some (c : ℝ) (z : r → ℂ) (j : r) (u : Unit) :
    rankOneSuRootMatrix r c z (.inl u) (.inr (some j)) = z j :=
  (rfl)

/-- The `(0', j)` entry of `rankOneSuRootMatrix c z` is `c z_j`. -/
@[simp]
theorem rankOneSuRootMatrix_inr_none_inr_some (c : ℝ) (z : r → ℂ) (j : r) :
    rankOneSuRootMatrix r c z (.inr none) (.inr (some j)) = c * z j :=
  (rfl)

/-- The `(j, 0)` entry of `rankOneSuRootMatrix c z` is `conj z_j`. -/
@[simp]
theorem rankOneSuRootMatrix_inr_some_inl (c : ℝ) (z : r → ℂ) (j : r) (u : Unit) :
    rankOneSuRootMatrix r c z (.inr (some j)) (.inl u) = conj (z j) :=
  (rfl)

/-- The `(j, 0')` entry of `rankOneSuRootMatrix c z` is `-c conj z_j`. -/
@[simp]
theorem rankOneSuRootMatrix_inr_some_inr_none (c : ℝ) (z : r → ℂ) (j : r) :
    rankOneSuRootMatrix r c z (.inr (some j)) (.inr none) = -(c * conj (z j)) :=
  (rfl)

/-- The `(0, 0)` entry of `rankOneSuRootMatrix c z` is zero. -/
@[simp]
theorem rankOneSuRootMatrix_inl_inl (c : ℝ) (z : r → ℂ) (u v : Unit) :
    rankOneSuRootMatrix r c z (.inl u) (.inl v) = 0 :=
  (rfl)

/-- The `(0, 0')` entry of `rankOneSuRootMatrix c z` is zero. -/
@[simp]
theorem rankOneSuRootMatrix_inl_inr_none (c : ℝ) (z : r → ℂ) (u : Unit) :
    rankOneSuRootMatrix r c z (.inl u) (.inr none) = 0 :=
  (rfl)

/-- The `(0', 0)` entry of `rankOneSuRootMatrix c z` is zero. -/
@[simp]
theorem rankOneSuRootMatrix_inr_none_inl (c : ℝ) (z : r → ℂ) (u : Unit) :
    rankOneSuRootMatrix r c z (.inr none) (.inl u) = 0 :=
  (rfl)

/-- The `(0', 0')` entry of `rankOneSuRootMatrix c z` is zero. -/
@[simp]
theorem rankOneSuRootMatrix_inr_none_inr_none (c : ℝ) (z : r → ℂ) :
    rankOneSuRootMatrix r c z (.inr none) (.inr none) = 0 :=
  (rfl)

/-- The `(i, j)` entries of `rankOneSuRootMatrix c z`, `i, j : r`, are zero. -/
@[simp]
theorem rankOneSuRootMatrix_inr_some_inr_some (c : ℝ) (z : r → ℂ) (i j : r) :
    rankOneSuRootMatrix r c z (.inr (some i)) (.inr (some j)) = 0 :=
  (rfl)

end

/-- `rankOneSuRootMatrix c z` lies in `𝔰𝔲(1, r + 1)`. -/
theorem rankOneSuRootMatrix_mem (c : ℝ) (z : r → ℂ) :
    rankOneSuRootMatrix r c z ∈ specialIndefiniteUnitaryLieAlgebra Unit (Option r) := by
  refine mem_specialIndefiniteUnitaryLieAlgebra_iff.mpr
    ⟨mem_indefiniteUnitaryLieAlgebra_iff_forall.mpr fun a b ↦ ?_, ?_⟩
  · rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;>
      simp [indefiniteDiagonal]
  · simp [trace, rankOneSuRootMatrix]

variable (r) in
/-- The real-linear map `z ↦ X` with `X_(0, j) = z_j`, `X_(0', j) = c z_j`, `X_(j, 0) = conj z_j`,
`X_(j, 0') = -c conj z_j`; for `c = ±1` its range is `𝔤_{cλ}`. -/
noncomputable def rankOneSuRootMap (c : ℝ) :
    (r → ℂ) →ₗ[ℝ] specialIndefiniteUnitaryLieAlgebra Unit (Option r) where
  toFun z := ⟨rankOneSuRootMatrix r c z, rankOneSuRootMatrix_mem c z⟩
  map_add' z w := Subtype.ext <| Matrix.ext fun a b ↦ by
    rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;>
      simp <;> ring
  map_smul' t z := Subtype.ext <| Matrix.ext fun a b ↦ by
    rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;>
      simp [Complex.real_smul] <;> ring

/-- The underlying matrix of `rankOneSuRootMap c z`. -/
@[simp]
theorem coe_rankOneSuRootMap (c : ℝ) (z : r → ℂ) :
    (rankOneSuRootMap r c z : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℂ) =
      rankOneSuRootMatrix r c z :=
  (rfl)

/-- `rankOneSuRootMap c` is injective: `z_j` is the `(0, j)` entry. -/
theorem rankOneSuRootMap_injective (c : ℝ) : Function.Injective (rankOneSuRootMap r c) := by
  intro z w h
  funext j
  simpa using
    congrFun (congrFun (congrArg Subtype.val h) (.inl ())) (.inr (some j))

/-- `[H, X] = cX` on the range of `rankOneSuRootMap c` when `c² = 1`. -/
theorem lie_rankOneSuRootMap {c : ℝ} (hc : c * c = 1) (z : r → ℂ) :
    ⁅rankOneSuElement r, rankOneSuRootMap r c z⁆ = c • rankOneSuRootMap r c z := by
  have hc' : (c : ℂ) * c = 1 := by exact_mod_cast hc
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  rw [coe_lie_rankOneSuElement_apply, SetLike.val_smul, Matrix.smul_apply, Complex.real_smul]
  rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;>
    simp [← mul_assoc, hc']

/-! ### The root spaces `𝔤_{±2λ}` -/

variable (r) in
/-- The matrix `i(E_(0, 0) - c E_(0, 0') + c E_(0', 0) - E_(0', 0'))`. -/
def rankOneSuDoubleRootMatrix (c : ℝ) : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℂ :=
  fun a b ↦ match a, b with
    | .inl _, .inl _ => Complex.I
    | .inl _, .inr none => -(c * Complex.I)
    | .inr none, .inl _ => c * Complex.I
    | .inr none, .inr none => -Complex.I
    | _, _ => 0

section

omit [Fintype r] [DecidableEq r]

/-- The `(0, 0)` entry of `rankOneSuDoubleRootMatrix c` is `i`. -/
@[simp]
theorem rankOneSuDoubleRootMatrix_inl_inl (c : ℝ) (u v : Unit) :
    rankOneSuDoubleRootMatrix r c (.inl u) (.inl v) = Complex.I :=
  (rfl)

/-- The `(0, 0')` entry of `rankOneSuDoubleRootMatrix c` is `-c i`. -/
@[simp]
theorem rankOneSuDoubleRootMatrix_inl_inr_none (c : ℝ) (u : Unit) :
    rankOneSuDoubleRootMatrix r c (.inl u) (.inr none) = -(c * Complex.I) :=
  (rfl)

/-- The `(0', 0)` entry of `rankOneSuDoubleRootMatrix c` is `c i`. -/
@[simp]
theorem rankOneSuDoubleRootMatrix_inr_none_inl (c : ℝ) (u : Unit) :
    rankOneSuDoubleRootMatrix r c (.inr none) (.inl u) = c * Complex.I :=
  (rfl)

/-- The `(0', 0')` entry of `rankOneSuDoubleRootMatrix c` is `-i`. -/
@[simp]
theorem rankOneSuDoubleRootMatrix_inr_none_inr_none (c : ℝ) :
    rankOneSuDoubleRootMatrix r c (.inr none) (.inr none) = -Complex.I :=
  (rfl)

/-- The entries of `rankOneSuDoubleRootMatrix c` in a row `j : r` are zero. -/
@[simp]
theorem rankOneSuDoubleRootMatrix_inr_some_left (c : ℝ) (j : r) (b : Unit ⊕ Option r) :
    rankOneSuDoubleRootMatrix r c (.inr (some j)) b = 0 := by
  rcases b with ⟨⟩ | (_ | _) <;> rfl

/-- The entries of `rankOneSuDoubleRootMatrix c` in a column `j : r` are zero. -/
@[simp]
theorem rankOneSuDoubleRootMatrix_inr_some_right (c : ℝ) (a : Unit ⊕ Option r) (j : r) :
    rankOneSuDoubleRootMatrix r c a (.inr (some j)) = 0 := by
  rcases a with ⟨⟩ | (_ | _) <;> rfl

end

variable (r) in
/-- The element `i(E_(0, 0) - c E_(0, 0') + c E_(0', 0) - E_(0', 0'))` of `𝔰𝔲(1, r + 1)`; for
`c = ±1` it spans `𝔤_{2cλ}`. -/
def rankOneSuDoubleRootVector (c : ℝ) : specialIndefiniteUnitaryLieAlgebra Unit (Option r) :=
  ⟨rankOneSuDoubleRootMatrix r c, by
    refine mem_specialIndefiniteUnitaryLieAlgebra_iff.mpr
      ⟨mem_indefiniteUnitaryLieAlgebra_iff_forall.mpr fun a b ↦ ?_, ?_⟩
    · rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;>
        simp [indefiniteDiagonal]
    · simp [trace, Fintype.sum_sum_type, rankOneSuDoubleRootMatrix]⟩

/-- The underlying matrix of `rankOneSuDoubleRootVector c`. -/
@[simp]
theorem coe_rankOneSuDoubleRootVector (c : ℝ) :
    (rankOneSuDoubleRootVector r c : Matrix (Unit ⊕ Option r) (Unit ⊕ Option r) ℂ) =
      rankOneSuDoubleRootMatrix r c :=
  (rfl)

/-- `rankOneSuDoubleRootVector c` is nonzero. -/
theorem rankOneSuDoubleRootVector_ne_zero (c : ℝ) : rankOneSuDoubleRootVector r c ≠ 0 := by
  intro h
  simpa using
    congrFun (congrFun (congrArg Subtype.val h) (.inl ())) (.inl ())

/-- `[H, X] = 2cX` for `X = rankOneSuDoubleRootVector c` when `c² = 1`. -/
theorem lie_rankOneSuDoubleRootVector {c : ℝ} (hc : c * c = 1) :
    ⁅rankOneSuElement r, rankOneSuDoubleRootVector r c⁆ =
      (2 * c) • rankOneSuDoubleRootVector r c := by
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  rw [coe_lie_rankOneSuElement_apply, SetLike.val_smul, Matrix.smul_apply, Complex.real_smul]
  rcases mul_self_eq_one_iff.mp hc with rfl | rfl <;>
    rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;>
    simp <;> ring

/-! ### Eigenvectors of `ad H` -/

/-- For `d ≠ 0`, an eigenvector of `ad H` with eigenvalue `d` has
`X_(0', 0') = -X_(0, 0)`, `X_(0', 0) = -X_(0, 0')`, `-2 X_(0, 0') = d X_(0, 0)`,
`-2 X_(0, 0) = d X_(0, 0')`, and `X_(i, j) = 0` for `i, j : r`. -/
private theorem block_of_lie_rankOneSuElement_eq_smul {d : ℝ} (hd : d ≠ 0)
    {X : specialIndefiniteUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSuElement r, X⁆ = d • X) :
    X.val (.inr none) (.inr none) = -X.val (.inl ()) (.inl ()) ∧
    X.val (.inr none) (.inl ()) = -X.val (.inl ()) (.inr none) ∧
    -2 * X.val (.inl ()) (.inr none) = d * X.val (.inl ()) (.inl ()) ∧
    -2 * X.val (.inl ()) (.inl ()) = d * X.val (.inl ()) (.inr none) ∧
    ∀ i j : r, X.val (.inr (some i)) (.inr (some j)) = 0 := by
  obtain ⟨-, -, h3, h4, h5, h6, h7⟩ := apply_of_lie_rankOneSuElement_eq_smul hX
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have s1 : X.val (.inr none) (.inr none) = -X.val (.inl ()) (.inl ()) := by
    have : (d : ℂ) * (X.val (.inl ()) (.inl ()) + X.val (.inr none) (.inr none)) = 0 := by
      linear_combination -h4 - h7
    linear_combination (mul_eq_zero.mp this).resolve_left hd'
  have s2 : X.val (.inr none) (.inl ()) = -X.val (.inl ()) (.inr none) := by
    have : (d : ℂ) * (X.val (.inl ()) (.inr none) + X.val (.inr none) (.inl ())) = 0 := by
      linear_combination -h5 - h6
    linear_combination (mul_eq_zero.mp this).resolve_left hd'
  refine ⟨s1, s2, by linear_combination h4 - s2, by linear_combination h5 - s1, fun i j ↦ ?_⟩
  exact (mul_eq_zero.mp (h3 i j)).resolve_left hd'

/-- **An eigenvector of `ad H` with eigenvalue `d ≠ 0`** is `rankOneSuRootMap d` of its row `0`
plus `Im X_(0, 0)` times `rankOneSuDoubleRootVector (d / 2)`. -/
theorem eq_rankOneSuRootMap_add_smul_of_lie_rankOneSuElement_eq_smul {d : ℝ} (hd : d ≠ 0)
    {X : specialIndefiniteUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSuElement r, X⁆ = d • X) :
    X = rankOneSuRootMap r d (fun j ↦ X.val (.inl ()) (.inr (some j))) +
      (X.val (.inl ()) (.inl ())).im •
        rankOneSuDoubleRootVector r (d / 2) := by
  obtain ⟨h1, -, -, -, -, -, -⟩ := apply_of_lie_rankOneSuElement_eq_smul hX
  obtain ⟨s1, s2, s3, -, s5⟩ := block_of_lie_rankOneSuElement_eq_smul hd hX
  obtain ⟨u1, -, -, u4, u5⟩ :=
    apply_of_mem_rankOneSu (mem_specialIndefiniteUnitaryLieAlgebra_iff.mp X.property).1
  have h00 : X.val (.inl ()) (.inl ()) =
      (((X.val (.inl ()) (.inl ())).im : ℝ) : ℂ) * Complex.I := by
    have hre := congrArg Complex.re u1
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    refine Complex.ext ?_ (by simp)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
    linarith
  set β := (X.val (.inl ()) (.inl ())).im
  have h01 : X.val (.inl ()) (.inr none) =
      -((d : ℂ) / 2) * X.val (.inl ()) (.inl ()) := by
    linear_combination (-1 / 2 : ℂ) * s3
  refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
  rw [AddMemClass.coe_add, Matrix.add_apply, SetLike.val_smul, Matrix.smul_apply,
    Complex.real_smul, coe_rankOneSuRootMap, coe_rankOneSuDoubleRootVector]
  rcases a with ⟨⟩ | (_ | i) <;> rcases b with ⟨⟩ | (_ | j)
  · simpa using h00
  · simp only [rankOneSuRootMatrix_inl_inr_none, rankOneSuDoubleRootMatrix_inl_inr_none,
      zero_add]
    rw [h01, h00]
    push_cast
    ring
  · simp
  · simp only [rankOneSuRootMatrix_inr_none_inl, rankOneSuDoubleRootMatrix_inr_none_inl,
      zero_add]
    rw [s2, h01, h00]
    push_cast
    ring
  · simp only [rankOneSuRootMatrix_inr_none_inr_none,
      rankOneSuDoubleRootMatrix_inr_none_inr_none, zero_add]
    rw [s1, h00]
    ring
  · simp [h1]
  · simp [u4]
  · simp [u5, h1]
  · simp [s5]

/-- An eigenvector of `ad H` with eigenvalue `d` has `(1 - d²) X_(0, j) = 0`. -/
private theorem row_eq_zero_of_lie_rankOneSuElement_eq_smul {d : ℝ}
    {X : specialIndefiniteUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSuElement r, X⁆ = d • X) (j : r) :
    (1 - (d : ℂ) * d) * X.val (.inl ()) (.inr (some j)) =
      0 := by
  obtain ⟨h1, h2, -, -, -, -, -⟩ := apply_of_lie_rankOneSuElement_eq_smul hX
  linear_combination h2 j + (d : ℂ) * h1 j

/-- An eigenvector of `ad H` with eigenvalue `d ≠ 0` has `(4 - d²) X_(0, 0) = 0`. -/
private theorem block_eq_zero_of_lie_rankOneSuElement_eq_smul {d : ℝ} (hd : d ≠ 0)
    {X : specialIndefiniteUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSuElement r, X⁆ = d • X) :
    (4 - (d : ℂ) * d) * X.val (.inl ()) (.inl ()) = 0 := by
  obtain ⟨-, -, s3, s4, -⟩ := block_of_lie_rankOneSuElement_eq_smul hd hX
  linear_combination (-2 : ℂ) * s4 + (d : ℂ) * s3

/-- **An eigenvector of `ad H` with eigenvalue `d = ±1`** is `rankOneSuRootMap d` of its row `0`. -/
theorem eq_rankOneSuRootMap_of_lie_rankOneSuElement_eq_smul {d : ℝ} (hd : d * d = 1)
    {X : specialIndefiniteUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSuElement r, X⁆ = d • X) :
    X = rankOneSuRootMap r d
      (fun j ↦ X.val (.inl ()) (.inr (some j))) := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have h := block_eq_zero_of_lie_rankOneSuElement_eq_smul hd0 hX
  have hd' : (d : ℂ) * d = 1 := by exact_mod_cast hd
  rw [hd'] at h
  have h00 : X.val (.inl ()) (.inl ()) = 0 := by
    linear_combination (1 / 3 : ℂ) * h
  conv_lhs => rw [eq_rankOneSuRootMap_add_smul_of_lie_rankOneSuElement_eq_smul hd0 hX, h00]
  simp

/-- **An eigenvector of `ad H` with eigenvalue `d = ±2`** is `Im X_(0, 0)` times
`rankOneSuDoubleRootVector (d / 2)`. -/
theorem eq_smul_rankOneSuDoubleRootVector_of_lie_rankOneSuElement_eq_smul {d : ℝ}
    (hd : d * d = 4)
    {X : specialIndefiniteUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSuElement r, X⁆ = d • X) :
    X = (X.val (.inl ()) (.inl ())).im •
      rankOneSuDoubleRootVector r (d / 2) := by
  have hd0 : d ≠ 0 := by rintro rfl; norm_num at hd
  have hd' : (d : ℂ) * d = 4 := by exact_mod_cast hd
  have hrow :
      (fun j ↦ X.val (.inl ()) (.inr (some j))) = 0 := by
    funext j
    rw [Pi.zero_apply]
    have h := row_eq_zero_of_lie_rankOneSuElement_eq_smul hX j
    rw [hd'] at h
    linear_combination (-1 / 3 : ℂ) * h
  conv_lhs =>
    rw [eq_rankOneSuRootMap_add_smul_of_lie_rankOneSuElement_eq_smul hd0 hX, hrow, map_zero,
      zero_add]

/-- An eigenvector of `ad H` with eigenvalue `d ≠ 0, ±1, ±2` is zero. -/
theorem eq_zero_of_lie_rankOneSuElement_eq_smul {d : ℝ} (hd : d ≠ 0) (hd1 : d * d ≠ 1)
    (hd4 : d * d ≠ 4)
    {X : specialIndefiniteUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSuElement r, X⁆ = d • X) : X = 0 := by
  have hd1' : (1 - (d : ℂ) * d) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hd1.symm
  have hd4' : (4 - (d : ℂ) * d) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hd4.symm
  have hrow :
      (fun j ↦ X.val (.inl ()) (.inr (some j))) = 0 := by
    funext j
    rw [Pi.zero_apply]
    exact (mul_eq_zero.mp (row_eq_zero_of_lie_rankOneSuElement_eq_smul hX j)).resolve_left hd1'
  have h00 : X.val (.inl ()) (.inl ()) = 0 :=
    (mul_eq_zero.mp (block_eq_zero_of_lie_rankOneSuElement_eq_smul hd hX)).resolve_left hd4'
  rw [eq_rankOneSuRootMap_add_smul_of_lie_rankOneSuElement_eq_smul hd hX, hrow, h00]
  simp

/-! ### Restricted roots and multiplicities -/

/-- **`𝔤_μ` for `μ(H) = ±1`** is the range of `rankOneSuRootMap (μ(H))`. -/
theorem restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_one {μ : Dual ℝ (rankOneSuCartan r)}
    (hμ : μ rankOneSuCartanElement * μ rankOneSuCartanElement = 1) :
    (rankOneSuCartan r).restrictedRootSpace μ =
      LinearMap.range (rankOneSuRootMap r (μ rankOneSuCartanElement)) := by
  refine le_antisymm (fun X hX ↦ ?_) ?_
  · rw [mem_restrictedRootSpace_rankOneSuCartan_iff] at hX
    exact ⟨_, (eq_rankOneSuRootMap_of_lie_rankOneSuElement_eq_smul hμ hX).symm⟩
  · rintro _ ⟨z, rfl⟩
    exact mem_restrictedRootSpace_rankOneSuCartan_iff.mpr (lie_rankOneSuRootMap hμ z)

/-- **`m_{±λ} = 2(n - 1)`** for `n = r + 1`. -/
theorem finrank_restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_one
    {μ : Dual ℝ (rankOneSuCartan r)}
    (hμ : μ rankOneSuCartanElement * μ rankOneSuCartanElement = 1) :
    finrank ℝ ((rankOneSuCartan r).restrictedRootSpace μ) = 2 * Fintype.card r := by
  rw [restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_one hμ,
    LinearMap.finrank_range_of_inj (rankOneSuRootMap_injective _), Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

/-- **`𝔤_μ` for `μ(H) = ±2`** is the line through `rankOneSuDoubleRootVector (μ(H) / 2)`. -/
theorem restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_four
    {μ : Dual ℝ (rankOneSuCartan r)}
    (hμ : μ rankOneSuCartanElement * μ rankOneSuCartanElement = 4) :
    (rankOneSuCartan r).restrictedRootSpace μ =
      ℝ ∙ rankOneSuDoubleRootVector r (μ rankOneSuCartanElement / 2) := by
  refine le_antisymm (fun X hX ↦ ?_) ((span_singleton_le_iff_mem _ _).mpr ?_)
  · rw [mem_restrictedRootSpace_rankOneSuCartan_iff] at hX
    rw [eq_smul_rankOneSuDoubleRootVector_of_lie_rankOneSuElement_eq_smul hμ hX]
    exact smul_mem _ _ (mem_span_singleton_self _)
  · refine mem_restrictedRootSpace_rankOneSuCartan_iff.mpr ?_
    have hc : μ rankOneSuCartanElement / 2 * (μ rankOneSuCartanElement / 2) = 1 := by
      linarith
    rw [lie_rankOneSuDoubleRootVector hc]
    congr 1
    ring

/-- **`m_{±2λ} = 1`**. -/
theorem finrank_restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_four
    {μ : Dual ℝ (rankOneSuCartan r)}
    (hμ : μ rankOneSuCartanElement * μ rankOneSuCartanElement = 4) :
    finrank ℝ ((rankOneSuCartan r).restrictedRootSpace μ) = 1 := by
  rw [restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_four hμ,
    finrank_span_singleton (rankOneSuDoubleRootVector_ne_zero _)]

/-- `μ` is a restricted root exactly when `μ(H) ∈ {±1, ±2}`, for nonempty `r`. -/
theorem mem_restrictedRoots_rankOneSuCartan_iff [Nonempty r] {μ : Dual ℝ (rankOneSuCartan r)} :
    μ ∈ (rankOneSuCartan r).restrictedRoots ↔
      μ rankOneSuCartanElement * μ rankOneSuCartanElement = 1 ∨
        μ rankOneSuCartanElement * μ rankOneSuCartanElement = 4 := by
  rw [mem_restrictedRoots]
  have hμ0 : μ = 0 ↔ μ rankOneSuCartanElement = 0 := by
    simpa using eq_smul_rankOneSuRestrictedRoot_iff μ 0
  refine ⟨fun ⟨hμ, h⟩ ↦ ?_, fun h ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩⟩
  · obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff _).mp h
    by_contra hc
    push Not at hc
    exact hX0 (eq_zero_of_lie_rankOneSuElement_eq_smul (mt hμ0.mpr hμ) hc.1 hc.2
      (mem_restrictedRootSpace_rankOneSuCartan_iff.mp hX))
  · rw [hμ0.mp h0] at h
    norm_num at h
  · rcases h with h | h
    · rw [restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_one h,
        LinearMap.range_eq_bot] at h0
      have h1 := LinearMap.congr_fun h0 (fun _ ↦ (1 : ℂ))
      rw [LinearMap.zero_apply, ← map_zero (rankOneSuRootMap r _)] at h1
      simpa using congrFun (rankOneSuRootMap_injective _ h1) (Classical.arbitrary r)
    · rw [restrictedRootSpace_rankOneSuCartan_of_mul_self_eq_four h, span_singleton_eq_bot] at h0
      exact rankOneSuDoubleRootVector_ne_zero _ h0

/-- **`Σ = {±λ, ±2λ}`** for `𝔰𝔲(1, n)`, `n ≥ 2`. -/
theorem restrictedRoots_rankOneSuCartan [Nonempty r] :
    (rankOneSuCartan r).restrictedRoots =
      {rankOneSuRestrictedRoot r, -rankOneSuRestrictedRoot r, (2 : ℝ) • rankOneSuRestrictedRoot r,
        -((2 : ℝ) • rankOneSuRestrictedRoot r)} := by
  ext μ
  rw [mem_restrictedRoots_rankOneSuCartan_iff, mul_self_eq_one_iff,
    show (4 : ℝ) = 2 * 2 by norm_num, mul_self_eq_mul_self_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← eq_smul_rankOneSuRestrictedRoot_iff μ]
  rw [one_smul, neg_one_smul ℝ (rankOneSuRestrictedRoot r),
    neg_smul (2 : ℝ) (rankOneSuRestrictedRoot r)]
  tauto

/-! ### `𝔞` is maximal abelian in `𝔭` -/

/-- `𝔞 ⊆ 𝔭`: `H` is Hermitian. -/
theorem rankOneSuCartan_le_cartanP :
    rankOneSuCartan r ≤
      ((specialIndefiniteUnitaryLieAlgebra Unit (Option r)).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_specialIndefiniteUnitaryLieAlgebra).cartanP := by
  refine (span_singleton_le_iff_mem _ _).mpr ?_
  rw [LieSubalgebra.mem_cartanP_restrictNegConjTranspose_iff]
  simp [conjTranspose_single, add_comm]

/-- **`𝔞 = ℝH` is a maximal abelian subspace of `𝔭`.** -/
theorem isMaximalAbelianInP_rankOneSuCartan :
    ((specialIndefiniteUnitaryLieAlgebra Unit (Option r)).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_specialIndefiniteUnitaryLieAlgebra).IsMaximalAbelianInP
      (rankOneSuCartan r) := by
  refine LieEquiv.isMaximalAbelianInP_of_ker_ad_inf_cartanP_le rankOneSuCartan_le_cartanP
    (fun x hx y hy ↦ ?_) (mem_span_singleton_self (rankOneSuElement r)) fun X ⟨hX, hXp⟩ ↦ ?_
  · obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := mem_span_singleton.mp hy
    simp
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, LieAlgebra.ad_apply] at hX
    rw [SetLike.mem_coe, LieSubalgebra.mem_cartanP_restrictNegConjTranspose_iff] at hXp
    obtain ⟨h1, h2, -, h4, -, -, -⟩ :=
      apply_of_lie_rankOneSuElement_eq_smul (d := 0) (hX.trans (zero_smul ℝ X).symm)
    simp only [Complex.ofReal_zero, zero_mul, sub_eq_zero] at h1 h2 h4
    have hu := mem_indefiniteUnitaryLieAlgebra_iff_forall.mp
      (mem_specialIndefiniteUnitaryLieAlgebra_iff.mp X.property).1
    have herm (a b : Unit ⊕ Option r) :
        star (X.val b a) = X.val a b := by
      simpa using congrFun (congrFun hXp a) b
    -- an entry of `X` in a diagonal block vanishes: `X` is Hermitian and anticommutes with `J`
    have hzero (a b : Unit ⊕ Option r)
        (hab : indefiniteDiagonal Unit (Option r) ℂ a a = indefiniteDiagonal Unit (Option r) ℂ b b)
        (hb : indefiniteDiagonal Unit (Option r) ℂ b b ≠ 0) : X.val a b = 0 := by
      have h := hu a b
      rw [herm, hab] at h
      have : (2 * indefiniteDiagonal Unit (Option r) ℂ b b) * X.val a b = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hb)
    have hreal : (((X.val (.inl ()) (.inr none)).re : ℝ) : ℂ) = X.val (.inl ()) (.inr none) := by
      have := herm (.inl ()) (.inr none)
      rw [h4] at this
      exact Complex.conj_eq_iff_re.mp this
    refine mem_span_singleton.mpr
      ⟨(X.val (.inl ()) (.inr none)).re, ?_⟩
    refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
    rw [SetLike.val_smul, Matrix.smul_apply, Complex.real_smul, coe_rankOneSuElement]
    rcases a with ⟨⟩ | (_ | i) <;> rcases b with ⟨⟩ | (_ | j)
    · simp [hzero (.inl ()) (.inl ()) rfl (by simp [indefiniteDiagonal])]
    · simp [hreal]
    · simp [h2]
    · simp [hreal, h4]
    · simp [hzero (.inr none) (.inr none) rfl (by simp [indefiniteDiagonal])]
    · simp [h1]
    · rw [← herm (.inr (some i)) (.inl ()), h2]
      simp
    · rw [← herm (.inr (some i)) (.inr none), h1]
      simp
    · simp [hzero (.inr (some i)) (.inr (some j)) (by simp [indefiniteDiagonal])
        (by simp [indefiniteDiagonal])]

end TauCeti
