/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Matrix
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.Algebra.Lie.Symplectic.QuaternionicUnitary.Cartan
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Algebra.Lie.Symplectic.Basic
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Dual.Basic

/-!
# Restricted roots of `𝔰𝔭(1, n)`

An element `X` of `𝔰𝔭(p, q)` (`TauCeti.quaternionicUnitaryLieAlgebra p q`), a complex matrix
`[[A, B], [C, D]]` indexed by two copies of `p ⊕ q`, has symmetric blocks `B` and `C`, `D = -Aᵀ`,
and `conj X_(α, β) k_α = -k_β X_(β, α)` for the diagonal `k` of the Gram matrix
(`TauCeti.mem_quaternionicUnitaryLieAlgebra_iff_forall`).

On `𝔰𝔭(1, r + 1) = TauCeti.quaternionicUnitaryLieAlgebra Unit (Option r)`, with the Cartan
involution `θ X = -Xᴴ`, write `0` for the index of `Unit` and `0' = none` for the first index of
`Option r`, in either copy. Let `𝔞 = ℝH` for `H = diag(H₀, -H₀)`, `H₀ = E_(0, 0') + E_(0', 0)`
(`TauCeti.rankOneSpCartan`). It is maximal abelian in `𝔭`
(`TauCeti.isMaximalAbelianInP_rankOneSpCartan`).

Let `λ` be the functional on `𝔞` with `λ(H) = 1` (`TauCeti.rankOneSpRestrictedRoot`). Reading
`[H, X] = dX` entrywise, for `d ≠ 0` an eigenvector is determined by four pieces of its first row:
the entries `z_j` and `w_j` in the columns `j : r` of the two copies, which force `d² = 1` unless
they vanish, and the imaginary part `t` of `X_(0, 0)` and the entry `v` in the column `0` of the
second copy, which force `d² = 4` unless they vanish. So:

* for `d = ±1`, `𝔤_{dλ}` is the image of the real-linear injection
  `TauCeti.rankOneSpRootMap d : (r → ℂ) × (r → ℂ) → 𝔰𝔭(1, r + 1)`, so **`m_{±λ} = 4(n - 1)`** for
  `n = r + 1`;
* for `d = ±2`, `𝔤_{dλ}` is the image of the real-linear injection
  `TauCeti.rankOneSpDoubleRootMap (d / 2) : ℝ × ℂ → 𝔰𝔭(1, r + 1)`, so **`m_{±2λ} = 3`**;
* **`Σ = {±λ, ±2λ}`** for nonempty `r` (`TauCeti.restrictedRoots_rankOneSpCartan`).

These are the multiplicities of the restricted root system of type `BC₁` of `𝔰𝔭(n, 1)`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Birkhäuser (2002), Chapter VI
  (restricted roots).
-/

public section

open LieAlgebra LieAlgebra.Orthogonal LieAlgebra.Symplectic Matrix Module Submodule
  ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

section RankOne

variable {r : Type*} [Fintype r] [DecidableEq r]

variable (r) in
/-- `H = E_(0, 0') + E_(0', 0) - E_(n + 0, n + 0') - E_(n + 0', n + 0)` in `𝔰𝔭(1, r + 1)`, the
matrix `diag(H₀, -H₀)` for `H₀ = E_(0, 0') + E_(0', 0)`. -/
noncomputable def rankOneSpElement : quaternionicUnitaryLieAlgebra Unit (Option r) :=
  ⟨single (.inl (.inl ())) (.inl (.inr none)) 1 + single (.inl (.inr none)) (.inl (.inl ())) 1 -
      single (.inr (.inl ())) (.inr (.inr none)) 1 - single (.inr (.inr none)) (.inr (.inl ())) 1,
    by
      refine mem_quaternionicUnitaryLieAlgebra_iff_forall.mpr
        ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun α β ↦ ?_⟩
      · rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;> simp
      · rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;> simp
      · rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;> simp
      · rcases α with (⟨⟩ | (_ | a)) | (⟨⟩ | (_ | a)) <;>
          rcases β with (⟨⟩ | (_ | b)) | (⟨⟩ | (_ | b)) <;> simp⟩

/-- `rankOneSpElement` is `diag(H₀, -H₀)`. -/
@[simp]
theorem coe_rankOneSpElement :
    (rankOneSpElement r :
        Matrix ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ℂ) =
      single (.inl (.inl ())) (.inl (.inr none)) 1 + single (.inl (.inr none)) (.inl (.inl ())) 1 -
        single (.inr (.inl ())) (.inr (.inr none)) 1 -
        single (.inr (.inr none)) (.inr (.inl ())) 1 :=
  (rfl)

/-- The entries of `[H, X]`. -/
theorem coe_lie_rankOneSpElement_apply (X : quaternionicUnitaryLieAlgebra Unit (Option r))
    (α β : (Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) :
    ((⁅rankOneSpElement r, X⁆ : quaternionicUnitaryLieAlgebra Unit (Option r)) :
        Matrix ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ℂ)
        α β =
      (if α = .inl (.inl ()) then X.val (.inl (.inr none)) β else 0) +
        (if α = .inl (.inr none) then X.val (.inl (.inl ())) β else 0) -
        (if α = .inr (.inl ()) then X.val (.inr (.inr none)) β else 0) -
        (if α = .inr (.inr none) then X.val (.inr (.inl ())) β else 0) -
        ((if β = .inl (.inr none) then X.val α (.inl (.inl ())) else 0) +
          (if β = .inl (.inl ()) then X.val α (.inl (.inr none)) else 0) -
          (if β = .inr (.inr none) then X.val α (.inr (.inl ())) else 0) -
          (if β = .inr (.inl ()) then X.val α (.inr (.inr none)) else 0)) := by
  simp [Ring.lie_def, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    single_mul_apply, mul_single_apply]

/-- `H ≠ 0`. -/
theorem rankOneSpElement_ne_zero : rankOneSpElement r ≠ 0 := fun h ↦ by
  simpa using congrFun (congrFun (congrArg Subtype.val h) (.inl (.inl ()))) (.inl (.inr none))

variable (r) in
/-- `𝔞 = ℝH` in `𝔰𝔭(1, r + 1)`. -/
noncomputable def rankOneSpCartan :
    Submodule ℝ (quaternionicUnitaryLieAlgebra Unit (Option r)) :=
  ℝ ∙ rankOneSpElement r

/-- `𝔞` is the line through `H`. -/
theorem rankOneSpCartan_eq_span : rankOneSpCartan r = ℝ ∙ rankOneSpElement r :=
  (rfl)

/-- `H` as an element of `𝔞`. -/
noncomputable def rankOneSpCartanElement : rankOneSpCartan r :=
  ⟨rankOneSpElement r, mem_span_singleton_self _⟩

/-- `rankOneSpCartanElement` is `H`. -/
@[simp]
theorem coe_rankOneSpCartanElement :
    (rankOneSpCartanElement : rankOneSpCartan r) = rankOneSpElement r :=
  (rfl)

variable (r) in
/-- The functional `λ` on `𝔞 = ℝH` with `λ(H) = 1`, the coordinate along `H`; it is a restricted
root when `r` is nonempty. -/
noncomputable def rankOneSpRestrictedRoot : Dual ℝ (rankOneSpCartan r) :=
  (LinearEquiv.coord ℝ _ (rankOneSpElement r) rankOneSpElement_ne_zero).toLinearMap

/-- `λ(H) = 1`. -/
@[simp]
theorem rankOneSpRestrictedRoot_rankOneSpCartanElement :
    rankOneSpRestrictedRoot r rankOneSpCartanElement = 1 :=
  LinearEquiv.coord_self _ _ _ _

/-- Every element of `𝔞` is `λ(x) H`. -/
theorem eq_rankOneSpRestrictedRoot_smul (x : rankOneSpCartan r) :
    x = rankOneSpRestrictedRoot r x • rankOneSpCartanElement :=
  Subtype.ext (LinearEquiv.coord_apply_smul _ _ _ rankOneSpElement_ne_zero x).symm

/-- A functional on `𝔞` is `c λ` exactly when `μ(H) = c`. -/
theorem eq_smul_rankOneSpRestrictedRoot_iff (μ : Dual ℝ (rankOneSpCartan r)) (c : ℝ) :
    μ = c • rankOneSpRestrictedRoot r ↔ μ rankOneSpCartanElement = c :=
  Dual.eq_smul_coord_iff rankOneSpElement_ne_zero μ c

/-- Membership in `𝔤_μ` is the single eigenvector equation `[H, X] = μ(H) X`. -/
theorem mem_restrictedRootSpace_rankOneSpCartan_iff {μ : Dual ℝ (rankOneSpCartan r)}
    {X : quaternionicUnitaryLieAlgebra Unit (Option r)} :
    X ∈ (rankOneSpCartan r).restrictedRootSpace μ ↔
      ⁅rankOneSpElement r, X⁆ = μ rankOneSpCartanElement • X :=
  mem_restrictedRootSpace_span_singleton_iff

/-! ### The root spaces `𝔤_{±λ}` -/

variable (r) in
/-- The matrix of `𝔰𝔭(1, r + 1)` with first row `(z, w)` on the columns `j : r` of the two copies,
second row `c (z, w)`, and the entries forced by `𝔰𝔭(1, r + 1)`; for `c = ±1` these span
`𝔤_{cλ}`. -/
def rankOneSpRootMatrix (c : ℝ) (z w : r → ℂ) :
    Matrix ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ℂ :=
  fun α β ↦ match α, β with
    | .inl (.inl _), .inl (.inr (some j)) => z j
    | .inl (.inr none), .inl (.inr (some j)) => c * z j
    | .inl (.inr (some j)), .inl (.inl _) => conj (z j)
    | .inl (.inr (some j)), .inl (.inr none) => -(c * conj (z j))
    | .inr (.inr (some j)), .inr (.inl _) => -z j
    | .inr (.inr (some j)), .inr (.inr none) => -(c * z j)
    | .inr (.inl _), .inr (.inr (some j)) => -conj (z j)
    | .inr (.inr none), .inr (.inr (some j)) => c * conj (z j)
    | .inl (.inl _), .inr (.inr (some j)) => w j
    | .inl (.inr none), .inr (.inr (some j)) => c * w j
    | .inl (.inr (some j)), .inr (.inl _) => w j
    | .inl (.inr (some j)), .inr (.inr none) => c * w j
    | .inr (.inr (some j)), .inl (.inl _) => conj (w j)
    | .inr (.inr (some j)), .inl (.inr none) => -(c * conj (w j))
    | .inr (.inl _), .inl (.inr (some j)) => conj (w j)
    | .inr (.inr none), .inl (.inr (some j)) => -(c * conj (w j))
    | _, _ => 0

section

omit [Fintype r] [DecidableEq r]

/-- The `(0, j)` entry of `rankOneSpRootMatrix c z w` is `z_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inl_inl_inl_inr_some (c : ℝ) (z w : r → ℂ) (j : r) (u : Unit) :
    rankOneSpRootMatrix r c z w (.inl (.inl u)) (.inl (.inr (some j))) = z j :=
  (rfl)

/-- The `(0', j)` entry of `rankOneSpRootMatrix c z w` is `c z_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inl_inr_none_inl_inr_some (c : ℝ) (z w : r → ℂ) (j : r) :
    rankOneSpRootMatrix r c z w (.inl (.inr none)) (.inl (.inr (some j))) = c * z j :=
  (rfl)

/-- The `(j, 0)` entry of `rankOneSpRootMatrix c z w` is `conj z_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inl_inr_some_inl_inl (c : ℝ) (z w : r → ℂ) (j : r) (u : Unit) :
    rankOneSpRootMatrix r c z w (.inl (.inr (some j))) (.inl (.inl u)) = conj (z j) :=
  (rfl)

/-- The `(j, 0')` entry of `rankOneSpRootMatrix c z w` is `-c conj z_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inl_inr_some_inl_inr_none (c : ℝ) (z w : r → ℂ) (j : r) :
    rankOneSpRootMatrix r c z w (.inl (.inr (some j))) (.inl (.inr none)) = -(c * conj (z j)) :=
  (rfl)

/-- The `(n + j, n + 0)` entry of `rankOneSpRootMatrix c z w` is `-z_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inr_inr_some_inr_inl (c : ℝ) (z w : r → ℂ) (j : r) (u : Unit) :
    rankOneSpRootMatrix r c z w (.inr (.inr (some j))) (.inr (.inl u)) = -z j :=
  (rfl)

/-- The `(n + j, n + 0')` entry of `rankOneSpRootMatrix c z w` is `-c z_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inr_inr_some_inr_inr_none (c : ℝ) (z w : r → ℂ) (j : r) :
    rankOneSpRootMatrix r c z w (.inr (.inr (some j))) (.inr (.inr none)) = -(c * z j) :=
  (rfl)

/-- The `(n + 0, n + j)` entry of `rankOneSpRootMatrix c z w` is `-conj z_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inr_inl_inr_inr_some (c : ℝ) (z w : r → ℂ) (j : r) (u : Unit) :
    rankOneSpRootMatrix r c z w (.inr (.inl u)) (.inr (.inr (some j))) = -conj (z j) :=
  (rfl)

/-- The `(n + 0', n + j)` entry of `rankOneSpRootMatrix c z w` is `c conj z_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inr_inr_none_inr_inr_some (c : ℝ) (z w : r → ℂ) (j : r) :
    rankOneSpRootMatrix r c z w (.inr (.inr none)) (.inr (.inr (some j))) = c * conj (z j) :=
  (rfl)

/-- The `(0, n + j)` entry of `rankOneSpRootMatrix c z w` is `w_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inl_inl_inr_inr_some (c : ℝ) (z w : r → ℂ) (j : r) (u : Unit) :
    rankOneSpRootMatrix r c z w (.inl (.inl u)) (.inr (.inr (some j))) = w j :=
  (rfl)

/-- The `(0', n + j)` entry of `rankOneSpRootMatrix c z w` is `c w_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inl_inr_none_inr_inr_some (c : ℝ) (z w : r → ℂ) (j : r) :
    rankOneSpRootMatrix r c z w (.inl (.inr none)) (.inr (.inr (some j))) = c * w j :=
  (rfl)

/-- The `(j, n + 0)` entry of `rankOneSpRootMatrix c z w` is `w_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inl_inr_some_inr_inl (c : ℝ) (z w : r → ℂ) (j : r) (u : Unit) :
    rankOneSpRootMatrix r c z w (.inl (.inr (some j))) (.inr (.inl u)) = w j :=
  (rfl)

/-- The `(j, n + 0')` entry of `rankOneSpRootMatrix c z w` is `c w_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inl_inr_some_inr_inr_none (c : ℝ) (z w : r → ℂ) (j : r) :
    rankOneSpRootMatrix r c z w (.inl (.inr (some j))) (.inr (.inr none)) = c * w j :=
  (rfl)

/-- The `(n + j, 0)` entry of `rankOneSpRootMatrix c z w` is `conj w_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inr_inr_some_inl_inl (c : ℝ) (z w : r → ℂ) (j : r) (u : Unit) :
    rankOneSpRootMatrix r c z w (.inr (.inr (some j))) (.inl (.inl u)) = conj (w j) :=
  (rfl)

/-- The `(n + j, 0')` entry of `rankOneSpRootMatrix c z w` is `-c conj w_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inr_inr_some_inl_inr_none (c : ℝ) (z w : r → ℂ) (j : r) :
    rankOneSpRootMatrix r c z w (.inr (.inr (some j))) (.inl (.inr none)) = -(c * conj (w j)) :=
  (rfl)

/-- The `(n + 0, j)` entry of `rankOneSpRootMatrix c z w` is `conj w_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inr_inl_inl_inr_some (c : ℝ) (z w : r → ℂ) (j : r) (u : Unit) :
    rankOneSpRootMatrix r c z w (.inr (.inl u)) (.inl (.inr (some j))) = conj (w j) :=
  (rfl)

/-- The `(n + 0', j)` entry of `rankOneSpRootMatrix c z w` is `-c conj w_j`. -/
@[simp]
theorem rankOneSpRootMatrix_inr_inr_none_inl_inr_some (c : ℝ) (z w : r → ℂ) (j : r) :
    rankOneSpRootMatrix r c z w (.inr (.inr none)) (.inl (.inr (some j))) = -(c * conj (w j)) :=
  (rfl)

/-- The entries of `rankOneSpRootMatrix c z w` between two indices of `0, 0', n + 0, n + 0'`, or
between two indices of `j, n + j` (`j : r`), are zero. -/
theorem rankOneSpRootMatrix_eq_zero (c : ℝ) (z w : r → ℂ)
    {α β : (Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)}
    (h : (∃ i, α = .inl (.inr (some i)) ∨ α = .inr (.inr (some i))) ↔
      ∃ j, β = .inl (.inr (some j)) ∨ β = .inr (.inr (some j))) :
    rankOneSpRootMatrix r c z w α β = 0 := by
  rcases α with (⟨⟩ | (_ | _)) | (⟨⟩ | (_ | _)) <;>
    rcases β with (⟨⟩ | (_ | _)) | (⟨⟩ | (_ | _)) <;> simp_all [rankOneSpRootMatrix]

end

/-- `rankOneSpRootMatrix c z w` lies in `𝔰𝔭(1, r + 1)`. -/
theorem rankOneSpRootMatrix_mem (c : ℝ) (z w : r → ℂ) :
    rankOneSpRootMatrix r c z w ∈ quaternionicUnitaryLieAlgebra Unit (Option r) := by
  refine mem_quaternionicUnitaryLieAlgebra_iff_forall.mpr
    ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun α β ↦ ?_⟩
  · rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;> simp [rankOneSpRootMatrix]
  · rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;> simp [rankOneSpRootMatrix]
  · rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;> simp [rankOneSpRootMatrix]
  · rcases α with (⟨⟩ | (_ | a)) | (⟨⟩ | (_ | a)) <;>
      rcases β with (⟨⟩ | (_ | b)) | (⟨⟩ | (_ | b)) <;> simp [rankOneSpRootMatrix]

variable (r) in
/-- The real-linear map `(z, w) ↦ rankOneSpRootMatrix c z w`; for `c = ±1` its range is
`𝔤_{cλ}`. -/
noncomputable def rankOneSpRootMap (c : ℝ) :
    (r → ℂ) × (r → ℂ) →ₗ[ℝ] quaternionicUnitaryLieAlgebra Unit (Option r) where
  toFun x := ⟨rankOneSpRootMatrix r c x.1 x.2, rankOneSpRootMatrix_mem c x.1 x.2⟩
  map_add' x y := Subtype.ext <| Matrix.ext fun α β ↦ by
    rcases α with (⟨⟩ | (_ | a)) | (⟨⟩ | (_ | a)) <;>
      rcases β with (⟨⟩ | (_ | b)) | (⟨⟩ | (_ | b)) <;> simp [rankOneSpRootMatrix] <;> ring
  map_smul' t x := Subtype.ext <| Matrix.ext fun α β ↦ by
    rcases α with (⟨⟩ | (_ | a)) | (⟨⟩ | (_ | a)) <;>
      rcases β with (⟨⟩ | (_ | b)) | (⟨⟩ | (_ | b)) <;>
      simp [rankOneSpRootMatrix, Complex.real_smul] <;> ring

/-- The underlying matrix of `rankOneSpRootMap c x`. -/
@[simp]
theorem coe_rankOneSpRootMap (c : ℝ) (x : (r → ℂ) × (r → ℂ)) :
    (rankOneSpRootMap r c x :
        Matrix ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ℂ) =
      rankOneSpRootMatrix r c x.1 x.2 :=
  (rfl)

/-- `rankOneSpRootMap c` is injective: `z_j` and `w_j` are entries of the first row. -/
theorem rankOneSpRootMap_injective (c : ℝ) : Function.Injective (rankOneSpRootMap r c) := by
  intro x y h
  have h' := congrArg Subtype.val h
  simp only [coe_rankOneSpRootMap] at h'
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · simpa [rankOneSpRootMatrix] using congrFun (congrFun h' (.inl (.inl ()))) (.inl (.inr (some j)))
  · simpa [rankOneSpRootMatrix] using congrFun (congrFun h' (.inl (.inl ()))) (.inr (.inr (some j)))

/-- `[H, X] = cX` on the range of `rankOneSpRootMap c` when `c² = 1`. -/
theorem lie_rankOneSpRootMap {c : ℝ} (hc : c * c = 1) (x : (r → ℂ) × (r → ℂ)) :
    ⁅rankOneSpElement r, rankOneSpRootMap r c x⁆ = c • rankOneSpRootMap r c x := by
  have hc' : (c : ℂ) * c = 1 := by exact_mod_cast hc
  refine Subtype.ext (Matrix.ext fun α β ↦ ?_)
  rw [coe_lie_rankOneSpElement_apply, SetLike.val_smul, Matrix.smul_apply, Complex.real_smul]
  rcases α with (⟨⟩ | (_ | a)) | (⟨⟩ | (_ | a)) <;>
    rcases β with (⟨⟩ | (_ | b)) | (⟨⟩ | (_ | b)) <;>
    simp [rankOneSpRootMatrix, ← mul_assoc, hc']

/-! ### The root spaces `𝔤_{±2λ}` -/

variable (r) in
/-- The matrix of `𝔰𝔭(1, r + 1)` supported on the indices `0, 0'` of the two copies, with blocks
`A = it [[1, -c], [c, -1]]`, `B = v [[1, c], [c, 1]]`, `C = conj v [[-1, c], [c, -1]]` and
`D = -Aᵀ`; for `c = ±1` these span `𝔤_{2cλ}`. -/
def rankOneSpDoubleRootMatrix (c t : ℝ) (v : ℂ) :
    Matrix ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ℂ :=
  fun α β ↦ match α, β with
    | .inl (.inl _), .inl (.inl _) => t * Complex.I
    | .inl (.inl _), .inl (.inr none) => -(c * (t * Complex.I))
    | .inl (.inr none), .inl (.inl _) => c * (t * Complex.I)
    | .inl (.inr none), .inl (.inr none) => -(t * Complex.I)
    | .inr (.inl _), .inr (.inl _) => -(t * Complex.I)
    | .inr (.inl _), .inr (.inr none) => -(c * (t * Complex.I))
    | .inr (.inr none), .inr (.inl _) => c * (t * Complex.I)
    | .inr (.inr none), .inr (.inr none) => t * Complex.I
    | .inl (.inl _), .inr (.inl _) => v
    | .inl (.inl _), .inr (.inr none) => c * v
    | .inl (.inr none), .inr (.inl _) => c * v
    | .inl (.inr none), .inr (.inr none) => v
    | .inr (.inl _), .inl (.inl _) => -conj v
    | .inr (.inl _), .inl (.inr none) => c * conj v
    | .inr (.inr none), .inl (.inl _) => c * conj v
    | .inr (.inr none), .inl (.inr none) => -conj v
    | _, _ => 0

section

omit [Fintype r] [DecidableEq r]

/-- The `(0, 0)` entry of `rankOneSpDoubleRootMatrix c t v` is `it`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inl_inl_inl_inl (c t : ℝ) (v : ℂ) (u u' : Unit) :
    rankOneSpDoubleRootMatrix r c t v (.inl (.inl u)) (.inl (.inl u')) = t * Complex.I :=
  (rfl)

/-- The `(0, 0')` entry of `rankOneSpDoubleRootMatrix c t v` is `-c it`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inl_inl_inl_inr_none (c t : ℝ) (v : ℂ) (u : Unit) :
    rankOneSpDoubleRootMatrix r c t v (.inl (.inl u)) (.inl (.inr none)) = -(c * (t * Complex.I)) :=
  (rfl)

/-- The `(0', 0)` entry of `rankOneSpDoubleRootMatrix c t v` is `c it`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inl_inr_none_inl_inl (c t : ℝ) (v : ℂ) (u : Unit) :
    rankOneSpDoubleRootMatrix r c t v (.inl (.inr none)) (.inl (.inl u)) = c * (t * Complex.I) :=
  (rfl)

/-- The `(0', 0')` entry of `rankOneSpDoubleRootMatrix c t v` is `-it`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inl_inr_none_inl_inr_none (c t : ℝ) (v : ℂ) :
    rankOneSpDoubleRootMatrix r c t v (.inl (.inr none)) (.inl (.inr none)) = -(t * Complex.I) :=
  (rfl)

/-- The `(n + 0, n + 0)` entry of `rankOneSpDoubleRootMatrix c t v` is `-it`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inr_inl_inr_inl (c t : ℝ) (v : ℂ) (u u' : Unit) :
    rankOneSpDoubleRootMatrix r c t v (.inr (.inl u)) (.inr (.inl u')) = -(t * Complex.I) :=
  (rfl)

/-- The `(n + 0, n + 0')` entry of `rankOneSpDoubleRootMatrix c t v` is `-c it`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inr_inl_inr_inr_none (c t : ℝ) (v : ℂ) (u : Unit) :
    rankOneSpDoubleRootMatrix r c t v (.inr (.inl u)) (.inr (.inr none)) = -(c * (t * Complex.I)) :=
  (rfl)

/-- The `(n + 0', n + 0)` entry of `rankOneSpDoubleRootMatrix c t v` is `c it`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inr_inr_none_inr_inl (c t : ℝ) (v : ℂ) (u : Unit) :
    rankOneSpDoubleRootMatrix r c t v (.inr (.inr none)) (.inr (.inl u)) = c * (t * Complex.I) :=
  (rfl)

/-- The `(n + 0', n + 0')` entry of `rankOneSpDoubleRootMatrix c t v` is `it`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inr_inr_none_inr_inr_none (c t : ℝ) (v : ℂ) :
    rankOneSpDoubleRootMatrix r c t v (.inr (.inr none)) (.inr (.inr none)) = t * Complex.I :=
  (rfl)

/-- The `(0, n + 0)` entry of `rankOneSpDoubleRootMatrix c t v` is `v`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inl_inl_inr_inl (c t : ℝ) (v : ℂ) (u u' : Unit) :
    rankOneSpDoubleRootMatrix r c t v (.inl (.inl u)) (.inr (.inl u')) = v :=
  (rfl)

/-- The `(0, n + 0')` entry of `rankOneSpDoubleRootMatrix c t v` is `c v`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inl_inl_inr_inr_none (c t : ℝ) (v : ℂ) (u : Unit) :
    rankOneSpDoubleRootMatrix r c t v (.inl (.inl u)) (.inr (.inr none)) = c * v :=
  (rfl)

/-- The `(0', n + 0)` entry of `rankOneSpDoubleRootMatrix c t v` is `c v`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inl_inr_none_inr_inl (c t : ℝ) (v : ℂ) (u : Unit) :
    rankOneSpDoubleRootMatrix r c t v (.inl (.inr none)) (.inr (.inl u)) = c * v :=
  (rfl)

/-- The `(0', n + 0')` entry of `rankOneSpDoubleRootMatrix c t v` is `v`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inl_inr_none_inr_inr_none (c t : ℝ) (v : ℂ) :
    rankOneSpDoubleRootMatrix r c t v (.inl (.inr none)) (.inr (.inr none)) = v :=
  (rfl)

/-- The `(n + 0, 0)` entry of `rankOneSpDoubleRootMatrix c t v` is `-conj v`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inr_inl_inl_inl (c t : ℝ) (v : ℂ) (u u' : Unit) :
    rankOneSpDoubleRootMatrix r c t v (.inr (.inl u)) (.inl (.inl u')) = -conj v :=
  (rfl)

/-- The `(n + 0, 0')` entry of `rankOneSpDoubleRootMatrix c t v` is `c conj v`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inr_inl_inl_inr_none (c t : ℝ) (v : ℂ) (u : Unit) :
    rankOneSpDoubleRootMatrix r c t v (.inr (.inl u)) (.inl (.inr none)) = c * conj v :=
  (rfl)

/-- The `(n + 0', 0)` entry of `rankOneSpDoubleRootMatrix c t v` is `c conj v`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inr_inr_none_inl_inl (c t : ℝ) (v : ℂ) (u : Unit) :
    rankOneSpDoubleRootMatrix r c t v (.inr (.inr none)) (.inl (.inl u)) = c * conj v :=
  (rfl)

/-- The `(n + 0', 0')` entry of `rankOneSpDoubleRootMatrix c t v` is `-conj v`. -/
@[simp]
theorem rankOneSpDoubleRootMatrix_inr_inr_none_inl_inr_none (c t : ℝ) (v : ℂ) :
    rankOneSpDoubleRootMatrix r c t v (.inr (.inr none)) (.inl (.inr none)) = -conj v :=
  (rfl)

/-- The entries of `rankOneSpDoubleRootMatrix c t v` in a row or a column `j` or `n + j`
(`j : r`) are zero. -/
theorem rankOneSpDoubleRootMatrix_eq_zero (c t : ℝ) (v : ℂ)
    {α β : (Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)}
    (h : (∃ i, α = .inl (.inr (some i)) ∨ α = .inr (.inr (some i))) ∨
      ∃ j, β = .inl (.inr (some j)) ∨ β = .inr (.inr (some j))) :
    rankOneSpDoubleRootMatrix r c t v α β = 0 := by
  rcases α with (⟨⟩ | (_ | _)) | (⟨⟩ | (_ | _)) <;>
    rcases β with (⟨⟩ | (_ | _)) | (⟨⟩ | (_ | _)) <;> simp_all [rankOneSpDoubleRootMatrix]

end

/-- `rankOneSpDoubleRootMatrix c t v` lies in `𝔰𝔭(1, r + 1)`. -/
theorem rankOneSpDoubleRootMatrix_mem (c t : ℝ) (v : ℂ) :
    rankOneSpDoubleRootMatrix r c t v ∈ quaternionicUnitaryLieAlgebra Unit (Option r) := by
  refine mem_quaternionicUnitaryLieAlgebra_iff_forall.mpr
    ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun α β ↦ ?_⟩
  · rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | _) <;>
      simp [rankOneSpDoubleRootMatrix]
  · rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | _) <;>
      simp [rankOneSpDoubleRootMatrix]
  · rcases a with ⟨⟩ | (_ | a) <;> rcases b with ⟨⟩ | (_ | b) <;>
      simp [rankOneSpDoubleRootMatrix]
  · rcases α with (⟨⟩ | (_ | a)) | (⟨⟩ | (_ | a)) <;>
      rcases β with (⟨⟩ | (_ | b)) | (⟨⟩ | (_ | b)) <;> simp [rankOneSpDoubleRootMatrix]

variable (r) in
/-- The real-linear map `(t, v) ↦ rankOneSpDoubleRootMatrix c t v`; for `c = ±1` its range is
`𝔤_{2cλ}`. -/
noncomputable def rankOneSpDoubleRootMap (c : ℝ) :
    ℝ × ℂ →ₗ[ℝ] quaternionicUnitaryLieAlgebra Unit (Option r) where
  toFun x := ⟨rankOneSpDoubleRootMatrix r c x.1 x.2, rankOneSpDoubleRootMatrix_mem c x.1 x.2⟩
  map_add' x y := Subtype.ext <| Matrix.ext fun α β ↦ by
    rcases α with (⟨⟩ | (_ | a)) | (⟨⟩ | (_ | a)) <;>
      rcases β with (⟨⟩ | (_ | b)) | (⟨⟩ | (_ | b)) <;>
      simp [rankOneSpDoubleRootMatrix] <;> ring
  map_smul' t x := Subtype.ext <| Matrix.ext fun α β ↦ by
    rcases α with (⟨⟩ | (_ | a)) | (⟨⟩ | (_ | a)) <;>
      rcases β with (⟨⟩ | (_ | b)) | (⟨⟩ | (_ | b)) <;>
      simp [rankOneSpDoubleRootMatrix, Complex.real_smul] <;> ring

/-- The underlying matrix of `rankOneSpDoubleRootMap c x`. -/
@[simp]
theorem coe_rankOneSpDoubleRootMap (c : ℝ) (x : ℝ × ℂ) :
    (rankOneSpDoubleRootMap r c x :
        Matrix ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ℂ) =
      rankOneSpDoubleRootMatrix r c x.1 x.2 :=
  (rfl)

/-- `rankOneSpDoubleRootMap c` is injective: `it` and `v` are entries of the first row. -/
theorem rankOneSpDoubleRootMap_injective (c : ℝ) :
    Function.Injective (rankOneSpDoubleRootMap r c) := by
  intro x y h
  have h' := congrArg Subtype.val h
  simp only [coe_rankOneSpDoubleRootMap] at h'
  refine Prod.ext ?_ ?_
  · simpa [rankOneSpDoubleRootMatrix] using
      congrFun (congrFun h' (.inl (.inl ()))) (.inl (.inl ()))
  · simpa [rankOneSpDoubleRootMatrix] using
      congrFun (congrFun h' (.inl (.inl ()))) (.inr (.inl ()))

/-- `[H, X] = 2cX` on the range of `rankOneSpDoubleRootMap c` when `c² = 1`. -/
theorem lie_rankOneSpDoubleRootMap {c : ℝ} (hc : c * c = 1) (x : ℝ × ℂ) :
    ⁅rankOneSpElement r, rankOneSpDoubleRootMap r c x⁆ =
      (2 * c) • rankOneSpDoubleRootMap r c x := by
  refine Subtype.ext (Matrix.ext fun α β ↦ ?_)
  rw [coe_lie_rankOneSpElement_apply, SetLike.val_smul, Matrix.smul_apply, Complex.real_smul]
  rcases mul_self_eq_one_iff.mp hc with rfl | rfl <;>
    rcases α with (⟨⟩ | (_ | a)) | (⟨⟩ | (_ | a)) <;>
    rcases β with (⟨⟩ | (_ | b)) | (⟨⟩ | (_ | b)) <;>
    simp [rankOneSpDoubleRootMatrix] <;> ring

/-! ### Eigenvectors of `ad H` -/

/-- The entries of an element of `𝔰𝔭(1, r + 1)` used below: `X_(0, 0)` is imaginary, and the
entries in the rows `j : r` and `n + j` and in the second copy are determined by the first two
rows. -/
private theorem apply_of_mem_rankOneSp {X : quaternionicUnitaryLieAlgebra Unit (Option r)} :
    X.val (.inl (.inl ())) (.inl (.inl ())) =
        ((X.val (.inl (.inl ())) (.inl (.inl ()))).im : ℂ) * Complex.I ∧
      (∀ j : r, conj (X.val (.inl (.inl ())) (.inl (.inr (some j)))) =
        X.val (.inl (.inr (some j))) (.inl (.inl ()))) ∧
      (∀ j : r, -conj (X.val (.inl (.inr none)) (.inl (.inr (some j)))) =
        X.val (.inl (.inr (some j))) (.inl (.inr none))) ∧
      (∀ j : r, conj (X.val (.inl (.inl ())) (.inr (.inr (some j)))) =
        X.val (.inr (.inr (some j))) (.inl (.inl ()))) ∧
      (∀ j : r, -conj (X.val (.inl (.inr none)) (.inr (.inr (some j)))) =
        X.val (.inr (.inr (some j))) (.inl (.inr none))) ∧
      conj (X.val (.inl (.inl ())) (.inr (.inl ()))) = -X.val (.inr (.inl ())) (.inl (.inl ())) ∧
      conj (X.val (.inl (.inr none)) (.inr (.inl ()))) =
        X.val (.inr (.inl ())) (.inl (.inr none)) ∧
      conj (X.val (.inl (.inl ())) (.inr (.inr none))) =
        X.val (.inr (.inr none)) (.inl (.inl ())) ∧
      -conj (X.val (.inl (.inr none)) (.inr (.inr none))) =
        X.val (.inr (.inr none)) (.inl (.inr none)) ∧
      (∀ i j : r, -conj (X.val (.inl (.inr (some i))) (.inr (.inr (some j)))) =
        X.val (.inr (.inr (some j))) (.inl (.inr (some i)))) := by
  obtain ⟨-, -, -, hU⟩ := mem_quaternionicUnitaryLieAlgebra_iff_forall.mp X.property
  have u1 : conj (X.val (.inl (.inl ())) (.inl (.inl ()))) =
      -X.val (.inl (.inl ())) (.inl (.inl ())) := by
    simpa using hU (.inl (.inl ())) (.inl (.inl ()))
  refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, ?_, ?_, fun i j ↦ ?_⟩
  · have hre := congrArg Complex.re u1
    simp only [Complex.conj_re, Complex.neg_re] at hre
    refine Complex.ext ?_ (by simp)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
    linarith
  · simpa using hU (.inl (.inl ())) (.inl (.inr (some j)))
  · simpa using hU (.inl (.inr none)) (.inl (.inr (some j)))
  · simpa using hU (.inl (.inl ())) (.inr (.inr (some j)))
  · simpa using hU (.inl (.inr none)) (.inr (.inr (some j)))
  · simpa using hU (.inl (.inl ())) (.inr (.inl ()))
  · simpa using hU (.inl (.inr none)) (.inr (.inl ()))
  · simpa using hU (.inl (.inl ())) (.inr (.inr none))
  · simpa using hU (.inl (.inr none)) (.inr (.inr none))
  · simpa using hU (.inl (.inr (some i))) (.inr (.inr (some j)))

/-- The block `B` of an element of `𝔰𝔭(1, r + 1)` is symmetric: `X_(0, n + 0') = X_(0', n + 0)`. -/
private theorem apply_inl_inl_inr_inr_none_of_mem_rankOneSp
    (X : quaternionicUnitaryLieAlgebra Unit (Option r)) :
    X.val (.inl (.inl ())) (.inr (.inr none)) = X.val (.inl (.inr none)) (.inr (.inl ())) :=
  (mem_quaternionicUnitaryLieAlgebra_iff_forall.mp X.property).2.1 (.inl ()) (.inr none)

section Eigen

/-! The entries of the eigenvector equation `[H, X] = dX` used below, each named after the entry
`(α, β)` it reads. -/

variable {d : ℝ} {X : quaternionicUnitaryLieAlgebra Unit (Option r)}
  (hX : ⁅rankOneSpElement r, X⁆ = d • X)
include hX

/-- The `(α, β)` entry of `[H, X] = dX`. -/
private theorem eigen_apply (α β : (Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) :
    (if α = .inl (.inl ()) then X.val (.inl (.inr none)) β else 0) +
        (if α = .inl (.inr none) then X.val (.inl (.inl ())) β else 0) -
        (if α = .inr (.inl ()) then X.val (.inr (.inr none)) β else 0) -
        (if α = .inr (.inr none) then X.val (.inr (.inl ())) β else 0) -
        ((if β = .inl (.inr none) then X.val α (.inl (.inl ())) else 0) +
          (if β = .inl (.inl ()) then X.val α (.inl (.inr none)) else 0) -
          (if β = .inr (.inr none) then X.val α (.inr (.inl ())) else 0) -
          (if β = .inr (.inl ()) then X.val α (.inr (.inr none)) else 0)) =
      d * X.val α β := by
  rw [← coe_lie_rankOneSpElement_apply, hX, SetLike.val_smul, Matrix.smul_apply,
    Complex.real_smul]

/-- The `(0, j)` entry of `[H, X] = dX`. -/
private theorem eigen_inl_inl_inl_inr_some (j : r) :
    X.val (.inl (.inr none)) (.inl (.inr (some j))) =
      d * X.val (.inl (.inl ())) (.inl (.inr (some j))) := by
  simpa using eigen_apply hX (.inl (.inl ())) (.inl (.inr (some j)))

/-- The `(0', j)` entry of `[H, X] = dX`. -/
private theorem eigen_inl_inr_none_inl_inr_some (j : r) :
    X.val (.inl (.inl ())) (.inl (.inr (some j))) =
      d * X.val (.inl (.inr none)) (.inl (.inr (some j))) := by
  simpa using eigen_apply hX (.inl (.inr none)) (.inl (.inr (some j)))

/-- The `(0, n + j)` entry of `[H, X] = dX`. -/
private theorem eigen_inl_inl_inr_inr_some (j : r) :
    X.val (.inl (.inr none)) (.inr (.inr (some j))) =
      d * X.val (.inl (.inl ())) (.inr (.inr (some j))) := by
  simpa using eigen_apply hX (.inl (.inl ())) (.inr (.inr (some j)))

/-- The `(0', n + j)` entry of `[H, X] = dX`. -/
private theorem eigen_inl_inr_none_inr_inr_some (j : r) :
    X.val (.inl (.inl ())) (.inr (.inr (some j))) =
      d * X.val (.inl (.inr none)) (.inr (.inr (some j))) := by
  simpa using eigen_apply hX (.inl (.inr none)) (.inr (.inr (some j)))

/-- The `(n + 0', j)` entry of `[H, X] = dX`. -/
private theorem eigen_inr_inr_none_inl_inr_some (j : r) :
    -X.val (.inr (.inl ())) (.inl (.inr (some j))) =
      d * X.val (.inr (.inr none)) (.inl (.inr (some j))) := by
  simpa using eigen_apply hX (.inr (.inr none)) (.inl (.inr (some j)))

/-- The `(n + 0', n + j)` entry of `[H, X] = dX`. -/
private theorem eigen_inr_inr_none_inr_inr_some (j : r) :
    -X.val (.inr (.inl ())) (.inr (.inr (some j))) =
      d * X.val (.inr (.inr none)) (.inr (.inr (some j))) := by
  simpa using eigen_apply hX (.inr (.inr none)) (.inr (.inr (some j)))

/-- For `d ≠ 0`, the `(i, j)` entry of `[H, X] = dX` is `X_(i, j) = 0`. -/
private theorem eigen_inl_inr_some_inl_inr_some (hd : d ≠ 0) (i j : r) :
    X.val (.inl (.inr (some i))) (.inl (.inr (some j))) = 0 := by
  have h : (d : ℂ) * X.val (.inl (.inr (some i))) (.inl (.inr (some j))) = 0 := by
    simpa [eq_comm] using eigen_apply hX (.inl (.inr (some i))) (.inl (.inr (some j)))
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd)

/-- For `d ≠ 0`, the `(i, n + j)` entry of `[H, X] = dX` is `X_(i, n + j) = 0`. -/
private theorem eigen_inl_inr_some_inr_inr_some (hd : d ≠ 0) (i j : r) :
    X.val (.inl (.inr (some i))) (.inr (.inr (some j))) = 0 := by
  have h : (d : ℂ) * X.val (.inl (.inr (some i))) (.inr (.inr (some j))) = 0 := by
    simpa [eq_comm] using eigen_apply hX (.inl (.inr (some i))) (.inr (.inr (some j)))
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd)

/-- The `(0, 0)` entry of `[H, X] = dX`. -/
private theorem eigen_inl_inl_inl_inl :
    X.val (.inl (.inr none)) (.inl (.inl ())) - X.val (.inl (.inl ())) (.inl (.inr none)) =
      d * X.val (.inl (.inl ())) (.inl (.inl ())) := by
  simpa using eigen_apply hX (.inl (.inl ())) (.inl (.inl ()))

/-- The `(0, 0')` entry of `[H, X] = dX`. -/
private theorem eigen_inl_inl_inl_inr_none :
    X.val (.inl (.inr none)) (.inl (.inr none)) - X.val (.inl (.inl ())) (.inl (.inl ())) =
      d * X.val (.inl (.inl ())) (.inl (.inr none)) := by
  simpa using eigen_apply hX (.inl (.inl ())) (.inl (.inr none))

/-- The `(0', 0)` entry of `[H, X] = dX`. -/
private theorem eigen_inl_inr_none_inl_inl :
    X.val (.inl (.inl ())) (.inl (.inl ())) - X.val (.inl (.inr none)) (.inl (.inr none)) =
      d * X.val (.inl (.inr none)) (.inl (.inl ())) := by
  simpa using eigen_apply hX (.inl (.inr none)) (.inl (.inl ()))

/-- The `(0', 0')` entry of `[H, X] = dX`. -/
private theorem eigen_inl_inr_none_inl_inr_none :
    X.val (.inl (.inl ())) (.inl (.inr none)) - X.val (.inl (.inr none)) (.inl (.inl ())) =
      d * X.val (.inl (.inr none)) (.inl (.inr none)) := by
  simpa using eigen_apply hX (.inl (.inr none)) (.inl (.inr none))

/-- The `(0, n + 0)` entry of `[H, X] = dX`. -/
private theorem eigen_inl_inl_inr_inl :
    X.val (.inl (.inr none)) (.inr (.inl ())) + X.val (.inl (.inl ())) (.inr (.inr none)) =
      d * X.val (.inl (.inl ())) (.inr (.inl ())) := by
  simpa using eigen_apply hX (.inl (.inl ())) (.inr (.inl ()))

/-- The `(0, n + 0')` entry of `[H, X] = dX`. -/
private theorem eigen_inl_inl_inr_inr_none :
    X.val (.inl (.inr none)) (.inr (.inr none)) + X.val (.inl (.inl ())) (.inr (.inl ())) =
      d * X.val (.inl (.inl ())) (.inr (.inr none)) := by
  simpa using eigen_apply hX (.inl (.inl ())) (.inr (.inr none))

/-- The `(0', n + 0')` entry of `[H, X] = dX`. -/
private theorem eigen_inl_inr_none_inr_inr_none :
    X.val (.inl (.inl ())) (.inr (.inr none)) + X.val (.inl (.inr none)) (.inr (.inl ())) =
      d * X.val (.inl (.inr none)) (.inr (.inr none)) := by
  simpa using eigen_apply hX (.inl (.inr none)) (.inr (.inr none))

end Eigen

/-- For `d ≠ 0`, the block on `0, 0'` of an eigenvector of `ad H` is determined by `X_(0, 0)` and
`X_(0, n + 0)`. -/
private theorem block_of_lie_rankOneSpElement_eq_smul {d : ℝ} (hd : d ≠ 0)
    {X : quaternionicUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSpElement r, X⁆ = d • X) :
    X.val (.inl (.inr none)) (.inl (.inr none)) = -X.val (.inl (.inl ())) (.inl (.inl ())) ∧
      X.val (.inl (.inr none)) (.inl (.inl ())) = -X.val (.inl (.inl ())) (.inl (.inr none)) ∧
      X.val (.inl (.inl ())) (.inl (.inr none)) =
        -((d / 2 : ℝ) * X.val (.inl (.inl ())) (.inl (.inl ()))) ∧
      X.val (.inl (.inl ())) (.inr (.inr none)) =
        (d / 2 : ℝ) * X.val (.inl (.inl ())) (.inr (.inl ())) ∧
      X.val (.inl (.inr none)) (.inr (.inr none)) = X.val (.inl (.inl ())) (.inr (.inl ())) := by
  have b1 := eigen_inl_inl_inl_inl hX
  have b2 := eigen_inl_inl_inl_inr_none hX
  have b3 := eigen_inl_inr_none_inl_inl hX
  have b4 := eigen_inl_inr_none_inl_inr_none hX
  have b5 := eigen_inl_inl_inr_inl hX
  have b7 := eigen_inl_inr_none_inr_inr_none hX
  have s1 := apply_inl_inl_inr_inr_none_of_mem_rankOneSp X
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have he : X.val (.inl (.inr none)) (.inl (.inl ())) =
      -X.val (.inl (.inl ())) (.inl (.inr none)) :=
    mul_left_cancel₀ hd' (by linear_combination -b2 - b3)
  refine ⟨mul_left_cancel₀ hd' (by linear_combination -b1 - b4), he, ?_, ?_,
    mul_left_cancel₀ hd' (by linear_combination -b7 + b5)⟩
  · push_cast
    linear_combination (-1 / 2 : ℂ) * b1 + (1 / 2 : ℂ) * he
  · push_cast
    linear_combination (1 / 2 : ℂ) * b5 + (1 / 2 : ℂ) * s1

/-- **An eigenvector of `ad H` with eigenvalue `d ≠ 0`** is `rankOneSpRootMap d` of its first-row
entries on the columns `j : r` plus `rankOneSpDoubleRootMap (d / 2)` of `Im X_(0, 0)` and
`X_(0, n + 0)`. -/
theorem eq_rankOneSpRootMap_add_of_lie_rankOneSpElement_eq_smul {d : ℝ} (hd : d ≠ 0)
    {X : quaternionicUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSpElement r, X⁆ = d • X) :
    X = rankOneSpRootMap r d (fun j ↦ X.val (.inl (.inl ())) (.inl (.inr (some j))),
        fun j ↦ X.val (.inl (.inl ())) (.inr (.inr (some j)))) +
      rankOneSpDoubleRootMap r (d / 2)
        ((X.val (.inl (.inl ())) (.inl (.inl ()))).im,
          X.val (.inl (.inl ())) (.inr (.inl ()))) := by
  obtain ⟨hS1, hS2, hS3, -⟩ := mem_quaternionicUnitaryLieAlgebra_iff_forall.mp X.property
  obtain ⟨ha, u2, u3, u4, u5, u6, u7, u8, u9, u10⟩ := apply_of_mem_rankOneSp (X := X)
  have s1 := apply_inl_inl_inr_inr_none_of_mem_rankOneSp X
  obtain ⟨hf, he, hb, hm, hn⟩ := block_of_lie_rankOneSpElement_eq_smul hd hX
  have e1 := eigen_inl_inl_inl_inr_some hX
  have e2 := eigen_inl_inl_inr_inr_some hX
  have hjj1 := eigen_inl_inr_some_inl_inr_some hX hd
  have hjj2 := eigen_inl_inr_some_inr_inr_some hX hd
  refine Subtype.ext (Matrix.ext fun α β ↦ ?_)
  rw [AddMemClass.coe_add, Matrix.add_apply, coe_rankOneSpRootMap, coe_rankOneSpDoubleRootMap]
  rcases α with (⟨⟨⟩⟩ | (_ | i)) | (⟨⟨⟩⟩ | (_ | i)) <;>
    rcases β with (⟨⟨⟩⟩ | (_ | j)) | (⟨⟨⟩⟩ | (_ | j)) <;>
    simp only [rankOneSpRootMatrix, rankOneSpDoubleRootMatrix, add_zero, zero_add, ← ha]
  · exact hb  -- (0, 0')
  · exact hm  -- (0, n + 0')
  · rw [he, hb, neg_neg]  -- (0', 0)
  · exact hf  -- (0', 0')
  · exact e1 j  -- (0', j)
  · rw [← s1, hm]  -- (0', n + 0)
  · exact hn  -- (0', n + 0')
  · exact e2 j  -- (0', n + j)
  · exact (u2 i).symm  -- (i, 0)
  · rw [← u3 i, e1 i]  -- (i, 0')
    simp
  · exact hjj1 i j  -- (i, j)
  · exact hS2 (.inr (some i)) (.inl ())  -- (i, n + 0)
  · rw [hS2 (.inr (some i)) (.inr none), e2 i]  -- (i, n + 0')
  · exact hjj2 i j  -- (i, n + j)
  · rw [u6, neg_neg]  -- (n + 0, 0)
  · rw [← u7, ← s1, hm, map_mul, Complex.conj_ofReal]  -- (n + 0, 0')
  · rw [hS1 (.inl ()) (.inr (some j)), ← u4 j]  -- (n + 0, j)
  · exact hS3 (.inl ()) (.inl ())  -- (n + 0, n + 0)
  · rw [hS3 (.inl ()) (.inr none), he, neg_neg, hb]  -- (n + 0, n + 0')
  · rw [hS3 (.inl ()) (.inr (some j)), ← u2 j]  -- (n + 0, n + j)
  · rw [← u8, hm, map_mul, Complex.conj_ofReal]  -- (n + 0', 0)
  · rw [← u9, hn]  -- (n + 0', 0')
  · rw [hS1 (.inr none) (.inr (some j)), ← u5 j, e2 j]  -- (n + 0', j)
    simp
  · rw [hS3 (.inr none) (.inl ()), hb, neg_neg]  -- (n + 0', n + 0)
  · rw [hS3 (.inr none) (.inr none), hf, neg_neg]  -- (n + 0', n + 0')
  · rw [hS3 (.inr none) (.inr (some j)), ← u3 j, e1 j]  -- (n + 0', n + j)
    simp
  · exact (u4 i).symm  -- (n + i, 0)
  · rw [← u5 i, e2 i]  -- (n + i, 0')
    simp
  · rw [← u10 j i, hjj2 j i]  -- (n + i, j)
    simp
  · exact hS3 (.inr (some i)) (.inl ())  -- (n + i, n + 0)
  · rw [hS3 (.inr (some i)) (.inr none), e1 i]  -- (n + i, n + 0')
  · rw [hS3 (.inr (some i)) (.inr (some j)), hjj1 j i, neg_zero]  -- (n + i, n + j)

/-- The first row of an eigenvector of `ad H` with eigenvalue `d` has `(1 - d²) X_(0, j) = 0` on
the columns `j : r` of both copies. -/
private theorem row_eq_zero_of_lie_rankOneSpElement_eq_smul {d : ℝ}
    {X : quaternionicUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSpElement r, X⁆ = d • X) (j : r) :
    (1 - (d : ℂ) * d) * X.val (.inl (.inl ())) (.inl (.inr (some j))) = 0 ∧
      (1 - (d : ℂ) * d) * X.val (.inl (.inl ())) (.inr (.inr (some j))) = 0 := by
  have e1 := eigen_inl_inl_inl_inr_some hX j
  have e2 := eigen_inl_inl_inr_inr_some hX j
  have e3 := eigen_inl_inr_none_inl_inr_some hX j
  have e4 := eigen_inl_inr_none_inr_inr_some hX j
  exact ⟨by linear_combination e3 + (d : ℂ) * e1, by linear_combination e4 + (d : ℂ) * e2⟩

/-- An eigenvector of `ad H` with eigenvalue `d ≠ 0` has `(4 - d²) X_(0, 0) = 0` and
`(4 - d²) X_(0, n + 0) = 0`. -/
private theorem block_eq_zero_of_lie_rankOneSpElement_eq_smul {d : ℝ} (hd : d ≠ 0)
    {X : quaternionicUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSpElement r, X⁆ = d • X) :
    (4 - (d : ℂ) * d) * X.val (.inl (.inl ())) (.inl (.inl ())) = 0 ∧
      (4 - (d : ℂ) * d) * X.val (.inl (.inl ())) (.inr (.inl ())) = 0 := by
  have b1 := eigen_inl_inl_inl_inl hX
  have b2 := eigen_inl_inl_inl_inr_none hX
  have b3 := eigen_inl_inr_none_inl_inl hX
  have b4 := eigen_inl_inr_none_inl_inr_none hX
  have b5 := eigen_inl_inl_inr_inl hX
  have b6 := eigen_inl_inl_inr_inr_none hX
  have b8 := eigen_inl_inr_none_inr_inr_none hX
  have s1 := apply_inl_inl_inr_inr_none_of_mem_rankOneSp X
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  refine ⟨mul_left_cancel₀ hd' ?_, mul_left_cancel₀ hd' ?_⟩
  · linear_combination ((d : ℂ) ^ 2 - 2) * b1 + (d : ℂ) * b3 - (d : ℂ) * b2 - 2 * b4
  · linear_combination ((d : ℂ) ^ 2 - 2) * b5 + 2 * (d : ℂ) * b6 + (d : ℂ) ^ 2 * s1 + 2 * b8

/-- **An eigenvector of `ad H` with eigenvalue `d = ±1`** is `rankOneSpRootMap d` of its first-row
entries on the columns `j : r`. -/
theorem eq_rankOneSpRootMap_of_lie_rankOneSpElement_eq_smul {d : ℝ} (hd : d * d = 1)
    {X : quaternionicUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSpElement r, X⁆ = d • X) :
    X = rankOneSpRootMap r d (fun j ↦ X.val (.inl (.inl ())) (.inl (.inr (some j))),
      fun j ↦ X.val (.inl (.inl ())) (.inr (.inr (some j)))) := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hd' : (d : ℂ) * d = 1 := by exact_mod_cast hd
  obtain ⟨h1, h2⟩ := block_eq_zero_of_lie_rankOneSpElement_eq_smul hd0 hX
  rw [hd'] at h1 h2
  have h00 : X.val (.inl (.inl ())) (.inl (.inl ())) = 0 := by
    linear_combination (1 / 3 : ℂ) * h1
  have h02 : X.val (.inl (.inl ())) (.inr (.inl ())) = 0 := by
    linear_combination (1 / 3 : ℂ) * h2
  conv_lhs => rw [eq_rankOneSpRootMap_add_of_lie_rankOneSpElement_eq_smul hd0 hX, h00, h02]
  simp [Prod.mk_zero_zero]

/-- **An eigenvector of `ad H` with eigenvalue `d = ±2`** is `rankOneSpDoubleRootMap (d / 2)` of
`Im X_(0, 0)` and `X_(0, n + 0)`. -/
theorem eq_rankOneSpDoubleRootMap_of_lie_rankOneSpElement_eq_smul {d : ℝ} (hd : d * d = 4)
    {X : quaternionicUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSpElement r, X⁆ = d • X) :
    X = rankOneSpDoubleRootMap r (d / 2)
      ((X.val (.inl (.inl ())) (.inl (.inl ()))).im, X.val (.inl (.inl ())) (.inr (.inl ()))) := by
  have hd0 : d ≠ 0 := by rintro rfl; norm_num at hd
  have hd' : (d : ℂ) * d = 4 := by exact_mod_cast hd
  have hz : (fun j ↦ X.val (.inl (.inl ())) (.inl (.inr (some j)))) = 0 := by
    funext j
    have h := (row_eq_zero_of_lie_rankOneSpElement_eq_smul hX j).1
    rw [hd'] at h
    simpa using (by linear_combination (-1 / 3 : ℂ) * h :
      X.val (.inl (.inl ())) (.inl (.inr (some j))) = 0)
  have hw : (fun j ↦ X.val (.inl (.inl ())) (.inr (.inr (some j)))) = 0 := by
    funext j
    have h := (row_eq_zero_of_lie_rankOneSpElement_eq_smul hX j).2
    rw [hd'] at h
    simpa using (by linear_combination (-1 / 3 : ℂ) * h :
      X.val (.inl (.inl ())) (.inr (.inr (some j))) = 0)
  conv_lhs => rw [eq_rankOneSpRootMap_add_of_lie_rankOneSpElement_eq_smul hd0 hX, hz, hw]
  simp [Prod.mk_zero_zero]

/-- An eigenvector of `ad H` with eigenvalue `d ≠ 0, ±1, ±2` is zero. -/
theorem eq_zero_of_lie_rankOneSpElement_eq_smul {d : ℝ} (hd : d ≠ 0) (hd1 : d * d ≠ 1)
    (hd4 : d * d ≠ 4) {X : quaternionicUnitaryLieAlgebra Unit (Option r)}
    (hX : ⁅rankOneSpElement r, X⁆ = d • X) : X = 0 := by
  have hd1' : (1 - (d : ℂ) * d) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hd1.symm
  have hd4' : (4 - (d : ℂ) * d) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hd4.symm
  have hz : (fun j ↦ X.val (.inl (.inl ())) (.inl (.inr (some j)))) = 0 := funext fun j ↦
    (mul_eq_zero.mp (row_eq_zero_of_lie_rankOneSpElement_eq_smul hX j).1).resolve_left hd1'
  have hw : (fun j ↦ X.val (.inl (.inl ())) (.inr (.inr (some j)))) = 0 := funext fun j ↦
    (mul_eq_zero.mp (row_eq_zero_of_lie_rankOneSpElement_eq_smul hX j).2).resolve_left hd1'
  obtain ⟨h1, h2⟩ := block_eq_zero_of_lie_rankOneSpElement_eq_smul hd hX
  rw [eq_rankOneSpRootMap_add_of_lie_rankOneSpElement_eq_smul hd hX, hz, hw,
    (mul_eq_zero.mp h1).resolve_left hd4', (mul_eq_zero.mp h2).resolve_left hd4']
  simp [Prod.mk_zero_zero]

/-! ### Restricted roots and multiplicities -/

/-- **`𝔤_μ` for `μ(H) = ±1`** is the range of `rankOneSpRootMap (μ(H))`. -/
theorem restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_one {μ : Dual ℝ (rankOneSpCartan r)}
    (hμ : μ rankOneSpCartanElement * μ rankOneSpCartanElement = 1) :
    (rankOneSpCartan r).restrictedRootSpace μ =
      LinearMap.range (rankOneSpRootMap r (μ rankOneSpCartanElement)) := by
  refine le_antisymm (fun X hX ↦ ?_) ?_
  · rw [mem_restrictedRootSpace_rankOneSpCartan_iff] at hX
    exact ⟨_, (eq_rankOneSpRootMap_of_lie_rankOneSpElement_eq_smul hμ hX).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact mem_restrictedRootSpace_rankOneSpCartan_iff.mpr (lie_rankOneSpRootMap hμ x)

/-- **`m_{±λ} = 4(n - 1)`** for `n = r + 1`. -/
theorem finrank_restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_one
    {μ : Dual ℝ (rankOneSpCartan r)}
    (hμ : μ rankOneSpCartanElement * μ rankOneSpCartanElement = 1) :
    finrank ℝ ((rankOneSpCartan r).restrictedRootSpace μ) = 4 * Fintype.card r := by
  rw [restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_one hμ,
    LinearMap.finrank_range_of_inj (rankOneSpRootMap_injective _), Module.finrank_prod,
    Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]
  ring

/-- **`𝔤_μ` for `μ(H) = ±2`** is the range of `rankOneSpDoubleRootMap (μ(H) / 2)`. -/
theorem restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_four
    {μ : Dual ℝ (rankOneSpCartan r)}
    (hμ : μ rankOneSpCartanElement * μ rankOneSpCartanElement = 4) :
    (rankOneSpCartan r).restrictedRootSpace μ =
      LinearMap.range (rankOneSpDoubleRootMap r (μ rankOneSpCartanElement / 2)) := by
  refine le_antisymm (fun X hX ↦ ?_) ?_
  · rw [mem_restrictedRootSpace_rankOneSpCartan_iff] at hX
    exact ⟨_, (eq_rankOneSpDoubleRootMap_of_lie_rankOneSpElement_eq_smul hμ hX).symm⟩
  · rintro _ ⟨x, rfl⟩
    refine mem_restrictedRootSpace_rankOneSpCartan_iff.mpr ?_
    have hc : μ rankOneSpCartanElement / 2 * (μ rankOneSpCartanElement / 2) = 1 := by
      linarith
    rw [lie_rankOneSpDoubleRootMap hc]
    congr 1
    ring

/-- **`m_{±2λ} = 3`**. -/
theorem finrank_restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_four
    {μ : Dual ℝ (rankOneSpCartan r)}
    (hμ : μ rankOneSpCartanElement * μ rankOneSpCartanElement = 4) :
    finrank ℝ ((rankOneSpCartan r).restrictedRootSpace μ) = 3 := by
  rw [restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_four hμ,
    LinearMap.finrank_range_of_inj (rankOneSpDoubleRootMap_injective _), Module.finrank_prod]
  simp [Complex.finrank_real_complex]

/-- `μ` is a restricted root exactly when `μ(H) ∈ {±1, ±2}`, for nonempty `r`. -/
theorem mem_restrictedRoots_rankOneSpCartan_iff [Nonempty r] {μ : Dual ℝ (rankOneSpCartan r)} :
    μ ∈ (rankOneSpCartan r).restrictedRoots ↔
      μ rankOneSpCartanElement * μ rankOneSpCartanElement = 1 ∨
        μ rankOneSpCartanElement * μ rankOneSpCartanElement = 4 := by
  rw [mem_restrictedRoots]
  have hμ0 : μ = 0 ↔ μ rankOneSpCartanElement = 0 := by
    simpa using eq_smul_rankOneSpRestrictedRoot_iff μ 0
  refine ⟨fun ⟨hμ, h⟩ ↦ ?_, fun h ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩⟩
  · obtain ⟨X, hX, hX0⟩ := (Submodule.ne_bot_iff _).mp h
    by_contra hc
    push Not at hc
    exact hX0 (eq_zero_of_lie_rankOneSpElement_eq_smul (mt hμ0.mpr hμ) hc.1 hc.2
      (mem_restrictedRootSpace_rankOneSpCartan_iff.mp hX))
  · rw [hμ0.mp h0] at h
    norm_num at h
  · rcases h with h | h
    · rw [restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_one h,
        LinearMap.range_eq_bot] at h0
      have h1 := LinearMap.congr_fun h0 (fun _ ↦ (1 : ℂ), 0)
      rw [LinearMap.zero_apply, ← map_zero (rankOneSpRootMap r _)] at h1
      simpa using congrFun (congrArg Prod.fst (rankOneSpRootMap_injective _ h1))
        (Classical.arbitrary r)
    · rw [restrictedRootSpace_rankOneSpCartan_of_mul_self_eq_four h,
        LinearMap.range_eq_bot] at h0
      have h1 := LinearMap.congr_fun h0 (1, 0)
      rw [LinearMap.zero_apply, ← map_zero (rankOneSpDoubleRootMap r _)] at h1
      simpa using congrArg Prod.fst (rankOneSpDoubleRootMap_injective _ h1)

/-- **`Σ = {±λ, ±2λ}`** for `𝔰𝔭(1, n)`, `n ≥ 2`. -/
theorem restrictedRoots_rankOneSpCartan [Nonempty r] :
    (rankOneSpCartan r).restrictedRoots =
      {rankOneSpRestrictedRoot r, -rankOneSpRestrictedRoot r, (2 : ℝ) • rankOneSpRestrictedRoot r,
        -((2 : ℝ) • rankOneSpRestrictedRoot r)} := by
  ext μ
  rw [mem_restrictedRoots_rankOneSpCartan_iff, mul_self_eq_one_iff,
    show (4 : ℝ) = 2 * 2 by norm_num, mul_self_eq_mul_self_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ← eq_smul_rankOneSpRestrictedRoot_iff μ]
  rw [one_smul, neg_one_smul ℝ (rankOneSpRestrictedRoot r),
    neg_smul (2 : ℝ) (rankOneSpRestrictedRoot r)]
  tauto

/-! ### `𝔞` is maximal abelian in `𝔭` -/

/-- `𝔞 ⊆ 𝔭`: `H` is Hermitian. -/
theorem rankOneSpCartan_le_cartanP :
    rankOneSpCartan r ≤
      ((quaternionicUnitaryLieAlgebra Unit (Option r)).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_quaternionicUnitaryLieAlgebra).cartanP := by
  refine (span_singleton_le_iff_mem _ _).mpr ?_
  rw [LieSubalgebra.mem_cartanP_restrictNegConjTranspose_iff]
  refine Matrix.ext fun α β ↦ ?_
  rcases α with (⟨⟨⟩⟩ | (_ | a)) | (⟨⟨⟩⟩ | (_ | a)) <;>
    rcases β with (⟨⟨⟩⟩ | (_ | b)) | (⟨⟨⟩⟩ | (_ | b)) <;> simp

/-- A Hermitian element of `𝔰𝔭(1, r + 1)` anticommutes with the Gram matrix: its entries between
indices of the same weight vanish. -/
private theorem apply_eq_zero_of_conjTranspose_eq
    {X : quaternionicUnitaryLieAlgebra Unit (Option r)}
    (hXp : (X : Matrix ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r))
      ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ℂ)ᴴ = X) (α β)
    (h : quaternionicUnitaryWeight α = quaternionicUnitaryWeight β) : X.val β α = 0 := by
  have h2 := (mem_quaternionicUnitaryLieAlgebra_iff_forall.mp X.property).2.2.2 α β
  rw [show star (X.val α β) = X.val β α by simpa using congrFun (congrFun hXp β) α, h] at h2
  have h3 : (quaternionicUnitaryWeight β + quaternionicUnitaryWeight β) * X.val β α = 0 := by
    linear_combination h2
  rcases β with (_ | _) | (_ | _) <;>
    simp only [quaternionicUnitaryWeight_inl_inl, quaternionicUnitaryWeight_inl_inr,
      quaternionicUnitaryWeight_inr_inl, quaternionicUnitaryWeight_inr_inr, mul_eq_zero,
      add_self_eq_zero, neg_eq_zero, one_ne_zero, false_or] at h3 <;> exact h3

/-- A Hermitian element of `𝔰𝔭(1, r + 1)` commuting with `H` is a real multiple of `H`. -/
private theorem mem_rankOneSpCartan_of_lie_eq_zero
    {X : quaternionicUnitaryLieAlgebra Unit (Option r)} (hX : ⁅rankOneSpElement r, X⁆ = 0)
    (hXp : (X : Matrix ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r))
      ((Unit ⊕ Option r) ⊕ (Unit ⊕ Option r)) ℂ)ᴴ = X) : X ∈ rankOneSpCartan r := by
  have herm (α β) : star (X.val β α) = X.val α β := by simpa using congrFun (congrFun hXp α) β
  have hz := apply_eq_zero_of_conjTranspose_eq hXp
  obtain ⟨-, -, hS3, -⟩ := mem_quaternionicUnitaryLieAlgebra_iff_forall.mp X.property
  have s1 := apply_inl_inl_inr_inr_none_of_mem_rankOneSp X
  have hX0 : ⁅rankOneSpElement r, X⁆ = (0 : ℝ) • X := hX.trans (zero_smul ℝ X).symm
  have b1 := eigen_inl_inl_inl_inl hX0
  have b5 := eigen_inl_inl_inr_inl hX0
  rw [Complex.ofReal_zero, zero_mul] at b1 b5
  have e1 (j : r) : X.val (.inl (.inl ())) (.inl (.inr (some j))) = 0 := by
    simpa using eigen_inl_inr_none_inl_inr_some hX0 j
  have e2 (j : r) : X.val (.inl (.inl ())) (.inr (.inr (some j))) = 0 := by
    simpa using eigen_inl_inr_none_inr_inr_some hX0 j
  have e3 (j : r) : X.val (.inr (.inl ())) (.inl (.inr (some j))) = 0 := by
    simpa using eigen_inr_inr_none_inl_inr_some hX0 j
  have e4 (j : r) : X.val (.inr (.inl ())) (.inr (.inr (some j))) = 0 := by
    simpa using eigen_inr_inr_none_inr_inr_some hX0 j
  have hm : X.val (.inl (.inl ())) (.inr (.inr none)) = 0 := by
    linear_combination (1 / 2 : ℂ) * b5 + (1 / 2 : ℂ) * s1
  have he : X.val (.inl (.inr none)) (.inl (.inl ())) =
      X.val (.inl (.inl ())) (.inl (.inr none)) := by
    linear_combination b1
  have hre : ((X.val (.inl (.inl ())) (.inl (.inr none))).re : ℂ) =
      X.val (.inl (.inl ())) (.inl (.inr none)) :=
    Complex.conj_eq_iff_re.mp (by simpa [he] using herm (.inl (.inr none)) (.inl (.inl ())))
  refine mem_span_singleton.mpr ⟨(X.val (.inl (.inl ())) (.inl (.inr none))).re, ?_⟩
  refine Subtype.ext (Matrix.ext fun α β ↦ ?_)
  rw [SetLike.val_smul, Matrix.smul_apply, Complex.real_smul, coe_rankOneSpElement, hre]
  rcases α with (⟨⟨⟩⟩ | (_ | i)) | (⟨⟨⟩⟩ | (_ | i)) <;>
    rcases β with (⟨⟨⟩⟩ | (_ | j)) | (⟨⟨⟩⟩ | (_ | j)) <;>
    simp only [Matrix.sub_apply, Matrix.add_apply, Sum.inl.injEq, reduceCtorEq, and_false,
      not_false_eq_true, single_apply_of_ne, and_true, add_zero, and_self, sub_self, mul_zero,
      quaternionicUnitaryWeight_inl_inl, hz, single_apply_same, sub_zero, mul_one, Sum.inr.injEq,
      e1, quaternionicUnitaryWeight_inr_inl, hm, e2, zero_add, he,
      quaternionicUnitaryWeight_inl_inr, quaternionicUnitaryWeight_inr_inr, e3, zero_sub, mul_neg,
      e4]
  · rw [← s1, hm]  -- (0', n + 0)
  · rw [← herm, e1 i, star_zero]  -- (i, 0)
  · rw [← herm, e3 i, star_zero]  -- (i, n + 0)
  · rw [← herm, ← s1, hm, star_zero]  -- (n + 0, 0')
  · rw [hS3 (.inl ()) (.inr none), he]  -- (n + 0, n + 0')
  · rw [← herm, hm, star_zero]  -- (n + 0', 0)
  · rw [hS3 (.inr none) (.inl ())]  -- (n + 0', n + 0)
  · rw [← herm, e2 i, star_zero]  -- (n + i, 0)
  · rw [← herm, e4 i, star_zero]  -- (n + i, n + 0)

/-- **`𝔞 = ℝH` is a maximal abelian subspace of `𝔭`.** -/
theorem isMaximalAbelianInP_rankOneSpCartan :
    ((quaternionicUnitaryLieAlgebra Unit (Option r)).restrictNegConjTranspose
      fun _ ↦ conjTranspose_mem_quaternionicUnitaryLieAlgebra).IsMaximalAbelianInP
      (rankOneSpCartan r) := by
  refine LieEquiv.isMaximalAbelianInP_of_ker_ad_inf_cartanP_le rankOneSpCartan_le_cartanP
    (fun x hx y hy ↦ ?_) (mem_span_singleton_self (rankOneSpElement r)) fun X ⟨hX, hXp⟩ ↦ ?_
  · obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
    obtain ⟨b, rfl⟩ := mem_span_singleton.mp hy
    simp
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, LieAlgebra.ad_apply] at hX
    rw [SetLike.mem_coe, LieSubalgebra.mem_cartanP_restrictNegConjTranspose_iff] at hXp
    exact mem_rankOneSpCartan_of_lie_eq_zero hX hXp

end RankOne

end TauCeti
