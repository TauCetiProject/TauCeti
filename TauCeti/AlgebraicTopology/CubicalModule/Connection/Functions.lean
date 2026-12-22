/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import TauCeti.AlgebraicTopology.CubicalModule.Connection.Basic
public import TauCeti.AlgebraicTopology.CubicalModule.Refined
import TauCeti.Data.Fin.SuccAbove
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Data.Fin.Tuple.Commute

/-!
# The cubical module of functions on cubes

Let `S` be a monoid with zero, regarded as an interval with endpoints `1` and `0` and with the
multiplication as operation combining two coordinates. The functions `Sⁿ → M` with values in an
`R`-module `M` form a cubical module: the faces restrict a function to `uᵢ = 1` (the endpoint
called `0` in `TauCeti.CubicalModule`) and `uᵢ = 0` (the endpoint called `∞`), and the degeneracies
pull back along the coordinate projections. Pulling back along the maps multiplying two adjacent
coordinates is a connection.

If `S` is a ring, the coordinate `x = 1 - u` turns the endpoints into `0` and `1` and the
multiplication into `x + y - x y`. This is the operation on the affine coordinate of the cube
`□ = ℙ¹ ∖ {1}` used for cubical algebraic cycles, and functions on `Sⁿ` behave like cycles on `□ⁿ`,
with characteristic functions in place of subvarieties. In particular, the characteristic function
analogue of the cycle `[x + y = 3] - [x = 2] - [y = 2]` on `□²` is a normalized cycle that is not
refined.

## Main definitions

* `TauCeti.CubicalModule.functions`: the cubical module of functions on the cubes `Sⁿ`.
* `TauCeti.CubicalModule.functionsConnection`: its connection.

## Main results

* `TauCeti.CubicalModule.exists_mem_normalized_boundary_eq_zero_notMem_refined`: a normalized cycle
  need not be refined.
-/

public section

noncomputable section

open CategoryTheory

universe w v u

namespace TauCeti.CubicalModule

/-- The two endpoints of a monoid with zero regarded as an interval: `1` for the face at `0`
(`false`) and `0` for the face at `∞` (`true`). -/
def functionsEndpoint (S : Type w) [MonoidWithZero S] : Bool → S
  | false => 1
  | true => 0

@[simp]
theorem functionsEndpoint_false (S : Type w) [MonoidWithZero S] : functionsEndpoint S false = 1 :=
  (rfl)

@[simp]
theorem functionsEndpoint_true (S : Type w) [MonoidWithZero S] : functionsEndpoint S true = 0 :=
  (rfl)

variable (R : Type u) [Ring R] (S : Type w) [MonoidWithZero S] (M : Type v) [AddCommGroup M]
  [Module R M]

/-- The **cubical module of functions on cubes** `Sⁿ → M`, for a monoid with zero `S`. Its faces
restrict functions to `uᵢ = 1` and `uᵢ = 0`, and its degeneracies pull back along the coordinate
projections. -/
@[expose] def functions : CubicalModule.{max w v} R where
  X n := ModuleCat.of R ((Fin n → S) → M)
  face i ε := LinearMap.funLeft R M (i.insertNth (α := fun _ ↦ S) (functionsEndpoint S ε))
  degen i := LinearMap.funLeft R M i.removeNth
  face_comp_face i j ε η := by
    exact LinearMap.ext fun f ↦ funext fun x ↦ congrArg f (Fin.insertNth_insertNth i j _ _ x)
  face_comp_degen_self i ε := by
    exact LinearMap.ext fun f ↦ funext fun x ↦
      congrArg f (Fin.removeNth_insertNth (α := fun _ ↦ S) i _ x)
  face_comp_degen j i ε := by
    exact LinearMap.ext fun f ↦ funext fun x ↦
      congrArg f (Fin.removeNth_succAbove_insertNth j i _ x)
  degen_comp_degen i j := by
    exact LinearMap.ext fun f ↦ funext fun x ↦ congrArg f (Fin.removeNth_removeNth_eq_swap x j i)

@[simp]
theorem functions_X (n : ℕ) : (functions R S M).X n = ModuleCat.of R ((Fin n → S) → M) :=
  (rfl)

@[simp]
theorem functions_face_apply {n : ℕ} (i : Fin (n + 1)) (ε : Bool) (f : (Fin (n + 1) → S) → M)
    (x : Fin n → S) :
    ((functions R S M).face i ε f : (Fin n → S) → M) x =
      f (i.insertNth (α := fun _ ↦ S) (functionsEndpoint S ε) x) :=
  (rfl)

@[simp]
theorem functions_degen_apply {n : ℕ} (i : Fin (n + 1)) (f : (Fin n → S) → M)
    (x : Fin (n + 1) → S) :
    ((functions R S M).degen i f : (Fin (n + 1) → S) → M) x = f (i.removeNth x) :=
  (rfl)

/-- The **connection on functions on cubes**, by pullback along the maps multiplying two adjacent
coordinates. -/
def functionsConnection : (functions R S M).Connection where
  conn i := LinearMap.funLeft R M (Fin.contractNth i.castSucc (· * ·))
  face_castSucc_false_comp_conn i := LinearMap.ext fun f ↦ funext fun x ↦ congrArg f <| by
    rw [Fin.contractNth_castSucc_eq_removeNth_castSucc_of_apply_castSucc_eq_one
      (Fin.insertNth_apply_same ..), Fin.removeNth_insertNth]
  face_succ_false_comp_conn i := LinearMap.ext fun f ↦ funext fun x ↦ congrArg f <| by
    rw [Fin.contractNth_castSucc_eq_removeNth_succ_of_apply_succ_eq_one
      (Fin.insertNth_apply_same ..), Fin.removeNth_insertNth]
  face_castSucc_true_comp_conn i := LinearMap.ext fun f ↦ funext fun x ↦ congrArg f <| by
    simp [Fin.contractNth_castSucc_insertNth_castSucc]
  face_succ_true_comp_conn i := LinearMap.ext fun f ↦ funext fun x ↦ congrArg f <| by
    simp [Fin.contractNth_castSucc_eq_update_removeNth_succ]
  face_comp_conn_of_le h _ := LinearMap.ext fun f ↦ funext fun x ↦ congrArg f <|
    Fin.contractNth_succ_castSucc_insertNth_castSucc (· * ·) h _ x
  face_comp_conn_of_lt h _ := LinearMap.ext fun f ↦ funext fun x ↦ congrArg f <|
    Fin.contractNth_castSucc_castSucc_insertNth_succ (· * ·) h _ x
  conn_comp_conn h := LinearMap.ext fun f ↦ funext fun x ↦ congrArg f <|
    Fin.contractNth_contractNth h x

@[simp]
theorem functionsConnection_conn_apply {n : ℕ} (i : Fin (n + 1)) (f : (Fin (n + 1) → S) → M)
    (x : Fin (n + 2) → S) :
    ((functionsConnection R S M).conn i f : (Fin (n + 2) → S) → M) x =
      f (Fin.contractNth i.castSucc (· * ·) x) :=
  (rfl)

/-- A normalized cycle of a cubical module with connection **need not be refined**: its faces at `0`
may cancel in the boundary without vanishing. On `ℚ²`, with coordinates `x = 1 - u` and
`y = 1 - v`, the example is the difference of the characteristic function of the line `x + y = 3`
and those of the lines `x = 2` and `y = 2`. -/
theorem exists_mem_normalized_boundary_eq_zero_notMem_refined :
    ∃ f ∈ (functions ℤ ℚ ℤ).normalized 2,
      (functions ℤ ℚ ℤ).boundary 1 f = 0 ∧ f ∉ (functions ℤ ℚ ℤ).refined 2 := by
  let f : (Fin 2 → ℚ) → ℤ := fun x ↦
    (if x 0 + x 1 = -1 then 1 else 0) - (if x 0 = -1 then 1 else 0) - if x 1 = -1 then 1 else 0
  have h₀ (ε : Bool) (x : Fin 1 → ℚ) : ((functions ℤ ℚ ℤ).face (n := 1) 0 ε f : _ → ℤ) x =
      f ![functionsEndpoint ℚ ε, x 0] := by
    rw [functions_face_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  have h₁ (ε : Bool) (x : Fin 1 → ℚ) : ((functions ℤ ℚ ℤ).face (n := 1) 1 ε f : _ → ℤ) x =
      f ![x 0, functionsEndpoint ℚ ε] := by
    rw [functions_face_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hf₀ (a : ℚ) : f ![0, a] = 0 := by simp [f]
  have hf₁ (a : ℚ) : f ![a, 0] = 0 := by by_cases h : a = -1 <;> simp [f, h]
  have hf₂ (a : ℚ) : f ![1, a] = f ![a, 1] := by
    have h₂ : (1 : ℚ) ≠ -1 := by norm_num
    by_cases h : a = -1 <;> by_cases h' : a + 1 = -1 <;> simp [f, h, h', h₂, add_comm 1 a]
  have hf₃ : f ![-2, 1] ≠ 0 := by norm_num [f]
  have hf : f ∈ (functions ℤ ℚ ℤ).normalized 2 :=
    (mem_normalized_succ_iff _).2 <| Fin.forall_fin_two.2
      ⟨funext fun x ↦ (h₀ true x).trans (hf₀ _), funext fun x ↦ (h₁ true x).trans (hf₁ _)⟩
  refine ⟨f, hf, ?_, fun h ↦ hf₃ ?_⟩
  · have : (functions ℤ ℚ ℤ).face (n := 1) 0 false f = (functions ℤ ℚ ℤ).face (n := 1) 1 false f :=
      funext fun x ↦ (h₀ false x).trans ((hf₂ _).trans (h₁ false x).symm)
    simp [boundary_apply_of_mem_normalized _ hf, Fin.sum_univ_two, this]
  · exact (h₁ false ![-2]).symm.trans (congrFun (((mem_refined_succ_iff _).1 h).2 0) ![-2])

end TauCeti.CubicalModule
