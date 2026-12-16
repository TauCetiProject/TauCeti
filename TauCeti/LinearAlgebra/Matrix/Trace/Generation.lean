/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Finsupp.Span
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.SimpRw
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import TauCeti.LinearAlgebra.PiTensorProduct.Basis.Basic
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear

/-!
# Trace generation for simultaneous conjugation

Write a polynomial as a finite sum of coefficients of Kronecker products.
Orthogonal projection lifts a coefficient fixed modulo the remaining summands to a fixed
rational matrix. Schur–Weyl duality expresses this matrix as a sum of scalar multiples of
place permutations. Each cycle of a permutation contributes one trace.

## Main results

* `Matrix.exists_equivariant_projection`: A rational projection commutes with suitable operators.
* `Matrix.mem_span_placeMatrix`: Place permutations span the commutant of rational tensor powers.
* `Matrix.trace_placeMatrix_mem`: Contracting a place permutation gives a trace polynomial.
* `Matrix.mem_traceAlgebra`: Traces generate the invariant polynomials in the entries.

## References

* C. Procesi, *The invariant theory of n×n matrices*, Adv. Math. 19 (1976).
-/

public section

open Equiv Module

noncomputable section

namespace Matrix

section Projection

variable {ι : Type*} [Fintype ι]

/-- Orthogonal projection onto a rational matrix subspace commutes
with any operator preserving it whose transpose also preserves it. -/
theorem exists_equivariant_projection (S : Submodule ℚ (Matrix ι ι ℚ)) :
    ∃ P : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ, (∀ X, P X ∈ S) ∧ (∀ X ∈ S, P X = X) ∧
      ∀ (T U : Matrix ι ι ℚ → Matrix ι ι ℚ),
        (∀ X Y, T (X - Y) = T X - T Y) →
        (∀ X Y, trace (Xᵀ * T Y) = trace ((U X)ᵀ * Y)) →
        (∀ X ∈ S, T X ∈ S) → (∀ X ∈ S, U X ∈ S) → ∀ X, P (T X) = T (P X) := by
  classical
  let B : LinearMap.BilinForm ℚ (Matrix ι ι ℚ) :=
    LinearMap.mk₂ ℚ (fun X Y => trace (Xᵀ * Y))
      (by intros; simp [add_mul]) (by intros; simp)
      (by intros; simp [mul_add]) (by intros; simp)
  have pos (X : S) (h : B X X = 0) : X = 0 := by
    change trace ((X.val)ᵀ * X.val) = 0 at h
    simp only [trace, diag_apply, Matrix.mul_apply, Matrix.transpose_apply] at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (X.val j i))).mp h
    apply Subtype.ext
    ext i j
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_self_nonneg (X.val i j))).mp (hz j (Finset.mem_univ _)) i (Finset.mem_univ _))
  have hr : B.IsRefl := by
    intro X Y h
    change trace (Yᵀ * X) = 0
    rw [← trace_transpose, transpose_mul, transpose_transpose]
    exact h
  have hc : IsCompl S (B.orthogonal S) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hr
      ⟨fun X h => pos X (h X), fun X h => pos X (h X)⟩
  let P := S.projection _ hc
  refine ⟨P, Submodule.projection_apply_mem hc, fun _ => Submodule.projection_apply_of_mem_left hc,
    fun T U sub adj ht hu X => ?_⟩
  have h : T (X - P X) ∈ B.orthogonal S := by
    intro Y hy
    change trace (Yᵀ * T (X - P X)) = 0
    rw [adj]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp
      (Submodule.sub_projection_mem hc X) _ (hu Y hy)
  rw [sub] at h
  have hz : P (T X - T (P X)) = 0 := Submodule.projection_apply_of_mem_right hc h
  rw [map_sub, show P (T (P X)) = T (P X) from Submodule.projection_apply_of_mem_left hc
    (ht _ (Submodule.projection_apply_mem hc X))] at hz
  exact sub_eq_zero.mp hz

end Projection

variable {n d : ℕ}

local notation "M" => Matrix (Fin d → Fin n) (Fin d → Fin n) ℚ

/-- The matrix of a place permutation. Its row `i` selects column `i ∘ σ`. -/
def placeMatrix (n : ℕ) (σ : Perm (Fin d)) :
    Matrix (Fin d → Fin n) (Fin d → Fin n) ℚ :=
  Matrix.of fun i j => if j = i ∘ σ then 1 else 0

section Bridge

open TauCeti

local notation "b₀" => (Basis.piTensorProduct fun _ : Fin d => Pi.basisFun ℚ (Fin n))

/-- Reindexing the factors sends the coordinate at `i ∘ σ` to the coordinate at `i`. -/
private theorem toMatrix_permTensorAction (σ : Perm (Fin d)) :
    LinearMap.toMatrixAlgEquiv b₀ (permTensorAction ℚ n d σ) = placeMatrix n σ := by
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply, permTensorAction_apply]
  change (b₀).repr (PiTensorProduct.reindex ℚ (fun _ : Fin d => Fin n → ℚ) σ (b₀ j)) i =
    if j = i ∘ σ then 1 else 0
  simp only [Basis.piTensorProduct_repr_reindex, Basis.repr_self, Finsupp.single_apply]

/-- The diagonal action has the Kronecker power as its matrix in the product basis. -/
private theorem toMatrix_tensorPowerRep (g : GL (Fin n) ℚ) :
    LinearMap.toMatrixAlgEquiv b₀ (tensorPowerRep ℚ n d g) = g.val.kroneckerPower (Fin d) := by
  rw [tensorPowerRep, Representation.tensorPower_apply, stdRep_apply]
  exact toMatrix_piTensorProductMap_mulVecLin (κ := Fin d) g.val

/-- A matrix commuting with all rational Kronecker powers of invertible matrices belongs
to the rational span of the place permutations. -/
theorem mem_span_placeMatrix (A : M)
    (ha : ∀ g : GL (Fin n) ℚ, A * g.val.kroneckerPower (Fin d) =
      g.val.kroneckerPower (Fin d) * A) :
    A ∈ Submodule.span ℚ (Set.range (placeMatrix (d := d) n)) := by
  let : NeZero (Nat.factorial d : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)⟩
  let E := LinearMap.toMatrixAlgEquiv b₀
  have h : E.symm A ∈ Submodule.span ℚ (Set.range (permTensorAction ℚ n d)) := by
    rw [← Representation.toSubmodule_range_asAlgebraHom, ← permTensorActionAlgHom_def]
    change E.symm A ∈ (permTensorActionAlgHom ℚ n d).range
    apply (mem_range_permTensorActionAlgHom_iff_forall_commute_tensorPowerRep _).mpr
    intro g
    change E.symm A * tensorPowerRep ℚ n d g = tensorPowerRep ℚ n d g * E.symm A
    apply E.injective
    rw [map_mul, map_mul, E.apply_symm_apply, show E (tensorPowerRep ℚ n d g) =
      g.val.kroneckerPower (Fin d) from toMatrix_tensorPowerRep g]
    exact ha g
  let P := Submodule.span ℚ (Set.range (placeMatrix (d := d) n))
  have send : ∀ F ∈ Submodule.span ℚ (Set.range (permTensorAction ℚ n d)), E F ∈ P := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨σ, rfl⟩ := hF
      rw [show E (permTensorAction ℚ n d σ) = placeMatrix n σ from toMatrix_permTensorAction σ]
      exact Submodule.subset_span (Set.mem_range_self σ)
    | zero => rw [map_zero]; exact P.zero_mem
    | add _ _ _ _ hx hy => rw [map_add]; exact P.add_mem hx hy
    | smul a _ _ hx => rw [map_smul]; exact P.smul_mem a hx
  simpa only [E.apply_symm_apply] using send _ h

end Bridge

variable {k X H : Type*}

section Contraction

variable [CommSemiring k] [Mul H]

/-- Sum out the index in the first position of a nontrivial cycle. -/
private theorem sum_join (A : Fin (d + 1) → Matrix (Fin n) (Fin n) k) (τ : Perm (Fin d))
    (p : Fin d) (j : Fin d → Fin n) :
    (∑ a : Fin n, A 0 (j p) a * ∏ l : Fin d, A l.succ
      (Fin.cons (α := fun _ => Fin n) a j (Equiv.swap 0 p.succ (τ l).succ)) (j l)) =
    ∏ l, (if τ l = p then A 0 * A l.succ else A l.succ) (j (τ l)) (j l) := by
  let r := τ.symm p
  have hr : τ r = p := τ.apply_symm_apply _
  simp_rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  simp only [hr, ite_true, swap_apply_right, Fin.cons_zero, Matrix.mul_apply, Finset.sum_mul,
    mul_assoc]
  refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) (congrArg (_ * ·) ?_)
  refine Finset.prod_congr rfl fun l hl => ?_
  have h : τ l ≠ p := fun e => (Finset.mem_erase.mp hl).1 (τ.injective (e.trans hr.symm))
  rw [ite_eq_right h, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simpa using h), Fin.cons_succ]

/-- The contraction is in any algebra containing traces of words. -/
private theorem contraction_mem (Y : H → X → Matrix (Fin n) (Fin n) k)
    (hm : ∀ a b x, Y (a * b) x = Y a x * Y b x) (S : Subalgebra k (X → k))
    (ht : ∀ a, (fun x => (Y a x).trace) ∈ S) (w : Fin d → H) (σ : Perm (Fin d)) :
    (fun x => ∑ i : Fin d → Fin n, ∏ l, Y (w l) x (i (σ l)) (i l)) ∈ S := by
  induction d with
  | zero =>
    simp
    exact S.one_mem
  | succ d ih =>
    obtain ⟨⟨p, τ⟩, rfl⟩ := Perm.decomposeFin.symm.surjective σ
    simp_rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => Fin n)).sum_comp,
      Fintype.sum_prod_type, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_succ,
      Fin.cons_zero, Fin.cons_succ]
    cases p using Fin.cases with
    | zero =>
      have h := S.mul_mem (ht (w 0)) (ih (fun l => w l.succ) τ)
      simp only [Pi.mul_def, Matrix.trace, diag_apply, Finset.sum_mul] at h
      simpa [Finset.mul_sum] using h
    | succ p =>
      let v (l : Fin d) := if τ l = p then w 0 * w l.succ else w l.succ
      convert ih v τ using 1
      funext x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.cons_succ]
      rw [sum_join (fun l => Y (w l) x) τ p j]
      refine Finset.prod_congr rfl fun l _ => ?_
      dsimp [v]
      split <;> simp [hm]

end Contraction

variable [Field k] [CharZero k]

/-- Suppose `S` contains the trace of each member of the multiplicative family
`Y`. Then `S` contains the trace of the tensor product indexed by `w` after permuting its
positions by `σ`. The characteristic zero assumption lets us map `placeMatrix` from `ℚ` to `k`. -/
theorem trace_placeMatrix_mem [Mul H] (Y : H → X → Matrix (Fin n) (Fin n) k)
    (hm : ∀ a b x, Y (a * b) x = Y a x * Y b x) (S : Subalgebra k (X → k))
    (ht : ∀ a, (fun x => (Y a x).trace) ∈ S) (w : Fin d → H) (σ : Perm (Fin d)) :
    (fun x => trace ((algebraMap ℚ k).mapMatrix (placeMatrix n σ) *
      kroneckerPi (fun l => Y (w l) x))) ∈ S := by
  convert contraction_mem Y hm S ht w σ using 1
  funext x
  have entry (i j : Fin d → Fin n) :
      (algebraMap ℚ k).mapMatrix (placeMatrix n σ) i j =
        if j = i ∘ σ then 1 else 0 := by
    change algebraMap ℚ k (if j = i ∘ σ then 1 else 0) = if j = i ∘ σ then 1 else 0
    split <;> simp
  simp only [trace, diag_apply, Matrix.mul_apply, entry]
  simp [ite_mul]

section Generation

/-- Conjugation of a rational coefficient matrix. -/
private def conjugateTensor (g : GL (Fin n) ℚ) (A : M) : M :=
  g.val.kroneckerPower (Fin d) * A * (g⁻¹).val.kroneckerPower (Fin d)

/-- Project off a stable subspace to lift a fixed coset. -/
private theorem lift_fixed (U : Submodule ℚ M)
    (hu : ∀ g : GL (Fin n) ℚ, ∀ A ∈ U, conjugateTensor g A ∈ U)
    (A : M) (ha : ∀ g : GL (Fin n) ℚ, conjugateTensor g A - A ∈ U) :
    ∃ B ∈ Submodule.span ℚ (Set.range (placeMatrix (d := d) n)),
      A - B ∈ U ∧ ∀ g, conjugateTensor g B = B := by
  obtain ⟨P, hp, hfix, hc⟩ := exists_equivariant_projection U
  have fixed (g : GL (Fin n) ℚ) : conjugateTensor g (A - P A) = A - P A := by
    let t : GL (Fin n) ℚ := ⟨g.valᵀ, (g⁻¹).valᵀ,
      by rw [← transpose_mul, Units.inv_mul, transpose_one],
      by rw [← transpose_mul, Units.mul_inv, transpose_one]⟩
    have he : P (conjugateTensor g A) = conjugateTensor g (P A) := by
      refine hc _ (conjugateTensor t) (by intros; simp [conjugateTensor, mul_sub, sub_mul])
        ?_ (hu g) (hu t) A
      intro Y Z
      unfold conjugateTensor
      rw [transpose_mul, transpose_mul]
      change trace _ = trace ((((g⁻¹).valᵀ).kroneckerPower (Fin d))ᵀ *
        (Yᵀ * ((g.valᵀ).kroneckerPower (Fin d))ᵀ) * Z)
      rw [transpose_kroneckerPower, transpose_kroneckerPower,
        transpose_transpose, transpose_transpose]
      rw [← mul_assoc, trace_mul_cycle, mul_assoc, mul_assoc, mul_assoc]
    have h := hfix _ (ha g)
    rw [map_sub, he] at h
    rw [show conjugateTensor g (A - P A) = conjugateTensor g A - conjugateTensor g (P A) by
        simp [conjugateTensor, mul_sub, sub_mul]]
    exact sub_eq_sub_iff_sub_eq_sub.mpr h.symm
  refine ⟨A - P A, mem_span_placeMatrix _ (fun g => ?_), by simpa using hp A, fixed⟩
  calc
    (A - P A) * g.val.kroneckerPower (Fin d) =
        conjugateTensor g (A - P A) * g.val.kroneckerPower (Fin d) := by rw [fixed]
    _ = g.val.kroneckerPower (Fin d) * (A - P A) := by
      unfold conjugateTensor
      rw [mul_assoc, ← kroneckerPower_mul, Units.inv_mul, kroneckerPower_one, mul_one]

/-- Rational matrices give linear families of tensor coefficients.
The scalar c permits arbitrary coefficients in the ambient field. -/
private def coeffFamily (Y : H → X → Matrix (Fin n) (Fin n) k) (c : k) (w : Fin d → H) :
    M →ₗ[ℚ] (X → k) where
  toFun A x := c * trace ((algebraMap ℚ k).mapMatrix A * kroneckerPi (fun l => Y (w l) x))
  map_add' A B := by funext x; simp only [map_add, add_mul, trace_add, mul_add, Pi.add_apply]
  map_smul' q A := by
    funext x
    have e : (algebraMap ℚ k).mapMatrix (q • A) =
        (q : k) • (algebraMap ℚ k).mapMatrix A := by
      ext i j
      simp [RingHom.mapMatrix_apply]
    simp [e, Rat.smul_def, mul_left_comm]

variable (Y : H → X → Matrix (Fin n) (Fin n) k) (act : GL (Fin n) ℚ → X → X)
    (hy : ∀ g w x, Y w (act g x) = (algebraMap ℚ k).mapMatrix (g⁻¹).val *
      Y w x * (algebraMap ℚ k).mapMatrix g.val)

include hy in
/-- Move conjugation from the words onto the coefficient matrix. -/
private theorem coeff_action (c : k) (w : Fin d → H) (g : GL (Fin n) ℚ) (A : M) :
    coeffFamily Y c w (conjugateTensor g A) = coeffFamily Y c w A ∘ act g := by
  have em (a : Matrix (Fin n) (Fin n) ℚ) :
      (algebraMap ℚ k).mapMatrix (a.kroneckerPower (Fin d)) =
        ((algebraMap ℚ k).mapMatrix a).kroneckerPower (Fin d) := by
    ext i j
    simp [RingHom.mapMatrix_apply, kroneckerPower_eq_kroneckerPi]
  funext x
  simp only [Function.comp_apply, coeffFamily, LinearMap.coe_mk, AddHom.coe_mk,
    conjugateTensor, map_mul, em, hy, kroneckerPi_mul]
  simp only [kroneckerPower_eq_kroneckerPi]
  congr 1
  rw [mul_assoc, mul_assoc, trace_mul_comm]
  simp only [mul_assoc]

/-- A product of entries is a single tensor coefficient. -/
private theorem entries_mem (f : X → k)
    (hf : f ∈ Algebra.adjoin k (Set.range fun t : H × Fin n × Fin n =>
      fun x => Y t.1 x t.2.1 t.2.2)) :
    f ∈ ⨆ b : Σ d : ℕ, k × (Fin d → H), (coeffFamily Y b.2.1 b.2.2).range := by
  let S := ⨆ b : Σ d : ℕ, k × (Fin d → H), (coeffFamily Y b.2.1 b.2.2).range
  let E := Set.range fun t : H × Fin n × Fin n => fun x => Y t.1 x t.2.1 t.2.2
  have prod (v : X → k) (hv : v ∈ Submonoid.closure E) :
      ∃ (d : ℕ) (w : Fin d → H) (i j : Fin d → Fin n),
        v = fun x => ∏ l, Y (w l) x (i l) (j l) := by
    induction hv using Submonoid.closure_induction_left with
    | one => exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by ext; simp⟩
    | mul_left u hu v _ ih =>
      obtain ⟨⟨a, i, j⟩, rfl⟩ := hu
      rcases ih with ⟨d, w, p, q, rfl⟩
      exact ⟨d + 1, Fin.cons a w, Fin.cons i p, Fin.cons j q, by ext; simp [Fin.prod_univ_succ]⟩
  have h : f ∈ Submodule.span k (Submonoid.closure E : Set (X → k)) := by
    rw [← Algebra.adjoin_eq_span]
    exact hf
  clear hf
  suffices ∀ c : k, c • f ∈ S by simpa using this 1
  induction h using Submodule.span_induction with
  | mem v hv =>
    intro c
    obtain ⟨d, w, i, j, rfl⟩ := prod v hv
    refine Submodule.mem_iSup_of_mem ⟨d, c, w⟩ ⟨single j i 1, ?_⟩
    funext x
    simp [coeffFamily, RingHom.mapMatrix_apply, Matrix.map_single, trace_single_mul,
      kroneckerPi_apply]
  | zero => intro c; simp
  | add v u _ _ hv hu => intro c; rw [smul_add]; exact S.add_mem (hv c) (hu c)
  | smul a v _ hv => intro c; rw [smul_smul]; exact hv _

include hy in
/-- Precomposition by `act g` preserves each finite sum of coefficient spaces. -/
private theorem comp_act_mem (s : Finset (Σ d : ℕ, k × (Fin d → H))) (g : GL (Fin n) ℚ) :
    let U := ⨆ b ∈ s, (coeffFamily Y b.2.1 b.2.2).range
    ∀ v ∈ U, v ∘ act g ∈ U := by
  classical
  intro U v hv
  refine Submodule.iSup_induction (fun b => ⨆ _ : b ∈ s, (coeffFamily Y b.2.1 b.2.2).range)
    (motive := fun v => v ∘ act g ∈ U) hv ?_ (U.zero_mem) (fun _ _ => U.add_mem)
  intro b v hv
  by_cases hb : b ∈ s
  · rw [iSup_pos hb] at hv
    obtain ⟨A, rfl⟩ := hv
    rw [← coeff_action Y act hy]
    exact Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hb ⟨_, rfl⟩)
  · simp [hb] at hv
    rw [hv]
    exact U.zero_mem

/-- The coefficient of any linear combination of place permutations belongs to `S`. -/
private theorem coeff_mem [Mul H]
    (hm : ∀ a b x, Y (a * b) x = Y a x * Y b x) (S : Subalgebra k (X → k))
    (ht : ∀ a, (fun x => (Y a x).trace) ∈ S) (c : k) (w : Fin d → H)
    (B : M) (hb : B ∈ Submodule.span ℚ (Set.range (placeMatrix (d := d) n))) :
    coeffFamily Y c w B ∈ S := by
  induction hb using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | smul q a _ ha => rw [map_smul]; exact (S.toSubmodule.restrictScalars ℚ).smul_mem q ha
  | mem p hp =>
    obtain ⟨σ, rfl⟩ := hp
    exact S.smul_mem (trace_placeMatrix_mem Y hm S ht w σ) c

end Generation

/-- **Procesi–Razmyslov first fundamental theorem for simultaneous conjugation.**
Let `k` be a field of characteristic zero. If the subalgebra `S` of functions `X → k` contains
all traces of the multiplicative matrix family `Y`, then it contains every
polynomial in the entries of `Y` fixed by rational conjugations. The maps `act g` need
only implement conjugation on `Y` as specified by `hy`. No action laws on `X` are required. -/
theorem mem_traceAlgebra [Mul H] (Y : H → X → Matrix (Fin n) (Fin n) k)
    (hm : ∀ a b x, Y (a * b) x = Y a x * Y b x) (act : GL (Fin n) ℚ → X → X)
    (hy : ∀ g w x, Y w (act g x) = (algebraMap ℚ k).mapMatrix (g⁻¹).val *
      Y w x * (algebraMap ℚ k).mapMatrix g.val)
    (S : Subalgebra k (X → k)) (ht : ∀ a, (fun x => (Y a x).trace) ∈ S)
    (f : X → k) (hf : f ∈ Algebra.adjoin k (Set.range fun t : H × Fin n × Fin n =>
      fun x => Y t.1 x t.2.1 t.2.2)) (hfix : ∀ g, f ∘ act g = f) : f ∈ S := by
  classical
  let I := Σ d : ℕ, k × (Fin d → H)
  let V (b : I) := (coeffFamily Y b.2.1 b.2.2).range
  let U (s : Finset I) := ⨆ i ∈ s, V i
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp (entries_mem Y f hf)
  change f ∈ U s at hs
  clear hf
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simp [U] at hs
    exact hs ▸ S.zero_mem
  | @insert b s _ ih =>
    rw [show U (insert b s) = V b ⊔ U s from Finset.iSup_insert b s V] at hs
    obtain ⟨_, ⟨A, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
    let L := coeffFamily Y b.2.1 b.2.2
    have hu (g : GL (Fin n) ℚ) : ∀ C ∈ (U s).comap L, conjugateTensor g C ∈ (U s).comap L := by
      intro C hc
      rw [Submodule.mem_comap, show L (conjugateTensor g C) = L C ∘ act g from
        coeff_action Y act hy _ _ _ _]
      exact comp_act_mem Y act hy s g _ hc
    have ha (g : GL (Fin n) ℚ) : conjugateTensor g A - A ∈ (U s).comap L := by
      rw [Submodule.mem_comap, map_sub, show L (conjugateTensor g A) = L A ∘ act g from
        coeff_action Y act hy _ _ _ _]
      have e : L A ∘ act g - L A = v - v ∘ act g := by
        apply sub_eq_sub_iff_add_eq_add.mpr
        rw [add_comm v]
        exact hfix g
      rw [e]
      exact (U s).sub_mem hv (comp_act_mem Y act hy s g _ hv)
    obtain ⟨B, hb, hab, fixed⟩ := lift_fixed _ hu A ha
    have hg (g : GL (Fin n) ℚ) : L B ∘ act g = L B := by
      rw [show L B ∘ act g = L (conjugateTensor g B) from
        (coeff_action Y act hy _ _ _ _).symm, fixed]
    have good : L B ∈ S := coeff_mem Y hm S ht b.2.1 b.2.2 B hb
    have hr : L A + v - L B ∈ U s := by
      rw [add_sub_right_comm, ← map_sub]
      exact (U s).add_mem hab hv
    have hr' := ih _ (fun g => congrArg₂ (· - ·) (hfix g) (hg g)) hr
    simpa using S.add_mem hr' good

end Matrix

end
