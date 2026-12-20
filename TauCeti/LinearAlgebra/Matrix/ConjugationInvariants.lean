/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose
import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import TauCeti.LinearAlgebra.Matrix.Trace.Pow
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul
import TauCeti.LinearAlgebra.PiTensorProduct.Basis.Basic
import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear

/-!
# The first fundamental theorem for matrix invariants

The general linear group acts on tuples of `n × n` matrices by simultaneous conjugation. This file
proves that in characteristic zero each invariant polynomial in the matrix entries is a polynomial
in the traces of products of the matrices. The invariants of tuples are the functions on which
excursion operators are evaluated, so this theorem compares them with traces.

The statement is about any commutative algebra with matrices `Y h` and maps that conjugate them. It
contains the polynomial functions on tuples, and also functions on a representation variety.

The proof writes an invariant as the value of a family of rational coefficient matrices. The family
can be chosen orthogonal, for the trace form over `ℚ`, to the families of value zero. Then it
commutes with the Kronecker powers of all invertible matrices, and Schur–Weyl duality shows that it
is a combination of permutations of the tensor factors. The value of a permutation is the product,
over its cycles, of the traces of the products of the matrices along the cycle.

## Main results

* `Matrix.mem_adjoin_trace_of_map_eq`: the statement for invariance under rational matrices.
* `Matrix.mem_adjoin_trace_of_smul_eq`: the statement for an action of `GL n k`.
* `Matrix.mem_adjoin_trace_monoidHom_of_smul_eq`: the invariants of a representation of a group are
  polynomials in the values of its character.
* `Matrix.mem_adjoin_trace_freeGroup_of_smul_eq`: the invariants of a tuple of invertible matrices
  and their inverses are polynomials in the traces of words.

## References

* C. Procesi, *The invariant theory of `n × n` matrices*, Advances in Mathematics 19 (1976).
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, Remark 11.8.
-/

public section

open Equiv

namespace Matrix

variable {n : ℕ}

/-- Schur-Weyl duality for matrices: a matrix that commutes with the Kronecker powers of all
invertible matrices is a combination of the matrices that permute the tensor factors. -/
private theorem exists_eq_sum_perm {d : ℕ} {M : Matrix (Fin d → Fin n) (Fin d → Fin n) ℚ}
    (hM : ∀ g : GL (Fin n) ℚ, Commute M (g.val.kroneckerPower (Fin d))) :
    ∃ a : Perm (Fin d) → ℚ, ∀ v u, M v u = ∑ σ : Perm (Fin d), if u = v ∘ σ then a σ else 0 := by
  have : NeZero ((d.factorial : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr d.factorial_ne_zero⟩
  let b := Basis.piTensorProduct fun _ : Fin d ↦ Pi.basisFun ℚ (Fin n)
  obtain ⟨x, hx⟩ : toLinAlgEquiv b M ∈ (TauCeti.permTensorActionAlgHom ℚ n d).range := by
    rw [TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute_tensorPowerRep]
    intro g
    have hg : TauCeti.tensorPowerRep ℚ n d g =
        toLinAlgEquiv b (g.val.kroneckerPower (Fin d)) := by
      rw [TauCeti.tensorPowerRep, Representation.tensorPower_apply,
        ← toMatrix_piTensorProductMap_mulVecLin]
      change _ = toLin b b (LinearMap.toMatrix b b _)
      rw [toLin_toMatrix]
      congr 1
      funext _
      refine LinearMap.ext fun v ↦ ?_
      simp [TauCeti.stdRep_apply]
    rw [hg]
    exact (hM g).map (toLinAlgEquiv b)
  refine ⟨x.coeff, fun v u ↦ ?_⟩
  have hv : M v u = b.repr (toLinAlgEquiv b M (b u)) v := by
    simp [toLinAlgEquiv_self, Finsupp.single_apply]
  rw [hv, ← hx]
  change b.repr (TauCeti.permTensorActionAlgHom ℚ n d x (b u)) v = _
  rw [TauCeti.permTensorActionAlgHom_eq_sum, LinearMap.sum_apply, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [LinearMap.smul_apply, map_smul, smul_apply, TauCeti.permTensorAction_apply,
    LinearEquiv.coe_toLinearMap, Basis.piTensorProduct_repr_reindex]
  change _ • b.repr (b u) _ = _
  simp [Finsupp.single_apply, eq_comm]

/-- A vector has an orthogonal projection to a subspace for a form with no isotropic vectors. -/
private theorem exists_orthogonal {E : Type*} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    {B : LinearMap.BilinForm ℚ E} (hB : B.IsRefl) (h0 : ∀ x, B x x = 0 → x = 0)
    (S : Submodule ℚ E) (x : E) : ∃ y, x - y ∈ S ∧ ∀ s ∈ S, B s y = 0 := by
  have hc : IsCompl S (B.orthogonal S) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hB
      ⟨fun X h ↦ Subtype.ext (h0 X (h X)), fun X h ↦ Subtype.ext (h0 X (h X))⟩
  obtain ⟨s, hs, y, hy, rfl⟩ := Submodule.mem_sup.mp (hc.sup_eq_top.ge (Submodule.mem_top (x := x)))
  exact ⟨y, by simpa using hs, fun s hs ↦ hy s hs⟩

section Conj

variable {ι : Type*} [Fintype ι] {D : ι → ℕ}

/-- Families of rational coefficient matrices. -/
private abbrev Coeff (n : ℕ) (D : ι → ℕ) : Type _ :=
  ∀ b : ι, Matrix (Fin (D b) → Fin n) (Fin (D b) → Fin n) ℚ

/-- The trace form. -/
private def form (n : ℕ) (D : ι → ℕ) : LinearMap.BilinForm ℚ (Coeff n D) :=
  LinearMap.mk₂ ℚ (fun X Y ↦ ∑ b, trace ((X b)ᵀ * Y b))
    (by intros; simp [add_mul, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum])
    (by intros; simp [mul_add, Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum])

private theorem form_apply (X Y : Coeff n D) : form n D X Y = ∑ b, trace ((X b)ᵀ * Y b) := rfl

private theorem form_isRefl : (form n D).IsRefl := fun X Y h ↦ by
  rw [form_apply] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← trace_transpose, transpose_mul, transpose_transpose]

private theorem eq_zero_of_form_self {X : Coeff n D} (h : form n D X X = 0) : X = 0 :=
  funext fun b ↦ trace_transpose_mul_self_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ trace_transpose_mul_self_nonneg (X b)).mp h b
      (Finset.mem_univ b)

/-- Conjugation of the coefficients by Kronecker powers. -/
private def conjCoeff (g : GL (Fin n) ℚ) (X : Coeff n D) : Coeff n D := fun b ↦
  g.val.kroneckerPower (Fin (D b)) * X b * (g⁻¹).val.kroneckerPower (Fin (D b))

private theorem form_conjCoeff (g : GL (Fin n) ℚ) (X Y : Coeff n D) :
    form n D X (conjCoeff g Y) =
      form n D (conjCoeff (GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop X) Y := by
  have h1 : ((GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop : Matrix _ _ ℚ) = g.valᵀ := rfl
  have h2 : (((GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop)⁻¹ : GL (Fin n) ℚ).val =
      (g⁻¹).valᵀ := rfl
  rw [form_apply, form_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [conjCoeff, conjCoeff, h1, h2, ← transpose_kroneckerPower, ← transpose_kroneckerPower,
    transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, ← mul_assoc,
    trace_mul_comm, ← mul_assoc, ← mul_assoc, ← mul_assoc]

variable {R A H : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A]

/-- The value of a family of coefficients on words in the matrices `Y`. -/
private def value (Y : H → Matrix (Fin n) (Fin n) A) (c : ι → R) (w : ∀ b, Fin (D b) → H) :
    Coeff n D →ₗ[ℚ] A where
  toFun X := ∑ b, c b • trace ((X b).map (algebraMap ℚ A) * kroneckerPi fun l ↦ Y (w b l))
  map_add' X Z := by
    simp [Matrix.map_add, add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' q X := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have e : ((q • X) b).map (algebraMap ℚ A) = q • (X b).map (algebraMap ℚ A) := by
      ext i j
      exact (map_mul (algebraMap ℚ A) q (X b i j)).trans (Algebra.smul_def _ _).symm
    rw [e, Matrix.smul_mul, trace_smul, smul_comm]

private theorem value_apply (Y : H → Matrix (Fin n) (Fin n) A) (c : ι → R)
    (w : ∀ b, Fin (D b) → H) (X : Coeff n D) : value Y c w X =
      ∑ b, c b • trace ((X b).map (algebraMap ℚ A) * kroneckerPi fun l ↦ Y (w b l)) := rfl

private theorem value_conjCoeff {Y : H → Matrix (Fin n) (Fin n) A} {c : ι → R}
    {w : ∀ b, Fin (D b) → H} {g : GL (Fin n) ℚ} {φ : A →ₐ[R] A}
    (hφ : ∀ h, (Y h).map φ =
      (g⁻¹).val.map (algebraMap ℚ A) * Y h * g.val.map (algebraMap ℚ A)) (X : Coeff n D) :
    value Y c w (conjCoeff g X) = φ (value Y c w X) := by
  have hq (q : ℚ) : φ (algebraMap ℚ A q) = algebraMap ℚ A q :=
    DFunLike.congr_fun (RingHom.ext_rat ((φ : A →+* A).comp (algebraMap ℚ A)) (algebraMap ℚ A)) q
  have hk (d : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) : (B.kroneckerPower (Fin d)).map (algebraMap ℚ A) =
      kroneckerPi fun _ ↦ B.map (algebraMap ℚ A) := by
    ext i j
    simp [kroneckerPi_apply]
  rw [value_apply, value_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hK : (kroneckerPi fun l ↦ Y (w b l)).map φ =
      (kroneckerPi fun _ ↦ (g⁻¹).val.map (algebraMap ℚ A)) * (kroneckerPi fun l ↦ Y (w b l)) *
        kroneckerPi fun _ ↦ g.val.map (algebraMap ℚ A) := by
    rw [← kroneckerPi_mul, ← kroneckerPi_mul]
    ext i j
    simp only [map_apply, kroneckerPi_apply, map_prod, ← hφ]
  have hX : ((X b).map (algebraMap ℚ A)).map φ = (X b).map (algebraMap ℚ A) := by
    ext i j
    exact hq _
  rw [map_smul]
  congr 1
  refine Eq.trans ?_ (AddMonoidHom.map_trace (φ : A →+ A) _).symm
  change _ = trace (((X b).map (algebraMap ℚ A) * kroneckerPi fun l ↦ Y (w b l)).map φ)
  rw [Matrix.map_mul, hX, hK, conjCoeff, Matrix.map_mul, Matrix.map_mul, hk, hk, ← mul_assoc,
    trace_mul_comm _ (kroneckerPi fun _ ↦ g.val.map (algebraMap ℚ A))]
  simp only [mul_assoc]

omit [Algebra ℚ A] in
/-- A product of entries is indexed by a word and two tuples of indices. -/
private theorem exists_word (Y : H → Matrix (Fin n) (Fin n) A) {x : A}
    (hx : x ∈ Submonoid.closure {a | ∃ h i j, a = Y h i j}) :
    ∃ (d : ℕ) (w : Fin d → H) (p q : Fin d → Fin n), x = ∏ l, Y (w l) (p l) (q l) := by
  induction hx using Submonoid.closure_induction_left with
  | one => exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by simp⟩
  | mul_left u hu v _ ih =>
    obtain ⟨h, i, j, rfl⟩ := hu
    obtain ⟨d, w, p, q, rfl⟩ := ih
    exact ⟨d + 1, Fin.cons h w, Fin.cons i p, Fin.cons j q, by simp [Fin.prod_univ_succ]⟩

omit [Algebra ℚ A] in
/-- A contraction of a product of entries along a permutation is a product of traces of words. -/
private theorem contraction_mem (Y : H → Matrix (Fin n) (Fin n) A) {d : ℕ} (w : Fin d → H)
    (σ : Perm (Fin d)) : ∑ v : Fin d → Fin n, ∏ l, Y (w l) (v (σ l)) (v l) ∈
      Algebra.adjoin R {a | ∃ l : List H, a = trace (l.map Y).prod} := by
  have h (v : Fin d → Fin n) : ∏ l, Y (w l) (v (σ l)) (v l) =
      ∏ l, Y (w (σ⁻¹ l)) (v l) (v (σ⁻¹ l)) := by
    rw [← Equiv.prod_comp σ⁻¹]
    simp
  have key : ∑ v : Fin d → Fin n, ∏ l, Y (w l) (v (σ l)) (v l) = _ :=
    (Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun v _ ↦ h v).trans
      (sum_prod_apply_perm_eq_prod_trace_list_ofFn_orbit σ⁻¹ fun l ↦ Y (w (σ⁻¹ l)))
  rw [key]
  refine Subalgebra.prod_mem _ fun ω _ ↦ Algebra.subset_adjoin ⟨List.ofFn
    fun t : Fin (Function.minimalPeriod (σ⁻¹ • ·) ω.out) ↦ w (σ⁻¹ ((σ⁻¹ ^ (t : ℕ)) ω.out)), ?_⟩
  rw [List.map_ofFn]
  rfl

/-- The value of a combination of permutation matrices is a combination of products of traces. -/
private theorem trace_mem [Algebra ℚ R] [IsScalarTower ℚ R A] (Y : H → Matrix (Fin n) (Fin n) A)
    {d : ℕ} (w : Fin d → H) {M : Matrix (Fin d → Fin n) (Fin d → Fin n) ℚ}
    {a : Perm (Fin d) → ℚ}
    (hM : ∀ v u, M v u = ∑ σ : Perm (Fin d), if u = v ∘ σ then a σ else 0) :
    trace (M.map (algebraMap ℚ A) * kroneckerPi fun l ↦ Y (w l)) ∈
      Algebra.adjoin R {a | ∃ l : List H, a = trace (l.map Y).prod} := by
  have h : trace (M.map (algebraMap ℚ A) * kroneckerPi fun l ↦ Y (w l)) =
      ∑ σ : Perm (Fin d), a σ • ∑ v : Fin d → Fin n, ∏ l, Y (w l) (v (σ l)) (v l) := by
    simp only [trace, diag_apply, Matrix.mul_apply, map_apply, kroneckerPi_apply, hM, map_sum,
      Finset.sum_mul, Finset.smul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [apply_ite (algebraMap ℚ A), ite_mul, Algebra.smul_def]
  rw [h]
  refine Subalgebra.sum_mem _ fun σ _ ↦ ?_
  rw [← algebraMap_smul R (a σ)]
  exact Subalgebra.smul_mem _ (contraction_mem Y w σ) _

/-- **The first fundamental theorem for matrix invariants.** Let `Y h` be matrices
over a commutative `R`-algebra `A`, where `R` is a commutative `ℚ`-algebra. For each invertible
rational matrix `g` let `φ g` be an endomorphism of `A` that conjugates all `Y h` by `g`. If a
polynomial in the entries of the `Y h` is fixed by all `φ g`, then it is a polynomial over
`R` in the traces of the products of the matrices `Y h`. No compatibility of the maps
`φ g` with products of matrices is assumed. -/
theorem mem_adjoin_trace_of_map_eq [Algebra ℚ R] [IsScalarTower ℚ R A]
    (Y : H → Matrix (Fin n) (Fin n) A) (φ : GL (Fin n) ℚ → A →ₐ[R] A)
    (hφ : ∀ g h, (Y h).map (φ g) =
      (g⁻¹).val.map (algebraMap ℚ A) * Y h * g.val.map (algebraMap ℚ A))
    {f : A} (hf : f ∈ Algebra.adjoin R {a | ∃ h i j, a = Y h i j}) (hfix : ∀ g, φ g f = f) :
    f ∈ Algebra.adjoin R {a | ∃ l : List H, a = trace (l.map Y).prod} := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hf
  obtain ⟨m, c, e, he⟩ := Submodule.mem_span_set'.mp hf
  choose D w p q hw using fun b ↦ exists_word Y (e b).property
  obtain ⟨y, hy, hort⟩ := exists_orthogonal (form_isRefl (n := n) (D := D))
    (fun _ ↦ eq_zero_of_form_self) (LinearMap.ker (value Y c w)) fun b ↦ single (q b) (p b) 1
  have hval : value Y c w y = f := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hy
    rw [← hy, ← he, value_apply]
    simp [hw, Matrix.map_single, trace_single_mul, kroneckerPi_apply]
  have hinv (g : GL (Fin n) ℚ) : conjCoeff g y = y := by
    have hz : value Y c w (conjCoeff g y - y) = 0 := by
      rw [map_sub, value_conjCoeff (hφ g), hval, hfix, sub_self]
    refine sub_eq_zero.mp (eq_zero_of_form_self ?_)
    rw [map_sub (form n D _), form_conjCoeff, hort _ hz, hort _ ?_, sub_zero]
    rw [LinearMap.mem_ker, value_conjCoeff (hφ _), hz, map_zero]
  have hperm (b) := exists_eq_sum_perm (M := y b) fun g ↦ by
    have h1 : (g⁻¹).val.kroneckerPower (Fin (D b)) * g.val.kroneckerPower (Fin (D b)) = 1 := by
      rw [← kroneckerPower_mul, Units.inv_mul, kroneckerPower_one]
    have h2 : g.val.kroneckerPower (Fin (D b)) * y b * (g⁻¹).val.kroneckerPower (Fin (D b)) = y b :=
      congrFun (hinv g) b
    change y b * _ = _ * y b
    nth_rw 1 [← h2]
    rw [mul_assoc, h1, mul_one]
  choose a ha using hperm
  rw [← hval, value_apply]
  exact Subalgebra.sum_mem _ fun b _ ↦ Subalgebra.smul_mem _ (trace_mem Y (w b) (ha b)) _

/-- **The first fundamental theorem for matrix invariants** over a field `k` of characteristic zero:
the case of an action of `GL n k` by algebra automorphisms that conjugates the matrices `Y h`. -/
theorem mem_adjoin_trace_of_smul_eq {k : Type*} [Field k] [CharZero k] [Algebra k A]
    [MulSemiringAction (GL (Fin n) k) A] [SMulCommClass (GL (Fin n) k) k A]
    (Y : H → Matrix (Fin n) (Fin n) A)
    (hY : ∀ (g : GL (Fin n) k) h, (Y h).map (g • ·) =
      (g⁻¹).val.map (algebraMap k A) * Y h * g.val.map (algebraMap k A))
    {f : A} (hf : f ∈ Algebra.adjoin k {a | ∃ h i j, a = Y h i j})
    (hfix : ∀ g : GL (Fin n) k, g • f = f) :
    f ∈ Algebra.adjoin k {a | ∃ l : List H, a = trace (l.map Y).prod} := by
  let ψ := GeneralLinearGroup.map (n := Fin n) (algebraMap ℚ k)
  refine mem_adjoin_trace_of_map_eq Y (fun g ↦ MulSemiringAction.toAlgHom k A (ψ g))
    (fun g h ↦ ?_) hf fun g ↦ hfix (ψ g)
  have e (B : Matrix (Fin n) (Fin n) ℚ) :
      (B.map (algebraMap ℚ k)).map (algebraMap k A) = B.map (algebraMap ℚ A) := by
    ext i j
    exact (IsScalarTower.algebraMap_apply ℚ k A _).symm
  have h1 := hY (ψ g) h
  rw [← map_inv] at h1
  exact h1.trans (by rw [← e, ← e]; rfl)

/-- **Invariants of a representation are polynomials in its character.** Let `ρ` be a homomorphism
from a group to the invertible matrices over a `k`-algebra `A`, and let `GL n k` act on `A` such
that it conjugates all `ρ γ`. Then each invariant polynomial in the entries of the `ρ γ` is a
polynomial in the traces of the `ρ γ`. The entries of inverse matrices are included. -/
theorem mem_adjoin_trace_monoidHom_of_smul_eq {k Γ : Type*} [Field k] [CharZero k] [Algebra k A]
    [MulSemiringAction (GL (Fin n) k) A] [SMulCommClass (GL (Fin n) k) k A] [Group Γ]
    (ρ : Γ →* GL (Fin n) A)
    (hρ : ∀ (g : GL (Fin n) k) γ, (ρ γ).val.map (g • ·) =
      (g⁻¹).val.map (algebraMap k A) * (ρ γ).val * g.val.map (algebraMap k A))
    {f : A} (hf : f ∈ Algebra.adjoin k {a | ∃ γ i j, a = (ρ γ).val i j})
    (hfix : ∀ g : GL (Fin n) k, g • f = f) :
    f ∈ Algebra.adjoin k (Set.range fun γ ↦ trace (ρ γ).val) := by
  refine Algebra.adjoin_mono ?_ (mem_adjoin_trace_of_smul_eq (fun γ ↦ (ρ γ).val) hρ hf hfix)
  rintro _ ⟨l, rfl⟩
  refine ⟨l.prod, congrArg trace ?_⟩
  simpa [Function.comp_def] using map_list_prod ((Units.coeHom _).comp ρ) l

/-- **The first fundamental theorem for tuples of invertible matrices** over a field `k` of
characteristic zero. If `GL n k` acts on `A` and conjugates the invertible matrices `X i`, then each
invariant polynomial in the entries of the `X i` and of their inverses is a polynomial in the traces
of the words in the `X i` and their inverses. -/
theorem mem_adjoin_trace_freeGroup_of_smul_eq {k I : Type*} [Field k] [CharZero k] [Algebra k A]
    [MulSemiringAction (GL (Fin n) k) A] [SMulCommClass (GL (Fin n) k) k A]
    (X : I → GL (Fin n) A)
    (hX : ∀ (g : GL (Fin n) k) i, (X i).val.map (g • ·) =
      (g⁻¹).val.map (algebraMap k A) * (X i).val * g.val.map (algebraMap k A))
    {f : A} (hf : f ∈ Algebra.adjoin k
      ({a | ∃ l i j, a = (X l).val i j} ∪ {a | ∃ l i j, a = (X l)⁻¹.val i j}))
    (hfix : ∀ g : GL (Fin n) k, g • f = f) :
    f ∈ Algebra.adjoin k (Set.range fun w : FreeGroup I ↦ trace (FreeGroup.lift X w).val) := by
  refine mem_adjoin_trace_monoidHom_of_smul_eq (FreeGroup.lift X) (fun g w ↦ ?_)
    (Algebra.adjoin_mono ?_ hf) hfix
  · let c := GeneralLinearGroup.map (n := Fin n) (algebraMap k A) g
    have e : ⇑(MulSemiringAction.toRingHom (GL (Fin n) k) A g) = (g • ·) := rfl
    have h : (GeneralLinearGroup.map (MulSemiringAction.toRingHom (GL (Fin n) k) A g)).comp
        (FreeGroup.lift X) = (MulAut.conj c⁻¹).toMonoidHom.comp (FreeGroup.lift X) := by
      refine FreeGroup.ext_hom _ _ fun i ↦ Units.ext ?_
      simpa [c, e, ← map_inv] using hX g i
    simpa [c, e, ← map_inv] using congrArg Units.val (DFunLike.congr_fun h w)
  · rintro _ (⟨l, i, j, rfl⟩ | ⟨l, i, j, rfl⟩)
    · exact ⟨FreeGroup.of l, i, j, by simp⟩
    · exact ⟨(FreeGroup.of l)⁻¹, i, j, by rw [map_inv, FreeGroup.lift_apply_of]⟩

end Conj

end Matrix
