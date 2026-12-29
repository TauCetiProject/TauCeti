/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.SkewHermitian
public import TauCeti.NumberTheory.NumberField.CMField.AddChar
public import TauCeti.Algebra.Star.SelfAdjoint
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec.Uncurry
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The adelic Heisenberg datum of a CM field

Let `E` be a CM field with complex conjugation `x ↦ conj x`, `E_∞` its infinite adeles, `𝔸_f` its
finite adeles, with the conjugation transported to both, and let `ψ_∞`, `ψ_f` be the standard
additive characters of `E_∞` and `𝔸_f` (`TauCeti.GlobalNumberFields.infiniteAdeleAddChar`,
`TauCeti.GlobalNumberFields.finiteAdeleAddChar`), whose product is the standard character `ψ` of
`𝔸 = E_∞ × 𝔸_f`.

Both characters are invariant under conjugation: at an infinite place, conjugation is complex
conjugation in `E_w ≅ ℂ` and preserves the real part, and on `𝔸_f` it is the transport of finite
adeles along an automorphism of `E`, which preserves `Tr_{E/ℚ}` and `Ô`. Hence both are trivial on
the skew-adjoint adeles (`conj t = -t`), and for a skew-adjoint `t` and signs `s ∈ {±1}^n`,

* `β_∞ (x, y) = ψ_∞ (t · y* ε_s x)` on `E_∞^n`, with `ε_s = diag(s)`, and
* `β_f (x, y) = ψ_f (t · y* x)` on `𝔸_f^n`

are Heisenberg data (`TauCeti.HeisenbergDatum.ofSkewHermitian`). For `t ∈ E` with
`conj t = -t`, the **adelic Heisenberg datum** of signature `s` is their product,

`β_s ((x_∞, x_f), (y_∞, y_f)) = ψ_∞ (t · y_∞* ε_s x_∞) · ψ_f (t · y_f* x_f)`,

that is `β_s (x, y) = ψ (t · y* ε_s x)` on `𝔸^n = E_∞^n × 𝔸_f^n`, where `ε_s` is `diag(s)` at the
infinite places and `1` at the finite places. For `t = ½ j` with `j ∈ E` purely imaginary, this is
the Heisenberg datum `ψ (½ j · y* ε_s x)` of the reproducing model on which the adelic Weil
representation of a hermitian space of signature `s` acts.

In finite coordinates `x_f = α z` for a finite adele `α`, the finite datum of `t` becomes the
finite datum of `α t (conj α)` (`TauCeti.finiteHeisenbergDatum_smul_smul`); for `t = ½ j`, this
is the datum `ψ_f (½ j α (conj α) · y* x)` on `𝔸_f^n`.

## Main definitions

* `TauCeti.infiniteHeisenbergDatum ι t s`: the datum `ψ_∞ (t · y* ε_s x)` on `E_∞^ι`.
* `TauCeti.finiteHeisenbergDatum ι t`: the datum `ψ_f (t · y* x)` on `𝔸_f^ι`.
* `TauCeti.adelicHeisenbergDatum ι t s`: the adelic Heisenberg datum `ψ (t · y* ε_s x)` on
  `E_∞^ι × 𝔸_f^ι`.
* `TauCeti.adelicSplitEquiv`: the splitting `𝔸^{n₁} × 𝔸^{n₂} ≃ 𝔸^n` of adelic vectors along a
  bijection `e : n₁ ⊕ n₂ ≃ n`.

## Main results

* `TauCeti.GlobalNumberFields.finiteAdeleAddChar_star`,
  `TauCeti.GlobalNumberFields.infiniteAdeleAddChar_star`: the standard characters are invariant
  under conjugation, and
  `TauCeti.GlobalNumberFields.finiteAdeleAddChar_eq_one_of_mem_skewAdjoint`,
  `TauCeti.GlobalNumberFields.infiniteAdeleAddChar_eq_one_of_mem_skewAdjoint`: they are trivial on
  the skew-adjoint adeles (see `TauCeti.NumberTheory.NumberField.CMField.AddChar`).
* `TauCeti.isLocallyConstant_finiteHeisenbergDatum`: the finite datum is jointly locally constant.
* `TauCeti.finiteHeisenbergDatum_smul_smul`: the finite datum in finite coordinates.
* `TauCeti.adelicSplitEquiv_adelicUncurry`: joining adelic `n′ × n₁` and `n′ × n₂` matrices along
  `e : n₁ ⊕ n₂ ≃ n` gives the matrix with their columns side by side, reindexed along `e`.
* `TauCeti.adelicSplitEquiv_sumProdDistrib_adelicUncurry`: joining adelic `n₁ × n′` and `n₂ × n′`
  matrices along `e` gives the matrix with their rows stacked, reindexed along `e`.
* `TauCeti.adelicHeisenbergDatum_adelicSplitEquiv`: if `e` carries the signs `s` to `s₁` followed
  by `s₂`, the adelic datum of `s` along the splitting is the product of those of `s₁` and `s₂`.
* `TauCeti.adelicHeisenbergDatum_adelicMulVec_eq_one`,
  `TauCeti.adelicHeisenbergDatum_adelicMulVec`: for adelic matrices `M`, `N` with
  `N_∞* diag(s) M_∞ = 0` and `N_f* M_f = 0`, the datum `β_s(M u, N v)` is `1`; if instead
  `N_∞* diag(s) M_∞ = diag(σ)` and `N_f* M_f = 1`, it is `β_σ(u, v)`.
* `TauCeti.adelicHeisenbergDatum_adelicUncurry_mul_eq_one`: the datum of the signs
  `(i, k) ↦ s′_i s₀_k` is trivial on adelic matrices `X a` and `X b` through an isotropic `X`.

## Provenance

The adelic Heisenberg datum corresponds to `New.adelicHeisenberg` in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Weil/Construction/WeilData.lean`. The construction here, through the Heisenberg datum of
a skew-hermitian matrix and the conjugation invariance of the standard characters, was written
independently. The trivial datum along isotropic directions is used for the periodicity of the
terms in `New.Exchange.hasSum_constTermAt` in `src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from grh-lean).

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Matrix
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace TauCeti

open GlobalNumberFields

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-! ### The infinite and finite data -/

/-- The Heisenberg datum `β (x, y) = ψ_∞ (t · y* ε_s x)` on `E_∞^ι` of a skew-adjoint infinite
adele `t` and signs `s`, with `ε_s = diag(s)`. -/
def infiniteHeisenbergDatum (t : InfiniteAdeleRing E) (ht : t ∈ skewAdjoint (InfiniteAdeleRing E))
    (s : ι → ℤˣ) : HeisenbergDatum (ι → InfiniteAdeleRing E) :=
  HeisenbergDatum.ofSkewHermitian (infiniteAdeleAddChar E) continuous_infiniteAdeleAddChar
    (fun _ ↦ infiniteAdeleAddChar_eq_one_of_mem_skewAdjoint)
    (t • diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E))
    ((isHermitian_iff_isSelfAdjoint.1 (isHermitian_diagonal_of_self_adjoint _
      (funext fun i ↦ IsSelfAdjoint.intCast (s i : ℤ)))).smul_mem_skewAdjoint ht)

variable {ι}

@[simp]
theorem infiniteHeisenbergDatum_apply (t : InfiniteAdeleRing E)
    (ht : t ∈ skewAdjoint (InfiniteAdeleRing E)) (s : ι → ℤˣ) (x y : ι → InfiniteAdeleRing E) :
    infiniteHeisenbergDatum ι t ht s x y =
      infiniteAdeleAddChar E (t * (star y ⬝ᵥ diagonal (fun i ↦ ((s i : ℤ) : _)) *ᵥ x)) := by
  rw [infiniteHeisenbergDatum, HeisenbergDatum.ofSkewHermitian_apply, smul_mulVec,
    dotProduct_smul, smul_eq_mul]

variable (ι) in
/-- The Heisenberg datum `β (x, y) = ψ_f (t · y* x)` on `𝔸_f^ι` of a skew-adjoint finite adele
`t`. -/
def finiteHeisenbergDatum (t : 𝔸ᶠ[E]) (ht : t ∈ skewAdjoint 𝔸ᶠ[E]) :
    HeisenbergDatum (ι → 𝔸ᶠ[E]) :=
  HeisenbergDatum.ofSkewHermitian (finiteAdeleAddChar E) continuous_finiteAdeleAddChar
    (fun _ ↦ finiteAdeleAddChar_eq_one_of_mem_skewAdjoint) (t • 1)
    (IsSelfAdjoint.one _ |>.smul_mem_skewAdjoint ht)

@[simp]
theorem finiteHeisenbergDatum_apply (t : 𝔸ᶠ[E]) (ht : t ∈ skewAdjoint 𝔸ᶠ[E])
    (x y : ι → 𝔸ᶠ[E]) :
    finiteHeisenbergDatum ι t ht x y = finiteAdeleAddChar E (t * (star y ⬝ᵥ x)) := by
  rw [finiteHeisenbergDatum, HeisenbergDatum.ofSkewHermitian_apply, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- The finite Heisenberg datum is jointly locally constant in its two arguments. -/
theorem isLocallyConstant_finiteHeisenbergDatum (t : 𝔸ᶠ[E]) (ht : t ∈ skewAdjoint 𝔸ᶠ[E]) :
    IsLocallyConstant fun p : (ι → 𝔸ᶠ[E]) × (ι → 𝔸ᶠ[E]) ↦
      finiteHeisenbergDatum ι t ht p.1 p.2 := by
  simp only [finiteHeisenbergDatum_apply]
  have h : Continuous (fun p : (ι → 𝔸ᶠ[E]) × (ι → 𝔸ᶠ[E]) ↦ t * (star p.2 ⬝ᵥ p.1)) :=
    continuous_const.mul (continuous_snd.star.dotProduct continuous_fst)
  exact (isLocallyConstant_finiteAdeleAddChar.comp_continuous h).comp ((↑) : Circle → ℂ)

/-- In finite coordinates `x = c z`, the finite datum of `t` is the finite datum of
`c t (conj c)`: `β_t (c x, c y) = β_{c t (conj c)} (x, y)`. -/
theorem finiteHeisenbergDatum_smul_smul (t : 𝔸ᶠ[E]) (ht : t ∈ skewAdjoint 𝔸ᶠ[E]) (c : 𝔸ᶠ[E])
    (x y : ι → 𝔸ᶠ[E]) :
    finiteHeisenbergDatum ι t ht (c • x) (c • y) =
      finiteHeisenbergDatum ι (c * t * star c) (skewAdjoint.conjugate ht c) x y := by
  rw [finiteHeisenbergDatum_apply, finiteHeisenbergDatum_apply, star_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  congr 2
  ring

/-! ### The adelic Heisenberg datum -/

variable (ι) in
/-- The **adelic Heisenberg datum** of signature `s` attached to `t ∈ E` with `conj t = -t`: the
Heisenberg datum `β_s (x, y) = ψ (t · y* ε_s x)` on `𝔸^ι = E_∞^ι × 𝔸_f^ι`, where `ψ` is the
standard character of the adeles and `ε_s` is `diag(s)` at the infinite places and `1` at the
finite places. It is the product of the infinite datum and the finite datum of `t`. For a purely
imaginary `j ∈ E`, the datum `ψ (½ j · y* ε_s x)` is the case `t = ½ j`. -/
def adelicHeisenbergDatum (t : E) (ht : t ∈ skewAdjoint E) (s : ι → ℤˣ) :
    HeisenbergDatum ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :=
  (infiniteHeisenbergDatum ι (algebraMap E _ t) (algebraMap_mem_skewAdjoint ht) s).prod
    (finiteHeisenbergDatum ι (algebraMap E _ t) (algebraMap_mem_skewAdjoint ht))

/-- The adelic Heisenberg datum is the product of the infinite and the finite datum. -/
theorem adelicHeisenbergDatum_eq_prod (t : E) (ht : t ∈ skewAdjoint E) (s : ι → ℤˣ) :
    adelicHeisenbergDatum ι t ht s =
      (infiniteHeisenbergDatum ι (algebraMap E _ t) (algebraMap_mem_skewAdjoint ht) s).prod
        (finiteHeisenbergDatum ι (algebraMap E _ t) (algebraMap_mem_skewAdjoint ht)) := by
  rw [adelicHeisenbergDatum]

@[simp]
theorem adelicHeisenbergDatum_apply (t : E) (ht : t ∈ skewAdjoint E) (s : ι → ℤˣ)
    (x y : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum ι t ht s x y =
      infiniteAdeleAddChar E (algebraMap E _ t *
        (star y.1 ⬝ᵥ diagonal (fun i ↦ ((s i : ℤ) : _)) *ᵥ x.1)) *
      finiteAdeleAddChar E (algebraMap E _ t * (star y.2 ⬝ᵥ x.2)) := by
  rw [adelicHeisenbergDatum_eq_prod, HeisenbergDatum.prod_apply, infiniteHeisenbergDatum_apply,
    finiteHeisenbergDatum_apply]

/-! ### The adelic datum along a splitting -/

section Split

variable {n n₁ n₂ : Type*}

section Equiv

omit [IsCMField E]

variable (E) (e : n₁ ⊕ n₂ ≃ n)

/-- The splitting `𝔸^{n₁} × 𝔸^{n₂} ≃ 𝔸^n` of adelic vectors along `e : n₁ ⊕ n₂ ≃ n`, in the
infinite and finite components: the coordinate at `e (inl i)` is that of the first part at `i`,
and the coordinate at `e (inr i)` is that of the second part at `i`. -/
def adelicSplitEquiv :
    ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) × ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])) ≃ₜ+
      (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) :=
  ((ContinuousLinearEquiv.prodProdProdComm ℤ _ _ _ _).trans
    (((ContinuousLinearEquiv.sumPiEquivProdPi ℤ n₁ n₂ fun _ ↦ InfiniteAdeleRing E).symm.trans
      (ContinuousLinearEquiv.piCongrLeft ℤ (fun _ ↦ InfiniteAdeleRing E) e)).prodCongr
      ((ContinuousLinearEquiv.sumPiEquivProdPi ℤ n₁ n₂ fun _ ↦ 𝔸ᶠ[E]).symm.trans
        (ContinuousLinearEquiv.piCongrLeft ℤ (fun _ ↦ 𝔸ᶠ[E]) e)))).toContinuousAddEquiv

@[simp]
theorem adelicSplitEquiv_apply
    (x : ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ×
      ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E]))) :
    adelicSplitEquiv E e x = (Sum.elim x.1.1 x.2.1 ∘ e.symm, Sum.elim x.1.2 x.2.2 ∘ e.symm) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    obtain ⟨j | j, rfl⟩ := e.surjective i <;>
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;>
    exact Equiv.piCongrLeft_apply_apply (P := fun _ ↦ _) e _ _

@[simp]
theorem adelicSplitEquiv_symm_apply (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    (adelicSplitEquiv E e).symm x =
      ((x.1 ∘ e ∘ Sum.inl, x.2 ∘ e ∘ Sum.inl), (x.1 ∘ e ∘ Sum.inr, x.2 ∘ e ∘ Sum.inr)) :=
  (rfl)

/-- Joining adelic `n′ × n₁` and `n′ × n₂` matrices, read as vectors, along
`(n′ × n₁) ⊕ (n′ × n₂) ≃ n′ × (n₁ ⊕ n₂) ≃ n′ × n` for `e : n₁ ⊕ n₂ ≃ n` gives the vector of the
matrix with their columns side by side, reindexed along `e`. -/
theorem adelicSplitEquiv_adelicUncurry {n' : Type*}
    (A : Matrix n' n₁ (InfiniteAdeleRing E) × Matrix n' n₁ 𝔸ᶠ[E])
    (C : Matrix n' n₂ (InfiniteAdeleRing E) × Matrix n' n₂ 𝔸ᶠ[E]) :
    adelicSplitEquiv E ((Equiv.prodSumDistrib n' n₁ n₂).symm.trans
        ((Equiv.refl n').prodCongr e))
        (adelicUncurry E n' n₁ A, adelicUncurry E n' n₂ C) =
      adelicUncurry E n' n ((fromCols A.1 C.1).submatrix id e.symm,
        (fromCols A.2 C.2).submatrix id e.symm) := by
  ext q <;> obtain ⟨i, j⟩ := q <;> obtain ⟨j | j, rfl⟩ := e.surjective j <;>
    simp [adelicUncurry_apply, Matrix.vec]

/-- Joining adelic `n₁ × n′` and `n₂ × n′` matrices, read as vectors, along
`(n₁ × n′) ⊕ (n₂ × n′) ≃ (n₁ ⊕ n₂) × n′ ≃ n × n′` for `e : n₁ ⊕ n₂ ≃ n` gives the vector of the
matrix with their rows stacked, reindexed along `e`. -/
theorem adelicSplitEquiv_sumProdDistrib_adelicUncurry {n' : Type*}
    (A : Matrix n₁ n' (InfiniteAdeleRing E) × Matrix n₁ n' 𝔸ᶠ[E])
    (C : Matrix n₂ n' (InfiniteAdeleRing E) × Matrix n₂ n' 𝔸ᶠ[E]) :
    adelicSplitEquiv E ((Equiv.sumProdDistrib n₁ n₂ n').symm.trans
        (e.prodCongr (Equiv.refl n')))
        (adelicUncurry E n₁ n' A, adelicUncurry E n₂ n' C) =
      adelicUncurry E n n' ((fromRows A.1 C.1).submatrix e.symm id,
        (fromRows A.2 C.2).submatrix e.symm id) := by
  ext q <;> obtain ⟨i, j⟩ := q <;> obtain ⟨i | i, rfl⟩ := e.surjective i <;>
    simp [adelicUncurry_apply, Matrix.vec]

end Equiv

variable [Fintype n] [Fintype n₁] [Fintype n₂] [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂]
  {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n}

/-- **The adelic Heisenberg datum along a splitting.** If `e : n₁ ⊕ n₂ ≃ n` carries the signs
`s` to `s₁` followed by `s₂`, then along the splitting of adelic vectors the adelic datum of
the signs `s` is the product of those of `s₁` and `s₂`. -/
theorem adelicHeisenbergDatum_adelicSplitEquiv (t : E) (ht : t ∈ skewAdjoint E)
    (hs : s ∘ e = Sum.elim s₁ s₂)
    (x y : ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ×
      ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E]))) :
    adelicHeisenbergDatum n t ht s (adelicSplitEquiv E e x) (adelicSplitEquiv E e y) =
      adelicHeisenbergDatum n₁ t ht s₁ x.1 y.1 * adelicHeisenbergDatum n₂ t ht s₂ x.2 y.2 := by
  have h₁ (i : n₁) : s (e (.inl i)) = s₁ i := congrFun hs (.inl i)
  have h₂ (i : n₂) : s (e (.inr i)) = s₂ i := congrFun hs (.inr i)
  simp only [adelicHeisenbergDatum_apply, dotProduct, mulVec_diagonal, ← e.sum_comp,
    Fintype.sum_sum_type, adelicSplitEquiv_apply, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.star_apply, h₁, h₂, mul_add, AddChar.map_add_eq_mul]
  exact mul_mul_mul_comm _ _ _ _

end Split

/-! ### The adelic datum through adelic matrices -/

section MulVec

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The datum `β_s(M u, N v)` through the matrices `N_∞* diag(s) M_∞` and `N_f* M_f`:
it is `ψ_∞(t · v_∞* (N_∞* diag(s) M_∞) u_∞) · ψ_f(t · v_f* (N_f* M_f) u_f)`. -/
private theorem adelicHeisenbergDatum_adelicMulVec_apply {m' : Type*} [Fintype m'] (t : E)
    (ht : t ∈ skewAdjoint E) (s : n → ℤˣ)
    (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E])
    (N : Matrix n m' (InfiniteAdeleRing E) × Matrix n m' 𝔸ᶠ[E])
    (u : (m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E]))
    (v : (m' → InfiniteAdeleRing E) × (m' → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (M.adelicMulVec u) (N.adelicMulVec v) =
      infiniteAdeleAddChar E (algebraMap E _ t *
        (star v.1 ⬝ᵥ (N.1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M.1) *ᵥ u.1)) *
      finiteAdeleAddChar E (algebraMap E _ t * (star v.2 ⬝ᵥ (N.2ᴴ * M.2) *ᵥ u.2)) := by
  rw [adelicHeisenbergDatum_apply, Prod.adelicMulVec_apply, Prod.adelicMulVec_apply,
    star_dotProduct_conjTranspose_mul_mul_mulVec, star_dotProduct_conjTranspose_mul_mulVec]

/-- **Orthogonal adelic matrices**: if `N_∞* diag(s) M_∞ = 0` and `N_f* M_f = 0`, then
`β_s(M u, N v) = 1`. -/
theorem adelicHeisenbergDatum_adelicMulVec_eq_one {m' : Type*} [Fintype m'] (t : E)
    (ht : t ∈ skewAdjoint E) {s : n → ℤˣ} {M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]}
    {N : Matrix n m' (InfiniteAdeleRing E) × Matrix n m' 𝔸ᶠ[E]}
    (h₁ : N.1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M.1 = 0)
    (h₂ : N.2ᴴ * M.2 = 0) (u : (m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E]))
    (v : (m' → InfiniteAdeleRing E) × (m' → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (M.adelicMulVec u) (N.adelicMulVec v) = 1 := by
  rw [adelicHeisenbergDatum_adelicMulVec_apply, h₁, h₂]
  simp

variable [DecidableEq m]

/-- **The adelic datum through adelic matrices**: if `N_∞* diag(s) M_∞ = diag(σ)` and
`N_f* M_f = 1`, then `β_s(M u, N v) = β_σ(u, v)`. -/
theorem adelicHeisenbergDatum_adelicMulVec (t : E) (ht : t ∈ skewAdjoint E) {s : n → ℤˣ}
    {σ : m → ℤˣ} {M N : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]}
    (h₁ : N.1ᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * M.1 =
      diagonal fun i ↦ ((σ i : ℤ) : InfiniteAdeleRing E))
    (h₂ : N.2ᴴ * M.2 = 1) (u v : (m → InfiniteAdeleRing E) × (m → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n t ht s (M.adelicMulVec u) (N.adelicMulVec v) =
      adelicHeisenbergDatum m t ht σ u v := by
  rw [adelicHeisenbergDatum_adelicMulVec_apply, h₁, h₂, one_mulVec, adelicHeisenbergDatum_apply]

/-- The datum `β_1` of the standard signs on `𝔸^n` is invariant under `(u, v) ↦ ((t⁻¹)* u, t v)`
for `t ∈ GL_n(𝔸)`. -/
theorem adelicHeisenbergDatum_adelicMulVec_conjTranspose_inv (c : E) (hc : c ∈ skewAdjoint E)
    (t : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) (u v : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    adelicHeisenbergDatum n c hc 1 (((↑t.1⁻¹ : Matrix n n (InfiniteAdeleRing E))ᴴ,
        (↑t.2⁻¹ : Matrix n n 𝔸ᶠ[E])ᴴ).adelicMulVec u)
      (Prod.adelicMulVec ((↑t.1 : Matrix n n (InfiniteAdeleRing E)), (↑t.2 : Matrix n n 𝔸ᶠ[E])) v) =
      adelicHeisenbergDatum n c hc 1 u v := by
  refine adelicHeisenbergDatum_adelicMulVec c hc ?_ ?_ u v
  · simp [← conjTranspose_mul]
  · simp [← conjTranspose_mul]

end MulVec

section Uncurry

open scoped Kronecker

variable {n₀ n' p : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ}

/-- The adelic Heisenberg datum of the signs `(i, k) ↦ s′_i s₀_k` is trivial on two adelic
`n′ × n₀` matrices `X a` and `X b` through a common adelic `n′ × p` matrix `X` with
`X* diag(s′) X = 0` at the infinite places and `X* X = 0` at the finite places. -/
theorem adelicHeisenbergDatum_adelicUncurry_mul_eq_one (t : E) (ht : t ∈ skewAdjoint E)
    {X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]}
    (hX₁ : X.1ᴴ * diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1 = 0)
    (hX₂ : X.2ᴴ * X.2 = 0) (a b : Matrix p n₀ (InfiniteAdeleRing E) × Matrix p n₀ 𝔸ᶠ[E]) :
    adelicHeisenbergDatum (n' × n₀) t ht (pairSigns s' s₀)
      (adelicUncurry E n' n₀ (X.1 * a.1, X.2 * a.2))
      (adelicUncurry E n' n₀ (X.1 * b.1, X.2 * b.2)) = 1 := by
  -- Left multiplication by `X` is the Kronecker product `X ⊗ 1`, which is isotropic.
  rw [adelicUncurry_mul, adelicUncurry_mul]
  refine adelicHeisenbergDatum_adelicMulVec_eq_one _ _ ?_ ?_ _ _
  · simp [diagonal_pairSigns, conjTranspose_kronecker, ← mul_kronecker_mul, hX₁]
  · simp [conjTranspose_kronecker, ← mul_kronecker_mul, hX₂]

end Uncurry

end TauCeti
