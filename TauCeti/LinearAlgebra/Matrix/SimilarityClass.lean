/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Polynomial.Module.AEval
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.End.Invariant
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Algebra.Group.Semiconj
import TauCeti.Algebra.Polynomial.Module.AEval
import TauCeti.LinearAlgebra.BilinearForm.PolynomialQuotient
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Similarity classes of square matrices of all sizes

A *similarity class* over a field `k` is a size `n` together with a conjugacy class of
`n × n` matrices over `k` under `GL_n(k)`. Every endomorphism `g` of a finite-dimensional
`k`-vector space `V`, invertible or not, has a similarity class `ofEnd g`, its matrix in any
basis; two endomorphisms have the same class exactly when a linear isomorphism intertwines them.
These classes index the class functions on all square matrices of the Hall algebra
(`TauCeti.HallAlgebra`).

## Main definitions

* `TauCeti.SimilarityClass k`: the similarity classes of square matrices over `k` of all sizes,
  as `Σ n, ConjClasses (Matrix (Fin n) (Fin n) k)`.
* `TauCeti.SimilarityClass.ofEnd g`: the class of an endomorphism `g`.
* `TauCeti.SimilarityClass.rep c`: a chosen endomorphism of `Fin c.dim → k` in the class `c`.
* `TauCeti.SimilarityClass.charpoly c`: the characteristic polynomial of a class.
* `TauCeti.SimilarityClass.map σ`: entrywise transport `SimilarityClass k₁ ≃ SimilarityClass k₂`
  along a field isomorphism `σ : k₁ ≃+* k₂`.

## Main results

* `TauCeti.SimilarityClass.ofEnd_eq_iff`: two endomorphisms have the same class if and only if a
  linear isomorphism intertwines them.
* `TauCeti.SimilarityClass.ofEnd_toLin'_leftMulMatrix`: the left-multiplication matrix
  `Algebra.leftMulMatrix b x` in a finite basis has the same similarity class as
  `Algebra.lmul k L x`.
* `TauCeti.SimilarityClass.ofEnd_prodMap_congr`, `TauCeti.SimilarityClass.ofEnd_prodMap_comm`,
  `TauCeti.SimilarityClass.ofEnd_prodMap_rep_left`,
  `TauCeti.SimilarityClass.ofEnd_prodMap_rep_right`,
  `TauCeti.SimilarityClass.ofEnd_prodMap_mulLeft_cons`: direct sums of endomorphisms respect
  similarity classes, commute, absorb chosen representatives, and combine left multiplications along
  `Fin.cons`.
* `TauCeti.SimilarityClass.ofEnd_invtRestrict_eq_of_injective`,
  `TauCeti.SimilarityClass.ofEnd_invtQuot_eq_of_surjective`: classes of the endomorphisms induced
  on invariant subspaces and quotients (`Module.End.invtRestrict`, `Module.End.invtQuot`), computed
  through an injective or surjective intertwining map.
* `TauCeti.SimilarityClass.ofEnd_invtQuot_invtRestrict_comap_mkQ`: for invariant subspaces
  `U ≤ W`, the class of `g` on `W ⧸ U` computed in `V ⧸ U` (third isomorphism theorem).
* `TauCeti.SimilarityClass.ofEnd_dualMap`: every endomorphism of a finite-dimensional vector
  space is similar to its transpose. The proof identifies `V` with a product of cyclic
  `k[X]`-modules `k[X] ⧸ (p)` and each of these with its dual through a nondegenerate form
  `(x, y) ↦ L (x * y)` (`Ideal.exists_nondegenerate_mul_form`).
* `TauCeti.SimilarityClass.ofEnd_invtRestrict_dualAnnihilator`,
  `TauCeti.SimilarityClass.ofEnd_invtQuot_dualAnnihilator`: the transpose of `g` on the annihilator
  of an invariant subspace `W`, and on the quotient by it, has the class of `g` on `V ⧸ W`, and on
  `W`.
* `TauCeti.SimilarityClass.ofEnd_toLin'_fromBlocks`: a block upper triangular matrix has the
  class of the corresponding block map `Module.End.blockTriangular`.
* `TauCeti.SimilarityClass.isConj_of_ofEnd_toLin'_eq`: invertible matrices of the same class are
  conjugate in `GL n k`.
* `TauCeti.isConj_matrix_iff_nonempty_linearEquiv`: over a commutative semiring `R`, two
  matrices are conjugate exactly when their `R[X]`-modules are isomorphic.
* `Matrix.isConj_transpose`: every square matrix over a field is conjugate to its transpose;
  `Matrix.GeneralLinearGroup.isConj_transpose` is the same statement in the general linear group.
* `TauCeti.SimilarityClass.ofEnd_blockTriangular_of_isSemisimple`: a semisimple block triangular
  map is similar to its block diagonal part.
* `TauCeti.SimilarityClass.ofEnd_blockTriangular_eq_of_sylvester`: on a Fitting component
  `C = ker T` of `g`, a block triangular map with diagonal blocks `g|_C` and `g|_{V / C}` whose
  corner `x` is `g|_C ∘ y - y ∘ g|_{V / C}` for some `y` is similar to `g`; by
  `Module.End.exists_sylvester_eq` every corner has this form.
* `TauCeti.SimilarityClass.map_mk`, `TauCeti.SimilarityClass.dim_map`,
  `TauCeti.SimilarityClass.map_refl`, `TauCeti.SimilarityClass.map_trans`,
  `TauCeti.SimilarityClass.map_symm`, `TauCeti.SimilarityClass.map_ofEnd_of_semilinear`,
  `TauCeti.SimilarityClass.map_ofEnd_mulVecLin`,
  `TauCeti.SimilarityClass.map_ofEnd_invtRestrict`,
  `TauCeti.SimilarityClass.map_ofEnd_invtQuot`: functoriality of `SimilarityClass.map` and
  compatibility with semilinearly intertwined endomorphisms, invariant restrictions, and
  invariant quotients.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447, §1.
* The similarity classes `New.SimClass`, `New.simClassOf`, `New.SimClass.charpoly`, and the lemmas
  `New.simClassOf_eq_iff`, `New.simClassOf_endOnSub`, `New.simClassOf_endOnQuot`,
  `New.simClassOf_endOnSub_comap`, `New.simClassOf_endOnQuot_comap` and
  `New.simClassOf_eq_dualMap` of
  `src/Lib/LocalGL/Green/HallAlgebra.lean` in grh-lean (https://github.com/lsernau/grh-lean,
  Apache 2.0, Copyright 2026 Anthropic PBC), here with `Mathlib`'s `ConjClasses` of matrices as
  the carrier.
* Adapted from grh-lean as above: `New.simClassOf_submatrix` in
  `src/Lib/LocalGL/Green/HallAlgebra.lean`.
* Adapted from grh-lean as above: the similarity of a semisimple block triangular map with its
  block diagonal part from `src/Lib/LocalGL/Green/CuspidalFunctions.lean`, here proved with an
  invariant complement of the first summand rather than with a projection.
* Adapted from the same file: the conjugation of a block triangular map to `g` through a solution
  of the Sylvester equation on a Fitting component, from the proof of
  `New.Hall.IsCuspidal.exists_charpoly_eq_pow`, here with `Submodule.liftQ` instead of
  `quotKerEquivRange`.
* Adapted from grh-lean as above (commit `72fead102f663d5c7a407964a13dc0cf9d977207`):
  `simClassOf_prodMap_mulLeft` in `src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean`, for
  `ofEnd_prodMap_mulLeft_cons` and the accompanying `ofEnd_prodMap` helper lemmas.
* Adapted from grh-lean as above (commit `72fead102f663d5c7a407964a13dc0cf9d977207`):
  `New.evalGL_labelChar_map` in `src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean`,
  extracting `SimilarityClass.map` and its semilinear-intertwining and invariant-subspace
  functoriality lemmas for arbitrary field isomorphisms `σ : k₁ ≃+* k₂`.
-/

public section

open Module Polynomial

namespace TauCeti

/-- The similarity classes of square matrices over `k` of all sizes, invertible or not: a size
`n` with a conjugacy class of `n × n` matrices under `GL_n(k)`. -/
abbrev SimilarityClass (k : Type*) [Field k] : Type _ :=
  Σ n : ℕ, ConjClasses (Matrix (Fin n) (Fin n) k)

namespace SimilarityClass

variable {k : Type*} [Field k]

/-- The size of the matrices in a similarity class. -/
abbrev dim (c : SimilarityClass k) : ℕ := c.1

section OfEnd

variable {V V' : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module.Finite k V']

/-- The similarity class of an endomorphism `g` of a finite-dimensional vector space: the class of
its matrix in a basis. It does not depend on the basis (`ofEnd_eq_mk_toMatrix`). -/
noncomputable def ofEnd (g : Module.End k V) : SimilarityClass k :=
  ⟨finrank k V, .mk (LinearMap.toMatrix (finBasis k V) (finBasis k V) g)⟩

/-- The class of an endomorphism of `V` has size `finrank k V`. -/
@[simp]
theorem dim_ofEnd (g : Module.End k V) : (ofEnd g).dim = finrank k V :=
  (rfl)

/-- The class of `g` is the conjugacy class of the matrix of `g` in any basis. -/
theorem ofEnd_eq_mk_toMatrix {n : ℕ} (b : Basis (Fin n) k V) (g : Module.End k V) :
    ofEnd g = ⟨n, .mk (LinearMap.toMatrix b b g)⟩ := by
  obtain rfl : finrank k V = n := by simpa using finrank_eq_card_basis b
  refine Sigma.ext rfl (heq_of_eq (ConjClasses.mk_eq_mk_iff_isConj.2 ?_))
  -- The change of basis matrices conjugate one matrix of `g` into the other.
  refine ⟨⟨b.toMatrix (finBasis k V), (finBasis k V).toMatrix b, ?_, ?_⟩, ?_⟩
  · exact Basis.toMatrix_mul_toMatrix_flip _ _
  · exact Basis.toMatrix_mul_toMatrix_flip _ _
  · rw [SemiconjBy, Units.val_mk,
      ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b (finBasis k V) b (finBasis k V)]
    simp

/-- The class of the endomorphism `toLin' M` of `Fin n → k` is the conjugacy class of `M`. -/
theorem ofEnd_toLin' {n : ℕ} (M : Matrix (Fin n) (Fin n) k) :
    ofEnd (Matrix.toLin' M) = ⟨n, .mk M⟩ := by
  rw [ofEnd_eq_mk_toMatrix (Pi.basisFun k (Fin n)), LinearMap.toMatrix_eq_toMatrix',
    Matrix.toLin'_apply', Matrix.toMatrix'_mulVecLin]

/-- The class of the endomorphism `M.mulVecLin` of `Fin n → k` is the conjugacy class of `M`. -/
@[simp]
theorem ofEnd_mulVecLin {n : ℕ} (M : Matrix (Fin n) (Fin n) k) :
    ofEnd M.mulVecLin = ⟨n, .mk M⟩ :=
  ofEnd_toLin' M

/-- Endomorphisms intertwined by a linear isomorphism have the same class. -/
theorem ofEnd_eq_of_apply_eq {g : Module.End k V} {g' : Module.End k V'} (e : V ≃ₗ[k] V')
    (he : ∀ x, e (g x) = g' (e x)) : ofEnd g = ofEnd g' := by
  -- In the basis of `V` transported from a basis of `V'`, `g` has the matrix of `g'`.
  let b' := (finBasis k V').reindex (finCongr e.finrank_eq.symm)
  rw [ofEnd_eq_mk_toMatrix (b'.map e.symm), ofEnd_eq_mk_toMatrix b']
  congr 2
  ext i j
  simp [LinearMap.toMatrix_apply, he]

/-- The class of `e.conj g` is the class of `g`. -/
@[simp]
theorem ofEnd_conj (e : V ≃ₗ[k] V') (g : Module.End k V) : ofEnd (e.conj g) = ofEnd g :=
  (ofEnd_eq_of_apply_eq e (by simp)).symm

/-- Two endomorphisms have the same similarity class if and only if a linear isomorphism
intertwines them. -/
theorem ofEnd_eq_iff {g : Module.End k V} {g' : Module.End k V'} :
    ofEnd g = ofEnd g' ↔ ∃ e : V ≃ₗ[k] V', ∀ x, e (g x) = g' (e x) := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ↦ ofEnd_eq_of_apply_eq e he⟩
  -- Write both classes with matrices of the same size; a conjugating matrix gives `e`.
  have hdim : finrank k V = finrank k V' := by simpa using congrArg dim h
  let b := finBasis k V
  let b' := (finBasis k V').reindex (finCongr hdim.symm)
  rw [ofEnd_eq_mk_toMatrix b, ofEnd_eq_mk_toMatrix b', Sigma.mk.inj_iff] at h
  obtain ⟨P, hP⟩ := ConjClasses.mk_eq_mk_iff_isConj.1 (eq_of_heq h.2)
  let e : V ≃ₗ[k] V' :=
    { Matrix.toLin b b' P with
      invFun := Matrix.toLin b' b ↑P⁻¹
      left_inv x := by
        simp [← LinearMap.comp_apply, ← Matrix.toLin_mul]
      right_inv x := by
        simp [← LinearMap.comp_apply, ← Matrix.toLin_mul] }
  refine ⟨e, fun x ↦ ?_⟩
  have hcomp : Matrix.toLin b b' P ∘ₗ g = g' ∘ₗ Matrix.toLin b b' P := by
    apply (LinearMap.toMatrix b b').injective
    rw [LinearMap.toMatrix_comp b b b', LinearMap.toMatrix_comp b b' b', LinearMap.toMatrix_toLin]
    exact hP
  exact LinearMap.congr_fun hcomp x

/-- Identity endomorphisms of finite-dimensional spaces of equal dimension have the same
similarity class. -/
theorem ofEnd_one_eq_ofEnd_one (h : finrank k V = finrank k V') :
    ofEnd (1 : Module.End k V) = ofEnd (1 : Module.End k V') :=
  ofEnd_eq_of_apply_eq (LinearEquiv.ofFinrankEq V V' h) fun _ ↦ rfl

/-- The similarity class of `LinearMap.id` is the identity class `ofEnd 1`. -/
@[simp]
theorem ofEnd_id : ofEnd (LinearMap.id : Module.End k V) = ofEnd (1 : Module.End k V) :=
  rfl

/-- Endomorphisms of a zero-dimensional space all have the same class. -/
theorem ofEnd_eq_of_finrank_eq_zero {g : Module.End k V} {g' : Module.End k V'}
    (h : finrank k V = 0) (h' : finrank k V' = 0) : ofEnd g = ofEnd g' := by
  have := finrank_zero_iff.1 h
  have := finrank_zero_iff.1 h'
  exact ofEnd_eq_of_apply_eq (LinearEquiv.ofSubsingleton V V') (fun _ ↦ Subsingleton.elim _ _)

/-- Expressing left multiplication by `x : L` in a finite `k`-basis `b : Module.Basis ι k L` via
`Algebra.leftMulMatrix b` preserves its similarity class. -/
theorem ofEnd_toLin'_leftMulMatrix {L ι : Type*} [Ring L] [Algebra k L] [Module.Finite k L]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k L) (x : L) :
    ofEnd (Matrix.toLin' (Algebra.leftMulMatrix b x)) = ofEnd (Algebra.lmul k L x) :=
  ofEnd_eq_of_apply_eq b.equivFun.symm fun v ↦ b.equivFun.injective <| by
    have hv : (b.repr (b.equivFun.symm v) : ι → k) = v :=
      funext fun j ↦ by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [LinearEquiv.apply_symm_apply]; ext i
    rw [Module.Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b b, hv,
      Algebra.leftMulMatrix_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply]

/-- Direct sum of endomorphisms respects similarity classes. -/
theorem ofEnd_prodMap_congr {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    [AddCommGroup W₁] [Module k W₁] [FiniteDimensional k W₁]
    [AddCommGroup W₂] [Module k W₂] [FiniteDimensional k W₂]
    {f₁ : Module.End k V₁} {f₂ : Module.End k V₂} {g₁ : Module.End k W₁} {g₂ : Module.End k W₂}
    (hf : ofEnd f₁ = ofEnd f₂) (hg : ofEnd g₁ = ofEnd g₂) :
    ofEnd (f₁.prodMap g₁) = ofEnd (f₂.prodMap g₂) := by
  obtain ⟨e₁, he₁⟩ := ofEnd_eq_iff.mp hf
  obtain ⟨e₂, he₂⟩ := ofEnd_eq_iff.mp hg
  exact ofEnd_eq_of_apply_eq (e₁.prodCongr e₂) fun ⟨v, w⟩ ↦ by
    simp only [LinearEquiv.prodCongr_apply, LinearMap.prodMap_apply, he₁, he₂]

/-- Swapping the factors of a direct sum of endomorphisms does not change the similarity class. -/
theorem ofEnd_prodMap_comm {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (f : Module.End k V) (g : Module.End k W) :
    ofEnd (f.prodMap g) = ofEnd (g.prodMap f) :=
  ofEnd_eq_of_apply_eq (LinearEquiv.prodComm k V W) fun ⟨_, _⟩ ↦ rfl

/-- The direct sum of left multiplication by `a₀` on `A 0` and componentwise left multiplication
by `a` on `∀ j : Fin b, A j.succ` has the same similarity class as componentwise left
multiplication by `Fin.cons a₀ a` on `∀ j : Fin (b + 1), A j`. -/
theorem ofEnd_prodMap_mulLeft_cons {b : ℕ} (A : Fin (b + 1) → Type*)
    [∀ j, Ring (A j)] [∀ j, Algebra k (A j)] [∀ j, FiniteDimensional k (A j)]
    (a₀ : A 0) (a : ∀ j : Fin b, A j.succ) :
    ofEnd ((LinearMap.mulLeft k a₀).prodMap (LinearMap.mulLeft k a)) =
      ofEnd (LinearMap.mulLeft k (Fin.cons a₀ a)) :=
  ofEnd_eq_of_apply_eq (Fin.consLinearEquiv k A) fun ⟨_, _⟩ ↦ by
    ext j; cases j using Fin.cases <;> simp

end OfEnd

/-- A chosen endomorphism of `Fin c.dim → k` in the class `c`. -/
noncomputable def rep (c : SimilarityClass k) : Module.End k (Fin c.dim → k) :=
  Matrix.toLin' (Classical.choose (ConjClasses.exists_rep c.2))

/-- The chosen endomorphism `c.rep` lies in the class `c`. -/
@[simp]
theorem ofEnd_rep (c : SimilarityClass k) : ofEnd c.rep = c := by
  rw [rep, ofEnd_toLin', Classical.choose_spec (ConjClasses.exists_rep c.2)]

/-- Replacing the left factor of a direct sum by its chosen representative does not change the
similarity class. -/
@[simp]
theorem ofEnd_prodMap_rep_left {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (f : Module.End k V) (g : Module.End k W) :
    ofEnd ((ofEnd f).rep.prodMap g) = ofEnd (f.prodMap g) :=
  ofEnd_prodMap_congr (ofEnd_rep (ofEnd f)) rfl

/-- Replacing the right factor of a direct sum by its chosen representative does not change the
similarity class. -/
@[simp]
theorem ofEnd_prodMap_rep_right {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (f : Module.End k V) (g : Module.End k W) :
    ofEnd (f.prodMap (ofEnd g).rep) = ofEnd (f.prodMap g) :=
  ofEnd_prodMap_congr rfl (ofEnd_rep (ofEnd g))

/-- The chosen representative of the class of `g` is the identity exactly when `g` is. -/
@[simp]
theorem rep_ofEnd_eq_one_iff {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {g : Module.End k V} : (ofEnd g).rep = 1 ↔ g = 1 :=
  let ⟨e, he⟩ := ofEnd_eq_iff.1 (ofEnd_rep (ofEnd g))
  ⟨fun h ↦ LinearMap.ext fun x ↦ by simpa [h] using (he (e.symm x)).symm,
    fun h ↦ LinearMap.ext fun y ↦ e.injective (by simpa [h] using he y)⟩

/-- Two classes of size `0` are equal. -/
theorem eq_of_dim_eq_zero {c c' : SimilarityClass k} (h : c.dim = 0) (h' : c'.dim = 0) :
    c = c' := by
  rw [← ofEnd_rep c, ← ofEnd_rep c']
  exact ofEnd_eq_of_finrank_eq_zero (by simpa using h) (by simpa using h')

/-- The characteristic polynomial of the matrices in a similarity class. -/
noncomputable def charpoly (c : SimilarityClass k) : k[X] :=
  c.rep.charpoly

/-- The characteristic polynomial of the class of `g` is that of `g`. -/
@[simp]
theorem charpoly_ofEnd {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (g : Module.End k V) : (ofEnd g).charpoly = g.charpoly := by
  obtain ⟨e, he⟩ := ofEnd_eq_iff.1 (ofEnd_rep (ofEnd g))
  have : e.conj (ofEnd g).rep = g := by
    ext x
    simp [LinearEquiv.conj_apply, he]
  rw [charpoly]
  conv_rhs => rw [← this]
  exact (LinearEquiv.charpoly_conj e _).symm

/-! ### Classes on invariant subspaces and quotients -/

section Invariant

variable {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  {g : Module.End k V} {g' : Module.End k V'}

variable [Module.Finite k V] [Module.Finite k V']

/-- If `p` is surjective with kernel `W` and intertwines `g` with `g'`, then `g` induces on `V ⧸ W`
an endomorphism of the class of `g'`. -/
theorem ofEnd_invtQuot_eq_of_surjective (p : V →ₗ[k] V') (hp : ∀ x, p (g x) = g' (p x))
    {W : Submodule k V} (hW : W ∈ g.invtSubmodule) (h_surj : Function.Surjective p)
    (h_ker : LinearMap.ker p = W) : ofEnd (g.invtQuot hW) = ofEnd g' := by
  -- `p` induces an isomorphism `V ⧸ W ≃ V'`, which sends the class of `v` to `p v`.
  refine ofEnd_eq_of_apply_eq
    (Submodule.quotEquivOfEq W _ h_ker.symm ≪≫ₗ p.quotKerEquivOfSurjective h_surj) fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H v => simpa using hp v

/-- If `p` is injective with image `U` and intertwines `g` with `g'`, then `g'` restricts on `U` to
an endomorphism of the class of `g`. -/
theorem ofEnd_invtRestrict_eq_of_injective (p : V →ₗ[k] V') (hp : ∀ x, p (g x) = g' (p x))
    {U : Submodule k V'} (hU : U ∈ g'.invtSubmodule) (h_inj : Function.Injective p)
    (h_range : LinearMap.range p = U) : ofEnd (g'.invtRestrict hU) = ofEnd g := by
  refine (ofEnd_eq_of_apply_eq (g' := g'.invtRestrict hU)
    (LinearEquiv.ofInjective p h_inj ≪≫ₗ LinearEquiv.ofEq _ _ h_range) fun x ↦ ?_).symm
  exact Subtype.ext (by simpa using hp x)

/-- For an injective map `p` intertwining `g` with `g'`, and a `g'`-invariant subspace `U` in the
image of `p`, the restrictions of `g` to `p⁻¹(U)` and of `g'` to `U` have the same class. -/
theorem ofEnd_invtRestrict_comap (p : V →ₗ[k] V') (hp : ∀ x, p (g x) = g' (p x))
    (h_inj : Function.Injective p) {U : Submodule k V'} (hU : U ∈ g'.invtSubmodule)
    (h_le : U ≤ LinearMap.range p) :
    ofEnd (g.invtRestrict (Submodule.comap_mem_invtSubmodule p hp hU)) =
      ofEnd (g'.invtRestrict hU) :=
  ofEnd_eq_of_apply_eq (Submodule.comap_equiv_self_of_inj_of_le h_inj h_le)
    fun x ↦ Subtype.ext (by simpa using hp x)

/-- For a surjective map `p` intertwining `g` with `g'`, and a `g'`-invariant subspace `U`, the
maps induced by `g` on `V ⧸ p⁻¹(U)` and by `g'` on `V' ⧸ U` have the same class. -/
theorem ofEnd_invtQuot_comap (p : V →ₗ[k] V') (hp : ∀ x, p (g x) = g' (p x))
    (h_surj : Function.Surjective p) {U : Submodule k V'} (hU : U ∈ g'.invtSubmodule) :
    ofEnd (g.invtQuot (Submodule.comap_mem_invtSubmodule p hp hU)) = ofEnd (g'.invtQuot hU) :=
  -- `p` followed by the quotient map is surjective with kernel `p⁻¹(U)`.
  ofEnd_invtQuot_eq_of_surjective (U.mkQ ∘ₗ p) (fun x ↦ by simp [hp]) _
    (U.mkQ_surjective.comp h_surj) (by simp [LinearMap.ker_comp])

/-- For `g`-invariant subspaces `U ≤ W`, with `W` the preimage of a subspace `W'` of `V ⧸ U`, the
map that `g` induces on `W ⧸ U` has the class of the restriction to `W'` of the map induced by
`g` on `V ⧸ U`. -/
theorem ofEnd_invtQuot_invtRestrict_comap_mkQ {U : Submodule k V} (hU : U ∈ g.invtSubmodule)
    {W' : Submodule k (V ⧸ U)} (hW' : W' ∈ (g.invtQuot hU).invtSubmodule) :
    ofEnd ((g.invtRestrict (Submodule.comap_mem_invtSubmodule U.mkQ
        (fun x ↦ (g.invtQuot_mk hU x).symm) hW')).invtQuot
        (Submodule.comap_mem_invtSubmodule (W'.comap U.mkQ).subtype
          (g.coe_invtRestrict_apply _) hU)) =
      ofEnd ((g.invtQuot hU).invtRestrict hW') := by
  -- The quotient map `W → W'` is surjective, with kernel `U ∩ W`.
  let p : W'.comap U.mkQ →ₗ[k] W' := (U.mkQ ∘ₗ (W'.comap U.mkQ).subtype).codRestrict W' (·.prop)
  have hp (y : W'.comap U.mkQ) : (p y : V ⧸ U) = U.mkQ y := rfl
  refine ofEnd_invtQuot_eq_of_surjective (g' := (g.invtQuot hU).invtRestrict hW') p ?_ _ ?_ ?_
  · intro x
    apply Subtype.ext
    rw [Module.End.coe_invtRestrict_apply, hp, hp, Module.End.coe_invtRestrict_apply]
    exact (g.invtQuot_mk hU x.val).symm
  · rintro ⟨y, hy⟩
    obtain ⟨v, rfl⟩ := U.mkQ_surjective y
    exact ⟨⟨v, hy⟩, rfl⟩
  · ext x
    exact Subtype.ext_iff.trans ((hp x).symm ▸ Submodule.Quotient.mk_eq_zero U (x := x.val))

end Invariant

/-! ### Block matrices and block maps -/

section Block

/-- Reindexing the rows and the columns of a square matrix by one bijection does not change its
similarity class. -/
theorem ofEnd_toLin'_submatrix {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : m ≃ n) (M : Matrix n n k) :
    ofEnd (Matrix.toLin' (M.submatrix e e)) = ofEnd (Matrix.toLin' M) :=
  ofEnd_eq_of_apply_eq (LinearEquiv.funCongrLeft k k e.symm) fun x ↦ by
    ext j
    simp [LinearEquiv.funCongrLeft_apply, Matrix.toLin'_apply', Matrix.submatrix_mulVec_equiv,
      LinearMap.funLeft]

/-- The class of a block upper triangular matrix is that of the block map
`(v, w) ↦ (A v + M w, C w)`. -/
theorem ofEnd_toLin'_fromBlocks {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂]
    [DecidableEq n₂] (A : Matrix n₁ n₁ k) (M : Matrix n₁ n₂ k) (C : Matrix n₂ n₂ k) :
    ofEnd (Matrix.toLin' (Matrix.fromBlocks A M 0 C)) =
      ofEnd (Module.End.blockTriangular (Matrix.toLin' A) (Matrix.toLin' C) (Matrix.toLin' M)) :=
  ofEnd_eq_of_apply_eq (LinearEquiv.sumArrowLequivProdArrow n₁ n₂ k k) fun x ↦ by
    -- The two components of `x` are its restrictions to `n₁` and to `n₂`.
    have h₁ (y : n₁ ⊕ n₂ → k) : (LinearEquiv.sumArrowLequivProdArrow n₁ n₂ k k y).1 = y ∘ Sum.inl :=
      funext (LinearEquiv.sumArrowLequivProdArrow_apply_fst y)
    have h₂ (y : n₁ ⊕ n₂ → k) : (LinearEquiv.sumArrowLequivProdArrow n₁ n₂ k k y).2 = y ∘ Sum.inr :=
      funext (LinearEquiv.sumArrowLequivProdArrow_apply_snd y)
    ext <;> simp [Matrix.fromBlocks_mulVec, Module.End.blockTriangular_apply, h₁, h₂]

/-- Elements of `GL n k` whose matrices have the same similarity class are conjugate. -/
theorem isConj_of_ofEnd_toLin'_eq {n : Type*} [Fintype n] [DecidableEq n] {g h : GL n k}
    (hgh : ofEnd (Matrix.toLin' (g : Matrix n n k)) = ofEnd (Matrix.toLin' (h : Matrix n n k))) :
    IsConj g h := by
  obtain ⟨e, he⟩ := ofEnd_eq_iff.1 hgh
  -- The matrix of `e` conjugates `g` to `h`.
  let u : GL n k := Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  refine isConj_iff.2 ⟨u, mul_inv_eq_of_eq_mul (Matrix.GeneralLinearGroup.toLin.injective
    (Units.ext (LinearMap.ext fun x ↦ ?_)))⟩
  simpa [u, Matrix.GeneralLinearGroup.coe_toLin, Matrix.toLin'_apply'] using he x

variable {V W : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W]

open Module.End (blockTriangular) in
/-- The similarity class of a block-triangular endomorphism has dimension equal to the sum of the
dimensions of its diagonal blocks. -/
theorem dim_ofEnd_blockTriangular (a : Module.End k V) (b : Module.End k W) (x : W →ₗ[k] V) :
    (ofEnd (blockTriangular a b x)).dim = (ofEnd a).dim + (ofEnd b).dim := by
  simp [dim_ofEnd, Module.finrank_prod]

open Module.End (blockTriangular blockTriangular_apply) in
/-- A semisimple block upper triangular map `(v, w) ↦ (a v + x w, b w)` is similar to the block
diagonal map `a ⊕ b`. -/
theorem ofEnd_blockTriangular_of_isSemisimple {a : Module.End k V} {b : Module.End k W}
    {x : W →ₗ[k] V} (h : (blockTriangular a b x).IsSemisimple) :
    ofEnd (blockTriangular a b x) = ofEnd (a.prodMap b) := by
  set g := blockTriangular a b x
  -- `V × 0` is invariant; take an invariant complement `C`, which maps isomorphically onto `W`.
  have hK : LinearMap.ker (LinearMap.snd k V W) ∈ g.invtSubmodule :=
    (Module.End.mem_invtSubmodule _).2 fun p hp ↦ by
      simp_all [g, blockTriangular_apply]
  obtain ⟨C, hC, hKC⟩ := Module.End.isSemisimple_iff.1 h _ hK
  -- The second coordinate is an isomorphism from `C` onto `W`: `C ≃ (V × W) ⧸ ker snd ≃ W`.
  let eC : C ≃ₗ[k] W := (Submodule.quotientEquivOfIsCompl _ C hKC).symm ≪≫ₗ
    (LinearMap.snd k V W).quotKerEquivOfSurjective LinearMap.snd_surjective
  have heC (c : C) : eC c = (c : V × W).2 := by
    simp [eC, Submodule.quotientEquivOfIsCompl_symm_apply, -LinearMap.ker_snd]
  -- `(v, w) ↦ (v, 0) + c(w)`, with `c(w) ∈ C` the element of second coordinate `w`, conjugates
  -- `a ⊕ b` to `g`.
  let φ : Module.End k (V × W) :=
    LinearMap.coprod (LinearMap.inl k V W) (C.subtype ∘ₗ eC.symm.toLinearMap)
  have hφ_snd (w : W) : ((eC.symm w : C) : V × W).2 = w := by
    rw [← heC, eC.apply_symm_apply]
  have h_comm (p : V × W) : φ (a.prodMap b p) = g (φ p) := by
    -- `g` preserves `C`, and on `C` it acts on the second coordinate as `b`.
    have hgc : g (eC.symm p.2) = (eC.symm (b p.2) : V × W) := by
      have h_mem : g (eC.symm p.2) ∈ C := (Module.End.mem_invtSubmodule _).1 hC (eC.symm p.2).prop
      have := eC.injective (a₁ := ⟨_, h_mem⟩) (a₂ := eC.symm (b p.2)) (by
        simp [heC, hφ_snd, g, blockTriangular_apply])
      exact congrArg Subtype.val this
    simp [φ, map_add, hgc, g, blockTriangular_apply]
  have hφ_inj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero _).2 fun p hp ↦ ?_
    have h₂ : p.2 = 0 := by simpa [φ, hφ_snd] using congrArg Prod.snd hp
    have h₁ : p.1 = 0 := by simpa [φ, h₂] using congrArg Prod.fst hp
    exact Prod.ext h₁ h₂
  exact (ofEnd_eq_of_apply_eq (LinearEquiv.ofInjectiveEndo φ hφ_inj) h_comm).symm

section Sylvester

open Module.End (blockTriangular blockTriangular_apply)

variable {g T : Module.End k V} {C : Submodule k V} (hC : C ∈ g.invtSubmodule)
  (hCT : LinearMap.ker T = C) (hN : IsCompl C (LinearMap.range T))

include hCT hN in
/-- With `y` solving the Sylvester equation `g|_C ∘ y - y ∘ g|_{V / C} = x`, the block map with
upper right block `x` is similar to `g`, by `(c, [v]) ↦ c + y [v] + T v`. -/
theorem ofEnd_blockTriangular_eq_of_sylvester (hgT : Commute g T)
    {x y : (V ⧸ C) →ₗ[k] C} (hxy : g.invtRestrict hC ∘ₗ y - y ∘ₗ g.invtQuot hC = x) :
    ofEnd (blockTriangular (g.invtRestrict hC) (g.invtQuot hC) x) = ofEnd g := by
  let ι : (V ⧸ C) →ₗ[k] V := C.liftQ T hCT.ge
  have hι (v : V) : ι (Submodule.Quotient.mk v) = T v := Submodule.liftQ_apply _ _ _
  have hι_inj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot' _ _ hCT.symm]
  have hTg (v : V) : T (g v) = g (T v) := (hgT.apply_apply v).symm
  let E : (C × (V ⧸ C)) →ₗ[k] V := C.subtype.coprod (C.subtype ∘ₗ y + ι)
  have hE_inj : Function.Injective E := by
    refine (injective_iff_map_eq_zero E).2 fun p hp ↦ ?_
    have h_eq : ι p.2 = -((p.1 : V) + y p.2) :=
      eq_neg_of_add_eq_zero_right (by simpa [E, add_assoc] using hp)
    have h_mem : ι p.2 ∈ C ⊓ LinearMap.range T := by
      refine ⟨h_eq ▸ C.neg_mem (C.add_mem p.1.prop (y p.2).prop), ?_⟩
      induction p.2 using Submodule.Quotient.induction_on with
      | H v => exact ⟨v, rfl⟩
    rw [hN.inf_eq_bot, Submodule.mem_bot, ← map_zero ι] at h_mem
    have h₂ : p.2 = 0 := hι_inj h_mem
    have h₁ : p.1 = 0 := Subtype.ext (by simpa [E, h₂] using hp)
    exact Prod.ext h₁ h₂
  have h_dim : Module.finrank k (C × (V ⧸ C)) = Module.finrank k V := by
    rw [Module.finrank_prod, add_comm, C.finrank_quotient_add_finrank]
  have hE (c : C) (v : V) :
      E (blockTriangular (g.invtRestrict hC) (g.invtQuot hC) x (c, Submodule.Quotient.mk v)) =
        g (E (c, Submodule.Quotient.mk v)) := by
    have hx : (x (Submodule.Quotient.mk v) : V) =
        g (y (Submodule.Quotient.mk v)) - y (Submodule.Quotient.mk (g v)) := by
      rw [← hxy]
      simp
    simp only [E, blockTriangular_apply, Module.End.invtQuot_mk, LinearMap.coprod_apply, map_add,
      Submodule.subtype_apply, Module.End.coe_invtRestrict_apply, hx, LinearMap.add_apply,
      LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply, hι, hTg]
    abel
  refine ofEnd_eq_of_apply_eq (LinearEquiv.ofBijective E
    ⟨hE_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h_dim).1 hE_inj⟩)
    fun p ↦ ?_
  obtain ⟨c, q⟩ := p
  induction q using Submodule.Quotient.induction_on with
  | H v => exact hE c v

end Sylvester

end Block

end SimilarityClass

/-! ### An endomorphism is similar to its transpose -/

section Transpose

variable {k : Type*} [Field k]

/-- Every endomorphism of a finite-dimensional vector space is similar to its transpose. -/
theorem SimilarityClass.ofEnd_dualMap {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (g : Module.End k V) : ofEnd g.dualMap = ofEnd g := by
  classical
  -- By the structure theorem `V` is a product of cyclic modules `k[X] ⧸ (p i ^ n i)`, with `g`
  -- acting as `X`.
  obtain ⟨ι, _, p, -, n, ⟨e⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (Module.AEval.isTorsion_of_finiteDimensional k V g)
  let E : V ≃ₗ[k] ∀ i, k[X] ⧸ k[X] ∙ p i ^ n i :=
    Module.AEval'.of g ≪≫ₗ (e ≪≫ₗ DFinsupp.linearEquivFunOnFintype).restrictScalars k
  have _ : ∀ i, Module.Finite k (k[X] ⧸ k[X] ∙ p i ^ n i) := Module.Finite.pi_iff.mp (.equiv E)
  -- Each factor is identified with its dual by a pairing `L i (x * y)`; summing over the factors
  -- identifies `V` with its dual.
  choose L hL using fun i ↦ Ideal.exists_nondegenerate_mul_form (k[X] ∙ p i ^ n i)
  let D : V ≃ₗ[k] Dual k V :=
    E ≪≫ₗ LinearEquiv.piCongrRight (fun i ↦ LinearMap.BilinForm.toDual _ (hL i)) ≪≫ₗ
      LinearMap.lsum k _ k ≪≫ₗ E.dualMap
  -- Multiplication by `X` is self-adjoint for these pairings, so `D` carries `g` to its transpose.
  refine (ofEnd_eq_of_apply_eq D ?_).symm
  simp [D, LinearMap.BilinForm.toDual, LinearMap.ext_iff, E, ← Module.AEval'.X_smul_of,
    smul_mul_assoc, mul_smul_comm]

/-- The transpose of `g` on the annihilator of a `g`-invariant subspace `W` has the class of the map
induced by `g` on `V ⧸ W`. -/
theorem SimilarityClass.ofEnd_invtRestrict_dualAnnihilator {V : Type*} [AddCommGroup V]
    [Module k V] [Module.Finite k V] {g : Module.End k V} {W : Submodule k V}
    (hW : W ∈ g.invtSubmodule) :
    ofEnd (V := W.dualAnnihilator)
        (Module.End.invtRestrict g.dualMap (W.dualAnnihilator_mem_invtSubmodule hW)) =
      ofEnd (g.invtQuot hW) := by
  rw [ofEnd_invtRestrict_eq_of_injective (g := (g.invtQuot hW).dualMap) W.mkQ.dualMap
    (fun φ ↦ LinearMap.ext fun v ↦ by simp) _
    (LinearMap.dualMap_injective_of_surjective W.mkQ_surjective) W.range_dualMap_mkQ_eq,
    ofEnd_dualMap]

/-- The map induced by the transpose of `g` on the quotient by the annihilator of a `g`-invariant
subspace `W` has the class of the restriction of `g` to `W`. -/
theorem SimilarityClass.ofEnd_invtQuot_dualAnnihilator {V : Type*} [AddCommGroup V]
    [Module k V] [Module.Finite k V] {g : Module.End k V} {W : Submodule k V}
    (hW : W ∈ g.invtSubmodule) :
    ofEnd (Module.End.invtQuot g.dualMap (W.dualAnnihilator_mem_invtSubmodule hW)) =
      ofEnd (g.invtRestrict hW) := by
  rw [ofEnd_invtQuot_eq_of_surjective (g' := (g.invtRestrict hW).dualMap) W.subtype.dualMap
    (fun φ ↦ LinearMap.ext fun w ↦ by simp) _
    (LinearMap.dualMap_surjective_of_injective W.injective_subtype)
    (by simp [LinearMap.ker_dualMap_eq_dualAnnihilator_range]), ofEnd_dualMap]

end Transpose

section FieldEquiv

namespace SimilarityClass

variable {k₁ k₂ : Type*} [Field k₁] [Field k₂]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Entrywise application of a field isomorphism `σ : k₁ ≃+* k₂` on similarity classes. -/
def map (σ : k₁ ≃+* k₂) : SimilarityClass k₁ ≃ SimilarityClass k₂ where
  toFun c := ⟨c.fst, ConjClasses.map (RingHom.mapMatrix σ.toRingHom).toMonoidHom c.snd⟩
  invFun c := ⟨c.fst, ConjClasses.map (RingHom.mapMatrix σ.symm.toRingHom).toMonoidHom c.snd⟩
  left_inv := fun ⟨_, c⟩ ↦ by
    obtain ⟨M, rfl⟩ := ConjClasses.mk_surjective c
    exact Sigma.ext rfl (heq_of_eq (congrArg ConjClasses.mk (by ext i j; simp)))
  right_inv := fun ⟨_, c⟩ ↦ by
    obtain ⟨M, rfl⟩ := ConjClasses.mk_surjective c
    exact Sigma.ext rfl (heq_of_eq (congrArg ConjClasses.mk (by ext i j; simp)))

/-- `SimilarityClass.map σ` acts entrywise on a matrix representative `⟨n, ConjClasses.mk M⟩`. -/
@[simp]
theorem map_mk (σ : k₁ ≃+* k₂) {n : ℕ} (M : Matrix (Fin n) (Fin n) k₁) :
    map σ ⟨n, ConjClasses.mk M⟩ = ⟨n, ConjClasses.mk (M.map σ)⟩ := by rfl

/-- `SimilarityClass.map σ` preserves matrix dimension. -/
@[simp]
theorem dim_map (σ : k₁ ≃+* k₂) (c : SimilarityClass k₁) : (map σ c).dim = c.dim := by
  rcases c with ⟨n, c⟩
  obtain ⟨M, rfl⟩ := ConjClasses.mk_surjective c
  rw [map_mk]

/-- `SimilarityClass.map` sends the identity ring isomorphism to the identity equivalence. -/
@[simp]
theorem map_refl : map (RingEquiv.refl k₁) = Equiv.refl (SimilarityClass k₁) := by
  refine Equiv.ext fun ⟨n, c⟩ ↦ ?_
  obtain ⟨M, rfl⟩ := ConjClasses.mk_surjective c
  simp [map_mk]

/-- `SimilarityClass.map` respects composition of field isomorphisms. -/
@[simp]
theorem map_trans {k₃ : Type*} [Field k₃] (σ : k₁ ≃+* k₂) (τ : k₂ ≃+* k₃) :
    map (σ.trans τ) = (map σ).trans (map τ) := by
  refine Equiv.ext fun ⟨n, c⟩ ↦ ?_
  obtain ⟨M, rfl⟩ := ConjClasses.mk_surjective c
  simp [map_mk, Matrix.map_map]

/-- The inverse of `SimilarityClass.map σ` is `SimilarityClass.map σ.symm`. -/
@[simp]
theorem map_symm (σ : k₁ ≃+* k₂) : (map σ).symm = map σ.symm := Equiv.ext fun _ ↦ rfl

/-- Applying `SimilarityClass.map σ.symm` after `SimilarityClass.map σ` is the identity. -/
@[simp]
theorem map_symm_map (σ : k₁ ≃+* k₂) (c : SimilarityClass k₁) :
    map σ.symm (map σ c) = c := by
  rw [← map_symm, Equiv.symm_apply_apply]

/-- Applying `SimilarityClass.map σ` after `SimilarityClass.map σ.symm` is the identity. -/
@[simp]
theorem map_map_symm (σ : k₁ ≃+* k₂) (c : SimilarityClass k₂) :
    map σ (map σ.symm c) = c := by
  rw [← map_symm, Equiv.apply_symm_apply]

/-- Endomorphisms intertwined by a bijective `σ`-semilinear map have `map σ`-related classes. -/
theorem map_ofEnd_of_semilinear {σ : k₁ ≃+* k₂}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k₁ V₁] [Module.Finite k₁ V₁]
    [AddCommGroup V₂] [Module k₂ V₂] [Module.Finite k₂ V₂]
    {g₁ : Module.End k₁ V₁} {g₂ : Module.End k₂ V₂} (e : V₁ →ₛₗ[(σ : k₁ →+* k₂)] V₂)
    (he_bij : Function.Bijective e) (he : ∀ x, e (g₁ x) = g₂ (e x)) :
    map σ (ofEnd g₁) = ofEnd g₂ := by
  let e' : V₁ ≃ₛₗ[(σ : k₁ →+* k₂)] V₂ := LinearEquiv.ofBijective e he_bij
  let b₁ := finBasis k₁ V₁
  let eC := LinearEquiv.piCongrRightₛₗ fun _ : Fin (finrank k₁ V₁) ↦ σ.toSemilinearEquiv
  let φ : V₂ ≃ₗ[k₂] (Fin (finrank k₁ V₁) → k₂) := (e'.symm.trans b₁.equivFun).trans eC
  let b₂ : Basis (Fin (finrank k₁ V₁)) k₂ V₂ := Basis.ofEquivFun φ
  rw [ofEnd_eq_mk_toMatrix b₁ g₁, ofEnd_eq_mk_toMatrix b₂ g₂, map_mk]
  refine Sigma.ext rfl (heq_of_eq (congrArg ConjClasses.mk ?_))
  ext i j
  have hrep (v : V₁) (t : Fin (finrank k₁ V₁)) : b₂.repr (e' v) t = σ (b₁.repr v t) := by
    rw [Basis.ofEquivFun_repr_apply]
    simp [φ, eC]
  have hb₂ : b₂ j = e' (b₁ j) := b₂.repr.injective <| Finsupp.ext fun t ↦ by
    rw [b₂.repr_self, hrep, b₁.repr_self]
    by_cases ht : j = t <;> simp [ht]
  have he' : g₂ (e' (b₁ j)) = e' (g₁ (b₁ j)) := (he (b₁ j)).symm
  rw [LinearMap.toMatrix_apply, hb₂, he', hrep]
  simp [LinearMap.toMatrix_apply]

/-- `SimilarityClass.map σ` sends the class of `M.mulVecLin` to the class of
`(M.map σ).mulVecLin`. -/
@[simp]
theorem map_ofEnd_mulVecLin (σ : k₁ ≃+* k₂) {n : Type*} [Fintype n] (M : Matrix n n k₁) :
    map σ (ofEnd M.mulVecLin) = ofEnd (M.map σ).mulVecLin :=
  let e := LinearEquiv.piCongrRightₛₗ fun _ : n ↦ σ.toSemilinearEquiv
  map_ofEnd_of_semilinear e.toLinearMap e.bijective (Matrix.piCongrRightₛₗ_mulVecLin σ M)

/-- `SimilarityClass.map σ` maps the characteristic polynomial by `σ`. -/
@[simp]
theorem charpoly_map (σ : k₁ ≃+* k₂) (c : SimilarityClass k₁) :
    (map σ c).charpoly = c.charpoly.map (σ : k₁ →+* k₂) := by
  rcases c with ⟨n, c⟩
  obtain ⟨M, rfl⟩ := ConjClasses.mk_surjective c
  simpa [← ofEnd_mulVecLin, charpoly_ofEnd, Matrix.charpoly_mulVecLin] using
    Matrix.charpoly_map M (σ : k₁ →+* k₂)

/-- `SimilarityClass.map σ` carries the class of `g₁.invtRestrict` on `W` to the class of
`g₂.invtRestrict` on `Module.End.invtSubmoduleEquiv e he W`. -/
theorem map_ofEnd_invtRestrict {σ : k₁ ≃+* k₂}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k₁ V₁] [Module.Finite k₁ V₁]
    [AddCommGroup V₂] [Module k₂ V₂] [Module.Finite k₂ V₂]
    {g₁ : Module.End k₁ V₁} {g₂ : Module.End k₂ V₂}
    (e : V₁ ≃ₛₗ[(σ : k₁ →+* k₂)] V₂) (he : ∀ x, e (g₁ x) = g₂ (e x)) (W : g₁.invtSubmodule) :
    map σ (ofEnd (g₁.invtRestrict W.prop)) =
      ofEnd (g₂.invtRestrict (Module.End.invtSubmoduleEquiv e he W).prop) :=
  let eW := (e.submoduleMap W.val).trans
    (LinearEquiv.ofEq _ _ (Module.End.invtSubmoduleEquiv_apply e he W).symm)
  map_ofEnd_of_semilinear eW.toLinearMap eW.bijective fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    simp [eW, Module.End.coe_invtRestrict_apply, he]

/-- `SimilarityClass.map σ` carries the class of `g₁.invtQuot` on `W` to the class of
`g₂.invtQuot` on `Module.End.invtSubmoduleEquiv e he W`. -/
theorem map_ofEnd_invtQuot {σ : k₁ ≃+* k₂}
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module k₁ V₁] [Module.Finite k₁ V₁]
    [AddCommGroup V₂] [Module k₂ V₂] [Module.Finite k₂ V₂]
    {g₁ : Module.End k₁ V₁} {g₂ : Module.End k₂ V₂}
    (e : V₁ ≃ₛₗ[(σ : k₁ →+* k₂)] V₂) (he : ∀ x, e (g₁ x) = g₂ (e x)) (W : g₁.invtSubmodule) :
    map σ (ofEnd (g₁.invtQuot W.prop)) =
      ofEnd (g₂.invtQuot (Module.End.invtSubmoduleEquiv e he W).prop) :=
  let eQ := Submodule.Quotient.equiv W.val (Module.End.invtSubmoduleEquiv e he W).val e
    (Module.End.invtSubmoduleEquiv_apply e he W).symm
  map_ofEnd_of_semilinear eQ.toLinearMap eQ.bijective fun q ↦
    Submodule.Quotient.induction_on W.val q fun x ↦ by
      simp [eQ, Module.End.invtQuot_mk, Submodule.Quotient.equiv_apply, he]

end SimilarityClass

end FieldEquiv

end TauCeti

namespace TauCeti.SimilarityClass

/-- The similarity class of an `n × n` matrix `M` has dimension `Fintype.card n`. -/
theorem dim_ofEnd_toLin' {k n : Type*} [Field k] [Fintype n] [DecidableEq n] (M : Matrix n n k) :
    (ofEnd (Matrix.toLin' M)).dim = Fintype.card n := by
  rw [dim_ofEnd, Module.finrank_fintype_fun_eq_card]

/-- An endomorphism `f` is invertible if and only if the representative of its similarity class
`ofEnd f` is invertible. -/
@[simp]
theorem isUnit_rep_ofEnd_iff {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (f : Module.End k V) :
    IsUnit (ofEnd f).rep ↔ IsUnit f := by
  obtain ⟨e, he⟩ := ofEnd_eq_iff.mp (ofEnd_rep (ofEnd f))
  have hconj : f = LinearEquiv.conjRingEquiv e (ofEnd f).rep :=
    LinearMap.ext fun x ↦ by
      simpa [LinearEquiv.conj_apply] using (he (e.symm x)).symm
  exact (isUnit_map_iff (LinearEquiv.conjRingEquiv e) _).symm.trans (by rw [← hconj])

/-- The similarity class of an invertible matrix `g : GL n k` has an invertible representative. -/
theorem isUnit_rep_ofEnd_toLin' {k n : Type*} [Field k] [Fintype n] [DecidableEq n] (g : GL n k) :
    IsUnit (ofEnd (Matrix.toLin' (g : Matrix n n k))).rep := by
  rw [isUnit_rep_ofEnd_iff, Matrix.toLin'_apply', ← Matrix.GeneralLinearGroup.coe_toLin]
  exact (Matrix.GeneralLinearGroup.toLin g).isUnit

/-- A similarity class `c` has an invertible representative if and only if it is the class of some
`g : GL (Fin c.dim) k`. -/
theorem isUnit_rep_iff {k : Type*} [Field k] (c : SimilarityClass k) :
    IsUnit c.rep ↔
      ∃ g : GL (Fin c.dim) k, ofEnd (Matrix.toLin' (g : Matrix (Fin c.dim) (Fin c.dim) k)) = c := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · refine ⟨(Matrix.GeneralLinearGroup.toLin (R := k) (n := Fin c.dim)).symm hc.unit, ?_⟩
    rw [Matrix.toLin'_apply', ← Matrix.GeneralLinearGroup.coe_toLin, MulEquiv.apply_symm_apply,
      IsUnit.unit_spec, ofEnd_rep]
  · rintro ⟨g, hg⟩
    rw [← hg]
    exact isUnit_rep_ofEnd_toLin' g

/-- If a block upper-triangular matrix `fromBlocks A M 0 B` has an invertible similarity-class
representative, then both diagonal blocks `A` and `B` are invertible. -/
theorem isUnit_of_isUnit_rep_ofEnd_fromBlocks_zero₂₁ {k n₁ n₂ : Type*} [Field k]
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {A : Matrix n₁ n₁ k} {M : Matrix n₁ n₂ k} {B : Matrix n₂ n₂ k}
    (hu : IsUnit (ofEnd (Matrix.toLin' (Matrix.fromBlocks A M 0 B))).rep) :
    IsUnit A ∧ IsUnit B := by
  have hlin := (isUnit_rep_ofEnd_iff _).mp hu
  have hmat : IsUnit (Matrix.fromBlocks A M 0 B) := by
    simpa using hlin.map Matrix.toLinAlgEquiv'.symm.toRingEquiv
  exact Matrix.isUnit_fromBlocks_zero₂₁.mp hmat

end TauCeti.SimilarityClass

/-- Two square matrices over a commutative semiring `R` are conjugate if and only if the
`R[X]`-modules on which `X` acts by these matrices are isomorphic. -/
theorem TauCeti.isConj_matrix_iff_nonempty_linearEquiv {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] {A B : Matrix ι ι R} :
    IsConj A B ↔ Nonempty (AEval' (Matrix.toLin' A) ≃ₗ[R[X]] AEval' (Matrix.toLin' B)) := by
  rw [AEval'.nonempty_linearEquiv_iff]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (Matrix.toLinAlgEquiv' : Matrix ι ι R ≃ₐ[R] _).toMonoidHom.map_isConj h
    exact ⟨LinearMap.GeneralLinearGroup.toLinearEquiv u, LinearMap.congr_fun hu.eq⟩
  · rintro ⟨e, he⟩
    have hu : IsConj (Matrix.toLinAlgEquiv' A) (Matrix.toLinAlgEquiv' B) :=
      ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, LinearMap.ext he⟩
    simpa using (Matrix.toLinAlgEquiv' : Matrix ι ι R ≃ₐ[R] _).symm.toMonoidHom.map_isConj hu

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every square matrix over a field is conjugate to its transpose. -/
theorem isConj_transpose {K : Type*} [Field K] (A : Matrix n n K) : IsConj A Aᵀ := by
  obtain ⟨e, he⟩ := TauCeti.SimilarityClass.ofEnd_eq_iff.mp
    (TauCeti.SimilarityClass.ofEnd_dualMap (mulVecLin A)).symm
  have h : IsConj (toLinAlgEquiv' A) (toLinAlgEquiv' Aᵀ) :=
    ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv (e.trans (dotProductEquiv K n).symm),
      LinearMap.ext fun x ↦ (dotProductEquiv K n).injective <| by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, toLinAlgEquiv'_apply,
          toLinAlgEquiv'_apply, dotProductEquiv_transpose_mulVec]
        simpa only [LinearMap.GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.coe_toLinearMap,
          LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, mulVecLin_apply] using he x⟩
  simpa only [MonoidHom.coe_ofClass, AlgEquiv.symm_apply_apply] using
    (MonoidHom.ofClass (toLinAlgEquiv' (R := K) (n := n)).symm).map_isConj h

/-- An invertible matrix over a field is conjugate to its transpose in the general linear group;
see `Matrix.isConj_transpose` for arbitrary square matrices. -/
theorem GeneralLinearGroup.isConj_transpose {K : Type*} [Field K] (g : GL n K) :
    IsConj g (GeneralLinearGroup.transposeMulEquiv n g).unop := by
  obtain ⟨c, hc⟩ := Matrix.isConj_transpose (g : Matrix n n K)
  exact ⟨toUnits c, Units.ext <| by simpa [SemiconjBy] using hc⟩

end Matrix
