/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Basic

/-!
# Invariant lines of matrix representations

A matrix representation `ρ : G →* GL(n, K)` over a field *has an invariant line* when some
one-dimensional subspace of `n → K` is invariant, in the sense of `Module.End.invtSubmodule`, under
every `ρ g`. For `n = 2` this is
reducibility of `ρ`; applied to the restriction of `ρ` to the kernel of `det ∘ ρ`, it is the
conclusion of reducibility criteria for residual two-dimensional Galois representations whose
determinant has nontrivial image, such as Caraiani–Newton, Lemma 5.6.5.

The predicate is characterized through a nonzero vector whose span is preserved, equivalently a
common eigenvector of all `ρ g`. It passes to every precomposition `ρ ∘ f`, in particular to the
restriction to a subgroup, so a line invariant under the whole group is invariant under the
determinant kernel. It survives extension of scalars to a larger field, and it is unchanged by
conjugating `ρ` by an invertible matrix (a change of basis). Two invertible values of `ρ` that
anticommute, `ρ g * ρ h = -(ρ h * ρ g)`, rule out an invariant line when `2 ≠ 0`, as for the
quaternion matrices `i` and `j`. So does a value `ρ g` with `ρ(g)² - 1` invertible that some
`ρ h` conjugates to its inverse, as for a `3`-cycle and a transposition in the standard
representation of `S₃` away from characteristic `3`.

## Main declarations

* `MonoidHom.HasInvariantLine`: some line of `n → K` is invariant under every `ρ g`.
* `MonoidHom.hasInvariantLine_iff`: the definition, with invariance unfolded to
  `∀ v ∈ W, ρ g *ᵥ v ∈ W`.
* `MonoidHom.hasInvariantLine_iff_exists_mulVec_mem_span`,
  `MonoidHom.hasInvariantLine_iff_exists_mulVec_eq_smul`: the line is spanned by a nonzero
  vector, a common eigenvector of all `ρ g`.
* `MonoidHom.HasInvariantLine.comp`: an invariant line of `ρ` is invariant under `ρ ∘ f`.
* `MonoidHom.HasInvariantLine.map`: an invariant line survives extension of scalars along a
  homomorphism of fields.
* `MonoidHom.hasInvariantLine_comp_ker_det_subtype_iff`: the restriction of `ρ` to the kernel of
  its determinant has an invariant line exactly when some line is invariant under every `ρ g` of
  determinant one.
* `MonoidHom.hasInvariantLine_comp_ker_det_subtype_iff_exists_mulVec_mem_span`: equivalently, some
  nonzero vector has its span preserved by every `ρ g` of determinant one.
* `MonoidHom.hasInvariantLine_conj_iff`: invariance under change of basis.
* `MonoidHom.hasInvariantLine_of_forall_isDiag`: a representation by diagonal matrices has an
  invariant line.
* `MonoidHom.hasInvariantLine_one`: the trivial representation has an invariant line.
* `MonoidHom.not_hasInvariantLine_of_mul_eq_neg_mul`: anticommuting values exclude an invariant
  line away from characteristic `2`.
* `MonoidHom.not_hasInvariantLine_of_apply_mul_mul_inv_eq_inv`: a value `ρ g` conjugate to its
  inverse by some `ρ h`, with `ρ(g)² - 1` invertible, excludes an invariant line.
* `MonoidHom.hasInvariantLine_of_forall_apply_one_one_eq`: over an algebraically closed field, a
  representation by `2 × 2` matrices with equal diagonal entries has an invariant line.
* `MonoidHom.exists_mk_ne_one_of_not_hasInvariantLine`: over an algebraically closed field, a
  representation by `2 × 2` matrices without invariant line has two distinct nontrivial classes
  in `PGL(2, K)`.

## References

* A. Caraiani, J. Newton, *On the modularity of elliptic curves over imaginary quadratic fields*,
  Lemma 5.6.5, pp. 85–86.
-/

public section

open Matrix Module

namespace MonoidHom

section Monoid

variable {G : Type*} [Monoid G] {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]
  (ρ : G →* GL n K)

/-- A matrix representation `ρ : G →* GL(n, K)` over a field *has an invariant line* if some
one-dimensional subspace of `n → K` is an invariant submodule of every `ρ g`. -/
def HasInvariantLine : Prop :=
  ∃ W : Submodule K (n → K), finrank K W = 1 ∧
    ∀ g, W ∈ End.invtSubmodule (toLin' (ρ g : Matrix n n K))

variable {ρ}

/-- `ρ` has an invariant line exactly when some one-dimensional subspace `W` of `n → K` is carried
into itself by every `ρ g`. -/
theorem hasInvariantLine_iff :
    ρ.HasInvariantLine ↔ ∃ W : Submodule K (n → K), finrank K W = 1 ∧
      ∀ g, ∀ v ∈ W, (ρ g : Matrix n n K) *ᵥ v ∈ W := by
  simp only [HasInvariantLine, End.mem_invtSubmodule_iff_forall_mem_of_mem, Matrix.toLin'_apply',
    mulVecLin_apply]

/-- `ρ` has an invariant line exactly when some nonzero vector `v` has its span `K ∙ v` preserved
by every `ρ g`. -/
theorem hasInvariantLine_iff_exists_mulVec_mem_span :
    ρ.HasInvariantLine ↔ ∃ v ≠ 0, ∀ g, (ρ g : Matrix n n K) *ᵥ v ∈ K ∙ v := by
  rw [hasInvariantLine_iff]
  constructor
  · rintro ⟨W, hW, hρ⟩
    obtain ⟨⟨v, hvW⟩, hv, hspan⟩ := finrank_eq_one_iff'.1 hW
    refine ⟨v, fun h ↦ hv (Subtype.ext h), fun g ↦ Submodule.mem_span_singleton.2 ?_⟩
    obtain ⟨c, hc⟩ := hspan ⟨_, hρ g v hvW⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  · rintro ⟨v, hv, hρ⟩
    refine ⟨K ∙ v, finrank_span_singleton hv, fun g w hw ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [mulVec_smul]
    exact Submodule.smul_mem _ a (hρ g)

/-- `ρ` has an invariant line exactly when all `ρ g` have a common eigenvector. -/
theorem hasInvariantLine_iff_exists_mulVec_eq_smul :
    ρ.HasInvariantLine ↔ ∃ v ≠ 0, ∀ g, ∃ c : K, (ρ g : Matrix n n K) *ᵥ v = c • v := by
  simp only [hasInvariantLine_iff_exists_mulVec_mem_span, Submodule.mem_span_singleton, eq_comm]

/-- An invariant line of `ρ` is invariant under every precomposition `ρ ∘ f`; in particular a line
invariant under the whole group is invariant under each of its subgroups. -/
theorem HasInvariantLine.comp (h : ρ.HasInvariantLine) {H : Type*} [Monoid H] (f : H →* G) :
    (ρ.comp f).HasInvariantLine := by
  obtain ⟨W, hW, hρ⟩ := hasInvariantLine_iff.1 h
  exact hasInvariantLine_iff.2 ⟨W, hW, fun g ↦ hρ (f g)⟩

/-- **An invariant line survives extension of scalars.** If `ρ` has an invariant line, then so does
its extension of scalars along any ring homomorphism `f : K →+* L` of fields. -/
theorem HasInvariantLine.map {L : Type*} [Field L] (h : ρ.HasInvariantLine) (f : K →+* L) :
    ((GeneralLinearGroup.map f).comp ρ).HasInvariantLine := by
  obtain ⟨v, hv, hρ⟩ := hasInvariantLine_iff_exists_mulVec_eq_smul.1 h
  refine hasInvariantLine_iff_exists_mulVec_eq_smul.2 ⟨f ∘ v, ?_, fun g ↦ ?_⟩
  · exact fun h0 ↦ hv (funext fun i ↦ f.injective (by simpa using congrFun h0 i))
  · obtain ⟨c, hc⟩ := hρ g
    refine ⟨f c, ?_⟩
    ext i
    rw [comp_apply, GeneralLinearGroup.val_map_apply, ← RingHom.map_mulVec, hc]
    simp

/-- A representation by diagonal matrices has an invariant line, as soon as `n → K` is nonzero:
every coordinate line is invariant. -/
theorem hasInvariantLine_of_forall_isDiag [Nonempty n] (hρ : ∀ g, (ρ g : Matrix n n K).IsDiag) :
    ρ.HasInvariantLine := by
  obtain ⟨i⟩ := ‹Nonempty n›
  refine hasInvariantLine_iff_exists_mulVec_eq_smul.2
    ⟨Pi.single i 1, by simp, fun g ↦ ⟨(ρ g : Matrix n n K) i i, ?_⟩⟩
  ext j
  rw [← (hρ g).diagonal_diag, mulVec_diagonal]
  rcases eq_or_ne j i with rfl | hj <;> simp [*]

/-- The trivial representation has an invariant line, as soon as `n → K` is nonzero. -/
theorem hasInvariantLine_one [Nonempty n] : (1 : G →* GL n K).HasInvariantLine :=
  hasInvariantLine_of_forall_isDiag fun _ ↦ by simp [isDiag_one]

/-- Two values of `ρ` that anticommute leave no line invariant, when `2 ≠ 0` in `K`: on a common
eigenvector their product would act by a scalar equal to its own negative, which is impossible
for invertible matrices. -/
theorem not_hasInvariantLine_of_mul_eq_neg_mul (h2 : (2 : K) ≠ 0) {g h : G}
    (hgh : (ρ g : Matrix n n K) * ρ h = -((ρ h : Matrix n n K) * ρ g)) :
    ¬ ρ.HasInvariantLine := by
  rintro hline
  obtain ⟨v, hv, hρ⟩ := hasInvariantLine_iff_exists_mulVec_eq_smul.1 hline
  obtain ⟨a, ha⟩ := hρ g
  obtain ⟨b, hb⟩ := hρ h
  -- Both products act on `v` by `a * b`, so `a * b • v = -(a * b • v)`.
  have hprod := congrArg (· *ᵥ v) hgh
  simp only [neg_mulVec, ← mulVec_mulVec, ha, hb, mulVec_smul, smul_smul] at hprod
  rw [mul_comm a b] at hprod
  have hab : ((2 : K) * (b * a)) • v = 0 := by
    rw [two_mul, add_smul, ← eq_neg_iff_add_eq_zero]
    exact hprod
  rcases mul_eq_zero.1 ((smul_eq_zero.1 hab).resolve_right hv) with h0 | h0
  · exact h2 h0
  -- A zero eigenvalue of an invertible matrix forces `v = 0`.
  have hzero : ∀ k : G, ∀ c : K, (ρ k : Matrix n n K) *ᵥ v = c • v → c ≠ 0 := by
    rintro k c hc rfl
    rw [zero_smul, ← mulVec_zero (ρ k : Matrix n n K)] at hc
    exact hv (mulVec_injective_of_isUnit (ρ k).isUnit hc)
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact hzero h b hb h0
  · exact hzero g a ha h0

end Monoid

section Group

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]
  {ρ : G →* GL n K}

/-- The restriction of `ρ` to the kernel of its determinant has an invariant line exactly when some
line is carried into itself by every `ρ g` of determinant one. -/
theorem hasInvariantLine_comp_ker_det_subtype_iff :
    (ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype).HasInvariantLine ↔
      ∃ W : Submodule K (n → K), finrank K W = 1 ∧
        ∀ g, GeneralLinearGroup.det (ρ g) = 1 → ∀ v ∈ W, (ρ g : Matrix n n K) *ᵥ v ∈ W := by
  rw [hasInvariantLine_iff]
  refine exists_congr fun W ↦ and_congr_right fun _ ↦ ⟨fun h g hg ↦ h ⟨g, hg⟩, ?_⟩
  rintro h ⟨g, hg⟩
  exact h g hg

/-- The restriction of `ρ` to the kernel of its determinant has an invariant line exactly when some
nonzero vector `v` has its span `K ∙ v` preserved by every `ρ g` of determinant one. -/
theorem hasInvariantLine_comp_ker_det_subtype_iff_exists_mulVec_mem_span :
    (ρ.comp (GeneralLinearGroup.det.comp ρ).ker.subtype).HasInvariantLine ↔
      ∃ v ≠ 0, ∀ g, GeneralLinearGroup.det (ρ g) = 1 → (ρ g : Matrix n n K) *ᵥ v ∈ K ∙ v := by
  rw [hasInvariantLine_iff_exists_mulVec_mem_span]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ⟨fun h g hg ↦ h ⟨g, hg⟩, ?_⟩
  rintro h ⟨g, hg⟩
  exact h g hg

/-- **The dihedral obstruction.** If `ρ(h g h⁻¹) = ρ(g)⁻¹` and `ρ(g)² - 1` is invertible, then `ρ`
has no invariant line: `ρ g` would act on a common eigenvector by a scalar equal to its own
inverse, so `ρ(g)² - 1` would kill it. This applies to the standard two-dimensional representation
of `S₃` away from characteristic `3`, where `g` is a `3`-cycle and `h` a transposition. -/
theorem not_hasInvariantLine_of_apply_mul_mul_inv_eq_inv {g h : G}
    (hgh : ρ (h * g * h⁻¹) = (ρ g)⁻¹) (hdet : ((ρ g : Matrix n n K) ^ 2 - 1).det ≠ 0) :
    ¬ ρ.HasInvariantLine := by
  rintro hline
  obtain ⟨v, hv, hρ⟩ := hasInvariantLine_iff_exists_mulVec_eq_smul.1 hline
  -- An invertible matrix acts on `v` by a nonzero scalar.
  have hne {M : GL n K} {c : K} (hc : (M : Matrix n n K) *ᵥ v = c • v) : c ≠ 0 := by
    rintro rfl
    refine hv (mulVec_injective_of_isUnit M.isUnit ?_)
    rw [hc, zero_smul, mulVec_zero]
  obtain ⟨a, ha⟩ := hρ g
  obtain ⟨b, hb⟩ := hρ h
  -- `ρ(g)⁻¹` acts on `v` by `a⁻¹`.
  have hinv : (((ρ g)⁻¹ : GL n K) : Matrix n n K) *ᵥ v = a⁻¹ • v := by
    have h1 : (((ρ g)⁻¹ : GL n K) : Matrix n n K) *ᵥ ((ρ g : Matrix n n K) *ᵥ v) = v := by
      rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    rw [ha, mulVec_smul] at h1
    rw [← h1, smul_smul, inv_mul_cancel₀ (hne ha), one_smul, h1]
  -- Applying `ρ(h) ρ(g) = ρ(g)⁻¹ ρ(h)` to `v` gives `a b = a⁻¹ b`, so `a² = 1`.
  have hcomm : (ρ h : Matrix n n K) * ρ g = (((ρ g)⁻¹ : GL n K) : Matrix n n K) * ρ h := by
    rw [← Units.val_mul, ← Units.val_mul, ← hgh, ← map_mul, ← map_mul, inv_mul_cancel_right]
  have hsq : a * a = 1 := by
    have h1 := congrArg (· *ᵥ v) hcomm
    simp only [← mulVec_mulVec, ha, hb, mulVec_smul, hinv, smul_smul] at h1
    have hab : a * b = a⁻¹ * b := smul_left_injective _ hv (by rwa [mul_comm b a⁻¹] at h1)
    rw [← mul_inv_cancel₀ (hne ha), ← mul_right_cancel₀ (hne hb) hab]
  -- So `(ρ(g)² - 1) v = 0`, which forces `v = 0`.
  refine hv (eq_zero_of_mulVec_eq_zero hdet ?_)
  rw [sub_mulVec, one_mulVec, sq, ← mulVec_mulVec, ha, mulVec_smul, ha, smul_smul, hsq, one_smul,
    sub_self]

end Group

section Conj

variable {G : Type*} [Monoid G] {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]
  {ρ : G →* GL n K}

/-- Conjugating `ρ` by an invertible matrix `P` carries an invariant line `W` to its image under
`P`: the linear map of `P * ρ g * P⁻¹` is the conjugate of that of `ρ g` by `P`. -/
theorem HasInvariantLine.conj (h : ρ.HasInvariantLine) (P : GL n K) :
    ((MulAut.conj P : GL n K →* GL n K).comp ρ).HasInvariantLine := by
  obtain ⟨W, hW, hρ⟩ := h
  let e : (n → K) ≃ₗ[K] n → K :=
    LinearMap.GeneralLinearGroup.toLinearEquiv (GeneralLinearGroup.toLin P)
  refine ⟨W.map (e : (n → K) →ₗ[K] n → K), by rw [LinearEquiv.finrank_map_eq, hW], fun g ↦ ?_⟩
  have hconj : toLin' ((MulAut.conj P : GL n K →* GL n K).comp ρ g : Matrix n n K) =
      e.conj (toLin' (ρ g : Matrix n n K)) := by
    refine LinearMap.ext fun v ↦ ?_
    have he : e.symm v = ((P⁻¹ : GL n K) : Matrix n n K) *ᵥ v :=
      e.symm_apply_eq.2 (by simp [e, mulVec_mulVec])
    simp [LinearEquiv.conj_apply, he, e, mulVec_mulVec, mul_assoc]
  rw [hconj, LinearEquiv.map_mem_invtSubmodule_conj_iff]
  exact hρ g

/-- Having an invariant line is unchanged by conjugating `ρ` by an invertible matrix, that is, by
a change of basis of `n → K`. -/
@[simp]
theorem hasInvariantLine_conj_iff (P : GL n K) :
    ((MulAut.conj P : GL n K →* GL n K).comp ρ).HasInvariantLine ↔ ρ.HasInvariantLine := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj P⟩
  have h' := h.conj P⁻¹
  have hρ : (MulAut.conj P⁻¹ : GL n K →* GL n K).comp
      ((MulAut.conj P : GL n K →* GL n K).comp ρ) = ρ := by
    ext g : 1
    simp [mul_assoc]
  rwa [hρ] at h'

end Conj

section FinTwo

variable {G : Type*} [Monoid G] {K : Type*} [Field K] [IsAlgClosed K]

/-- **Equal diagonal entries give an invariant line.** Over an algebraically closed field, if
every `ρ g` is a `2 × 2` matrix with equal diagonal entries, then `ρ` has an invariant line. -/
theorem hasInvariantLine_of_forall_apply_one_one_eq {ρ : G →* GL (Fin 2) K}
    (hρ : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) K) 1 1 = (ρ g) 0 0) :
    ρ.HasInvariantLine := by
  by_cases hb : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) K) 0 1 = 0
  · -- The second basis vector is a common eigenvector.
    refine hasInvariantLine_iff_exists_mulVec_eq_smul.2
      ⟨Pi.single 1 1, by simp, fun g ↦ ⟨(ρ g : Matrix (Fin 2) (Fin 2) K) 1 1, ?_⟩⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hb g]
  -- Otherwise the diagonal entries of products force every `ρ g` to be `a + b N` for one fixed
  -- matrix `N = !![0, 1; r, 0]`, and an eigenvector `(1, s)` of `N`, with `s² = r`, is a common
  -- eigenvector.
  obtain ⟨g₀, hg₀⟩ := not_forall.1 hb
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare
    ((ρ g₀ : Matrix (Fin 2) (Fin 2) K) 1 0 / (ρ g₀ : Matrix (Fin 2) (Fin 2) K) 0 1)
  refine hasInvariantLine_iff_exists_mulVec_eq_smul.2 ⟨![1, s], by simp, fun g ↦ ?_⟩
  -- The equal diagonal entries of `ρ (g * g₀)` relate the off-diagonal entries of `ρ g`.
  have hprod := hρ (g * g₀)
  rw [map_mul, Units.val_mul] at hprod
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hρ g, hρ g₀] at hprod
  have hc : (ρ g : Matrix (Fin 2) (Fin 2) K) 1 0 =
      (ρ g : Matrix (Fin 2) (Fin 2) K) 0 1 * (s * s) := by
    rw [← hs, mul_div_assoc', eq_div_iff hg₀]
    linear_combination hprod
  refine ⟨(ρ g : Matrix (Fin 2) (Fin 2) K) 0 0 + (ρ g : Matrix (Fin 2) (Fin 2) K) 0 1 * s, ?_⟩
  ext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, hρ g, hc]
    ring

/-- **Two nontrivial projective classes.** Over an algebraically closed field, a representation
`ρ` by `2 × 2` matrices with no invariant line has values `ρ g₁`, `ρ g₂` whose classes in
`PGL(2, K)` are distinct and nontrivial. -/
theorem exists_mk_ne_one_of_not_hasInvariantLine {ρ : G →* GL (Fin 2) K}
    (hρ : ¬ ρ.HasInvariantLine) :
    ∃ g₁ g₂ : G, ProjGenLinGroup.mk (ρ g₁) ≠ 1 ∧ ProjGenLinGroup.mk (ρ g₂) ≠ 1 ∧
      ProjGenLinGroup.mk (ρ g₂) ≠ ProjGenLinGroup.mk (ρ g₁) := by
  -- A representation by scalars fixes every line, and if every class is `1` or the class of `A`,
  -- an eigenvector of `A` spans an invariant line.
  have hline {w : Fin 2 → K} (hw : w ≠ 0) (A : GL (Fin 2) K) {c : K}
      (hA : (A : Matrix (Fin 2) (Fin 2) K) *ᵥ w = c • w)
      (hall : ∀ g, ProjGenLinGroup.mk (ρ g) = 1 ∨ ProjGenLinGroup.mk (ρ g) = ProjGenLinGroup.mk A) :
      False := by
    refine hρ (hasInvariantLine_iff_exists_mulVec_eq_smul.2 ⟨w, hw, fun g ↦ ?_⟩)
    rcases hall g with h | h
    · exact ProjGenLinGroup.exists_mulVec_eq_smul_of_mk_eq_mk (A := 1) (c := 1)
        (by rw [h, map_one])
        (by rw [Units.val_one, one_mulVec, one_smul])
    · exact ProjGenLinGroup.exists_mulVec_eq_smul_of_mk_eq_mk h.symm hA
  obtain ⟨g₁, hg₁⟩ : ∃ g, ProjGenLinGroup.mk (ρ g) ≠ 1 := by
    by_contra! h
    exact hline (w := Pi.single 0 1) (by simp) 1 (c := 1)
      (by rw [Units.val_one, one_mulVec, one_smul]) fun g ↦ Or.inl (h g)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (toLin' (ρ g₁ : Matrix (Fin 2) (Fin 2) K))
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hw' : (ρ g₁ : Matrix (Fin 2) (Fin 2) K) *ᵥ w = c • w := by
    simpa using hw.apply_eq_smul
  obtain ⟨g₂, hg₂, hg₂₁⟩ : ∃ g, ProjGenLinGroup.mk (ρ g) ≠ 1 ∧
      ProjGenLinGroup.mk (ρ g) ≠ ProjGenLinGroup.mk (ρ g₁) := by
    by_contra! h
    exact hline hw.2 (ρ g₁) hw' fun g ↦ or_iff_not_imp_left.2 (h g)
  exact ⟨g₁, g₂, hg₁, hg₂, hg₂₁⟩

end FinTwo

end MonoidHom
