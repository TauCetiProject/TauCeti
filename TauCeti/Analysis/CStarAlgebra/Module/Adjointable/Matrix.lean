/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.FiniteProjective
public import TauCeti.Analysis.CStarAlgebra.Module.Gram
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Matrices as adjointable operators, and finitely generated modules as `pBⁿ`

This file writes the adjointable maps between standard Hilbert C⋆-modules as matrices. A matrix
over a C⋆-algebra `B` is an adjointable map between standard modules, and every adjointable map
`Bⁿ → Bᵐ` is such a matrix when `B` is unital. So projections in `L_B(Bⁿ)` become projection
matrices, and the Gram matrix of a Parseval frame of `E` is an explicit projection matrix `p` with
`E ≅ pBⁿ`. It also characterizes the positive matrices whose entries are adjointable operators on a
Hilbert C⋆-module `E`, by their quadratic forms on `Eⁿ`.

Conventions: a right Hilbert `B`-module is a `CStarModule Bᵐᵒᵖ`; the standard module `Bⁿ` is
`C⋆ᵐᵒᵈ(Bᵐᵒᵖ, n → Bᵐᵒᵖ)`; matrices act on column vectors by left multiplication; and `pBⁿ` is
`p.toAdjointableMap.rangeSubmodule`.

## Main declarations

* `CStarMatrix.toAdjointableMap`: left multiplication by a matrix, as an adjointable map.
* `CStarMatrix.toAdjointableMapStarAlgEquiv`: for unital `B`, the `⋆`-isomorphism
  `Mₙ(B) ≃⋆ₐ[ℂ] L_B(Bⁿ)`.
* `CStarMatrix.nonneg_iff_forall_sum_inner_adjointableMap_nonneg`: a matrix `M` of adjointable
  operators on `E` is positive if and only if `0 ≤ ∑ᵢⱼ ⟨xᵢ, Mᵢⱼ xⱼ⟩` for all `x : n → E`.
* `CStarModule.IsParsevalFrame.gramUnitary`: the unitary `E ≅ pBⁿ` given by the analysis map,
  where `p` is the Gram matrix.
* `CStarMatrix.exists_isStarProjection_nonempty_cStarModuleUnitary_iff_moduleFinite`: for unital
  `B`, a complete right Hilbert `B`-module is finitely generated if and only if it is unitarily
  isomorphic to some `pBⁿ`.
* `CStarMatrix.exists_isStarProjection_nonempty_linearEquiv`: for unital `B`, every finitely
  generated projective right `B`-module is `B`-linearly isomorphic to some `pBⁿ`.

## References

* John Roe, *Lectures on K-Theory and Operator Algebras*, Proposition 10.2.
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1 and
  Lemma 4.1.
-/

public section

open CStarModule MulOpposite TauCeti TauCeti.AdjointableMap
open scoped WithCStarModule Matrix ComplexOrder

namespace CStarMatrix

section NonUnital

variable {B m n k : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Fintype m] [Fintype n] [Fintype k]

/-- Left multiplication of column vectors by a matrix `M ∈ M_{m×n}(B)`, as an adjointable map
`Bⁿ → Bᵐ` of right Hilbert `B`-modules. -/
noncomputable def toAdjointableMap (M : CStarMatrix m n B) :
    AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, n → Bᵐᵒᵖ) C⋆ᵐᵒᵈ(Bᵐᵒᵖ, m → Bᵐᵒᵖ) where
  toContinuousLinearMap := toCLM (ofMatrix (Matrix.of fun j i ↦ op (M i j)))
  adjoint' := toCLM (ofMatrix (Matrix.of fun j i ↦ op (M i j))).conjTranspose
  inner_map_eq' _ _ := inner_toCLM_conjTranspose_right.symm

theorem toContinuousLinearMap_toAdjointableMap (M : CStarMatrix m n B) :
    M.toAdjointableMap.toContinuousLinearMap =
      toCLM (ofMatrix (Matrix.of fun j i ↦ op (M i j))) :=
  (rfl)

@[simp]
theorem unop_toAdjointableMap_apply (M : CStarMatrix m n B) (a : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, n → Bᵐᵒᵖ))
    (i : m) : unop (M.toAdjointableMap a i) = ∑ j, M i j * unop (a j) := by
  rw [← AdjointableMap.toContinuousLinearMap_apply, toContinuousLinearMap_toAdjointableMap]
  simp [toCLM_apply_eq_sum, Finset.unop_sum]

@[simp]
theorem adjoint_toAdjointableMap (M : CStarMatrix m n B) :
    M.toAdjointableMap.adjoint = M.conjTranspose.toAdjointableMap := by
  have h : (ofMatrix (Matrix.of fun j i ↦ op (M i j))).conjTranspose =
      ofMatrix (Matrix.of fun j i ↦ op (M.conjTranspose i j)) := by
    ext i j
    simp only [CStarMatrix.conjTranspose_apply, ofMatrix_apply, Matrix.of_apply, op_star]
  refine AdjointableMap.ext fun a ↦ ?_
  conv_lhs => simp only [toAdjointableMap, adjoint_mk_apply, h]
  exact (DFunLike.congr_fun (toContinuousLinearMap_toAdjointableMap
    M.conjTranspose) a).symm

@[simp]
theorem toAdjointableMap_zero : (0 : CStarMatrix m n B).toAdjointableMap = 0 :=
  AdjointableMap.ext fun a ↦ by
    ext i
    apply unop_injective
    simp

@[simp]
theorem toAdjointableMap_add (M N : CStarMatrix m n B) :
    (M + N).toAdjointableMap = M.toAdjointableMap + N.toAdjointableMap :=
  AdjointableMap.ext fun a ↦ by
    ext i
    apply unop_injective
    simp [add_mul, Finset.sum_add_distrib]

@[simp]
theorem toAdjointableMap_smul (c : ℂ) (M : CStarMatrix m n B) :
    (c • M).toAdjointableMap = c • M.toAdjointableMap :=
  AdjointableMap.ext fun a ↦ by
    ext i
    apply unop_injective
    simp [Finset.smul_sum, smul_mul_assoc]

@[simp]
theorem toAdjointableMap_neg (M : CStarMatrix m n B) :
    (-M).toAdjointableMap = -M.toAdjointableMap :=
  AdjointableMap.ext fun a ↦ by
    ext i
    apply unop_injective
    simp [neg_mul, Finset.sum_neg_distrib]

@[simp]
theorem toAdjointableMap_sub (M N : CStarMatrix m n B) :
    (M - N).toAdjointableMap = M.toAdjointableMap - N.toAdjointableMap :=
  AdjointableMap.ext fun a ↦ by
    ext i
    apply unop_injective
    simp [sub_mul, Finset.sum_sub_distrib]

theorem toAdjointableMap_injective :
    Function.Injective (toAdjointableMap : CStarMatrix m n B → _) := by
  intro M N h
  have h' := congrArg AdjointableMap.toContinuousLinearMap h
  rw [toContinuousLinearMap_toAdjointableMap, toContinuousLinearMap_toAdjointableMap] at h'
  ext i j
  exact op_injective (congrArg (fun T ↦ T j i) (toCLM_injective h'))

@[simp]
theorem toAdjointableMap_inj {M N : CStarMatrix m n B} :
    M.toAdjointableMap = N.toAdjointableMap ↔ M = N :=
  toAdjointableMap_injective.eq_iff

@[simp]
theorem toAdjointableMap_mul (M : CStarMatrix m n B) (N : CStarMatrix n k B) :
    (M * N).toAdjointableMap = M.toAdjointableMap.comp N.toAdjointableMap :=
  AdjointableMap.ext fun a ↦ by
    ext i
    apply unop_injective
    simp only [comp_apply, unop_toAdjointableMap_apply, mul_apply, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    exact Finset.sum_comm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]

/-- The Gram matrix of `x` acts on `Bⁿ` as analysis after synthesis. -/
theorem toAdjointableMap_gram (x : n → E) :
    (gram B x).toAdjointableMap = (analysis Bᵐᵒᵖ x).comp (synthesis Bᵐᵒᵖ x) :=
  AdjointableMap.ext fun a ↦ by
    ext i
    apply unop_injective
    rw [comp_apply, unop_analysis_synthesis_apply, unop_toAdjointableMap_apply]

end NonUnital

section Unital

variable {B m n : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [Fintype m] [Fintype n]

@[simp]
theorem toAdjointableMap_one [DecidableEq n] : (1 : CStarMatrix n n B).toAdjointableMap = 1 :=
  AdjointableMap.ext fun a ↦ by
    ext i
    apply unop_injective
    simp [one_apply]

theorem toAdjointableMap_surjective :
    Function.Surjective (toAdjointableMap : CStarMatrix m n B → _) := by
  classical
  intro T
  refine ⟨ofMatrix (Matrix.of fun i j ↦
    unop (T ((WithCStarModule.equiv Bᵐᵒᵖ (n → Bᵐᵒᵖ)).symm (Pi.single j 1)) i)),
    AdjointableMap.ext fun a ↦ ?_⟩
  ext i
  apply unop_injective
  rw [unop_toAdjointableMap_apply]
  have h := (isParsevalFrame_single (A := Bᵐᵒᵖ) (ι := n)).sum_inner_smul_map T.toCoeffLinearMap a
  simpa [WithCStarModule.inner_single_left, WithCStarModule.inner_def, Finset.unop_sum] using
    congrArg (fun v ↦ unop (v i)) h

variable (B n) in
/-- The `⋆`-isomorphism `Mₙ(B) ≃⋆ₐ[ℂ] L_B(Bⁿ)` over a unital C⋆-algebra `B`: a matrix acts on
column vectors by left multiplication. -/
noncomputable def toAdjointableMapStarAlgEquiv :
    CStarMatrix n n B ≃⋆ₐ[ℂ]
      AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, n → Bᵐᵒᵖ) C⋆ᵐᵒᵈ(Bᵐᵒᵖ, n → Bᵐᵒᵖ) :=
  StarAlgEquiv.ofBijective
    ({ toFun := toAdjointableMap
       map_smul' := toAdjointableMap_smul
       map_zero' := toAdjointableMap_zero
       map_add' := toAdjointableMap_add
       map_mul' := fun M N ↦ (toAdjointableMap_mul M N).trans (AdjointableMap.mul_def _ _).symm
       map_star' := fun M ↦
         ((congrArg toAdjointableMap (star_eq_conjTranspose (M := M))).trans
           (adjoint_toAdjointableMap M).symm).trans (AdjointableMap.star_eq_adjoint _).symm } :
      CStarMatrix n n B →⋆ₙₐ[ℂ]
        AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, n → Bᵐᵒᵖ) C⋆ᵐᵒᵈ(Bᵐᵒᵖ, n → Bᵐᵒᵖ))
    ⟨toAdjointableMap_injective, toAdjointableMap_surjective⟩

@[simp]
theorem toAdjointableMapStarAlgEquiv_apply (M : CStarMatrix n n B) :
    toAdjointableMapStarAlgEquiv B n M = M.toAdjointableMap :=
  (rfl)

@[simp]
theorem toAdjointableMap_toAdjointableMapStarAlgEquiv_symm
    (T : AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, n → Bᵐᵒᵖ) C⋆ᵐᵒᵈ(Bᵐᵒᵖ, n → Bᵐᵒᵖ)) :
    ((toAdjointableMapStarAlgEquiv B n).symm T).toAdjointableMap = T := by
  rw [← toAdjointableMapStarAlgEquiv_apply, StarAlgEquiv.apply_symm_apply]

@[simp]
theorem toAdjointableMapStarAlgEquiv_symm_toAdjointableMap (M : CStarMatrix n n B) :
    (toAdjointableMapStarAlgEquiv B n).symm M.toAdjointableMap = M := by
  rw [← toAdjointableMapStarAlgEquiv_apply, StarAlgEquiv.symm_apply_apply]

/-- The matrix of an adjointable operator `T` on `Bⁿ` has entries `T(eⱼ)ᵢ`, where `eⱼ` is the
standard basis. -/
@[simp]
theorem toAdjointableMapStarAlgEquiv_symm_apply_apply [DecidableEq n]
    (T : AdjointableMap Bᵐᵒᵖ C⋆ᵐᵒᵈ(Bᵐᵒᵖ, n → Bᵐᵒᵖ) C⋆ᵐᵒᵈ(Bᵐᵒᵖ, n → Bᵐᵒᵖ)) (i j : n) :
    (toAdjointableMapStarAlgEquiv B n).symm T i j =
      unop (T ((WithCStarModule.equiv Bᵐᵒᵖ (n → Bᵐᵒᵖ)).symm (Pi.single j 1)) i) := by
  conv_rhs => rw [← toAdjointableMap_toAdjointableMapStarAlgEquiv_symm T]
  rw [unop_toAdjointableMap_apply]
  simp [Pi.single_apply, apply_ite unop]

end Unital

section AdjointableEntries

/-- A matrix of adjointable operators on a complete Hilbert C⋆-module `E` is positive in the
C⋆-algebra `CStarMatrix n n (AdjointableMap A E E)` if and only if all of its quadratic forms
`∑ i, ∑ j, ⟪x i, M i j (x j)⟫_A` are positive in `A`. This is the Hilbert-module form of
`CStarMatrix.nonneg_iff_forall_sum_inner_nonneg`. -/
theorem nonneg_iff_forall_sum_inner_adjointableMap_nonneg {A E n : Type*} [Fintype n]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]
    {M : CStarMatrix n n (AdjointableMap A E E)} :
    0 ≤ M ↔ ∀ x : n → E, 0 ≤ ∑ i, ∑ j, inner A (x i) (M i j (x j)) := by
  refine ⟨fun hM x ↦ ?_, fun h ↦ nonneg_iff_forall_sum_nonneg.mpr fun T ↦
    AdjointableMap.nonneg_iff_forall_inner_nonneg.mpr fun x ↦ ?_⟩
  · obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    have h : ∑ i, ∑ j, inner A (x i) ((star R * R) i j (x j)) =
        ∑ k, inner A (∑ i, R k i (x i)) (∑ j, R k j (x j)) := by
      simp only [mul_apply, star_apply, _root_.sum_apply, CStarModule.inner_sum_left,
        CStarModule.inner_sum_right, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
      exact Finset.sum_comm_cycle.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
    rw [h]
    exact Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg
  · simpa only [_root_.sum_apply, CStarModule.inner_sum_right, mul_apply_eq_comp, star_eq_adjoint,
      adjoint_inner_right] using h fun i ↦ T i x

end AdjointableEntries

end CStarMatrix

namespace CStarModule.IsParsevalFrame

variable {B E n : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [Fintype n]
  {x : n → E}

/-- For a finite Parseval frame `x` with Gram matrix `p`, the range `pBⁿ` of `p` is the range of
the analysis map of `x`. -/
theorem rangeSubmodule_toAdjointableMap_gram (hx : IsParsevalFrame Bᵐᵒᵖ x) :
    (CStarMatrix.gram B x).toAdjointableMap.rangeSubmodule =
      (analysis Bᵐᵒᵖ x).rangeSubmodule := by
  rw [CStarMatrix.toAdjointableMap_gram, hx.rangeSubmodule_analysis_comp_synthesis]

/-- The analysis map `z ↦ (⟨x i, z⟩_B)_i` of a finite Parseval frame `x`, as a unitary from `E`
onto `pBⁿ`, where `p` is the Gram matrix of `x`. -/
noncomputable def gramUnitary (hx : IsParsevalFrame Bᵐᵒᵖ x) :
    CStarModuleUnitary Bᵐᵒᵖ E (CStarMatrix.gram B x).toAdjointableMap.rangeSubmodule :=
  rangeUnitary (V := analysis Bᵐᵒᵖ x)
    (by rw [adjoint_analysis]; exact hx.synthesis_comp_analysis_eq_id)
    hx.rangeSubmodule_toAdjointableMap_gram

@[simp]
theorem coe_gramUnitary_apply (hx : IsParsevalFrame Bᵐᵒᵖ x) (z : E) :
    (hx.gramUnitary z : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, n → Bᵐᵒᵖ)) = analysis Bᵐᵒᵖ x z := by
  rw [gramUnitary, coe_rangeUnitary_apply]

@[simp]
theorem gramUnitary_symm_apply (hx : IsParsevalFrame Bᵐᵒᵖ x)
    (y : (CStarMatrix.gram B x).toAdjointableMap.rangeSubmodule) :
    hx.gramUnitary.symm y = synthesis Bᵐᵒᵖ x (y : C⋆ᵐᵒᵈ(Bᵐᵒᵖ, n → Bᵐᵒᵖ)) := by
  rw [gramUnitary, rangeUnitary_symm_apply, adjoint_analysis]

end CStarModule.IsParsevalFrame

namespace CStarMatrix

/-- A complete right Hilbert module over a unital C⋆-algebra `B` is finitely generated as an
algebraic module if and only if it is unitarily isomorphic to `pBⁿ` for some `n` and some
projection `p ∈ Mₙ(B)`. -/
theorem exists_isStarProjection_nonempty_cStarModuleUnitary_iff_moduleFinite
    {B E : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Module Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [CompleteSpace E] :
    (∃ (n : ℕ) (p : CStarMatrix (Fin n) (Fin n) B),
      IsStarProjection p ∧
        Nonempty (CStarModuleUnitary Bᵐᵒᵖ E p.toAdjointableMap.rangeSubmodule)) ↔
      Module.Finite Bᵐᵒᵖ E := by
  constructor
  · rintro ⟨n, p, hp, hU⟩
    have h := AdjointableMap.exists_isStarProjection_nonempty_cStarModuleUnitary_iff_moduleFinite
      (A := Bᵐᵒᵖ) (E := E)
    have hp' : IsStarProjection p.toAdjointableMap := by
      simpa only [toAdjointableMapStarAlgEquiv_apply] using
        hp.map (toAdjointableMapStarAlgEquiv B (Fin n))
    exact h.mp ⟨n, _, hp', hU⟩
  · intro _
    obtain ⟨n, x, hx⟩ := exists_isParsevalFrame_of_finite (A := Bᵐᵒᵖ) (E := E)
    exact ⟨n, gram B x, isStarProjection_gram hx, ⟨hx.gramUnitary⟩⟩

/-- Every finitely generated projective right module over a unital C⋆-algebra `B` is isomorphic, as
a `B`-module, to `pBⁿ` for some projection `p ∈ Mₙ(B)`. -/
theorem exists_isStarProjection_nonempty_linearEquiv (B P : Type*) [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [AddCommGroup P] [Module Bᵐᵒᵖ P] [Module.Finite Bᵐᵒᵖ P]
    [Module.Projective Bᵐᵒᵖ P] :
    ∃ (n : ℕ) (p : CStarMatrix (Fin n) (Fin n) B),
      IsStarProjection p ∧ Nonempty (P ≃ₗ[Bᵐᵒᵖ] p.toAdjointableMap.rangeSubmodule) := by
  obtain ⟨n, q, hq, he⟩ :=
    TauCeti.AdjointableMap.exists_isStarProjection_nonempty_linearEquiv Bᵐᵒᵖ P
  refine ⟨n, (toAdjointableMapStarAlgEquiv B (Fin n)).symm q,
    hq.map (toAdjointableMapStarAlgEquiv B (Fin n)).symm, ?_⟩
  rwa [toAdjointableMap_toAdjointableMapStarAlgEquiv_symm]

end CStarMatrix
