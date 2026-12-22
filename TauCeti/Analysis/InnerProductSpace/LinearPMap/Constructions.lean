/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Opus 5
-/
/-
Adapted from: Spectra (https://github.com/adambornemann-glitch/Spectra),
`Spectra/Operator/KatoRellich.lean` and `Spectra/Operator/Bounded.lean`,
commit `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`,
Copyright (c) 2026 Spectra Formalization Project,
released under the Apache 2.0 license.  The full attribution and the changes
made here are recorded in the `## Provenance` section of the module
documentation below.
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ArrowCongr
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
public import TauCeti.Topology.Algebra.Module.LinearPMap.Conj
public import TauCeti.LinearAlgebra.LinearPMap.Shift

/-!
# Bounded perturbations and unitary conjugation of partial linear maps

* `LinearPMap.isSelfAdjoint_toPMap_top`: a bounded self-adjoint operator,
  viewed as a partial map on the full domain, is self-adjoint.
* `LinearPMap.isSelfAdjoint_zero`: the zero operator, defined everywhere, is self-adjoint.
* `LinearPMap.isSelfAdjoint_perturb_bounded`: adding a bounded self-adjoint
  operator to a self-adjoint partial map preserves self-adjointness.
* `IsSelfAdjoint.subScalar_ofReal`: a real scalar shift `A - γ` of a self-adjoint
  partial map is self-adjoint.
* `LinearPMap.re_inner_subScalar_nonneg_of_lowerBound`: if `γ` is a lower bound of `A`,
  then `A - γ` has nonnegative quadratic form.
* `LinearPMap.adjoint_conj`: for any partial map `A` and a linear isometric
  equivalence `U`, the adjoint of the conjugate `U A U⁻¹` (see `LinearPMap.conj`)
  is `U A† U⁻¹`, the case `a = c` of `LinearPMap.adjoint_arrowCongr`.
* `LinearPMap.isSelfAdjoint_conj_iff`: `U A U⁻¹` is self-adjoint exactly when
  `A` is.
* `LinearPMap.re_inner_conj_nonneg`: `U A U⁻¹` has nonnegative quadratic form when
  `A` has.

The algebraic, domain-defined perturbation API is in
`TauCeti.LinearAlgebra.LinearPMap.Perturbation`, and conjugation by linear and
continuous linear equivalences in `TauCeti.LinearAlgebra.LinearPMap.Conj` and
`TauCeti.Topology.Algebra.Module.LinearPMap.Conj`.

## Provenance

* **Original repository:** Spectra, commit `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`.
* **Original declarations:** `Spectra.Operator.perturbedOp` (with
  `perturbedOp_domain`, `perturbedOp_apply`) in `Spectra/Operator/KatoRellich.lean`;
  the self-adjointness obligation inside `Spectra.Operator.SelfAdjointOperator.ofBounded`
  in `Spectra/Operator/Bounded.lean`.
* **Original authors / copyright / licence:** Copyright (c) 2026 Spectra
  Formalization Project, Apache 2.0.  Apache 2.0 §4(b): **modified** — see below.
  §4(c): notices retained here and in the file header.
* **Adaptation:** the bounded self-adjointness result is stated using Mathlib's
  `LinearPMap` and its `VAdd` operation.
-/

public section

namespace LinearPMap

open scoped InnerProductSpace


section HilbertSpace

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section Bounded

variable [CompleteSpace H]

/-- A bounded self-adjoint operator is self-adjoint as a partial map on `⊤`. -/
theorem isSelfAdjoint_toPMap_top {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint ((T : H →ₗ[𝕜] H).toPMap ⊤) := by
  have hdense : Dense ((⊤ : Submodule 𝕜 H) : Set H) := by
    rw [Submodule.top_coe]; exact dense_univ
  have hTadj : ContinuousLinearMap.adjoint T = T :=
    (ContinuousLinearMap.star_eq_adjoint T).symm.trans hT
  rw [_root_.LinearPMap.isSelfAdjoint_def,
    ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense T hdense, hTadj]

/-- The zero operator, defined everywhere, is self-adjoint: it is the bounded self-adjoint
operator `0` as a partial map on `⊤`. -/
theorem isSelfAdjoint_zero : IsSelfAdjoint (0 : H →ₗ.[𝕜] H) := by
  have h : (0 : H →ₗ.[𝕜] H) = ((0 : H →L[𝕜] H) : H →ₗ[𝕜] H).toPMap ⊤ := by
    ext <;> simp [zero_apply]
  rw [h]
  exact isSelfAdjoint_toPMap_top (IsSelfAdjoint.zero _)

/-- **Bounded Kato--Rellich.** Adding a bounded self-adjoint endomorphism to a
self-adjoint partial map preserves self-adjointness and its domain. -/
theorem isSelfAdjoint_perturb_bounded {A : H →ₗ.[𝕜] H} (hA : IsSelfAdjoint A)
    {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (T.toLinearMap +ᵥ A) := by
  set B := T.toLinearMap +ᵥ A
  have hB_apply (x : A.domain) : B x = T (x : H) + A x := by
    -- The argument type depends on the partial map's domain. Rewriting `hB`
    -- under the application is not well-typed; unfold the local abbreviation
    -- without rewriting the dependent argument, then use the public law.
    change (T.toLinearMap +ᵥ A) x = T (x : H) + A x
    exact LinearPMap.vadd_apply T.toLinearMap A x
  have hdense : Dense (A.domain : Set H) := hA.dense_domain
  have hsymA : A.IsFormalAdjoint A := hA.isFormalAdjoint
  have hTadj : ContinuousLinearMap.adjoint T = T :=
    (ContinuousLinearMap.star_eq_adjoint T).symm.trans hT
  have hTsym : ∀ u v : H, ⟪T u, v⟫_𝕜 = ⟪u, T v⟫_𝕜 := by
    intro u v
    rw [← ContinuousLinearMap.adjoint_inner_left, hTadj]
  -- `B` is symmetric
  have hsymB : B.IsFormalAdjoint B := by
    intro x y
    rw [hB_apply x, hB_apply y, inner_add_left, inner_add_right,
      hsymA x y, hTsym (x : H) (y : H)]
  -- `T` contributes a continuous term, so `B` and `A` have the same adjoint domain
  have hsub : ∀ y : H, y ∈ (_root_.LinearPMap.adjoint B).domain → y ∈ A.domain := by
    intro y hy
    rw [_root_.LinearPMap.mem_adjoint_domain_iff] at hy
    have hTcont : Continuous fun x : A.domain => ⟪y, T (x : H)⟫_𝕜 :=
      ((innerSL 𝕜 y).comp (T.comp (Submodule.subtypeL A.domain))).continuous
    have hAcont : Continuous ((innerₛₗ 𝕜 y).comp A.toFun) := by
      have hsplit : (fun x : A.domain => ((innerₛₗ 𝕜 y).comp A.toFun) x)
          = fun x : A.domain =>
              ((innerₛₗ 𝕜 y).comp B.toFun) x - ⟪y, T (x : H)⟫_𝕜 := by
        funext x
        simp only [LinearMap.comp_apply, LinearPMap.toFun_eq_coe,
          innerₛₗ_apply_apply]
        rw [hB_apply x, inner_add_right]
        abel
      have hcont : Continuous fun x : A.domain => ((innerₛₗ 𝕜 y).comp A.toFun) x := by
        rw [hsplit]; exact hy.sub hTcont
      exact hcont
    have hmemA : y ∈ (_root_.LinearPMap.adjoint A).domain :=
      (_root_.LinearPMap.mem_adjoint_domain_iff (T := A) y).mpr hAcont
    rwa [_root_.LinearPMap.isSelfAdjoint_def.mp hA] at hmemA
  -- symmetry gives `B ≤ B†`; the domain inclusion above makes it an equality
  have hle : B ≤ _root_.LinearPMap.adjoint B :=
    _root_.LinearPMap.IsFormalAdjoint.le_adjoint (T := B) (S := B) hdense hsymB
  have hdomeq : B.domain = (_root_.LinearPMap.adjoint B).domain :=
    le_antisymm hle.1 (fun y hy => hsub y hy)
  rw [_root_.LinearPMap.isSelfAdjoint_def]
  exact (_root_.LinearPMap.eq_of_le_of_domain_eq hle hdomeq).symm

/-- A real shift of a self-adjoint operator is self-adjoint. -/
theorem _root_.IsSelfAdjoint.subScalar_ofReal {A : H →ₗ.[𝕜] H} (hA : IsSelfAdjoint A) (γ : ℝ) :
    IsSelfAdjoint (A.subScalar (γ : 𝕜)) := by
  have hT : IsSelfAdjoint (0 - (γ : 𝕜) • (1 : H →L[𝕜] H)) :=
    (IsSelfAdjoint.zero _).sub
      (IsSelfAdjoint.smul (RCLike.conj_ofReal γ : IsSelfAdjoint (γ : 𝕜)) (IsSelfAdjoint.one _))
  have h := LinearPMap.subScalar_vadd (A := A) 0 (γ : 𝕜)
  rw [zero_vadd] at h
  -- identify the shift `0 - γ • id` with the coercion of the bounded operator `0 - γ • 1`
  have hcoe : ((0 - (γ : 𝕜) • 1 : H →L[𝕜] H) : H →ₗ[𝕜] H) = 0 - (γ : 𝕜) • LinearMap.id := by
    rw [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_zero,
      ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_one,
      Module.End.one_eq_id]
  rw [h, ← hcoe]
  exact isSelfAdjoint_perturb_bounded hA hT

end Bounded

/-- If `γ` is a lower bound of the quadratic form of `A`, then `A - γ` has nonnegative quadratic
form. -/
theorem re_inner_subScalar_nonneg_of_lowerBound {A : H →ₗ.[𝕜] H} {γ : ℝ}
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪A x, (x : H)⟫_𝕜)
    (x : (A.subScalar (γ : 𝕜)).domain) :
    0 ≤ RCLike.re ⟪A.subScalar (γ : 𝕜) x, (x : H)⟫_𝕜 := by
  rw [subScalar_apply, inner_sub_left, inner_smul_left, RCLike.conj_ofReal, _root_.map_sub,
    sub_nonneg, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  exact hγ ⟨x, A.subScalar_domain (γ : 𝕜) ▸ x.property⟩

section Conj

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']

/-! The conjugate `U A U⁻¹` by a linear isometric equivalence `U` is written
`A.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')`, the form in which the conjugation lemmas for continuous
linear equivalences (density, closedness, resolvents, spectra) apply. -/

/-- Conjugation by a linear isometric equivalence preserves formal adjointness. -/
theorem IsFormalAdjoint.conj {T S : H →ₗ.[𝕜] H} (h : T.IsFormalAdjoint S) (U : H ≃ₗᵢ[𝕜] H') :
    (T.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).IsFormalAdjoint
      (S.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')) := by
  simpa only [arrowCongr_self] using h.arrowCongr U U

/-- Conjugation by a linear isometric equivalence preserves nonnegativity of the quadratic form:
`⟪U A U⁻¹ y, y⟫ = ⟪A (U⁻¹ y), U⁻¹ y⟫`. -/
theorem re_inner_conj_nonneg {A : H →ₗ.[𝕜] H} (U : H ≃ₗᵢ[𝕜] H')
    (hA : ∀ x : A.domain, 0 ≤ RCLike.re ⟪A x, (x : H)⟫_𝕜)
    (y : (A.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).domain) :
    0 ≤ RCLike.re ⟪A.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H') y, (y : H')⟫_𝕜 := by
  simpa [LinearIsometryEquiv.inner_map_eq_flip] using hA ⟨_, mem_conj_domain_iff.1 y.property⟩

variable [CompleteSpace H] [CompleteSpace H']

/-- **Adjoint of a unitary conjugate.** For a linear isometric equivalence `U`,
`(U A U⁻¹)† = U A† U⁻¹`. -/
@[simp]
theorem adjoint_conj (A : H →ₗ.[𝕜] H) (U : H ≃ₗᵢ[𝕜] H') :
    (A.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H'))† = (A†).conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H') := by
  simpa only [arrowCongr_self] using adjoint_arrowCongr A U U

/-- Conjugation by a linear isometric equivalence preserves self-adjointness. -/
theorem _root_.IsSelfAdjoint.conj {A : H →ₗ.[𝕜] H} (hA : IsSelfAdjoint A)
    (U : H ≃ₗᵢ[𝕜] H') : IsSelfAdjoint (A.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')) := by
  rw [isSelfAdjoint_def, adjoint_conj, isSelfAdjoint_def.1 hA]

/-- A unitary conjugate `U A U⁻¹` is self-adjoint exactly when `A` is. -/
@[simp]
theorem isSelfAdjoint_conj_iff {A : H →ₗ.[𝕜] H} (U : H ≃ₗᵢ[𝕜] H') :
    IsSelfAdjoint (A.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')) ↔ IsSelfAdjoint A :=
  ⟨fun h ↦ by simpa using h.conj U.symm, (·.conj U)⟩

/-- If `T : H →L[𝕜] H` preserves the domain of `D`, then `U.conjStarAlgEquiv T` preserves the
domain of `D.conj U`. -/
theorem conjStarAlgEquiv_mem_conj_domain (U : H ≃ₗᵢ[𝕜] H') (D : H →ₗ.[𝕜] H)
    {T : H →L[𝕜] H} (hT : ∀ {x : H}, x ∈ D.domain → T x ∈ D.domain)
    {y : H'} (hy : y ∈ (D.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).domain) :
    U.conjStarAlgEquiv T y ∈ (D.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).domain := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
  exact conj_mem_domain (U : H ≃L[𝕜] H') D hT hy

/-- Evaluating `D.conj U` on `(U.conjStarAlgEquiv T) y` applies `U` to `D (T (U.symm y))`. -/
theorem conj_apply_conjStarAlgEquiv (U : H ≃ₗᵢ[𝕜] H') (D : H →ₗ.[𝕜] H)
    {T : H →L[𝕜] H} (hT : ∀ {x : H}, x ∈ D.domain → T x ∈ D.domain)
    (y : (D.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).domain)
    (hmem : U.conjStarAlgEquiv T y ∈ (D.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).domain :=
      conjStarAlgEquiv_mem_conj_domain U D hT y.property) :
    D.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H') ⟨U.conjStarAlgEquiv T y, hmem⟩ =
      U (D ⟨T (U.symm y), hT (by simpa using (mem_conj_domain_iff
        (e := ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H'))).1 y.property)⟩) := by
  simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply,
    ← LinearIsometryEquiv.toContinuousLinearEquiv_symm,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
    conj_apply_comp_conj (U : H ≃L[𝕜] H') D hT y

/-- Evaluating `U.conjStarAlgEquiv T` on `(D.conj U) y` applies `U` to `T (D (U.symm y))`. -/
theorem conjStarAlgEquiv_apply_conj (U : H ≃ₗᵢ[𝕜] H') (D : H →ₗ.[𝕜] H)
    (T : H →L[𝕜] H) (y : (D.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H')).domain) :
    U.conjStarAlgEquiv T (D.conj ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H') y) =
      U (T (D ⟨U.symm y, by simpa using (mem_conj_domain_iff
        (e := ((U : H ≃L[𝕜] H') : H ≃ₗ[𝕜] H'))).1 y.property⟩)) := by
  simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply,
    ← LinearIsometryEquiv.toContinuousLinearEquiv_symm,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
    comp_conj_apply_conj (U : H ≃L[𝕜] H') D T y

end Conj

end HilbertSpace

end LinearPMap
