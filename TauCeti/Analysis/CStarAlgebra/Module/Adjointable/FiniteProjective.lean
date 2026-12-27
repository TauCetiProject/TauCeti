/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Projective
public import TauCeti.Analysis.CStarAlgebra.Module.Action
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.DenseRange
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Frame
public import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Range
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.ClosedRange

/-!
# Hilbert C⋆-module structures on finitely generated projective modules

Let `A` be a unital C⋆-algebra. This file shows that a finitely generated projective `A`-module
carries essentially one structure of complete Hilbert C⋆-module, so that the algebraic and the
Hermitian theory of these modules have the same isomorphism classes.

* *Maps.* Let `E` be a complete Hilbert C⋆-module that is finitely generated as an algebraic module.
  It has a finite Parseval frame `x`, and every `A`-linear map `T : E → F` into a Hilbert C⋆-module
  is the finite sum `∑ i, θ_{T (x i), x i}` of rank-one operators. So `T` is bounded, adjointable
  and module-compact.
* *Uniqueness.* An `A`-linear isomorphism `T : E ≃ F` of complete Hilbert C⋆-modules is therefore
  adjointable, and its polar decomposition `T = U |T|` has a unitary `U : E ≃ F`. Thus two Hilbert
  C⋆-module structures on one finitely generated module are unitarily isomorphic: the choice of
  `A`-valued inner product does not matter up to isomorphism.
* *Existence.* A finitely generated projective module is the range of an idempotent `A`-linear
  endomorphism of some `A^n`. That idempotent is adjointable by the first point, so its range is
  orthogonally complemented, and hence is the range of a projection `p`. The range of `p` is a
  complete Hilbert C⋆-module.

For `A = C(X)` with `X` compact Hausdorff, the finitely generated projective modules are the modules
of sections of complex vector bundles, by Swan's theorem. A Hilbert C⋆-module structure is then a
continuous Hermitian metric on the bundle, and the uniqueness statement is the independence of the
metric.

Modules are left `A`-modules. For right Hilbert `B`-modules take `A = Bᵐᵒᵖ`.

## Main declarations

* `LinearMap.toAdjointableMap`: an `A`-linear map out of a finitely generated complete Hilbert
  C⋆-module, as an adjointable map. `LinearMap.toAdjointableMap_eq_sum_rankOne` and
  `LinearMap.adjoint_toAdjointableMap_apply` compute it and its adjoint in a Parseval frame, and
  `LinearMap.toAdjointableMapEquiv` is the resulting additive equivalence.
* `LinearEquiv.toCStarModuleUnitary`: the unitary part of an `A`-linear isomorphism.
* `TauCeti.CStarModuleUnitary.nonempty_iff_nonempty_linearEquiv`: two complete Hilbert C⋆-modules,
  one of them finitely generated, are unitarily isomorphic if and only if they are isomorphic as
  `A`-modules.
* `TauCeti.AdjointableMap.exists_isStarProjection_nonempty_unitary_iff_finite`: a complete Hilbert
  C⋆-module is finitely generated if and only if it is unitarily isomorphic to the range of a
  projection on some `A^n`.
* `Module.Projective.exists_isStarProjection_nonempty_linearEquiv`: every finitely generated
  projective `A`-module is isomorphic to the range of a projection on some `A^n`.

## References

* John Roe, *Lectures on K-Theory and Operator Algebras*, Proposition 10.2.
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 3.
* Michael Frank and David R. Larson, *Frames in Hilbert C⋆-modules and C⋆-algebras*,
  J. Operator Theory 48 (2002).
-/

public section

open CStarModule TauCeti TauCeti.AdjointableMap
open scoped WithCStarModule

variable {A E F G : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [Module A F] [CStarModule A F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [Module A G] [CStarModule A G]

/-! ### Linear maps out of a finitely generated module are adjointable -/

namespace LinearMap

/-- In a Parseval frame `x`, an `A`-linear map is `T = ∑ i, θ_{T (x i), x i}`. -/
private theorem coe_eq_sum_rankOne {ι : Type*} [Fintype ι] {x : ι → E} (hx : IsParsevalFrame A x)
    (T : E →ₗ[A] F) : ⇑T = ⇑(∑ i, rankOne A (T (x i)) (x i)) := by
  ext z
  conv_lhs => rw [← isParsevalFrame_iff.mp hx z]
  simp [map_sum]

variable [CompleteSpace E] [Module.Finite A E]

/-- An `A`-linear map out of a complete Hilbert C⋆-module that is finitely generated as an algebraic
module over the unital C⋆-algebra `A`, as an adjointable map. The codomain need not be complete. -/
noncomputable def toAdjointableMap (T : E →ₗ[A] F) : AdjointableMap A E F :=
  ∑ i, rankOne A (T ((exists_isParsevalFrame_of_finite (A := A) (E := E)).choose_spec.choose i))
    ((exists_isParsevalFrame_of_finite (A := A) (E := E)).choose_spec.choose i)

@[simp]
theorem coe_toAdjointableMap (T : E →ₗ[A] F) : ⇑T.toAdjointableMap = T :=
  (T.coe_eq_sum_rankOne
    (exists_isParsevalFrame_of_finite (A := A) (E := E)).choose_spec.choose_spec).symm

/-- In a Parseval frame `x` of the domain, an `A`-linear map is the sum of the rank-one operators
`θ_{T (x i), x i}`. -/
theorem toAdjointableMap_eq_sum_rankOne {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : IsParsevalFrame A x) (T : E →ₗ[A] F) :
    T.toAdjointableMap = ∑ i, rankOne A (T (x i)) (x i) :=
  DFunLike.coe_injective <| T.coe_toAdjointableMap.trans (T.coe_eq_sum_rankOne hx)

/-- In a Parseval frame `x` of the domain, the adjoint of an `A`-linear map `T` is
`y ↦ ∑ i, ⟪T (x i), y⟫_A • x i`. -/
theorem adjoint_toAdjointableMap_apply {ι : Type*} [Fintype ι] {x : ι → E}
    (hx : IsParsevalFrame A x) (T : E →ₗ[A] F) (y : F) :
    T.toAdjointableMap.adjoint y = ∑ i, inner A (T (x i)) y • x i := by
  simp [T.toAdjointableMap_eq_sum_rankOne hx, adjoint_sum]

/-- An `A`-linear map out of a finitely generated complete Hilbert C⋆-module is module-compact. -/
theorem toAdjointableMap_mem_compactOperator (T : E →ₗ[A] F) :
    T.toAdjointableMap ∈ compactOperator A E F := by
  obtain ⟨n, x, hx⟩ := exists_isParsevalFrame_of_finite (A := A) (E := E)
  rw [T.toAdjointableMap_eq_sum_rankOne hx]
  exact Submodule.sum_mem _ fun i _ ↦ rankOne_mem_compactOperator _ _

@[simp]
theorem toAdjointableMap_id : (LinearMap.id : E →ₗ[A] E).toAdjointableMap = .id A E :=
  AdjointableMap.ext fun _ ↦ by simp

theorem toAdjointableMap_comp [CompleteSpace F] [Module.Finite A F] (S : F →ₗ[A] G)
    (T : E →ₗ[A] F) :
    (S.comp T).toAdjointableMap = S.toAdjointableMap.comp T.toAdjointableMap :=
  AdjointableMap.ext fun _ ↦ by simp

@[simp]
theorem toCoeffLinearMap_toAdjointableMap (T : E →ₗ[A] F) :
    T.toAdjointableMap.toCoeffLinearMap = T :=
  LinearMap.ext fun _ ↦ by simp

/-- Out of a finitely generated complete Hilbert C⋆-module over a unital C⋆-algebra `A`, the
`A`-linear maps are exactly the adjointable maps. -/
noncomputable def toAdjointableMapEquiv : (E →ₗ[A] F) ≃+ AdjointableMap A E F where
  toFun := toAdjointableMap
  invFun := toCoeffLinearMap
  left_inv := toCoeffLinearMap_toAdjointableMap
  right_inv T := AdjointableMap.ext fun _ ↦ by simp
  map_add' S T := AdjointableMap.ext fun _ ↦ by simp

@[simp]
theorem toAdjointableMapEquiv_apply (T : E →ₗ[A] F) :
    toAdjointableMapEquiv T = T.toAdjointableMap :=
  (rfl)

@[simp]
theorem toAdjointableMapEquiv_symm_apply (T : AdjointableMap A E F) :
    (toAdjointableMapEquiv (A := A) (E := E) (F := F)).symm T = T.toCoeffLinearMap :=
  (rfl)

end LinearMap

/-! ### Linear isomorphisms and unitaries -/

namespace LinearEquiv

variable [CompleteSpace E] [Module.Finite A E]

/-- The adjoint of an `A`-linear isomorphism is surjective, with right inverse the adjoint of the
inverse. -/
private theorem surjective_adjoint_toAdjointableMap [CompleteSpace F] (e : E ≃ₗ[A] F) :
    Function.Surjective (e : E →ₗ[A] F).toAdjointableMap.adjoint := by
  have : Module.Finite A F := .equiv e
  refine fun x ↦ ⟨(e.symm : F →ₗ[A] E).toAdjointableMap.adjoint x, ?_⟩
  rw [← comp_apply, ← adjoint_comp, ← LinearMap.toAdjointableMap_comp]
  simp

/-- The unitary part `U` of the polar decomposition `e = U |e|` of an `A`-linear isomorphism `e`
between complete Hilbert C⋆-modules over a unital C⋆-algebra `A`, one of them finitely generated as
an algebraic module. -/
noncomputable def toCStarModuleUnitary [CompleteSpace F] (e : E ≃ₗ[A] F) :
    CStarModuleUnitary A E F :=
  (e : E →ₗ[A] F).toAdjointableMap.polarUnitary
    (by simpa using e.surjective.denseRange) e.surjective_adjoint_toAdjointableMap.denseRange

variable [CompleteSpace F]

/-- The unitary part of `e` sends `|e| x` to `e x`. -/
@[simp]
theorem toCStarModuleUnitary_apply_abs (e : E ≃ₗ[A] F) (x : E) :
    e.toCStarModuleUnitary ((e : E →ₗ[A] F).toAdjointableMap.abs x) = e x := by
  simp [toCStarModuleUnitary]

/-- The polar decomposition `e = U |e|` of an `A`-linear isomorphism, with `U` unitary. -/
theorem toAdjointableMap_toCStarModuleUnitary_comp_abs (e : E ≃ₗ[A] F) :
    e.toCStarModuleUnitary.toAdjointableMap.comp (e : E →ₗ[A] F).toAdjointableMap.abs =
      (e : E →ₗ[A] F).toAdjointableMap :=
  toAdjointableMap_polarUnitary_comp_abs ..

/-- An `A`-linear isomorphism is equal to its unitary part if and only if it preserves the
`A`-valued inner products. -/
theorem coe_toCStarModuleUnitary_eq_iff {e : E ≃ₗ[A] F} :
    ⇑e.toCStarModuleUnitary = e ↔ ∀ x y, inner A (e x) (e y) = inner A x y := by
  refine ⟨fun h x y ↦ by rw [← h, CStarModuleUnitary.inner_map_map], fun h ↦ funext fun x ↦ ?_⟩
  have habs : (e : E →ₗ[A] F).toAdjointableMap.abs = .id A E :=
    abs_eq_id_iff.mpr <| (adjoint_comp_self_eq_id_iff_inner_map_map _).mpr (by simpa using h)
  simpa [habs] using e.toCStarModuleUnitary_apply_abs x

/-- A module unitary is its own unitary part. -/
@[simp]
theorem toCStarModuleUnitary_toCoeffLinearEquiv (U : CStarModuleUnitary A E F) :
    U.toCoeffLinearEquiv.toCStarModuleUnitary = U :=
  DFunLike.coe_injective <|
    (coe_toCStarModuleUnitary_eq_iff.mpr (by simp)).trans U.coe_toCoeffLinearEquiv

end LinearEquiv

namespace TauCeti.CStarModuleUnitary

/-- Two complete Hilbert C⋆-modules over a unital C⋆-algebra `A`, one of them finitely generated as
an algebraic module, are unitarily isomorphic if and only if they are isomorphic as `A`-modules. In
particular, the Hilbert C⋆-module structure of a finitely generated `A`-module is unique up to
unitary isomorphism. -/
theorem nonempty_iff_nonempty_linearEquiv [CompleteSpace E] [CompleteSpace F]
    [Module.Finite A E] :
    Nonempty (CStarModuleUnitary A E F) ↔ Nonempty (E ≃ₗ[A] F) :=
  ⟨fun ⟨U⟩ ↦ ⟨U.toCoeffLinearEquiv⟩, fun ⟨e⟩ ↦ ⟨e.toCStarModuleUnitary⟩⟩

end TauCeti.CStarModuleUnitary

/-! ### Ranges of projections on free modules -/

/-- Over a unital C⋆-algebra `A`, the range of an adjointable map is an `A`-module. This is
`CStarModule.module`, which is not a global instance; it is registered for ranges only, since an
instance on every C⋆-submodule slows down the search for the coefficient action when `A` is not
unital. -/
noncomputable instance TauCeti.AdjointableMap.instModuleRangeSubmodule (T : AdjointableMap A E F) :
    Module A T.rangeSubmodule :=
  CStarModule.module A T.rangeSubmodule

/-- A complete Hilbert C⋆-module over a unital C⋆-algebra `A` is finitely generated as an algebraic
module if and only if it is unitarily isomorphic to the range of a projection on some `A^n`. -/
theorem TauCeti.AdjointableMap.exists_isStarProjection_nonempty_unitary_iff_finite
    [CompleteSpace E] :
    (∃ (n : ℕ) (p : AdjointableMap A C⋆ᵐᵒᵈ(A, Fin n → A) C⋆ᵐᵒᵈ(A, Fin n → A)),
      IsStarProjection p ∧ Nonempty (CStarModuleUnitary A E p.rangeSubmodule)) ↔
      Module.Finite A E := by
  constructor
  · rintro ⟨n, p, -, ⟨U⟩⟩
    have : Module.Finite A p.rangeSubmodule := .of_surjective p.rangeRestrict.toCoeffLinearMap
      (by simpa using p.surjective_rangeRestrict)
    exact .equiv (U.symm.toCoeffLinearEquiv : p.rangeSubmodule ≃ₗ[A] E)
  · intro _
    obtain ⟨n, x, hx⟩ := exists_isParsevalFrame_of_finite (A := A) (E := E)
    -- The range is generalized so that it can be replaced by the range of the analysis operator.
    have hU (M : CStarSubmodule A C⋆ᵐᵒᵈ(A, Fin n → A)) (hM : M = (analysis A x).rangeSubmodule) :
        Nonempty (CStarModuleUnitary A E M) := by
      subst hM
      exact ⟨rangeUnitary (by rw [adjoint_analysis]; exact hx.synthesis_comp_analysis_eq_id)⟩
    exact ⟨n, _, hx.isStarProjection_analysis_comp_synthesis,
      hU _ hx.rangeSubmodule_analysis_comp_synthesis⟩

/-- Every finitely generated projective module over a unital C⋆-algebra `A` is isomorphic to the
range of a projection on some `A^n`, and so carries a Hilbert C⋆-module structure. That range is
complete, because the range of an idempotent is closed
(`TauCeti.AdjointableMap.isClosed_range_of_isIdempotentElem`), and the structure is unique up to
unitary isomorphism (`TauCeti.CStarModuleUnitary.nonempty_iff_nonempty_linearEquiv`). -/
theorem Module.Projective.exists_isStarProjection_nonempty_linearEquiv (A P : Type*)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P] :
    ∃ (n : ℕ) (p : AdjointableMap A C⋆ᵐᵒᵈ(A, Fin n → A) C⋆ᵐᵒᵈ(A, Fin n → A)),
      IsStarProjection p ∧ Nonempty (P ≃ₗ[A] p.rangeSubmodule) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A P
  let ℓ := WithCStarModule.linearEquiv A A (Fin n → A)
  let j : P →ₗ[A] C⋆ᵐᵒᵈ(A, Fin n → A) := ℓ.symm ∘ₗ g
  let q : C⋆ᵐᵒᵈ(A, Fin n → A) →ₗ[A] P := f ∘ₗ ℓ
  have hqj (z : P) : q (j z) = z := by simpa [q, j] using LinearMap.congr_fun hfg z
  let e := (j ∘ₗ q).toAdjointableMap
  have he : IsIdempotentElem e := AdjointableMap.ext fun z ↦ by simp [e, mul_def, hqj]
  obtain ⟨p, hp, hpe⟩ := CStarSubmodule.isOrthogonallyComplemented_iff_exists_isStarProjection.mp <|
    isOrthogonallyComplemented_rangeSubmodule_of_isClosed_range
      (isClosed_range_of_isIdempotentElem he)
  have hmem (z : P) : j z ∈ p.rangeSubmodule := by
    rw [hpe, mem_rangeSubmodule]
    exact ⟨j z, by simp [e, hqj]⟩
  refine ⟨n, p, hp, ⟨.ofBijective
    { toFun z := ⟨j z, hmem z⟩
      map_add' _ _ := Subtype.ext (map_add j _ _)
      map_smul' _ _ := Subtype.ext (map_smul j _ _) }
    ⟨fun z w h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩⟩⟩
  · rw [← hqj z, ← hqj w]
    exact congrArg q (congrArg Subtype.val h)
  · rw [hpe, mem_rangeSubmodule] at hy
    obtain ⟨z, rfl⟩ := hy
    exact ⟨q z, Subtype.ext (by simp [e])⟩
