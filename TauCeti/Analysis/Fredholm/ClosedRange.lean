/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.Parametric

/-!
# Closed range from a finite-dimensional cokernel

This file proves that the closed-range hypothesis in the definition of a Fredholm operator is
*automatic* between Banach spaces once the cokernel is finite dimensional.

Concretely, a continuous linear map `T : E →L[𝕜] F` between complete normed spaces whose cokernel
`F ⧸ range T` is finite dimensional already has closed range. The proof is a clean application of
the Banach open mapping theorem: choosing a finite-dimensional algebraic complement `N` of
`range T`, the auxiliary map `Φ(x, n) = T x + n` from `E × N` is a continuous linear surjection
between Banach spaces, hence a quotient map. Its preimage `Φ ⁻¹' range T = E × {0}` is closed, and
a quotient map carries the closed-set characterization that a set is closed exactly when its
preimage is, so `range T` is closed.

This upgrades the Fredholm predicate of `TauCeti.Analysis.Fredholm.Basic`: over Banach spaces over
an `IsRCLikeNormedField` (in particular, real or complex Banach spaces), a Fredholm operator is
*exactly* a continuous linear map with finite-dimensional kernel and cokernel, the closed-range
condition following for free. Downstream this lets Sard–Smale and transversality arguments certify
Fredholmness of a linearization from the two defect spaces alone, without a separate closed-range
check.

## Main declarations

* `ContinuousLinearMap.isClosed_range_of_finite_coker`: a continuous linear map
  between Banach spaces with finite-dimensional cokernel has closed range.
* `ContinuousLinearMap.IsFredholm.of_finite_ker_coker`: over Banach spaces over an
  `IsRCLikeNormedField`, finite-dimensional kernel and cokernel suffice for Fredholmness.
* `TauCeti.isFredholm_iff_finite_ker_coker`: over Banach spaces over an
  `IsRCLikeNormedField`, the Fredholm predicate is equivalent to finite dimensionality of the
  kernel and cokernel.
* `ContinuousLinearMap.isFredholm_and_index_eq_add_of_surjective_coprod`: if surjective
  stabilizations of Fredholm operators `D₁` and `D₂` and of `D` by the product of their parameter
  spaces have kernels with matching dimensions, then `D` is Fredholm of index `ind D₁ + ind D₂`.

The conventions follow McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*, Appendix
A.1, where a Fredholm operator has finite-dimensional kernel and cokernel; the closed-range
condition is noted there to be automatic between Banach spaces.
-/

public section

namespace TauCeti

open Module

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]


omit [IsRCLikeNormedField 𝕜] in
/-- A continuous linear map between Banach spaces whose cokernel `F ⧸ range T` is finite
dimensional has closed range.

Closedness of the range is therefore not an independent hypothesis in the Banach setting: it is
forced by finite dimensionality of the cokernel. The proof runs the Banach open mapping theorem on
the surjection `Φ(x, n) = T x + n` from `E × N`, where `N` is a finite-dimensional algebraic
complement of `range T`. -/
theorem _root_.ContinuousLinearMap.isClosed_range_of_finite_coker [CompleteSpace 𝕜]
    (T : E →L[𝕜] F) [FiniteDimensional 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F))] :
    IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F) := by
  set R := LinearMap.range (T : E →ₗ[𝕜] F) with hR
  -- A finite-dimensional algebraic complement `N` of `range T`.
  obtain ⟨N, hN⟩ := R.exists_isCompl
  have : FiniteDimensional 𝕜 N := (Submodule.quotientEquivOfIsCompl R N hN).finiteDimensional
  have : CompleteSpace N := FiniteDimensional.completeSpace 𝕜 N
  -- The auxiliary map `Φ(x, n) = T x + n`, the coproduct of `T` and the inclusion of `N`,
  -- continuous linear from the Banach space `E × N`.
  set Φ : (E × N) →L[𝕜] F := T.coprod N.subtypeL with hΦdef
  have hΦ : ∀ p : E × N, Φ p = T p.1 + (p.2 : F) := fun p => by simp [hΦdef]
  -- `Φ` is surjective: its range is `range T ⊔ N = R ⊔ N = ⊤`.
  have hsurj : Function.Surjective Φ := LinearMap.range_eq_top.mp <| by
    simpa [hΦdef, LinearMap.range_coprod, hR] using hN.sup_eq_top
  -- The preimage of `range T` under `Φ` is the closed subset `{p | p.2 = 0}`.
  have hpre : Φ ⁻¹' (R : Set F) = {p : E × N | p.2 = 0} := by
    ext p
    simp only [Set.mem_preimage, SetLike.mem_coe, hΦ, Set.mem_ofPred_eq]
    have hTp : T p.1 ∈ R := by
      rw [hR, ← ContinuousLinearMap.coe_coe]; exact LinearMap.mem_range_self _ p.1
    constructor
    · intro hmem
      have hb : (p.2 : F) ∈ R := by simpa using R.sub_mem hmem hTp
      have hbot : (p.2 : F) ∈ R ⊓ N := ⟨hb, p.2.property⟩
      rw [hN.inf_eq_bot] at hbot
      exact Submodule.coe_eq_zero.mp (by simpa using hbot)
    · intro h
      rw [h]
      simpa using hTp
  have hclosed : IsClosed (Φ ⁻¹' (R : Set F)) := by
    rw [hpre]; exact isClosed_eq continuous_snd continuous_const
  exact (Φ.isQuotientMap hsurj).isClosed_preimage.mp hclosed


/-- Over Banach spaces over an `IsRCLikeNormedField`, a continuous linear map with
finite-dimensional kernel and cokernel is Fredholm: the closed-range condition is automatic.

This is the Banach-space form of the Fredholm criterion, complementing the direct constructor of
`ContinuousLinearMap.IsFredholm` by removing the closed-range obligation. -/
theorem _root_.ContinuousLinearMap.IsFredholm.of_finite_ker_coker (T : E →L[𝕜] F)
    (hker : FiniteDimensional 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)))
    (hcoker : FiniteDimensional 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F))) :
    ContinuousLinearMap.IsFredholm T where
  isStrictMap := by
    have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
    have hclosed := by
      have := hcoker
      exact ContinuousLinearMap.isClosed_range_of_finite_coker T
    let : CompleteSpace T.range := hclosed.completeSpace_coe
    rw [Topology.isStrictMap_iff_isQuotientMap_rangeFactorization]
    exact T.rangeRestrict.isQuotientMap Set.rangeFactorization_surjective
  isClosed_range := by
    have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
    have := hcoker
    exact ContinuousLinearMap.isClosed_range_of_finite_coker T
  finite_ker := hker
  finite_coker := hcoker
  closedComplemented_ker := by
    have := hker
    exact Submodule.ClosedComplemented.of_finiteDimensional T.ker

/-- Over Banach spaces over an `IsRCLikeNormedField`, the Fredholm predicate is equivalent to finite
dimensionality of the kernel and cokernel; closedness of the range is not an independent
condition. -/
theorem isFredholm_iff_finite_ker_coker (T : E →L[𝕜] F) :
    ContinuousLinearMap.IsFredholm T ↔
      FiniteDimensional 𝕜 (LinearMap.ker (T : E →ₗ[𝕜] F)) ∧
        FiniteDimensional 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) :=
  ⟨fun h => ⟨h.finite_ker, h.finite_coker⟩,
    fun h => .of_finite_ker_coker T h.1 h.2⟩

/-- **Fredholm operators from surjective stabilizations.** If adjoining finitely many domain
directions `B : S → F` makes `T` surjective with a finite-dimensional kernel, then `T` is Fredholm:
its kernel embeds into that of `T.coprod B`, and its cokernel is the image of `S`. -/
theorem _root_.ContinuousLinearMap.IsFredholm.of_surjective_coprod {S : Type*}
    [NormedAddCommGroup S] [NormedSpace 𝕜 S] [FiniteDimensional 𝕜 S] (T : E →L[𝕜] F)
    (B : S →L[𝕜] F) (h : Function.Surjective (T.coprod B))
    (hker : FiniteDimensional 𝕜 (T.coprod B).ker) : ContinuousLinearMap.IsFredholm T := by
  refine ContinuousLinearMap.IsFredholm.of_finite_ker_coker T ?_ ?_
  · exact ContinuousLinearMap.finiteDimensional_ker_of_finiteDimensional_ker_coprod T B
  · exact Module.Finite.of_surjective _
      ((ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective T B).2 h)

/-- **Index additivity from surjective stabilizations.** Let `D₁` and `D₂` be Fredholm, made onto
by adjoining finite-dimensional parameter spaces `Λ₁` and `Λ₂` through `ι₁` and `ι₂`, and let
`D` be made onto by adjoining `Λ₁ × Λ₂` through `ι`. If the kernel of `D.coprod ι` is finite
dimensional, of dimension the sum of those of `D₁.coprod ι₁` and `D₂.coprod ι₂`, then `D` is
Fredholm and `ind D = ind D₁ + ind D₂`. This is the index count closing linear gluing arguments,
where the kernel dimension of the glued stabilized operator is compared with those of the pieces
by cutting and pregluing. -/
theorem _root_.ContinuousLinearMap.isFredholm_and_index_eq_add_of_surjective_coprod
    {E₁ F₁ E₂ F₂ Λ₁ Λ₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedAddCommGroup Λ₁] [NormedSpace 𝕜 Λ₁]
    [NormedAddCommGroup Λ₂] [NormedSpace 𝕜 Λ₂] [FiniteDimensional 𝕜 Λ₁] [FiniteDimensional 𝕜 Λ₂]
    {D : E →L[𝕜] F} {ι : Λ₁ × Λ₂ →L[𝕜] F} {D₁ : E₁ →L[𝕜] F₁} {ι₁ : Λ₁ →L[𝕜] F₁}
    {D₂ : E₂ →L[𝕜] F₂} {ι₂ : Λ₂ →L[𝕜] F₂} (hD₁ : D₁.IsFredholm) (hD₂ : D₂.IsFredholm)
    (h : Function.Surjective (D.coprod ι)) (h₁ : Function.Surjective (D₁.coprod ι₁))
    (h₂ : Function.Surjective (D₂.coprod ι₂)) (hker : FiniteDimensional 𝕜 (D.coprod ι).ker)
    (hrank : finrank 𝕜 (D.coprod ι).ker =
      finrank 𝕜 (D₁.coprod ι₁).ker + finrank 𝕜 (D₂.coprod ι₂).ker) :
    D.IsFredholm ∧ D.index = D₁.index + D₂.index := by
  have := hD₁.finite_ker
  have := hD₂.finite_ker
  have hF := ContinuousLinearMap.IsFredholm.of_surjective_coprod D ι h hker
  have := hF.finite_ker
  refine ⟨hF, ?_⟩
  rw [ContinuousLinearMap.index_eq_finrank_ker_coprod_sub_of_surjective _ _ h,
    ContinuousLinearMap.index_eq_finrank_ker_coprod_sub_of_surjective _ _ h₁,
    ContinuousLinearMap.index_eq_finrank_ker_coprod_sub_of_surjective _ _ h₂, hrank,
    finrank_prod]
  push_cast
  ring

end TauCeti
