/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantInner
public import TauCeti.Geometry.Lie.EnvelopingAlgebra.Center
public import TauCeti.Geometry.Lie.EnvelopingAlgebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Lie.Laplacian.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Casimir
import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# The Casimir element of an invariant inner product

Let `G` be a real Lie group and `B` an inner product on its Lie algebra `𝔤₀` that is invariant under
`Ad g` for every `g : G`; every compact Lie group has one (`TauCeti.nonempty_adInvariantInner`). The
**Casimir element** of `B` is the element `Ω = ∑ᵢ Xᵢ X'ᵢ` of the universal enveloping algebra of
`ℂ ⊗ 𝔤₀`, for a basis `X` of `𝔤₀` and its `B`-dual basis `X'`. It is central, does not depend on
the basis, and is fixed by the adjoint action of the whole group `G`, also if `G` is not connected.
On smooth functions it acts as the Laplacian `∑ᵢ R_{Xᵢ} R_{X'ᵢ}` of `B`, so it is at the same time
central and elliptic.

## Main definitions

* `TauCeti.AdInvariantInner.casimir B`: the Casimir element, in the centre of `U(ℂ ⊗ 𝔤₀)`.

## Main results

* `TauCeti.AdInvariantInner.coe_casimir_eq_sum`: the formula in any basis.
* `TauCeti.AdInvariantInner.centerAd_casimir`: the Casimir element is fixed by `Ad g` for all
  `g : G`.
* `TauCeti.AdInvariantInner.coe_representation_casimir_apply`: the Casimir element acts on smooth
  functions as the Laplacian `TauCeti.AdInvariantInner.laplacian B`.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Graduate Texts in
  Mathematics 222, Springer, 2015, §10.2.
-/

public section

noncomputable section

open Module UniversalEnvelopingAlgebra
open scoped ContDiff Manifold TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.AdInvariantInner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (B : AdInvariantInner I G)

variable (I G) in
/-- The product `(X, Y) ↦ Y X` of two elements of the real Lie algebra in the enveloping algebra of
its complexification. -/
private def mulForm : LinearMap.BilinMap ℝ (GroupLieAlgebra I G)
    (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :=
  let j : GroupLieAlgebra I G →ₗ[ℝ] UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) :=
    (ι ℂ : _ →ₗ⁅ℂ⁆ _).toLinearMap.restrictScalars ℝ ∘ₗ TensorProduct.mk ℝ ℂ _ 1
  ((LinearMap.mul ℝ _).compl₁₂ j j).flip

private theorem mulForm_apply (X Y : GroupLieAlgebra I G) :
    mulForm I G X Y = ι ℂ (1 ⊗ₜ[ℝ] Y) * ι ℂ (1 ⊗ₜ[ℝ] X) := rfl

/-- **The Casimir element of an invariant inner product** `B` on the Lie algebra of `G`: the element
`∑ᵢ Xᵢ X'ᵢ` of the centre of `U(ℂ ⊗ 𝔤₀)`, for a basis `X` and its `B`-dual basis `X'`. It does not
depend on the basis (`TauCeti.AdInvariantInner.coe_casimir_eq_sum`). -/
def casimir : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :=
  let b := finBasis ℝ (GroupLieAlgebra I G)
  ⟨∑ i, ι ℂ (1 ⊗ₜ[ℝ] b i) *
      ι ℂ (1 ⊗ₜ[ℝ] B.form.toBilinForm.dualBasis B.nondegenerate_toBilinForm b i),
    (Lie.lieInvariant_of_adjoint_invariant B.ad_invariant).sum_ι_mul_ι_dualBasis_mem_center
      B.nondegenerate_toBilinForm (j := TensorProduct.mk ℝ ℂ _ 1)
      (fun X Y ↦ by simp [LieAlgebra.ExtendScalars.bracket_tmul])
      (span_one_tmul_eq_top (by simp)) b⟩

private theorem coe_casimir_eq_traceOf :
    (B.casimir : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) =
      B.form.toBilinForm.traceOf B.nondegenerate_toBilinForm (mulForm I G) := by
  simp only [casimir, LinearMap.BilinForm.traceOf_eq_sum_dualBasis _ _ _
    (finBasis ℝ (GroupLieAlgebra I G)), mulForm_apply]

/-- **The Casimir element in a basis** `b` of the Lie algebra is `∑ᵢ bᵢ b'ᵢ`, where `b'` is the dual
basis under the inner product. -/
theorem coe_casimir_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Basis κ ℝ (GroupLieAlgebra I G)) :
    (B.casimir : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) =
      ∑ i, ι ℂ (1 ⊗ₜ[ℝ] b i) *
        ι ℂ (1 ⊗ₜ[ℝ] B.form.toBilinForm.dualBasis B.nondegenerate_toBilinForm b i) := by
  simp only [coe_casimir_eq_traceOf, LinearMap.BilinForm.traceOf_eq_sum_dualBasis _ _ _ b,
    mulForm_apply]

/-- **The Casimir element is invariant under the adjoint action** of every element of `G`, not only
of the identity component. -/
@[simp]
theorem centerAd_casimir (g : G) : Lie.centerAd I G g B.casimir = B.casimir := by
  refine Subtype.ext ?_
  rw [Lie.coe_centerAd_apply, coe_casimir_eq_traceOf,
    ← AlgHom.coe_toLinearMap, ← LinearMap.coe_restrictScalars ℝ,
    ← LinearMap.BilinForm.traceOf_compr₂]
  refine (LinearMap.BilinForm.traceOf_eq_of_linearEquiv _
    (Lie.tangentAd (I := I) g).toLinearEquiv _ _ (fun X Y ↦ ?_) fun X Y ↦ ?_).symm
  · simpa only [LieEquiv.coe_toLinearEquiv, Lie.tangentAd_apply,
      ContinuousLinearMap.toBilinForm_apply] using B.ad_invariant g X Y
  · simp only [LieEquiv.coe_toLinearEquiv, mulForm_apply, LinearMap.compr₂_apply,
      LinearMap.coe_restrictScalars, AlgHom.coe_toLinearMap, map_mul,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, Representation.toLieHom_apply, Lie.complexAd_apply,
      LieEquiv.baseChange_tmul]

/-- **The Casimir element acts on smooth functions as the Laplacian** of the inner product. The same
formula holds for `TauCeti.UniversalEnvelopingAlgebra.centralAction`, which `simp` unfolds. -/
@[simp]
theorem coe_representation_casimir_apply (u : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⇑(TauCeti.UniversalEnvelopingAlgebra.representation ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) _
      B.casimir.val u) = B.laplacian u := by
  have hX (X : GroupLieAlgebra I G) (v : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
      ⇑(Lie.complexLeftInvariantDerivation I G (1 ⊗ₜ[ℝ] X) v) =
        frameDeriv I mulInvariantVectorField X v := by
    ext x
    rw [Lie.complexLeftInvariantDerivation_one_tmul_apply, frameDeriv_apply]
  ext x
  rw [B.laplacian_eq_sum_dualBasis (finBasis ℝ (GroupLieAlgebra I G)) (u.contMDiff.of_le (by simp)),
    B.coe_casimir_eq_sum (finBasis ℝ (GroupLieAlgebra I G))]
  simp only [map_sum, map_mul, LinearMap.sum_apply, mul_apply_eq_comp,
    TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply,
    Lie.lie_eq_complexLeftInvariantDerivation, ContMDiffMap.coe_sum, Finset.sum_apply, hX]

end TauCeti.AdInvariantInner
