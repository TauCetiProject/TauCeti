/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic
public import TauCeti.Geometry.Lie.EnvelopingAlgebra.Casimir
public import TauCeti.Geometry.Lie.EnvelopingAlgebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Lie.InvariantVectorField.Elliptic
public import TauCeti.Geometry.Lie.TestFunction.MeanValue
import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Lie.Tangent.LieEquiv
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Test functions reproducing the functions killed by a cofinite central ideal

Let `G` be a real Lie group whose Lie algebra has an inner product `B` invariant under `Ad`. Its
Casimir element `Ω` (`TauCeti.AdInvariantInner.casimir`) lies in the centre `Z` of the enveloping
algebra and acts on smooth functions as the left-invariant Laplacian of `B`. Hence `q(Ω)` is an
elliptic operator for every monic real polynomial `q`.

Let `𝔞` be an ideal of finite codimension in `Z`. Some monic polynomial `q` has `q(Ω) ∈ 𝔞`, so all
smooth functions killed by `𝔞` are solutions of one left-invariant elliptic equation. By the mean
value property of such solutions, one test function on `G` reproduces all of them under right
convolution.

For a real reductive group that is not compact modulo its centre, the Casimir element of an
invariant form is not elliptic, and functions killed by `𝔞` are only reproduced in this way if they
are also finite under a maximal compact subgroup
(`TauCeti.adelicSmoothFunctions.exists_lieTestFunction_forall_mem_integral_mul_eq`).

## Main results

* `TauCeti.AdInvariantInner.exists_elliptic_leftInvariant_complexifyLinearMap_eq_aeval_casimir`:
  the operator `q(Ω)` is elliptic.
* `TauCeti.AdInvariantInner.exists_lieTestFunction_forall_integral_mul_eq`: the reproducing test
  function.

## References

* Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966), §8,
  Theorem 1, for the corresponding argument with a maximal compact subgroup.
-/

public section

open MeasureTheory Module Polynomial Set

open scoped ContDiff LieGroup Manifold TensorProduct

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

open TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "L" => (ℂ ⊗[ℝ] GroupLieAlgebra I G)
local notation "Z" => Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ L)

namespace AdInvariantInner

variable (B : AdInvariantInner I G)

/-- **A monic polynomial in the Casimir element acts on smooth functions as an elliptic operator.**
For an `Ad`-invariant inner product with Casimir element `Ω` and a monic real polynomial `q`, the
operator `q(Ω)` on complex-valued functions is a left-invariant differential operator with real
coefficients whose principal symbol vanishes at no nonzero covector. -/
theorem exists_elliptic_leftInvariant_complexifyLinearMap_eq_aeval_casimir [T2Space G]
    {q : ℝ[X]} (hq : q.Monic) :
    ∃ (m : ℕ) (P : differentialOperators ℝ C^∞⟮I, G; ℝ⟯ C^∞⟮I, G; ℝ⟯ C^∞⟮I, G; ℝ⟯ m),
      (∀ (x : G) (ξ : TangentSpace I x →L[ℝ] ℝ), ξ ≠ 0 →
        smoothPrincipalSymbol I BoundarylessManifold.isInteriorPoint P ξ ≠ 0) ∧
      (∀ g : G, ∀ u : C^∞⟮I, G; ℝ⟯, P.val (u.comp (𝑳 I g)) = (P.val u).comp (𝑳 I g)) ∧
      ContMDiffMap.complexifyLinearMap P.val =
        aeval (centralAction ℂ L C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ B.casimir) q := by
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let b := finBasis ℝ (LeftInvariantDerivation I G)
  -- The inner product on left-invariant derivations.
  let Q : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G) :=
    B.form.toBilinForm.compl₁₂ e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap
  have hQ (X Y) : Q X Y = B.form.toBilinForm (e X) (e Y) := rfl
  have hani : Q.toQuadraticMap.Anisotropic :=
    (LinearMap.BilinForm.anisotropic_toQuadraticMap_iff _).2 fun X h ↦ by_contra fun hX ↦
      (B.pos (e X) (by simpa using hX)).ne' h
  obtain ⟨m, P, hP, hPL, hPq⟩ :=
    exists_elliptic_leftInvariant_complexifyLinearMap_eq_aeval b hani hq
  refine ⟨m, P, hP, hPL, hPq.trans ?_⟩
  have hdual : ⇑(B.form.toBilinForm.dualBasis B.nondegenerate_toBilinForm (b.map e.toLinearEquiv)) =
      fun i ↦ e (Q.dualBasis (Q.nondegenerate_of_anisotropic hani) b i) :=
    (LinearMap.BilinForm.dualBasis_eq_iff _ _ _).2 fun i j ↦
      (hQ _ _).symm.trans (Q.apply_dualBasis_left _ b i j)
  have he (X : LeftInvariantDerivation I G) :
      Lie.complexLeftInvariantDerivation I G (1 ⊗ₜ[ℝ] e X) =
        Derivation.complexify X.toDerivation := by
    rw [Lie.complexLeftInvariantDerivation_one_tmul,
      ← leftInvariantDerivationLieEquivGroupLieAlgebra_symm_apply
        BoundarylessManifold.isInteriorPoint, LieEquiv.symm_apply_apply]
  congr 2
  refine LinearMap.ext fun u ↦ ?_
  simp only [centralAction_apply, B.coe_casimir_eq_sum (b.map e.toLinearEquiv), hdual, map_sum,
    map_mul, LinearMap.sum_apply, LinearMap.comp_apply, mul_apply_eq_comp, representation_ι_apply,
    Lie.lie_eq_complexLeftInvariantDerivation, Basis.map_apply, LieEquiv.coe_toLinearEquiv, he,
    Derivation.coeFn_coe]

include B in
/-- **Functions killed by a cofinite ideal of the centre are reproduced by a test function.** Let
`G` be a σ-compact Lie group with an `Ad`-invariant inner product on its Lie algebra, and let `𝔞` be
an ideal of finite codimension in the centre of the enveloping algebra. Then one test function `α`
satisfies `∫ α(y) u(x y) dμ(y) = u(x)` for all smooth functions `u` killed by `𝔞`. -/
theorem exists_lieTestFunction_forall_integral_mul_eq
    [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {𝔞 : Ideal Z} (h𝔞 : Module.Finite ℂ (Z ⧸ 𝔞)) :
    ∃ α : LieTestFunction I G, ∀ u : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯,
      (∀ z ∈ 𝔞, centralAction ℂ L _ z u = 0) → ∀ x, ∫ y, α y * u (x * y) ∂μ = u x := by
  have := I.t2Space_of_lieGroup (G := G) ∞
  obtain ⟨q, hq, hq𝔞⟩ :=
    exists_monic_forall_aeval_centralAction_eq_zero (M := C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) ℝ h𝔞 B.casimir
  obtain ⟨m, P, hP, hPL, hPq⟩ :=
    B.exists_elliptic_leftInvariant_complexifyLinearMap_eq_aeval_casimir hq
  obtain ⟨α, -, hα⟩ :=
    LieTestFunction.exists_apply_mul_mul_inv_eq_forall_integral_mul_eq_of_elliptic
      μ (K := ⊥) (by simp) P hP hPL
  refine ⟨α, fun u hu ↦ hα u fun k hk ↦ ?_⟩
  obtain rfl : k = 1 := hk
  have h1 : u.comp (𝑹 I (1 : G)) = u := by ext; simp
  rw [h1, hPq, hq𝔞 u hu]

end AdInvariantInner

end TauCeti
