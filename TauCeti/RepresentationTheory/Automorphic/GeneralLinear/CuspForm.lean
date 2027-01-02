/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Units.Real
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.RapidDecay
public import TauCeti.RepresentationTheory.Automorphic.SquareIntegrable.CuspForm
import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Adelic

/-!
# Cusp forms on `GLₙ` over the adeles of `ℚ` are bounded and square integrable

Write `𝔸_f` for the finite adeles of `ℚ`, and let `Δ` be a subgroup of `GLₙ(ℝ) × GLₙ(𝔸_f)` that
contains `GLₙ(ℚ)` and the positive scalars in the real component, such as the product of these two
groups. Let `f` be a function that transforms by a unitary character `χ` under `Δ`. This file proves
that `f`, if it is cuspidal, finite under a maximal compact subgroup of `GLₙ(ℝ)` and finite under
the centre of the enveloping algebra, is a cusp form if and only if it is bounded, if and only if it
is rapidly decreasing on the quotient by `Δ`. Here the height of a point of the quotient is the
infimum of a height `H` on `GLₙ(ℝ) × GLₙ(𝔸_f)` over the orbit. In this case all derivatives of `f`
are rapidly decreasing as well, and `f` is square integrable for every finite measure on the
quotient.

By reduction theory every orbit of `Δ` meets the set of points with real component in a Siegel
domain and of determinant `±1`, and with finite component in `GLₙ(ℤ̂)`. On this set cusp forms are
rapidly decreasing by `TauCeti.AdelicGL.hasRapidDecay_representation_of_mem_cuspForms`.

## Main results

* `TauCeti.AdelicGL.hasRapidDecay_iInf_smul_representation_of_mem_cuspForms`: all derivatives of a
  cusp form with a unitary character are rapidly decreasing on the quotient.
* `TauCeti.AdelicGL.mem_smoothSquareIntegrable_of_mem_cuspForms`: such a cusp form is square
  integrable with all its derivatives.
* `TauCeti.AdelicGL.tfae_mem_cuspForms`: for cuspidal functions with a unitary character, being a
  cusp form, being bounded and being rapidly decreasing on the quotient are equivalent.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4.
* C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge Tracts
  in Mathematics 113 (1995), §I.2.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MeasureTheory MulAction Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator TensorProduct

namespace TauCeti.AdelicGL

open adelicSmoothFunctions

attribute [local instance] Matrix.l2OpNormedAlgebraReal normedAlgebraRatOfReal

variable {n : ℕ}

variable {H : GroupHeight (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ])}
  (C : Lie.ReductiveCartanDatum 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ))
  {Δ : Subgroup (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ])} {χ : Δ →* Circle}
  (hΔ : rationalSubgroup (Fin n) ≤ Δ)
  (hΔ' : (Units.posRealSubgroup (Matrix (Fin n) (Fin n) ℝ)).prod ⊥ ≤ Δ)

include hΔ hΔ'

/-- **Cusp forms on `GLₙ` are rapidly decreasing on the automorphic quotient**, together with all
their derivatives. Let `f` be a cusp form for `GLₙ(ℚ)` that transforms by a unitary character under
a subgroup `Δ` containing `GLₙ(ℚ)` and the positive real scalars. Then every derivative of `f` has
rapid decay with respect to the infimum of the height `H` over the orbits of `Δ`. -/
theorem hasRapidDecay_iInf_smul_representation_of_mem_cuspForms
    {f : adelicSmoothFunctions 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])}
    (hf : f ∈ cuspForms 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (rationalSubgroup (Fin n)) C.fixedSubgroup
      (fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentRadical (· < j.val)) H.one_le)
    (hχ : f ∈ leftEquivariant 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (Circle.toUnits.comp χ))
    (u : UniversalEnvelopingAlgebra ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ))) :
    HasRapidDecay (fun x ↦ ⨅ δ : Δ, H (δ • x)) (UniversalEnvelopingAlgebra.representation ℂ _
      (adelicSmoothFunctions 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
        (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])) u f).val :=
  (hasRapidDecay_representation_of_mem_cuspForms C hf (1 / 2) (t := (√2)⁻¹) (by positivity)
    u).iInf_smul H.nonneg (norm_apply_smul (representation_mem_leftEquivariant hχ u))
    (RealSiegel.exists_smul_mem_standardDomain_and_abs_det_eq_one le_rfl le_rfl hΔ hΔ')

omit hΔ in
/-- **Cusp forms on `GLₙ` are square integrable**, together with all their derivatives, modulo a
subgroup `Δ` that contains the positive real scalars and under which they transform by a unitary
character. The measure `ν` on the quotient by `Δ` is any finite one. The subgroup `Δ` need not
contain `GLₙ(ℚ)`, because cusp forms are invariant under `GLₙ(ℚ)` anyway. -/
theorem mem_smoothSquareIntegrable_of_mem_cuspForms
    [MeasurableSpace (orbitRel.Quotient Δ (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]))]
    [BorelSpace (orbitRel.Quotient Δ (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]))]
    {ν : Measure (orbitRel.Quotient Δ (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]))} [IsFiniteMeasure ν]
    {f : adelicSmoothFunctions 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])}
    (hf : f ∈ cuspForms 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (rationalSubgroup (Fin n)) C.fixedSubgroup
      (fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentRadical (· < j.val)) H.one_le)
    (hχ : f ∈ leftEquivariant 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (Circle.toUnits.comp χ)) :
    f ∈ smoothSquareIntegrable 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) χ ν := by
  refine mem_smoothSquareIntegrable_of_forall_exists_norm_le hχ fun u ↦ ?_
  have hχu := representation_mem_leftEquivariant hχ u
  have hΓu := mem_leftInvariant_iff.1
    (representation_mem_leftInvariant (mem_cuspForms.1 hf).1.left u)
  have hdecay := hasRapidDecay_representation_of_mem_cuspForms C hf (1 / 2) (t := (√2)⁻¹)
    (by positivity) u
  generalize UniversalEnvelopingAlgebra.representation ℂ _ _ u f = F at hχu hΓu hdecay ⊢
  -- The elements that preserve `‖F‖` form a subgroup, so every orbit of it meets the Siegel domain.
  let S : Subgroup (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]) :=
    { carrier := {δ | ∀ x, ‖F.val (δ • x)‖ = ‖F.val x‖}
      mul_mem' := fun ha hb x ↦ by rw [mul_smul, ha, hb]
      one_mem' := fun x ↦ by rw [one_smul]
      inv_mem' := fun {a} ha x ↦ by rw [← ha, smul_inv_smul] }
  have hS δ : δ ∈ S ↔ ∀ x, ‖F.val (δ • x)‖ = ‖F.val x‖ := Iff.rfl
  have hQ : rationalSubgroup (Fin n) ≤ S := fun γ hγ ↦ (hS γ).2 fun x ↦ by
    rw [smul_eq_mul, hΓu γ hγ]
  have hA : (Units.posRealSubgroup (Matrix (Fin n) (Fin n) ℝ)).prod ⊥ ≤ S := fun z hz ↦
    (hS z).2 fun x ↦ by rw [← norm_apply_smul hχu ⟨z, hΔ' hz⟩ x, Subgroup.smul_def]
  have h := hdecay.iInf_smul (Δ := S) H.nonneg
    (fun δ x ↦ by rw [Subgroup.smul_def, (hS δ).1 δ.property])
    (RealSiegel.exists_smul_mem_standardDomain_and_abs_det_eq_one le_rfl le_rfl hQ hA)
  simpa only [pow_zero, one_mul] using hasRapidDecay_iff.1 h 0

/-- **A cuspidal function on `GLₙ` with a unitary character is a cusp form if and only if it is
bounded, if and only if it is rapidly decreasing on the quotient.** Let `f` be a left
`GLₙ(ℚ)`-invariant function that is cuspidal along the standard maximal parabolic subgroups, finite
under a maximal compact subgroup of `GLₙ(ℝ)` and finite under the centre of the enveloping algebra,
and that transforms by a unitary character under a subgroup `Δ` containing `GLₙ(ℚ)` and the positive
real scalars. Then the three conditions are equivalent. -/
theorem tfae_mem_cuspForms
    {f : leftInvariant 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (rationalSubgroup (Fin n))}
    (hcusp : f ∈ cuspidalFunctions 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (rationalSubgroup (Fin n))
      (fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentRadical (· < j.val)))
    (hK : Representation.IsGFinite ((rightTranslate 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)
      (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])).comp ((MonoidHom.inl _ _).comp C.fixedSubgroup.subtype)) f.val)
    (hZ : UniversalEnvelopingAlgebra.IsCenterFinite ℂ
      (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ)) f.val)
    (hχ : f.val ∈ leftEquivariant 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (Circle.toUnits.comp χ)) :
    List.TFAE [f.val ∈ cuspForms 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (rationalSubgroup (Fin n))
        C.fixedSubgroup (fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentRadical (· < j.val)) H.one_le,
      ∃ c : ℝ, ∀ x, ‖f.val.val x‖ ≤ c,
      HasRapidDecay (fun x ↦ ⨅ δ : Δ, H (δ • x)) f.val.val] :=
  adelicSmoothFunctions.tfae_mem_cuspForms hcusp hK hZ hχ
    (RealSiegel.exists_smul_mem_standardDomain_and_abs_det_eq_one le_rfl le_rfl hΔ hΔ')
    fun hf ↦ by
      simpa only [map_one, one_apply_eq_self] using
        hasRapidDecay_representation_of_mem_cuspForms C hf (1 / 2) (t := (√2)⁻¹) (by positivity) 1

end TauCeti.AdelicGL
