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

/-- A real invertible matrix can be scaled by a positive number to determinant `±1`. -/
private theorem exists_mem_posRealSubgroup_abs_det_mul_eq_one (y : GL (Fin n) ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ z : GL (Fin n) ℝ, algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) r = z ∧
      |((z * y : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
  have hd : 0 < |(y : Matrix (Fin n) (Fin n) ℝ).det| := abs_pos.2 (GeneralLinearGroup.det y).ne_zero
  set r : ℝ := |(y : Matrix (Fin n) (Fin n) ℝ).det| ^ (-(n : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hd _
  refine ⟨r, hr, Units.map (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ)).toMonoidHom (.mk0 r hr.ne'),
    rfl, ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hpow : r ^ n = |(y : Matrix (Fin n) (Fin n) ℝ).det|⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le, neg_mul, inv_mul_cancel₀ (by positivity),
      Real.rpow_neg_one]
  rw [Units.val_mul, det_mul, abs_mul]
  simp [Algebra.algebraMap_eq_smul_one, hpow, abs_of_pos hd, hd.ne']

/-- **Reduction theory modulo positive scalars.** Every orbit of `Δ` contains a point with real
component of determinant `±1` in the Siegel domain and finite component in `GLₙ(ℤ̂)`. -/
private theorem exists_smul_mem_standardDomain {Δ : Subgroup (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ])}
    (hΔ : rationalSubgroup (Fin n) ≤ Δ)
    (hΔ' : (Units.posRealSubgroup (Matrix (Fin n) (Fin n) ℝ)).prod ⊥ ≤ Δ)
    (x : GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]) :
    ∃ δ : Δ, δ • x ∈ {x : GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ] |
      x.1 ∈ RealSiegel.standardDomain n (1 / 2) (√2)⁻¹ ∧
        |(x.1 : Matrix (Fin n) (Fin n) ℝ).det| = 1 ∧
          x.2 ∈ (integralGL (R := ℤ) ℚ (Fin n)).range} := by
  obtain ⟨γ, hγ, ⟨y, κ⟩, ⟨hy, hκ⟩, rfl⟩ := Set.mem_mul.1
    ((RealSiegel.rationalSubgroup_mul_standardDomain_prod_range_integralGL (n := n)
      le_rfl le_rfl).ge (mem_univ x))
  obtain ⟨r, hr, z, hrz, hdet⟩ := exists_mem_posRealSubgroup_abs_det_mul_eq_one y
  have hz : (z, 1) ∈ Δ := hΔ' <| Subgroup.mem_prod.2
    ⟨Units.mem_posRealSubgroup_iff_exists_algebraMap_eq.2 ⟨r, hr, hrz⟩, one_mem _⟩
  refine ⟨⟨(z, 1) * γ⁻¹, mul_mem hz (inv_mem (hΔ hγ))⟩, ?_⟩
  rw [Subgroup.smul_def, smul_eq_mul, mul_assoc, inv_mul_cancel_left]
  refine ⟨?_, hdet, by simpa using hκ⟩
  -- Scaling multiplies the torus part of the Iwasawa decomposition by `r`.
  obtain ⟨v, a, k, hv, ha, hk, hvu, hat, hg⟩ := RealSiegel.mem_standardDomain_iff.1 hy
  refine RealSiegel.mem_standardDomain_iff.2 ⟨v, r • a, k, hv, fun i ↦ mul_pos hr (ha i), hk, hvu,
    fun i j hij ↦ ?_, ?_⟩
  · simpa [mul_div_mul_left _ _ hr.ne'] using hat i j hij
  · rw [Prod.fst_mul, Units.val_mul, hg, ← hrz, Algebra.algebraMap_eq_smul_one, diagonal_smul]
    simp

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
  (hasRapidDecay_representation_of_mem_cuspForms C hf _ (by positivity) u).iInf_smul H.nonneg
    (norm_apply_smul (representation_mem_leftEquivariant hχ u))
    (exists_smul_mem_standardDomain hΔ hΔ')

/-- **Cusp forms on `GLₙ` are square integrable**, together with all their derivatives, modulo a
subgroup `Δ` that contains `GLₙ(ℚ)` and the positive real scalars and under which they transform by
a unitary character. The measure `ν` on the quotient by `Δ` is any finite one. -/
theorem mem_smoothSquareIntegrable_of_mem_cuspForms
    [MeasurableSpace (orbitRel.Quotient Δ (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]))]
    [BorelSpace (orbitRel.Quotient Δ (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]))]
    {ν : Measure (orbitRel.Quotient Δ (GL (Fin n) ℝ × GL (Fin n) 𝔸ᶠ[ℤ, ℚ]))} [IsFiniteMeasure ν]
    {f : adelicSmoothFunctions 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (GL (Fin n) ℝ) (GL (Fin n) 𝔸ᶠ[ℤ, ℚ])}
    (hf : f ∈ cuspForms 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (rationalSubgroup (Fin n)) C.fixedSubgroup
      (fun j : {j : Fin n // ¬ IsMin j} ↦ unipotentRadical (· < j.val)) H.one_le)
    (hχ : f ∈ leftEquivariant 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (Circle.toUnits.comp χ)) :
    f ∈ smoothSquareIntegrable 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) χ ν :=
  mem_smoothSquareIntegrable_of_forall_hasRapidDecay hχ
    (hasRapidDecay_iInf_smul_representation_of_mem_cuspForms C hΔ hΔ' hf hχ)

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
  adelicSmoothFunctions.tfae_mem_cuspForms hcusp hK hZ hχ (exists_smul_mem_standardDomain hΔ hΔ')
    fun hf ↦ by simpa using hasRapidDecay_representation_of_mem_cuspForms C hf _ (by positivity) 1

end TauCeti.AdelicGL
