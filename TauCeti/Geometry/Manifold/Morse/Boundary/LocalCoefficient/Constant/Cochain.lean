/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Cochain
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex

/-!
# Morse cochains with values in a constant local system

Let `f` be a Morse function on a compact boundaryless manifold `M`, `X` an adapted pseudo-gradient
satisfying the Morse–Smale condition, and `𝔬` orientations of the unstable manifolds. Two Morse
cochain complexes with coefficients in a ring `R` are defined from these data:

* the Morse cochain complex with values in a local system `L`
  (`TauCeti.IsAdaptedPseudoGradient.twistedMorseCochainComplex`), a cochain complex indexed by `ℤ`
  whose term in degree `k` is the families `a` with `a p ∈ L(p)` supported on the critical points
  of Morse index `k`, with the coboundary built from the signed transports along the reversed
  trajectories; it is the complex of the Poincaré duality with local coefficients
  `IsMorseSmale.twistedMorseCochainCohomologyEquivNegTensorSignHomology`;
* the integral Morse cochain complex
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplex`), a cochain complex indexed by `ℕ`
  whose term in degree `n` is `Hom_ℤ(CM_n(f; ℤ), R)`, with coboundary `δa = a ∘ ∂`.

This file identifies the first, for the constant local system with fibre `R`, with the second
extended along `ℕ → ℤ` (`ComplexShape.embeddingUpNat`). It is the cochain counterpart of
`TauCeti.Geometry.Manifold.Morse.Boundary.LocalCoefficient.Constant.Basic`, which does the same for
the Morse chains, and it ties the local-coefficient cochains to the integral ones on which the
constant-coefficient results, such as the Morse cup product, are built.

* **The cochains.** In degree `n`, an integral cochain `a`, an additive map on the integral chains
  of index `n`, corresponds to the family of its values `a(p)` on the critical points `p` of index
  `n` (`IsMorseSmale.twistedMorseCochainComplexConstantXEquiv`): an additive map on a free abelian
  group is determined by its values on the basis, and these can be arbitrary.
* **The coboundary.** With constant coefficients the coboundary with values in `R` is
  `a ↦ a ∘ ∂` for the integral boundary
  (`IsMorseSmale.twistedMorseCoboundary_constant`), so the families of values intertwine the
  two coboundaries.
* **The complexes.** The Morse cochain complex with values in the constant system `R` is the
  integral Morse cochain complex extended along `ℕ → ℤ`
  (`IsMorseSmale.twistedMorseCochainComplexConstantIso`); in negative degrees both vanish.
* **Cohomology.** Its cohomology in degree `n` is the integral Morse cohomology of degree `n` with
  coefficients in `R` (`IsMorseSmale.twistedMorseCochainComplexConstantCohomologyIso`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `twistedMorseCochainComplexConstantXEquiv`: the cochains of degree `n` with values in the
  constant system `R` are the additive maps from the integral chains of index `n` to `R`, with the
  value lemmas `twistedMorseCochainComplexXEquiv_twistedMorseCochainComplexConstantXEquiv_apply` and
  `twistedMorseCochainComplexConstantXEquiv_symm_apply_single`.
* `twistedMorseCochainComplexConstantIso`: the Morse cochain complex with constant coefficients is
  the extension of the integral Morse cochain complex along `ℕ → ℤ`, with components described by
  `twistedMorseCochainComplexConstantIso_hom_f` and `twistedMorseCochainComplexConstantIso_inv_f`.
* `twistedMorseCochainComplexConstantCohomologyIso`: its cohomology.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (Morse cohomology as the homology of the dual complex).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H (cohomology with local
  coefficients, which for a constant system is ordinary cohomology).
-/

public section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u v

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {R : Type u} [Ring R]

namespace IsAdaptedPseudoGradient

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) {𝔬 : MorseOrientation f X}
  {hf : IsMorse 𝓘(ℝ, E) f}

/-! ### The cochains -/

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The family of values of an integral cochain `a` of index `n`: its value at a critical point `p`
of index `n` is `a(p)`, and it vanishes at the other critical points. -/
private noncomputable def cochainValues (n : ℕ) :
    (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) →ₗ[R]
      (criticalPoints 𝓘(ℝ, E) f → R) :=
  LinearMap.pi fun p ↦ if hp : manifoldMorseIndex 𝓘(ℝ, E) f p = n then
    LinearMap.applyₗ' R (Finsupp.single ⟨p, hp⟩ 1) else 0

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem cochainValues_apply_val {n : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    cochainValues n a p = a (Finsupp.single p 1) := by
  rw [cochainValues, LinearMap.pi_apply, dite_eq_left p.property, LinearMap.applyₗ'_apply_apply]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem cochainValues_apply_of_ne {n : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R)
    {p : criticalPoints 𝓘(ℝ, E) f} (hp : manifoldMorseIndex 𝓘(ℝ, E) f p ≠ n) :
    cochainValues n a p = 0 := by
  rw [cochainValues, LinearMap.pi_apply, dite_eq_right hp, LinearMap.zero_apply]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The cochain with values in the constant system `R` of an integral cochain `a` of index `n`: the
family of its values, whose value at a critical point `p` lies in the fibre at `p`, which is `R`. -/
private noncomputable def toConstantCochains (n : ℕ) :
    (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) →ₗ[R]
      ((p : criticalPoints 𝓘(ℝ, E) f) →
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)).obj
          (FundamentalGroupoid.mk (p : M))) :=
  cochainValues n

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- At a critical point of index `n`, the cochain of an integral cochain `a` of index `n` takes the
value of `a` on that point. -/
private theorem toConstantCochains_apply_val {n : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    toConstantCochains n a p = a (Finsupp.single p 1) :=
  cochainValues_apply_val a p

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The cochain of an integral cochain of index `n` vanishes off the critical points of index
`n`. -/
private theorem toConstantCochains_apply_of_ne {n : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R)
    {p : criticalPoints 𝓘(ℝ, E) f} (hp : manifoldMorseIndex 𝓘(ℝ, E) f p ≠ n) :
    toConstantCochains n a p = 0 :=
  cochainValues_apply_of_ne a hp

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The cochain of an integral cochain of index `n` lies in degree `n` of the Morse-index
grading. -/
private theorem toConstantCochains_mem {n : ℕ}
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    toConstantCochains n a ∈ twistedMorseCochainGrading f
      ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) n :=
  mem_twistedMorseCochainGrading_iff.2 fun _ hp ↦
    toConstantCochains_apply_of_ne a fun h ↦ hp (by rw [h])

/-- **The integral coboundary on values.** The value at a critical point `p` of the integral
coboundary `a ∘ ∂` of an integral cochain `a` of index `n` is the sum over the critical points `q`
of the coefficient of `q` in the boundary of `p` times the value of `a` at `q`. -/
private theorem finsum_signedMorseBoundaryCoeff_smul_cochainValues (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R)
    (p : criticalPoints 𝓘(ℝ, E) f) :
    ∑ᶠ q, hX.signedMorseBoundaryCoeff 𝔬 p q • cochainValues n a q =
      cochainValues (n + 1) (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n) p := by
  have := hf.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  rw [finsum_eq_sum_of_fintype]
  by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1
  · -- Only the critical points `q` of index `n` contribute, and there the sum is the value of `a`
    -- on the boundary of `p`, expanded in the basis of the chains of index `n`.
    rw [cochainValues_apply_val (p := ⟨p, hp⟩), LinearMap.comp_apply,
      ← Finsupp.sum_single (hX.signedMorseBoundaryAt 𝔬 hf ℤ n (Finsupp.single ⟨p, hp⟩ 1)),
      map_finsuppSum, ← Finset.sum_filter_of_ne (p := fun q : criticalPoints 𝓘(ℝ, E) f ↦
        manifoldMorseIndex 𝓘(ℝ, E) f q = n) fun q _ hq ↦ by
          by_contra hqn
          exact hq (by rw [cochainValues_apply_of_ne a hqn, smul_zero]),
      Finset.sum_subtype (p := fun q : criticalPoints 𝓘(ℝ, E) f ↦
        manifoldMorseIndex 𝓘(ℝ, E) f q = n) _ (fun q ↦ by simp) _,
      Finsupp.sum_fintype _ _ fun _ ↦ by rw [Finsupp.single_zero, map_zero]]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [cochainValues_apply_val, signedMorseBoundaryAt_single_apply, one_mul, Int.cast_id,
      ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  · rw [cochainValues_apply_of_ne _ hp]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : manifoldMorseIndex 𝓘(ℝ, E) f q = n
    · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (by omega), zero_smul]
    · rw [cochainValues_apply_of_ne a hq, smul_zero]

include h in
/-- **The coboundary of the cochain of an integral cochain.** With constant coefficients, the
coboundary of the cochain of an integral cochain `a` of index `n` is the cochain of its integral
coboundary `a ∘ ∂`. -/
private theorem twistedMorseCoboundary_toConstantCochains (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    hX.twistedMorseCoboundary 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (toConstantCochains n a) =
      toConstantCochains (n + 1) (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ n) :=
  -- The fibres of the constant system are `R` only up to unfolding `constantFunctor`, so the
  -- `R`-valued identity on the families of values is applied by `Eq.trans`.
  funext fun p ↦ (h.twistedMorseCoboundary_constant hf (ModuleCat.of R R) _ p).trans
    (finsum_signedMorseBoundaryCoeff_smul_cochainValues n a p)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- The integral cochain of index `n` with given values: the additive map on the integral chains of
index `n` taking the value `v p` on each critical point `p` of index `n`. -/
private noncomputable def ofCochainValues (n : ℕ) :
    (criticalPoints 𝓘(ℝ, E) f → R) →ₗ[R]
      (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :=
  (Finsupp.llift R ℤ R _).toLinearMap ∘ₗ LinearMap.funLeft R R Subtype.val

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem ofCochainValues_apply_single {n : ℕ} (v : criticalPoints 𝓘(ℝ, E) f → R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    ofCochainValues n v (Finsupp.single p 1) = v p := by
  simp [ofCochainValues]

include h in
variable (𝔬 hf) in
/-- **The cochains of degree `n` with constant coefficients.** The term of degree `n` of the Morse
cochain complex with values in the constant local system with fibre `R` is the module
`Hom_ℤ(CM_n(f; ℤ), R)` of additive maps on the integral Morse chains of index `n`, the term of
degree `n` of the integral Morse cochain complex: an additive map `a` is sent to the family of its
values `a(p)` on the critical points `p` of index `n`. -/
noncomputable def twistedMorseCochainComplexConstantXEquiv (n : ℕ) :
    (({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) ≃ₗ[R]
      (hX.twistedMorseCochainComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
          (ModuleCat.of R R))).X n :=
  { toLinearMap := (twistedMorseCochainComplexXEquiv hf _ n).symm.toLinearMap ∘ₗ
      (toConstantCochains n).codRestrict _ toConstantCochains_mem
    invFun x := ofCochainValues n (twistedMorseCochainComplexXEquiv hf _ n x :
      (q : criticalPoints 𝓘(ℝ, E) f) →
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)).obj
          (FundamentalGroupoid.mk (q : M)))
    left_inv a := Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring <| by
      simp only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearMap.codRestrict_apply, LinearMap.comp_apply, Finsupp.lsingle_apply]
      exact (ofCochainValues_apply_single _ p).trans (toConstantCochains_apply_val a p)
    right_inv x := (twistedMorseCochainComplexXEquiv hf _ n).injective <| Subtype.ext <|
      funext fun p ↦ by
        simp only [LinearMap.toFun_eq_coe, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
          Function.comp_apply, LinearEquiv.apply_symm_apply, LinearMap.codRestrict_apply]
        by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f p = n
        · exact (toConstantCochains_apply_val (R := R) (p := ⟨p, hp⟩) _).trans
            (ofCochainValues_apply_single (R := R) _ ⟨p, hp⟩)
        · refine (toConstantCochains_apply_of_ne (R := R) _ hp).trans ?_
          refine (mem_twistedMorseCochainGrading_iff.1
            (twistedMorseCochainComplexXEquiv hf _ n x).property p ?_).symm
          exact_mod_cast hp }

/-- Read among all families, the cochain of degree `n` of an integral cochain `a` of index `n` is
the family of values of `a`. -/
private theorem twistedMorseCochainComplexXEquiv_constantXEquiv (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    (twistedMorseCochainComplexXEquiv hf _ n
        (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n a) :
      (p : criticalPoints 𝓘(ℝ, E) f) →
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)).obj
          (FundamentalGroupoid.mk (p : M))) =
      toConstantCochains n a := by
  simp only [twistedMorseCochainComplexConstantXEquiv, LinearEquiv.coe_mk, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearEquiv.apply_symm_apply,
    LinearMap.codRestrict_apply]

/-- At a critical point `p` of index `n`, the cochain of degree `n` with constant coefficients of
an integral cochain `a` of index `n` takes the value `a(p)`. -/
theorem twistedMorseCochainComplexXEquiv_twistedMorseCochainComplexConstantXEquiv_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    (twistedMorseCochainComplexXEquiv hf _ n
        (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n a) :
      (p : criticalPoints 𝓘(ℝ, E) f) →
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)).obj
          (FundamentalGroupoid.mk (p : M))) p =
      a (Finsupp.single p 1) := by
  rw [twistedMorseCochainComplexXEquiv_constantXEquiv]
  exact toConstantCochains_apply_val a p

/-- The integral cochain corresponding to a cochain `x` of degree `n` with constant coefficients
takes on each critical point `p` of index `n` the value of `x` at `p`. -/
@[simp]
theorem twistedMorseCochainComplexConstantXEquiv_symm_apply_single (n : ℕ)
    (x : (hX.twistedMorseCochainComplex 𝔬
      ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
      (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
        (ModuleCat.of R R))).X n)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n).symm x (Finsupp.single p 1) =
      (twistedMorseCochainComplexXEquiv hf _ n x :
        (p : criticalPoints 𝓘(ℝ, E) f) →
          ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)).obj
            (FundamentalGroupoid.mk (p : M))) p :=
  ofCochainValues_apply_single (R := R) _ p

/-! ### The complex and its cohomology -/

variable (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0)

/-- The integral Morse cochain complex is the restriction along `ℕ → ℤ` of the Morse cochain
complex with values in the constant local system `R`. -/
private noncomputable def restrictionIso :
    hX.signedMorseCochainComplex 𝔬 hf R hsq ≅
      (hX.twistedMorseCochainComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
          (ModuleCat.of R R))).restriction ComplexShape.embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n).toModuleIso) <| by
    rintro n _ rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ (twistedMorseCochainComplexXEquiv hf _
      ((n + 1 : ℕ) : ℤ)).injective (Subtype.ext ?_))
    -- Both sides are the cochain of the integral coboundary `a ∘ ∂`; the differential of the
    -- restriction is that of the Morse cochain complex from degree `n` to degree `n + 1`.
    have key (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ]
        R) :
        (twistedMorseCochainComplexXEquiv hf _ ((n + 1 : ℕ) : ℤ)
          (((hX.twistedMorseCochainComplex 𝔬
            ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
            (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
              (ModuleCat.of R R))).d (n : ℤ) ((n + 1 : ℕ) : ℤ)).hom
            (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n a)) :
          (p : criticalPoints 𝓘(ℝ, E) f) →
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)).obj
          (FundamentalGroupoid.mk (p : M))) =
        twistedMorseCochainComplexXEquiv hf _ ((n + 1 : ℕ) : ℤ)
          (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf (n + 1)
            (((hX.signedMorseCochainComplex 𝔬 hf R hsq).d n (n + 1)).hom a)) := by
      rw [twistedMorseCochainComplexXEquiv_d_of_add_one_eq hf _ (by push_cast; ring),
        h.twistedMorseCochainComplexXEquiv_constantXEquiv n a,
        h.twistedMorseCoboundary_toConstantCochains n a, signedMorseCochainComplex_d_apply]
      exact (h.twistedMorseCochainComplexXEquiv_constantXEquiv (n + 1) _).symm
    -- The goal is `key a` by definition: the components of `isoOfComponents` are the
    -- `LinearEquiv.toModuleIso` of `twistedMorseCochainComplexConstantXEquiv`, and the
    -- differential `(K.restriction e).d n (n + 1)` of the restriction is
    -- `K.d (e.f n) (e.f (n + 1))`, where `ComplexShape.embeddingUpNat.f k = k`.
    exact key a

/-- The degrees `n ≥ 0` contain the degrees above them, and the cochains vanish in degree `-1`, so
the inverse of `restrictionIso` lifts to the extension along `ℕ → ℤ`. -/
private theorem hasLift_restrictionIso_inv :
    ComplexShape.embeddingUpNat.HasLift (restrictionIso (R := R) h hsq).inv := by
  intro j hj i' hi'
  refine (isZero_twistedMorseCochainComplex_X_of_neg hf _ ?_).eq_of_src _ _
  obtain _ | j := j
  · simp only [ComplexShape.up_Rel, ComplexShape.embeddingUpNat_f, Nat.cast_zero] at hi'
    omega
  · exact (hj.2 j rfl).elim

/-- The comparison of the Morse cochain complex with constant coefficients with the extension of the
integral Morse cochain complex along `ℕ → ℤ`. -/
private noncomputable def toExtend :
    hX.twistedMorseCochainComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
          (ModuleCat.of R R)) ⟶
      (hX.signedMorseCochainComplex 𝔬 hf R hsq).extend ComplexShape.embeddingUpNat :=
  ComplexShape.embeddingUpNat.liftExtend _ (hasLift_restrictionIso_inv (R := R) h hsq)

/-- The comparison `toExtend` is an isomorphism: in the degrees `n ≥ 0` it is the inverse of
`twistedMorseCochainComplexConstantXEquiv`, and in negative degrees both terms vanish. -/
private instance : IsIso (toExtend (R := R) h hsq) := by
  suffices ∀ i, IsIso ((toExtend (R := R) h hsq).f i) from
    HomologicalComplex.Hom.isIso_of_components _
  intro i
  by_cases hi : ∃ n, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, rfl⟩ := hi
    exact (ComplexShape.Embedding.isIso_liftExtend_f_iff _ _ _ rfl).2 inferInstance
  · -- In negative degrees both terms vanish.
    have hneg : i < 0 := by
      by_contra hi'
      exact hi ⟨i.toNat, by rw [ComplexShape.embeddingUpNat_f]; omega⟩
    exact (isZero_twistedMorseCochainComplex_X_of_neg hf _ hneg).isIso
      (HomologicalComplex.isZero_extend_X _ _ i (by simpa using hi)) _

variable (R) in
/-- **The Morse cochain complex with constant coefficients is the integral Morse cochain complex.**
Under the Morse–Smale condition, the Morse cochain complex with values in the constant local system
with fibre `R`, indexed by `ℤ`, is isomorphic to the integral Morse cochain complex
`Hom_ℤ(CM_*(f; ℤ), R)`, indexed by `ℕ`, extended along `ℕ → ℤ`. In degree `n` it sends the cochain
of an integral cochain `a` of index `n` to `a` (`twistedMorseCochainComplexConstantIso_hom_f`). -/
noncomputable def twistedMorseCochainComplexConstantIso :
    hX.twistedMorseCochainComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
          (ModuleCat.of R R)) ≅
      (hX.signedMorseCochainComplex 𝔬 hf R hsq).extend ComplexShape.embeddingUpNat :=
  asIso (toExtend (R := R) h hsq)

/-- In degree `n`, the isomorphism `twistedMorseCochainComplexConstantIso` sends the cochain of an
integral cochain `a` of index `n` (`twistedMorseCochainComplexConstantXEquiv`) to `a`, in the term
of degree `n` of the extended integral Morse cochain complex. -/
@[simp]
theorem twistedMorseCochainComplexConstantIso_hom_f (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    ((h.twistedMorseCochainComplexConstantIso R hsq).hom.f (n : ℤ)).hom
        (h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n a) =
      (((hX.signedMorseCochainComplex 𝔬 hf R hsq).extendXIso ComplexShape.embeddingUpNat
        (i := n) rfl).inv).hom a := by
  rw [twistedMorseCochainComplexConstantIso, asIso_hom, toExtend,
    ComplexShape.Embedding.liftExtend_f _ _ _ (i' := (n : ℤ)) rfl]
  simp only [restrictionIso, HomologicalComplex.restrictionXIso, eqToIso_refl, Iso.refl_inv,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  -- The component of the inverse of `restrictionIso` is the inverse of the equivalence of
  -- cochains.
  exact congrArg _ ((h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n).symm_apply_apply a)

/-- In degree `n`, the inverse of `twistedMorseCochainComplexConstantIso` sends an integral cochain
`a` of index `n`, in the term of degree `n` of the extended integral Morse cochain complex, to its
cochain with constant coefficients (`twistedMorseCochainComplexConstantXEquiv`). -/
@[simp]
theorem twistedMorseCochainComplexConstantIso_inv_f (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    ((h.twistedMorseCochainComplexConstantIso R hsq).inv.f (n : ℤ)).hom
        ((((hX.signedMorseCochainComplex 𝔬 hf R hsq).extendXIso ComplexShape.embeddingUpNat
          (i' := (n : ℤ)) (i := n) rfl).inv).hom a) =
      h.twistedMorseCochainComplexConstantXEquiv 𝔬 hf n a := by
  rw [← h.twistedMorseCochainComplexConstantIso_hom_f hsq n a, ← ModuleCat.comp_apply,
    ← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f, ModuleCat.id_apply]

variable (R) in
/-- **Morse cohomology with constant coefficients.** Under the Morse–Smale condition, the
cohomology in degree `n` of the Morse cochain complex with values in the constant local system with
fibre `R` is the integral Morse cohomology of degree `n` with coefficients in `R`, the cohomology of
`Hom_ℤ(CM_*(f; ℤ), R)`. -/
noncomputable def twistedMorseCochainComplexConstantCohomologyIso (n : ℕ) :
    (hX.twistedMorseCochainComplex 𝔬
        ((LocalCoefficientSystem.constantFunctor (TopCat.of M)).obj (ModuleCat.of R R)) hf
        (h.twistedMorseCoboundary_comp_twistedMorseCoboundary_constant_eq_zero hf
          (ModuleCat.of R R))).homology (n : ℤ) ≅
      (hX.signedMorseCochainComplex 𝔬 hf R hsq).homology n :=
  HomologicalComplex.homologyMapIso (h.twistedMorseCochainComplexConstantIso R hsq) (n : ℤ) ≪≫
    (hX.signedMorseCochainComplex 𝔬 hf R hsq).extendHomologyIso ComplexShape.embeddingUpNat rfl

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
