/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Cohomology
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Cycle
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Matrix
public import TauCeti.AlgebraicGeometry.SpecialFiber.Decomposition
public import TauCeti.AlgebraicGeometry.SpecialFiber.Dimension
public import TauCeti.AlgebraicGeometry.SpecialFiber.Vertical
import TauCeti.AlgebraicGeometry.Curves.Normalization

/-!
# Degrees on vertical divisors

Let `R` be a local ring with residue field `κ`, and let `X` be a scheme over `R`, such as a
regular model of a curve over a discrete valuation ring. A closed subscheme `V(I)` of `X`
contained in the special fibre, in the sense that its ideal sheaf contains the ideal sheaf of the
special fibre, is a scheme over `κ` (`TauCeti.subschemeOverResidueField`), so a line-bundle class
`a` on `X` has a degree `(a · V(I))` over `κ`. The vertical divisors `Σᵢ nᵢ Cᵢ` with `nᵢ ≤ mᵢ`,
where `Cᵢ` are the components of the special fibre and `mᵢ` their multiplicities, are of this
kind, the special fibre `Σᵢ mᵢ Cᵢ` itself included. This file proves that the degree is additive
in such divisors, multiplicities included:

`(a · Σᵢ nᵢ Cᵢ) = Σᵢ nᵢ (a · Cᵢ)`

(`AlgebraicGeometry.Scheme.Hom.intersectionNumber_subschemeι_prod_pow_of_ker_specialFiberι_le`),
and in particular, for a proper regular model, that the degree of `a` on the special fibre is
`Σᵢ mᵢ (a · Cᵢ)`
(`AlgebraicGeometry.Scheme.Hom.intersectionNumber_subschemeι_ker_specialFiberι_eq_sum`).

For a scheme over the field `κ` itself this is
`TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_subschemeι_prod_pow`. Here `X` is
not a scheme over `κ`: only its closed subschemes inside the special fibre are. So the exact
sequence `0 ⟶ J ⊗ ι_* 𝒪_{V(I)} ⟶ ι_* 𝒪_{V(I * J)} ⟶ ι_* 𝒪_{V(J)} ⟶ 0` of a sum of divisors,
whose ambient scheme is `X`, gives a long exact cohomology sequence of `R`-modules rather than of
`κ`-vector spaces. Lengths over `R` are additive along it
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.length_cohomology_pullback_subschemeι_mul`), and on the
cohomology of a scheme over `κ`, through which `R` acts, the `R`-length is the `κ`-dimension
(`AlgebraicGeometry.Scheme.Modules.length_cohomology_eq_of_surjective`). This gives

`(a · V(I * J)) = (a · V(J)) + ((a · 𝒪_X(-D)) · V(I)) - (𝒪_X(-D) · V(I))`

for the effective Cartier divisor `D = V(J)` and `V(I * J)` inside the special fibre, when line
bundles restricted to `V(I)` and `V(J)` have finite-dimensional `H⁰` and `H¹` over `κ` and those
restricted to `V(I)` have no `H²`
(`AlgebraicGeometry.Scheme.Hom.intersectionNumber_subschemeι_mul_of_ker_specialFiberι_le`), and
additivity `(a · V(I * J)) = (a · V(I)) + (a · V(J))` when moreover `V(I)` is an integral proper
curve over `κ`, which supplies the hypotheses on `V(I)`
(`Scheme.Hom.intersectionNumber_subschemeι_mul_of_isIntegral_of_ker_specialFiberι_le`).

## Vertical one-cycles

When `X` is proper over `R`, its special fibre `X_s` is a proper scheme over `κ`, and the vertical
one-cycles of `X` are the one-cycles `Σ nₓ [x]` on `X_s`, with arbitrary integer coefficients. A
line-bundle class `a` on `X` pairs with them through its restriction to `X_s`
(`AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber`), a pairing additive in both
arguments. On a prime vertical cycle `[x]` it is the degree `(a · C)` over `κ` of the curve
`C ⊆ X`, the closure of the image of `x` with its reduced structure
(`AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_single`), and it satisfies the
projection formula `(a · g_* α) = (f^* a · α)` for a morphism `f : Y ⟶ X` of proper schemes over
`R` and a compatible morphism `g` of special fibres
(`AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_cyclesMap`).

On an integral scheme of dimension at most two whose generic point lies outside the special fibre,
a point of dimension one of `X_s` is the generic point of an irreducible component of the special
fibre (`AlgebraicGeometry.Scheme.Hom.specialFiberComponent`), so a vertical one-cycle `β` is a
combination `Σᵢ cᵢ Cᵢ` of the components
(`AlgebraicGeometry.Scheme.Hom.verticalCycleCoefficients`). On a proper regular model the pairing
of a vertical divisor `D = Σⱼ vⱼ Cⱼ` with `β` is then `cᵀ A v` for the intersection matrix
`A = (aᵢⱼ)` of the special fibre
(`AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_verticalLineBundleLinear`). On a
flat one, the self-intersection `β²` of a vertical cycle, paired with its own divisor, is
nonpositive (`AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_self_nonpos`), and when
the special fibre is connected it vanishes exactly when `β` is proportional to the special fibre
`Σᵢ mᵢ Cᵢ` (`AlgebraicGeometry.Scheme.Hom.verticalCycleIntersectionNumber_self_eq_zero_iff`).

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 9.1, on intersection numbers of
  divisors with vertical divisors `Σᵢ nᵢ Cᵢ` on arithmetic surfaces, their additivity and the
  negative semidefiniteness of the intersection form on vertical divisors (Theorem 9.1.23), and
  Section 9.2, the projection formula for vertical cycles.
* [The Stacks Project, Section 33.44, Tag 0AYQ](https://stacks.math.columbia.edu/tag/0AYQ):
  degrees of invertible modules on proper curves, and their expression through the irreducible
  components with multiplicities.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.LineBundleClass (intersectionNumber)
open AlgebraicGeometry.Scheme.IdealSheafData (vanishingIdeal
  isEffectiveCartier_vanishingIdeal_closure_singleton)

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- A closed subscheme `C = V(I)` of the special fibre, integral, proper and of dimension at most
one over the residue field `κ`, has finite-dimensional `H⁰(C, 𝒪_C)` and `H¹(C, 𝒪_C)` and
`H²(C, 𝒪_C) = 0`. -/
private lemma cohomology_trivial_of_isIntegral {I : X.IdealSheafData}
    (hKI : (specialFiberι R toBase).ker ≤ I) [IsIntegral I.subscheme]
    (hprop : letI := subschemeOverResidueField hKI
      IsProper (I.subscheme ↘ Spec (.of (ResidueField R))))
    (hdim : letI := subschemeOverResidueField hKI
      RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of (ResidueField R)))) :
    letI := subschemeOverResidueField hKI
    FiniteDimensional (ResidueField R) (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) ∧
      FiniteDimensional (ResidueField R) (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) ∧
      Subsingleton (Cohomology (InvertibleSheaf.trivial I.subscheme).obj 2) := by
  let := subschemeOverResidueField hKI
  have hdim' : topologicalKrullDim I.subscheme ≤ 1 := by
    exact_mod_cast (relativeDimensionLE_iff_of_field (d := 1)
      (I.subscheme ↘ Spec (.of (ResidueField R)))).mp hdim
  exact ⟨Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
      (ResidueField R) hdim' 0,
    Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
      (ResidueField R) hdim' 1,
    Scheme.Modules.subsingleton_cohomology_trivial_of_topologicalKrullDim_le_one
      (ResidueField R) hdim' 2 le_rfl⟩

section Sum

variable (I : X.IdealSheafData) {J : X.IdealSheafData} (hJ : J.IsEffectiveCartier)
  (hK : (specialFiberι R toBase).ker ≤ I * J)

include hK in
/-- **Euler characteristics on a sum of vertical divisors.** For `V(I * J)` inside the special
fibre, with `J` effective Cartier, the Euler characteristics `χ = dim_κ H⁰ - dim_κ H¹` of the
restrictions satisfy `χ(L|_{V(I * J)}) = χ(L|_{V(J)}) + χ((L ⊗ J)|_{V(I)})`, and the restriction of
`L` to `V(I * J)` has finite-dimensional `H⁰` and `H¹`, as soon as the restrictions of `L ⊗ J` to
`V(I)` and of `L` to `V(J)` have, and the former has no `H²`. -/
private lemma eulerCharBelow_pullback_subschemeι_mul (L : InvertibleSheaf X)
    (hIL : letI := subschemeOverResidueField (hK.trans (mul_le_of_le_one_right bot_le le_top))
      ∀ i < 2, FiniteDimensional (ResidueField R) (Cohomology
        ((InvertibleSheaf.pullback I.subschemeι).obj (L.tensorProduct hJ.toInvertibleSheaf)).obj i))
    (hI₂ : Subsingleton (Cohomology
      ((InvertibleSheaf.pullback I.subschemeι).obj (L.tensorProduct hJ.toInvertibleSheaf)).obj 2))
    (hJL : letI := subschemeOverResidueField (hK.trans (mul_le_of_le_one_left bot_le le_top))
      ∀ i < 2, FiniteDimensional (ResidueField R)
        (Cohomology ((InvertibleSheaf.pullback J.subschemeι).obj L).obj i)) :
    letI := subschemeOverResidueField hK
    letI := subschemeOverResidueField (hK.trans (mul_le_of_le_one_right bot_le le_top))
    letI := subschemeOverResidueField (hK.trans (mul_le_of_le_one_left bot_le le_top))
    (∀ i < 2, FiniteDimensional (ResidueField R)
      (Cohomology ((InvertibleSheaf.pullback (I * J).subschemeι).obj L).obj i)) ∧
    Scheme.Modules.eulerCharBelow (ResidueField R) (I * J).subscheme
        ((InvertibleSheaf.pullback (I * J).subschemeι).obj L).obj 2 =
      Scheme.Modules.eulerCharBelow (ResidueField R) J.subscheme
          ((InvertibleSheaf.pullback J.subschemeι).obj L).obj 2 +
        Scheme.Modules.eulerCharBelow (ResidueField R) I.subscheme
          ((InvertibleSheaf.pullback I.subschemeι).obj (L.tensorProduct hJ.toInvertibleSheaf)).obj
            2 := by
  let : X.Over (Spec (.of R)) := ⟨toBase⟩
  let := subschemeOverResidueField hK
  let := subschemeOverResidueField (hK.trans (mul_le_of_le_one_right bot_le le_top))
  let := subschemeOverResidueField (hK.trans (mul_le_of_le_one_left bot_le le_top))
  -- `R` acts on the cohomology of the three subschemes through the residue field.
  have hR : Function.Surjective (algebraMap R (ResidueField R)) := by
    rw [ResidueField.algebraMap_eq]
    exact IsLocalRing.residue_surjective
  have hIJ :=
    Scheme.Modules.length_cohomology_eq_of_surjective (subschemeOverResidueField_comp hK) hR
  have hI := Scheme.Modules.length_cohomology_eq_of_surjective
    (subschemeOverResidueField_comp (hK.trans (mul_le_of_le_one_right bot_le le_top))) hR
  have hJ' := Scheme.Modules.length_cohomology_eq_of_surjective
    (subschemeOverResidueField_comp (hK.trans (mul_le_of_le_one_left bot_le le_top))) hR
  have hlen := L.length_cohomology_pullback_subschemeι_mul I hJ R hI₂
  have hle (i : ℕ) := L.length_cohomology_pullback_subschemeι_mul_le I hJ R i
  simp only [hIJ, hI, hJ'] at hlen hle
  have hfin (i : ℕ) (hi : i < 2) : FiniteDimensional (ResidueField R)
      (Cohomology ((InvertibleSheaf.pullback (I * J).subschemeι).obj L).obj i) := by
    have := hIL i hi
    have := hJL i hi
    have h := hle i
    simp only [Module.length_eq_finrank] at h
    -- A vector space of finite length is finite-dimensional.
    have : _root_.IsNoetherian (ResidueField R) _ := (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (Module.length_ne_top_iff.mp (ne_top_of_le_ne_top (by simp) h))).1
    infer_instance
  refine ⟨hfin, ?_⟩
  have := hIL 0 (by norm_num)
  have := hIL 1 (by norm_num)
  have := hJL 0 (by norm_num)
  have := hJL 1 (by norm_num)
  have := hfin 0 (by norm_num)
  have := hfin 1 (by norm_num)
  simp only [Module.length_eq_finrank] at hlen
  norm_cast at hlen
  rw [Scheme.Modules.eulerCharBelow_two, Scheme.Modules.eulerCharBelow_two,
    Scheme.Modules.eulerCharBelow_two]
  omega

include hK in
/-- **Degrees on a sum of vertical divisors.** Let `X` be a scheme over a local ring `R`, let `J`
be the ideal sheaf of an effective Cartier divisor `D` and `I` an ideal sheaf such that `V(I * J)`
lies in the special fibre, so that `V(I)`, `V(J)` and `V(I * J)` are schemes over the residue field
`κ` of `R`. Suppose that line bundles restricted to `V(I)` and `V(J)` have finite-dimensional `H⁰`
and `H¹` over `κ`, and line bundles restricted to `V(I)` have no `H²`. Then the degree over `κ` of
a line-bundle class `a` on `V(I * J)` is
`(a · V(I * J)) = (a · V(J)) + ((a · 𝒪_X(-D)) · V(I)) - (𝒪_X(-D) · V(I))`. -/
theorem intersectionNumber_subschemeι_mul_of_ker_specialFiberι_le
    (hI : letI := subschemeOverResidueField (hK.trans (mul_le_of_le_one_right bot_le le_top))
      ∀ (L : InvertibleSheaf X), ∀ i < 2, FiniteDimensional (ResidueField R)
        (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj L).obj i))
    (hI₂ : ∀ L : InvertibleSheaf X,
      Subsingleton (Cohomology ((InvertibleSheaf.pullback I.subschemeι).obj L).obj 2))
    (hJ' : letI := subschemeOverResidueField (hK.trans (mul_le_of_le_one_left bot_le le_top))
      ∀ (L : InvertibleSheaf X), ∀ i < 2, FiniteDimensional (ResidueField R)
        (Cohomology ((InvertibleSheaf.pullback J.subschemeι).obj L).obj i))
    (a : LineBundleClass X) :
    letI := subschemeOverResidueField hK
    letI := subschemeOverResidueField (hK.trans (mul_le_of_le_one_right bot_le le_top))
    letI := subschemeOverResidueField (hK.trans (mul_le_of_le_one_left bot_le le_top))
    intersectionNumber (ResidueField R) (I * J).subschemeι a =
      intersectionNumber (ResidueField R) J.subschemeι a +
        (intersectionNumber (ResidueField R) I.subschemeι
            (a * LineBundleClass.mk hJ.toInvertibleSheaf) -
          intersectionNumber (ResidueField R) I.subschemeι
            (LineBundleClass.mk hJ.toInvertibleSheaf)) := by
  let := subschemeOverResidueField hK
  let := subschemeOverResidueField (hK.trans (mul_le_of_le_one_right bot_le le_top))
  let := subschemeOverResidueField (hK.trans (mul_le_of_le_one_left bot_le le_top))
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective a
  have key (M : InvertibleSheaf X) :=
    (eulerCharBelow_pullback_subschemeι_mul toBase I hJ hK M (hI _) (hI₂ _) (hJ' M)).2
  have hL := key L
  have hT := key (InvertibleSheaf.trivial X)
  have hJ₁ : LineBundleClass.mk hJ.toInvertibleSheaf =
      LineBundleClass.mk ((InvertibleSheaf.trivial X).tensorProduct hJ.toInvertibleSheaf) := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_trivial, one_mul]
  rw [← LineBundleClass.mk_tensorProduct, hJ₁,
    LineBundleClass.intersectionNumber_mk_eq_eulerCharBelow_sub,
    LineBundleClass.intersectionNumber_mk_eq_eulerCharBelow_sub,
    LineBundleClass.intersectionNumber_mk_eq_eulerCharBelow_sub,
    LineBundleClass.intersectionNumber_mk_eq_eulerCharBelow_sub]
  linarith

include hJ hK in
/-- **Additivity of degrees along a vertical curve.** Let `X` be a scheme over a local ring `R`,
let `J` be the ideal sheaf of an effective Cartier divisor `D` such that line bundles restricted
to `D` have finite-dimensional `H⁰` and `H¹` over the residue field `κ` of `R`, and let `C = V(I)`
be an integral proper curve over `κ`, possibly singular, with `V(I * J)` in the special fibre.
Then the degrees over `κ` satisfy `(a · V(I * J)) = (a · C) + (a · D)`; when `I` is effective
Cartier, `V(I * J)` is the divisor `C + D`. -/
theorem intersectionNumber_subschemeι_mul_of_isIntegral_of_ker_specialFiberι_le
    [IsIntegral I.subscheme]
    (hprop : letI := subschemeOverResidueField (hK.trans (mul_le_of_le_one_right bot_le le_top))
      IsProper (I.subscheme ↘ Spec (.of (ResidueField R))))
    (hdim : letI := subschemeOverResidueField (hK.trans (mul_le_of_le_one_right bot_le le_top))
      RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of (ResidueField R))))
    (hJ' : letI := subschemeOverResidueField (hK.trans (mul_le_of_le_one_left bot_le le_top))
      ∀ (L : InvertibleSheaf X), ∀ i < 2, FiniteDimensional (ResidueField R)
        (Cohomology ((InvertibleSheaf.pullback J.subschemeι).obj L).obj i))
    (a : LineBundleClass X) :
    letI := subschemeOverResidueField hK
    letI := subschemeOverResidueField (hK.trans (mul_le_of_le_one_right bot_le le_top))
    letI := subschemeOverResidueField (hK.trans (mul_le_of_le_one_left bot_le le_top))
    intersectionNumber (ResidueField R) (I * J).subschemeι a =
      intersectionNumber (ResidueField R) I.subschemeι a +
        intersectionNumber (ResidueField R) J.subschemeι a := by
  let := subschemeOverResidueField hK
  let := subschemeOverResidueField (hK.trans (mul_le_of_le_one_right bot_le le_top))
  let := subschemeOverResidueField (hK.trans (mul_le_of_le_one_left bot_le le_top))
  -- On a proper integral scheme of dimension at most one, line bundles have finite-dimensional
  -- `H⁰` and `H¹` and no `H²`, since the structure sheaf has these properties.
  obtain ⟨_, _, hO₂⟩ := cohomology_trivial_of_isIntegral toBase
    (hK.trans (mul_le_of_le_one_right bot_le le_top)) hprop hdim
  rw [intersectionNumber_subschemeι_mul_of_ker_specialFiberι_le toBase I hJ hK
    (fun _ _ hi ↦ InvertibleSheaf.finiteDimensional_cohomology_of_isIntegral _ _ hi)
    (fun _ ↦ InvertibleSheaf.subsingleton_cohomology_of_isIntegral (ResidueField R) _ le_rfl hO₂)
    hJ' a, LineBundleClass.intersectionNumber_mul_of_isIntegral]
  ring

end Sum

section Prod

/-- Peeling off multiples of a curve `C = V(I)` in the special fibre, an integral proper curve over
the residue field: if `V(Iᵐ * P)` lies in the special fibre, where `P` is effective Cartier and line
bundles restricted to `V(P)` have finite-dimensional `H⁰` and `H¹`, then
`(a · V(Iᵐ * P)) = m (a · C) + (a · V(P))`, and line bundles restricted to `V(Iᵐ * P)` have
finite-dimensional `H⁰` and `H¹`. The ideal `N = Iᵐ * P` is a variable, so that the structure over
the residue field of `V(N)`, which depends on the proof that `N` contains the ideal of the
special fibre, can be transported along `N = Iᵐ * P`. -/
private lemma intersectionNumber_subschemeι_pow_mul {I P : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hP : P.IsEffectiveCartier)
    (hKI : (specialFiberι R toBase).ker ≤ I) (hKP : (specialFiberι R toBase).ker ≤ P)
    [IsIntegral I.subscheme]
    (hprop : letI := subschemeOverResidueField hKI
      IsProper (I.subscheme ↘ Spec (.of (ResidueField R))))
    (hdim : letI := subschemeOverResidueField hKI
      RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of (ResidueField R))))
    (hPfin : letI := subschemeOverResidueField hKP
      ∀ (L : InvertibleSheaf X), ∀ i < 2, FiniteDimensional (ResidueField R)
        (Cohomology ((InvertibleSheaf.pullback P.subschemeι).obj L).obj i))
    (a : LineBundleClass X) (m : ℕ) {N : X.IdealSheafData} (hN : N = I ^ m * P)
    (hK : (specialFiberι R toBase).ker ≤ N) :
    letI := subschemeOverResidueField hK
    letI := subschemeOverResidueField hKI
    letI := subschemeOverResidueField hKP
    (∀ (L : InvertibleSheaf X), ∀ i < 2, FiniteDimensional (ResidueField R)
      (Cohomology ((InvertibleSheaf.pullback N.subschemeι).obj L).obj i)) ∧
    intersectionNumber (ResidueField R) N.subschemeι a =
      m * intersectionNumber (ResidueField R) I.subschemeι a +
        intersectionNumber (ResidueField R) P.subschemeι a := by
  induction m generalizing N with
  | zero =>
    rw [pow_zero, one_mul] at hN
    subst hN
    exact ⟨hPfin, by rw [Nat.cast_zero, zero_mul, zero_add]⟩
  | succ m ih =>
    have hN' : N = I * (I ^ m * P) := by rw [hN, pow_succ', mul_assoc]
    subst hN'
    have hKm : (specialFiberι R toBase).ker ≤ I ^ m * P :=
      hK.trans (mul_le_of_le_one_left bot_le le_top)
    obtain ⟨hfin, h⟩ := ih rfl hKm
    have hJm := TauCeti.isEffectiveCartier_mul (TauCeti.isEffectiveCartier_pow hI m) hP
    let := subschemeOverResidueField hKI
    obtain ⟨_, _, hO₂⟩ := cohomology_trivial_of_isIntegral toBase hKI hprop hdim
    refine ⟨fun L ↦ (eulerCharBelow_pullback_subschemeι_mul toBase I hJm hK L
      (fun _ hi ↦ InvertibleSheaf.finiteDimensional_cohomology_of_isIntegral _ _ hi)
      (InvertibleSheaf.subsingleton_cohomology_of_isIntegral (ResidueField R) _ le_rfl hO₂)
      (hfin L)).1, ?_⟩
    rw [intersectionNumber_subschemeι_mul_of_isIntegral_of_ker_specialFiberι_le toBase I hJm hK
      hprop hdim hfin a, h]
    push_cast
    ring

/-- The degree on `V(N)` for `N = ∏ᵢ Iᵢ ^ nᵢ` in the special fibre, by induction on the index
set, together with the finiteness of the cohomology of line bundles restricted to `V(N)` that the
induction carries along. As in `intersectionNumber_subschemeι_pow_mul`, the ideal `N` is a
variable. -/
private lemma intersectionNumber_subschemeι_prod_pow_aux {ι : Type*} (I : ι → X.IdealSheafData)
    (n : ι → ℕ) (hI : ∀ i, (I i).IsEffectiveCartier)
    (hKI : ∀ i, (specialFiberι R toBase).ker ≤ I i) [∀ i, IsIntegral (I i).subscheme]
    (hprop : ∀ i, letI := subschemeOverResidueField (hKI i)
      IsProper ((I i).subscheme ↘ Spec (.of (ResidueField R))))
    (hdim : ∀ i, letI := subschemeOverResidueField (hKI i)
      RelativeDimensionLE 1 ((I i).subscheme ↘ Spec (.of (ResidueField R))))
    (a : LineBundleClass X) (s : Finset ι) {N : X.IdealSheafData} (hN : N = ∏ i ∈ s, I i ^ n i)
    (hK : (specialFiberι R toBase).ker ≤ N) :
    letI := subschemeOverResidueField hK
    (∀ (L : InvertibleSheaf X), ∀ j < 2, FiniteDimensional (ResidueField R)
      (Cohomology ((InvertibleSheaf.pullback N.subschemeι).obj L).obj j)) ∧
    intersectionNumber (ResidueField R) N.subschemeι a =
      ∑ i ∈ s, letI := subschemeOverResidueField (hKI i)
        n i * intersectionNumber (ResidueField R) (I i).subschemeι a := by
  classical
  induction s using Finset.induction_on generalizing N with
  | empty =>
    -- The empty divisor cuts out the empty closed subscheme, which has no cohomology.
    rw [Finset.prod_empty] at hN
    subst hN
    have : IsEmpty (1 : X.IdealSheafData).subscheme :=
      inferInstanceAs (IsEmpty (⊤ : X.IdealSheafData).subscheme)
    have (M : (1 : X.IdealSheafData).subscheme.Modules) (j : ℕ) :=
      M.subsingleton_cohomology_of_isEmpty j
    exact ⟨fun _ _ _ ↦ inferInstance, by
      rw [Finset.sum_empty, LineBundleClass.intersectionNumber_eq_zero_of_isEmpty]⟩
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj] at hN
    have hKs : (specialFiberι R toBase).ker ≤ ∏ i ∈ s, I i ^ n i :=
      hK.trans (hN ▸ mul_le_of_le_one_left bot_le le_top)
    obtain ⟨hfin, h⟩ := ih rfl hKs
    have hP := isEffectiveCartier_prod (s := s) (I := fun i ↦ I i ^ n i) fun i _ ↦
      TauCeti.isEffectiveCartier_pow (hI i) (n i)
    obtain ⟨hNfin, hN'⟩ := intersectionNumber_subschemeι_pow_mul toBase (hI j) hP (hKI j) hKs
      (hprop j) (hdim j) hfin a (n j) hN hK
    exact ⟨hNfin, by rw [hN', h, Finset.sum_insert hj]⟩

/-- **Degrees on vertical divisors with multiplicities.** Let `X` be a scheme over a local ring `R`
with residue field `κ`, and let `Cᵢ = V(Iᵢ)` for `i ∈ s` be effective Cartier divisors contained in
the special fibre that are integral proper curves over `κ`, such as the components of the special
fibre of a proper regular model. If the divisor `Σᵢ nᵢ Cᵢ`, cut out by `∏ᵢ Iᵢ ^ nᵢ`, is contained in
the special fibre, as it is when `nᵢ` is at most the multiplicity of `Cᵢ`, then the degree over `κ`
of a line-bundle class `a` on it is `Σᵢ nᵢ (a · Cᵢ)`. The divisor need not be reduced. The sum
runs over the subtype `↑s`, so that each `Cᵢ` is a scheme over `κ` through the hypotheses on
`i ∈ s` alone. -/
theorem intersectionNumber_subschemeι_prod_pow_of_ker_specialFiberι_le {ι : Type*}
    (s : Finset ι) (I : ι → X.IdealSheafData) (n : ι → ℕ)
    (hI : ∀ i ∈ s, (I i).IsEffectiveCartier)
    (hKI : ∀ i ∈ s, (specialFiberι R toBase).ker ≤ I i)
    (hint : ∀ i ∈ s, IsIntegral (I i).subscheme)
    (hprop : ∀ i (hi : i ∈ s), letI := subschemeOverResidueField (hKI i hi)
      IsProper ((I i).subscheme ↘ Spec (.of (ResidueField R))))
    (hdim : ∀ i (hi : i ∈ s), letI := subschemeOverResidueField (hKI i hi)
      RelativeDimensionLE 1 ((I i).subscheme ↘ Spec (.of (ResidueField R))))
    (hK : (specialFiberι R toBase).ker ≤ ∏ i ∈ s, I i ^ n i) (a : LineBundleClass X) :
    letI := subschemeOverResidueField hK
    intersectionNumber (ResidueField R) (∏ i ∈ s, I i ^ n i).subschemeι a =
      ∑ i : s, letI := subschemeOverResidueField (hKI i i.property)
        n i * intersectionNumber (ResidueField R) (I i).subschemeι a :=
  have (i : s) : IsIntegral (I i).subscheme := hint i i.property
  (intersectionNumber_subschemeι_prod_pow_aux toBase (ι := s) (fun i ↦ I i) (fun i ↦ n i)
    (fun i ↦ hI i i.property) (fun i ↦ hKI i i.property) (fun i ↦ hprop i i.property)
    (fun i ↦ hdim i i.property) a Finset.univ (Finset.prod_coe_sort s _).symm hK).2

/-- **The degree on the special fibre.** Let `X` be a regular Noetherian integral scheme, proper
over a local ring `R` of dimension at most one whose maximal ideal is generated by `π`, with all
points of codimension at most two and generic point away from the closed point, such as a proper
regular model of a curve over a discrete valuation ring. Then the degree over the residue field of
a line-bundle class `a` on the special fibre `X_s = Σᵢ mᵢ Cᵢ` is `Σᵢ mᵢ (a · Cᵢ)`, where `Cᵢ` are
the components of the special fibre, with their reduced structures, and `mᵢ` their multiplicities.
-/
theorem intersectionNumber_subschemeι_ker_specialFiberι_eq_sum [IsProper toBase]
    [Ring.DimensionLEOne R] [IsIntegral X] [IsNoetherian X] [TauCeti.AlgebraicGeometry.IsRegular X]
    (hX : ∀ x : X, Order.coheight x ≤ 2) (hη : toBase (genericPoint X) ≠ closedPoint R) {π : R}
    (hπ : maximalIdeal R = Ideal.span {π}) (a : LineBundleClass X) :
    letI := subschemeOverResidueField (le_refl (specialFiberι R toBase).ker)
    intersectionNumber (ResidueField R) (specialFiberι R toBase).ker.subschemeι a =
      ∑ i : (toBase.finite_setOf_base_eq_closedPoint
          (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset,
        letI := subschemeOverResidueField
          (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
            ((Set.Finite.mem_toFinset _).mp i.property))
        (toBase.specialFiberMultiplicity π i : ℤ) * intersectionNumber (ResidueField R)
          (vanishingIdeal
            ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩).subschemeι a := by
  let S := (toBase.finite_setOf_base_eq_closedPoint
    (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset
  exact (intersectionNumber_subschemeι_prod_pow_aux toBase (ι := S)
    (fun i ↦ vanishingIdeal ⟨closure {((i : CodimensionOnePoint X) : X)}, isClosed_closure⟩)
    (fun i ↦ toBase.specialFiberMultiplicity π i)
    (fun i ↦ isEffectiveCartier_vanishingIdeal_closure_singleton
      (i : CodimensionOnePoint X).property)
    (fun i ↦ toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
      ((Set.Finite.mem_toFinset _).mp i.property))
    (fun _ ↦ isProper_subschemeOverResidueField _)
    (fun i ↦ toBase.relativeDimensionLE_subscheme_vanishingIdeal_closure_singleton hX
      (fun h ↦ one_ne_zero ((i : CodimensionOnePoint X).property.symm.trans
        (Order.coheight_eq_zero.mpr h))) ((Set.Finite.mem_toFinset _).mp i.property))
    a Finset.univ ((toBase.ker_specialFiberι_eq_prod_vanishingIdeal hη hπ).trans
      (Finset.prod_coe_sort S _).symm) le_rfl).2

end Prod

section Cycle

open Chow
open LineBundleClass (cycleIntersectionNumber pullback)

variable [IsProper toBase]

/-- The **intersection pairing with vertical one-cycles** of a proper scheme `X` over a local ring
`R` with residue field `κ`, such as a proper model of a curve over a discrete valuation ring. A
vertical one-cycle is a one-cycle `Σ nₓ [x]` on the special fibre `X_s`, a proper scheme over `κ`,
and a line-bundle class `a` on `X` pairs with it by
`(a · Σ nₓ [x]) = Σ nₓ deg_κ (a|_{closure {x}})`,
the pairing on `X_s` of the restriction of `a` to `X_s`. It is additive in both arguments. -/
def verticalCycleIntersectionNumber :
    Additive (LineBundleClass X) →+ (cyclesOfDimension (specialFiber R toBase).left 1 →+ ℤ) :=
  (cycleIntersectionNumber (ResidueField R) (specialFiber R toBase).left).comp
    (LineBundleClass.pullbackHom (specialFiberι R toBase)).toAdditive

/-- The pairing with vertical one-cycles is the pairing on the special fibre of the restriction to
the special fibre. -/
theorem verticalCycleIntersectionNumber_apply (a : LineBundleClass X)
    (α : cyclesOfDimension (specialFiber R toBase).left 1) :
    toBase.verticalCycleIntersectionNumber (Additive.ofMul a) α =
      cycleIntersectionNumber (ResidueField R) (specialFiber R toBase).left
        (Additive.ofMul (pullback (specialFiberι R toBase) a)) α := by
  rw [verticalCycleIntersectionNumber, AddMonoidHom.comp_apply, MonoidHom.toAdditive_apply_apply,
    toMul_ofMul, LineBundleClass.pullbackHom_apply]

/-- **Vertical prime cycles are curves on `X`.** The pairing of a line-bundle class `a` on `X` with
the prime vertical cycle `[x]` of a point `x` of dimension one of the special fibre is the
intersection number `(a · C)` over the residue field of the curve `C ⊆ X`, the closure of the image
of `x` with its reduced structure. -/
theorem verticalCycleIntersectionNumber_single [DecidableEq (specialFiber R toBase).left]
    (a : LineBundleClass X) (x : pointsOfDimension (specialFiber R toBase).left 1) :
    letI := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
        (toBase.base_specialFiberι_eq_closedPoint x))
    toBase.verticalCycleIntersectionNumber (Additive.ofMul a)
        ⟨Function.locallyFinsuppWithin.single (x : (specialFiber R toBase).left) 1,
          single_mem_cyclesOfDimension x.property 1⟩ =
      intersectionNumber (ResidueField R)
        (vanishingIdeal ⟨closure {specialFiberι R toBase x}, isClosed_closure⟩).subschemeι a := by
  have hI := toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton
    (toBase.base_specialFiberι_eq_closedPoint x)
  let := subschemeOverResidueField hI
  let : CompactSpace (specialFiber R toBase).left :=
    QuasiCompact.compactSpace_of_compactSpace
      ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R)))
  have := isClosedImmersion_subschemeToSpecialFiber hI
  have := isClosedImmersion_specialFiberι R toBase
  have : (subschemeToSpecialFiber hI).IsOver (Spec (.of (ResidueField R))) := ⟨rfl⟩
  have hbasis : cyclesOfDimensionBasis (specialFiber R toBase).left 1 x =
      ⟨_, single_mem_cyclesOfDimension x.property 1⟩ :=
    Subtype.ext (coe_cyclesOfDimensionBasis ..)
  -- The generic point of the closure of `x` in `X` lies over `x`.
  have hgen : subschemeToSpecialFiber hI (genericPoint
      (vanishingIdeal ⟨closure {specialFiberι R toBase x}, isClosed_closure⟩).subscheme) = x := by
    apply (specialFiberι R toBase).isClosedEmbedding.injective
    rw [← Scheme.Hom.comp_apply, subschemeToSpecialFiber_specialFiberι,
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton]
  rw [verticalCycleIntersectionNumber_apply, ← hbasis,
    LineBundleClass.cycleIntersectionNumber_basis_of_isClosedImmersion (ResidueField R) _
      (subschemeToSpecialFiber hI) x hgen, LineBundleClass.intersectionNumber_pullback,
    subschemeToSpecialFiber_specialFiberι]

/-- **The projection formula for vertical one-cycles.** Let `f : Y ⟶ X` be a morphism of proper
schemes over a local ring `R`, and let `g : Y_s ⟶ X_s` be a morphism of their special fibres over
the residue field compatible with `f`, such as the morphism of special fibres induced by a morphism
over `R`. Then a line-bundle class `a` on `X` and a vertical one-cycle `α` on `Y` satisfy
`(a · g_* α) = (f^* a · α)`, where `g_*` is the pushforward of cycles. -/
theorem verticalCycleIntersectionNumber_cyclesMap {Y : Scheme.{u}} (toBase' : Y ⟶ Spec (.of R))
    [IsProper toBase'] (f : Y ⟶ X)
    (g : (specialFiber R toBase').left ⟶ (specialFiber R toBase).left)
    [g.IsOver (Spec (.of (ResidueField R)))]
    (hg : g ≫ specialFiberι R toBase = specialFiberι R toBase' ≫ f) (a : LineBundleClass X)
    (α : cyclesOfDimension (specialFiber R toBase').left 1) :
    letI : IsProper g := g.isProper_of_isOver (Spec (.of (ResidueField R)))
    toBase.verticalCycleIntersectionNumber (Additive.ofMul a)
        (cyclesMap (ResidueField R) g α) =
      toBase'.verticalCycleIntersectionNumber (Additive.ofMul (pullback f a)) α := by
  rw [verticalCycleIntersectionNumber_apply, verticalCycleIntersectionNumber_apply,
    LineBundleClass.cycleIntersectionNumber_cyclesMap, LineBundleClass.pullback_comp,
    LineBundleClass.pullback_comp, hg]

end Cycle

section Component

open Chow

/-- On an irreducible scheme of dimension at most two over a local ring, whose generic point lies
outside the special fibre, a point of dimension one of the special fibre is a codimension-one
point of `X`: it is the generic point of an irreducible component of the special fibre. -/
theorem coheight_specialFiberι_eq_one [IrreducibleSpace X] (hX : ∀ x : X, Order.coheight x ≤ 2)
    (hη : toBase (genericPoint X) ≠ closedPoint R)
    (x : pointsOfDimension (specialFiber R toBase).left 1) :
    Order.coheight (specialFiberι R toBase x) = 1 := by
  have := isClosedImmersion_specialFiberι R toBase
  have hx : Order.height (specialFiberι R toBase x) = 1 := by
    obtain ⟨n, hn, hn'⟩ := mem_pointsOfDimension.mp x.property
    rw [Scheme.Hom.height_apply_eq_height, hn]
    exact_mod_cast hn'
  -- A point of height one has a proper specialization, whose coheight is at most two.
  obtain ⟨z, hz⟩ := not_isMin_iff.mp fun h ↦
    one_ne_zero (hx.symm.trans (Order.height_eq_zero.mpr h))
  have hlt := (Order.coheight_add_one_le hz).trans (hX z)
  -- The point is not the generic point of `X`, so it has a proper generization.
  have hne : Order.coheight (specialFiberι R toBase x) ≠ 0 := fun h ↦ by
    have hle : specialFiberι R toBase x ≤ genericPoint X :=
      Scheme.le_iff_specializes.mpr ((genericPoint_spec X).specializes (Set.mem_univ _))
    have heq : genericPoint X = specialFiberι R toBase x :=
      (Scheme.le_iff_specializes.mp hle).antisymm
        (Scheme.le_iff_specializes.mp (Order.coheight_eq_zero.mp h hle)) |>.eq
    exact hη (by rw [heq]; exact toBase.base_specialFiberι_eq_closedPoint x)
  generalize Order.coheight (specialFiberι R toBase x) = n at hlt hne ⊢
  induction n with
  | top => simp at hlt
  | coe n =>
    norm_cast at hlt hne ⊢
    omega

open scoped Matrix

variable [IsIntegral X] [IsNoetherian X] [Ring.DimensionLEOne R]
  (hX : ∀ x : X, Order.coheight x ≤ 2) (hη : toBase (genericPoint X) ≠ closedPoint R)

/-- The irreducible component of the special fibre, as indexed by the intersection matrix, whose
generic point is a given point of dimension one of the special fibre. -/
def specialFiberComponent (x : pointsOfDimension (specialFiber R toBase).left 1) :
    (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset :=
  ⟨⟨specialFiberι R toBase x, toBase.coheight_specialFiberι_eq_one hX hη x⟩,
    (Set.Finite.mem_toFinset _).mpr (toBase.base_specialFiberι_eq_closedPoint x)⟩

/-- The generic point of the component `specialFiberComponent hX hη x` is the image of `x`. -/
@[simp]
theorem coe_specialFiberComponent (x : pointsOfDimension (specialFiber R toBase).left 1) :
    ((toBase.specialFiberComponent hX hη x : CodimensionOnePoint X) : X) =
      specialFiberι R toBase x :=
  (rfl)

variable [IsProper toBase]

/-- The **coefficients on the components** of the special fibre of a vertical one-cycle: on an
integral scheme of dimension at most two, proper over a local ring, whose generic point lies outside
the special fibre, the vertical one-cycle `Σ nₓ [x]` has coefficient `nₓ` on the component of the
special fibre whose generic point is `x` (`specialFiberComponent`). -/
def verticalCycleCoefficients :
    cyclesOfDimension (specialFiber R toBase).left 1 →+
      ((toBase.finite_setOf_base_eq_closedPoint
        (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset → ℤ) :=
  letI : CompactSpace (specialFiber R toBase).left := QuasiCompact.compactSpace_of_compactSpace
    ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R)))
  ((Finsupp.linearEquivFunOnFinite ℤ ℤ _).toLinearMap ∘ₗ
    Finsupp.lmapDomain ℤ ℤ (toBase.specialFiberComponent hX hη) ∘ₗ
    (cyclesOfDimensionEquivFinsupp (specialFiber R toBase).left 1).toLinearMap).toAddMonoidHom

/-- The prime vertical cycle `[x]` has coefficient one on the component with generic point `x` and
zero on the others. -/
theorem verticalCycleCoefficients_single [DecidableEq (specialFiber R toBase).left]
    [DecidableEq (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset]
    (x : pointsOfDimension (specialFiber R toBase).left 1) :
    toBase.verticalCycleCoefficients hX hη
        ⟨Function.locallyFinsuppWithin.single (x : (specialFiber R toBase).left) 1,
          single_mem_cyclesOfDimension x.property 1⟩ =
      Pi.single (toBase.specialFiberComponent hX hη x) 1 := by
  let : CompactSpace (specialFiber R toBase).left := QuasiCompact.compactSpace_of_compactSpace
    ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R)))
  have hbasis : cyclesOfDimensionBasis (specialFiber R toBase).left 1 x =
      ⟨_, single_mem_cyclesOfDimension x.property 1⟩ :=
    Subtype.ext (coe_cyclesOfDimensionBasis ..)
  rw [← hbasis, verticalCycleCoefficients, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap]
  have hrepr : cyclesOfDimensionEquivFinsupp (specialFiber R toBase).left 1
      (cyclesOfDimensionBasis (specialFiber R toBase).left 1 x) = Finsupp.single x 1 :=
    Finsupp.ext fun y ↦ by
      rw [cyclesOfDimensionEquivFinsupp_apply, ← cyclesOfDimensionBasis_repr_apply,
        Module.Basis.repr_self]
  rw [hrepr, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.linearEquivFunOnFinite_single]

variable [TauCeti.AlgebraicGeometry.IsRegular X]

/-- **Vertical cycles and the intersection matrix.** On a regular Noetherian integral proper
scheme of dimension at most two over a local ring of dimension at most one, such as a proper
regular model of a curve over a discrete valuation ring, the pairing of the class of `𝒪_X(Cⱼ)` of
a component `Cⱼ` of the special fibre with the prime vertical cycle `[x]` of the generic point of a
component `Cᵢ` is the entry `aᵢⱼ = (Cⱼ · Cᵢ)` of the intersection matrix. -/
theorem verticalCycleIntersectionNumber_single_inv_mk_toInvertibleSheaf
    [DecidableEq (specialFiber R toBase).left]
    (x : pointsOfDimension (specialFiber R toBase).left 1)
    (j : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset) :
    toBase.verticalCycleIntersectionNumber
        (Additive.ofMul (LineBundleClass.mk (isEffectiveCartier_vanishingIdeal_closure_singleton
          (j : CodimensionOnePoint X).property).toInvertibleSheaf)⁻¹)
        ⟨Function.locallyFinsuppWithin.single (x : (specialFiber R toBase).left) 1,
          single_mem_cyclesOfDimension x.property 1⟩ =
      toBase.specialFiberIntersectionMatrix hη (toBase.specialFiberComponent hX hη x) j := by
  rw [verticalCycleIntersectionNumber_single, specialFiberIntersectionMatrix_apply]
  -- The two sides differ only by the generic point of the component, which is the image of `x` by
  -- definition (`coe_specialFiberComponent`), and by proofs depending on it, so `rw` and `simp`
  -- cannot rewrite it.
  rfl

/-- **The pairing of vertical divisors.** On a proper regular model as in
`verticalCycleIntersectionNumber_single_inv_mk_toInvertibleSheaf`, the vertical divisor
`D = Σⱼ vⱼ Cⱼ`, with class `∏ⱼ [𝒪_X(Cⱼ)] ^ vⱼ`, pairs with the prime vertical cycle of the
generic point of a component `Cᵢ` by `(D · Cᵢ) = Σⱼ aᵢⱼ vⱼ`, the `i`-th entry of `A v` for the
intersection matrix `A`. -/
theorem verticalCycleIntersectionNumber_verticalLineBundleLinear_single
    [DecidableEq (specialFiber R toBase).left]
    (v : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset → ℤ)
    (x : pointsOfDimension (specialFiber R toBase).left 1) :
    toBase.verticalCycleIntersectionNumber (toBase.verticalLineBundleLinear hη v)
        ⟨Function.locallyFinsuppWithin.single (x : (specialFiber R toBase).left) 1,
          single_mem_cyclesOfDimension x.property 1⟩ =
      (toBase.specialFiberIntersectionMatrix hη *ᵥ v) (toBase.specialFiberComponent hX hη x) := by
  rw [← ofMul_toMul (toBase.verticalLineBundleLinear hη v), toMul_verticalLineBundleLinear_apply,
    ofMul_prod, map_sum, AddMonoidHom.finsetSum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ofMul_zpow, map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul,
    verticalCycleIntersectionNumber_single_inv_mk_toInvertibleSheaf, mul_comm]

/-- **The pairing of vertical divisors with vertical cycles.** On a proper regular model as in
`verticalCycleIntersectionNumber_single_inv_mk_toInvertibleSheaf`, the vertical divisor
`D = Σⱼ vⱼ Cⱼ` pairs with a vertical one-cycle `β` by `(D · β) = cᵀ A v`, where `c` is the vector
of coefficients of `β` on the components and `A` is the intersection matrix of the special fibre. -/
theorem verticalCycleIntersectionNumber_verticalLineBundleLinear
    (v : (toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset → ℤ)
    (β : cyclesOfDimension (specialFiber R toBase).left 1) :
    toBase.verticalCycleIntersectionNumber (toBase.verticalLineBundleLinear hη v) β =
      toBase.verticalCycleCoefficients hX hη β ⬝ᵥ
        (toBase.specialFiberIntersectionMatrix hη *ᵥ v) := by
  classical
  let : CompactSpace (specialFiber R toBase).left := QuasiCompact.compactSpace_of_compactSpace
    ((specialFiber R toBase).left ↘ Spec (.of (ResidueField R)))
  let dot : ((toBase.finite_setOf_base_eq_closedPoint
      (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (· ⬝ᵥ (toBase.specialFiberIntersectionMatrix hη *ᵥ v))
      fun _ _ ↦ add_dotProduct _ _ _
  suffices h : toBase.verticalCycleIntersectionNumber (toBase.verticalLineBundleLinear hη v) =
      dot.comp (toBase.verticalCycleCoefficients hX hη) from DFunLike.congr_fun h β
  apply AddMonoidHom.toIntLinearMap_injective
  apply (cyclesOfDimensionBasis (specialFiber R toBase).left 1).ext
  intro x
  have hbasis : cyclesOfDimensionBasis (specialFiber R toBase).left 1 x =
      ⟨_, single_mem_cyclesOfDimension x.property 1⟩ :=
    Subtype.ext (coe_cyclesOfDimensionBasis ..)
  rw [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_toIntLinearMap, hbasis,
    verticalCycleIntersectionNumber_verticalLineBundleLinear_single, AddMonoidHom.comp_apply,
    verticalCycleCoefficients_single, AddMonoidHom.mk'_apply, single_dotProduct, one_mul]

variable [Flat toBase] {π : R} (hπ : maximalIdeal R = Ideal.span {π})
  (h₁ : ∀ (η : CodimensionOnePoint X) (hc : toBase η = closedPoint R),
    letI := subschemeOverResidueField
      (toBase.ker_specialFiberι_le_vanishingIdeal_closure_singleton hc)
    FiniteDimensional (ResidueField R) (Cohomology (InvertibleSheaf.trivial
      (vanishingIdeal ⟨closure {(η : X)}, isClosed_closure⟩).subscheme).obj 1))
include hπ h₁

/-- **Vertical cycles have nonpositive self-intersection.** On a proper flat regular model as in
`AlgebraicGeometry.Scheme.Hom.specialFiberIntersectionMatrix_mulVec_specialFiberMultiplicity`, a
vertical one-cycle `β = Σᵢ cᵢ Cᵢ`, paired with its own divisor `Σᵢ cᵢ Cᵢ`, has `β² ≤ 0`. -/
theorem verticalCycleIntersectionNumber_self_nonpos
    (β : cyclesOfDimension (specialFiber R toBase).left 1) :
    toBase.verticalCycleIntersectionNumber
        (toBase.verticalLineBundleLinear hη (toBase.verticalCycleCoefficients hX hη β)) β ≤ 0 := by
  have := toBase.dotProduct_mulVec_specialFiberIntersectionMatrix_nonpos hX hη h₁ hπ
    (K := ℤ) (toBase.verticalCycleCoefficients hX hη β)
  rwa [(funext fun _ ↦ Int.cast_id : (Int.cast : ℤ → ℤ) = fun n ↦ n), Matrix.map_id',
    ← toBase.verticalCycleIntersectionNumber_verticalLineBundleLinear hX hη] at this

/-- **The vertical cycles of self-intersection zero.** On a proper flat regular model as in
`verticalCycleIntersectionNumber_self_nonpos` with connected special fibre, a vertical one-cycle
`β = Σᵢ cᵢ Cᵢ` has `β² = 0` exactly when its coefficients are proportional to the multiplicities
`mᵢ` of the components: `mⱼ cᵢ = mᵢ cⱼ` for all components `Cᵢ` and `Cⱼ`. -/
theorem verticalCycleIntersectionNumber_self_eq_zero_iff
    (hconn : _root_.IsPreconnected (toBase ⁻¹' {closedPoint R}))
    (β : cyclesOfDimension (specialFiber R toBase).left 1) :
    toBase.verticalCycleIntersectionNumber
        (toBase.verticalLineBundleLinear hη (toBase.verticalCycleCoefficients hX hη β)) β = 0 ↔
      ∀ i j : (toBase.finite_setOf_base_eq_closedPoint
          (toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hη) hη).toFinset,
        (toBase.specialFiberMultiplicity π j : ℤ) * toBase.verticalCycleCoefficients hX hη β i =
          toBase.specialFiberMultiplicity π i * toBase.verticalCycleCoefficients hX hη β j := by
  have := toBase.dotProduct_mulVec_specialFiberIntersectionMatrix_eq_zero_iff hX hη h₁ hπ
    (K := ℤ) hconn (toBase.verticalCycleCoefficients hX hη β)
  rwa [(funext fun _ ↦ Int.cast_id : (Int.cast : ℤ → ℤ) = fun n ↦ n), Matrix.map_id',
    ← toBase.verticalCycleIntersectionNumber_verticalLineBundleLinear hX hη] at this

end Component

end AlgebraicGeometry.Scheme.Hom
