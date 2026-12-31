/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.Algebra.Algebra.Operations
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
public import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Coordinate.Map
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SchemeTheoreticallyDominant
import TauCeti.FieldTheory.RatFunc.Automorphism
import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import TauCeti.RingTheory.Spectrum.Prime.Polynomial

/-!
# The projective line over a commutative ring

The projective line over a commutative ring `R` is `ℙ¹_R = Proj R[X₀, X₁]`, written here, following
the convention of `TauCeti.SymmetricAlgebra.projToSpec`, as the projective spectrum of the
symmetric algebra of `R²`, whose two standard basis vectors are the homogeneous coordinates `X₀` and
`X₁`.

It is covered by the two standard affine charts `D₊(Xᵢ)`. The chart `D₊(Xᵢ)` is the spectrum of
the degree-zero part `R[X₀, X₁]_(Xᵢ)` of the localization away from `Xᵢ`, and dehomogenization,
setting `Xᵢ = 1` and the other coordinate to `X`, identifies it with the polynomial ring `R[X]`:
the fraction `p / Xᵢⁿ` of a form `p` of degree `n` goes to `p` with `Xᵢ = 1`.
Each chart `Spec R[X] ⟶ ℙ¹_R` is a schematically dense open immersion over any ring.
The projective line `ℙ¹_R` is proper over `R`, as the Proj of the symmetric algebra of a finite
module (`TauCeti.SymmetricAlgebra.instIsProperOver`), and smooth of relative dimension one over
`R`, as the case `n = 1` of the smoothness of `ℙⁿ_R`
(`TauCeti.SymmetricAlgebra.instSmoothOfRelativeDimensionOverFin`); it is integral when `R` is a
domain, and its local rings are regular when `R` is a regular ring. Its formation commutes with
every change of base ring `R → S`: `ℙ¹_S` is the fibre product `ℙ¹_R ×_{Spec R} Spec S`.
Over a domain, its function field is the fraction field `R(X)` of the ring `R[X]` of functions on
the chart `D₊(X₀)`, the function `X₁ / X₀` on that chart going to `X`.

## Main definitions

* `TauCeti.AlgebraicGeometry.projectiveLine R`: the projective line over `R`, a scheme over
  `Spec R`.
* `TauCeti.AlgebraicGeometry.projectiveLine.coord R i`: the homogeneous coordinate `Xᵢ`.
* `TauCeti.AlgebraicGeometry.projectiveLine.dehomogenize R i`: setting `Xᵢ = 1` and the other
  coordinate to `X`, an `R`-algebra map `R[X₀, X₁] → R[X]`.
* `TauCeti.AlgebraicGeometry.projectiveLine.awayEquivPolynomial R i`: the ring of the chart
  `D₊(Xᵢ)` is `R[X]`.
* `TauCeti.AlgebraicGeometry.projectiveLine.awayι R i`: the open immersion of that chart.
* `TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι R i`: that chart with source
  literally `Spec R[X]`.
* `TauCeti.AlgebraicGeometry.projectiveLine.standardCover R`: the two standard opens as a cover.
* `TauCeti.AlgebraicGeometry.projectiveLine.polynomialCover R`: the same cover with polynomial
  chart sources.
* `TauCeti.AlgebraicGeometry.projectiveLine.infinitySection R`: the section `[0 : 1]`; over a
  field `K`, `TauCeti.AlgebraicGeometry.projectiveLine.infinity K` is its single image point.
* `TauCeti.AlgebraicGeometry.projectiveLine.chartSectionsEquiv R i`: the functions on the chart
  `D₊(Xᵢ)` are the polynomials `R[X]`.
* `TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection R S`: for an `R`-algebra `S`, the
  projection `ℙ¹_S ⟶ ℙ¹_R`.
* `TauCeti.AlgebraicGeometry.projectiveLine.functionFieldEquiv R`: over a domain `R`, the function
  field of `ℙ¹_R` is `R(X)`, as an `R`-algebra.
* `TauCeti.AlgebraicGeometry.projectiveLine.coordinateFunction R`: over a domain `R`, the rational
  function `X₁ / X₀`.

## Main results

* `TauCeti.AlgebraicGeometry.projectiveLine.exists_eq_coord_pow_mul_add_coord_pow_mul`: a form
  of degree `k + l` with `k ≤ l + 1` is `X₀ᵏ a + X₁ᵏ b` for forms `a` and `b` of degree `l`.
* `TauCeti.AlgebraicGeometry.projectiveLine.exists_eq_coord_pow_mul_add_coord_pow_mul_add`: for
  `k = l + m + 2`, a form of degree `k + l` is `X₀ᵏ a + X₁ᵏ b + (X₀X₁)ˡ⁺¹ c` with `c` of degree `m`.
* `TauCeti.AlgebraicGeometry.projectiveLine.coord_mem_nonZeroDivisors`: homogeneous coordinates
  are nonzerodivisors over any ring, so every `polynomialChartι` is schematically dense.
* `TauCeti.AlgebraicGeometry.projectiveLine.opensRange_polynomialChartι` and
  `TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_preimage_basicOpen_rev`: the chart
  ranges are the standard basic opens and their overlap is the locus where `X` is invertible.
* `TauCeti.AlgebraicGeometry.projectiveLine.range_polynomialChartι_union_range_polynomialChartι`:
  the two ranges cover.
* `TauCeti.AlgebraicGeometry.projectiveLine.range_infinitySection`: the infinity section is the
  complement of the zeroth chart over any ring; it is a closed immersion and misses that chart
  by `TauCeti.AlgebraicGeometry.projectiveLine.infinitySection_notMem_range_polynomialChartι`.
* `TauCeti.AlgebraicGeometry.projectiveLine.compl_range_polynomialChartι`: over a field the
  complement is the singleton `infinity`.
* `TauCeti.AlgebraicGeometry.projectiveLine.awayEquivPolynomial_mk`: the chart isomorphism
  sends `p / Xᵢⁿ` to the dehomogenization of `p`.
* `TauCeti.AlgebraicGeometry.projectiveLine.iSup_basicOpen_coord_eq_top`,
  `TauCeti.AlgebraicGeometry.projectiveLine.exists_eq_awayι` and
  `TauCeti.AlgebraicGeometry.projectiveLine.basicOpen_coord_sup_eq_top`: the two charts cover
  `ℙ¹_R`, and by `TauCeti.AlgebraicGeometry.projectiveLine.isAffineOpen_basicOpen_coord` each
  chart is affine.
* `TauCeti.AlgebraicGeometry.projectiveLine.chartSectionsEquiv_awayToSection`: on the chart
  `D₊(Xᵢ)`, `chartSectionsEquiv` agrees with the chart isomorphism on the fractions
  `Proj.awayToSection a`, and `TauCeti.AlgebraicGeometry.projectiveLine.awayToSection_algebraMap`:
  the constants restrict to the fractions `c / 1`, and
  `TauCeti.AlgebraicGeometry.projectiveLine.val_map_baseRingToGlobalSections`: on every open, the
  constant global function `r` takes the value `r` in every localization.
* `TauCeti.AlgebraicGeometry.projectiveLine.chartSectionsEquiv_symm_X_eq_affineCoordinate`: the
  polynomial generator corresponds to the chart's affine coordinate.
* `TauCeti.AlgebraicGeometry.projectiveLine.nonempty_basicOpen_coord` and
  `TauCeti.AlgebraicGeometry.projectiveLine.nonempty_basicOpen_coord_overlap`: over a nontrivial
  ring, both standard charts and their overlap are nonempty.
* `TauCeti.AlgebraicGeometry.projectiveLine.isIntegral`: `ℙ¹_R` is integral over a domain.
* `TauCeti.AlgebraicGeometry.projectiveLine.isRegularLocalRing_stalk`: its local rings are
  regular over a regular ring.
* `TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection`: `ℙ¹_S` is the base
  change of `ℙ¹_R` along `Spec S ⟶ Spec R`.
* `TauCeti.AlgebraicGeometry.projectiveLine.SpecMap_chartSectionsEquiv_fromSpec`: identifying
  the functions on `D₊(Xᵢ)` with `R[X]`, the affine chart is the polynomial chart inclusion.
* `TauCeti.AlgebraicGeometry.projectiveLine.functionFieldEquiv_germToFunctionField`: on the chart
  `D₊(X₀)`, the identification of the function field with `R(X)` is `chartSectionsEquiv`.
* `TauCeti.AlgebraicGeometry.projectiveLine.functionFieldEquiv_symm_X`: that identification sends
  the function `X₁ / X₀` to `X`.
* `TauCeti.AlgebraicGeometry.projectiveLine.functionFieldEquiv_coordinateFunction`: the rational
  coordinate corresponds to `RatFunc.X`.
* `TauCeti.AlgebraicGeometry.projectiveLine.algHom_ext`: an `R`-algebra homomorphism from the
  function field is determined by the image of the rational coordinate.
* `TauCeti.AlgebraicGeometry.projectiveLine.hom_ext_of_functionFieldMap_coordinateFunction`: a
  dominant `R`-morphism from an integral scheme to `ℙ¹_R` is determined by its pullback of the
  rational coordinate.
* `TauCeti.AlgebraicGeometry.projectiveLine.germToFunctionField_affineCoordinate_zero` and
  `TauCeti.AlgebraicGeometry.projectiveLine.germToFunctionField_affineCoordinate_one`: the
  generic germs of the two affine coordinates are `t` and `t⁻¹`, where `t = X₁ / X₀`.
* `TauCeti.AlgebraicGeometry.projectiveLine.germToFunctionField_chartSectionsEquiv_symm_X`: on
  either chart `D₊(Xᵢ)`, the function `X` of the chart ring `R[X]` has the same generic germ as
  the affine coordinate of that chart.
* `TauCeti.AlgebraicGeometry.projectiveLine.natDegree_dehomogenize_le` and
  `TauCeti.AlgebraicGeometry.projectiveLine.dehomogenize_eq_zero_iff`: dehomogenizing a form of
  degree `j` gives a polynomial of degree at most `j`, and is injective on such forms.
* `TauCeti.AlgebraicGeometry.projectiveLine.eq_zero_of_coord_pow_mul_eq`: a form `c` of degree
  `m` with `X₀ᵏ X₁ᵏ' c = (X₀X₁)ᵐ⁺¹ (X₁ᵏ' a - X₀ᵏ b)`, for `b` of degree `k' - m - 2`, vanishes.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section II.2.
* The Stacks Project, Section 27.8 (the projective spectrum of a graded ring).
-/

public section

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization Polynomial
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

variable (R : Type u) [CommRing R]

/-- **The projective line** `ℙ¹_R = Proj R[X₀, X₁]` over a commutative ring `R`: the projective
spectrum of the symmetric algebra of `R²`, whose standard basis vectors are the homogeneous
coordinates. It is a scheme over `Spec R` through `TauCeti.SymmetricAlgebra.projToSpec`, proper
by `TauCeti.SymmetricAlgebra.instIsProperOver`. -/
noncomputable abbrev projectiveLine : Scheme.{u} :=
  Proj (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))

namespace projectiveLine

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

/-- The homogeneous coordinate `Xᵢ` of the projective line: the `i`-th standard basis vector of
`R²`, in degree one of the symmetric algebra. -/
noncomputable def coord (i : Fin 2) : _root_.SymmetricAlgebra R (Fin 2 → R) :=
  _root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i 1)

/-- The homogeneous coordinate `Xᵢ` is the symmetric algebra image of the `i`-th standard basis
vector. -/
theorem coord_eq_ι_basisFun (i : Fin 2) :
    coord R i = _root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.basisFun R (Fin 2) i) := by
  rw [Pi.basisFun_apply, coord]

/-- The homogeneous coordinates have degree one. -/
theorem coord_mem (i : Fin 2) : coord R i ∈ 𝒜 1 :=
  SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _

/-- The monomial `X₀ᵃ X₁ᵇ` is a form of degree `a + b`. -/
theorem coord_pow_mul_coord_pow_mem {a b d : ℕ} (h : a + b = d) :
    coord R 0 ^ a * coord R 1 ^ b ∈ 𝒜 d := by
  simpa [← h] using SetLike.mul_mem_graded (SetLike.pow_mem_graded a (coord_mem R 0))
    (SetLike.pow_mem_graded b (coord_mem R 1))

/-- The power `(X₀X₁)ᵏ` is a form of degree `2k`. -/
theorem coord_mul_coord_pow_mem (k : ℕ) : (coord R 0 * coord R 1) ^ k ∈ 𝒜 (k * 2) := by
  simpa [mul_comm] using SetLike.pow_mem_graded k
    (SetLike.mul_mem_graded (coord_mem R 0) (coord_mem R 1))

/-- Each homogeneous coordinate is a nonzerodivisor, even over a nonreduced base ring. -/
theorem coord_mem_nonZeroDivisors (i : Fin 2) : coord R i ∈ nonZeroDivisors _ := by
  apply mem_nonZeroDivisors_of_injective
    (_root_.SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 2))).injective
  -- Identify the coordinate with the image of its standard basis vector.
  rw [coord, ← Pi.basisFun_apply R (Fin 2) i,
    _root_.SymmetricAlgebra.equivMvPolynomial_ι_apply]
  exact MvPolynomial.isRegular_X.mem_nonZeroDivisors

/-- A linear form is the combination of the two homogeneous coordinates with its coefficients. -/
theorem ι_eq_smul_coord_add_smul_coord (i : Fin 2) (m : Fin 2 → R) :
    _root_.SymmetricAlgebra.ι R (Fin 2 → R) m = m i • coord R i + m i.rev • coord R i.rev := by
  have hm : m = m i • Pi.single i 1 + m i.rev • Pi.single i.rev 1 := by
    ext j
    fin_cases i <;> fin_cases j <;> simp
  conv_lhs => rw [hm]
  simp [coord]

/-- The linear forms are the `R`-combinations of the two homogeneous coordinates. -/
theorem range_ι_eq_span_coord_sup_span_coord :
    LinearMap.range (_root_.SymmetricAlgebra.ι R (Fin 2 → R)) =
      Submodule.span R {coord R 0} ⊔ Submodule.span R {coord R 1} := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨m, rfl⟩
    rw [ι_eq_smul_coord_add_smul_coord R 0 m]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _))) (Submodule.mem_sup_right (Submodule.smul_mem _ _
        (Submodule.mem_span_singleton_self _)))
  all_goals exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (LinearMap.mem_range_self _ _))

/-- **Forms of degree at least `2k - 1` lie in the ideal `(X₀ᵏ, X₁ᵏ)`.** A form of degree `k + l`
with `k ≤ l + 1` is `X₀ᵏ a + X₁ᵏ b` for forms `a` and `b` of degree `l`: each of its monomials
`X₀ᵖ X₁^q`, with `p + q = k + l ≥ 2k - 1`, has `p ≥ k` or `q ≥ k`. -/
theorem exists_eq_coord_pow_mul_add_coord_pow_mul {k l : ℕ} (hkl : k ≤ l + 1)
    {r : _root_.SymmetricAlgebra R (Fin 2 → R)} (hr : r ∈ 𝒜 (k + l)) :
    ∃ a ∈ 𝒜 l, ∃ b ∈ 𝒜 l, r = coord R 0 ^ k * a + coord R 1 ^ k * b := by
  obtain _ | k := k
  · exact ⟨r, by simpa using hr, 0, zero_mem _, by simp⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le_succ hkl)
  have hpow (x : _root_.SymmetricAlgebra R (Fin 2 → R)) (n : ℕ) :
      Submodule.span R {x ^ n} = Submodule.span R {x} ^ n := by
    rw [Submodule.span_pow, Set.singleton_pow]
  -- the degree `k + 1 + (k + m)` part is `V ^ (k + k + 1) * V ^ m` for `V = R X₀ ⊔ R X₁`
  have hle : 𝒜 (k + 1 + (k + m)) ≤
      Submodule.span R {coord R 0 ^ (k + 1)} * 𝒜 (k + m) ⊔
        Submodule.span R {coord R 1 ^ (k + 1)} * 𝒜 (k + m) := by
    simp only [SymmetricAlgebra.homogeneousSubmodule, range_ι_eq_span_coord_sup_span_coord, hpow]
    calc (Submodule.span R {coord R 0} ⊔ Submodule.span R {coord R 1}) ^ (k + 1 + (k + m))
        = (Submodule.span R {coord R 0} ⊔ Submodule.span R {coord R 1}) ^ (k + k + 1) *
            (Submodule.span R {coord R 0} ⊔ Submodule.span R {coord R 1}) ^ m := by
          rw [← pow_add]; congr 1; omega
      _ ≤ _ := by
          grw [Submodule.sup_pow_add_add_one_le]
          simp only [Submodule.sup_mul, mul_assoc, ← pow_add, le_refl]
  obtain ⟨_, ha', _, hb', rfl⟩ := Submodule.mem_sup.mp (hle hr)
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_span_singleton_mul.mp ha'
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_span_singleton_mul.mp hb'
  exact ⟨a, ha, b, hb, rfl⟩

/-- For `k = l + m + 2`, a form of degree `k + l` is `X₀ᵏ a + X₁ᵏ b + (X₀X₁)ˡ⁺¹ c` with `a` and `b`
of degree `l` and `c` of degree `m`: a monomial `X₀ᵅ X₁ᵝ` of degree `k + l` with `α, β < k` has
`α, β ≥ l + 1`. -/
theorem exists_eq_coord_pow_mul_add_coord_pow_mul_add {m k l : ℕ} (hk : k = l + m + 2)
    {r : _root_.SymmetricAlgebra R (Fin 2 → R)} (hr : r ∈ 𝒜 (k + l)) :
    ∃ a ∈ 𝒜 l, ∃ b ∈ 𝒜 l, ∃ c ∈ 𝒜 m,
      r = coord R 0 ^ k * a + coord R 1 ^ k * b + (coord R 0 * coord R 1) ^ (l + 1) * c := by
  let S : Submodule R (_root_.SymmetricAlgebra R (Fin 2 → R)) :=
    (𝒜 l).map (LinearMap.mulLeft R (coord R 0 ^ k)) ⊔
      (𝒜 l).map (LinearMap.mulLeft R (coord R 1 ^ k)) ⊔
      (𝒜 m).map (LinearMap.mulLeft R ((coord R 0 * coord R 1) ^ (l + 1)))
  suffices hS : 𝒜 (k + l) ≤ S by
    obtain ⟨y, hy, z, ⟨c, hc, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (hS hr)
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
    exact ⟨a, ha, b, hb, c, hc, rfl⟩
  -- the forms of degree `k + l` are spanned by the products of `k + l` coordinates
  rw [SymmetricAlgebra.homogeneousSubmodule_eq_span_of_span R _ _ (Pi.basisFun R (Fin 2)).span_eq,
    Submodule.span_le]
  rintro _ ⟨L, hL, rfl⟩
  -- the product is `X₀ᵅ X₁ᵝ`, where `α` and `β` count the factors, so `α + β = k + l`
  have hlen : L.count 0 + L.count 1 = k + l := by
    rw [← hL, ← Multiset.coe_card, ← Multiset.sum_count_eq_card (s := Finset.univ) (by simp),
      Fin.sum_univ_two, Multiset.coe_count, Multiset.coe_count]
  rw [List.map_congr_left fun i _ ↦ (coord_eq_ι_basisFun R i).symm]
  rw [SetLike.mem_coe, Finset.prod_list_map_count,
    Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [List.count_eq_zero_of_not_mem (by simpa using hi), pow_zero],
    Fin.prod_univ_two]
  generalize L.count 0 = α at hlen
  generalize L.count 1 = β at hlen
  by_cases hα : k ≤ α
  · refine Submodule.mem_sup_left (Submodule.mem_sup_left ⟨coord R 0 ^ (α - k) * coord R 1 ^ β,
      coord_pow_mul_coord_pow_mem R (by omega), ?_⟩)
    rw [LinearMap.mulLeft_apply, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hα]
  by_cases hβ : k ≤ β
  · refine Submodule.mem_sup_left (Submodule.mem_sup_right ⟨coord R 0 ^ α * coord R 1 ^ (β - k),
      coord_pow_mul_coord_pow_mem R (by omega), ?_⟩)
    rw [LinearMap.mulLeft_apply, mul_left_comm, ← pow_add, Nat.add_sub_cancel' hβ]
  · refine Submodule.mem_sup_right ⟨coord R 0 ^ (α - (l + 1)) * coord R 1 ^ (β - (l + 1)),
      coord_pow_mul_coord_pow_mem R (by omega), ?_⟩
    obtain ⟨α', rfl⟩ : ∃ α', α = l + 1 + α' := ⟨α - (l + 1), by omega⟩
    obtain ⟨β', rfl⟩ : ∃ β', β = l + 1 + β' := ⟨β - (l + 1), by omega⟩
    rw [LinearMap.mulLeft_apply, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    ring

/-- The polynomial ring `R[Xⱼ : j ≠ i]` in the single variable `X_{i.rev}` is `R[X]`. -/
private noncomputable def mvPolynomialEquiv (i : Fin 2) :
    MvPolynomial {j : Fin 2 // j ≠ i} R ≃ₐ[R] R[X] :=
  -- `i.rev` is the only element of `Fin 2` other than `i`
  letI : Unique {j : Fin 2 // j ≠ i} :=
    ⟨⟨⟨i.rev, by fin_cases i <;> decide⟩⟩, by revert i; decide⟩
  MvPolynomial.uniqueAlgEquiv R _

/-- **Dehomogenization** at `Xᵢ`: the `R`-algebra map `R[X₀, X₁] → R[X]` setting `Xᵢ = 1` and the
other homogeneous coordinate to `X`. It is the dehomogenization
`Module.Basis.symmetricAlgebraDehomogenize` at the standard basis vector `eᵢ`, with its single
variable `X_{i.rev}` renamed `X`. -/
noncomputable def dehomogenize (i : Fin 2) : _root_.SymmetricAlgebra R (Fin 2 → R) →ₐ[R] R[X] :=
  (mvPolynomialEquiv R i).toAlgHom.comp ((Pi.basisFun R (Fin 2)).symmetricAlgebraDehomogenize i)

/-- Dehomogenization at `Xᵢ` sends `Xᵢ` to `1`. -/
@[simp]
theorem dehomogenize_coord_self (i : Fin 2) : dehomogenize R i (coord R i) = 1 := by
  rw [dehomogenize, AlgHom.comp_apply, coord_eq_ι_basisFun,
    Module.Basis.symmetricAlgebraDehomogenize_ι_self, map_one]

/-- Dehomogenization at `Xᵢ` sends the other homogeneous coordinate to `X`. -/
@[simp]
theorem dehomogenize_coord_rev (i : Fin 2) : dehomogenize R i (coord R i.rev) = X := by
  have h := (Pi.basisFun R (Fin 2)).symmetricAlgebraDehomogenize_ι i
    ⟨i.rev, by fin_cases i <;> decide⟩
  rw [dehomogenize, AlgHom.comp_apply, coord_eq_ι_basisFun, h]
  simp [mvPolynomialEquiv]

/-- Dehomogenizing a form of degree `j` gives a polynomial of degree at most `j`. -/
theorem natDegree_dehomogenize_le (i : Fin 2) {j : ℕ} {p : _root_.SymmetricAlgebra R (Fin 2 → R)}
    (hp : p ∈ 𝒜 j) : (dehomogenize R i p).natDegree ≤ j := by
  induction hp using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y _ _ _ hx hy =>
    rw [map_add]
    exact (natDegree_add_le _ _).trans (max_le hx hy)
  | mem_mul x hx _ y _ hy =>
    obtain ⟨v, rfl⟩ := hx
    have hv : (dehomogenize R i (_root_.SymmetricAlgebra.ι R (Fin 2 → R) v)).natDegree ≤ 1 := by
      rw [ι_eq_smul_coord_add_smul_coord R i v, map_add, map_smul, map_smul,
        dehomogenize_coord_self, dehomogenize_coord_rev]
      compute_degree
    rw [map_mul]
    exact natDegree_mul_le.trans (by omega)

/-! ### The standard affine charts -/

/-- **The chart ring of `D₊(Xᵢ)` is a polynomial ring**: dehomogenization identifies the
degree-zero part `R[X₀, X₁]_(Xᵢ)` of the localization away from `Xᵢ` with `R[X]`. This is the
chart isomorphism `Module.Basis.symmetricAlgebraAwayEquiv` at the standard basis vector `eᵢ`, with
its single variable renamed `X`. -/
noncomputable def awayEquivPolynomial (i : Fin 2) : Away 𝒜 (coord R i) ≃ₐ[R] R[X] :=
  ((Away.equivOfEq 𝒜 (coord_eq_ι_basisFun R i)).trans
    ((Pi.basisFun R (Fin 2)).symmetricAlgebraAwayEquiv i)).trans (mvPolynomialEquiv R i)

/-- The chart isomorphism sends `p / Xᵢⁿ` to the dehomogenization of `p`. -/
@[simp]
theorem awayEquivPolynomial_mk (i : Fin 2) {n : ℕ} {a : _root_.SymmetricAlgebra R (Fin 2 → R)}
    (ha : a ∈ 𝒜 (n • 1)) :
    awayEquivPolynomial R i (Away.mk 𝒜 (coord_mem R i) n a ha) = dehomogenize R i a := by
  simp [awayEquivPolynomial, dehomogenize]

/-- **Dehomogenization is injective on forms of a fixed degree**: a form of degree `j` vanishes
once it does after setting `Xᵢ = 1`. -/
theorem dehomogenize_eq_zero_iff (i : Fin 2) {j : ℕ} {p : _root_.SymmetricAlgebra R (Fin 2 → R)}
    (hp : p ∈ 𝒜 j) : dehomogenize R i p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ map_zero _⟩
  -- `p / Xᵢʲ` vanishes in the chart ring, so a power of the nonzerodivisor `Xᵢ` kills `p`
  rw [← awayEquivPolynomial_mk R i (by simpa using hp),
    map_eq_zero_iff _ (awayEquivPolynomial R i).injective] at h
  have h' := congrArg HomogeneousLocalization.val h
  rw [Away.val_mk, val_zero, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at h'
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := h'
  exact (pow_mem (coord_mem_nonZeroDivisors R i) k).2 p (by simpa [mul_comm] using hk)

/-- If `X₀ᵏ X₁ᵏ' c = (X₀X₁)ᵐ⁺¹ (X₁ᵏ' a - X₀ᵏ b)` for a form `c` of degree `m` and a form `b` of
degree `k' - m - 2`, then `c = 0`: after setting `X₀ = 1`, the coefficients of `X^{k' + i}`,
`i ≤ m`, of the right-hand side vanish. -/
theorem eq_zero_of_coord_pow_mul_eq {m k k' j' : ℕ} (hk' : j' + m + 2 = k')
    {a b c : _root_.SymmetricAlgebra R (Fin 2 → R)} (hb : b ∈ 𝒜 j') (hc : c ∈ 𝒜 m)
    (h : coord R 0 ^ k * coord R 1 ^ k' * c =
      (coord R 0 * coord R 1) ^ (m + 1) * (coord R 1 ^ k' * a - coord R 0 ^ k * b)) :
    c = 0 := by
  have h₁ : dehomogenize R 0 (coord R 1) = X := dehomogenize_coord_rev R 0
  have hD := congrArg (dehomogenize R 0) h
  simp only [map_mul, map_pow, map_sub, dehomogenize_coord_self, one_pow, one_mul, h₁] at hD
  refine (dehomogenize_eq_zero_iff R 0 hc).mp (AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ ?_)
  rw [coeff_zero]
  rcases lt_or_ge m i with hi | hi
  · exact coeff_eq_zero_of_natDegree_lt ((natDegree_dehomogenize_le R 0 hc).trans_lt hi)
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff (i + k')) hD
  simp only [coeff_X_pow_mul, mul_sub, ← mul_assoc, ← pow_add, coeff_sub] at hcoeff
  rw [hcoeff, coeff_X_pow_mul', ite_eq_right (by omega), coeff_X_pow_mul', zero_sub, neg_eq_zero]
  split_ifs
  · exact coeff_eq_zero_of_natDegree_lt ((natDegree_dehomogenize_le R 0 hb).trans_lt (by omega))
  · rfl

/-- The inverse of the chart isomorphism sends `X` to the other coordinate over `Xᵢ`. -/
@[simp]
theorem awayEquivPolynomial_symm_X (i : Fin 2) :
    (awayEquivPolynomial R i).symm X =
      Away.mk 𝒜 (coord_mem R i) 1 (coord R i.rev) (by simpa using coord_mem R i.rev) := by
  rw [AlgEquiv.symm_apply_eq, awayEquivPolynomial_mk, dehomogenize_coord_rev]

/-- The open immersion of the standard affine chart `D₊(Xᵢ) = Spec R[X₀, X₁]_(Xᵢ)` into the
projective line. -/
noncomputable abbrev awayι (i : Fin 2) : Spec (.of (Away 𝒜 (coord R i))) ⟶ projectiveLine R :=
  Proj.awayι 𝒜 (coord R i) (coord_mem R i) one_pos

/-- On the chart `D₊(Xᵢ)`, the structure morphism of the projective line is `Spec` of the
inclusion of the constants. -/
@[reassoc (attr := simp)]
theorem awayι_over (i : Fin 2) :
    awayι R i ≫ (projectiveLine R ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R (Away 𝒜 (coord R i)))) := by
  rw [SymmetricAlgebra.over_eq_projToSpec, SymmetricAlgebra.awayι_projToSpec]

/-- The standard affine chart of the projective line, with source literally `Spec R[X]`. -/
noncomputable def polynomialChartι (i : Fin 2) : Spec (.of R[X]) ⟶ projectiveLine R :=
  Spec.map (awayEquivPolynomial R i).toRingEquiv.toCommRingCatIso.hom ≫ awayι R i

/-- The polynomial chart is the chart-ring equivalence followed by the standard open immersion. -/
theorem polynomialChartι_def (i : Fin 2) :
    polynomialChartι R i =
      Spec.map (awayEquivPolynomial R i).toRingEquiv.toCommRingCatIso.hom ≫ awayι R i :=
  (rfl)

instance (i : Fin 2) : IsOpenImmersion (polynomialChartι R i) := by
  unfold polynomialChartι
  infer_instance

/-- Every standard polynomial chart of the projective line is schematically dense. -/
instance (i : Fin 2) : IsSchemeTheoreticallyDominant (polynomialChartι R i) := by
  have : IsSchemeTheoreticallyDominant (awayι R i) :=
    Proj.isSchemeTheoreticallyDominant_awayι 𝒜 (coord_mem R i) one_pos
      (coord_mem_nonZeroDivisors R i)
  rw [polynomialChartι_def]
  infer_instance

/-- Each polynomial chart is a morphism over `Spec R`. -/
@[reassoc (attr := simp)]
theorem polynomialChartι_over (i : Fin 2) :
    polynomialChartι R i ≫ (projectiveLine R ↘ Spec (.of R)) =
      Spec.map (CommRingCat.ofHom (algebraMap R R[X])) := by
  rw [polynomialChartι, Category.assoc, awayι_over, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact (awayEquivPolynomial R i).commutes c

/-- The standard polynomial charts of the projective line are affine morphisms. -/
instance isAffineHom_polynomialChartι (i : Fin 2) : IsAffineHom (polynomialChartι R i) := by
  have : IsAffineHom (polynomialChartι R i ≫ (projectiveLine R ↘ Spec (.of R))) := by
    rw [polynomialChartι_over]
    infer_instance
  exact .of_comp _ (projectiveLine R ↘ Spec (.of R))

/-- The image of the polynomial chart is the standard projective basic open. -/
theorem opensRange_polynomialChartι (i : Fin 2) :
    (polynomialChartι R i).opensRange = Proj.basicOpen 𝒜 (coord R i) := by
  -- Present the composite together with its open-immersion instance before changing its range.
  change (Spec.map (awayEquivPolynomial R i).toRingEquiv.toCommRingCatIso.hom ≫
    awayι R i).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

/-- The two polynomial charts meet where their polynomial coordinate is invertible. -/
theorem polynomialChartι_preimage_basicOpen_rev (i : Fin 2) :
    polynomialChartι R i ⁻¹ᵁ Proj.basicOpen 𝒜 (coord R i.rev) =
      PrimeSpectrum.basicOpen (X : R[X]) := by
  -- The preimage notation projects to the continuous map; this `change` exposes the
  -- composite and its iterated preimage without rewriting the dependent open carriers.
  change Spec.map (awayEquivPolynomial R i).toRingEquiv.toCommRingCatIso.hom ⁻¹ᵁ
    (awayι R i ⁻¹ᵁ Proj.basicOpen 𝒜 (coord R i.rev)) = _
  rw [Proj.awayι_preimage_basicOpen 𝒜 (coord_mem R i) one_pos (coord_mem R i.rev) one_pos,
    SpecMap_preimage_basicOpen]
  congr 1
  simp only [RingEquiv.toCommRingCatIso_hom, CommRingCat.hom_ofHom, RingHom.coe_coe,
    AlgEquiv.coe_toRingEquiv, Away.isLocalizationElem, pow_one,
    awayEquivPolynomial_mk, dehomogenize_coord_rev]

/-- A point of one polynomial chart lies in the other chart exactly off its zero locus. -/
theorem polynomialChartι_mem_range_iff (i : Fin 2) (q : Spec (.of R[X])) :
    polynomialChartι R i q ∈ Set.range (polynomialChartι R i.rev) ↔ X ∉ q.asIdeal := by
  rw [← Scheme.Hom.coe_opensRange, opensRange_polynomialChartι]
  rw [SetLike.mem_coe, ← Scheme.Hom.mem_preimage, polynomialChartι_preimage_basicOpen_rev]
  -- `Spec` has the prime-spectrum carrier, with its native basic-open membership.
  exact PrimeSpectrum.mem_basicOpen X q

/-- The two polynomial chart coordinates are inverse in the degree-zero coordinate ring
of their overlap. -/
theorem coordinateFractions_mul :
    awayMap 𝒜 (coord_mem R 1) rfl ((awayEquivPolynomial R 0).symm X) *
      awayMap 𝒜 (coord_mem R 0) (mul_comm (coord R 0) (coord R 1))
        ((awayEquivPolynomial R 1).symm X) = 1 := by
  simp only [awayEquivPolynomial_symm_X, awayMap_mk]
  ext
  simp only [val_mul, Away.val_mk, val_one, Localization.mk_mul]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

/-- The irrelevant ideal of the projective line lies in the ideal generated by its coordinates. -/
theorem irrelevant_le_span_coord :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Ideal.span (Set.range (coord R)) := by
  have h : _root_.SymmetricAlgebra.ι R (Fin 2 → R) ∘ Pi.basisFun R (Fin 2) = coord R := by
    ext i
    simp only [Function.comp_apply, Pi.basisFun_apply, coord]
  rw [← h]
  exact (SymmetricAlgebra.irrelevant_eq_span_ι (Pi.basisFun R (Fin 2))
    (Pi.basisFun R (Fin 2)).span_eq).le

/-- **The standard charts `D₊(Xᵢ)` cover the projective line.** -/
theorem iSup_basicOpen_coord_eq_top : ⨆ i, Proj.basicOpen 𝒜 (coord R i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top 𝒜 (coord R) (irrelevant_le_span_coord R)

/-- **The two standard charts cover the projective line.** -/
theorem exists_eq_awayι (p : projectiveLine R) : ∃ i q, awayι R i q = p := by
  have hp : p ∈ (⊤ : (projectiveLine R).Opens) := trivial
  rw [← iSup_basicOpen_coord_eq_top R] at hp
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
  rw [← Proj.opensRange_awayι 𝒜 _ (coord_mem R i) one_pos] at hi
  obtain ⟨q, rfl⟩ := hi
  exact ⟨i, q, rfl⟩

/-- The two standard opens of the projective line as an open cover. -/
@[expose]
noncomputable def standardCover : (projectiveLine R).OpenCover :=
  (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜 (coord R) (coord_mem R) (fun _ ↦ one_pos)
    (irrelevant_le_span_coord R)).openCover

/-- The source of a standard chart is the spectrum of its homogeneous localization. -/
@[simp]
theorem standardCover_X (i : Fin 2) :
    (standardCover R).X i = Spec (.of (Away 𝒜 (coord R i))) :=
  (rfl)

/-- The component maps of the standard cover are the standard affine chart immersions. -/
@[simp]
theorem standardCover_f (i : Fin 2) : (standardCover R).f i = awayι R i :=
  (rfl)

/-- The standard open cover in polynomial coordinates. -/
@[expose]
noncomputable def polynomialCover : (projectiveLine R).OpenCover :=
  (standardCover R).copy (Fin 2) (fun _ ↦ Spec (.of R[X])) (polynomialChartι R) (Equiv.refl _)
    (fun i ↦ Scheme.Spec.mapIso (awayEquivPolynomial R i).toRingEquiv.toCommRingCatIso.op)
    (fun i ↦ polynomialChartι_def R i)

/-- Each polynomial chart has the affine line as its source. -/
@[simp]
theorem polynomialCover_X (i : Fin 2) :
    (polynomialCover R).X i = Spec (.of R[X]) :=
  (rfl)

/-- The component maps of the polynomial cover are the polynomial chart immersions. -/
@[simp]
theorem polynomialCover_f (i : Fin 2) : (polynomialCover R).f i = polynomialChartι R i :=
  (rfl)

/-- Maps out of the projective line are determined by their restrictions to its polynomial
charts. -/
theorem hom_ext_polynomialChartι {Y : Scheme.{u}} {f g : projectiveLine R ⟶ Y}
    (h : ∀ i, polynomialChartι R i ≫ f = polynomialChartι R i ≫ g) : f = g :=
  (polynomialCover R).hom_ext _ _ h

/-- Each point of the projective line is represented in a polynomial chart. -/
theorem exists_eq_polynomialChartι (x : projectiveLine R) :
    ∃ (i : Fin 2) (q : Spec (.of R[X])), polynomialChartι R i q = x :=
  (polynomialCover R).exists_eq x

/-- **The standard charts `D₊(X₀)` and `D₊(X₁)` cover the projective line.** -/
theorem basicOpen_coord_sup_eq_top :
    Proj.basicOpen 𝒜 (coord R 0) ⊔ Proj.basicOpen 𝒜 (coord R 1) = ⊤ := by
  refine eq_top_iff.mpr fun p _ ↦ TopologicalSpace.Opens.mem_sup.mpr ?_
  have hp : p ∈ (⊤ : (projectiveLine R).Opens) := trivial
  rwa [← iSup_basicOpen_coord_eq_top R, TopologicalSpace.Opens.mem_iSup, Fin.exists_fin_two] at hp

/-- The overlap `D₊(X₀) ⊓ D₊(X₁)` of the standard charts lies in `D₊((X₀X₁)ᵏ)`. -/
theorem inf_le_basicOpen_coord_mul_coord_pow {k : ℕ} :
    Proj.basicOpen 𝒜 (coord R 0) ⊓ Proj.basicOpen 𝒜 (coord R 1) ≤
      Proj.basicOpen 𝒜 ((coord R 0 * coord R 1) ^ k) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · rw [Proj.basicOpen_pow _ _ _ hk, Proj.basicOpen_mul]

/-- The two polynomial chart ranges cover the projective line. -/
theorem range_polynomialChartι_union_range_polynomialChartι :
    Set.range (polynomialChartι R 0) ∪ Set.range (polynomialChartι R 1) = Set.univ := by
  rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange,
    opensRange_polynomialChartι, opensRange_polynomialChartι,
    ← TopologicalSpace.Opens.coe_sup, basicOpen_coord_sup_eq_top]
  exact TopologicalSpace.Opens.coe_top

/-- The infinity section of the projective line, given by the zero point of the chart
`D₊(X₁)`, with homogeneous coordinates `[0 : 1]`. -/
noncomputable def infinitySection : Spec (.of R) ⟶ projectiveLine R :=
  Spec.map (CommRingCat.ofHom (evalRingHom (0 : R))) ≫ polynomialChartι R 1

/-- The infinity section factors through the zero section of the opposite polynomial chart. -/
theorem infinitySection_def : infinitySection R =
    Spec.map (CommRingCat.ofHom (evalRingHom (0 : R))) ≫ polynomialChartι R 1 :=
  (rfl)

/-- The point at infinity is a section over the base ring. -/
@[simp]
theorem infinitySection_over :
    infinitySection R ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _ := by
  rw [infinitySection_def, Category.assoc, polynomialChartι_over, ← Spec.map_comp]
  rw [← Spec.map_id (.of R)]
  congr 1
  ext c
  simp

instance : IsClosedImmersion (infinitySection R) :=
  (infinitySection R).isClosedImmersion_of_comp_eq_id (infinitySection_over R)

/-- The boundary of the affine-line chart is precisely the infinity section, over any base ring. -/
theorem range_infinitySection :
    Set.range (infinitySection R) = (Set.range (polynomialChartι R 0))ᶜ := by
  have hzero : Set.range (Spec.map (CommRingCat.ofHom (evalRingHom (0 : R)))) =
      {q : Spec (.of R[X]) | X ∈ q.asIdeal} := by
    -- The affine spectrum has the prime-spectrum carrier; identify it explicitly before
    -- applying the ring-theoretic image equation to the scheme map.
    change Set.range (PrimeSpectrum.comap (evalRingHom (0 : R))) =
      {q : PrimeSpectrum R[X] | X ∈ q.asIdeal}
    exact Polynomial.range_comap_evalRingHom_zero R
  ext p
  constructor
  · rintro ⟨q, rfl⟩ hp
    have hq := (Set.ext_iff.mp hzero _).mp ⟨q, rfl⟩
    exact (polynomialChartι_mem_range_iff R 1 _).mp
      (by simpa only [infinitySection_def, Scheme.Hom.comp_apply,
        show (1 : Fin 2).rev = 0 from Fin.rev_last 1] using hp) hq
  · intro hp
    have hc : p ∈ Set.range (polynomialChartι R 0) ∪ Set.range (polynomialChartι R 1) := by
      rw [range_polynomialChartι_union_range_polynomialChartι]
      trivial
    obtain ⟨q, rfl⟩ := hc.resolve_left hp
    have hq : X ∈ q.asIdeal := not_not.mp (fun hn ↦
      hp ((polynomialChartι_mem_range_iff R 1 q).mpr hn))
    obtain ⟨r, hr⟩ := (Set.ext_iff.mp hzero q).mpr hq
    exact ⟨r, by simp only [infinitySection_def, Scheme.Hom.comp_apply, hr]⟩

/-- Every point of the infinity section lies outside the affine-line chart. -/
@[simp↓]
theorem infinitySection_notMem_range_polynomialChartι (x : Spec (.of R)) :
    infinitySection R x ∉ Set.range (polynomialChartι R 0) := by
  exact (Set.ext_iff.mp (range_infinitySection R) _).mp ⟨x, rfl⟩

/-- **The projective line over a nontrivial ring has two distinct points**: a point of the
infinity section lies outside the affine-line chart, which is itself nonempty. -/
instance nontrivial [Nontrivial R] : Nontrivial (projectiveLine R) := by
  obtain ⟨x⟩ : Nonempty (Spec (.of R)) := inferInstanceAs (Nonempty (PrimeSpectrum R))
  obtain ⟨q⟩ : Nonempty (Spec (.of R[X])) := inferInstanceAs (Nonempty (PrimeSpectrum R[X]))
  exact ⟨⟨polynomialChartι R 0 q, infinitySection R x,
    fun h ↦ infinitySection_notMem_range_polynomialChartι R x ⟨q, h⟩⟩⟩

variable (K : Type u) [Field K]

/-- The point `[0 : 1]` at infinity on the projective line over a field. -/
noncomputable def infinity : projectiveLine K := infinitySection K default

/-- Over a field the affine-line chart has exactly one boundary point. -/
theorem compl_range_polynomialChartι :
    (Set.range (polynomialChartι K 0))ᶜ = {infinity K} := by
  rw [← range_infinitySection]
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact congrArg (infinitySection K) (Subsingleton.elim q default)
  · rintro rfl
    exact ⟨default, rfl⟩

/-- The affine-line chart misses the point at infinity. -/
@[simp↓]
theorem infinity_notMem_range_polynomialChartι :
    infinity K ∉ Set.range (polynomialChartι K 0) :=
  infinitySection_notMem_range_polynomialChartι K default

/-- The standard chart `D₊(Xᵢ)` is an affine open of the projective line. -/
theorem isAffineOpen_basicOpen_coord (i : Fin 2) :
    IsAffineOpen (Proj.basicOpen 𝒜 (coord R i)) :=
  Proj.isAffineOpen_basicOpen 𝒜 _ (coord_mem R i) one_pos

/-- **The projective line over a domain is integral**: `R[X₀, X₁]` is a domain with a nonzero form
of positive degree. -/
instance isIntegral [IsDomain R] : IsIntegral (projectiveLine R) :=
  SymmetricAlgebra.instIsIntegralProj R (Fin 2 → R)

/-- **The local rings of the projective line over a regular ring are regular**: each is a local
ring of a chart `Spec R[X]`, and `R[X]` is a regular ring. -/
instance isRegularLocalRing_stalk [IsRegularRing R] (p : projectiveLine R) :
    IsRegularLocalRing ((projectiveLine R).presheaf.stalk p) := by
  obtain ⟨i, q, rfl⟩ := exists_eq_awayι R p
  have : IsRegularRing (Away 𝒜 (coord R i)) :=
    .of_ringEquiv (awayEquivPolynomial R i).symm.toRingEquiv
  exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion _ q).mpr inferInstance

/-! ### Functions on the charts -/

instance [Nontrivial R] (i : Fin 2) : Nonempty (Spec (.of (Away 𝒜 (coord R i)))) :=
  haveI : Nontrivial (Away 𝒜 (coord R i)) := (awayEquivPolynomial R i).toEquiv.nontrivial
  inferInstanceAs (Nonempty (PrimeSpectrum _))

instance [Nontrivial R] (i : Fin 2) : Nonempty (awayι R i ''ᵁ ⊤) := by
  obtain ⟨p⟩ : Nonempty (Spec (.of (Away 𝒜 (coord R i)))) := inferInstance
  exact ⟨⟨awayι R i p, p, trivial, rfl⟩⟩

/-- The chart `D₊(Xᵢ)` is an affine open subscheme of the projective line. -/
theorem isAffineOpen_image_awayι_top (i : Fin 2) : IsAffineOpen (awayι R i ''ᵁ ⊤) := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  exact isAffineOpen_opensRange _

/-- **The functions on the chart `D₊(Xᵢ)` are the polynomials in `X`**, the other coordinate over
`Xᵢ`: restrict along the chart and dehomogenize. -/
noncomputable def chartSectionsEquiv (i : Fin 2) : Γ(projectiveLine R, awayι R i ''ᵁ ⊤) ≃+* R[X] :=
  ((awayι R i).appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.trans
    (awayEquivPolynomial R i).toRingEquiv

/-- `chartSectionsEquiv` restricts a function on the chart `D₊(Xᵢ)` along the chart and
dehomogenizes it. -/
theorem chartSectionsEquiv_apply (i : Fin 2) (a : Γ(projectiveLine R, awayι R i ''ᵁ ⊤)) :
    chartSectionsEquiv R i a =
      awayEquivPolynomial R i ((Scheme.ΓSpecIso _).hom (((awayι R i).appIso ⊤).hom a)) :=
  (rfl)

/-- The inverse of `chartSectionsEquiv` rehomogenizes a polynomial and extends it from the chart
to the functions on `D₊(Xᵢ)`. -/
theorem chartSectionsEquiv_symm_apply (i : Fin 2) (p : R[X]) :
    (chartSectionsEquiv R i).symm p =
      ((awayι R i).appIso ⊤).inv ((Scheme.ΓSpecIso _).inv ((awayEquivPolynomial R i).symm p)) := by
  apply (chartSectionsEquiv R i).injective
  rw [RingEquiv.apply_symm_apply, chartSectionsEquiv_apply, Iso.inv_hom_id_apply,
    Iso.inv_hom_id_apply, AlgEquiv.apply_symm_apply]

/-- The function `X` on the chart `D₊(Xᵢ)` restricts along the chart to the other coordinate over
`Xᵢ`. -/
theorem chartSectionsEquiv_symm_X (i : Fin 2) :
    (Scheme.ΓSpecIso _).hom (((awayι R i).appIso ⊤).hom ((chartSectionsEquiv R i).symm X)) =
      Away.mk 𝒜 (coord_mem R i) 1 (coord R i.rev) (by simpa using coord_mem R i.rev) := by
  rw [← awayEquivPolynomial_symm_X, AlgEquiv.eq_symm_apply, ← chartSectionsEquiv_apply,
    RingEquiv.apply_symm_apply]

/-- On the chart `D₊(Xᵢ)`, the functions on `Spec R` pulled back along the structure morphism are
the constant polynomials. -/
@[simp]
theorem chartSectionsEquiv_appLE (i : Fin 2) (a : Γ(Spec (.of R), ⊤)) :
    chartSectionsEquiv R i ((projectiveLine R ↘ Spec (.of R)).appLE ⊤ _ le_top a) =
      C ((Scheme.ΓSpecIso (.of R)).hom a) := by
  rw [chartSectionsEquiv_apply, Scheme.ΓSpecIso_appIso_hom_appLE _ _ _ (awayι_over R i)]
  simp

/-- Identifying the functions on the chart `D₊(Xᵢ)` with `R[X]`, the canonical morphism from the
spectrum of that affine chart is the polynomial chart inclusion `𝔸¹_R ⟶ ℙ¹_R`. -/
theorem SpecMap_chartSectionsEquiv_fromSpec (i : Fin 2) :
    Spec.map (CommRingCat.ofHom (chartSectionsEquiv R i).toRingHom) ≫
        (isAffineOpen_image_awayι_top R i).fromSpec =
      polynomialChartι R i := by
  have he : CommRingCat.ofHom (chartSectionsEquiv R i).toRingHom =
      (awayι R i).appLE _ ⊤ (Scheme.Hom.preimage_image_eq _ _).ge ≫
        (Scheme.ΓSpecIso _).hom ≫
        CommRingCat.ofHom (awayEquivPolynomial R i).toRingHom :=
    CommRingCat.hom_ext <| RingHom.ext fun a ↦ by
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, chartSectionsEquiv_apply,
        Scheme.Hom.appIso_hom']
  rw [he, Spec.map_comp_assoc, Spec.map_comp_assoc, ← Scheme.isoSpec_Spec_hom,
    Scheme.isoSpec_hom, Scheme.Hom.toSpecΓ_SpecMap_appLE_fromSpec]
  exact (polynomialChartι_def R i).symm

/-- The chart `D₊(Xᵢ)`, as the image of `awayι`, is the basic open set of `Xᵢ`. -/
theorem image_awayι_top (i : Fin 2) : awayι R i ''ᵁ ⊤ = Proj.basicOpen 𝒜 (coord R i) := by
  rw [Scheme.Hom.image_top_eq_opensRange, Proj.opensRange_awayι]

/-- Each standard affine chart of the projective line over a nontrivial ring is nonempty. -/
instance nonempty_basicOpen_coord [Nontrivial R] (i : Fin 2) :
    Nonempty (Proj.basicOpen 𝒜 (coord R i)) := by
  rw [← image_awayι_top]
  infer_instance

/-- Over a nontrivial ring, the two standard charts of the projective line intersect. -/
instance nonempty_basicOpen_coord_overlap [Nontrivial R] :
    Nonempty ((Proj.basicOpen 𝒜 (coord R 0) ⊓ Proj.basicOpen 𝒜 (coord R 1)) :
      (projectiveLine R).Opens) := by
  obtain ⟨p⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr (show Nontrivial R from inferInstance)
  -- Evaluation of the affine coordinate at one gives a point in both charts.
  let q : PrimeSpectrum R[X] := PrimeSpectrum.comap (evalRingHom (1 : R)) p
  have hq : X ∉ q.asIdeal := by
    simp only [q, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    simpa using p.isPrime.one_notMem
  have h₀ : polynomialChartι R 0 q ∈ Set.range (polynomialChartι R 0) := ⟨q, rfl⟩
  have h₁ : polynomialChartι R 0 q ∈ Set.range (polynomialChartι R 1) :=
    (polynomialChartι_mem_range_iff R 0 q).mpr hq
  rw [← Scheme.Hom.coe_opensRange, opensRange_polynomialChartι] at h₀ h₁
  exact ⟨⟨_, h₀, h₁⟩⟩

/-- The affine coordinate of the chart `D₊(Xᵢ)`: `X₁ / X₀` on `D₊(X₀)` and `X₀ / X₁` on `D₊(X₁)`. -/
noncomputable def affineCoordinate (i : Fin 2) :
    Γ(projectiveLine R, Proj.basicOpen 𝒜 (coord R i)) :=
  Proj.awayToSection 𝒜 (coord R i) ((awayEquivPolynomial R i).symm X)

/-- The affine coordinate is the section represented by the other homogeneous coordinate
in the degree-zero chart localization. -/
theorem affineCoordinate_def (i : Fin 2) : affineCoordinate R i =
    Proj.awayToSection 𝒜 (coord R i) ((awayEquivPolynomial R i).symm X) :=
  (rfl)

/-- On any subopen of a standard chart, the affine coordinate has value `Xᵢʳᵉᵛ/Xᵢ`
in each homogeneous localization. -/
theorem val_res_affineCoordinate (i : Fin 2) (V : (projectiveLine R).Opens)
    (hi : V ≤ Proj.basicOpen 𝒜 (coord R i)) (x : V) :
    (((projectiveLine R).presheaf.map (homOfLE hi).op (affineCoordinate R i)).val x).val =
      Localization.mk (coord R i.rev) ⟨coord R i, hi x.property⟩ := by
  rw [affineCoordinate, awayEquivPolynomial_symm_X]
  erw [Proj.val_awayToSection_mk_apply]
  simp only [pow_one]

/-- The affine coordinate of the chart `D₊(Xᵢ)` is invertible exactly on the overlap. -/
theorem basicOpen_affineCoordinate (i : Fin 2) :
    (projectiveLine R).basicOpen (affineCoordinate R i) =
      Proj.basicOpen 𝒜 (coord R 0 * coord R 1) := by
  rw [affineCoordinate, awayEquivPolynomial_symm_X, Proj.basicOpen_awayToSection_mk]
  fin_cases i
  · rfl
  · exact (Proj.basicOpen_mul _ _ _).trans
      ((inf_comm _ _).trans (Proj.basicOpen_mul _ _ _).symm)

/-- The affine coordinates multiply to one after restriction to any common subopen. -/
theorem affineCoordinate_res_mul (V : (projectiveLine R).Opens)
    (h₀ : V ≤ Proj.basicOpen 𝒜 (coord R 0))
    (h₁ : V ≤ Proj.basicOpen 𝒜 (coord R 1)) :
    (projectiveLine R).presheaf.map (homOfLE h₀).op (affineCoordinate R 0) *
      (projectiveLine R).presheaf.map (homOfLE h₁).op (affineCoordinate R 1) = 1 := by
  let W := Proj.basicOpen 𝒜 (coord R 0 * coord R 1)
  have hW₀ : W ≤ Proj.basicOpen 𝒜 (coord R 0) :=
    (Proj.basicOpen_mul _ _ _).trans_le inf_le_left
  have hW₁ : W ≤ Proj.basicOpen 𝒜 (coord R 1) :=
    (Proj.basicOpen_mul _ _ _).trans_le inf_le_right
  have hW : (projectiveLine R).presheaf.map (homOfLE hW₀).op (affineCoordinate R 0) *
      (projectiveLine R).presheaf.map (homOfLE hW₁).op (affineCoordinate R 1) = 1 := by
    have he₀ := congr($(Proj.awayMap_awayToSection 𝒜 (coord_mem R 1)
      (rfl : coord R 0 * coord R 1 = _)) ((awayEquivPolynomial R 0).symm X)).symm
    have he₁ := congr($(Proj.awayMap_awayToSection 𝒜 (coord_mem R 0)
      (mul_comm (coord R 0) (coord R 1))) ((awayEquivPolynomial R 1).symm X)).symm
    exact (congrArg₂ (· * ·) he₀ he₁).trans
      ((map_mul (Proj.awayToSection 𝒜 (coord R 0 * coord R 1)).hom _ _).symm.trans
        ((congrArg (Proj.awayToSection 𝒜 (coord R 0 * coord R 1))
          (coordinateFractions_mul R)).trans (map_one
            (Proj.awayToSection 𝒜 (coord R 0 * coord R 1)).hom)))
  have hVW : V ≤ W := (le_inf h₀ h₁).trans (Proj.basicOpen_mul _ _ _).ge
  have h := congrArg ((projectiveLine R).presheaf.map (homOfLE hVW).op) hW
  rw [map_mul, map_one, ← Functor.map_comp_apply, ← Functor.map_comp_apply] at h
  exact h

/-- `chartSectionsEquiv` sends the function `Proj.awayToSection a` on `D₊(Xᵢ)` to the
dehomogenization of the fraction `a`. -/
theorem chartSectionsEquiv_awayToSection (i : Fin 2) (a : Away 𝒜 (coord R i)) :
    chartSectionsEquiv R i ((projectiveLine R).presheaf.map (eqToHom (image_awayι_top R i)).op
      (Proj.awayToSection 𝒜 (coord R i) a)) = awayEquivPolynomial R i a := by
  suffices h : ∀ e, Proj.awayToSection 𝒜 (coord R i) ≫
      (awayι R i).appLE (Proj.basicOpen 𝒜 (coord R i)) ⊤ e = (Scheme.ΓSpecIso _).inv by
    rw [chartSectionsEquiv_apply, Scheme.Hom.appIso_hom',
      ← CommRingCat.comp_apply ((projectiveLine R).presheaf.map _), Scheme.Hom.map_appLE',
      ← CommRingCat.comp_apply (Proj.awayToSection 𝒜 _), h, Iso.inv_hom_id_apply]
    rw [← image_awayι_top]
    exact (Scheme.Hom.preimage_image_eq _ _).ge
  exact fun _ ↦ Proj.awayToSection_comp_awayι_appLE (coord_mem R i) one_pos

/-- Transporting the standard affine coordinate to the image of the chart gives the
preimage of the polynomial variable under the chart equivalence. -/
theorem chartSectionsEquiv_symm_X_eq_affineCoordinate (i : Fin 2) :
    (chartSectionsEquiv R i).symm X =
      (projectiveLine R).presheaf.map (eqToHom (image_awayι_top R i)).op
        (affineCoordinate R i) := by
  apply (chartSectionsEquiv R i).injective
  rw [RingEquiv.apply_symm_apply, affineCoordinate_def, chartSectionsEquiv_awayToSection,
    AlgEquiv.apply_symm_apply]

/-- The polynomial chart immersion takes its entire source into the standard chart. -/
lemma top_le_polynomialChartι_preimage_basicOpen_coord (i : Fin 2) :
    ⊤ ≤ (polynomialChartι R i) ⁻¹ᵁ (Proj.basicOpen 𝒜 (coord R i)) := by
  rw [← opensRange_polynomialChartι, Scheme.Hom.preimage_opensRange]

/-- Pullback of the affine coordinate to the polynomial chart is the polynomial variable. -/
lemma polynomialChartι_appLE_affineCoordinate (i : Fin 2) :
    (Scheme.ΓSpecIso _).hom
      ((polynomialChartι R i).appLE (Proj.basicOpen 𝒜 (coord R i)) ⊤
        (top_le_polynomialChartι_preimage_basicOpen_coord R i) (affineCoordinate R i)) =
      Polynomial.X := by
  let e := awayEquivPolynomial R i
  let φ := e.toRingEquiv.toCommRingCatIso.hom
  have htop : ⊤ ≤ (Spec.map φ ≫ awayι R i) ⁻¹ᵁ Proj.basicOpen 𝒜 (coord R i) := by
    rw [← polynomialChartι_def R i]
    exact top_le_polynomialChartι_preimage_basicOpen_coord R i
  have h := Proj.comp_awayι_appLE_awayToSection (coord_mem R i) one_pos
    (Spec.map φ) htop (e.symm Polynomial.X)
  calc
    _ = (Scheme.ΓSpecIso _).hom
        (((Scheme.ΓSpecIso _).inv ≫ (Spec.map φ).appTop) (e.symm Polynomial.X)) := by
      simp only [polynomialChartι_def, affineCoordinate_def]
      exact congrArg (Scheme.ΓSpecIso _).hom h
    _ = _ := by
      rw [← CommRingCat.comp_apply, Category.assoc, Scheme.ΓSpecIso_naturality,
        Iso.inv_hom_id_assoc]
      exact e.apply_symm_apply _

/-- On the chart `D₊(Xᵢ)`, the functions on `Spec R` pulled back along the structure morphism are
the fractions `c / 1` of the constants. -/
theorem awayToSection_algebraMap (i : Fin 2) (c : R) :
    Proj.awayToSection 𝒜 (coord R i) (algebraMap R _ c) =
      (projectiveLine R ↘ Spec (.of R)).appLE ⊤ _ le_top ((Scheme.ΓSpecIso (.of R)).inv c) := by
  -- the structure morphism is `toSpecCoeff`, rewritten by `simp` under the inclusion proof
  simp only [Proj.over_eq_toSpecCoeff_homogeneousSubmodule]
  exact (Proj.toSpecCoeff_appLE_basicOpen 𝒜 (coord_mem R i) one_pos c).symm

/-- On every open of the projective line, the restriction of the constant global function `r`
takes the value `r` in every localization. -/
theorem val_map_baseRingToGlobalSections (r : R) (U : (projectiveLine R).Opens) (x : U) :
    ((((projectiveLine R).presheaf.map U.leTop.op
      (Scheme.Modules.baseRingToGlobalSections R (projectiveLine R) r)).val x).val) =
        algebraMap R _ r := by
  obtain ⟨i, hi⟩ : ∃ i, x.val ∈ Proj.basicOpen 𝒜 (coord R i) := by
    have hx : x.val ∈ (⊤ : (projectiveLine R).Opens) := trivial
    rwa [← iSup_basicOpen_coord_eq_top R, TopologicalSpace.Opens.mem_iSup] at hx
  -- on the chart `D₊(Xᵢ)` containing `x`, the constant `r` is the fraction `r / 1`
  have hres : (projectiveLine R).presheaf.map (homOfLE le_top).op
      (Scheme.Modules.baseRingToGlobalSections R (projectiveLine R) r) =
        Proj.awayToSection 𝒜 (coord R i) (algebraMap R _ r) := by
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    exact (awayToSection_algebraMap R i r).symm
  -- restricting a section keeps its values, which is `Proj.res_apply`, true by `rfl`
  have hx : ((((projectiveLine R).presheaf.map U.leTop.op
      (Scheme.Modules.baseRingToGlobalSections R (projectiveLine R) r)).val x).val) =
        ((((projectiveLine R).presheaf.map (homOfLE le_top).op
          (Scheme.Modules.baseRingToGlobalSections R (projectiveLine R) r)).val ⟨x.val, hi⟩).val) :=
    rfl
  refine hx.trans ((congrArg (fun s : Γ(projectiveLine R, Proj.basicOpen 𝒜 (coord R i)) ↦
    (s.val ⟨x.val, hi⟩).val) hres).trans ?_)
  refine (ProjectiveSpectrum.Proj.awayToSection_apply 𝒜 (coord R i)
    ((algebraMap R (HomogeneousLocalization.Away 𝒜 (coord R i))) r) ⟨x.val, hi⟩).trans ?_
  have hR (L : Type u) [CommRing L] [Algebra (_root_.SymmetricAlgebra R (Fin 2 → R)) L]
      [Algebra R L] [IsScalarTower R (_root_.SymmetricAlgebra R (Fin 2 → R)) L] :
      algebraMap R L r = algebraMap _ L (algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R)) r) :=
    IsScalarTower.algebraMap_apply _ _ _ r
  rw [HomogeneousLocalization.val_algebraMap, hR, hR]
  exact IsLocalization.map_eq _ _

/-! ### Base change -/

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S]

/-- The projection `ℙ¹_S ⟶ ℙ¹_R` for an `R`-algebra `S`: the coordinates `S²` of `ℙ¹_S` are
identified with `S ⊗[R] R²`, and `Proj (Sym_S (S ⊗[R] R²))` maps to `Proj (Sym_R R²)` by extension
of scalars. -/
noncomputable def baseChangeProjection : projectiveLine S ⟶ projectiveLine R :=
  Proj.symmetricAlgebraPiBaseChangeMap R S (Fin 2) (Fin 2) (Equiv.refl _)

/-- The base-change projection is the composite of the coordinate comparison and the graded
coefficient-extension projection. -/
theorem baseChangeProjection_def :
    baseChangeProjection R S =
      (Proj.symmetricAlgebraMapIso S (TensorProduct.piScalarRight R S S (Fin 2))).hom ≫
        (Proj.symmetricAlgebraScalarTensorIso R S (Fin 2 → R)).hom ≫
          Proj.baseChangeProjection 𝒜 S :=
  Proj.symmetricAlgebraPiBaseChangeMap_refl R S (Fin 2)

/-- **Base change of the projective line**: for an `R`-algebra `S`, the square formed by the
projection `ℙ¹_S ⟶ ℙ¹_R`, the structure morphisms, and `Spec S ⟶ Spec R` is a pullback, that is,
`ℙ¹_S = ℙ¹_R ×_{Spec R} Spec S`. -/
theorem isPullback_baseChangeProjection :
    IsPullback (baseChangeProjection R S) (projectiveLine S ↘ Spec (.of S))
      (projectiveLine R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [SymmetricAlgebra.over_eq_projToSpec, SymmetricAlgebra.over_eq_projToSpec]
  exact Proj.isPullback_symmetricAlgebraPiBaseChangeMap R S (Fin 2) (Fin 2) (Equiv.refl _)

end BaseChange

/-- A morphism of affine spectra induces the projective-line base-change square for its
associated algebra structure. -/
theorem isPullback_baseChangeProjection_of_spec {S : Type u} [CommRing S]
    (φ : Spec (.of S) ⟶ Spec (.of R)) :
    IsPullback (projectiveLine S ↘ Spec (.of S))
      (@baseChangeProjection R _ S _ (Spec.preimage φ).hom.toAlgebra)
      φ (projectiveLine R ↘ Spec (.of R)) := by
  let : Algebra R S := (Spec.preimage φ).hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap R S)) = φ := Spec.map_preimage φ
  have h : IsPullback (projectiveLine S ↘ Spec (.of S)) (baseChangeProjection R S)
      φ (projectiveLine R ↘ Spec (.of R)) :=
    hφ ▸ (isPullback_baseChangeProjection R S).flip
  exact h

/-! ### The function field -/

variable [IsDomain R]

/-- The constant polynomial `C a` on either chart has generic germ equal to the image of
`a` in the function field of the projective line over a domain. -/
@[simp] theorem germToFunctionField_chartSectionsEquiv_symm_C (i : Fin 2) (a : R) :
    (projectiveLine R).germToFunctionField (awayι R i ''ᵁ ⊤)
        ((chartSectionsEquiv R i).symm (C a)) =
      algebraMap R (projectiveLine R).functionField a := by
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_eq_comp_appLE R _ (awayι R i ''ᵁ ⊤), RingHom.comp_apply]
  congr 1
  rw [RingEquiv.symm_apply_eq, CommRingCat.comp_apply, chartSectionsEquiv_appLE,
    Iso.inv_hom_id_apply]

/-- **The function field of the projective line over a domain `R` is `R(X)`**, as an `R`-algebra:
it is the fraction field of the ring `R[X]` of functions on the chart `D₊(X₀)`, the function
`X₁ / X₀` on that chart going to `X` (`functionFieldEquiv_germToFunctionField`). -/
noncomputable def functionFieldEquiv : (projectiveLine R).functionField ≃ₐ[R] RatFunc R :=
  haveI := functionField_isFractionRing_of_isAffineOpen _ _ (isAffineOpen_image_awayι_top R 0)
  AlgEquiv.ofCommutes (e := IsFractionRing.ringEquivOfRingEquiv (chartSectionsEquiv R 0))
    fun c ↦ by
      rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
        Scheme.baseRingToFunctionField_eq_comp_appLE R _ (awayι R 0 ''ᵁ ⊤), RingHom.comp_apply]
      -- `germToFunctionField` is by definition the algebra map of `Γ(X, U)` to `R(X)`.
      refine (IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _).trans ?_
      rw [CommRingCat.comp_apply, chartSectionsEquiv_appLE, Iso.inv_hom_id_apply,
        ← Polynomial.algebraMap_eq]
      exact (IsScalarTower.algebraMap_apply R _ (RatFunc R) c).symm

/-- On the chart `D₊(X₀)`, the identification of the function field of the projective line with
`R(X)` is `chartSectionsEquiv`, that is, dehomogenization at `X₀`. -/
@[simp]
theorem functionFieldEquiv_germToFunctionField (a : Γ(projectiveLine R, awayι R 0 ''ᵁ ⊤)) :
    functionFieldEquiv R ((projectiveLine R).germToFunctionField _ a) =
      algebraMap R[X] (RatFunc R) (chartSectionsEquiv R 0 a) := by
  have := functionField_isFractionRing_of_isAffineOpen _ _ (isAffineOpen_image_awayι_top R 0)
  -- `germToFunctionField` is by definition the algebra map of `Γ(X, U)` to `R(X)`.
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a

/-- The identification of the function field of the projective line with `R(X)` sends the
function `X₁ / X₀`, the function on the chart `D₊(X₀)` restricting to `X₁ / X₀`
(`chartSectionsEquiv_symm_X`), to `X`. -/
@[simp ←]
theorem functionFieldEquiv_symm_X :
    (functionFieldEquiv R).symm RatFunc.X =
      (projectiveLine R).germToFunctionField _ ((chartSectionsEquiv R 0).symm X) := by
  rw [AlgEquiv.symm_apply_eq, functionFieldEquiv_germToFunctionField, RingEquiv.apply_symm_apply,
    RatFunc.algebraMap_X]

/-- The rational function `X₁ / X₀` of the projective line, the preimage of `X` in its function
field. -/
noncomputable def coordinateFunction : (projectiveLine R).functionField :=
  (functionFieldEquiv R).symm RatFunc.X

/-- The identification with rational functions sends the affine coordinate to `RatFunc.X`. -/
@[simp]
theorem functionFieldEquiv_coordinateFunction :
    functionFieldEquiv R (coordinateFunction R) = RatFunc.X :=
  (functionFieldEquiv R).apply_symm_apply RatFunc.X

/-- The inverse function-field equivalence takes `RatFunc.X` to the rational coordinate. -/
@[simp]
theorem functionFieldEquiv_symm_X_eq_coordinateFunction :
    (functionFieldEquiv R).symm RatFunc.X = coordinateFunction R := (rfl)

/-- A base-ring algebra homomorphism from the projective-line function field over a domain is
determined by the image of the rational coordinate. -/
@[ext]
theorem algHom_ext {L : Type*} [Semiring L] [Algebra R L]
    {σ τ : (projectiveLine R).functionField →ₐ[R] L}
    (h : σ (coordinateFunction R) = τ (coordinateFunction R)) : σ = τ := by
  apply (AlgHom.cancel_right (f := (functionFieldEquiv R).symm.toAlgHom)
    (functionFieldEquiv R).symm.surjective).mp
  apply TauCeti.RatFunc.algHom_ext
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
    functionFieldEquiv_symm_X_eq_coordinateFunction] using h

/-- A dominant `R`-morphism from an integral scheme to `ℙ¹_R` is determined by its pullback of
the rational coordinate `X₁ / X₀`. -/
theorem hom_ext_of_functionFieldMap_coordinateFunction {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsIntegral X] {f g : X ⟶ projectiveLine R} [f.IsOver (Spec (.of R))]
    [g.IsOver (Spec (.of R))] [IsDominant f] [IsDominant g]
    (h : f.functionFieldMap (coordinateFunction R) = g.functionFieldMap (coordinateFunction R)) :
    f = g := by
  have hmaps : f.functionFieldAlgHom R = g.functionFieldAlgHom R := algHom_ext R (by simpa using h)
  refine Scheme.Hom.ext_of_functionFieldMap_eq (Spec (.of R)) (CommRingCat.hom_ext ?_)
  exact RingHom.ext fun a ↦ by simpa using DFunLike.congr_fun hmaps a

local notation "U(" i ")" =>
  (Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R i) :
    Scheme.Opens (projectiveLine R))

/-- The function `X` of the chart ring `R[X]` of `D₊(Xᵢ)`, carried to the functions on the chart
by `chartSectionsEquiv`, and the affine coordinate of that chart have the same germ in the
function field. -/
theorem germToFunctionField_chartSectionsEquiv_symm_X (i : Fin 2) :
    (projectiveLine R).germToFunctionField (awayι R i ''ᵁ ⊤) ((chartSectionsEquiv R i).symm X) =
      (projectiveLine R).germToFunctionField U(i) (affineCoordinate R i) := by
  rw [chartSectionsEquiv_symm_X_eq_affineCoordinate]
  exact TopCat.Presheaf.germ_res_apply (projectiveLine R).presheaf
    (eqToHom (image_awayι_top R i)) _ _ _

/-- The coordinate on `D₊(X₀)` has generic germ `X₁ / X₀`. -/
@[simp]
theorem germToFunctionField_affineCoordinate_zero :
    (projectiveLine R).germToFunctionField U(0) (affineCoordinate R 0) = coordinateFunction R := by
  rw [← functionFieldEquiv_symm_X_eq_coordinateFunction, functionFieldEquiv_symm_X,
    germToFunctionField_chartSectionsEquiv_symm_X]

/-- The coordinate on `D₊(X₁)` has generic germ `X₀ / X₁`. -/
@[simp]
theorem germToFunctionField_affineCoordinate_one :
    (projectiveLine R).germToFunctionField U(1) (affineCoordinate R 1) =
      (coordinateFunction R)⁻¹ := by
  have h := congrArg ((projectiveLine R).germToFunctionField (U(0) ⊓ U(1)))
    (affineCoordinate_res_mul R (U(0) ⊓ U(1)) inf_le_left inf_le_right)
  rw [map_mul, map_one, TopCat.Presheaf.germ_res_apply,
    TopCat.Presheaf.germ_res_apply, germToFunctionField_affineCoordinate_zero] at h
  exact eq_inv_of_mul_eq_one_right h

/-- The generic germ of the polynomial variable on the second chart is the reciprocal coordinate. -/
@[simp]
theorem germToFunctionField_chartSectionsEquiv_one_symm_X :
    (projectiveLine R).germToFunctionField (awayι R 1 ''ᵁ ⊤)
      ((chartSectionsEquiv R 1).symm X) = (coordinateFunction R)⁻¹ := by
  rw [chartSectionsEquiv_symm_X_eq_affineCoordinate, ← germToFunctionField_affineCoordinate_one]
  exact TopCat.Presheaf.germ_res_apply (projectiveLine R).presheaf
    (eqToHom (image_awayι_top R 1)) _ _ _

end projectiveLine

end TauCeti.AlgebraicGeometry

/-! ## Coefficient extension

The graded coefficient map induces the base-change projection, and the affine chart
isomorphisms arise by lifting dehomogenization. The projective line is geometrically integral.
-/

open CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry Polynomial

section Coefficients

variable (R S : Type u) [CommSemiring R] [CommSemiring S] [Algebra R S]

local notation "𝒜" => homogeneousSubmodule R (Fin 2 → R)
local notation "ℬ" => homogeneousSubmodule S (Fin 2 → S)

/-- The graded coefficient-extension map between the symmetric algebras of the standard rank-two
modules. -/
noncomputable def coefficientMap : 𝒜 →+*ᵍ ℬ :=
  (_root_.SymmetricAlgebra.gradedMap S
    (TensorProduct.piScalarRight R S S (Fin 2)).toLinearMap).comp
      (scalarTensorGradedAlgHom.toGradedRingHom.comp
        (TauCeti.GradedAlgebra.baseChangeMap S 𝒜))

/-- The coefficient-extension map satisfies the irrelevant-ideal condition for a projective map. -/
lemma coefficientMap_irrelevant :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map
      (coefficientMap R S) := by
  apply HomogeneousIdeal.irrelevant_le_map_comp
    (HomogeneousIdeal.irrelevant_le_map_comp
      (HomogeneousIdeal.irrelevant_le_map_baseChangeMap S 𝒜)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        scalarTensorGradedAlgHom_rightInverse.surjective))
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ ?_)
  convert (_root_.SymmetricAlgebra.map_surjective_iff S
      (TensorProduct.piScalarRight R S S (Fin 2)).toLinearMap).mpr
      (TensorProduct.piScalarRight R S S (Fin 2)).surjective using 1
  ext x
  exact _root_.SymmetricAlgebra.gradedMap_apply S _ x

/-- Coefficient extension acts coefficientwise on each linear generator. -/
@[simp]
lemma coefficientMap_ι (m : Fin 2 → R) :
    coefficientMap R S (_root_.SymmetricAlgebra.ι R (Fin 2 → R) m) =
      _root_.SymmetricAlgebra.ι S (Fin 2 → S) (fun i ↦ algebraMap R S (m i)) := by
  simp only [coefficientMap, GradedRingHom.comp_apply,
    _root_.SymmetricAlgebra.gradedMap_apply, TauCeti.GradedAlgebra.baseChangeMap_apply]
  -- The graded coefficient map has been applied; the evaluation lemmas below use the
  -- underlying symmetric-algebra map rather than its graded wrapper.
  change _root_.SymmetricAlgebra.map S
    (TensorProduct.piScalarRight R S S (Fin 2)).toLinearMap
    (scalarTensorGradedAlgHom (1 ⊗ₜ[R] _root_.SymmetricAlgebra.ι R (Fin 2 → R) m)) = _
  rw [TensorProduct.scalarTensorGradedAlgHom_apply,
    _root_.SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι,
    _root_.SymmetricAlgebra.map_apply_ι]
  congr 1
  ext i
  simp [TensorProduct.piScalarRightHom_tmul, Algebra.smul_def]

/-- Coefficient extension sends scalar constants through the base algebra map. -/
@[simp]
lemma coefficientMap_algebraMap (r : R) :
    coefficientMap R S (algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R)) r) =
      algebraMap S (_root_.SymmetricAlgebra S (Fin 2 → S)) (algebraMap R S r) := by
  simp only [coefficientMap, GradedRingHom.comp_apply,
    _root_.SymmetricAlgebra.gradedMap_apply, TauCeti.GradedAlgebra.baseChangeMap_apply]
  -- The graded coefficient map has been applied; the evaluation lemmas below use the
  -- underlying symmetric-algebra map rather than its graded wrapper.
  change _root_.SymmetricAlgebra.map S
    (TensorProduct.piScalarRight R S S (Fin 2)).toLinearMap
    (scalarTensorGradedAlgHom
      (1 ⊗ₜ[R] algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R)) r)) = _
  rw [TensorProduct.scalarTensorGradedAlgHom_apply]
  rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul]
  -- The tensor algebra map is the pure tensor with left scalar. Expose that map so the
  -- algebra-equivalence commutation law below applies to precisely this scalar expression.
  change _root_.SymmetricAlgebra.map S
    (TensorProduct.piScalarRight R S S (Fin 2)).toLinearMap
    (_root_.SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S)
      (M := Fin 2 → R) (algebraMap S (S ⊗[R] _root_.SymmetricAlgebra R (Fin 2 → R))
        (algebraMap R S r))) = _
  have h : _root_.SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S)
      (M := Fin 2 → R) (algebraMap S _ (algebraMap R S r)) =
      algebraMap S (_root_.SymmetricAlgebra S (S ⊗[R] (Fin 2 → R))) (algebraMap R S r) :=
    (_root_.SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S)
      (M := Fin 2 → R)).toAlgEquiv.commutes _
  rw [h, AlgHom.commutes]

end Coefficients

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

local notation "𝒜" => homogeneousSubmodule R (Fin 2 → R)
local notation "ℬ" => homogeneousSubmodule S (Fin 2 → S)

/-- Coefficient extension sends a homogeneous coordinate to the corresponding coordinate. -/
@[simp]
theorem coefficientMap_coord (i : Fin 2) :
    coefficientMap R S (coord R i) = coord S i := by
  simp only [coord, coefficientMap_ι]
  apply congrArg (_root_.SymmetricAlgebra.ι S (Fin 2 → S))
  funext j
  by_cases h : j = i <;> simp [h]

/-- The native base-change projection is induced by coefficient extension. -/
lemma baseChangeProjection_eq_map :
    baseChangeProjection R S = Proj.map (coefficientMap R S)
      (coefficientMap_irrelevant R S) := by
  simp only [baseChangeProjection_def, coefficientMap,
    Proj.symmetricAlgebraMapIso_hom, Proj.symmetricAlgebraScalarTensorIso_hom,
    Proj.baseChangeProjection_def]
  rw [Proj.map_comp _ _ _, Proj.map_comp _ _ _]
  exact HomogeneousIdeal.irrelevant_le_map_comp
    (HomogeneousIdeal.irrelevant_le_map_baseChangeMap S 𝒜)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective
      (scalarTensorGradedAlgHom (R := R) (S := S) (M := Fin 2 → R)).toGradedRingHom
      scalarTensorGradedAlgHom_rightInverse.surjective)

/-- The native chart isomorphism is the homogeneous-localization lift of dehomogenization. -/
lemma awayEquivPolynomial_eq_lift (i : Fin 2) :
    (awayEquivPolynomial R i).toRingHom =
      Away.lift 𝒜 (dehomogenize R i).toRingHom
        (by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          dehomogenize_coord_self]; exact isUnit_one) := by
  apply RingHom.ext
  intro z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (coord_mem R i) z
  -- RingHom.ext leaves the bundled ring-hom application. Its underlying equivalence is
  -- needed by awayEquivPolynomial_mk, whose statement evaluates the equivalence directly.
  change awayEquivPolynomial R i (Away.mk 𝒜 (coord_mem R i) n a ha) = _
  rw [awayEquivPolynomial_mk, Away.lift_mk]
  simp

/-- The native projective line is geometrically integral over every commutative ring. -/
instance geometricallyIntegral :
    GeometricallyIntegral (projectiveLine R ↘ Spec (.of R)) :=
  SymmetricAlgebra.geometricallyIntegral_proj R (Fin 2 → R) fun _ ↦ inferInstance

/-- The native projective line, regarded as an object of the category over `Spec R`. -/
noncomputable abbrev toOver : Over (Spec (.of R)) :=
  Over.mk (projectiveLine R ↘ Spec (.of R))

/-- The projective line as an over-category object has its usual structure morphism. -/
@[simp]
lemma toOver_hom : (toOver R).hom = (projectiveLine R ↘ Spec (.of R)) := (rfl)

end TauCeti.AlgebraicGeometry.projectiveLine

namespace CategoryTheory.Iso

open TauCeti.AlgebraicGeometry (projectiveLine)

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} [Y.Over (Spec (.of R))]

/-- A scheme isomorphic to the projective line over `R` is smooth of relative dimension one. -/
lemma smoothOfRelativeDimension_one_of_projectiveLine (e : Y ≅ projectiveLine R)
    [e.hom.IsOver (Spec (.of R))] : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of R)) := by
  rw [← comp_over e.hom (Spec (.of R))]
  -- The isomorphism contributes relative dimension zero.
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)

/-- A scheme isomorphic to the projective line over `R` is geometrically connected over `R`. -/
lemma geometricallyConnected_of_projectiveLine (e : Y ≅ projectiveLine R)
    [e.hom.IsOver (Spec (.of R))] : GeometricallyConnected (Y ↘ Spec (.of R)) := by
  have : GeometricallyIntegral (Y ↘ Spec (.of R)) := by
    rw [← comp_over e.hom (Spec (.of R)),
      MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral]
    infer_instance
  infer_instance

end CategoryTheory.Iso
