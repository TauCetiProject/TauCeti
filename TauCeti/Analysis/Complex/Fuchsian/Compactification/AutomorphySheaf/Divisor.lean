/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Reference.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Descend
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.OrbifoldDefect
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Divisor
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Invertible
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Compactness
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Automorphy.Section
import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Finite
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Data.Int.NegEDiv
import TauCeti.Topology.OpenPartialHomeomorph.Continuity

/-!
# The even-weight automorphy sheaf as a divisor sheaf

Let `Γ ≤ PSL(2, ℝ)` be discrete with compact compactified quotient `X(Γ)`, let `Γ' ≤ SL(2, ℝ)`
have image `Γ`, and let `ω` be a `1`-form on `X(Γ)`, meromorphic and of finite order everywhere,
with `π^* ω = f(τ) dτ` on `ℍ`. Dividing by the reference section `f ^ n` identifies the global
sections of weight `2 n`, the holomorphic functions on `ℍ` with the weight-`2 n` transformation
law for `Γ'` that are bounded at the cusps, with the global sections of `𝒪(D_{2 n})` for

`D_{2 n} = n · div ω + Σ_x ⌊n δ(x)⌋ [x]`,

where `δ` is the orbifold defect: `1 - 1 / e` at an orbit whose stabilizer has order `e`, and `1`
at a cusp (`Subgroup.CompactifiedQuotient.automorphySectionsEquivDivisorSections`). The descent of
`F / f ^ n` is meromorphic on `X(Γ)` more generally for a section `F` of weight `2 n` over an open
set containing the cusps that is meromorphic on `ℍ`
(`Subgroup.CompactifiedQuotient.meromorphicAt_descend_div`), such as the product of two sections
of odd weight with poles at finitely many orbits of `ℍ`. The floors
record holomorphy on `ℍ`: at a point with stabilizer of order `e`, `F = (φ ∘ π) f ^ n` has order
`e · ord φ + n (e · ord ω + e - 1)`, which is nonnegative exactly when
`ord φ ≥ -(n · ord ω + ⌊n (e - 1) / e⌋)`
(`Subgroup.CompactifiedQuotient.coe_neg_automorphyDivisor_le_iff`). At a cusp the coefficient of
`F` in the automorphy frame is `φ c ^ n (2πi / w) ^ n q ^ n` in the cusp chart, for `c` the
coefficient of `ω`, so that the order of `φ` there is the order of that coefficient at `q = 0`
minus `D_{2 n}` (`Subgroup.CompactifiedQuotient.order_ofCusp_automorphySectionsToMeromorphic`).

The degree is `n (2 g - 2) + n ε∞ + Σ ⌊n (e - 1) / e⌋`, the sum running over the elliptic orbits
(`Subgroup.CompactifiedQuotient.degree_automorphyDivisor`); Riemann–Roch then gives the
even-weight dimension formulas.

## Main declarations

* `Subgroup.CompactifiedQuotient.automorphyDivisor`: the divisor `D_{2 n}`.
* `Subgroup.CompactifiedQuotient.automorphySectionsToMeromorphic`: a global section `F` of weight
  `2 n` as the meromorphic function `F / f ^ n` on `X(Γ)`.
* `Subgroup.CompactifiedQuotient.automorphySectionsEquivDivisorSections`: the global sections of
  weight `2 n` are the global sections of `𝒪(D_{2 n})`, by `F ↦ F / f ^ n`
  (`Subgroup.CompactifiedQuotient.toMeromorphic_automorphySectionsEquivDivisorSections`) with
  inverse `φ ↦ (φ ∘ π) f ^ n`
  (`Subgroup.CompactifiedQuotient.coe_automorphySectionsEquivDivisorSections_symm_apply`).
* `Subgroup.CompactifiedQuotient.degree_automorphyDivisor`: the degree of `D_{2 n}`.

## Implementation notes

Only global sections are identified, which is what the dimension formulas use.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, Chapter 3, in particular the proof of Theorem 3.5.1.
-/

public noncomputable section

open Filter Function IsManifold MulAction Set TauCeti UpperHalfPlane
open scoped Manifold MatrixGroups OnePoint Topology
open TauCeti.RiemannSurface
open TauCeti.Subgroup.CuspDatum (coordinate differentialFrame horodisc)
open TauCeti.AlgebraicGeometry (WeilDivisor)

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] (ω : OneForm Γ.CompactifiedQuotient)

/-! ### The divisor of weight `2 n` -/

section Divisor

variable [CompactSpace Γ.CompactifiedQuotient]

theorem finite_support_floor_mul_orbifoldDefect (n : ℕ) :
    (support fun x : Γ.CompactifiedQuotient ↦ ⌊(n : ℝ) * orbifoldDefect x⌋).Finite := by
  have := finite_cuspOrbit (Γ := Γ)
  refine (finite_support_orbifoldDefect (Subgroup.finite_ellipticOrbits Γ)).subset fun x hx ↦ ?_
  rw [mem_support] at hx ⊢
  intro h0
  rw [h0, mul_zero, Int.floor_zero] at hx
  exact hx rfl

/-- **The divisor of the weight-`2 n` automorphy sheaf** relative to a `1`-form `ω`:
`n · div ω + Σ_x ⌊n δ(x)⌋ [x]`, where `δ` is the orbifold defect, `1 - 1/e` at an orbit with
stabilizer of order `e` and `1` at a cusp. Its global sections are the automorphy sections of
weight `2 n` (`Subgroup.CompactifiedQuotient.automorphySectionsEquivDivisorSections`). -/
def automorphyDivisor (n : ℕ) : WeilDivisor Γ.CompactifiedQuotient :=
  n • ω.divisor + Finsupp.ofSupportFinite _ (finite_support_floor_mul_orbifoldDefect n)

@[simp]
theorem automorphyDivisor_apply (n : ℕ) (x : Γ.CompactifiedQuotient) :
    automorphyDivisor ω n x = n * ω.divisor x + ⌊(n : ℝ) * orbifoldDefect x⌋ := by
  simp [automorphyDivisor, Finsupp.ofSupportFinite_coe]

omit [CompactSpace Γ.CompactifiedQuotient] in
/-- At an orbit with stabilizer of order `e`, the correction is `⌊n (e - 1) / e⌋`. -/
theorem floor_mul_orbifoldDefect_ofQuotient (n : ℕ) (q : orbitRel.Quotient Γ ℍ) :
    ⌊(n : ℝ) * orbifoldDefect (ofQuotient q : Γ.CompactifiedQuotient)⌋ =
      ((n * (cardStabilizerOnOrbit q - 1) : ℕ) : ℤ) / cardStabilizerOnOrbit q := by
  rw [orbifoldDefect_ofQuotient]
  have he := cardStabilizerOnOrbit_pos q
  set e := cardStabilizerOnOrbit q
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hdiv : (n : ℝ) * (1 - (e : ℝ)⁻¹) = ((n * (e - 1) : ℕ) : ℝ) / (e : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_sub he, Nat.cast_one]
    field_simp
  rw [hdiv, Int.floor_div_natCast, Int.floor_natCast]

omit [CompactSpace Γ.CompactifiedQuotient] in
theorem floor_mul_orbifoldDefect_ofQuotient_mk (n : ℕ) (τ : ℍ) :
    ⌊(n : ℝ) * orbifoldDefect (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) :
      Γ.CompactifiedQuotient)⌋ =
      ((n * (Nat.card (stabilizer Γ τ) - 1) : ℕ) : ℤ) / Nat.card (stabilizer Γ τ) := by
  have hc : cardStabilizerOnOrbit (Quotient.mk (orbitRel Γ ℍ) τ) = Nat.card (stabilizer Γ τ) :=
    cardStabilizerOnOrbit_mk τ
  rw [floor_mul_orbifoldDefect_ofQuotient n, hc]

omit [DiscreteTopology Γ] [CompactSpace Γ.CompactifiedQuotient] in
/-- At a cusp, the correction is `n`. -/
theorem floor_mul_orbifoldDefect_ofCusp (n : ℕ) (C : Γ.CuspOrbit) :
    ⌊(n : ℝ) * orbifoldDefect (ofCusp C : Γ.CompactifiedQuotient)⌋ = n := by
  rw [orbifoldDefect_ofCusp, mul_one, Int.floor_natCast]

end Divisor

/-! ### The coefficient of `ω` at a cusp -/

section Cusp

variable (D : Γ.CuspDatum)

/-- In the chart at the cusp of `D`, the coefficient of `ω` is meromorphic at `q = 0`. -/
theorem meromorphicAt_coeff_cuspChart (hω : ω.MeromorphicAt (ofCusp D.cuspOrbit)) :
    _root_.MeromorphicAt (ω.coeff (cuspChart D le_rfl)) 0 := by
  have h := (OneForm.meromorphicAt_iff_of_mem_maximalAtlas
    (subset_maximalAtlas (cuspChart_mem_atlas D le_rfl))
    (ofCusp_mem_cuspChart_source D le_rfl)).mp hω
  rwa [cuspChart_ofCusp] at h

/-- In the chart at the cusp of `D`, the order at `q = 0` of the coefficient of `ω` is the
multiplicity of `div ω` at the cusp. -/
theorem meromorphicOrderAt_coeff_cuspChart [CompactSpace Γ.CompactifiedQuotient]
    (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤) :
    _root_.meromorphicOrderAt (ω.coeff (cuspChart D le_rfl)) 0 =
      ((ω.divisor (ofCusp D.cuspOrbit) : ℤ) : WithTop ℤ) := by
  have h := OneForm.order_eq_of_mem_maximalAtlas (ω := ω)
    (subset_maximalAtlas (cuspChart_mem_atlas D le_rfl)) (ofCusp_mem_cuspChart_source D le_rfl)
  rw [cuspChart_ofCusp, ← OneForm.coe_coeff_divisor hω (hω₀ (ofCusp D.cuspOrbit)),
    WeilDivisor.coeff] at h
  exact h.symm

/-- In the chart at the cusp of `D`, the coefficient `c(q) ^ n (2πi/w) ^ n q ^ n` of `f ^ n` in the
weight-`2 n` automorphy frame, for `c` the coefficient of `ω`, is meromorphic at `q = 0`. -/
theorem meromorphicAt_coeff_cuspChart_pow_mul (hω : ω.MeromorphicAt (ofCusp D.cuspOrbit))
    (n : ℕ) :
    _root_.MeromorphicAt (ω.coeff (cuspChart D le_rfl) ^ n *
      fun q ↦ (2 * Real.pi * Complex.I / D.width) ^ n * q ^ n) 0 :=
  ((meromorphicAt_coeff_cuspChart ω D hω).pow n).mul (by fun_prop : AnalyticAt ℂ
    (fun q : ℂ ↦ (2 * Real.pi * Complex.I / D.width) ^ n * q ^ n) 0).meromorphicAt

/-- The coefficient `c(q) ^ n (2πi/w) ^ n q ^ n` has order `n (ord ω + 1)` at `q = 0`, where
`ord ω` is the multiplicity of `div ω` at the cusp. -/
theorem meromorphicOrderAt_coeff_cuspChart_pow_mul [CompactSpace Γ.CompactifiedQuotient]
    (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤) (n : ℕ) :
    _root_.meromorphicOrderAt (ω.coeff (cuspChart D le_rfl) ^ n *
      fun q ↦ (2 * Real.pi * Complex.I / D.width) ^ n * q ^ n) 0 =
      (((n : ℤ) * ω.divisor (ofCusp D.cuspOrbit) + n : ℤ) : WithTop ℤ) := by
  have hc := meromorphicAt_coeff_cuspChart ω D (hω _)
  have hP : AnalyticAt ℂ (fun q : ℂ ↦ (2 * Real.pi * Complex.I / D.width) ^ n * q ^ n) 0 := by
    fun_prop
  have hκ : (2 * Real.pi * Complex.I / D.width : ℂ) ^ n ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (by simp [Real.pi_ne_zero])
      (Complex.ofReal_ne_zero.mpr D.width_pos.ne'))
  have hPo : (fun q : ℂ ↦ (2 * Real.pi * Complex.I / D.width) ^ n * q ^ n) =
      (2 * Real.pi * Complex.I / D.width) ^ n • (· - 0) ^ n := by
    ext q
    simp
  rw [_root_.meromorphicOrderAt_mul (hc.pow n) hP.meromorphicAt, _root_.meromorphicOrderAt_pow hc,
    meromorphicOrderAt_coeff_cuspChart ω D hω hω₀, hPo,
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hκ, meromorphicOrderAt_pow_id_sub_const]
  norm_cast

end Cusp

/-! ### Sections of even weight divided by the reference section -/

section Sections

variable {Γ' : _root_.Subgroup SL(2, ℝ)}
  (hΓ : Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))) = Γ) {n : ℕ} {F : ℍ → ℂ}

include hΓ in
/-- The quotient of a function of weight `2 n` by the `n`-th power of the coefficient of `π^* ω`
is invariant under `Γ`. -/
theorem div_pullbackCoeff_pow_smul
    (hF : ∀ g ∈ Γ', ∀ τ : ℍ,
      F (g • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ (2 * (n : ℤ)) * F τ) :
    ∀ γ ∈ Γ, ∀ τ : ℍ, (F / pullbackCoeff ω ^ n) (γ • τ) = (F / pullbackCoeff ω ^ n) τ := by
  intro γ hγ τ
  rw [← hΓ] at hγ
  obtain ⟨g, hg, rfl⟩ := _root_.Subgroup.mem_map.mp hγ
  have hgΓ : ((g : PSL(2, ℝ))) ∈ Γ := hΓ ▸ _root_.Subgroup.mem_map_of_mem _ hg
  have hd : (denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ 2) ^ n ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ (denom_ne_zero _ _))
  simp only [Pi.div_apply, Pi.pow_apply]
  rw [QuotientGroup.mk'_apply, UpperHalfPlane.pslMk_smul, hF g hg τ, pullbackCoeff_smul ω hgΓ τ,
    mul_pow, zpow_mul, zpow_ofNat, zpow_natCast, mul_div_mul_left _ _ hd]

omit [DiscreteTopology Γ] in
include hΓ in
/-- A lift in `Γ'` of the generator of a cusp datum. -/
theorem exists_mem_coe_eq_generator (D : Γ.CuspDatum) :
    ∃ g ∈ Γ', (g : PSL(2, ℝ)) = D.generator := by
  obtain ⟨g, hg, hgD⟩ := _root_.Subgroup.mem_map.mp
    ((SetLike.ext_iff.mp hΓ _).mpr D.generator.property)
  exact ⟨g, hg, hgD⟩

include hΓ in
/-- The coefficient of a global section of weight `2 n` in the automorphy frame at the cusp of a
cusp datum `D` is analytic at `q = 0`, for every lift `s` of the scaling of `D`. -/
theorem analyticAt_automorphyDescent_zero_of_automorphySections
    (F : automorphySections Γ' (2 * n) (univ : Set Γ.CompactifiedQuotient)) (D : Γ.CuspDatum)
    {s : SL(2, ℝ)} (hs : (s : PSL(2, ℝ)) = D.scaling) :
    AnalyticAt ℂ (TauCeti.Subgroup.CuspDatum.automorphyDescent D s (2 * n) 0 F) 0 := by
  obtain ⟨g, hgΓ', hg⟩ := exists_mem_coe_eq_generator hΓ D
  exact analyticAt_automorphyDescent_zero (V := ⊤) hs hg
    (TauCeti.Subgroup.CuspDatum.zpow_two_mul_conj hs hg n) two_pos hgΓ' trivial
    (isAutomorphySection_coe F)

include hΓ in
/-- **The quotient in the chart at a cusp.** In the cusp coordinate `q`, the descent of
`F / f ^ n` is the coefficient of `F` in the automorphy frame divided by `(c(q) (2πi/w) q) ^ n`,
where `c` is the coefficient of `ω` in the cusp chart. -/
theorem descend_div_cuspChart_symm
    (hF : ∀ g ∈ Γ', ∀ τ : ℍ,
      F (g • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ (2 * (n : ℤ)) * F τ)
    (D : Γ.CuspDatum) {A : ℝ} (hA : D.width ≤ A) {s : SL(2, ℝ)} (hs : (s : PSL(2, ℝ)) = D.scaling)
    {q : ℂ} (hq : ‖q‖ < cuspRadius D A) (hq0 : q ≠ 0) :
    descend (F / pullbackCoeff ω ^ n) ((cuspChart D hA).symm q) =
      TauCeti.Subgroup.CuspDatum.automorphyDescent D s (2 * n) 0 F q /
        (ω.coeff (cuspChart D hA) q ^ n *
          ((2 * Real.pi * Complex.I / D.width) ^ n * q ^ n)) := by
  obtain ⟨g, hgΓ', hg⟩ := exists_mem_coe_eq_generator hΓ D
  obtain ⟨τ, hqτ, hτ, hsymm⟩ := exists_coordinate_eq D hA hq hq0
  rw [hsymm, descend_ofQuotient_mk (div_pullbackCoeff_pow_smul ω hΓ hF)]
  have hframe := TauCeti.Subgroup.CuspDatum.automorphyFrame_mul_automorphyDescent hs hg
    (TauCeti.Subgroup.CuspDatum.zpow_two_mul_conj hs hg n) (fun σ _ ↦ hF g hgΓ' σ) two_pos hτ
  simp only [Pi.div_apply, Pi.pow_apply]
  rw [← hframe, pullbackCoeff_pow_eq ω D hA hs n hτ, hqτ,
    mul_div_mul_left _ _ (TauCeti.Subgroup.CuspDatum.automorphyFrame_ne_zero D s _ 0 τ)]

include hΓ in
/-- In the chart at a cusp, the descended quotient agrees on a punctured neighbourhood of the cusp
with the coefficient of the section divided by `(c(q) (2πi/w) q) ^ n`. -/
theorem descend_div_comp_cuspChart_symm_eventuallyEq
    (hF : ∀ g ∈ Γ', ∀ τ : ℍ,
      F (g • τ) = denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ (2 * (n : ℤ)) * F τ)
    (D : Γ.CuspDatum) {s : SL(2, ℝ)} (hs : (s : PSL(2, ℝ)) = D.scaling) :
    descend (F / pullbackCoeff ω ^ n) ∘ (cuspChart D le_rfl).symm =ᶠ[𝓝[≠] 0]
      TauCeti.Subgroup.CuspDatum.automorphyDescent D s (2 * n) 0 F /
        (ω.coeff (cuspChart D le_rfl) ^ n *
          fun q ↦ (2 * Real.pi * Complex.I / D.width) ^ n * q ^ n) := by
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (cuspRadius_pos D D.width)),
    self_mem_nhdsWithin] with q hq hq0
  exact descend_div_cuspChart_symm ω hΓ hF D le_rfl hs (mem_ball_zero_iff.mp hq) hq0

omit [DiscreteTopology Γ] in
/-- A global section is meromorphic on `ℍ`, where it is holomorphic. -/
theorem meromorphicAt_coe_automorphySections {k : ℤ}
    (F : automorphySections Γ' k (univ : Set Γ.CompactifiedQuotient)) (τ : ℍ) :
    TauCeti.RiemannSurface.MeromorphicAt (F : ℍ → ℂ) τ :=
  meromorphicAt_of_eventually_mdifferentiableAt
    (.of_forall fun σ ↦ (isAutomorphySection_coe F).mdifferentiableAt σ trivial)

include hΓ in
/-- The descent of `F / f ^ n` is meromorphic at every point of `X(Γ)`, for a section `F` of
weight `2 n` over an open set containing the cusps that is meromorphic on `ℍ`: a global section,
or a section with poles at finitely many orbits of `ℍ`. -/
theorem meromorphicAt_descend_div (hω : ∀ x, ω.MeromorphicAt x)
    {V : TopologicalSpace.Opens Γ.CompactifiedQuotient} (hV : ∀ C : Γ.CuspOrbit, ofCusp C ∈ V)
    (hF : IsAutomorphySection Γ' (2 * n) (V : Set Γ.CompactifiedQuotient) F)
    (hFm : ∀ τ : ℍ, TauCeti.RiemannSurface.MeromorphicAt F τ) (x : Γ.CompactifiedQuotient) :
    TauCeti.RiemannSurface.MeromorphicAt (descend (F / pullbackCoeff ω ^ n)) x := by
  have hinv := div_pullbackCoeff_pow_smul ω hΓ hF.apply_smul
  cases x with
  | ofQuotient p =>
    induction p using Quotient.inductionOn with
    | h τ =>
      rw [meromorphicAt_ofQuotient_mk_iff, descend_comp_ofQuotient_mk hinv, div_eq_mul_inv]
      exact (hFm τ).mul ((meromorphicAt_pullbackCoeff ω (hω _)).pow n).inv
  | ofCusp C =>
    obtain ⟨D, rfl⟩ : ∃ D : Γ.CuspDatum, D.cuspOrbit = C := ⟨C.cuspDatum, C.cuspOrbit_cuspDatum⟩
    obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective D.scaling
    obtain ⟨g, hgΓ', hg⟩ := exists_mem_coe_eq_generator hΓ D
    rw [TauCeti.RiemannSurface.meromorphicAt_iff_of_mem_maximalAtlas
      (subset_maximalAtlas (cuspChart_mem_atlas D le_rfl)) (ofCusp_mem_cuspChart_source D le_rfl),
      cuspChart_ofCusp]
    have hG := analyticAt_automorphyDescent_zero hs hg
      (TauCeti.Subgroup.CuspDatum.zpow_two_mul_conj hs hg n) two_pos hgΓ' (hV _) hF
    exact (hG.meromorphicAt.div (meromorphicAt_coeff_cuspChart_pow_mul ω D (hω _) n)).congr
      (descend_div_comp_cuspChart_symm_eventuallyEq ω hΓ hF.apply_smul D hs).symm

/-! ### Global sections as meromorphic functions -/

section Global

variable (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤)

variable {V : TopologicalSpace.Opens Γ.CompactifiedQuotient}

include hΓ hω₀ in
/-- **The defining identity.** The pullback to `ℍ` of the descent of `F / f ^ n`, times `f ^ n`,
is `F`. -/
theorem comap_ofMeromorphic_descend_mul (hV : ∀ C : Γ.CuspOrbit, ofCusp C ∈ V)
    (hF : IsAutomorphySection Γ' (2 * n) (V : Set Γ.CompactifiedQuotient) F)
    (hFm : ∀ τ : ℍ, TauCeti.RiemannSurface.MeromorphicAt F τ) :
    compactifiedQuotientUpperHalfPlaneComap Γ
        (MeromorphicFunction.ofMeromorphic (meromorphicAt_descend_div ω hΓ hω hV hF hFm)) *
      pullbackCoeffPow ω hω n = MeromorphicFunction.ofMeromorphic hFm := by
  have hinv := div_pullbackCoeff_pow_smul ω hΓ hF.apply_smul
  refine MeromorphicFunction.eq_of_forall_apply_eq
    (p := fun σ ↦ (pullbackCoeff ω σ ≠ 0 ∧ ContinuousAt (pullbackCoeff ω) σ) ∧ ContinuousAt F σ)
    (fun τ ↦ (eventually_pullbackCoeff_ne_zero_and_continuousAt ω hω hω₀ τ).and
      ((hFm τ).eventually_contMDiffAt.mono fun σ h ↦ h.continuousAt))
    fun σ ⟨⟨hne, hc⟩, hFc⟩ ↦ ?_
  have hcd : ContinuousAt (F / pullbackCoeff ω ^ n) σ := hFc.div (hc.pow n) (pow_ne_zero _ hne)
  have h1 : compactifiedQuotientUpperHalfPlaneComap Γ
      (MeromorphicFunction.ofMeromorphic (meromorphicAt_descend_div ω hΓ hω hV hF hFm)) σ =
        ↑((F / pullbackCoeff ω ^ n) σ) := by
    rw [compactifiedQuotientUpperHalfPlaneComap_apply,
      MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ (continuousAt_descend hinv hcd),
      descend_ofQuotient_mk hinv]
  rw [MeromorphicFunction.mul_apply_of_eq_coe h1 (pullbackCoeffPow_apply_of_continuousAt ω hω hc),
    MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ hFc, Pi.div_apply,
    Pi.pow_apply, div_mul_cancel₀ _ (pow_ne_zero _ hne)]

include hΓ hω₀ in
/-- The descent of `F / f ^ n` is the meromorphic function `φ` on `X(Γ)` with
`(φ ∘ π) f ^ n = F`. -/
theorem ofMeromorphic_descend_div_eq_iff (hV : ∀ C : Γ.CuspOrbit, ofCusp C ∈ V)
    (hF : IsAutomorphySection Γ' (2 * n) (V : Set Γ.CompactifiedQuotient) F)
    (hFm : ∀ τ : ℍ, TauCeti.RiemannSurface.MeromorphicAt F τ)
    {φ : MeromorphicFunction Γ.CompactifiedQuotient} :
    MeromorphicFunction.ofMeromorphic (meromorphicAt_descend_div ω hΓ hω hV hF hFm) = φ ↔
      compactifiedQuotientUpperHalfPlaneComap Γ φ * pullbackCoeffPow ω hω n =
        MeromorphicFunction.ofMeromorphic hFm := by
  rw [← comap_ofMeromorphic_descend_mul ω hΓ hω hω₀ hV hF hFm]
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  exact ((compactifiedQuotientUpperHalfPlaneComap Γ).toRingHom.injective
    (mul_right_cancel₀ (pullbackCoeffPow_ne_zero ω hω hω₀ n) h)).symm

/-- **Global sections of weight `2 n` as meromorphic functions on `X(Γ)`**: a global section `F`
goes to the descent of `F / f ^ n`, where `f(τ) dτ = π^* ω`. -/
def automorphySectionsToMeromorphic :
    automorphySections Γ' (2 * n) (univ : Set Γ.CompactifiedQuotient) →ₗ[ℂ]
      MeromorphicFunction Γ.CompactifiedQuotient where
  toFun F := MeromorphicFunction.ofMeromorphic (meromorphicAt_descend_div ω hΓ hω (V := ⊤)
    (fun _ ↦ trivial) (isAutomorphySection_coe F) (meromorphicAt_coe_automorphySections F))
  map_add' F G := by
    refine (ofMeromorphic_descend_div_eq_iff ω hΓ hω hω₀ (V := ⊤) (fun _ ↦ trivial)
      (isAutomorphySection_coe (F + G)) (meromorphicAt_coe_automorphySections _)).mpr ?_
    rw [map_add, add_mul, comap_ofMeromorphic_descend_mul ω hΓ hω hω₀ (V := ⊤) (fun _ ↦ trivial)
      (isAutomorphySection_coe F) (meromorphicAt_coe_automorphySections F),
      comap_ofMeromorphic_descend_mul ω hΓ hω hω₀ (V := ⊤) (fun _ ↦ trivial)
        (isAutomorphySection_coe G) (meromorphicAt_coe_automorphySections G),
      ← MeromorphicFunction.ofMeromorphic_add]
  map_smul' c F := by
    refine (ofMeromorphic_descend_div_eq_iff ω hΓ hω hω₀ (V := ⊤) (fun _ ↦ trivial)
      (isAutomorphySection_coe (c • F)) (meromorphicAt_coe_automorphySections _)).mpr ?_
    rw [RingHom.id_apply, map_smul, smul_mul_assoc,
      comap_ofMeromorphic_descend_mul ω hΓ hω hω₀ (V := ⊤) (fun _ ↦ trivial)
        (isAutomorphySection_coe F) (meromorphicAt_coe_automorphySections F), Algebra.smul_def,
      ← MeromorphicFunction.ofMeromorphic_const, ← MeromorphicFunction.ofMeromorphic_mul]

theorem automorphySectionsToMeromorphic_apply
    (F : automorphySections Γ' (2 * n) (univ : Set Γ.CompactifiedQuotient)) :
    automorphySectionsToMeromorphic ω hΓ hω hω₀ F =
      MeromorphicFunction.ofMeromorphic (meromorphicAt_descend_div ω hΓ hω (V := ⊤)
        (fun _ ↦ trivial) (isAutomorphySection_coe F) (meromorphicAt_coe_automorphySections F)) :=
  (rfl)

/-- The section is recovered from its meromorphic function: `(φ ∘ π) f ^ n = F`. -/
theorem comap_automorphySectionsToMeromorphic_mul
    (F : automorphySections Γ' (2 * n) (univ : Set Γ.CompactifiedQuotient)) :
    compactifiedQuotientUpperHalfPlaneComap Γ (automorphySectionsToMeromorphic ω hΓ hω hω₀ F) *
        pullbackCoeffPow ω hω n =
      MeromorphicFunction.ofMeromorphic (meromorphicAt_coe_automorphySections F) :=
  comap_ofMeromorphic_descend_mul ω hΓ hω hω₀ (V := ⊤) (fun _ ↦ trivial)
    (isAutomorphySection_coe F) (meromorphicAt_coe_automorphySections F)

/-- **The map to meromorphic functions is injective.** -/
theorem automorphySectionsToMeromorphic_injective :
    Function.Injective (automorphySectionsToMeromorphic ω hΓ hω hω₀ (n := n)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro F hF0
  have h := comap_automorphySectionsToMeromorphic_mul ω hΓ hω hω₀ F
  rw [hF0, map_zero, zero_mul] at h
  ext σ
  have hσ := congrArg (fun φ : MeromorphicFunction ℍ ↦ φ σ) h
  rw [MeromorphicFunction.coe_zero, MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _
    ((isAutomorphySection_coe F).mdifferentiableAt σ trivial).continuousAt] at hσ
  exact (OnePoint.coe_injective hσ).symm

section Divisor

variable [CompactSpace Γ.CompactifiedQuotient]

include hω₀ in
/-- **The divisor bound at an orbit of `ℍ`, with the denominator cleared.** At `x = [τ]`, where the
stabilizer of `τ` has order `e`, a lower bound `-D_{2 n}(x) ≤ m` holds exactly when `e m`, the
order at `τ` of the pullback of a function of order `m` at `x`, plus the order at `τ` of `f ^ n` is
nonnegative. -/
theorem coe_neg_automorphyDivisor_le_iff (τ : ℍ) (m : WithTop ℤ) :
    ((-automorphyDivisor ω n (ofQuotient (Quotient.mk _ τ)) : ℤ) : WithTop ℤ) ≤ m ↔
      0 ≤ (Nat.card (stabilizer Γ τ) : WithTop ℤ) * m +
        MeromorphicFunction.order τ (pullbackCoeffPow ω hω n) := by
  have he := card_stabilizer_pos Γ τ
  have hd := OneForm.coe_coeff_divisor hω (hω₀ (ofQuotient (Quotient.mk _ τ)))
  rw [WeilDivisor.coeff] at hd
  set e := Nat.card (stabilizer Γ τ) with he_def
  set d := ω.divisor (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) with hd_def
  -- the order of `f ^ n` at `τ` is `n (d e + e - 1)`
  have hord : MeromorphicFunction.order τ (pullbackCoeffPow ω hω n) =
      ((((n * (e - 1) : ℕ) : ℤ) + e * (n * d) : ℤ) : WithTop ℤ) := by
    have h : ((n * (e - 1) : ℕ) : ℤ) + e * (n * d) = n • (d * e + ((e : ℤ) - 1)) := by
      push_cast [Nat.cast_pred he]
      ring
    rw [order_pullbackCoeffPow, ← he_def, ← hd, h, WithTop.coe_nsmul, WithTop.coe_add,
      WithTop.coe_mul, WithTop.coe_natCast]
  -- the divisor at `x` is the quotient `⌊n (d e + e - 1) / e⌋`
  have hdiv : automorphyDivisor ω n (ofQuotient (Quotient.mk _ τ)) =
      (((n * (e - 1) : ℕ) : ℤ) + e * (n * d)) / e := by
    rw [automorphyDivisor_apply, floor_mul_orbifoldDefect_ofQuotient_mk n τ, ← he_def, ← hd_def,
      Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr he.ne'), add_comm]
  rw [hord, hdiv, WithTop.coe_neg_ediv_le_iff_mul_add_nonneg (Nat.cast_pos.mpr he),
    WithTop.coe_natCast]

/-- **The bound at an orbit of `ℍ`.** -/
theorem neg_automorphyDivisor_le_order_ofQuotient
    (F : automorphySections Γ' (2 * n) (univ : Set Γ.CompactifiedQuotient)) (τ : ℍ) :
    ((-automorphyDivisor ω n (ofQuotient (Quotient.mk _ τ)) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ))
        (automorphySectionsToMeromorphic ω hΓ hω hω₀ F) := by
  have hFc : ContinuousAt (F : ℍ → ℂ) τ :=
    ((isAutomorphySection_coe F).mdifferentiableAt τ trivial).continuousAt
  have h0 : 0 ≤ MeromorphicFunction.order τ (compactifiedQuotientUpperHalfPlaneComap Γ
      (automorphySectionsToMeromorphic ω hΓ hω hω₀ F) * pullbackCoeffPow ω hω n) := by
    rw [comap_automorphySectionsToMeromorphic_mul, MeromorphicFunction.order_nonneg_iff,
      MeromorphicFunction.ofMeromorphic_apply_of_continuousAt _ hFc]
    exact OnePoint.coe_ne_infty _
  rw [AddValuation.map_mul, order_compactifiedQuotientUpperHalfPlaneComap] at h0
  exact (coe_neg_automorphyDivisor_le_iff ω hω hω₀ τ _).mpr h0

include hω₀ in
/-- **The order at a cusp.** If `s` lifts the scaling of a cusp datum `D`, the order of
`F / f ^ n` at the cusp orbit of `D` is the order at `q = 0` of the coefficient of `F` in the
automorphy frame, minus `D_{2 n}` there. -/
theorem order_ofCusp_ofMeromorphic_descend_div (hV : ∀ C : Γ.CuspOrbit, ofCusp C ∈ V)
    (hF : IsAutomorphySection Γ' (2 * n) (V : Set Γ.CompactifiedQuotient) F)
    (hFm : ∀ τ : ℍ, TauCeti.RiemannSurface.MeromorphicAt F τ) (D : Γ.CuspDatum)
    {s : SL(2, ℝ)} (hs : (s : PSL(2, ℝ)) = D.scaling) :
    MeromorphicFunction.order (ofCusp D.cuspOrbit)
        (MeromorphicFunction.ofMeromorphic (meromorphicAt_descend_div ω hΓ hω hV hF hFm)) =
      _root_.meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.automorphyDescent D s (2 * n) 0 F) 0 +
        ((-automorphyDivisor ω n (ofCusp D.cuspOrbit) : ℤ) : WithTop ℤ) := by
  obtain ⟨g, hgΓ', hg⟩ := exists_mem_coe_eq_generator hΓ D
  have hG := analyticAt_automorphyDescent_zero hs hg
    (TauCeti.Subgroup.CuspDatum.zpow_two_mul_conj hs hg n) two_pos hgΓ' (hV _) hF
  have hden := meromorphicAt_coeff_cuspChart_pow_mul ω D (hω _) n
  rw [MeromorphicFunction.order_apply,
    TauCeti.RiemannSurface.meromorphicOrderAt_congr
      (MeromorphicFunction.finitePart_ofMeromorphic_eventuallyEq _ _),
    TauCeti.RiemannSurface.meromorphicOrderAt_eq_of_mem_maximalAtlas
      (subset_maximalAtlas (cuspChart_mem_atlas D le_rfl)) (ofCusp_mem_cuspChart_source D le_rfl),
    cuspChart_ofCusp, _root_.meromorphicOrderAt_congr
      (descend_div_comp_cuspChart_symm_eventuallyEq ω hΓ hF.apply_smul D hs),
    div_eq_mul_inv, _root_.meromorphicOrderAt_mul hG.meromorphicAt hden.inv,
    _root_.meromorphicOrderAt_inv, meromorphicOrderAt_coeff_cuspChart_pow_mul ω D hω hω₀ n,
    automorphyDivisor_apply, floor_mul_orbifoldDefect_ofCusp,
    WithTop.LinearOrderedAddCommGroup.coe_neg]

/-- **The order at a cusp of a global section**: the order of `F / f ^ n` at the cusp orbit of
`D` is the order at `q = 0` of the coefficient of `F` in the automorphy frame, minus `D_{2 n}`. -/
theorem order_ofCusp_automorphySectionsToMeromorphic
    (F : automorphySections Γ' (2 * n) (univ : Set Γ.CompactifiedQuotient)) (D : Γ.CuspDatum)
    {s : SL(2, ℝ)} (hs : (s : PSL(2, ℝ)) = D.scaling) :
    MeromorphicFunction.order (ofCusp D.cuspOrbit)
        (automorphySectionsToMeromorphic ω hΓ hω hω₀ F) =
      _root_.meromorphicOrderAt (TauCeti.Subgroup.CuspDatum.automorphyDescent D s (2 * n) 0 F) 0 +
        ((-automorphyDivisor ω n (ofCusp D.cuspOrbit) : ℤ) : WithTop ℤ) :=
  order_ofCusp_ofMeromorphic_descend_div ω hΓ hω hω₀ (V := ⊤) (fun _ ↦ trivial)
    (isAutomorphySection_coe F) (meromorphicAt_coe_automorphySections F) D hs

/-- **The bound at a cusp.** -/
theorem neg_automorphyDivisor_le_order_ofCusp
    (F : automorphySections Γ' (2 * n) (univ : Set Γ.CompactifiedQuotient)) (C : Γ.CuspOrbit) :
    ((-automorphyDivisor ω n (ofCusp C) : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order (ofCusp C) (automorphySectionsToMeromorphic ω hΓ hω hω₀ F) := by
  obtain ⟨D, rfl⟩ : ∃ D : Γ.CuspDatum, D.cuspOrbit = C := ⟨C.cuspDatum, C.cuspOrbit_cuspDatum⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective D.scaling
  rw [order_ofCusp_automorphySectionsToMeromorphic ω hΓ hω hω₀ F D hs]
  exact le_add_of_nonneg_left
    (analyticAt_automorphyDescent_zero_of_automorphySections hΓ F D hs).meromorphicOrderAt_nonneg

section Lift

variable {φ : MeromorphicFunction Γ.CompactifiedQuotient}
  (hφ : ∀ x, ((-automorphyDivisor ω n x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x φ)

include hω₀ hφ in
/-- Under the divisor bound, `(φ ∘ π) f ^ n` has no poles. -/
theorem comap_mul_pullbackCoeffPow_ne_infty (τ : ℍ) :
    (compactifiedQuotientUpperHalfPlaneComap Γ φ * pullbackCoeffPow ω hω n) τ ≠ ∞ := by
  rw [← MeromorphicFunction.order_nonneg_iff, AddValuation.map_mul,
    order_compactifiedQuotientUpperHalfPlaneComap]
  exact (coe_neg_automorphyDivisor_le_iff ω hω hω₀ τ _).mp (hφ _)

include hω₀ hφ in
theorem mdifferentiable_meromorphicLift :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (meromorphicLift ω hω n φ) := by
  rw [meromorphicLift_def]
  exact fun τ ↦ MeromorphicFunction.mdifferentiableAt_finitePart
    (comap_mul_pullbackCoeffPow_ne_infty ω hω hω₀ hφ τ)

include hΓ hω₀ hφ in
/-- **The transformation law of the lift.** -/
theorem meromorphicLift_smul {g : SL(2, ℝ)} (hg : g ∈ Γ') (τ : ℍ) :
    meromorphicLift ω hω n φ (g • τ) =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ (2 * (n : ℤ)) *
        meromorphicLift ω hω n φ τ := by
  have hgΓ : ((g : PSL(2, ℝ))) ∈ Γ := hΓ ▸ _root_.Subgroup.mem_map_of_mem _ hg
  have hc := (mdifferentiable_meromorphicLift ω hω hω₀ hφ).continuous
  have := (chartAt ℂ τ).nhdsNE_neBot (mem_chart_source ℂ τ)
  have hgc : Continuous fun σ : ℍ ↦ g • σ := continuous_const_smul g
  have htr : Tendsto (fun σ : ℍ ↦ g • σ) (𝓝[≠] τ) (𝓝[≠] (g • τ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hgc.tendsto τ).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun σ hσ ↦ (MulAction.injective g).ne hσ⟩
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] τ)
    ((hc.tendsto (g • τ)).comp ((hgc.tendsto τ).mono_left nhdsWithin_le_nhds))
    ((((mdifferentiable_denom_zpow _ _).continuous.tendsto τ).mul (hc.tendsto τ)).mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [(compactifiedQuotientUpperHalfPlaneComap Γ φ).eventually_ne_infty τ,
    eventually_pullbackCoeff_ne_zero_and_continuousAt ω hω hω₀ τ,
    htr.eventually (eventually_pullbackCoeff_ne_zero_and_continuousAt ω hω hω₀ (g • τ))]
    with σ h1 h2 h3
  rw [compactifiedQuotientUpperHalfPlaneComap_apply] at h1
  have hσ := ofQuotient_quotientMk_smul hΓ.le hg σ
  have h1' : φ (ofQuotient (Quotient.mk _ (g • σ))) ≠ ∞ := by rwa [hσ]
  simp only [Function.comp_apply]
  rw [meromorphicLift_apply ω hω φ h1' h3.2, meromorphicLift_apply ω hω φ h1 h2.2, hσ,
    pullbackCoeff_smul ω hgΓ σ, mul_pow, zpow_mul, zpow_ofNat, zpow_natCast]
  ring

include hω hω₀ hφ in
/-- Near the cusp of `D`, the coefficient of the lift in the automorphy frame, read in the cusp
chart, is `φ c ^ n (2πi/w) ^ n q ^ n` for the coefficient `c` of `ω`. It has a limit at `q = 0`,
since its order there is nonnegative by the divisor bound at the cusp. -/
private theorem exists_tendsto_cuspCoeff (D : Γ.CuspDatum) :
    ∃ L, Tendsto ((φ.finitePart ∘ (cuspChart D le_rfl).symm) * (ω.coeff (cuspChart D le_rfl) ^ n *
      fun q ↦ (2 * Real.pi * Complex.I / D.width) ^ n * q ^ n)) (𝓝[≠] 0) (𝓝 L) := by
  have he : cuspChart D le_rfl ∈ maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient :=
    subset_maximalAtlas (cuspChart_mem_atlas D le_rfl)
  have hx := ofCusp_mem_cuspChart_source D le_rfl
  have hφc := (TauCeti.RiemannSurface.meromorphicAt_iff_of_mem_maximalAtlas he hx).mp
    (φ.meromorphicAt_finitePart (ofCusp D.cuspOrbit))
  rw [cuspChart_ofCusp] at hφc
  have hden := meromorphicAt_coeff_cuspChart_pow_mul ω D (hω _) n
  refine tendsto_nhds_of_meromorphicOrderAt_nonneg (hφc.mul hden) ?_
  have h := hφ (ofCusp D.cuspOrbit)
  rw [automorphyDivisor_apply, floor_mul_orbifoldDefect_ofCusp, MeromorphicFunction.order_apply,
    TauCeti.RiemannSurface.meromorphicOrderAt_eq_of_mem_maximalAtlas he hx, cuspChart_ofCusp] at h
  rw [_root_.meromorphicOrderAt_mul hφc hden,
    meromorphicOrderAt_coeff_cuspChart_pow_mul ω D hω hω₀ n]
  generalize _root_.meromorphicOrderAt (φ.finitePart ∘ (cuspChart D le_rfl).symm) 0 = a at h ⊢
  induction a with
  | top => simp
  | coe a =>
    norm_cast at h ⊢
    linarith

include hΓ hω₀ hφ in
/-- **The lift is bounded at every cusp.** For `φ` satisfying the bound of the divisor `D_{2 n}`,
the lift `(φ ∘ π) f ^ n` is bounded at the cusp of `D` in weight `2 n`. -/
theorem isBoundedAt_meromorphicLift (D : Γ.CuspDatum) :
    OnePoint.IsBoundedAt D.cusp (meromorphicLift ω hω n φ) (2 * n) := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective D.scaling
  obtain ⟨g, hgΓ', hg⟩ := exists_mem_coe_eq_generator hΓ D
  set F := meromorphicLift ω hω n φ
  set G := TauCeti.Subgroup.CuspDatum.automorphyDescent D s (2 * n) 0 F
  have hframe (τ : ℍ) :
      TauCeti.Subgroup.CuspDatum.automorphyFrame D s (2 * n) 0 τ * G (coordinate D τ) = F τ :=
    TauCeti.Subgroup.CuspDatum.automorphyFrame_mul_automorphyDescent hs hg
      (TauCeti.Subgroup.CuspDatum.zpow_two_mul_conj hs hg n) (A := 0)
      (fun σ _ ↦ meromorphicLift_smul ω hΓ hω hω₀ hφ hgΓ' σ) two_pos
      ((TauCeti.Subgroup.CuspDatum.mem_horodisc D).mpr (D.scaling • τ).im_pos)
  have hc := meromorphicAt_coeff_cuspChart ω D (hω _)
  obtain ⟨L, hL⟩ := exists_tendsto_cuspCoeff ω hω hω₀ hφ D
  have hGL : Tendsto G (𝓝[≠] 0) (𝓝 L) := by
    refine hL.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (cuspRadius_pos D D.width)),
      (tendsto_cuspChart_symm_nhdsNE D le_rfl).eventually (φ.eventually_ne_infty _),
      hc.eventually_analyticAt] with q hq0 hq hφq hcq
    obtain ⟨τ, hqτ, hτ, hsymm⟩ := exists_coordinate_eq D le_rfl (mem_ball_zero_iff.mp hq) hq0
    have hpc := continuousAt_pullbackCoeff ω D le_rfl hτ (hqτ ▸ hcq.continuousAt)
    rw [hsymm] at hφq
    have hFτ := meromorphicLift_apply ω hω (n := n) φ hφq hpc
    rw [pullbackCoeff_pow_eq ω D le_rfl hs n hτ, hqτ] at hFτ
    have h := hframe τ
    rw [hqτ] at h
    simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, hsymm]
    exact (mul_left_cancel₀ (TauCeti.Subgroup.CuspDatum.automorphyFrame_ne_zero D s _ 0 τ)
      (h.trans (hFτ.trans (by ring)))).symm
  have hF : F = TauCeti.Subgroup.CuspDatum.automorphySection D s (2 * n) 0
      (Function.update G 0 L) := funext fun τ ↦ by
    rw [TauCeti.Subgroup.CuspDatum.automorphySection_def,
      Function.update_of_ne (TauCeti.Subgroup.CuspDatum.coordinate_ne_zero D τ), hframe]
  rw [OnePoint.isBoundedAt_iff (CuspDatum.mapGL_inv_smul_infty hs), hF]
  exact TauCeti.Subgroup.CuspDatum.isBoundedAtImInfty_slash_automorphySection hs
    (continuousAt_update_same.mpr hGL)

include hΓ hω₀ hφ in
/-- **The lift is a global section of weight `2 n`.** -/
theorem isAutomorphySection_meromorphicLift :
    IsAutomorphySection Γ' (2 * n) (univ : Set Γ.CompactifiedQuotient)
      (meromorphicLift ω hω n φ) :=
  isAutomorphySection_univ_iff.mpr ⟨fun _ hg τ ↦ meromorphicLift_smul ω hΓ hω hω₀ hφ hg τ,
    mdifferentiable_meromorphicLift ω hω hω₀ hφ, isBoundedAt_meromorphicLift ω hΓ hω hω₀ hφ⟩

/-- **The lift of `φ` is sent back to `φ`.** -/
theorem automorphySectionsToMeromorphic_meromorphicLift :
    automorphySectionsToMeromorphic ω hΓ hω hω₀ ⟨meromorphicLift ω hω n φ,
      mem_automorphySections_iff.mpr (isAutomorphySection_meromorphicLift ω hΓ hω hω₀ hφ)⟩ = φ :=
  (ofMeromorphic_descend_div_eq_iff ω hΓ hω hω₀ (V := ⊤) (fun _ ↦ trivial)
    (isAutomorphySection_meromorphicLift ω hΓ hω hω₀ hφ) fun _ ↦
      meromorphicAt_of_eventually_mdifferentiableAt
        (.of_forall (mdifferentiable_meromorphicLift ω hω hω₀ hφ))).mpr
    (ofMeromorphic_meromorphicLift ω hω φ _).symm

end Lift

/-- **The image of the global sections of weight `2 n`** is the image of the global sections of
`𝒪(D_{2 n})`: the meromorphic functions `φ` with `ord_x φ ≥ -D_{2 n}(x)` everywhere. -/
theorem range_automorphySectionsToMeromorphic :
    LinearMap.range (automorphySectionsToMeromorphic ω hΓ hω hω₀ (n := n)) =
      LinearMap.range (divisorSections.toMeromorphic (automorphyDivisor ω n)) := by
  ext φ
  rw [divisorSections.mem_range_toMeromorphic_iff]
  refine ⟨?_, fun hφ ↦ ⟨_, automorphySectionsToMeromorphic_meromorphicLift ω hΓ hω hω₀ hφ⟩⟩
  rintro ⟨F, rfl⟩ x
  cases x with
  | ofQuotient p =>
    obtain ⟨τ, rfl⟩ := Quotient.exists_rep p
    exact neg_automorphyDivisor_le_order_ofQuotient ω hΓ hω hω₀ F τ
  | ofCusp C => exact neg_automorphyDivisor_le_order_ofCusp ω hΓ hω hω₀ F C

/-- **The weight-`2 n` automorphy sheaf is `𝒪(D_{2 n})` on global sections.** Dividing by
`f ^ n`, where `f(τ) dτ = π^* ω`, identifies the global sections of weight `2 n` with the global
sections of the divisor `D_{2 n} = n · div ω + Σ_x ⌊n δ(x)⌋ [x]`. -/
def automorphySectionsEquivDivisorSections :
    automorphySections Γ' (2 * n) (univ : Set Γ.CompactifiedQuotient) ≃ₗ[ℂ]
      divisorSections (automorphyDivisor ω n) ⊤ :=
  (LinearEquiv.ofInjective _ (automorphySectionsToMeromorphic_injective ω hΓ hω hω₀)).trans
    ((LinearEquiv.ofEq _ _ (range_automorphySectionsToMeromorphic ω hΓ hω hω₀)).trans
      (LinearEquiv.ofInjective _ (divisorSections.toMeromorphic_injective _)).symm)

/-- The global section of `𝒪(D_{2 n})` attached to `F` is, as a meromorphic function on `X(Γ)`, the
descent of `F / f ^ n`. -/
@[simp]
theorem toMeromorphic_automorphySectionsEquivDivisorSections
    (F : automorphySections Γ' (2 * n) (univ : Set Γ.CompactifiedQuotient)) :
    divisorSections.toMeromorphic _ (automorphySectionsEquivDivisorSections ω hΓ hω hω₀ F) =
      automorphySectionsToMeromorphic ω hΓ hω hω₀ F := by
  simp only [automorphySectionsEquivDivisorSections, LinearEquiv.trans_apply,
    LinearEquiv.ofInjective_symm_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]

/-- The inverse of `automorphySectionsEquivDivisorSections` sends a global section of
`𝒪(D_{2 n})`, with meromorphic function `φ`, to the lift `(φ ∘ π) f ^ n`. -/
theorem coe_automorphySectionsEquivDivisorSections_symm_apply
    (s : divisorSections (automorphyDivisor ω n) ⊤) :
    ((automorphySectionsEquivDivisorSections ω hΓ hω hω₀).symm s : ℍ → ℂ) =
      meromorphicLift ω hω n (divisorSections.toMeromorphic _ s) := by
  have hφ := (divisorSections.mem_range_toMeromorphic_iff _).mp (LinearMap.mem_range_self _ s)
  have hmem := mem_automorphySections_iff.mpr (isAutomorphySection_meromorphicLift ω hΓ hω hω₀ hφ)
  have h : automorphySectionsToMeromorphic ω hΓ hω hω₀
      ((automorphySectionsEquivDivisorSections ω hΓ hω hω₀).symm s) =
        automorphySectionsToMeromorphic ω hΓ hω hω₀
          ⟨meromorphicLift ω hω n (divisorSections.toMeromorphic _ s), hmem⟩ := by
    rw [automorphySectionsToMeromorphic_meromorphicLift ω hΓ hω hω₀ hφ,
      ← toMeromorphic_automorphySectionsEquivDivisorSections, LinearEquiv.apply_symm_apply]
  exact congrArg Subtype.val (automorphySectionsToMeromorphic_injective ω hΓ hω hω₀ h)

end Divisor

end Global

end Sections

/-! ### The degree -/

section Degree

variable [CompactSpace Γ.CompactifiedQuotient]

/-- **The total floor correction**, transformed by a function `g` with `g 0 = 0`: `g n` at every
cusp plus `g ⌊n (e - 1) / e⌋` at every elliptic orbit of order `e`. -/
theorem finsum_comp_floor_mul_orbifoldDefect (g : ℤ → ℤ) (hg : g 0 = 0) (n : ℕ) :
    ∑ᶠ x : Γ.CompactifiedQuotient, g ⌊(n : ℝ) * orbifoldDefect x⌋ =
      g n * Nat.card Γ.CuspOrbit + ∑ᶠ q ∈ Γ.ellipticOrbits,
        g (((n * (cardStabilizerOnOrbit q - 1) : ℕ) : ℤ) / cardStabilizerOnOrbit q) := by
  classical
  have := finite_cuspOrbit (Γ := Γ)
  let := Fintype.ofFinite Γ.CuspOrbit
  set c : orbitRel.Quotient Γ ℍ → ℤ := fun q ↦
    g (((n * (cardStabilizerOnOrbit q - 1) : ℕ) : ℤ) / cardStabilizerOnOrbit q)
  have hq (q : orbitRel.Quotient Γ ℍ) :
      g ⌊(n : ℝ) * orbifoldDefect (ofQuotient q : Γ.CompactifiedQuotient)⌋ = c q := by
    rw [floor_mul_orbifoldDefect_ofQuotient n q]
  have hs : support c ⊆ Γ.ellipticOrbits := fun q hcq ↦ by
    by_contra h
    refine hcq ?_
    rw [← hq q, not_not.mp (mt (orbifoldDefect_ofQuotient_ne_zero_iff q).mp h), mul_zero,
      Int.floor_zero, hg]
  rw [← finsum_comp_equiv (equivSum Γ).symm,
    TauCeti.finsum_sum_type (fun s ↦ g ⌊(n : ℝ) * orbifoldDefect ((equivSum Γ).symm s)⌋)
      (by simpa only [HasFiniteSupport, Function.comp_def, equivSum_symm_inl, hq] using
        (Subgroup.finite_ellipticOrbits Γ).subset hs)
      (Set.toFinite _)]
  simp only [equivSum_symm_inl, equivSum_symm_inr, hq, floor_mul_orbifoldDefect_ofCusp]
  rw [finsum_mem_def, Set.indicator_eq_self.mpr hs,
    finsum_eq_sum_of_fintype (f := fun _ : Γ.CuspOrbit ↦ g n)]
  simp [add_comm, Nat.card_eq_fintype_card, mul_comm]

variable (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤)

include hω hω₀ in
/-- **The degree of the weight-`2 n` divisor**: `n (2 g - 2)` for `n · div ω`, plus `n` at every
cusp and `⌊n (e - 1) / e⌋` at every elliptic orbit of order `e`. -/
theorem degree_automorphyDivisor (n : ℕ) :
    WeilDivisor.degree (automorphyDivisor ω n) =
      n * (2 * analyticGenus Γ.CompactifiedQuotient - 2) + n * Nat.card Γ.CuspOrbit +
        ∑ᶠ q ∈ Γ.ellipticOrbits,
          ((n * (cardStabilizerOnOrbit q - 1) : ℕ) : ℤ) / cardStabilizerOnOrbit q := by
  rw [automorphyDivisor, map_add, map_nsmul,
    (isCanonicalDivisor_divisor hω hω₀).degree_eq_two_mul_analyticGenus_sub_two,
    WeilDivisor.degree_ofSupportFinite, finsum_comp_floor_mul_orbifoldDefect (fun m ↦ m) rfl,
    nsmul_eq_mul, ← add_assoc]

end Degree

end Subgroup.CompactifiedQuotient
