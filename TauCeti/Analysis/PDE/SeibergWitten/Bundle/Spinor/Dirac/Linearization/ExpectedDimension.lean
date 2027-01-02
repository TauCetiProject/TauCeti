/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Equiv
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.Index

/-!
# The expected dimension of the Seiberg–Witten moduli space

Let `X` be a closed Riemannian four-manifold with a smooth `Spinᶜ` structure `s`. The gauge-fixed
linearization of the Seiberg–Witten equations at a connection `A` on the determinant circle bundle
and a smooth positive spinor `ψ`,

`ℒ(θ, φ) = (2 div θ♯ + Re⟪i ψ, φ⟫, d⁺θ - q'(ψ, φ), D_A⁺ φ + (i / 2) c(θ♯) ψ)`

(`TauCeti.SpinCStructure.gaugeFixedLinearizationSection`), is elliptic, and its index is the same at
all `(A, ψ)`. This integer is the _expected dimension_ `d` of the moduli space of solutions modulo
gauge (`TauCeti.SpinCStructure.expectedDimension`). It may be negative.

If `ℒ` is surjective at `(A, ψ)`, then `dim ker ℒ = d`, and so `0 ≤ d`. If `d = 0`, then `ℒ` is
surjective exactly when it is injective. A perturbation of the equations is regular when `ℒ` is
surjective at all solutions, so these facts apply at every solution for a regular perturbation.

For connected `X` one has `d = (b₁ - 1 - b₂⁺) + (dim_ℝ ker D_A⁺ - dim_ℝ ker D_A⁻)`. By the
Atiyah–Singer index theorem this equals `(c₁(L)² - 2 χ(X) - 3 σ(X)) / 4`, for the determinant line
`L` of `s`. That formula is not proved here.

## Main definitions

* `TauCeti.SpinCStructure.expectedDimension`: the index of `ℒ` on smooth sections.

## Main results

* `TauCeti.SpinCStructure.index_gaugeFixedLinearizationSection`,
  `TauCeti.SpinCStructure.index_sobolev_gaugeFixedLinearizationSection_eq_expectedDimension`: the
  index of `ℒ` at every `(A, ψ)` is the expected dimension, on smooth sections and from
  `H^(t + 1)` to `H^t`.
* `TauCeti.SpinCStructure.expectedDimension_eq_add`,
  `TauCeti.SpinCStructure.expectedDimension_eq_add_of_connectedSpace`: the expected dimension in
  terms of Betti numbers and harmonic spinors.
* `TauCeti.SpinCStructure.expectedDimension_eq_zero_of_forall_ne_zero`: the expected dimension is
  zero if `W⁺` has complex rank two and a nowhere-vanishing smooth section.
* `TauCeti.SpinCStructure.finrank_ker_gaugeFixedLinearizationSection_of_surjective`: where `ℒ` is
  surjective, the expected dimension is the dimension of its kernel.
* `TauCeti.SpinCStructure.injective_gaugeFixedLinearizationSection_iff_surjective`: in expected
  dimension zero, `ℒ` is injective exactly when it is surjective.
* `TauCeti.OrthonormalFrameLift.Equiv.expectedDimension_eq`,
  `TauCeti.SpinCStructure.expectedDimension_chargeConj`: invariance under smooth equivalence of
  `Spinᶜ` structures and under charge conjugation.

## References

* E. Witten, *Monopoles and four-manifolds*, Math. Res. Lett. 1 (1994), 769–796, §2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped ContDiff Manifold

namespace TauCeti.SpinCStructure

open Orientation.HalfSpinModel

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

local notation "EuclideanOrthogonal" =>
  unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IO" => Unitary.model (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)}
  {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [ContinuousFiberNorm (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]
  (hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber))
  {A' A'' : SmoothForm (𝓘(ℝ, CoordinateSpace n).prod (𝓡 1))
    (ManifoldTotalSpace Circle (spinCDetCircleBundle 4 hpos s.P)) (EuclideanSpace ℝ (Fin 1)) 1}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

/-- The orientation of `T_x X` induced by `s`. -/
local notation "o[" s ", " x "]" => OrthonormalFrameLift.fiberOrientation
  (s : SpinCStructure _ _ 4) (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x

/-- The smooth positive spinors. -/
local notation "Γ(W⁺)" => Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ 1,
  SpinCStructure.halfSpinorBundle o hQ b ρ hρ 1 s⟯

/-- On smooth sections, the index of the gauge-fixed linearization does not depend on the
connection and on the spinor. -/
private theorem index_gaugeFixedLinearizationSection_eq (hA' : IsConnectionForm A')
    (hA'' : IsConnectionForm A'') (ψ ψ' : Γ(W⁺)) :
    (s.gaugeFixedLinearizationSection hs hA'' ψ').index =
      (s.gaugeFixedLinearizationSection hs hA' ψ).index := by
  obtain ⟨_, ⟨P⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    (V := fun x ↦ ((TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P'⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    (V := fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ] DensityBundle I₀ X x)
  have hk : (0 : ℝ) + (1 : ℕ) = 1 := by norm_num
  rw [← (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA'' ψ'
      ).index_sobolevDifferentialOperatorCLM_eq_index P P' hk,
    ← (s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
      ).index_sobolevDifferentialOperatorCLM_eq_index P P' hk]
  exact s.index_sobolev_gaugeFixedLinearizationSection_eq hs P P' hA' hA'' ψ ψ' hk

variable (o hQ b ρ hρ) in
/-- **The expected dimension of the Seiberg–Witten moduli space** of the smooth `Spinᶜ` structure
`s`: the index `dim ker ℒ - dim coker ℒ` of the gauge-fixed linearization on smooth sections, at any
connection `A` and any smooth positive spinor `ψ`
(`TauCeti.SpinCStructure.index_gaugeFixedLinearizationSection`). It is an integer, which may be
negative. -/
def expectedDimension : ℤ :=
  (s.gaugeFixedLinearizationSection hs
    (exists_isConnectionForm (IB := I₀) (IG := 𝓡 1) (G := Circle)
      (P := spinCDetCircleBundle 4 hpos s.P)).choose_spec (0 : Γ(W⁺))).index

/-! ### The index at a configuration -/

/-- **The index of the gauge-fixed linearization on smooth sections is the expected dimension**, at
every connection `A` and every smooth positive spinor `ψ`. -/
@[simp]
theorem index_gaugeFixedLinearizationSection (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) :
    (s.gaugeFixedLinearizationSection hs hA' ψ).index = s.expectedDimension o hQ b ρ hρ hs :=
  index_gaugeFixedLinearizationSection_eq hs _ hA' _ ψ

/-- **The index of the gauge-fixed linearization on Sobolev spaces is the expected dimension**, for
`ℒ : H^(t + 1) → H^t` at every connection `A` and every smooth positive spinor `ψ`. -/
theorem index_sobolev_gaugeFixedLinearizationSection_eq_expectedDimension
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : SquareChartPartition ι I₀
      ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
      fun x ↦ ((TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
        s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle I₀ X x)
    (P' : SquareChartPartition κ I₀
      ((ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ] DensityBundle I₀ X x)
    (hA' : IsConnectionForm A') (ψ : Γ(W⁺)) {t k : ℝ} (hk : t + (1 : ℕ) = k) :
    (P.sobolevDifferentialOperatorCLM P'
      (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs hA' ψ) hk.le).index =
      s.expectedDimension o hQ b ρ hρ hs := by
  rw [(s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
    ).index_sobolevDifferentialOperatorCLM_eq_index P P' hk,
    index_gaugeFixedLinearizationSection]

/-! ### Formulas -/

/-- **The expected dimension in terms of Betti numbers and harmonic spinors.** Suppose that `s`
induces the orientation `om` of `X`. For every connection `A` on the determinant circle bundle,

`d = (b₁ - b₀ - b₂⁺) + (dim_ℝ ker D_A⁺ - dim_ℝ ker D_A⁻)`,

for the Betti numbers of de Rham cohomology, the dimension `b₂⁺` of the harmonic self-dual two-forms
and the kernels on smooth sections of the Dirac operators of the Levi-Civita connection. -/
theorem expectedDimension_eq_add {om : Manifold.Orientation I₀ X (Fin (2 + 2))}
    (hso : ∀ x, o[s, x] = om.orientationAt x) (hA' : IsConnectionForm A') :
    s.expectedDimension o hQ b ρ hρ hs =
      (finrank ℝ (deRhamCohomology I₀ X 1) - finrank ℝ (deRhamCohomology I₀ X 0) -
          finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms om).subtype) : ℤ) +
        ((finrank ℝ (LinearMap.ker (s.halfSpinorDiracSection o hQ b ρ hρ hs
            (leviCivitaConnection I₀ X) (rfl : (-1 : ℂ) = -1)
            (isMetricCompatible_leviCivitaConnection I₀) hA')) : ℤ) -
          finrank ℝ (LinearMap.ker (s.halfSpinorDiracSection o hQ b ρ hρ hs
            (leviCivitaConnection I₀ X) (neg_neg (1 : ℂ)).symm
            (isMetricCompatible_leviCivitaConnection I₀) hA'))) := by
  obtain ⟨_, ⟨P⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
    (V := fun x ↦ ((TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
      s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle I₀ X x)
  obtain ⟨_, ⟨P'⟩⟩ := exists_squareChartPartition (I := I₀)
    (F := (ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
    (V := fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ] DensityBundle I₀ X x)
  have hk : (0 : ℝ) + (1 : ℕ) = 1 := by norm_num
  rw [← index_sobolev_gaugeFixedLinearizationSection_eq_expectedDimension hs P P' hA' 0 hk,
    index_sobolev_gaugeFixedLinearizationSection hs P P' hso hA' 0 hk]

/-- **The expected dimension on a connected manifold**:
`d = (b₁ - 1 - b₂⁺) + (dim_ℝ ker D_A⁺ - dim_ℝ ker D_A⁻)`, in the situation of
`TauCeti.SpinCStructure.expectedDimension_eq_add`. -/
theorem expectedDimension_eq_add_of_connectedSpace [ConnectedSpace X]
    {om : Manifold.Orientation I₀ X (Fin (2 + 2))}
    (hso : ∀ x, o[s, x] = om.orientationAt x) (hA' : IsConnectionForm A') :
    s.expectedDimension o hQ b ρ hρ hs =
      (finrank ℝ (deRhamCohomology I₀ X 1) - 1 -
          finrank ℝ ((harmonicForms om (show 2 + 2 = 2 + 2 from rfl)).comap
            (SmoothForm.selfDualForms om).subtype) : ℤ) +
        ((finrank ℝ (LinearMap.ker (s.halfSpinorDiracSection o hQ b ρ hρ hs
            (leviCivitaConnection I₀ X) (rfl : (-1 : ℂ) = -1)
            (isMetricCompatible_leviCivitaConnection I₀) hA')) : ℤ) -
          finrank ℝ (LinearMap.ker (s.halfSpinorDiracSection o hQ b ρ hρ hs
            (leviCivitaConnection I₀ X) (neg_neg (1 : ℂ)).symm
            (isMetricCompatible_leviCivitaConnection I₀) hA'))) := by
  rw [expectedDimension_eq_add hs hso hA', finrank_deRhamCohomology_zero, Nat.cast_one]

/-- **The expected dimension vanishes** when `W⁺` has complex rank two and a nowhere-vanishing
smooth section. -/
theorem expectedDimension_eq_zero_of_forall_ne_zero
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2) {u : Γ(W⁺)}
    (hu : ∀ x, u x ≠ 0) : s.expectedDimension o hQ b ρ hρ hs = 0 := by
  obtain ⟨A₀, hA₀⟩ := exists_isConnectionForm (IB := I₀) (IG := 𝓡 1) (G := Circle)
    (P := spinCDetCircleBundle 4 hpos s.P)
  obtain ⟨R, hR⟩ :=
    s.exists_forall_bijective_gaugeFixedLinearizationSection_sqrt_smul hs h₂ hA₀ u hu
  rw [← index_gaugeFixedLinearizationSection hs hA₀ (√R • u)]
  exact LinearMap.index_of_bijective (hR R le_rfl)

/-! ### Surjective linearizations -/

/-- **Where the gauge-fixed linearization is surjective, its kernel has the expected dimension.** -/
theorem finrank_ker_gaugeFixedLinearizationSection_of_surjective (hA' : IsConnectionForm A')
    {ψ : Γ(W⁺)} (h : Function.Surjective (s.gaugeFixedLinearizationSection hs hA' ψ)) :
    (finrank ℝ (LinearMap.ker (s.gaugeFixedLinearizationSection hs hA' ψ)) : ℤ) =
      s.expectedDimension o hQ b ρ hρ hs := by
  rw [← LinearMap.index_of_surjective h, index_gaugeFixedLinearizationSection]

/-- If the gauge-fixed linearization is surjective at some connection and spinor, the expected
dimension is not negative. -/
theorem expectedDimension_nonneg_of_surjective (hA' : IsConnectionForm A') {ψ : Γ(W⁺)}
    (h : Function.Surjective (s.gaugeFixedLinearizationSection hs hA' ψ)) :
    0 ≤ s.expectedDimension o hQ b ρ hρ hs :=
  finrank_ker_gaugeFixedLinearizationSection_of_surjective hs hA' h ▸ Int.natCast_nonneg _

/-- If the gauge-fixed linearization is bijective at some connection and spinor, the expected
dimension is zero. -/
theorem expectedDimension_eq_zero_of_bijective (hA' : IsConnectionForm A') {ψ : Γ(W⁺)}
    (h : Function.Bijective (s.gaugeFixedLinearizationSection hs hA' ψ)) :
    s.expectedDimension o hQ b ρ hρ hs = 0 := by
  rw [← index_gaugeFixedLinearizationSection hs hA' ψ, LinearMap.index_of_bijective h]

/-- **In expected dimension zero the gauge-fixed linearization is injective exactly when it is
surjective.** -/
theorem injective_gaugeFixedLinearizationSection_iff_surjective
    (hd : s.expectedDimension o hQ b ρ hρ hs = 0) (hA' : IsConnectionForm A') {ψ : Γ(W⁺)} :
    Function.Injective (s.gaugeFixedLinearizationSection hs hA' ψ) ↔
      Function.Surjective (s.gaugeFixedLinearizationSection hs hA' ψ) := by
  have he := s.isSectionElliptic_gaugeFixedLinearizationSection hs hA' ψ
  have := he.finiteDimensional_ker
  have := he.finiteDimensional_coker
  have hi := index_gaugeFixedLinearizationSection hs hA' ψ
  rw [hd, LinearMap.index_eq_finrank_sub] at hi
  rw [LinearMap.surjective_iff_finrank_coker_eq_zero, ← LinearMap.ker_eq_bot,
    ← Submodule.finrank_eq_zero (R := ℝ)]
  omega

/-! ### Invariance -/

/-- **The expected dimension is invariant under charge conjugation** of the `Spinᶜ` structure. The
conjugate structure is taken with a Clifford module `ρ'` related to `ρ` by a conjugate-linear
isometry `j`. -/
theorem expectedDimension_chargeConj
    {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
    {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
    (hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v))
    (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) :
    s.chargeConj.expectedDimension o hQ b ρ' hρ' (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
      = s.expectedDimension o hQ b ρ hρ hs := by
  obtain ⟨A₀, hA₀⟩ := exists_isConnectionForm (IB := I₀) (IG := 𝓡 1) (G := Circle)
    (P := spinCDetCircleBundle 4 hpos s.P)
  let e := (s.variationChargeConjEquiv (o := o) (hQ := hQ) (b := b) (hρ := hρ) (hρ' := hρ')
    (IB := I₀) j hj).restrictScalars ℝ
  let e' := (s.gaugeFixedTargetChargeConjEquiv (o := o) (hQ := hQ) (b := b) (hρ := hρ)
    (hρ' := hρ') (IB := I₀) j hj).restrictScalars ℝ
  rw [← index_gaugeFixedLinearizationSection hs hA₀ 0,
    ← index_gaugeFixedLinearizationSection (s.contMDiff_fiberwiseMap_frameFiber_chargeConj hs)
      (s.isConnectionForm_conjDetConnection hA₀)
      (s.halfSpinorSectionChargeConjEquiv I₀ hρ hρ' j hj (map_one _) 0),
    ← LinearMap.index_comp_equiv _ e, ← LinearMap.index_equiv_comp _ e']
  exact congrArg _ (LinearMap.ext (s.gaugeFixedLinearizationSection_chargeConj j hj hs hA₀ 0))

variable {t : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC t.P 𝓘(ℝ, CoordinateSpace n) IC]

variable (o hQ b ρ hρ) in
/-- **The expected dimension is invariant under smooth equivalence of `Spinᶜ` structures.** -/
theorem _root_.TauCeti.OrthonormalFrameLift.Equiv.expectedDimension_eq (φ : s.Equiv t)
    (hφ : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IC) ∞
      (fiberwiseMap (F := SpinC) (F' := SpinC) fun x ↦ φ.toEquiv x))
    (ht : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
      (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) t.frameFiber)) :
    s.expectedDimension o hQ b ρ hρ hs = t.expectedDimension o hQ b ρ hρ ht := by
  obtain ⟨A₀, hA₀⟩ := exists_isConnectionForm (IB := I₀) (IG := 𝓡 1) (G := Circle)
    (P := spinCDetCircleBundle 4 hpos s.P)
  let A : s.DetConnection I₀ := ⟨A₀, mem_connectionForms_iff.2 hA₀⟩
  let e := (φ.variationEquiv o hQ b ρ hρ hφ).restrictScalars ℝ
  let e' := (φ.gaugeFixedTargetEquiv o hQ b ρ hρ hφ).restrictScalars ℝ
  have h : t.gaugeFixedLinearizationSection ht (φ.detConnectionEquiv hφ A).isConnectionForm
        (φ.associatedSectionEquiv (o.HalfSpinModel hQ b ρ hρ 1) hφ 0) ∘ₗ e.toLinearMap =
      e'.toLinearMap ∘ₗ s.gaugeFixedLinearizationSection hs A.isConnectionForm 0 :=
    LinearMap.ext fun σ ↦ φ.gaugeFixedLinearizationSection_variationEquiv hφ hs ht A 0 σ
  rw [← index_gaugeFixedLinearizationSection hs A.isConnectionForm 0,
    ← index_gaugeFixedLinearizationSection ht (φ.detConnectionEquiv hφ A).isConnectionForm
      (φ.associatedSectionEquiv (o.HalfSpinModel hQ b ρ hρ 1) hφ 0),
    ← LinearMap.index_comp_equiv _ e, h, LinearMap.index_equiv_comp]

end TauCeti.SpinCStructure
