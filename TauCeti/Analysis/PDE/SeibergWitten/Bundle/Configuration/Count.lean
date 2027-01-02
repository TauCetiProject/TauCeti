/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Linearization
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.CanonicalOrientation
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.Sign

/-!
# The signed count of Seiberg–Witten solutions in expected dimension zero

Let `X` be a closed almost Hermitian four-manifold with almost complex structure `j`, and let `s` be
a smooth `Spinᶜ` structure inducing the orientation of `j`. At a configuration `c = (A, ψ)` the
gauge-fixed linearization `ℒ` of the Seiberg–Witten equations is a compact perturbation of the
complex-linear operator `T_1 ⊕ D_A⁺`, which orients its determinant line. This file defines the sign
of `c` in this orientation, proves that it is gauge invariant, and defines the signed count of the
gauge classes of solutions.

**The sign.** The sign `ε(c)` (`TauCeti.SpinCStructure.MonopoleConfiguration.canonicalSign`) is
defined from `ℒ` on smooth sections. It is `1` or `-1` if `ℒ` is bijective at `c`, and `0`
otherwise. If `ℒ` is bijective at a solution, the equations are cut out transversally there modulo
gauge, which is possible only in expected dimension zero. For every real `t` and all square chart
partitions, `ε(c)` is the sign of the canonical orientation of the determinant line of
`ℒ : H^(t + 1) → H^t` (`TauCeti.SpinCStructure.MonopoleConfiguration.`
`detLineSign_gaugeFixedLinearizationCanonicalOrientation`).

**Gauge invariance.** A gauge transformation `u` conjugates `ℒ` at `c` to `ℒ` at `u • c`, by
isomorphisms of variations and values which are complex linear
(`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Linearization`). So
`ε(u • c) = ε(c)` (`TauCeti.SpinCStructure.MonopoleConfiguration.canonicalSign_smul`), and the sign
descends to the quotient `TauCeti.SpinCStructure.MonopoleModuli`.

**The count.** The count (`TauCeti.SpinCStructure.canonicalMonopoleCount`) is the sum of the signs
over the gauge classes of solutions. It has its geometric meaning when `ℒ` is bijective at every
solution. For connected `X`, and positive half-spinors of complex dimension two, the solution
quotient is then finite
(`TauCeti.SpinCStructure.finite_monopoleModuli_of_canonicalSign_ne_zero`, in
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Finite`). In general, the definition
uses a sum which is zero by convention when infinitely many classes have nonzero sign. The count is
constant along connected families of perturbations all of whose solutions are nondegenerate
(`TauCeti.SpinCStructure.canonicalMonopoleCount_eq_of_preconnectedSpace`, in
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.CountInvariance`). Its independence
of the metric is not proved here.

## Main definitions

* `TauCeti.SpinCStructure.MonopoleConfiguration.canonicalSign`: the sign of a configuration.
* `TauCeti.SpinCStructure.MonopoleModuli.canonicalSign`: the sign of a gauge class of solutions.
* `TauCeti.SpinCStructure.canonicalMonopoleCount`: the signed count of gauge classes of solutions.

## Main results

* `TauCeti.SpinCStructure.MonopoleConfiguration.canonicalSign_eq_zero_iff`: the sign vanishes
  exactly at degenerate configurations.
* `TauCeti.SpinCStructure.MonopoleConfiguration.canonicalSign_eq_of_conj`: configurations, possibly
  of different `Spinᶜ` structures, whose linearizations are conjugate by complex-linear isomorphisms
  have the same sign.
* `TauCeti.SpinCStructure.MonopoleConfiguration.canonicalSign_smul`: gauge invariance of the sign.
* `TauCeti.SpinCStructure.canonicalMonopoleCount_modEq_card`: if finitely many gauge classes solve
  the equations, all with nonzero sign, the count has the parity of their number.
* `TauCeti.SpinCStructure.canonicalMonopoleCount_eq_of_forall_exists_smul_eq`: if every solution is
  gauge equivalent to `c`, the count is the sign of `c`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, §1–2.
-/

public section

noncomputable section

open Bundle Manifold Module CliffordAlgebra CliffordAlgebra.spinCGroup
  TauCeti.CliffordAlgebra TauCeti.PrincipalBundle TauCeti.OrthonormalFrameBundle
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.SpinCStructure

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

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
local instance instIsContinuousRiemannianBundleTangentSpaceConfigurationCount :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
local instance instIsContMDiffRiemannianBundleOneTangentSpaceConfigurationCount :
    IsContMDiffRiemannianBundle I₀ 1 (CoordinateSpace n) (fun x : X ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_configurationCountModel : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

-- The tangent spaces have the dimension of the model space.
local instance instFactFinrankTangentSpaceConfigurationCount (x : X) :
    Fact (finrank ℝ (TangentSpace I₀ x) = 4) :=
  ⟨(finrank_tangentSpace x).trans
    ((Fact.out : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n)).symm.trans
      finrank_euclideanSpace_fin)⟩

variable {oX : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hso : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
  (hjo : j.IsCompatibleOrientation oX)

/-! ### The sign of a configuration -/

namespace MonopoleConfiguration

/-- **The canonical sign of a Seiberg–Witten configuration** `c = (A, ψ)` for a `Spinᶜ` structure
inducing the orientation of the compatible almost complex structure `j`: the determinant sign
(`TauCeti.IsSectionElliptic.canonicalSign`) of the gauge-fixed linearization `ℒ` at `c` on smooth
sections, in the orientation given by the complex-linear operator `T_1 ⊕ D_A⁺`. It is `1` or `-1`
if `ℒ` is bijective and `0` otherwise. -/
def canonicalSign (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) : SignType :=
  (s.isSectionElliptic_gaugeFixedLinearizationHomotopySection hs hso hjo
    c.connection.isConnectionForm 1 (0 : Cₛ^∞⟮I₀; o.HalfSpinModel hQ b ρ hρ 1,
      s.halfSpinorBundle o hQ b ρ hρ 1⟯)).canonicalSign
    (s.variationComplexStructure_mem_differentialOperators_zero (j := j))
    (s.gaugeFixedTargetComplexStructure_mem_differentialOperators_zero hs hso hjo)
    (s.isComplexLinearMap_gaugeFixedLinearizationHomotopySection_one hs hso hjo
      c.connection.isConnectionForm fun x v ↦ by simp)
    (s.gaugeFixedLinearizationSection_mem_differentialOperators_one hs
      c.connection.isConnectionForm c.spinor)
    (s.gaugeFixedLinearizationSection_sub_homotopySection_mem_differentialOperators_zero hs hso
      hjo c.connection.isConnectionForm c.connection.isConnectionForm c.spinor 0 1) one_pos

/-- **The canonical sign on Sobolev spaces.** For every real `t` and all square chart partitions,
the canonical orientation of the determinant line of `ℒ : H^(t + 1) → H^t` at `c` has the canonical
sign of `c`. -/
theorem detLineSign_gaugeFixedLinearizationCanonicalOrientation
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : SquareChartPartition ι I₀
      ((CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1 →L[ℝ] ℝ)
      fun x ↦ ((TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×
        s.halfSpinorBundle o hQ b ρ hρ 1 x) →L[ℝ] DensityBundle I₀ X x)
    (P' : SquareChartPartition κ I₀
      ((ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1) →L[ℝ] ℝ)
      fun x ↦ s.gaugeFixedTargetBundle o hQ b ρ hρ x →L[ℝ] DensityBundle I₀ X x)
    (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) {t k : ℝ} (hk : t + (1 : ℕ) = k) :
    (s.gaugeFixedLinearizationCanonicalOrientation hs hso hjo c.connection.isConnectionForm P P'
      c.spinor hk).detLineSign = c.canonicalSign hs hso hjo := by
  rw [s.gaugeFixedLinearizationCanonicalOrientation_eq hs hso hjo c.connection.isConnectionForm P P'
    c.connection.isConnectionForm c.spinor (ψ' := 0) (fun x v ↦ by simp) hk]
  exact IsSectionElliptic.detLineSign_sobolevCanonicalDetLineOrientation P P' _ _ _ _ _ _ _ _

/-- **The canonical sign vanishes exactly at degenerate configurations**, those at which the
gauge-fixed linearization is not bijective on smooth sections. -/
theorem canonicalSign_eq_zero_iff (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) :
    c.canonicalSign hs hso hjo = 0 ↔ ¬ Function.Bijective
      (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor) :=
  IsSectionElliptic.canonicalSign_eq_zero_iff ..

/-- **Configurations with conjugate linearizations have the same canonical sign.** Let `c` and `c'`
be configurations of `Spinᶜ` structures `s` and `t`, and let `e` and `e'` be isomorphisms of the
smooth variations and of the values of the gauge-fixed linearizations which are complex linear for
the complex structures given by `j`. If `ℒ_{c'} ∘ e = e' ∘ ℒ_c`, then `ε(c') = ε(c)`. -/
theorem canonicalSign_eq_of_conj
    {t : SpinCStructure (CoordinateSpace n)
      (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
    [ContMDiffFiberBundle ∞ SpinC t.P 𝓘(ℝ, CoordinateSpace n) IC]
    (ht : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
      (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) t.frameFiber))
    (hto : ∀ x, OrthonormalFrameLift.fiberOrientation t
      (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = oX.orientationAt x)
    {c : s.MonopoleConfiguration o hQ b ρ hρ I₀} {c' : t.MonopoleConfiguration o hQ b ρ hρ I₀}
    (e : Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1,
        (fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×ᵇ
          s.halfSpinorBundle o hQ b ρ hρ 1⟯ ≃ₗ[C^∞⟮I₀, X; ℝ⟯]
      Cₛ^∞⟮I₀; (CoordinateSpace n [⋀^Fin 1]→L[ℝ] ℝ) × o.HalfSpinModel hQ b ρ hρ 1,
        (fun x : X ↦ TangentSpace I₀ x [⋀^Fin 1]→L[ℝ] Trivial X ℝ x) ×ᵇ
          t.halfSpinorBundle o hQ b ρ hρ 1⟯)
    (e' : Cₛ^∞⟮I₀; (ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1),
        s.gaugeFixedTargetBundle o hQ b ρ hρ⟯ ≃ₗ[C^∞⟮I₀, X; ℝ⟯]
      Cₛ^∞⟮I₀; (ℝ × TwoFormModel.selfDual o hQ b) × o.HalfSpinModel hQ b ρ hρ (-1),
        t.gaugeFixedTargetBundle o hQ b ρ hρ⟯)
    (he : ∀ σ, e (s.variationComplexStructure ρ hρ j σ) = t.variationComplexStructure ρ hρ j (e σ))
    (he' : ∀ w, e' (s.gaugeFixedTargetComplexStructure (ρ := ρ) (hρ := hρ) hs hso hjo w) =
      t.gaugeFixedTargetComplexStructure (ρ := ρ) (hρ := hρ) ht hto hjo (e' w))
    (h : ∀ σ, t.gaugeFixedLinearizationSection ht c'.connection.isConnectionForm c'.spinor (e σ) =
      e' (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor σ)) :
    c'.canonicalSign ht hto hjo = c.canonicalSign hs hso hjo :=
  IsSectionElliptic.canonicalSign_eq_of_conj _ _ _ _ _ _ _ _ _ _ _ _ _ _ e e' he he' h

/-- **The canonical sign is gauge invariant**: `ε(u • c) = ε(c)`. -/
@[simp]
theorem canonicalSign_smul (u : C^∞⟮I₀, X; 𝓡 1, Circle⟯)
    (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) :
    (u • c).canonicalSign hs hso hjo = c.canonicalSign hs hso hjo :=
  canonicalSign_eq_of_conj hs hso hjo hs hso
    (s.variationGaugeEquiv o hQ b ρ hρ u) (s.gaugeFixedTargetGaugeEquiv o hQ b ρ hρ u)
    (variationGaugeEquiv_variationComplexStructure u)
    (gaugeFixedTargetGaugeEquiv_gaugeFixedTargetComplexStructure hs hso hjo u)
    (gaugeFixedLinearizationSection_smul hs u c)

end MonopoleConfiguration

/-! ### The signed count -/

section Count

variable {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 2}

/-- The solution quotient of the Seiberg–Witten equations for the Levi-Civita connection. -/
local notation "𝓜[" hs ", " η "]" => MonopoleModuli o hQ b ρ hρ hs
  (isMetricCompatible_leviCivitaConnection (M := X) 𝓘(ℝ, CoordinateSpace n)) η

/-- **The canonical sign of a gauge class of solutions** of the perturbed Seiberg–Witten equations
for the Levi-Civita connection: the canonical sign of any solution in the class
(`TauCeti.SpinCStructure.MonopoleModuli.canonicalSign_mk`). -/
def MonopoleModuli.canonicalSign (m : 𝓜[hs, η]) : SignType :=
  Quotient.lift (fun c ↦ c.val.canonicalSign hs hso hjo) (fun c c' h ↦ by
    obtain ⟨u, rfl⟩ := MulAction.orbitRel_apply.1 h
    exact MonopoleConfiguration.canonicalSign_smul hs hso hjo u c'.val) m

/-- The canonical sign of the gauge class of a solution is that of the solution. -/
@[simp]
theorem MonopoleModuli.canonicalSign_mk (c : monopoleSolutions o hQ b ρ hρ hs
    (isMetricCompatible_leviCivitaConnection (M := X) 𝓘(ℝ, CoordinateSpace n)) η) :
    MonopoleModuli.canonicalSign hs hso hjo (Quotient.mk _ c : 𝓜[hs, η]) =
      c.val.canonicalSign hs hso hjo :=
  (rfl)

variable (o hQ b ρ hρ η) in
/-- **The signed count of Seiberg–Witten solutions** of a `Spinᶜ` structure inducing the orientation
of the compatible almost complex structure `j`, for the perturbation `η` and the Levi-Civita
connection: the sum of the canonical signs over the gauge classes of solutions. Degenerate classes
contribute `0`. The count has its geometric meaning when all solutions are nondegenerate and there
are finitely many classes; if infinitely many classes have nonzero sign, the sum is `0` by
convention. -/
def canonicalMonopoleCount : ℤ :=
  ∑ᶠ m : 𝓜[hs, η], (MonopoleModuli.canonicalSign hs hso hjo m : ℤ)

/-- The defining formula of `TauCeti.SpinCStructure.canonicalMonopoleCount`: the sum `∑ᶠ` of the
canonical signs over the gauge classes of solutions. -/
theorem canonicalMonopoleCount_def :
    canonicalMonopoleCount o hQ b ρ hρ hs hso hjo η =
      ∑ᶠ m : 𝓜[hs, η], (MonopoleModuli.canonicalSign hs hso hjo m : ℤ) :=
  (rfl)

/-- When the solution quotient is finite, the signed count is the finite sum of the signs. -/
theorem canonicalMonopoleCount_eq_sum [Fintype 𝓜[hs, η]] :
    canonicalMonopoleCount o hQ b ρ hρ hs hso hjo η =
      ∑ m : 𝓜[hs, η], (MonopoleModuli.canonicalSign hs hso hjo m : ℤ) :=
  finsum_eq_sum_of_fintype _

/-- When there are finitely many solutions modulo gauge, their number bounds the absolute value of
the signed count. -/
theorem natAbs_canonicalMonopoleCount_le_card [Finite 𝓜[hs, η]] :
    (canonicalMonopoleCount o hQ b ρ hρ hs hso hjo η).natAbs ≤ Nat.card 𝓜[hs, η] := by
  have := Fintype.ofFinite 𝓜[hs, η]
  rw [canonicalMonopoleCount_eq_sum, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_ones]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  cases MonopoleModuli.canonicalSign hs hso hjo m <;> simp

/-- **The parity of the signed count.** When there are finitely many solutions modulo gauge and all
of them have nonzero canonical sign, the signed count is congruent modulo two to their number. -/
theorem canonicalMonopoleCount_modEq_card [Finite 𝓜[hs, η]]
    (h : ∀ m : 𝓜[hs, η], MonopoleModuli.canonicalSign hs hso hjo m ≠ 0) :
    canonicalMonopoleCount o hQ b ρ hρ hs hso hjo η ≡ Nat.card 𝓜[hs, η] [ZMOD 2] := by
  have := Fintype.ofFinite 𝓜[hs, η]
  rw [canonicalMonopoleCount_eq_sum, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_ones, Nat.cast_sum, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun m _ ↦ ?_
  have hm := h m
  cases h' : MonopoleModuli.canonicalSign hs hso hjo m
  · exact absurd h' hm
  · decide
  · decide

/-- **Without solutions the count is zero.** -/
theorem canonicalMonopoleCount_eq_zero_of_isEmpty [IsEmpty 𝓜[hs, η]] :
    canonicalMonopoleCount o hQ b ρ hρ hs hso hjo η = 0 :=
  finsum_of_isEmpty _

/-- **The count of a one-point solution quotient.** If every solution is gauge equivalent to the
solution `c`, the signed count is the canonical sign of `c`. -/
theorem canonicalMonopoleCount_eq_of_forall_exists_smul_eq
    {c : s.MonopoleConfiguration o hQ b ρ hρ I₀}
    (hc : c.IsSolution hs (isMetricCompatible_leviCivitaConnection I₀) η)
    (h : ∀ c' : s.MonopoleConfiguration o hQ b ρ hρ I₀,
      c'.IsSolution hs (isMetricCompatible_leviCivitaConnection I₀) η →
        ∃ u : C^∞⟮I₀, X; 𝓡 1, Circle⟯, u • c = c') :
    canonicalMonopoleCount o hQ b ρ hρ hs hso hjo η =
      (c.canonicalSign hs hso hjo : ℤ) := by
  refine (finsum_eq_single _ (Quotient.mk _ ⟨c, mem_monopoleSolutions.2 hc⟩ : 𝓜[hs, η])
    fun m hm ↦ (hm ?_).elim).trans (by rw [MonopoleModuli.canonicalSign_mk])
  obtain ⟨⟨c', hc'⟩, rfl⟩ := Quotient.exists_rep m
  obtain ⟨u, rfl⟩ := h c' (mem_monopoleSolutions.1 hc')
  exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨u, rfl⟩)

end Count

end TauCeti.SpinCStructure
