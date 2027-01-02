/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Configuration.Count
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Regular
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Spinor.Dirac.Linearization.ExpectedDimension
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.Sobolev.MonopoleMap.Finite

/-!
# Regular Seiberg–Witten moduli spaces of nonpositive expected dimension

Let `X` be a closed oriented Riemannian four-manifold with a smooth `Spinᶜ` structure, let `d` be
the expected dimension of its Seiberg–Witten moduli space
(`TauCeti.SpinCStructure.expectedDimension`), the index of the gauge-fixed linearization `ℒ`, and
let `η` be a regular perturbation (`TauCeti.SpinCStructure.regularPerturbations`), one for which `ℒ`
is surjective at every solution. Then `ker ℒ` has dimension `d` at every solution. This file draws
the consequences for the space of solutions modulo gauge and for its signed count.

* If `d < 0`, there are no solutions. So the moduli space is empty and the signed count is zero.
* If `d = 0`, then `ℒ` is bijective at every solution. So on a connected `X` with positive
  half-spinors of complex dimension two there are finitely many solutions modulo gauge. If the
  orientation is that of an almost complex structure, they all have canonical sign `1` or `-1`,
  and the signed count is the finite sum of these signs.

The expected dimension is an integer, and no truncation to a natural number is made. If `d ≠ 0`,
then `ℒ` is nowhere bijective, and the count of canonical signs
`TauCeti.SpinCStructure.canonicalMonopoleCount` is zero for every perturbation, regular or not. For
`d > 0` this is a feature of that definition, in which degenerate solutions have sign zero, and says
nothing about the moduli space.

## Main results

* `TauCeti.SpinCStructure.isEmpty_monopoleModuli_of_mem_regularPerturbations`: for `d < 0` the
  moduli space of a regular perturbation is empty.
* `TauCeti.SpinCStructure.canonicalMonopoleCount_eq_zero_of_expectedDimension_ne_zero`: the signed
  count is zero unless `d = 0`.
* `TauCeti.SpinCStructure.mem_regularPerturbations_iff_forall_canonicalSign_ne_zero`: for `d = 0`
  a perturbation is regular exactly when all its solutions have nonzero canonical sign.
* `TauCeti.SpinCStructure.finite_monopoleModuli_of_mem_regularPerturbations`: for `d = 0` the moduli
  space of a regular perturbation is finite.
* `TauCeti.SpinCStructure.canonicalMonopoleCount_modEq_card`: for `d = 0` and a regular
  perturbation with finitely many solutions modulo gauge, their number and the signed count have
  the same parity.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 6.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1.
-/

public section

noncomputable section

open Bundle Module CliffordAlgebra CliffordAlgebra.spinCGroup TauCeti.CliffordAlgebra
  TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open CovariantDerivative (leviCivitaConnection isMetricCompatible_leviCivitaConnection)
open scoped Manifold ContDiff

namespace TauCeti.SpinCStructure

open TwoFormModel Orientation.HalfSpinModel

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
  {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X] [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (CoordinateSpace n))]
  {s : SpinCStructure (CoordinateSpace n)
    (fun x : X ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) 4}
  [ContMDiffFiberBundle ∞ SpinC s.P 𝓘(ℝ, CoordinateSpace n) IC]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- Metric compatibility of a connection is stated for a `C¹` metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.tangentOneOfInfty

-- The Levi-Civita connection is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {om : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) X (Fin (2 + 2))}
  {hs : ContMDiff (𝓘(ℝ, CoordinateSpace n).prod IC) (𝓘(ℝ, CoordinateSpace n).prod IO) ∞
    (fiberwiseMap (F := SpinC) (F' := EuclideanOrthogonal) s.frameFiber)}
  {j : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) X}
  (hom : ∀ x, OrthonormalFrameLift.fiberOrientation s
    (Orientation.map (Fin 4) b.repr.toLinearEquiv o) x = om.orientationAt x)
  (hjo : j.IsCompatibleOrientation om)
  {η : SmoothForm 𝓘(ℝ, CoordinateSpace n) X ℝ 2}

/-- The proof that the Levi-Civita connection is compatible with the metric. -/
local notation "hLC" => isMetricCompatible_leviCivitaConnection (M := X) I₀

/-- The solution quotient of the Seiberg–Witten equations for the Levi-Civita connection. -/
local notation "𝓜[" hs ", " η "]" => MonopoleModuli o hQ b ρ hρ hs hLC η

/-! ### Solutions of a regular perturbation -/

/-- **The dimension of the linearized solution space.** At every solution for a regular
perturbation, the kernel of the gauge-fixed linearization has the expected dimension. -/
theorem finrank_ker_gaugeFixedLinearizationSection_of_mem_regularPerturbations
    (hη : η ∈ s.regularPerturbations o hQ b ρ hρ hs) {c : s.MonopoleConfiguration o hQ b ρ hρ I₀}
    (hc : c.IsSolution hs hLC η) :
    (finrank ℝ (LinearMap.ker
      (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor)) : ℤ) =
      s.expectedDimension o hQ b ρ hρ hs :=
  finrank_ker_gaugeFixedLinearizationSection_of_surjective hs _
    (mem_regularPerturbations.1 hη c hc)

/-- If a regular perturbation has a solution, the expected dimension is not negative. -/
theorem expectedDimension_nonneg_of_mem_regularPerturbations
    (hη : η ∈ s.regularPerturbations o hQ b ρ hρ hs) {c : s.MonopoleConfiguration o hQ b ρ hρ I₀}
    (hc : c.IsSolution hs hLC η) : 0 ≤ s.expectedDimension o hQ b ρ hρ hs :=
  expectedDimension_nonneg_of_surjective hs _ (mem_regularPerturbations.1 hη c hc)

/-! ### Negative expected dimension -/

/-- **In negative expected dimension the regular perturbations are those without solutions.** -/
theorem mem_regularPerturbations_iff_isEmpty_monopoleModuli
    (hd : s.expectedDimension o hQ b ρ hρ hs < 0) :
    η ∈ s.regularPerturbations o hQ b ρ hρ hs ↔ IsEmpty 𝓜[hs, η] := by
  refine ⟨fun hη ↦ ⟨fun m ↦ ?_⟩, fun _ ↦ mem_regularPerturbations.2 fun c hc ↦ ?_⟩
  · obtain ⟨c, -⟩ := Quotient.exists_rep m
    exact hd.not_ge (expectedDimension_nonneg_of_mem_regularPerturbations hη
      (mem_monopoleSolutions.1 c.property))
  · exact isEmptyElim (Quotient.mk _ ⟨c, mem_monopoleSolutions.2 hc⟩ : 𝓜[hs, η])

/-- **In negative expected dimension the moduli space of a regular perturbation is empty.** -/
theorem isEmpty_monopoleModuli_of_mem_regularPerturbations
    (hd : s.expectedDimension o hQ b ρ hρ hs < 0)
    (hη : η ∈ s.regularPerturbations o hQ b ρ hρ hs) : IsEmpty 𝓜[hs, η] :=
  (mem_regularPerturbations_iff_isEmpty_monopoleModuli hd).1 hη

/-! ### The signed count in nonzero expected dimension -/

/-- In nonzero expected dimension every configuration is degenerate, so its canonical sign is
zero. -/
theorem MonopoleConfiguration.canonicalSign_eq_zero_of_expectedDimension_ne_zero
    (hd : s.expectedDimension o hQ b ρ hρ hs ≠ 0) (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) :
    c.canonicalSign hs hom hjo = 0 :=
  (canonicalSign_eq_zero_iff hs hom hjo c).2 fun h ↦
    hd (expectedDimension_eq_zero_of_bijective hs _ h)

/-- **The signed count vanishes unless the expected dimension is zero.** This holds for every
perturbation. In negative expected dimension and for a regular perturbation there is moreover
nothing to count (`TauCeti.SpinCStructure.isEmpty_monopoleModuli_of_mem_regularPerturbations`). -/
theorem canonicalMonopoleCount_eq_zero_of_expectedDimension_ne_zero
    (hd : s.expectedDimension o hQ b ρ hρ hs ≠ 0) :
    canonicalMonopoleCount o hQ b ρ hρ hs hom hjo η = 0 := by
  rw [canonicalMonopoleCount_def]
  refine finsum_eq_zero_of_forall_eq_zero fun m ↦ ?_
  obtain ⟨c, rfl⟩ := Quotient.exists_rep m
  rw [MonopoleModuli.canonicalSign_mk,
    c.val.canonicalSign_eq_zero_of_expectedDimension_ne_zero hom hjo hd, SignType.coe_zero]

/-! ### Expected dimension zero -/

/-- **In expected dimension zero a perturbation is regular exactly when all its solutions have
nonzero canonical sign**, that is, sign `1` or `-1`. -/
theorem mem_regularPerturbations_iff_forall_canonicalSign_ne_zero
    (hd : s.expectedDimension o hQ b ρ hρ hs = 0) :
    η ∈ s.regularPerturbations o hQ b ρ hρ hs ↔
      ∀ m : 𝓜[hs, η], MonopoleModuli.canonicalSign hs hom hjo m ≠ 0 := by
  have key (c : s.MonopoleConfiguration o hQ b ρ hρ I₀) : c.canonicalSign hs hom hjo ≠ 0 ↔
      Function.Surjective
        (s.gaugeFixedLinearizationSection hs c.connection.isConnectionForm c.spinor) := by
    rw [Ne, MonopoleConfiguration.canonicalSign_eq_zero_iff, not_not, Function.Bijective,
      injective_gaugeFixedLinearizationSection_iff_surjective hs hd, and_self]
  rw [mem_regularPerturbations]
  refine ⟨fun hη m ↦ ?_, fun h c hc ↦ (key c).1 ?_⟩
  · obtain ⟨c, rfl⟩ := Quotient.exists_rep m
    rw [MonopoleModuli.canonicalSign_mk]
    exact (key c).2 (hη c (mem_monopoleSolutions.1 c.property))
  · simpa using h (Quotient.mk _ ⟨c, mem_monopoleSolutions.2 hc⟩)

include hom in
/-- **In expected dimension zero the moduli space of a regular perturbation is finite**, on a closed
connected four-manifold whose positive half-spinors have complex dimension two. -/
theorem finite_monopoleModuli_of_mem_regularPerturbations [PathConnectedSpace X]
    (hd : s.expectedDimension o hQ b ρ hρ hs = 0) (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hη : η ∈ s.regularPerturbations o hQ b ρ hρ hs) : Finite 𝓜[hs, η] :=
  finite_monopoleModuli hom h₂ fun c hc ↦
    (injective_gaugeFixedLinearizationSection_iff_surjective hs hd _).2
      (mem_regularPerturbations.1 hη c hc)

/-- When there are finitely many solutions modulo gauge, their number bounds the absolute value of
the signed count. -/
theorem natAbs_canonicalMonopoleCount_le_card [Finite 𝓜[hs, η]] :
    (canonicalMonopoleCount o hQ b ρ hρ hs hom hjo η).natAbs ≤ Nat.card 𝓜[hs, η] := by
  have := Fintype.ofFinite 𝓜[hs, η]
  rw [canonicalMonopoleCount_eq_sum, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_ones]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  cases MonopoleModuli.canonicalSign hs hom hjo m <;> simp

/-- **The parity of the signed count.** In expected dimension zero and for a regular perturbation
with finitely many solutions modulo gauge, the signed count is congruent modulo two to their number.
For finiteness see
`TauCeti.SpinCStructure.finite_monopoleModuli_of_mem_regularPerturbations`. -/
theorem canonicalMonopoleCount_modEq_card [Finite 𝓜[hs, η]]
    (hd : s.expectedDimension o hQ b ρ hρ hs = 0)
    (hη : η ∈ s.regularPerturbations o hQ b ρ hρ hs) :
    canonicalMonopoleCount o hQ b ρ hρ hs hom hjo η ≡ Nat.card 𝓜[hs, η] [ZMOD 2] := by
  have := Fintype.ofFinite 𝓜[hs, η]
  rw [canonicalMonopoleCount_eq_sum, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_ones, Nat.cast_sum, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun m _ ↦ ?_
  have hm := (mem_regularPerturbations_iff_forall_canonicalSign_ne_zero hom hjo hd).1 hη m
  cases h : MonopoleModuli.canonicalSign hs hom hjo m
  · exact absurd h hm
  · decide
  · decide

end TauCeti.SpinCStructure
