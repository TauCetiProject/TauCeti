/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Kernel.FredholmAlternative
public import TauCeti.NumericalAnalysis.BoundaryElement.BoundaryOperators
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.NumericalAnalysis.BoundaryElement.DoubleLayer.GaussIntegral
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Fredholm's alternative for the double-layer operator and its adjoint

Let `Ω ⊆ ℝ × E` be a domain of class `C²` with compact boundary `Γ = ∂Ω`, surface measure `σ` and
outer unit normal `ν`, and let `K` and `K'` be the integral operators on `C(Γ)` of the double-layer
kernel `k(x, y) = ∂Φ(x - y)/∂ν(y)` and of its transpose `k(y, x)`. They are compact and adjoint for
the pairing `∫ φ ψ dσ` (`TauCeti.exists_boundaryOperators`), so the Riesz–Fredholm theory of
compact operators in a dual system applies to them. For every `c ≠ 0`:

* `c - K` is bijective if and only if `c - K'` is, and both are bijective as soon as `c - K` is
  injective;
* the nullspaces of `c - K` and `c - K'` are finite dimensional of the same dimension;
* `c φ - K φ = f` is solvable if and only if `∫ f ψ dσ = 0` for every `ψ` with `K' ψ = c ψ`, and
  `c ψ - K' ψ = g` is solvable if and only if `∫ g φ dσ = 0` for every `φ` with `K φ = c φ`.

The values `c = ±1/2` are those of the second-kind boundary integral equations of potential
theory: the double-layer ansatz for the interior Dirichlet problem leads to `(1/2 - K) φ = -f`, and
the single-layer ansatz for the interior Neumann problem to `(1/2 + K') ψ = g`. On the boundary of
a bounded `C²` domain, Gauss's integral `∫ k(x, y) dσ(y) = -1/2` says that `K 1 = -1/2`: the
constant `1` lies in the nullspace of `1/2 + K`. Hence `1/2 + K'` has a nonzero nullspace, and the
interior Neumann equation `(1/2 + K') ψ = g` can only be solved when `∫ g dσ = 0`.

With the normalisation of `TauCeti.doubleLayerKernel`, Kress's operators are `2 K` and `2 K'`, and
his eigenvalues `±1` become `±1/2`.

## Main results

* `Set.IsC2Domain.fredholm_alternative_boundaryOperators`: Fredholm's alternative for `c - K` and
  `c - K'`, `c ≠ 0`.
* `Set.IsC2Domain.bijective_smul_one_sub_boundaryOperators_iff_injective`: `c - K` and `c - K'` are
  bijective if and only if `c - K` is injective.
* `Set.IsC2Domain.apply_one_eq_of_isKernelOperator`: `K 1 = -1/2` on a bounded `C²` domain.
* `Set.IsC2Domain.exists_ne_zero_apply_eq_of_isKernelOperator`: `K' ψ = -ψ/2` has a nonzero
  solution.
* `Set.IsC2Domain.integral_eq_zero_of_half_smul_add_eq`: if `(1/2 + K') ψ = g` then `∫ g dσ = 0`.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Chapters 3 and 4 (Riesz's
  theorem and Fredholm's alternative in dual systems), Example 6.17 (Gauss's integral),
  (6.35)–(6.36) and Theorems 6.21 and 6.26–6.27.
-/

public section

open MeasureTheory Module Set TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Set (WithLp 2 (ℝ × E))}
  {A B : C(frontier Ω, ℝ) →L[ℝ] C(frontier Ω, ℝ)}

namespace Set.IsC2Domain

/-- The integral operators of the double-layer kernel and of its transpose are compact and adjoint
for `∫ φ ψ dσ`: `TauCeti.exists_boundaryOperators` for the given operators, which are determined
by their kernels. -/
private theorem isCompactOperator_and_adjoint (hΩ : Ω.IsC2Domain) [CompactSpace (frontier Ω)]
    (hA : IsKernelOperator (surfaceMeasure Ω)
      (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal x y) A)
    (hB : IsKernelOperator (surfaceMeasure Ω)
      (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal y x) B) :
    IsCompactOperator A ∧ IsCompactOperator B ∧
      ∀ φ ψ, ∫ x, A φ x * ψ x ∂surfaceMeasure Ω = ∫ x, φ x * B ψ x ∂surfaceMeasure Ω := by
  obtain ⟨A', B', hA', hB', hAc, hBc, hAB⟩ := exists_boundaryOperators hΩ
  obtain rfl := hA.unique hA'
  obtain rfl := hB.unique hB'
  exact ⟨hAc, hBc, hAB⟩

/-- **Fredholm's alternative for the double-layer operator and its adjoint** (Kress, Chapter 4,
with (6.35)–(6.36)). Let `Ω ⊆ ℝ × E` be a domain of class `C²` with compact frontier, `K` the
integral operator on the continuous functions on the frontier of the double-layer kernel
`∂Φ(x - y)/∂ν(y)` against the surface measure `σ`, and `K'` that of the transposed kernel. Then for
every `c ≠ 0`, `c - K` is bijective if and only if `c - K'` is, their nullspaces are finite
dimensional of the same dimension, `c φ - K φ = f` is solvable if and only if `∫ f ψ dσ = 0` for
every solution of `K' ψ = c ψ`, and `c ψ - K' ψ = g` is solvable if and only if `∫ g φ dσ = 0` for
every solution of `K φ = c φ`. -/
theorem fredholm_alternative_boundaryOperators (hΩ : Ω.IsC2Domain) [CompactSpace (frontier Ω)]
    (hA : IsKernelOperator (surfaceMeasure Ω)
      (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal x y) A)
    (hB : IsKernelOperator (surfaceMeasure Ω)
      (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal y x) B) {c : ℝ} (hc : c ≠ 0) :
    (Function.Bijective (c • 1 - A : C(frontier Ω, ℝ) →L[ℝ] C(frontier Ω, ℝ)) ↔
        Function.Bijective (c • 1 - B : C(frontier Ω, ℝ) →L[ℝ] C(frontier Ω, ℝ))) ∧
      FiniteDimensional ℝ
        (LinearMap.ker (c • 1 - A : C(frontier Ω, ℝ) →L[ℝ] C(frontier Ω, ℝ)).toLinearMap) ∧
      FiniteDimensional ℝ
        (LinearMap.ker (c • 1 - B : C(frontier Ω, ℝ) →L[ℝ] C(frontier Ω, ℝ)).toLinearMap) ∧
      finrank ℝ (LinearMap.ker (c • 1 - A : C(frontier Ω, ℝ) →L[ℝ] C(frontier Ω, ℝ)).toLinearMap) =
        finrank ℝ
          (LinearMap.ker (c • 1 - B : C(frontier Ω, ℝ) →L[ℝ] C(frontier Ω, ℝ)).toLinearMap) ∧
      (∀ f : C(frontier Ω, ℝ), (∃ φ, c • φ - A φ = f) ↔
        ∀ ψ, B ψ = c • ψ → ∫ x, f x * ψ x ∂surfaceMeasure Ω = 0) ∧
      ∀ g : C(frontier Ω, ℝ), (∃ ψ, c • ψ - B ψ = g) ↔
        ∀ φ, A φ = c • φ → ∫ x, g x * φ x ∂surfaceMeasure Ω = 0 := by
  have := (hΩ.isLipschitzDomainWith one_pos).isFiniteMeasure_surfaceMeasure
    (isCompact_iff_compactSpace.2 ‹_›)
  obtain ⟨hAc, hBc, hAB⟩ := isCompactOperator_and_adjoint hΩ hA hB
  -- The second solvability statement is the first one for the adjoint pair `(K', K)`.
  have hBA (ψ φ : C(frontier Ω, ℝ)) :
      ∫ x, B ψ x * φ x ∂surfaceMeasure Ω = ∫ x, ψ x * A φ x ∂surfaceMeasure Ω := by
    simp only [mul_comm (B ψ _), mul_comm (ψ _), hAB]
  obtain ⟨hbij, hAfin, hBfin, hfin, hsolv⟩ :=
    fredholm_alternative_of_isKernelOperator (surfaceMeasure Ω) hc hA hB hAc hBc hAB
  exact ⟨hbij, hAfin, hBfin, hfin, hsolv,
    (fredholm_alternative_of_isKernelOperator (surfaceMeasure Ω) hc hB hA hBc hAc hBA).2.2.2.2⟩

/-- **Bijectivity from injectivity** (Riesz's theorem and Fredholm's alternative; Kress, Chapters 3
and 4). On a `C²` domain with compact frontier, for `c ≠ 0`, the operators `c - K` and `c - K'` of
the double-layer kernel and of its transpose are both bijective on the continuous functions on the
frontier if and only if `c - K` is injective. -/
theorem bijective_smul_one_sub_boundaryOperators_iff_injective (hΩ : Ω.IsC2Domain)
    [CompactSpace (frontier Ω)]
    (hA : IsKernelOperator (surfaceMeasure Ω)
      (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal x y) A)
    (hB : IsKernelOperator (surfaceMeasure Ω)
      (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal y x) B) {c : ℝ} (hc : c ≠ 0) :
    Function.Bijective (c • 1 - A : C(frontier Ω, ℝ) →L[ℝ] C(frontier Ω, ℝ)) ∧
        Function.Bijective (c • 1 - B : C(frontier Ω, ℝ) →L[ℝ] C(frontier Ω, ℝ)) ↔
      Function.Injective (c • 1 - A : C(frontier Ω, ℝ) →L[ℝ] C(frontier Ω, ℝ)) := by
  have hAc := (isCompactOperator_and_adjoint hΩ hA hB).1
  have hbij := (hΩ.fredholm_alternative_boundaryOperators hA hB hc).1
  exact ⟨fun h ↦ h.1.1, fun hinj ↦
    have hA' := (hAc.bijective_smul_one_sub_iff_injective hc).2 hinj
    ⟨hA', hbij.1 hA'⟩⟩

variable [Nontrivial E]

/-- **Gauss's integral for the double-layer operator** (Kress, Example 6.17): on the boundary of a
bounded `C²` domain, the integral operator `K` of the double-layer kernel sends the constant `1`
to the constant `-1/2`. So `1` lies in the nullspace of `1/2 + K`. -/
theorem apply_one_eq_of_isKernelOperator (hΩ : Ω.IsC2Domain) (hb : Bornology.IsBounded Ω)
    (hA : IsKernelOperator (surfaceMeasure Ω)
      (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal x y) A) :
    A 1 = (-1 / 2 : ℝ) • 1 := by
  ext x
  rw [isKernelOperator_iff.1 hA 1 x, smul_apply, one_apply, smul_eq_mul, mul_one]
  simp only [one_apply, mul_one]
  rw [integral_surfaceMeasure Ω fun y ↦ doubleLayerKernel Ω.outerUnitNormal x y,
    hΩ.integral_doubleLayerKernel_of_mem_frontier hb x.property]

/-- **The nullspace of `1/2 + K'` is not zero** (Kress, Theorem 6.21). On a nonempty bounded `C²`
domain, the integral operator `K'` of the transposed double-layer kernel has a nonzero continuous
eigenfunction `ψ` with `K' ψ = -ψ/2`: by Fredholm's alternative its eigenspace has the same
dimension as that of `K` for `-1/2`, which contains the constant `1`. -/
theorem exists_ne_zero_apply_eq_of_isKernelOperator (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hA : IsKernelOperator (surfaceMeasure Ω)
      (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal x y) A)
    (hB : IsKernelOperator (surfaceMeasure Ω)
      (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal y x) B) :
    ∃ ψ : C(frontier Ω, ℝ), ψ ≠ 0 ∧ B ψ = (-1 / 2 : ℝ) • ψ := by
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.1 hb.isCompact_frontier
  obtain ⟨x₀, hx₀⟩ : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.2 ⟨hne, fun h ↦ NormedSpace.unbounded_univ ℝ _ (h ▸ hb)⟩
  obtain ⟨-, hAfin, hBfin, hfin, -, -⟩ :=
    hΩ.fredholm_alternative_boundaryOperators hA hB (c := -1 / 2) (by norm_num)
  -- The constant `1` is a nonzero element of the nullspace of `-1/2 - K`.
  have h1 : (1 : C(frontier Ω, ℝ)) ∈
      LinearMap.ker
        ((-1 / 2 : ℝ) • 1 - A : C(frontier Ω, ℝ) →L[ℝ] C(frontier Ω, ℝ)).toLinearMap := by
    simp [apply_one_eq_of_isKernelOperator hΩ hb hA]
  have h10 : (1 : C(frontier Ω, ℝ)) ≠ 0 := fun h ↦ by
    simpa using DFunLike.congr_fun h ⟨x₀, hx₀⟩
  have hpos :
      0 < finrank ℝ (LinearMap.ker
        ((-1 / 2 : ℝ) • 1 - B : C(frontier Ω, ℝ) →L[ℝ] C(frontier Ω, ℝ)).toLinearMap) :=
    hfin ▸ Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h ↦ h10 (congrArg Subtype.val h)⟩
  obtain ⟨⟨ψ, hψ⟩, hψ0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  refine ⟨ψ, fun h ↦ hψ0 (Subtype.ext h), ?_⟩
  have hψ' : (-1 / 2 : ℝ) • ψ - B ψ = 0 := by simpa using hψ
  exact (sub_eq_zero.1 hψ').symm

/-- **The solvability condition of the interior Neumann equation** (Kress, Theorem 6.26). On a
bounded `C²` domain, if `ψ` solves the boundary integral equation `ψ / 2 + K' ψ = g` of the
interior Neumann problem, with `K'` the integral operator of the transposed double-layer kernel,
then `g` has integral `0` against the surface measure. -/
theorem integral_eq_zero_of_half_smul_add_eq (hΩ : Ω.IsC2Domain) (hb : Bornology.IsBounded Ω)
    (hA : IsKernelOperator (surfaceMeasure Ω)
      (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal x y) A)
    (hB : IsKernelOperator (surfaceMeasure Ω)
      (fun x y ↦ doubleLayerKernel Ω.outerUnitNormal y x) B) {ψ g : C(frontier Ω, ℝ)}
    (hψ : (1 / 2 : ℝ) • ψ + B ψ = g) :
    ∫ x, g x ∂surfaceMeasure Ω = 0 := by
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.1 hb.isCompact_frontier
  obtain ⟨-, -, -, -, -, hsolv⟩ :=
    hΩ.fredholm_alternative_boundaryOperators hA hB (c := -1 / 2) (by norm_num)
  -- `-ψ/2 - K' ψ = -g` is solvable, and `1` is an eigenfunction of `K` for `-1/2`.
  have h := (hsolv (-g)).1 ⟨ψ, by rw [← hψ]; module⟩ 1 (apply_one_eq_of_isKernelOperator hΩ hb hA)
  simpa [integral_neg] using h

end Set.IsC2Domain
