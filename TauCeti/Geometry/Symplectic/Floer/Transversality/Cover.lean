/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric
import TauCeti.Analysis.Fredholm.Stabilization.Compact
import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# One finite family of Hamiltonian variations for a compact set of Floer cylinders

Let `(V, ω)` be a finite-dimensional symplectic vector space, `(J, K_s, K_t)` Floer data and `w` a
reference map. The Floer cylinders near `w` are the zeros of the Floer section `S` around `w`
(`TauCeti.SymplecticForm.floerSection`), on a complete space `X` of increments such as
`W^{1,p}(ℝ × S¹, V)`. Transversality perturbs `K_s` by finitely many variations `δK₁, …, δK_N`,
with classes `dᵢ`, and studies the parametric Floer section
`(x, c) ↦ S_c(x) + ∑ cᵢ dᵢ` (`TauCeti.SymplecticForm.perturbedFloerSection`). Its zeros at the
weights `c` in a set `U` where its derivative, the universal operator, is onto are regular for
residually many `c`
(`mem_residual_setOf_forall_surjective_fderiv_floerSection_of_contDiff`, in the namespace
`TauCeti.SymplecticForm`). Finitely many variations make the universal operator onto only near
one zero. This file chooses one finite family that works near a whole compact set of zeros.

At an increment `x` and the weights `0`, the universal operator is
`(h, k) ↦ D_x h + ∑ kᵢ (Sᵢ(x) - S(x) + dᵢ)`, where `D_x` is the derivative of `S` at `x` and `Sᵢ`
is the Floer section of `(J, K_s + δKᵢ, K_t)` around `w`; it is onto exactly when the directions
`Sᵢ(x) - S(x) + dᵢ` span `Lᵖ` together with the range of `D_x`
(`TauCeti.SymplecticForm.surjective_fderiv_perturbedFloerSection_iff`). Let `𝒱` be a set of
admissible variations `δ`, each with a class `d(δ)`, whose Floer sections are `C¹`. The directions
`S_δ(x) - S(x) + d(δ)` then depend continuously on `x`, and so does `D_x`.

* **One family over a compact set.** Let `Z` be a compact set of increments such that at each
  `x ∈ Z` finitely many variations in `𝒱` make the universal operator at `(x, 0)` onto. Then one
  finite family `δK₁, …, δK_N` in `𝒱` makes the universal operator onto at every `(x, c)` near
  `Z × {0}`
  (`TauCeti.SymplecticForm.exists_eventually_nhdsSet_surjective_fderiv_perturbedFloerSection`).
  Near each point of `Z` the family of that point works, since surjectivity between Banach spaces
  is an open condition; finitely many of these neighbourhoods cover `Z`, and the union of their
  families works near all of `Z`
  (`ContinuousLinearMap.exists_finset_eventually_nhdsSet_range_sup_span_eq_top`).

With `Z` a compact moduli space of Floer cylinders, this neighbourhood is a set `U` meeting the
surjectivity hypothesis `htotal` of the residual theorem
(`mem_residual_setOf_forall_surjective_fderiv_floerSection_of_contDiff`, in the namespace
`TauCeti.SymplecticForm`). Its other hypotheses are not supplied here and remain to be checked:
`X` second countable, the Floer sections of class `Cⁿ` with `n` above the index of `D_x` at the
zeros in `U`, `D_x` Fredholm at those zeros, and the bounds on the derivatives of `J` and of the
zeroth-order terms. Once they hold, for residually many small weights every perturbed cylinder near
`Z` is regular. The compactness of the moduli space and, at each of its points, a finite family of
variations detecting the cokernel of `D_x` are hypotheses; at the reference map `x = 0` the
directions are the classes `d(δ)`, and finitely many Hamiltonian variations
(`TauCeti.SymplecticForm.hamiltonianVariations`) detect that cokernel
(`exists_finset_subset_hamiltonianVariations_range_floerSobolevOperator_sup_span_eq_top`, in the
namespace `TauCeti.SymplecticForm`).

## Main results

* `TauCeti.SymplecticForm.exists_eventually_nhdsSet_surjective_fderiv_perturbedFloerSection`: one
  finite family of variations makes the universal operator onto near a compact set of increments
  at which finitely many variations do so pointwise.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (the universal moduli space and the choice of
  finitely many perturbations over a compact moduli space).
-/

public section

open MeasureTheory Filter Topology Function Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)}
  {ω : SymplecticForm V} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-- **One finite family of variations for a compact set of Floer cylinders.** Let `X` be complete,
as `W^{1,p}` of the cylinder is, and let the data `(J, K_s, K_t)` satisfy the hypotheses of
`TauCeti.SymplecticForm.perturbedFloerSection_eq_add_sum`, with a `C¹` Floer section `S` around
`w`. Let `𝒱` be a set of variations `δ` of `K_s`, each differentiable in the target, with
zeroth-order term continuous and Lipschitz in the target, a `C¹` Floer section `S_δ` of
`(J, K_s + δ, K_t)` around `w`, and a class `d(δ)`. Let `Z` be a compact set of increments such
that at each `x ∈ Z` the range of the derivative of `S` at `x` and the directions
`S_δ(x) - S(x) + d(δ)` of finitely many `δ ∈ 𝒱` together span `Lᵖ`.

Then there are finitely many variations `δK₁, …, δK_N` in `𝒱` such that at every increment and
weights `(x, c)` near `Z × {0}` the universal operator of the family, the derivative of the
parametric Floer section `(x, c) ↦ S_c(x) + ∑ cᵢ d(δKᵢ)`, is onto. -/
theorem exists_eventually_nhdsSet_surjective_fderiv_perturbedFloerSection [CompleteSpace X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hJc : Continuous (uncurry J)) (hGc : Continuous (uncurry (ω.floerZerothOrder J Ks Kt)))
    (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerZerothOrder J Ks Kt z))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hS : ContDiff ℝ 1 (ω.floerSection e J Ks Kt w))
    {𝒱 : Set (ℝ × ℝ → V → ℝ)} {d : (ℝ × ℝ → V → ℝ) → Lp V p μ}
    (hGδc : ∀ δ ∈ 𝒱,
      Continuous (uncurry (ω.floerZerothOrder J (fun z y ↦ Ks z y + δ z y) Kt)))
    (hGδL : ∀ δ ∈ 𝒱, ∃ Lδ : ℝ≥0, ∀ z,
      LipschitzWith Lδ (ω.floerZerothOrder J (fun z y ↦ Ks z y + δ z y) Kt z))
    (hδ : ∀ δ ∈ 𝒱, ∀ z, Differentiable ℝ (δ z))
    (hSδ : ∀ δ ∈ 𝒱, ContDiff ℝ 1 (ω.floerSection e J (fun z y ↦ Ks z y + δ z y) Kt w))
    {Z : Set X} (hZ : IsCompact Z)
    (hspan : ∀ x ∈ Z, ∃ t : Finset (ℝ × ℝ → V → ℝ), ↑t ⊆ 𝒱 ∧
      LinearMap.range (fderiv ℝ (ω.floerSection e J Ks Kt w) x : X →ₗ[ℝ] Lp V p μ) ⊔
        Submodule.span ℝ ((fun δ ↦ ω.floerSection e J (fun z y ↦ Ks z y + δ z y) Kt w x -
          ω.floerSection e J Ks Kt w x + d δ) '' t) = ⊤) :
    ∃ (N : ℕ) (δK : Fin N → ℝ × ℝ → V → ℝ), (∀ i, δK i ∈ 𝒱) ∧
      ∀ᶠ xc in 𝓝ˢ (Z ×ˢ {0}),
        Surjective (fderiv ℝ (ω.perturbedFloerSection e J Ks Kt δK w fun i ↦ d (δK i)) xc) := by
  set S := ω.floerSection e J Ks Kt w
  set Sδ := fun δ : ℝ × ℝ → V → ℝ ↦ ω.floerSection e J (fun z y ↦ Ks z y + δ z y) Kt w
  -- One finite set `t ⊆ 𝒱` of variations spans the cokernel of `D_x` at every `x ∈ Z`.
  obtain ⟨t, ht𝒱, htZ⟩ :=
    ContinuousLinearMap.exists_finset_eventually_nhdsSet_range_sup_span_eq_top
      (T := fderiv ℝ S) (v := fun δ x ↦ Sδ δ x - S x + d δ) hZ
      (fun x _ ↦ (hS.continuous_fderiv one_ne_zero).continuousAt)
      (fun δ hδ𝒱 x _ ↦
        (((hSδ δ hδ𝒱).continuous.sub hS.continuous).add continuous_const).continuousAt)
      hspan
  -- Enumerate `t` as `δK₁, …, δK_N`.
  set δK : Fin t.card → ℝ × ℝ → V → ℝ := fun i ↦ (t.equivFin.symm i : ℝ × ℝ → V → ℝ)
  have hδK𝒱 (i : Fin t.card) : δK i ∈ 𝒱 := ht𝒱 (t.equivFin.symm i).property
  choose! Lδ hLδ using hGδL
  set f := ω.perturbedFloerSection e J Ks Kt δK w fun i ↦ d (δK i)
  -- The parametric section is affine in the weights, hence `C¹`.
  have hf_eq : f = fun xc ↦ S xc.1 + ∑ i, xc.2 i • (Sδ (δK i) xc.1 - S xc.1 + d (δK i)) :=
    funext fun xc ↦ perturbedFloerSection_eq_add_sum he hJc hGc
      (fun i ↦ hGδc _ (hδK𝒱 i)) hw hwB hJC hJL hGL (fun i ↦ hLδ _ (hδK𝒱 i)) hKs
      (fun i ↦ hδ _ (hδK𝒱 i)) xc.1 xc.2
  have hSi (i : Fin t.card) : ContDiff ℝ 1 (Sδ (δK i)) := hSδ _ (hδK𝒱 i)
  have hf : ContDiff ℝ 1 f := by
    rw [hf_eq]
    fun_prop
  -- Its derivative is onto on an open set, which contains `Z × {0}`.
  have hopen : IsOpen {xc | Surjective (fderiv ℝ f xc)} :=
    TauCeti.isOpen_setOf_surjective_of_completeSpace.preimage
      (hf.continuous_fderiv one_ne_zero)
  refine ⟨t.card, δK, hδK𝒱, hopen.mem_nhdsSet.2 ?_⟩
  rintro ⟨x, c⟩ ⟨hx, rfl : c = 0⟩
  refine (surjective_fderiv_perturbedFloerSection_iff he hJc hGc (fun i ↦ hGδc _ (hδK𝒱 i)) hw hwB
    hJC hJL hGL (fun i ↦ hLδ _ (hδK𝒱 i)) hKs (fun i ↦ hδ _ (hδK𝒱 i))
    (hf.differentiable one_ne_zero _)).2 ?_
  have h0 : (fun z y ↦ Ks z y + ∑ i, (0 : Fin t.card → ℝ) i * δK i z y) = Ks := by
    funext z y
    simp
  have hrange : (Set.range fun i ↦ Sδ (δK i) x - S x + d (δK i)) =
      (fun δ ↦ Sδ δ x - S x + d δ) '' t := by
    rw [Set.image_eq_range]
    -- The subtypes of `t` as a finset and as a set agree: `Finset.mem_coe` is `Iff.rfl`.
    exact t.equivFin.symm.surjective.range_comp fun j : t ↦ Sδ j x - S x + d j
  rw [h0, hrange]
  exact htZ.self_of_nhdsSet x hx

end TauCeti.SymplecticForm
