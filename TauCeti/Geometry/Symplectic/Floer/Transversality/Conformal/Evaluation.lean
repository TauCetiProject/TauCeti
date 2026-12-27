/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Evaluation
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric.Conformal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.Constraint
import TauCeti.Analysis.Fredholm.LevelSet.Constraint
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.LinearAlgebra.Prod.Ker
import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Transversality of the evaluation map on perturbed Floer maps

Let `U ⊆ ℝ × ℝ` be a connected open set with a conformal weight `ρ` of bounded geometry, such as the
pair of pants `ℂ ∖ {0, 1}` with its cylindrical weight, let `2 < p < ∞`, and let
`D_u : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt; V)` be the linearized Floer operator along a map `u`
(`TauCeti.SymplecticForm.floerConformalW1pOperator`). Counting solutions through given cycles, or
joined at interior points to other curves, requires the solutions to be regular together with their
values at finitely many points `z i ∈ U`. This file proves the corresponding transversality
statements for perturbations of the Hamiltonian term `K_s`.

* **The universal operator with evaluation.** Let `D_u` have range of finite codimension. For a
  neighbourhood `W` of the graph of `u` over any nonempty open subset of `U`, the range of
  `ξ ↦ (D_u ξ, (ξ (z i))ᵢ)` together with the Hamiltonian variations `(-ρ^(-1/2) X_{δK}(u), 0)`
  supported in `W` is as large as it can be: it consists of all pairs `(g, a)` such that the tuple
  `a` agrees at coinciding points
  (`range_prod_pointEval_sup_span_conformalHamiltonianVariationsOn_prod_bot_eq`). So for each
  partition of the marked points by equality, evaluation takes every possible value, and for
  distinct points the pairs fill `Lᵖ × V^κ`. Finitely many variations suffice
  (`exists_hamiltonianVariations_range_prod_pointEval_sup_span_range_prod_bot_eq`).
* **Incidence conditions.** Let `w` be a reference map with `D_w` Fredholm, and let the classes
  `dᵢ ∈ Lᵖ` of variations `δKᵢ` of `K_s` complete the operator `ξ ↦ (D_w ξ, (ξ (z i))ᵢ)` to one of
  largest possible range, as the previous statement provides. Let `g : V^κ → G` be a map to a
  finite-dimensional space, whose level through the values of `w` is the incidence condition, with
  derivative there mapping the tuples which agree at coinciding points onto `G`. Near `w`, for all
  weights `c` outside a nowhere dense set, every zero of the perturbed section at `c` satisfying the
  incidence condition is regular for the constrained problem: the linearized Floer operator of
  `(J, K_s + ∑ cᵢ δKᵢ, K_t)` together with the linearized incidence condition is onto
  `Lᵖ × G`. When the index of `D_w` is at most `dim G`, as for rigid constrained configurations, the
  sections need only be `C¹`
  (`exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection_prod`); in
  general they are to be `Cⁿ` with `n > max (index D_w - dim G, 0)`
  (`exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection_prod`
  `_of_contDiff`).
  When `w` solves the Floer equation of `(J, K_s, K_t)` and `dᵢ` is the class of
  `-ρ^(-1/2) X_{δKᵢ}(w)`, the zeros of the perturbed section at `c` are the solutions of the Floer
  equation of `(J, K_s + ∑ cᵢ δKᵢ, K_t)` near `w`.

All of these are in the namespace `TauCeti.SymplecticForm`.

The first statement is not a formal consequence of the surjectivity of the universal operator
without evaluation: the kernel of `D_u` need not take arbitrary values at the points `z i`. It says
that `D_u`, restricted to the sections vanishing at the points `z i`, has its cokernel spanned by
Hamiltonian variations. A covector field representing a functional on that cokernel annihilates
`D_u ξ` only for `ξ` vanishing at the points, so it solves the adjoint equation on `U ∖ {z i}` and
may be singular at the points. The set `U ∖ {z i}` is still open and connected and carries the area
measure, so unique continuation applies there
(`sup_span_conformalHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem`). This is the argument used
for pointwise constraints on pseudoholomorphic curves in McDuff–Salamon, Section 3.4, with
Hamiltonian variations in place of variations of the almost complex structure; no injectivity of `u`
is needed.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.4 (transversality of evaluation maps) and Section 8.1
  (perturbed pseudoholomorphic curves).
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

noncomputable section

open MeasureTheory Set Function Filter Topology TauCeti.ConformalSobolev Module
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : Type*} {z : κ → ℝ × ℝ}

/-! ### The universal operator with evaluation -/

section Linear

variable [Finite κ] {u : ℝ × ℝ → V}

/-- **The universal linearized Floer operator with evaluation has the largest possible range.** Let
`V` be a finite-dimensional uniformly convex real normed space, such as an inner product space, with
a symplectic form `ω`, let `U` be a connected open set with a weight `ρ` of bounded geometry, and
let `2 < p < ∞`. Let `J` be `C²` with `J(z, u z)² = -1` and the Hamiltonians `K_s`, `K_t` be `C³`
near the graph of a map `u` which is `C²` on `U`, let the coefficient field of the linearized
operator on conformal jets be essentially bounded, and let the range of
`D_u : W^{1,p}_0(U, V) → Lᵖ(U, ρ ds dt; V)` have finite codimension. Let `W` be a neighbourhood of
the graph of `u` over a nonempty open set `O ⊆ U`, and let `z i` be finitely many points of `U`,
possibly with repetitions. Then the pairs `(D_u ξ + d, (ξ (z i))ᵢ)`, with `d` in the span of the
Hamiltonian variations supported in `W`, are exactly the pairs `(g, a)` for which `a` agrees at
coinciding points, that is, `a.FactorsThrough z`. For distinct points these are all pairs. -/
theorem range_prod_pointEval_sup_span_conformalHamiltonianVariationsOn_prod_bot_eq
    [UniformConvexSpace V] (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hUc : IsPreconnected U) (hz : ∀ i, z i ∈ U)
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry J) (z, u z))
    (hJJ : ∀ z ∈ U, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 2 u z)
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (areaMeasure U ρ))
    (hDf : (ω.floerConformalW1pOperator U ρ p J Ks Kt u).range.CoFG)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ((ω.floerConformalW1pOperator U ρ p J Ks Kt u).prod (pointEval p hρ z)).range ⊔
      (Submodule.span ℝ (ω.conformalHamiltonianVariationsOn U ρ p u W)).prod ⊥ =
        (⊤ : Submodule ℝ (Lp V p (areaMeasure U ρ))).prod (LinearMap.funLeft ℝ V z).range := by
  cases nonempty_fintype κ
  set D := ω.floerConformalW1pOperator U ρ p J Ks Kt u
  have hZ : (range z).Finite := finite_range z
  -- The image `S` under `D_u` of the sections vanishing at the points `z i` has finite codimension,
  -- and it is closed as the preimage of the range of `D_u` with evaluation.
  have : FiniteDimensional ℝ (Lp V p (areaMeasure U ρ) ⧸ D.range) := hDf
  have := ContinuousLinearMap.finiteDimensional_quotient_range_prod D (pointEval p hρ z)
  have : FiniteDimensional ℝ (ConformalSobolev.W1p V U ρ p ⧸ (pointEval p hρ z).ker) :=
    Submodule.CoFG.ker _
  have hSc : IsClosed (((pointEval p hρ z).ker.map
      (D : ConformalSobolev.W1p V U ρ p →ₗ[ℝ] Lp V p (areaMeasure U ρ)) :
      Submodule ℝ (Lp V p (areaMeasure U ρ))) : Set (Lp V p (areaMeasure U ρ))) := by
    rw [← LinearMap.comap_inl_range_prod]
    exact (D.prod (pointEval p hρ z)).isClosed_range_of_finite_coker.preimage
      (ContinuousLinearMap.inl ℝ _ (κ → V)).continuous
  -- Finite sets are null for Lebesgue measure on the plane, the product of that on the line.
  have : NullSingletonClass (volume : Measure (ℝ × ℝ)) :=
    inferInstanceAs (NullSingletonClass (volume.prod volume))
  have hev (ξ : testSection V U) (hξ : tsupport (ξ : ℝ × ℝ → V) ⊆ U \ range z) :
      pointEval p hρ z (toW1p p hρ.isWeight ξ) = 0 := by
    ext i
    rw [pointEval_toW1p hρ hp hpt, comp_apply,
      image_eq_zero_of_notMem_tsupport fun hi ↦ (hξ hi).2 (mem_range_self i), Pi.zero_apply]
  -- The complement of the points is open, connected and of full measure in `U`, and `S`
  -- contains `D_u ξ` for the test sections `ξ` supported there.
  rw [← range_pointEval hρ hp hpt hz]
  refine LinearMap.range_prod_sup_prod_bot_eq_iff.2 ?_
  exact sup_span_conformalHamiltonianVariationsOn_eq_top_of_forall_toW1p_mem
    (ENNReal.one_lt_two.trans hp) hpt hρ.isWeight (hρ.isWeight.isOpen.sdiff hZ.isClosed)
    (hUc.sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (by simp [one_add_one_eq_two])
      hρ.isWeight.isOpen (hZ.isClosed.preimage continuous_subtypeVal)
      (hZ.preimage Subtype.val_injective.injOn).isDiscrete) sdiff_subset
    (measure_mono_null (by simp) (hZ.measure_zero volume)) hJ hJJ hKs hKt hu hM hSc
    inferInstance
    (fun ξ hξ ↦ Submodule.mem_map_of_mem (LinearMap.mem_ker.2 (hev ξ hξ)))
    hO hOne hOU hW

/-- **Finitely many Hamiltonian variations suffice for the operator with evaluation.** Under the
hypotheses of
`range_prod_pointEval_sup_span_conformalHamiltonianVariationsOn_prod_bot_eq`, in the namespace
`TauCeti.SymplecticForm`, there are finitely many smooth variations `δK₁, …, δKₙ` of `K_s`, of
compact support in `W`, with classes `dᵢ` of `-ρ^(-1/2) X_{δKᵢ}(u)` in `Lᵖ(U, ρ ds dt; V)`, such
that the pairs `(D_u ξ + ∑ cᵢ dᵢ, (ξ (z i))ᵢ)` are exactly the pairs `(g, a)` for which `a` agrees
at coinciding points. At the reference map `u = w` this is the spanning hypothesis of
`exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection_prod`, in the same
namespace. -/
theorem exists_hamiltonianVariations_range_prod_pointEval_sup_span_range_prod_bot_eq
    [UniformConvexSpace V] (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hUc : IsPreconnected U) (hz : ∀ i, z i ∈ U)
    (hJ : ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry J) (z, u z))
    (hJJ : ∀ z ∈ U, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Kt) (z, u z)) (hu : ∀ z ∈ U, ContDiffAt ℝ 2 u z)
    (hM : MemLp (ω.floerConformalJetCoeff ρ J Ks Kt u) ∞ (areaMeasure U ρ))
    (hDf : (ω.floerConformalW1pOperator U ρ p J Ks Kt u).range.CoFG)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → V → ℝ) (d : Fin n → Lp V p (areaMeasure U ρ)),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (δK i)) ∧ HasCompactSupport (uncurry (δK i)) ∧
        tsupport (uncurry (δK i)) ⊆ W ∧
        d i =ᵐ[areaMeasure U ρ] fun z ↦ -((√(ρ z))⁻¹ • ω.hamiltonianVectorField (δK i z) (u z))) ∧
      ((ω.floerConformalW1pOperator U ρ p J Ks Kt u).prod (pointEval p hρ z)).range ⊔
        (Submodule.span ℝ (Set.range d)).prod ⊥ =
          (⊤ : Submodule ℝ (Lp V p (areaMeasure U ρ))).prod (LinearMap.funLeft ℝ V z).range := by
  cases nonempty_fintype κ
  have h := range_prod_pointEval_sup_span_conformalHamiltonianVariationsOn_prod_bot_eq hρ hp hpt hUc
    hz hJ hJJ hKs hKt hu hM hDf hO hOne hOU hW
  rw [← range_pointEval hρ hp hpt hz] at h ⊢
  have : FiniteDimensional ℝ
      (Lp V p (areaMeasure U ρ) ⧸ (ω.floerConformalW1pOperator U ρ p J Ks Kt u).range) := hDf
  have : FiniteDimensional ℝ (ConformalSobolev.W1p V U ρ p ⧸ (pointEval p hρ z).ker) :=
    Submodule.CoFG.ker _
  obtain ⟨n, d, hdT, hd⟩ := Submodule.exists_fin_sup_span_range_eq_top
    (LinearMap.range_prod_sup_prod_bot_eq_iff.1 h)
  choose δK hδK using fun i ↦ mem_conformalHamiltonianVariationsOn_iff.1 (hdT i)
  exact ⟨n, δK, d, hδK, LinearMap.range_prod_sup_prod_bot_eq_iff.2 hd⟩

end Linear

/-! ### Local parametric transversality with incidence conditions -/

section Incidence

variable {ι G : Type*} [Fintype κ] [Fintype ι] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] {δK : ι → ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
  {d : ι → Lp V p (areaMeasure U ρ)} {g : (κ → V) → G}

/-- **Local parametric transversality with incidence conditions, for every index.** Let
`2 < p < ∞`, let `ρ` have bounded geometry on `U`, and let the data satisfy the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_perturbedFloerConformalSection_zero`. Let `D_w` be
Fredholm, let the classes `dᵢ` complete the operator `ξ ↦ (D_w ξ, (ξ (z i))ᵢ)` to one of largest
possible range, as in
`exists_hamiltonianVariations_range_prod_pointEval_sup_span_range_prod_bot_eq`, and let the
derivative of `g : V^κ → G` at the values `(w (z i))ᵢ` map the tuples which agree at coinciding
points onto the finite-dimensional space `G`. Suppose that `g` is `Cⁿ` near these values and that
the conformal Floer sections around `w` of `(J, K_s, K_t)` and of every `(J, K_s + δKᵢ, K_t)` are
`Cⁿ`, with `n > max (index D_w - dim G, 0)`. Then there are a neighbourhood `U'` of `(0, 0)` and a
nowhere dense set `N` of weights such that for every `c ∉ N`, every zero `x` of the perturbed
section at `c` with `(x, c) ∈ U'` and `g ((w + x) (z i))ᵢ = g (w (z i))ᵢ` is regular for the
constrained problem: the derivative at `x` of the conformal Floer section of
`(J, K_s + ∑ cᵢ δKᵢ, K_t)`, together with that of the incidence condition, is onto
`Lᵖ(U, ρ ds dt; V) × G`. -/
theorem
    exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection_prod_of_contDiff
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hGs'c : ∀ i, ContinuousOn (uncurry (Gs' i)) (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y, HasFDerivAt
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hFred : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).IsFredholm)
    (hd : ((ω.floerConformalW1pOperator U ρ p J Ks Kt w).prod (pointEval p hρ z)).range ⊔
      (Submodule.span ℝ (Set.range d)).prod ⊥ =
        (⊤ : Submodule ℝ (Lp V p (areaMeasure U ρ))).prod (LinearMap.funLeft ℝ V z).range)
    (hg : (LinearMap.funLeft ℝ V z).range.map (fderiv ℝ g (w ∘ z) : (κ → V) →ₗ[ℝ] G) = ⊤)
    {n : ℕ} (hgn : ContDiffAt ℝ n g (w ∘ z))
    (hS : ContDiff ℝ n (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w))
    (hSs : ∀ i, ContDiff ℝ n
      (ω.floerConformalSection ρ (continuousValue p hρ) J (fun z y ↦ Ks z y + δK i z y) Kt w))
    (hind : ((ω.floerConformalW1pOperator U ρ p J Ks Kt w).index - finrank ℝ G).toNat < n) :
    ∃ U' ∈ 𝓝 (0 : ConformalSobolev.W1p V U ρ p × (ι → ℝ)), ∃ N : Set (ι → ℝ), IsNowhereDense N ∧
      ∀ x c, (x, c) ∈ U' →
        ω.perturbedFloerConformalSection ρ (continuousValue p hρ) J Ks Kt δK w d (x, c) = 0 →
          g (w ∘ z + pointEval p hρ z x) = g (w ∘ z) → c ∉ N →
            Surjective ((fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J
              (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x).prod
                (fderiv ℝ (fun x ↦ g (w ∘ z + pointEval p hρ z x)) x)) := by
  have he := fst_ae_eq_continuousValue (V := V) hρ hp hpt
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hind).ne'
  have hf : ContDiff ℝ n
      (ω.perturbedFloerConformalSection ρ (continuousValue p hρ) J Ks Kt δK w d) :=
    contDiff_perturbedFloerConformalSection_of_contDiff he hU hJc hGc hGsc
      hρ.isWeight.aemeasurable hw hwB hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK hS hSs
  set D := ω.floerConformalW1pOperator U ρ p J Ks Kt w
  -- The incidence condition as a function of the increment, and its derivative at `0`.
  have h0 : w ∘ z + pointEval p hρ z (0 : ConformalSobolev.W1p V U ρ p) = w ∘ z := by simp
  have hev : ContDiff ℝ n (pointEval (V := V) p hρ z) := ContinuousLinearMap.contDiff _
  have hev' : HasFDerivAt (pointEval (V := V) p hρ z) (pointEval p hρ z) 0 :=
    ContinuousLinearMap.hasFDerivAt _
  have hγn : ContDiffAt ℝ n (fun x ↦ g (w ∘ z + pointEval p hρ z x))
      (0 : ConformalSobolev.W1p V U ρ p) :=
    ContDiffAt.comp _ (h0.symm ▸ hgn) (contDiffAt_const.add hev.contDiffAt)
  have hγ : HasFDerivAt (fun x ↦ g (w ∘ z + pointEval p hρ z x))
      ((fderiv ℝ g (w ∘ z)).comp (pointEval p hρ z)) (0 : ConformalSobolev.W1p V U ρ p) :=
    HasFDerivAt.comp _ (h0.symm ▸ (hgn.differentiableAt hn0).hasFDerivAt)
      (hev'.const_add _)
  -- The constrained universal operator is onto: evaluation takes all values agreeing at coinciding
  -- points, and the derivative of `g` maps these onto `G`.
  have htotal : (D.prod ((fderiv ℝ g (w ∘ z)).comp (pointEval p hρ z))).range ⊔
      (Submodule.span ℝ (Set.range d)).prod ⊥ = ⊤ :=
    LinearMap.range_prod_comp_sup_prod_bot_eq_top hd hg
  obtain ⟨U', hU', N, hN, hreg⟩ := exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_prod
    perturbedFloerConformalSection_zero hf.contDiffAt
    (hasStrictFDerivAt_perturbedFloerConformalSection_zero hρ hp hpt hJc hGc hGsc hJ'c hG'c hGs'c
      hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hGs hGs'K hGs'u hKs hδK hXs hXt).hasFDerivAt hγn hγ hFred
    (by rwa [LinearMap.coe_toContinuousLinearMap, Fintype.range_linearCombination]) hind
  refine ⟨U', hU', N, hN, fun x c hxc hzero hxg hcN ↦ ?_⟩
  -- The derivative of the section in the increment at `(x, c)` is that of the perturbed data.
  rw [← fderiv_perturbedFloerConformalSection_comp_inl (hf.differentiable hn0 (x, c))]
  exact hreg x c hxc hzero (hxg.trans (congrArg g h0.symm)) hcN

/-- **Local parametric transversality with incidence conditions, for index at most `dim G`.** Let
`2 < p < ∞`, let `ρ` have bounded geometry on `U`, and let the data satisfy the hypotheses of
`TauCeti.SymplecticForm.hasStrictFDerivAt_perturbedFloerConformalSection_zero`. Let `D_w` be
Fredholm of index at most `dim G`, let the classes `dᵢ` complete the operator
`ξ ↦ (D_w ξ, (ξ (z i))ᵢ)` to one of largest possible range, as in
`exists_hamiltonianVariations_range_prod_pointEval_sup_span_range_prod_bot_eq`, and let
`g : V^κ → G` be `C¹` near the values `(w (z i))ᵢ`, its derivative there mapping the tuples which
agree at coinciding points onto `G`. Then there are a neighbourhood `U'` of `(0, 0)` and a nowhere
dense set `N` of weights such that for every `c ∉ N`, every zero `x` of the perturbed section at `c`
with `(x, c) ∈ U'` and `g ((w + x) (z i))ᵢ = g (w (z i))ᵢ` is regular for the constrained problem.

The constrained problem has index at most `0`, so the smoothness threshold of Smale's theorem holds
with no further regularity hypothesis: this covers rigid configurations, such as a pair of pants of
index `dim G` through `dim G` incidence conditions. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection_prod
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ Set.univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt))
      (U ×ˢ Set.univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ Set.univ))
    (hG'c : ContinuousOn (uncurry G') (U ×ˢ Set.univ))
    (hGs'c : ∀ i, ContinuousOn (uncurry (Gs' i)) (U ×ˢ Set.univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0} {Ls : ι → ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y, HasFDerivAt
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z))
    (hXs : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z)) (w z))
    (hXt : ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z)) (w z))
    (hFred : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).IsFredholm)
    (hd : ((ω.floerConformalW1pOperator U ρ p J Ks Kt w).prod (pointEval p hρ z)).range ⊔
      (Submodule.span ℝ (Set.range d)).prod ⊥ =
        (⊤ : Submodule ℝ (Lp V p (areaMeasure U ρ))).prod (LinearMap.funLeft ℝ V z).range)
    (hg : (LinearMap.funLeft ℝ V z).range.map (fderiv ℝ g (w ∘ z) : (κ → V) →ₗ[ℝ] G) = ⊤)
    (hgn : ContDiffAt ℝ 1 g (w ∘ z))
    (hind : (ω.floerConformalW1pOperator U ρ p J Ks Kt w).index ≤ finrank ℝ G) :
    ∃ U' ∈ 𝓝 (0 : ConformalSobolev.W1p V U ρ p × (ι → ℝ)), ∃ N : Set (ι → ℝ), IsNowhereDense N ∧
      ∀ x c, (x, c) ∈ U' →
        ω.perturbedFloerConformalSection ρ (continuousValue p hρ) J Ks Kt δK w d (x, c) = 0 →
          g (w ∘ z + pointEval p hρ z x) = g (w ∘ z) → c ∉ N →
            Surjective ((fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J
              (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x).prod
                (fderiv ℝ (fun x ↦ g (w ∘ z + pointEval p hρ z x)) x)) := by
  have he := fst_ae_eq_continuousValue (V := V) hρ hp hpt
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isWeight.isOpen.measurableSet
  refine
    exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_floerConformalSection_prod_of_contDiff
    hρ hp hpt hJc hGc hGsc hJ'c hG'c hGs'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hGs hGs'K hGs'u
    hKs hδK hXs hXt hFred hd hg (n := 1) (mod_cast hgn)
    (contDiff_floerConformalSection he hU hJc hGc hJ'c hG'c hρ.isWeight.aemeasurable hw hwB hJC hJ
      hJ'K hJ'u hG hG'K hG'u)
    (fun i ↦ contDiff_floerConformalSection he hU hJc (hGsc i) hJ'c (hGs'c i)
      hρ.isWeight.aemeasurable hw hwB hJC hJ hJ'K hJ'u (hGs i) (hGs'K i) (hGs'u i)) ?_
  rw [Int.toNat_eq_zero.2 (sub_nonpos.2 hind)]
  exact Nat.one_pos

end Incidence

end TauCeti.SymplecticForm
