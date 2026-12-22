/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Limit
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Members of the associativity family breaking at an input end are eventually glued solutions

Associativity of the pair-of-pants product counts the members of the associativity family
`K_τ = TauCeti.Floer.associativityPerturbation H Hout G G' L τ`. They live on spheres with three
input ends at the moving punctures `c_j = associativityCenter f τ j`, of complex scales
`a_j = associativityScale f τ j` for the plumbing factor `f = e^{-2πL} / 4`, and an output end at
`∞`. The domain is the plane `U` minus the centers, with the cylindrical weight
`ρ = TauCeti.Floer.movingEndsWeight c`, and the end `e` is read in the chart
`ψ_e = TauCeti.Floer.movingEndChart c a e`. The one-dimensional moduli spaces of the family break
off Floer cylinders at the ends. This file treats a breaking at the input end `i`, the counterpart
of the breaking at the output end treated in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Limit`.

Let `w_k` be solutions of the Floer equation of `K_τ` on `U` converging to a configuration broken
at the input end `i` at an orbit `x` of `H_i` into a Floer cylinder `v` from `x` to `x₊`, with
gluing parameters `R_k → ∞`: `w_k → u` in `C¹` locally uniformly on `U`, the translates
`w_k(ψ_i(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly, and no energy is lost at the
ends of the `w_k`, whose loops have actions tending to `A(x₊)` along the input end `i`, to the
action of an orbit `y_∞` of `H'_∞(t, y) = -Hout(-t, y)` along the output end, and to that of an
orbit `y_j` of `H_j` along every other input end `j`. Suppose finally that `u` and `v` converge
exponentially in `C¹` to their asymptotic orbits, as Floer solutions with nondegenerate asymptotic
orbits do. This is how a sequence in a one-dimensional moduli space of the family approaches a
boundary point broken at an input end. When `u` and `v` are regular (or, more generally, when the
linearized operators along the pre-glued maps have right inverses bounded uniformly in the gluing
parameter), the `w_k` are then eventually the solutions that the gluing construction attaches to
small kernel elements.

* **The a priori estimate.** For `1 ≤ p < ∞` the orthonormal jets of the differences
  `w_k - w_{R_k}`, for the maps `w_{R_k} = preglueAffineEnd c_i a_i 0 x u v R_k` pre-glued at the
  input end `i`, eventually lie in `Lᵖ(U, ρ ds dt)`, and their `Lᵖ` norms tend to zero. This is
  the estimate at an input end of a sphere with moving input ends applied to the member `τ`, whose
  configuration of centers and scales has nonzero scales, disjoint input discs and centers near `0`
  (`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`). Its
  hypothesis that the ends of the `w_k` solve the end equations holds beyond the height `2` of
  every end, where `K_τ` is `H_e(t) dt` in the chart of the end (in the namespace
  `TauCeti.SymplecticForm`,
  `isComplexLinearMap_perturbedFDeriv_comp_movingEndChart_of_associativity`). The estimate on
  spheres with moving input ends is, in the namespace `TauCeti.SymplecticForm`, `
eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds_of_tendsto
  `.
* **Surjectivity of gluing.** With right inverses of the linearized operators
  `D_{w_R} : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` bounded uniformly in `R`, `p > 2`, the surjectivity
  of gluing at an input end of the associativity family then says that the `w_k` are eventually
  glued solutions. That surjectivity is, in the namespace `TauCeti.SymplecticForm`, `
exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_associativity
  `.
* **Regular pieces.** The uniformly bounded right inverses hold when `u` and `v` are regular, that
  is, when `D_u : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded
  right inverses (in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_associativity`).
  So solutions converging to a configuration broken at an input end with regular pieces are
  eventually glued solutions, with no hypothesis on the operators along the pre-glued maps. Its
  counterpart for existence is, in the namespace `TauCeti.SymplecticForm`,
  `exists_eventually_exists_floerOperator_eq_zero_preglueAffineEnd_of_associativity_of_regular`.

The a priori estimate is in the namespace `TauCeti.SymplecticForm`, the two surjectivity theorems
in its sub-namespace `TauCeti.SymplecticForm.Associativity`, as at the output end. The target is a
symplectic vector space.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `
eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_associativity_of_tendsto
  `: the orthonormal jets of `w_k - w_{R_k}` tend to zero in `Lᵖ(U, ρ ds dt)`.

In the namespace `TauCeti.SymplecticForm.Associativity`:

* `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_tendsto`:
  members of the associativity family converging to a configuration broken at an input end are
  eventually glued solutions, given uniformly bounded right inverses along the pre-glued maps.
* `exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_regular`:
  the same when `u` and `v` are regular, without a hypothesis on the operators along the pre-glued
  maps.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
-/

public section

open Filter Set Topology Function MeasureTheory ContinuousLinearMap TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture TauCeti.ConformalSobolev
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Set (ℝ × V)} {K : Set V} {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

/-- **The a priori estimate near a member of the associativity family broken at an input end.**
Let `L > 2`, let the input Hamiltonians `H j` and the output Hamiltonian `Hout` be of period one
and jointly `C³`, and let `c_j`, `a_j` be the centers and scales of the member `τ`, on the plane
`U` minus the centers with the cylindrical weight `ρ`. Let the structures `J` be, read in the chart
of every end `e`, the family `J_e(t)` beyond the height `R₁`, and let the end data and the compact
set `K` be as in
`TauCeti.SymplecticForm.`
`eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds_of_tendsto`
for the end Hamiltonians `H_j` of the input ends and `H'_∞(t, y) = -Hout(-t, y)` of the output
end: every one-periodic orbit of an end Hamiltonian in `K` is nondegenerate. Let `x`, `x₊` be
orbits of `H_i`, `y_∞` one of `H'_∞` and `y j` one of `H_j` for every input end `j ≠ i`, all in
`K`.

Let `w_k`, `C³` on `U`, solve the Floer equation of the member `K_τ` there, with values in `K`
beyond the height `R₁` of every end, and let `R_k → ∞` be gluing parameters such that the loops of
`w_k` have actions tending to `A(x₊)` along the input end `i`, to `A(y_∞)` along the output end
and to `A(y j)` along every other input end `j`, `w_k → u` in `C¹` locally uniformly on `U`, and
the translates `w_k(ψ_i(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly. Let `u`, `C¹` on
`U`, converge exponentially in `C¹`, read in `ψ_i`, to `x`, read in `φ'_∞`, to `y_∞` and, read in
the chart of every other input end `j`, to `y j`, and let `v`, `C¹` and of period one in `t`,
converge exponentially in `C¹` to `x` as `s → -∞` and to `x₊` as `s → ∞`.

Then for `1 ≤ p < ∞` the orthonormal jets of `w_k - w_{R_k}`, for the maps
`w_{R_k} = preglueAffineEnd c_i a_i 0 x u v R_k` pre-glued at the input end `i`, eventually lie in
`Lᵖ(U, ρ ds dt)`, and their `Lᵖ` norms tend to zero. -/
theorem
eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_associativity_of_tendsto
    (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) (i : Fin 3) (hH : ∀ j, Periodic (H j) 1)
    (hHs : ∀ j, ContDiff ℝ 3 (uncurry (H j))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 3 (uncurry Hout)) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Option (Fin 3) → ℝ → V → AlmostComplexStructure V} (hW : IsOpen W)
    (hJe : ∀ e, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (Je e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJeper : ∀ e, Periodic (Je e) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJet : ∀ e t, ∀ y ∈ K, ω.Tames (Je e t y)) {Λ : Fin 3 → ℝ≥0}
    (hX : ∀ j, LipschitzWith (Λ j) (ω.timeDependentHamiltonianSuspension (H j))) {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout
      (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    (hnd : ∀ j, ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H j t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H j) (hX j) 0 1) (y 0))
    (hndout : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (y t)) t) →
      (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
        (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (y 0))
    {R₁ : ℝ} (hJeq : ∀ e, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) e ζ) = Je e ζ.2)
    {x xp : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H i t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {yout : ℝ → V}
    (hyout : ∀ t, HasDerivAt yout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
    (hyoutper : Periodic yout 1) (hyoutK : ∀ t, yout t ∈ K) {y : Fin 3 → ℝ → V}
    (hy : ∀ j ≠ i, ∀ t, HasDerivAt (y j) (ω.hamiltonianVectorField (H j t) (y j t)) t)
    (hyper : ∀ j ≠ i, Periodic (y j) 1) (hyK : ∀ j ≠ i, ∀ t, y j t ∈ K) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t) - x t‖ +
        ‖fderiv ℝ (u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t) -
            (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (huout : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart inf) (s, t) - yout t‖ +
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t))‖ ≤ C₀ * exp (-(κ₀ * s)))
    (huy : ∀ j ≠ i, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some j)) (s, t) - y j t‖ +
        ‖fderiv ℝ (u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some j)) (s, t) -
            (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H j t) (y j t))‖ ≤
          C₀ * exp (-(κ₀ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C₀ * exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (xp t))‖ ≤
        C₀ * exp (-(κ₀ * s)))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hwF : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
      ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (w k) z = 0)
    (hwK : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      (w k ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) e) ζ ∈ K)
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (H i)
      (fun t ↦ (w k ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H i) xp)))
    (hAwout : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (fun t y ↦ -Hout (-t) y)
      (fun t ↦ (w k ∘ positiveEndChart inf) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (fun t y ↦ -Hout (-t) y) yout)))
    (hAwy : ∀ j ≠ i, ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (H j)
      (fun t ↦ (w k ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some j)) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H j) (y j))))
    (hwu : TendstoLocallyUniformlyOn w u l {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ (w k ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (z + (2 * R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly
      (fun k z ↦ fderiv ℝ
        (w k ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (z + (2 * R k, 0)))
      (fderiv ℝ v) l)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    (∀ᶠ k in l, MemLp
        (orthonormalJet (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
          (w k - preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k))) p
        (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) ∧
      Tendsto (fun k ↦ eLpNorm
        (orthonormalJet (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
          (w k - preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k))) p
        (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) l (𝓝 0) := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- The data of the ends, indexed by the ends of the sphere with moving input ends: the output
  -- end `none`, with the end Hamiltonian `H'_∞(t, y) = -Hout(-t, y)`, and the input ends `some j`.
  have hHe (e : Option (Fin 3)) :
      ContDiff ℝ 3 (uncurry (e.elim (fun t y ↦ -Hout (-t) y) H)) ∧
        Periodic (e.elim (fun t y ↦ -Hout (-t) y) H) 1 := by
    cases e with
    | none =>
      refine ⟨hHouts.uncurry_neg_comp_neg, ?_⟩
      have h := periodic_positiveEndHamiltonian (H := fun _ ↦ Hout) (q := inf) hHout
      rwa [positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf] at h
    | some j => exact ⟨hHs j, hH j⟩
  have hXe (e : Option (Fin 3)) : LipschitzWith (e.elim Λout Λ)
      (ω.timeDependentHamiltonianSuspension (e.elim (fun t y ↦ -Hout (-t) y) H)) := by
    cases e with
    | none => exact hXout
    | some j => exact hX j
  -- The ends other than the broken input end `i` are the output end `none` and the input ends
  -- `some j` with `j ≠ i`.
  have hother {P : Option (Fin 3) → Prop} (h₀ : P none) (h : ∀ j ≠ i, P (some j))
      (e : Option (Fin 3)) (he : e ≠ some i) : P e := by
    cases e with
    | none => exact h₀
    | some j => exact h j fun hj ↦ he (congrArg some hj)
  -- The ends of the `w_k` solve the end equations, so the a priori estimate on the sphere with
  -- moving input ends applies.
  exact
  eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_movingEnds_of_tendsto
    i ha hsep hout (H := fun e ↦ e.elim (fun t y ↦ -Hout (-t) y) H) (J := Je)
    (fun e ↦ (hHe e).1) (fun e ↦ (hHe e).2) hW hJe hJeper hK hKW hJet hXe
    (fun e ↦ by
      cases e with
      | none => exact hndout
      | some j => exact hnd j)
    hx hxper hxK hxp hxpper hxpK (y := fun e ↦ e.elim yout y) (hother hyout hy)
    (hother hyoutper hyper) (hother hyoutK hyK) hu hv hvp hκ₀ hux
    (hother (by rw [movingEndChart_none]; exact huout) huy) hvx hvxp hR hw (R₁ := max R₁ 2)
    (fun e k ζ hζ ↦ hwK e k ζ ((le_max_left _ _).trans hζ))
    (fun e k ζ hζ ↦ isComplexLinearMap_perturbedFDeriv_comp_movingEndChart_of_associativity ω hL
      τ hH (fun j ↦ (hHs j).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) e (hJeq e)
      ((hw k).of_le (by norm_num)) (hwF k) hζ)
    hAwxp (hother (by rw [movingEndChart_none]; exact hAwout) hAwy) hwu hdwu hwv hdwv p hpt

namespace Associativity

/-! ### Surjectivity of gluing at an input end -/

section Surjectivity

variable (ω : SymplecticForm V) (τ : ℝ) (i : Fin 3) (hH : ∀ j, Periodic (H j) 1)
  (hHs : ∀ j, ContDiff ℝ 3 (uncurry (H j))) (hHout : Periodic Hout 1)
  (hHouts : ContDiff ℝ 3 (uncurry Hout)) {J : ℝ × ℝ → V → AlmostComplexStructure V}
  {Je : Option (Fin 3) → ℝ → V → AlmostComplexStructure V} (hW : IsOpen W)
  (hJe : ∀ e, ContDiffOn ℝ 2
    (fun p : ℝ × V ↦ (Je e p.1 p.2).toLinearMap.toContinuousLinearMap) W)
  (hJeper : ∀ e, Periodic (Je e) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
  (hJet : ∀ e t, ∀ y ∈ K, ω.Tames (Je e t y)) {Λ : Fin 3 → ℝ≥0}
  (hX : ∀ j, LipschitzWith (Λ j) (ω.timeDependentHamiltonianSuspension (H j))) {Λout : ℝ≥0}
  (hXout : LipschitzWith Λout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
  (hnd : ∀ j, ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H j t) (y t)) t) → (∀ t, y t ∈ K) →
    IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H j) (hX j) 0 1) (y 0))
  (hndout : ∀ y : ℝ → V, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (y t)) t) →
    (∀ t, y t ∈ K) → IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (y 0))
  {R₁ : ℝ} (hJeq : ∀ e, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
    J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) e ζ) = Je e ζ.2)
  {x xp : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
  (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H i t) (xp t)) t)
  (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {yout : ℝ → V}
  (hyout : ∀ t, HasDerivAt yout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t)) t)
  (hyoutper : Periodic yout 1) (hyoutK : ∀ t, yout t ∈ K) {y : Fin 3 → ℝ → V}
  (hy : ∀ j ≠ i, ∀ t, HasDerivAt (y j) (ω.hamiltonianVectorField (H j t) (y j t)) t)
  (hyper : ∀ j ≠ i, Periodic (y j) 1) (hyK : ∀ j ≠ i, ∀ t, y j t ∈ K) {u v : ℝ × ℝ → V}
  (hu : ContDiffOn ℝ 2 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
  (huF : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u z = 0)
  (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
  (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je (some i) p.2 y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
  {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
  (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖(u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t) - x t‖ +
      ‖fderiv ℝ (u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C₀ * exp (-(κ₀ * s)))
  (huout : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖(u ∘ positiveEndChart inf) (s, t) - yout t‖ +
    ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
      (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (yout t))‖ ≤ C₀ * exp (-(κ₀ * s)))
  (huy : ∀ j ≠ i, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖(u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some j)) (s, t) - y j t‖ +
      ‖fderiv ℝ (u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some j)) (s, t) -
          (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H j t) (y j t))‖ ≤
        C₀ * exp (-(κ₀ * s)))
  (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
    ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
      C₀ * exp (κ₀ * s))
  (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
    ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (xp t))‖ ≤
      C₀ * exp (-(κ₀ * s)))
  {B : ℝ} (huB : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
    ‖(√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
      fderiv ℝ u z‖ ≤ B)
  (hvB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hpt : p ≠ ∞)
  {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V}
  (hJ'c : ContinuousOn (uncurry J') ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ))
  (hG'c : ContinuousOn (uncurry G'') ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ))
  {CJ : ℝ} {KJ M N P : ℝ≥0}
  (hJC : ∀ z y, ‖(J z y).toLinearMap.toContinuousLinearMap‖ ≤ CJ)
  (hJ : ∀ z y, HasFDerivAt (fun y ↦ (J z y).toLinearMap.toContinuousLinearMap) (J' z y) y)
  (hJ'K : ∀ z y, ‖J' z y‖ ≤ KJ) (hJ'L : ∀ z, LipschitzWith N (J' z))
  (hGd : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder
    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I) z)
    (G'' z y) y)
  (hG'K : ∀ z y, ‖G'' z y‖ ≤ M) (hG'L : ∀ z, LipschitzWith P (G'' z))
  (hKs : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
    (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)) y)
  (hKt : ∀ z y, DifferentiableAt ℝ (ω.hamiltonianVectorField
    (fun y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
      Complex.I)) y)
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
  (hR : Tendsto R l atTop)
  (hw : ∀ k, ContDiffOn ℝ 3 (w k) {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
  (hwF : ∀ k, ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j},
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      (w k) z = 0)
  (hwK : ∀ e k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
    (w k ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) e) ζ ∈ K)
  (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (H i)
    (fun t ↦ (w k ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t))) atTop
    (𝓝 (ω.hamiltonianAction (H i) xp)))
  (hAwout : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (fun t y ↦ -Hout (-t) y)
    (fun t ↦ (w k ∘ positiveEndChart inf) (s, t))) atTop
    (𝓝 (ω.hamiltonianAction (fun t y ↦ -Hout (-t) y) yout)))
  (hAwy : ∀ j ≠ i, ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (H j)
    (fun t ↦ (w k ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some j)) (s, t))) atTop
    (𝓝 (ω.hamiltonianAction (H j) (y j))))
  (hwu : TendstoLocallyUniformlyOn w u l {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
  (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
    {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
  (hwv : TendstoLocallyUniformly
    (fun k z ↦ (w k ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (z + (2 * R k, 0))) v l)
  (hdwv : TendstoLocallyUniformly
    (fun k z ↦ fderiv ℝ (w k ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (z + (2 * R k, 0)))
    (fderiv ℝ v) l)

include hH hHs hHout hHouts hW hJe hJeper hK hKW hJet hnd hndout hJeq hx hxper hxK hxp hxpper
  hxpK hyout hyoutper hyoutK hy hyper hyK hu huF hv hvp hvF hκ₀ hux huout huy hvx hvxp huB hvB hp
  hpt hJ'c hG'c hJC hJ hJ'K hJ'L hGd hG'K hG'L hKs hKt hR hw hwF hwK hAwxp hAwout hAwy hwu hdwu hwv
  hdwv

/-- **Members of the associativity family converging to a configuration broken at an input end
are glued solutions.** Let `L > 2` and let the end data, the compact set `K`, the orbits `x`, `x₊`
of `H_i`, `y_∞` of `H'_∞(t, y) = -Hout(-t, y)` and `y j` of `H_j` for `j ≠ i`, and the maps `w_k`,
`C³` on the plane `U` minus the centers, with gluing parameters `R_k → ∞`, be as in the a priori
estimate at the input end `i` (`TauCeti.SymplecticForm.` `
eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_associativity_of_tendsto
`): the `w_k` solve the Floer equation of the member `K_τ` of the associativity family on `U`, with
values in `K` beyond the height `R₁` of every end, their loops have actions tending to those of the
asymptotic orbits along every end, `w_k → u` in `C¹` locally uniformly on `U`, and the translates
`w_k(ψ_i(s + 2R_k, t))` converge to `v` in `C¹` locally uniformly. Let `u`, `C²` on `U` and
solving the Floer equation of `K_τ` there, and `v`, a `C²` Floer cylinder of the end data
`(J_i, H_i)` breaking off at the input end `i`, converge exponentially in `C¹` to their asymptotic
orbits, and assume the further hypotheses of the surjectivity of gluing at the input end `i`
(`TauCeti.SymplecticForm.` `
exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_associativity
`), among them right inverses of the linearized operators `D_{w_R}` along the pre-glued maps
`w_R = preglueAffineEnd c_i a_i 0 x u v R`, of norm at most `C₁` for every large `R`.

Then there is `r > 0`, the radius of the local surjectivity of gluing, such that for every `ε > 0`
and every large `k` the following holds for some right inverse `Q` of `D_{w_{R_k}}` of norm at
most `C₁`. The class `ξ ∈ W^{1,p}_0(U)` of the orthonormal jet of `w_k - w_{R_k}` has norm at most
`ε`, its kernel component `ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the
Floer equation of `K_τ` in the orthonormal frame, and `ξ` is the only such solution of norm at most
`r` with that kernel component. For `ε ≤ r / 2`, `w_k` is thus the solution that the gluing
construction attaches to a kernel element of norm at most `r / 2`. -/
theorem
exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_tendsto
    (hL : 2 < L)
    (hJic : Continuous (uncurry fun t y ↦ (Je (some i) t y).toLinearMap.toContinuousLinearMap))
    (hJc : ContinuousOn (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)))
      ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ))
    {C₁ : ℝ}
    (hQ : ∀ᶠ R in atTop, ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ j,
          Complex.equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
        W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
      (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)).comp Q =
            ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
          W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
        (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              y Complex.I)
            (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k))).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
          (ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
              Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
              =ᵐ[areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))]
            orthonormalJet
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
              (w k - preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j,
                Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k)) ξ)‖ ≤
            ε ∧
          (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
            (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                  fderiv ℝ (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)
                      zero x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                  (movingEndsWeight
                    (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1 +
              (J z (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k) z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z)).toLinearMap
                ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
                    z))⁻¹ •
                      fderiv ℝ
                        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)
                          zero x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                    (movingEndsWeight
                      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.2) +
              ω.floerConformalZerothOrder
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k) z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z) = 0) ∧
          ∀ η : W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
            ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
              (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                    fderiv ℝ
                      (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)
                        zero x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                    (movingEndsWeight
                      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1 +
                (J z (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k) z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight _) η z)).toLinearMap
                  ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
                      z))⁻¹ •
                        fderiv ℝ
                          (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)
                            zero x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                      Complex.equivRealProdCLM.symm z ≠
                        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                      (movingEndsWeight
                        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.2) +
                ω.floerConformalZerothOrder
                  (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ associativityPerturbation H Hout G G' L τ
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ associativityPerturbation H Hout G G' L τ
                    (Complex.equivRealProdCLM.symm z) y Complex.I) z
                  (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k) z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight _) η z) = 0) →
            η - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k)) ξ) →
            η = ξ := by
  -- The jets of `w_k - w_{R_k}` tend to zero in `Lᵖ`.
  obtain ⟨hwj, hwlim⟩ := (
eventually_memLp_and_tendsto_eLpNorm_orthonormalJet_sub_preglueAffineEnd_of_associativity_of_tendsto
      ω hL τ i hH hHs hHout hHouts hW hJe hJeper hK hKW hJet hX hXout hnd hndout hJeq hx hxper hxK
      hxp hxpper hxpK hyout hyoutper hyoutK hy hyper hyK (hu.of_le one_le_two)
      (hv.of_le one_le_two) hvp hκ₀ hux huout huy hvx hvxp hR hw hwF hwK hAwxp hAwout hAwy hwu hdwu
      hwv hdwv p hpt)
  -- The convergence of `u` and `v` splits into that of the values and of the derivatives.
  exact (
exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_associativity
      ω hL τ i (hH i) ((hHs i).of_le (by norm_num)) hJic (hJeq (some i)) hx hxper hu huF hv hvp hvF
      hκ₀
      (hux.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _))
      (hux.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _))
      huB hvB hp hpt hJc hGc hJ'c hG'c hJC hJ hJ'K hJ'L hGd hG'K hG'L hKs hKt hQ hR
      (fun k ↦ (hw k).of_le (by norm_num)) hwF hwj hwlim)

section Regular

variable
  (hM : MemLp (ω.floerConformalJetCoeff
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}))
  {Qu : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
    W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p}
  (hQu : (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
    u).comp Qu = ContinuousLinearMap.id ℝ _)
  {Qv : Lp V p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
  (hQv : (ω.floerSobolevOperator p
    (fun p y ↦ (Je (some i) p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
    (fun p ↦ H i p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)

include hM hQu hQv

/-- **Members of the associativity family converging to a configuration broken at an input end
are glued solutions, for regular pieces.** Under the hypotheses of
`exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_tendsto`,
with `L > 4`, the neck Hamiltonians `G`, `G'` of period one and jointly `C²`, the structures
`J_i(t)` of the input end `i` of class `C¹`, the structures `J` of class `C¹` on `U`, and
essentially bounded coefficients of the linearized operators along `u` and `v`, suppose instead of
uniformly bounded right inverses along the pre-glued maps `w_R = preglueAffineEnd c_i a_i 0 x u v R`
that `u` and `v` are regular: the linearized operators `D_u : W^{1,p}_0(U) → Lᵖ(U, ρ ds dt)` of the
cylindrical metric and `D_v : W^{1,p}(ℝ × S¹) → Lᵖ` have bounded right inverses.

Then there are `C₁` and `r > 0` such that for every `ε > 0` and every large `k` the following holds
for some right inverse `Q` of `D_{w_{R_k}}` of norm at most `C₁`. The class `ξ ∈ W^{1,p}_0(U)` of
the orthonormal jet of `w_k - w_{R_k}` has norm at most `ε`, its kernel component
`ξ - Q (D_{w_{R_k}} ξ)` has norm at most `ε`, `w_{R_k} + ξ` solves the Floer equation of `K_τ` in
the orthonormal frame, and `ξ` is the only such solution of norm at most `r` with that kernel
component. For `ε ≤ r / 2`, `w_k` is thus the solution that the gluing construction attaches to a
kernel element of norm at most `r / 2`. The right inverses along `w_R` are those of
`TauCeti.SymplecticForm.`
`exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_associativity`. -/
theorem
exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_regular
    (hL : 4 < L) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G)) (hG' : Periodic G' 1)
    (hG's : ContDiff ℝ 2 (uncurry G'))
    (hJic : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je (some i) p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ₁ : ContDiffOn ℝ 1 (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ))
    {Bv : ℝ}
    (hvBv : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je (some i) p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v ζ‖ ≤ Bv) :
    ∃ C₁ r : ℝ, 0 < r ∧ ∀ ε > 0, ∀ᶠ k in l,
      ∃ Q : Lp V p (areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) →L[ℝ]
          W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
        (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              y Complex.I)
            (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k))).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C₁ ∧
        ∃ ξ : W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
          (ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
              Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))))
              =ᵐ[areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))]
            orthonormalJet
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
              (w k - preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k)) ∧
          ‖ξ‖ ≤ ε ∧
          ‖ξ - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j,
                Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦
                associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k)) ξ)‖ ≤
            ε ∧
          (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
            (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                  fderiv ℝ (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)
                      zero x u v (R k)) z (1, 0) +
                ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                  (movingEndsWeight
                    (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1 +
              (J z (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k) z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z)).toLinearMap
                ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
                    z))⁻¹ •
                      fderiv ℝ
                        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)
                          zero x u v (R k)) z (0, 1) +
                  ((ξ : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                    (movingEndsWeight
                      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.2) +
              ω.floerConformalZerothOrder
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y Complex.I) z
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k) z +
                  continuousValue p (hasBoundedGeometry_movingEndsWeight _) ξ z) = 0) ∧
          ∀ η : W1p V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p,
            ‖η‖ ≤ r →
            (∀ᵐ z ∂(areaMeasure {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))),
              (√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ) z))⁻¹ •
                    fderiv ℝ
                      (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)
                        zero x u v (R k)) z (1, 0) +
                  ((η : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                    Complex.equivRealProdCLM.symm z ≠
                      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                    (movingEndsWeight
                      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.1 +
                (J z (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k) z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight _) η z)).toLinearMap
                  ((√(movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
                      z))⁻¹ •
                        fderiv ℝ
                          (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i)
                            zero x u v (R k)) z (0, 1) +
                    ((η : Lp (V × V × V) p (areaMeasure {z : ℝ × ℝ | ∀ j,
                      Complex.equivRealProdCLM.symm z ≠
                        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                      (movingEndsWeight
                        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))) z).2.2) +
                ω.floerConformalZerothOrder
                  (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                  (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z y ↦ associativityPerturbation H Hout G G' L τ
                    (Complex.equivRealProdCLM.symm z) y 1)
                  (fun z y ↦ associativityPerturbation H Hout G G' L τ
                    (Complex.equivRealProdCLM.symm z) y Complex.I) z
                  (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                      (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k) z +
                    continuousValue p (hasBoundedGeometry_movingEndsWeight _) η z) = 0) →
            η - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k)) η) =
              ξ - Q (ω.floerConformalW1pOperator {z : ℝ × ℝ | ∀ j,
                  Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)) p
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                    (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v (R k)) ξ) →
            η = ξ := by
  have hU := isWeight_movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
  -- The associativity datum is of class `C²` off the centers.
  have hK₂ (a : ℂ) : ContDiffOn ℝ 2 (uncurry fun z y ↦
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y a)
      ({z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j} ×ˢ univ) := fun q hq ↦
    (contDiffAt_uncurry_associativityPerturbation (n := 2) hH (fun j ↦ (hHs j).of_le (by norm_num))
      hHout (hHouts.of_le (by norm_num)) hG hGs hG' hG's hL hq.1 q.2 a).contDiffWithinAt
  -- Beyond the height `2` of the input end `i` the chart misses the centers, where `u` solves the
  -- Floer equation.
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  have hmem {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) :=
    movingEndChart_mem_of_one_lt (e := some i) (fun j _ ↦ ha j) hsep hout
      (one_lt_two.trans_le hζ)
  -- The regular pieces give uniformly bounded right inverses along the pre-glued maps.
  obtain ⟨C₁, hQ⟩ :=
    exists_eventually_exists_rightInverse_floerConformalW1pOperator_preglueAffineEnd_associativity
      ω hL τ i hH (fun j ↦ (hHs j).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG hGs
      hG' hG's hJic
      (fun z hz y ↦ hJ₁.contDiffAt (prod_mem_nhds (hU.isOpen.mem_nhds hz) univ_mem))
      (R₁ := max R₁ 2) (fun ζ hζ ↦ hJeq (some i) ζ ((le_max_left _ _).trans hζ))
      hx hxper (hu.of_le one_le_two)
      (fun ζ hζ ↦ (ω.floerOperator_eq_zero_iff J _ _ u _).1
        (huF _ (hmem ((le_max_right _ _).trans hζ))))
      (hv.of_le one_le_two) hvp hvF hvBv hκ₀
      (hux.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _))
      (hux.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_left (hs t ht) (norm_nonneg _))
      (hvx.mono fun s hs t ht ↦ le_of_add_le_of_nonneg_right (hs t ht) (norm_nonneg _))
      hM hp.le hpt hQu hQv
  exact ⟨C₁,
    exists_pos_eventually_exists_rightInverse_ae_eq_orthonormalJet_sub_preglueAffineEnd_of_tendsto
      ω τ i hH hHs hHout hHouts hW hJe hJeper hK hKW hJet hX hXout hnd hndout hJeq hx hxper hxK hxp
      hxpper hxpK hyout hyoutper hyoutK hy hyper hyK hu huF hv hvp hvF hκ₀ hux huout huy hvx hvxp
      huB hvB hp hpt hJ'c hG'c hJC hJ hJ'K hJ'L hGd hG'K hG'L hKs hKt hR hw hwF hwK hAwxp hAwout
      hAwy hwu hdwu hwv hdwv (by linarith) hJic.continuous hJ₁.continuousOn
      (ω.continuousOn_floerConformalZerothOrder hU.continuousOn hU.pos
        (ω.contDiffOn_uncurry_floerZerothOrder hU.isOpen hJ₁ (hK₂ 1) (hK₂ Complex.I)).continuousOn)
      hQ⟩

end Regular

end Surjectivity

end Associativity

end TauCeti.SymplecticForm
