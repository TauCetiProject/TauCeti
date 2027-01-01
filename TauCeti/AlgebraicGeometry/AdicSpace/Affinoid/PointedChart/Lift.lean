/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.PointedChart.Basic
public import TauCeti.RingTheory.Huber.StandardEtale.Basic
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.ApproximateZero
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.TateSeries.Eval

/-!
# Lifting field-valued points of étale algebras to affinoid neighbourhoods

Let `(C, C⁺)` be a standard étale algebra over a complete Hausdorff Tate pair `(A, A⁺)`, let
`(R, R⁺)` be a sheafy pair over `(A, A⁺)`, and let `ε` be a point of `(R, R⁺)` with values in a
complete Hausdorff field `L` at which the image of `R` generates a dense subfield. An `L`-valued
point of `C` over `ε` is a zero in `L` of the equations of `C`. It is approximated by a tuple of
fractions of elements of `R`, which is an approximate zero over an affinoid neighbourhood of `ε`;
Newton's method turns it into a zero there. So the point extends to a morphism from `(C, C⁺)` to an
affinoid neighbourhood of `ε`, and the extension is unique on a small enough neighbourhood.
Uniqueness does not need the image of `R` to generate a dense subfield.

## Main results

* `TauCeti.AdicSpace.PointedChart.exists_hom_point_comp_eq`: existence of the extension.
* `TauCeti.AdicSpace.PointedChart.exists_hom_comp_eq`: its uniqueness on a neighbourhood.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §8.2, Lemma 8.2.17.
-/

public section

open Topology Filter

namespace TauCeti.AdicSpace

open Huber PreAdicSpace

universe u

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A] {Aplus : Pair A} {ϖ : A}
  {C : Type*} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [Algebra A C] {Cplus : Pair C}
  {L : Type u} [Field L] [UniformSpace L] [IsUniformAddGroup L] [IsTopologicalDivisionRing L]
  [IsHuberRing L] [CompleteSpace L] [T2Space L] {V : Pair L}

omit [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
  [T2Space A] in
/-- **Approximating a zero.** Let `A` be a Tate ring, `L` a complete Hausdorff field and `φ : A → L`
continuous. Let `x` be a zero in `L⁺` of a system of restricted series over `A`, at which the
Jacobian determinant does not vanish. In a given dense subset of `L`, there are points `t` which are
close enough to `x` for Newton's method to apply at `t` and to lead back to `x`. -/
private theorem exists_approximation [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    {φ : A →+* L} (hφ : Continuous φ) (hϖ : IsPseudoUniformizer ϖ)
    {N : ℕ} {G : Fin N → tateSeries N A} {x : Fin N → L} (hx : ∀ i, x i ∈ V.plus)
    (hx0 : ∀ i, weightedEval φ x (G i : MvPowerSeries (Fin N) A) = 0)
    (hJ : weightedEval φ x (tateSeries.jacobian G : MvPowerSeries (Fin N) A) ≠ 0)
    {D : Set L} (hD : Dense D) :
    ∃ (k : ℕ) (t : Fin N → L), (∀ i, t i ∈ D) ∧ (∀ i, t i ∈ V.plus) ∧
      (∀ i, (x i - t i) / φ ϖ ^ (k + 1) ∈ V.plus) ∧
      weightedEval φ t (tateSeries.jacobian G : MvPowerSeries (Fin N) A) ≠ 0 ∧
      φ ϖ ^ k / weightedEval φ t (tateSeries.jacobian G : MvPowerSeries (Fin N) A) ∈ V.plus ∧
      ∀ i, weightedEval φ t (G i : MvPowerSeries (Fin N) A) / φ ϖ ^ (2 * k + 1) ∈ V.plus := by
  have hV := V.isRingOfIntegralElements.isOpen
  have hxb (i) := V.isRingOfIntegralElements.isPowerBounded_of_mem (hx i)
  have hJc := continuousAt_weightedEval_tateSeries hφ (tateSeries.jacobian G) hxb
  obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
    (hϖ.map hφ).isTopologicallyNilpotent (hV.mem_nhds (zero_mem _))
    (weightedEval φ x (tateSeries.jacobian G : MvPowerSeries (Fin N) A))⁻¹
  have hplus : ∀ᶠ t in 𝓝 x, ∀ i, t i ∈ V.plus := eventually_all.mpr fun i ↦
    (continuous_apply i).continuousAt.eventually_mem (hV.mem_nhds (hx i))
  have hsub : ∀ᶠ t in 𝓝 x, ∀ i, (x i - t i) / φ ϖ ^ (k + 1) ∈ V.plus :=
    eventually_all.mpr fun i ↦ by
      have : Continuous fun t : Fin N → L ↦ (x i - t i) / φ ϖ ^ (k + 1) := by fun_prop
      exact this.continuousAt.eventually_mem (hV.mem_nhds (by simp))
  have hJV : ∀ᶠ t in 𝓝 x,
      φ ϖ ^ k / weightedEval φ t (tateSeries.jacobian G : MvPowerSeries (Fin N) A) ∈ V.plus :=
    (continuousAt_const.div hJc hJ).eventually_mem
      (hV.mem_nhds (by simpa [div_eq_inv_mul] using hk))
  have hGV : ∀ᶠ t in 𝓝 x, ∀ i,
      weightedEval φ t (G i : MvPowerSeries (Fin N) A) / φ ϖ ^ (2 * k + 1) ∈ V.plus :=
    eventually_all.mpr fun i ↦
      ((continuousAt_weightedEval_tateSeries hφ (G i) hxb).div_const _).eventually_mem
        (hV.mem_nhds (by simp [hx0 i]))
  have hDx : ∃ᶠ t in 𝓝 x, t ∈ Set.univ.pi fun _ : Fin N ↦ D :=
    mem_closure_iff_frequently.mp (dense_pi Set.univ (fun _ _ ↦ hD) x)
  obtain ⟨t, htD, h1, h2, h3, h4, h5⟩ := (hDx.and_eventually
    (hplus.and (hsub.and ((hJc.eventually_ne hJ).and (hJV.and hGV))))).exists
  exact ⟨k, t, fun i ↦ htD i trivial, h1, h2, h3, h4, h5⟩

section Zeros

variable {W : Type*} [CommRing W] [UniformSpace W] [IsUniformAddGroup W] [IsTopologicalRing W]
  [IsHuberRing W] [CompleteSpace W] [T2Space W] {Wplus : Pair W}

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [T2Space W] [IsUniformAddGroup L]
  [CompleteSpace L] in
/-- Morphisms of Huber pairs out of a complete Hausdorff pair commute with the evaluation of
restricted series over a Tate ring at integral elements. -/
private theorem map_weightedEval (g : Wplus.Hom V) (y : Aplus.Hom Wplus) {N : ℕ} {t : Fin N → W}
    (ht : ∀ i, t i ∈ Wplus.plus) (f : tateSeries N A) :
    g.toRingHom (weightedEval y.toRingHom t (f : MvPowerSeries (Fin N) A)) =
      weightedEval (g.comp y).toRingHom (fun i ↦ g.toRingHom (t i))
        (f : MvPowerSeries (Fin N) A) := by
  rw [Pair.Hom.toRingHom_comp]
  exact map_weightedEval_tateSeries_comp y.continuous_toRingHom g.continuous_toRingHom
    (fun i ↦ Wplus.isRingOfIntegralElements.isPowerBounded_of_mem (ht i)) f

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
/-- **Lifting a zero from an approximation.** Let `x` be a zero in `L` of a system `G` of restricted
series, with coefficients in a ring of definition of the Tate ring `A`, let `η` be an
`(L, L⁺)`-valued point of a complete Hausdorff pair `(W, W⁺)` over `(A, A⁺)`, and let `t` be a tuple
in `W⁺` which is an approximate zero of `G` and whose image under `η` is close to `x`. Then `x` is
the image of a zero of `G` in `W⁺`. -/
private theorem exists_zero_of_approximate_zero (hϖ : IsPseudoUniformizer ϖ)
    {P : PairOfDefinition A} {N : ℕ} {G : Fin N → tateSeries N A}
    (hG : ∀ i, G i ∈ tateSeriesPlus N A P.ringOfDefinition) (y : Aplus.Hom Wplus) (η : Wplus.Hom V)
    {x : Fin N → L}
    (hx0 : ∀ i, weightedEval (η.comp y).toRingHom x (G i : MvPowerSeries (Fin N) A) = 0)
    {k : ℕ} {t r : Fin N → W} {j : W} (ht : ∀ i, t i ∈ Wplus.plus) (hj : j ∈ Wplus.plus)
    (hr : ∀ i, r i ∈ Wplus.plus)
    (hxt : ∀ i, (x i - η.toRingHom (t i)) / (η.comp y).toRingHom ϖ ^ (k + 1) ∈ V.plus)
    (hJ : j * weightedEval y.toRingHom t (tateSeries.jacobian G : MvPowerSeries (Fin N) A) =
      y.toRingHom ϖ ^ k)
    (hGt : ∀ i, weightedEval y.toRingHom t (G i : MvPowerSeries (Fin N) A) =
      y.toRingHom ϖ ^ (2 * k + 1) * r i) :
    ∃ v : Fin N → W, (∀ i, v i ∈ Wplus.plus) ∧
      (∀ i, weightedEval y.toRingHom v (G i : MvPowerSeries (Fin N) A) = 0) ∧
        ∀ i, η.toRingHom (v i) = x i := by
  have hy := y.continuous_toRingHom
  have : IsTateRing W := .of_continuous hy
  have hb {a : W} (ha : a ∈ Wplus.plus) : IsPowerBounded a :=
    Wplus.isRingOfIntegralElements.isPowerBounded_of_mem ha
  have hbV {a : L} (ha : a ∈ V.plus) : IsPowerBounded a :=
    V.isRingOfIntegralElements.isPowerBounded_of_mem ha
  obtain ⟨s, hs, hs0⟩ := exists_weightedEval_tateSeries_eq_zero hy hϖ hG (fun i ↦ hb (ht i))
    (hb hj) (Nat.le_refl (2 * k + 1)) hJ (fun i ↦ hb (hr i)) hGt
  rw [show 2 * k + 1 - k = k + 1 by omega] at hs0
  let v (i) := t i + y.toRingHom ϖ ^ (k + 1) * s i
  have hv (i) : v i ∈ Wplus.plus := add_mem (ht i) <|
    Wplus.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent <| by
      rw [mul_comm]
      exact (hs i).isTopologicallyNilpotent_mul
        ((hϖ.map hy).isTopologicallyNilpotent.pow k.succ_ne_zero)
  refine ⟨v, hv, hs0, congrFun ?_⟩
  refine eq_of_weightedEval_tateSeries_eq_zero (k := k) (d := η.toRingHom j)
    (r := fun i ↦ η.toRingHom (s i))
    (s := fun i ↦ (x i - η.toRingHom (t i)) / (η.comp y).toRingHom ϖ ^ (k + 1))
    (η.comp y).continuous_toRingHom hϖ hG (fun i ↦ hbV (η.map_mem_plus _ (ht i)))
    (hbV (η.map_mem_plus _ hj)) ?_
    (fun i ↦ (hs i).map_of_isTateRing η.continuous_toRingHom.continuousAt)
    (fun i ↦ hbV (hxt i)) (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) hx0
  · rw [← map_weightedEval η y ht, ← map_mul, hJ, map_pow,
      Pair.Hom.toRingHom_comp, RingHom.comp_apply]
  · simp only [v, map_add, map_mul, map_pow, Pair.Hom.toRingHom_comp, RingHom.comp_apply]
  · rw [mul_div_cancel₀ _ (pow_ne_zero _ (hϖ.isUnit.map _).ne_zero), add_sub_cancel]
  · rw [← map_weightedEval η y hv, hs0 i, map_zero]

end Zeros

namespace PointedChart

variable {R : Type u} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]

section Tate

variable [IsTateRing R] {T : Pair R} {ε : T.Hom V}

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
/-- **Realising an approximate zero on a neighbourhood.** Let `A` and `R` be Tate rings, `(R, R⁺)` a
sheafy pair and `L` a complete Hausdorff field. Let `x` be a zero in `L⁺` of a system of restricted
series over `A`, at which the Jacobian determinant does not vanish, let `(A, A⁺) → (R, R⁺)` be a
morphism and `ε` a point of `(R, R⁺)` at which the image of `R` generates a dense subfield of `L`.
On an affinoid neighbourhood of `ε` there is an approximate zero of the system which is close to `x`
at `ε`. -/
private theorem exists_approximate_zero (hT : IsSheafyForEveryPresentation T.plus)
    (hε : Dense (Subfield.closure (Set.range ε.toRingHom) : Set L)) (z : Aplus.Hom T)
    (hϖ : IsPseudoUniformizer ϖ) {N : ℕ} {G : Fin N → tateSeries N A} {x : Fin N → L}
    (hx : ∀ i, x i ∈ V.plus)
    (hx0 : ∀ i, weightedEval (ε.comp z).toRingHom x (G i : MvPowerSeries (Fin N) A) = 0)
    (hJ : weightedEval (ε.comp z).toRingHom x
      (tateSeries.jacobian G : MvPowerSeries (Fin N) A) ≠ 0) :
    ∃ (c : PointedChart hT ε) (k : ℕ) (t r : Fin N → c.Ring) (j : c.Ring),
      (∀ i, t i ∈ c.pair.plus) ∧ j ∈ c.pair.plus ∧ (∀ i, r i ∈ c.pair.plus) ∧
      (∀ i, (x i - c.point.toRingHom (t i)) / (ε.comp z).toRingHom ϖ ^ (k + 1) ∈ V.plus) ∧
      j * weightedEval (c.hom.comp z).toRingHom t
        (tateSeries.jacobian G : MvPowerSeries (Fin N) A) = (c.hom.comp z).toRingHom ϖ ^ k ∧
      ∀ i, weightedEval (c.hom.comp z).toRingHom t (G i : MvPowerSeries (Fin N) A) =
        (c.hom.comp z).toRingHom ϖ ^ (2 * k + 1) * r i := by
  obtain ⟨k, t, htD, ht, hxt, htJ, htJV, htG⟩ :=
    exists_approximation (ε.comp z).continuous_toRingHom hϖ hx hx0 hJ hε
  obtain ⟨c, τ, hτ⟩ := exists_forall_mem_plus_point_eq hT ε htD ht
  have hcε : c.point.comp (c.hom.comp z) = ε.comp z := by
    rw [← Pair.Hom.comp_assoc, c.point_comp_hom]
  have hev (g : tateSeries N A) : c.point.toRingHom
      (weightedEval (c.hom.comp z).toRingHom τ (g : MvPowerSeries (Fin N) A)) =
        weightedEval (ε.comp z).toRingHom t (g : MvPowerSeries (Fin N) A) := by
    rw [map_weightedEval _ _ fun i ↦ (hτ i).1, hcε]
    simp only [(hτ _).2]
  have hpϖ : c.point.toRingHom ((c.hom.comp z).toRingHom ϖ) = (ε.comp z).toRingHom ϖ := by
    rw [← RingHom.comp_apply, ← Pair.Hom.toRingHom_comp, hcε]
  obtain ⟨d, hd⟩ := exists_forall_isUnit_and_mul_eq c.isSheafy c.point (ι := Option (Fin N))
    (s := fun o ↦ o.elim
      (weightedEval (c.hom.comp z).toRingHom τ
        (tateSeries.jacobian G : MvPowerSeries (Fin N) A))
      fun _ ↦ (c.hom.comp z).toRingHom ϖ ^ (2 * k + 1))
    (t := fun o ↦ o.elim ((c.hom.comp z).toRingHom ϖ ^ k)
      fun i ↦ weightedEval (c.hom.comp z).toRingHom τ (G i : MvPowerSeries (Fin N) A))
    (Option.forall.mpr ⟨by simpa only [Option.elim_none, hev] using htJ, fun _ ↦ by
      simpa only [Option.elim_some, map_pow, hpϖ] using
        pow_ne_zero _ (hϖ.isUnit.map (ε.comp z).toRingHom).ne_zero⟩)
    (Option.forall.mpr ⟨by simpa only [Option.elim_none, hev, map_pow, hpϖ] using htJV, fun i ↦ by
      simpa only [Option.elim_some, hev, map_pow, hpϖ] using htG i⟩)
  obtain ⟨-, j, hj, hjJ⟩ := hd none
  choose _ r hr hrG using fun i ↦ hd (some i)
  have hev' (g : tateSeries N A) : d.hom.toRingHom
      (weightedEval (c.hom.comp z).toRingHom τ (g : MvPowerSeries (Fin N) A)) =
        weightedEval ((c.trans d).hom.comp z).toRingHom (fun i ↦ d.hom.toRingHom (τ i))
          (g : MvPowerSeries (Fin N) A) := by
    have := map_weightedEval_tateSeries_comp (c.hom.comp z).continuous_toRingHom
      d.hom.continuous_toRingHom
      (fun i ↦ c.pair.isRingOfIntegralElements.isPowerBounded_of_mem (hτ i).1) g
    rwa [← Pair.Hom.toRingHom_comp, ← Pair.Hom.comp_assoc] at this
  have hyϖ : d.hom.toRingHom ((c.hom.comp z).toRingHom ϖ) =
      ((c.trans d).hom.comp z).toRingHom ϖ := by
    simp only [Pair.Hom.toRingHom_comp, RingHom.comp_apply]
  simp only [Option.elim_none, Option.elim_some, hev', map_pow, hyϖ] at hjJ hrG
  refine ⟨c.trans d, k, fun i ↦ d.hom.toRingHom (τ i), r, j,
    fun i ↦ d.hom.map_mem_plus _ (hτ i).1, hj, hr, fun i ↦ ?_, hjJ, fun i ↦ ?_⟩
  · have : d.point.toRingHom (d.hom.toRingHom (τ i)) = t i := by rw [d.point_hom, (hτ i).2]
    simpa only [this] using hxt i
  · rw [mul_comm, ← hrG i]

end Tate

variable [IsHuberRing R] {T : Pair R} {ε : T.Hom V}

/-- **Lifting a point of an étale algebra to a neighbourhood.** Let `(A, A⁺)` be a complete
Hausdorff Tate pair, `(C, C⁺)` a standard étale `(A, A⁺)`-algebra, `z : (A, A⁺) → (R, R⁺)` a
morphism to a sheafy pair, `L` a complete Hausdorff field and `χ` a point of `(C, C⁺)` over an
`(L, L⁺)`-valued point `ε` of `(R, R⁺)`. If the image of `R` generates a dense subfield of `L`, then
`χ` extends to an `(A, A⁺)`-morphism from `(C, C⁺)` to an affinoid neighbourhood of `ε`. -/
theorem exists_hom_point_comp_eq (P : StandardEtalePresentation Aplus ϖ Cplus)
    (hT : IsSheafyForEveryPresentation T.plus)
    (hε : Dense (Subfield.closure (Set.range ε.toRingHom) : Set L))
    (z : Aplus.Hom T) (χ : Cplus.Hom V) (hχ : χ.comp P.toBasePairHom = ε.comp z) :
    ∃ (c : PointedChart hT ε) (α : Cplus.Hom c.pair),
      α.comp P.toBasePairHom = c.hom.comp z ∧ c.point.comp α = χ := by
  have : IsTateRing R := .of_continuous z.continuous_toRingHom
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  have hϖ := P.isPseudoUniformizer
  -- Rescale the equations so that their coefficients lie in a ring of definition.
  choose m hm using fun i ↦ exists_pow_smul_mem_tateSeriesPlus Q.isOpen_ringOfDefinition
    hϖ.isTopologicallyNilpotent (P.F i)
  have hx0 := P.weightedEval_smul_F_of_hom (fun i ↦ ϖ ^ m i) χ
  have hJ := ((P.isUnit_π_jacobian_smul fun i ↦ hϖ.isUnit.pow (m i)).map χ.toRingHom).ne_zero
  rw [P.toRingHom_π χ, hχ] at hJ
  rw [hχ] at hx0
  obtain ⟨c, k, t, r, j, ht, hj, hr, hxt, hjJ, hrG⟩ :=
    exists_approximate_zero hT hε z hϖ (P.toRingHom_π_X_mem_plus χ) hx0 hJ
  have hcε : c.point.comp (c.hom.comp z) = ε.comp z := by
    rw [← Pair.Hom.comp_assoc, c.point_comp_hom]
  obtain ⟨v, hv, hv0, hvx⟩ := exists_zero_of_approximate_zero hϖ hm (c.hom.comp z) c.point
    (by simpa only [hcε] using hx0) ht hj hr (by simpa only [hcε] using hxt) hjJ hrG
  have hvF (i) : weightedEval (c.hom.comp z).toRingHom v
      (P.F i : MvPowerSeries (Fin P.N) A) = 0 := by
    have := hv0 i
    rw [weightedEval_smul_tateSeries (c.hom.comp z).continuous_toRingHom fun l ↦
      c.pair.isRingOfIntegralElements.isPowerBounded_of_mem (hv l)] at this
    exact ((hϖ.isUnit.pow (m i)).map (c.hom.comp z).toRingHom).mul_right_eq_zero.mp this
  refine ⟨c, P.lift _ v hv hvF, P.lift_comp_toBasePairHom _ v hv hvF, ?_⟩
  refine Pair.Hom.ext <| P.ringHom_ext_of_continuous
    (c.point.comp (P.lift _ v hv hvF)).continuous_toRingHom χ.continuous_toRingHom
    (fun a ↦ ?_) fun i ↦ ?_
  · rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, P.toRingHom_lift_algebraMap,
      ← RingHom.comp_apply, ← Pair.Hom.toRingHom_comp, hcε, ← hχ,
      Pair.Hom.toRingHom_comp, RingHom.comp_apply, P.toBasePairHom_toRingHom]
  · rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, P.toRingHom_lift_π_X, hvx]

/-- **Uniqueness of lifts, on a neighbourhood.** Let `(A, A⁺)` be a complete Hausdorff Tate pair and
`(R, R⁺)` a sheafy pair over it. Two `(A, A⁺)`-morphisms from a standard étale `(A, A⁺)`-algebra to
`(R, R⁺)` which agree at a point `ε` of `(R, R⁺)` with values in a complete Hausdorff field agree on
an affinoid neighbourhood of `ε`. -/
theorem exists_hom_comp_eq (P : StandardEtalePresentation Aplus ϖ Cplus)
    (hT : IsSheafyForEveryPresentation T.plus) {α β : Cplus.Hom T}
    (hA : α.comp P.toBasePairHom = β.comp P.toBasePairHom) (hαβ : ε.comp α = ε.comp β) :
    ∃ c : PointedChart hT ε, c.hom.comp α = c.hom.comp β := by
  have hφ := (α.comp P.toBasePairHom).continuous_toRingHom
  have : IsTateRing R := .of_continuous hφ
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  have hϖ := P.isPseudoUniformizer
  choose m hm using fun i ↦ exists_pow_smul_mem_tateSeriesPlus Q.isOpen_ringOfDefinition
    hϖ.isTopologicallyNilpotent (P.F i)
  let q := (α.comp P.toBasePairHom).toRingHom ϖ
  -- The inverse of the rescaled Jacobian determinant at `α` is bounded by a power of `ϖ`.
  have hJ := (P.isUnit_π_jacobian_smul fun i ↦ hϖ.isUnit.pow (m i)).map α.toRingHom
  obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
    (hϖ.map hφ).isTopologicallyNilpotent (T.isRingOfIntegralElements.isOpen.mem_nhds (zero_mem _))
    (↑hJ.unit⁻¹ : R)
  -- On a neighbourhood, the images of the coordinates agree modulo a high power of `ϖ`.
  obtain ⟨c, hc⟩ := exists_forall_isUnit_and_mul_eq hT ε (s := fun _ : Fin P.N ↦ q ^ (k + 1))
    (t := fun i ↦ β.toRingHom (P.π (tateSeries.X P.N A i)) -
      α.toRingHom (P.π (tateSeries.X P.N A i)))
    (fun _ ↦ (((hϖ.isUnit.map _).pow _).map ε.toRingHom).ne_zero) fun i ↦ by
      rw [map_sub, ← RingHom.comp_apply, ← Pair.Hom.toRingHom_comp,
        ← RingHom.comp_apply, ← Pair.Hom.toRingHom_comp, hαβ, sub_self, zero_div]
      exact zero_mem _
  choose _ r hr hrs using hc
  refine ⟨c, ?_⟩
  have hb {w : c.Ring} (hw : w ∈ c.pair.plus) : IsPowerBounded w :=
    c.pair.isRingOfIntegralElements.isPowerBounded_of_mem hw
  have hAc : (c.hom.comp β).comp P.toBasePairHom = (c.hom.comp α).comp P.toBasePairHom := by
    rw [Pair.Hom.comp_assoc, Pair.Hom.comp_assoc, hA]
  have hqc : ((c.hom.comp α).comp P.toBasePairHom).toRingHom ϖ = c.hom.toRingHom q := by
    simp only [q, Pair.Hom.toRingHom_comp, RingHom.comp_apply]
  have key := eq_of_weightedEval_tateSeries_eq_zero (k := k)
    (t := fun i ↦ (c.hom.comp α).toRingHom (P.π (tateSeries.X P.N A i)))
    (d := c.hom.toRingHom (↑hJ.unit⁻¹ * q ^ k)) (r := fun _ ↦ 0) (s := r)
    (v := fun i ↦ (c.hom.comp β).toRingHom (P.π (tateSeries.X P.N A i)))
    ((c.hom.comp α).comp P.toBasePairHom).continuous_toRingHom hϖ hm
    (fun i ↦ hb (P.toRingHom_π_X_mem_plus _ i)) (hb (c.hom.map_mem_plus _ hk)) (by
      rw [← P.toRingHom_π (c.hom.comp α), Pair.Hom.toRingHom_comp, RingHom.comp_apply,
        ← map_mul, mul_right_comm,
        IsUnit.val_inv_mul, one_mul, map_pow, hqc])
    (fun _ ↦ hb (zero_mem _)) (fun i ↦ hb (hr i)) (fun i ↦ by simp) (fun i ↦ by
      have := hrs i
      rw [map_sub, eq_sub_iff_add_eq, map_pow] at this
      rw [hqc, Pair.Hom.toRingHom_comp, RingHom.comp_apply,
        Pair.Hom.toRingHom_comp, RingHom.comp_apply, ← this]
      ring)
    (P.weightedEval_smul_F_of_hom (fun i ↦ ϖ ^ m i) _)
    (hAc ▸ P.weightedEval_smul_F_of_hom (fun i ↦ ϖ ^ m i) (c.hom.comp β))
  refine Pair.Hom.ext <| P.ringHom_ext_of_continuous (c.hom.comp α).continuous_toRingHom
    (c.hom.comp β).continuous_toRingHom (fun x ↦ ?_) (congrFun key)
  rw [← P.toBasePairHom_toRingHom, ← RingHom.comp_apply, ← Pair.Hom.toRingHom_comp,
    ← RingHom.comp_apply, ← Pair.Hom.toRingHom_comp, hAc]

end PointedChart

end TauCeti.AdicSpace
