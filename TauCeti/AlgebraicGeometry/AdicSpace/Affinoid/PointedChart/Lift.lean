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
    exists_approximateZero_mem_of_dense (ε.comp z).continuous_toRingHom hϖ hx hx0 hJ hε
  obtain ⟨c, τ, hτ⟩ := exists_forall_mem_plus_point_eq hT ε htD ht
  have hcε : c.point.comp (c.hom.comp z) = ε.comp z := by
    rw [← Pair.Hom.comp_assoc, c.point_comp_hom]
  have hev (g : tateSeries N A) : c.point.toRingHom
      (weightedEval (c.hom.comp z).toRingHom τ (g : MvPowerSeries (Fin N) A)) =
        weightedEval (ε.comp z).toRingHom t (g : MvPowerSeries (Fin N) A) := by
    rw [c.point.map_weightedEval_tateSeries _ fun i ↦ (hτ i).1, hcε]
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
    have := d.hom.map_weightedEval_tateSeries (c.hom.comp z) (fun i ↦ (hτ i).1) g
    rwa [← Pair.Hom.comp_assoc] at this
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
  obtain ⟨v, hv, hv0, hvx⟩ := exists_weightedEval_tateSeries_eq_zero_and_map_eq hϖ hm
    (c.hom.comp z) c.point (by simpa only [hcε] using hx0) ht hj hr
    (by simpa only [hcε] using hxt) hjJ hrG
  have hvF (i) : weightedEval (c.hom.comp z).toRingHom v
      (P.F i : MvPowerSeries (Fin P.N) A) = 0 := by
    have := hv0 i
    rw [weightedEval_smul_tateSeries (c.hom.comp z).continuous_toRingHom fun l ↦
      c.pair.isRingOfIntegralElements.isPowerBounded_of_mem (hv l)] at this
    exact ((hϖ.isUnit.pow (m i)).map (c.hom.comp z).toRingHom).mul_right_eq_zero.mp this
  have hlift : (c.point.comp (P.lift _ v hv hvF)).comp P.toBasePairHom =
      χ.comp P.toBasePairHom := by
    rw [Pair.Hom.comp_assoc, P.lift_comp_toBasePairHom, hcε, hχ]
  refine ⟨c, P.lift _ v hv hvF, P.lift_comp_toBasePairHom _ v hv hvF, ?_⟩
  refine Pair.Hom.ext <| P.ringHom_ext_of_continuous
    (c.point.comp (P.lift _ v hv hvF)).continuous_toRingHom χ.continuous_toRingHom
    (fun a ↦ ?_) fun i ↦ ?_
  · simpa only [Pair.Hom.toRingHom_comp, RingHom.comp_apply, P.toBasePairHom_toRingHom] using
      congrArg (fun g : Aplus.Hom V ↦ g.toRingHom a) hlift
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
  have hπ (i : Fin P.N) : ε.toRingHom (β.toRingHom (P.π (tateSeries.X P.N A i))) =
      ε.toRingHom (α.toRingHom (P.π (tateSeries.X P.N A i))) := by
    simpa only [Pair.Hom.toRingHom_comp, RingHom.comp_apply] using
      congrArg (fun g : Cplus.Hom V ↦ g.toRingHom (P.π (tateSeries.X P.N A i))) hαβ.symm
  -- On a neighbourhood, the images of the coordinates agree modulo a high power of `ϖ`.
  obtain ⟨c, hc⟩ := exists_forall_isUnit_and_mul_eq hT ε (s := fun _ : Fin P.N ↦ q ^ (k + 1))
    (t := fun i ↦ β.toRingHom (P.π (tateSeries.X P.N A i)) -
      α.toRingHom (P.π (tateSeries.X P.N A i)))
    (fun _ ↦ (((hϖ.isUnit.map _).pow _).map ε.toRingHom).ne_zero) fun i ↦ by
      rw [map_sub, hπ, sub_self, zero_div]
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
  simpa only [Pair.Hom.toRingHom_comp, RingHom.comp_apply, P.toBasePairHom_toRingHom] using
    congrArg (fun g : Aplus.Hom c.pair ↦ g.toRingHom x) hAc.symm

end PointedChart

end TauCeti.AdicSpace
