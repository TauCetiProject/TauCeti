/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AntilinearPart
public import TauCeti.Geometry.Symplectic.Cayley.Smooth
public import TauCeti.Geometry.Symplectic.SkewEndomorphism
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.Calculus.ContDiff.Periodization
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Symplectic.AlmostComplex.AntilinearPart
import TauCeti.Geometry.Symplectic.Cayley.Relation

/-!
# Perturbing a loop of compatible complex structures in Cayley coordinates

Let `J_t`, `t ∈ ℝ`, be a smooth one-periodic family of almost complex structures on a
finite-dimensional real vector space `V`, compatible with a symplectic form `ω`. This file perturbs
`J_t` over a compact set of parameters, with a perturbation `B` which ranges over a *linear* space
of smooth functions supported in this set, those with values in the Lie algebra
`TauCeti.SymplecticForm.skewEndomorphisms ω` of endomorphisms that are skew for `ω`. The structures
may depend, besides `t`, on a parameter `y` in a normed space `E`, and the compact set is a subset
`K ⊆ (0, 1) × E`; for a structure on the symplectic vector space itself, `E = V`.

The antilinear part `C = (B + J B J) / 2` (`ContinuousLinearMap.antilinearPart`) anticommutes with
`J` and is skew for `ω`
(`TauCeti.SymplecticForm.Invariant.antilinearPart_mem_compatibleTangentSpace`), and is `B` when
`B` already has these properties. If `B` is small, `C` lies in the compatible Cayley ball of `J`, so
it is the Cayley coordinate of a compatible structure `J'`, which is characterized by the relation

`(1 + C) J' = (1 - C) J`.

So `(1 + C) (a + J' b) = (a + J b) + C (a - J b)` is affine in `B` for all vectors `a` and `b`,
which is what makes these coordinates convenient for the Floer equation `∂_s u + J'(∂_t u - X) = 0`.

## Main results

* `TauCeti.SymplecticForm.exists_pos_forall_exists_compatible_one_add_mul_eq`: every sufficiently
  small `B` supported in `K` defines a smooth one-periodic compatible family `J'`, which is `J` over
  the points `y` that are not in the projection of `K`.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition,
  Section 2.5 (the Cayley chart on compatible complex structures).
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, Section 5.
-/

public noncomputable section

open Filter Function Set Topology

namespace TauCeti.SymplecticForm

open ContinuousLinearMap (antilinearPart norm_antilinearPart_le)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V}

/-- For each compact set `K` there is `ε > 0` such that the antilinear part of a skew endomorphism
of norm at most `ε` lies in the compatible Cayley ball at every point of `K`. -/
private theorem exists_pos_forall_antilinearPart_mem {X : Type*} [TopologicalSpace X]
    {J : X → AlmostComplexStructure V} {K : Set X} (hK : IsCompact K)
    (hJ : ContinuousOn (fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap) K)
    (hJc : ∀ x, ω.Compatible (J x)) :
    ∃ ε > 0, ∀ x ∈ K, ∀ B ∈ ω.skewEndomorphisms, ‖B‖ ≤ ε →
      (antilinearPart (LinearMap.toContinuousLinearMap (J x).toLinearMap)
        (LinearMap.toContinuousLinearMap (J x).toLinearMap) B).toLinearMap ∈
        ω.compatibleCayleyBall (J x) := by
  obtain ⟨a, ha, b, hb, hab⟩ :=
    ω.exists_pos_forall_mul_norm_sq_le_associatedBilinForm hK hJ fun x _ ↦ (hJc x).tames
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hJ
  have hlim : Tendsto (fun ε : ℝ ↦ b * ((1 + M ^ 2) * ε) ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun ε : ℝ ↦ b * ((1 + M ^ 2) * ε) ^ 2).tendsto' 0 0 (by simp))
  obtain ⟨ε, hε, hε₀⟩ := ((hlim.eventually_lt_const ha).and self_mem_nhdsWithin).exists
  refine ⟨ε, hε₀, fun x hx B hB hBε ↦ mem_compatibleCayleyBall_of_mul_norm_sq_lt
    ((hJc x).invariant.antilinearPart_mem_compatibleTangentSpace rfl hB) hb
      (by simpa using hab x hx) (lt_of_le_of_lt ?_ hε)⟩
  gcongr
  refine (norm_antilinearPart_le _ _ _).trans ?_
  rw [← sq]
  gcongr
  exact hM x hx

/-- **Perturbations of a loop of compatible structures from a linear space of directions.** Let
`J_t(y)` be a `C^n` family of `ω`-compatible structures on `V`, one-periodic in `t` and depending on
a parameter `y` in a normed space `E`, and let `K ⊆ (0, 1) × E` be a compact set. There is `ε > 0`
such that every `C^n` map `B(t, y)` supported in `K`, with values in the skew endomorphisms and of
norm at most `ε`, defines a `C^n` one-periodic compatible family `J'_t(y)` by the relation
`(1 + C) J' = (1 - C) J` for `t ∈ [0, 1]`, where `C = (B + J B J) / 2`; here `1 + C` is invertible.
If `K` does not meet `ℝ × {y}`, then `J'_t(y) = J_t(y)` for all `t`. -/
theorem exists_pos_forall_exists_compatible_one_add_mul_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞} {J : ℝ → E → AlmostComplexStructure V}
    (hJ : ContDiff ℝ n fun p : ℝ × E ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJper : Periodic J 1) (hJc : ∀ t y, ω.Compatible (J t y)) {K : Set (ℝ × E)}
    (hK : IsCompact K) (hK₀ : K ⊆ Ioo 0 1 ×ˢ univ) :
    ∃ ε > 0, ∀ B : ℝ × E → V →L[ℝ] V, ContDiff ℝ n B → tsupport B ⊆ K →
      (∀ p, B p ∈ ω.skewEndomorphisms) → (∀ p, ‖B p‖ ≤ ε) →
      ∃ J' : ℝ → E → AlmostComplexStructure V,
        ContDiff ℝ n (fun p : ℝ × E ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) ∧
        Periodic J' 1 ∧ (∀ t y, ω.Compatible (J' t y)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ y,
          IsUnit (1 + antilinearPart (J t y).toLinearMap.toContinuousLinearMap
            (J t y).toLinearMap.toContinuousLinearMap (B (t, y))) ∧
          (1 + antilinearPart (J t y).toLinearMap.toContinuousLinearMap
              (J t y).toLinearMap.toContinuousLinearMap (B (t, y))) *
              (J' t y).toLinearMap.toContinuousLinearMap =
            (1 - antilinearPart (J t y).toLinearMap.toContinuousLinearMap
                (J t y).toLinearMap.toContinuousLinearMap (B (t, y))) *
              (J t y).toLinearMap.toContinuousLinearMap) ∧
        ∀ y, (∀ t, (t, y) ∉ K) → ∀ t, J' t y = J t y := by
  obtain ⟨ε, hε, hball⟩ := exists_pos_forall_antilinearPart_mem
    (J := fun p : ℝ × E ↦ J p.1 p.2) hK hJ.continuous.continuousOn fun p ↦ hJc p.1 p.2
  refine ⟨ε, hε, fun B hB hBK hBω hBε ↦ ?_⟩
  -- The Cayley coordinate, and its repetition with period one.
  let C (p : ℝ × E) : V →L[ℝ] V :=
    antilinearPart (J p.1 p.2).toLinearMap.toContinuousLinearMap
      (J p.1 p.2).toLinearMap.toContinuousLinearMap (B p)
  have hC₀ {p : ℝ × E} (hp : p ∉ K) : C p = 0 := by
    simp [C, image_eq_zero_of_notMem_tsupport fun h ↦ hp (hBK h)]
  have hC (p : ℝ × E) : (C p).toLinearMap ∈ ω.compatibleCayleyBall (J p.1 p.2) := by
    by_cases hp : p ∈ K
    · exact hball p hp (B p) (hBω p) (hBε p)
    · rw [hC₀ hp]
      exact (hJc p.1 p.2).tames.zero_mem_compatibleCayleyBall
  have hfract (t : ℝ) : J (Int.fract t) = J t := hJper.apply_fract t
  have hC' (t : ℝ) (y : E) : (C (Int.fract t, y)).toLinearMap ∈ ω.compatibleCayleyBall (J t y) := by
    simpa only [hfract] using hC (Int.fract t, y)
  have hCK : tsupport C ⊆ K :=
    closure_minimal (fun p hp ↦ not_not.1 fun h ↦ hp (hC₀ h)) hK.isClosed
  have hCs : ContDiff ℝ n fun p : ℝ × E ↦ C (Int.fract p.1, p.2) :=
    (contDiff_comp_fract_snd (h := C ∘ Prod.swap)
      ((hJ.antilinearPart hJ hB).comp (contDiff_snd.prodMk contDiff_fst))
      ((tsupport_comp_subset_preimage C continuous_swap).trans fun _ hz ↦
        ⟨mem_univ _, (hK₀ (hCK hz)).1⟩)).comp (contDiff_snd.prodMk contDiff_fst)
  refine ⟨fun t y ↦ ((hJc t y).compatibleCayleyEquiv.symm ⟨_, hC' t y⟩).val, ?_, fun t ↦ ?_,
    fun t y ↦ ((hJc t y).compatibleCayleyEquiv.symm ⟨_, hC' t y⟩).property, fun t ht y ↦ ?_,
    fun y hy t ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun p ↦ ?_
    simp_rw [(hJc _ _).compatibleCayleyEquiv_symm_apply_toContinuousLinearMap _ (hC' _ _)]
    exact (hJ.contDiffAt.mul (contDiffAt_const.add hCs.contDiffAt)).mul
      (ContDiffAt.inverse (f := fun p : ℝ × E ↦ 1 - C (Int.fract p.1, p.2))
        (contDiffAt_const.sub hCs.contDiffAt) (isUnit_one_sub_of_toLinearMap_mem_cayleyBall
          (compatibleCayleyBall_subset_cayleyBall (hC' p.1 p.2))))
  · funext y
    refine AlmostComplexStructure.toLinearMap_injective ?_
    simp only [Compatible.compatibleCayleyEquiv_symm_apply_toLinearMap, hJper t, Int.fract_add_one]
  · -- At `t = 1` the coordinate vanishes, as it does at `t = 0`.
    have hCt : C (Int.fract t, y) = C (t, y) := by
      rcases ht.2.lt_or_eq with h1 | rfl
      · rw [Int.fract_eq_self.2 ⟨ht.1, h1⟩]
      · rw [hC₀ fun h ↦ ?_, hC₀ fun h ↦ (lt_irrefl (1 : ℝ)) (hK₀ h).1.2]
        simpa using (hK₀ h).1.1
    simpa only [hCt] using (hJc t y).one_add_mul_compatibleCayleyEquiv_symm (hC' t y)
  · have h0 : C (Int.fract t, y) = 0 := hC₀ (hy _)
    refine AlmostComplexStructure.toLinearMap_injective ?_
    rw [Compatible.compatibleCayleyEquiv_symm_apply_toLinearMap]
    simp [h0]

end TauCeti.SymplecticForm
