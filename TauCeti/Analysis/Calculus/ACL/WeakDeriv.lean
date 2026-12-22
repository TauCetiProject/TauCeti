/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ACL.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Calculus.ACL.Fubini
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# `ACL` maps are weakly differentiable

Let `Ω ⊆ ℝⁿ` be open and `F` a finite-dimensional real normed space. If `u : ℝⁿ → F` is `ACL` on
`Ω` (`TauCeti.IsACLOn`) and its `i`-th partial derivative `∂ᵢu = lineDeriv ℝ u · eᵢ` is locally
integrable on `Ω`, then `∂ᵢu` is the weak derivative of `u` on `Ω` in the direction `eᵢ`
(`TauCeti.IsACLOn.hasWeakLineDerivOn_lineDeriv`). Consequently, an `ACL` map whose formal
derivative `u'` (`TauCeti.formalDeriv`) is locally integrable on `Ω` has `u'` as its weak
derivative on `Ω` (`TauCeti.IsACLOn.hasWeakFDerivOn_formalDeriv`); in particular, for `1 ≤ p`, an
`ACL^p` map (`TauCeti.IsACLpOn`) has its formal derivative as a weak derivative that lies in `L^p`
on every compact subset of `Ω` (`TauCeti.IsACLpOn.hasWeakFDerivOn_formalDeriv`). This is one half
of the identification of the continuous `ACL^p` maps with the continuous maps whose weak
derivative is locally `L^p`.

The proof is local. Every point of `Ω` lies in an open box `Π_j (a_j, b_j)` whose closure lies in
`Ω` (`IsOpen.exists_coordinateBox_subset`), and weak derivatives can be checked near each point
(`TauCeti.hasWeakLineDerivOn_iff_locally`). For a test function `φ` supported in such a box,
Fubini's theorem in the coordinates splitting off the `i`-th one
(`TauCeti.integral_eq_integral_euclideanSpaceEquivProd_symm`) writes both sides of the weak identity
`∫ ∂ᵢφ • u = -∫ φ • ∂ᵢu` as iterated integrals, first along the lines parallel to `eᵢ`. Over almost
every point of the face of the box, the restriction of `u` to the line is absolutely continuous on
`[aᵢ, bᵢ]` (`TauCeti.ae_absolutelyContinuousOnInterval_lineFunction_iff`), so integration by
parts along the line
(`AbsolutelyContinuousOnInterval.integral_lineDeriv_smul_eq_neg_integral_smul_lineDeriv`) gives
the identity of the inner integrals. Over the points outside the face, `φ` vanishes on the whole
line and both inner integrals are `0`.

## References

* J. Väisälä, *Lectures on n-dimensional quasiconformal mappings*, Lecture Notes in Math. 229,
  Springer, 1971, Chapter 3.
* S. Rickman, *Quasiregular mappings*, Ergeb. Math. Grenzgeb. (3) 26, Springer, 1993,
  Chapter I.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Distributions

noncomputable section

namespace TauCeti

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The weak identity in a box.** Let `u` be `ACL` on `Ω`, let `Q = Π_j [a_j, b_j] ⊆ Ω` with
`aⱼ < bⱼ`, and let `V` be an open set inside the open box `Π_j (a_j, b_j)` on which `∂ᵢu` is
locally integrable. Then `∫ ∂ᵢφ • u = -∫ φ • ∂ᵢu` for every test function `φ` on `V`. -/
private theorem IsACLOn.integral_lineDeriv_smul_eq_neg_of_subset_box {m : ℕ}
    {u : EuclideanSpace ℝ (Fin (m + 1)) → F} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hu : IsACLOn u Ω) {a b : Fin (m + 1) → ℝ} (hab : ∀ j, a j < b j)
    (hQ : coordinateBox a b ⊆ Ω) {V : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hV : ∀ x ∈ V, ∀ j, x j ∈ Ioo (a j) (b j)) (i : Fin (m + 1))
    (hi : LocallyIntegrableOn (fun x ↦ lineDeriv ℝ u x (EuclideanSpace.single i 1)) V volume)
    (φ : 𝓓(V, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x (EuclideanSpace.single i 1) • u x =
      -∫ x, φ x • lineDeriv ℝ u x (EuclideanSpace.single i 1) := by
  set v : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i 1
  have hVQ : (V : Set _) ⊆ coordinateBox a b := fun x hx ↦
    mem_coordinateBox.2 fun j ↦ Ioo_subset_Icc_self (hV x hx j)
  -- Fubini's theorem, integrating first along the lines parallel to `v`.
  rw [integral_eq_integral_euclideanSpaceEquivProd_symm i
      (integrable_lineDeriv_smul_of_locallyIntegrableOn
        ((hu.continuousOn.mono (hVQ.trans hQ)).locallyIntegrableOn V.isOpen.measurableSet) φ v),
    integral_eq_integral_euclideanSpaceEquivProd_symm i
      (hi.integrable_smul_left_of_hasCompactSupport φ.continuous.continuousOn φ.hasCompactSupport
        φ.tsupport_subset), ← integral_neg]
  -- Over almost every point of the face, the line function is absolutely continuous.
  have hface := (ae_absolutelyContinuousOnInterval_lineFunction_iff u (hab i) 0).1
    (hu.ae_absolutelyContinuousOnInterval a b hab hQ i)
  rw [ae_restrict_iff' measurableSet_Icc] at hface
  refine integral_congr_ae ?_
  filter_upwards [hface] with y hy
  set x₀ : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (i.insertNth 0 y)
  have hx₀ : x₀ i = 0 := by simp [x₀]
  have he (t : ℝ) : (euclideanSpaceEquivProd i).symm (t, y) = x₀ + t • v :=
    euclideanSpaceEquivProd_symm_eq_add_smul_single i y t
  simp only [he]
  by_cases hyface : y ∈ Icc (fun k ↦ a (i.succAbove k)) (fun k ↦ b (i.succAbove k))
  · -- On the face, integrate by parts along the line through `x₀`.
    have hac : AbsolutelyContinuousOnInterval (fun t ↦ u (x₀ + t • v)) (a i) (b i) := by
      convert hy hyface using 1
      funext t
      simp only [lineFunction_apply, hx₀, sub_zero, v]
    refine hac.integral_lineDeriv_smul_eq_neg_integral_smul_lineDeriv
      (φ.contDiff.comp (by fun_prop)) fun t ht ↦ ?_
    have ht' : x₀ + t • v ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (f := fun t : ℝ ↦ x₀ + t • v) (by fun_prop) ht
    simpa [hx₀, v] using hV _ (φ.tsupport_subset ht') i
  · -- Off the face, `φ` vanishes on the whole line.
    have hφ0 (t : ℝ) : φ (x₀ + t • v) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun ht ↦ hyface ?_
      have hmem := hVQ (φ.tsupport_subset ht)
      rw [← he, euclideanSpaceEquivProd_symm_apply, toLp_insertNth_mem_coordinateBox_iff] at hmem
      exact hmem.2
    have hφ0' (t : ℝ) :
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (x₀ + t • v) v = 0 := by
      simp only [lineDeriv, add_assoc, ← add_smul, hφ0, deriv_const']
    simp [hφ0, hφ0']

/-- **`ACL` maps are weakly differentiable along the coordinate directions.** Let `u : ℝⁿ → F`,
with `F` finite-dimensional, be `ACL` on the open set `Ω`. If its `i`-th partial derivative
`∂ᵢu = lineDeriv ℝ u · eᵢ` is locally integrable on `Ω`, it is the weak derivative of `u` on `Ω`
in the direction `eᵢ`. -/
theorem IsACLOn.hasWeakLineDerivOn_lineDeriv {u : EuclideanSpace ℝ (Fin n) → F}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hu : IsACLOn u Ω) (i : Fin n)
    (hi : LocallyIntegrableOn (fun x ↦ lineDeriv ℝ u x (EuclideanSpace.single i 1)) Ω volume) :
    HasWeakLineDerivOn volume Ω u (fun x ↦ lineDeriv ℝ u x (EuclideanSpace.single i 1))
      (EuclideanSpace.single i 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  refine hasWeakLineDerivOn_iff_locally.2 fun x hx ↦ ?_
  obtain ⟨a, b, hxab, hQ⟩ := Ω.isOpen.exists_coordinateBox_subset hx
  have hab (j : Fin (m + 1)) : a j < b j := (hxab j).1.trans (hxab j).2
  let V : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨{y | ∀ j, y j ∈ Ioo (a j) (b j)}, by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (by fun_prop)⟩
  have hV (y) : y ∈ V ↔ ∀ j, y j ∈ Ioo (a j) (b j) := Iff.rfl
  have hVΩ : (V : Set _) ⊆ Ω := fun y hy ↦
    hQ (mem_coordinateBox.2 fun j ↦ Ioo_subset_Icc_self ((hV y).1 hy j))
  refine ⟨V, (hV x).2 hxab, hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    (hu.continuousOn.mono hVΩ).locallyIntegrableOn V.isOpen.measurableSet, hi.mono_set hVΩ,
    hu.integral_lineDeriv_smul_eq_neg_of_subset_box hab hQ (fun y hy ↦ (hV y).1 hy) i
      (hi.mono_set hVΩ)⟩⟩

/-- **`ACL` maps with locally integrable formal derivative are weakly differentiable.** Let
`u : ℝⁿ → F`, with `F` finite-dimensional, be `ACL` on the open set `Ω`. If its formal derivative
`u'` is locally integrable on `Ω`, then `u'` is the weak derivative of `u` on `Ω`. -/
theorem IsACLOn.hasWeakFDerivOn_formalDeriv {u : EuclideanSpace ℝ (Fin n) → F}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hu : IsACLOn u Ω)
    (hDu : LocallyIntegrableOn (formalDeriv u) Ω volume) :
    HasWeakFDerivOn volume Ω u (formalDeriv u) := by
  refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.hasWeakFDerivOn_of_forall
    (hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) fun i ↦ ?_
  have hi : LocallyIntegrableOn (fun x ↦ formalDeriv u x (EuclideanSpace.single i 1)) Ω volume := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i 1)).locallyIntegrableOn_comp hDu
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    formalDeriv_apply_single] at hi ⊢
  exact hu.hasWeakLineDerivOn_lineDeriv i hi

/-- **`ACL^p` maps are weakly differentiable**, for `1 ≤ p`. Let `u : ℝⁿ → F`, with `F`
finite-dimensional, be `ACL^p` on the open set `Ω`. Then its formal derivative `u'`, which lies in
`L^p` on every compact subset of `Ω`, is the weak derivative of `u` on `Ω`. -/
theorem IsACLpOn.hasWeakFDerivOn_formalDeriv {u : EuclideanSpace ℝ (Fin n) → F} {p : ℝ≥0∞}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hu : IsACLpOn u p Ω) (hp : 1 ≤ p) :
    HasWeakFDerivOn volume Ω u (formalDeriv u) :=
  hu.isACLOn.hasWeakFDerivOn_formalDeriv <|
    (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).2 fun K hKΩ hK ↦
      have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_ne_top
      (hu.memLp_formalDeriv K hKΩ hK).integrable hp

end TauCeti
