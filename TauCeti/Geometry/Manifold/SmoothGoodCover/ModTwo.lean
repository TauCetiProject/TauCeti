/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import TauCeti.Geometry.Manifold.SmoothGoodCover.SingularCohomology
import Mathlib.Algebra.CharP.Two
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
import TauCeti.AlgebraicTopology.Cohomology.Manifold.TopDegree
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph

/-!
# Top cocycles modulo two on a smooth good cover

Let `M` be a closed connected manifold of dimension `n`, not assumed orientable. Its top cohomology
`Hⁿ(M; ℤ/2)` has at most one nonzero class (`TauCeti.singularCohomology_modTwo_eq_of_ne_zero`).

On a smooth good cover `C` of `M`, Čech cohomology with constant coefficients is the singular
cohomology of `M` (`TauCeti.SmoothGoodCover.cechHomologyLocallyConstantIsoSingularCohomology`). So
two `ℤ/2`-valued top cocycles on the nerve of `C` which are not coboundaries differ by a coboundary
(`TauCeti.SmoothGoodCover.exists_forall_eq_add_sum_modTwo`). Over a surface this is restated for
functions of three indices (`TauCeti.SmoothGoodCover.exists_forall_eq_add_modTwo`), the form in
which the second Stiefel-Whitney class of a principal `SO(3)`-bundle arises from lifts of its
transition functions to `SU(2)`.

The manifold lies in `Type`, as in the comparison of Čech and singular cohomology.

## Main results

* `TauCeti.SmoothGoodCover.exists_forall_eq_add_sum_modTwo`,
  `TauCeti.SmoothGoodCover.exists_forall_eq_add_modTwo`: two top cocycles modulo two which are not
  coboundaries differ by a coboundary.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §8 and §15 (Čech and singular cohomology of a good cover).
-/

public section

noncomputable section

open CategoryTheory Module TopologicalSpace Set
open scoped Simplicial

namespace TauCeti

namespace SmoothGoodCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M]
  (C : SmoothGoodCover I (M := M))

/-- **Top cocycles modulo two on the nerve of a good cover.** Let `C` be a smooth good cover of a
closed connected manifold of dimension `n + 1`. Two `ℤ/2`-valued `(n + 1)`-cocycles on the nerve of
`C`, neither of which is a coboundary, differ by a coboundary. -/
theorem exists_forall_eq_add_sum_modTwo {n : ℕ} (hn : finrank ℝ E = n + 1)
    {c c' : (TopCat.openCoverNerve (X := TopCat.of M) C.openSet) _⦋n + 1⦌ → ZMod 2}
    (hc : ∀ σ, ∑ m, c ((TopCat.openCoverNerve (X := TopCat.of M) C.openSet).δ m σ) = 0)
    (hc' : ∀ σ, ∑ m, c' ((TopCat.openCoverNerve (X := TopCat.of M) C.openSet).δ m σ) = 0)
    (h : ¬∃ v : (TopCat.openCoverNerve (X := TopCat.of M) C.openSet) _⦋n⦌ → ZMod 2,
      ∀ σ, c σ = ∑ m, v ((TopCat.openCoverNerve (X := TopCat.of M) C.openSet).δ m σ))
    (h' : ¬∃ v : (TopCat.openCoverNerve (X := TopCat.of M) C.openSet) _⦋n⦌ → ZMod 2,
      ∀ σ, c' σ = ∑ m, v ((TopCat.openCoverNerve (X := TopCat.of M) C.openSet).δ m σ)) :
    ∃ v : (TopCat.openCoverNerve (X := TopCat.of M) C.openSet) _⦋n⦌ → ZMod 2,
      ∀ σ, c σ = c' σ + ∑ m, v ((TopCat.openCoverNerve (X := TopCat.of M) C.openSet).δ m σ) := by
  classical
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let Φ : H ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) := I.toHomeomorph.trans
    (ContinuousLinearEquiv.ofFinrankEq (by simp [hn]) :
      E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).toHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M := Φ.chartedSpaceComp M
  let K := (cechComplexFunctor (C := Opens (TopCat.of M)) C.openSet).obj
    (TopCat.locallyConstantAddCommGrpSheaf (TopCat.of M) (ZMod 2)).obj
  let e (k : ℕ) := TopCat.cechLocallyConstantValuesEquiv (X := TopCat.of M) (U := C.openSet)
    (ZMod 2) (n := k) fun a ↦ C.isPreconnected_pi_openSet a
  have hsign (k : ℕ) (r : ZMod 2) : (-1 : ℤ) ^ k • r = r := by
    rcases neg_one_pow_eq_or ℤ k with h | h <;> simp [h, ZMod.neg_eq_self_mod_two]
  have hev (k : ℕ) (x : K.X k) : e k x =
      TopCat.cechLocallyConstantValues (X := TopCat.of M) C.openSet (ZMod 2) k x :=
    congrFun (TopCat.coe_cechLocallyConstantValuesEquiv (X := TopCat.of M) (ZMod 2) _) x
  have hd (k : ℕ) (x : K.X k) (σ) : e (k + 1) ((K.d k (k + 1)).hom x) σ =
      ∑ m, e k x ((TopCat.openCoverNerve (X := TopCat.of M) C.openSet).δ m σ) := by
    rw [hev]
    refine (TopCat.cechLocallyConstantValues_d (X := TopCat.of M) (U := C.openSet) (ZMod 2)
      (fun a ↦ C.isPreconnected_pi_openSet a) x σ).trans (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [hsign, hev]
  -- The Čech cycle of a cocycle on the nerve, whose class vanishes only for a coboundary.
  have hcyc {c : (TopCat.openCoverNerve (X := TopCat.of M) C.openSet) _⦋n + 1⦌ → ZMod 2}
      (hc : ∀ σ, ∑ m, c ((TopCat.openCoverNerve (X := TopCat.of M) C.openSet).δ m σ) = 0) :
      ∃ z : K.cycles (n + 1), e (n + 1) ((K.iCycles (n + 1)).hom z) = c := by
    have hx : (K.d (n + 1) (n + 1 + 1)).hom ((e (n + 1)).symm c) = 0 :=
      (e (n + 1 + 1)).injective (funext fun σ ↦ by simpa [hd] using hc σ)
    obtain ⟨z, hz⟩ := K.addCommGrpCat_exists_iCycles_eq (by simp) _ hx
    exact ⟨z, by rw [hz, AddEquiv.apply_symm_apply]⟩
  have hbd (z : K.cycles (n + 1)) (hz : (K.homologyπ (n + 1)).hom z = 0) :
      ∃ v : (TopCat.openCoverNerve (X := TopCat.of M) C.openSet) _⦋n⦌ → ZMod 2,
        ∀ σ, e (n + 1) ((K.iCycles (n + 1)).hom z) σ =
          ∑ m, v ((TopCat.openCoverNerve (X := TopCat.of M) C.openSet).δ m σ) := by
    obtain ⟨y, hy⟩ := (K.addCommGrpCat_homologyπ_eq_zero_iff (m := n) (by simp) z).1 hz
    exact ⟨e n y, fun σ ↦ by rw [← hy, hd]⟩
  obtain ⟨z, rfl⟩ := hcyc hc
  obtain ⟨z', rfl⟩ := hcyc hc'
  let θ := C.cechHomologyLocallyConstantIsoSingularCohomology (ZMod 2) (n + 1)
  have hθ : Function.Injective θ.hom := θ.addCommGroupIsoToAddEquiv.injective
  have hzz' : (K.homologyπ (n + 1)).hom z = (K.homologyπ (n + 1)).hom z' := by
    refine hθ (singularCohomology_modTwo_eq_of_ne_zero
      (E := EuclideanSpace ℝ (Fin (n + 1))) (by simp) ?_ ?_)
    · exact fun h0 ↦ h (hbd z (hθ (h0.trans (map_zero θ.hom.hom).symm)))
    · exact fun h0 ↦ h' (hbd z' (hθ (h0.trans (map_zero θ.hom.hom).symm)))
  obtain ⟨v, hv⟩ := hbd (z - z') (by rw [map_sub, hzz', sub_self])
  refine ⟨v, fun σ ↦ ?_⟩
  rw [← hv, map_sub, map_sub, Pi.sub_apply, add_sub_cancel]

/-- **Two-cocycles modulo two over a closed surface.** Let `C` be a smooth good cover of a closed
connected surface. Consider functions `c i j k` of three indices with values in `ℤ/2`, whose values
matter only when the three members meet. Two such functions which satisfy the cocycle identity on
the quadruple overlaps, and neither of which is a coboundary `v j k + v i k + v i j`, differ by a
coboundary. -/
theorem exists_forall_eq_add_modTwo (hE : finrank ℝ E = 2)
    {c c' : C.Index → C.Index → C.Index → ZMod 2}
    (hc : ∀ i j k l, ∀ b ∈ C.openSet i, b ∈ C.openSet j → b ∈ C.openSet k → b ∈ C.openSet l →
      c j k l + c i k l + c i j l + c i j k = 0)
    (hc' : ∀ i j k l, ∀ b ∈ C.openSet i, b ∈ C.openSet j → b ∈ C.openSet k → b ∈ C.openSet l →
      c' j k l + c' i k l + c' i j l + c' i j k = 0)
    (h : ¬∃ v : C.Index → C.Index → ZMod 2, ∀ i j k, ∀ b ∈ C.openSet i, b ∈ C.openSet j →
      b ∈ C.openSet k → c i j k = v j k + v i k + v i j)
    (h' : ¬∃ v : C.Index → C.Index → ZMod 2, ∀ i j k, ∀ b ∈ C.openSet i, b ∈ C.openSet j →
      b ∈ C.openSet k → c' i j k = v j k + v i k + v i j) :
    ∃ v : C.Index → C.Index → ZMod 2, ∀ i j k, ∀ b ∈ C.openSet i, b ∈ C.openSet j →
      b ∈ C.openSet k → c i j k = c' i j k + (v j k + v i k + v i j) := by
  classical
  let N := TopCat.openCoverNerve (X := TopCat.of M) C.openSet
  -- Functions of three indices as functions on the `2`-simplices of the nerve, and functions on
  -- its edges as functions of two indices.
  let F (c : C.Index → C.Index → C.Index → ZMod 2) (σ : N _⦋2⦌) : ZMod 2 :=
    c (σ.val 0) (σ.val 1) (σ.val 2)
  let G (v : N _⦋1⦌ → ZMod 2) (i j : C.Index) : ZMod 2 :=
    if h : (TopCat.openCoverTupleIntersection (X := TopCat.of M) C.openSet ![i, j]).Nonempty then
      v ⟨![i, j], h⟩ else 0
  -- The faces of a simplex of the nerve omit one of its vertices.
  have hδ {k : ℕ} (m : Fin (k + 2)) (σ : N _⦋k + 1⦌) : (N.δ m σ).val = σ.val ∘ m.succAbove := by
    simp [N, SimplicialObject.δ, SimplexCategory.δ]
  have hsum (c : C.Index → C.Index → C.Index → ZMod 2)
      (hc : ∀ i j k l, ∀ b ∈ C.openSet i, b ∈ C.openSet j → b ∈ C.openSet k → b ∈ C.openSet l →
        c j k l + c i k l + c i j l + c i j k = 0) (τ : N _⦋2 + 1⦌) :
      ∑ m, F c (N.δ m τ) = 0 := by
    obtain ⟨b, hb⟩ := τ.property
    rw [TopCat.mem_openCoverTupleIntersection] at hb
    rw [Fin.sum_univ_four]
    simp only [F, hδ, Function.comp_apply, Fin.isValue, Fin.zero_succAbove, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, ne_eq, one_ne_zero, not_false_eq_true,
      Fin.succAbove_ne_zero_zero, Fin.one_succAbove_one, Fin.reduceEq]
    exact hc _ _ _ _ b (hb 0) (hb 1) (hb 2) (hb 3)
  have hG (v : N _⦋1⦌ → ZMod 2) (σ : N _⦋1 + 1⦌) : ∑ m, v (N.δ m σ) =
      G v (σ.val 1) (σ.val 2) + G v (σ.val 0) (σ.val 2) + G v (σ.val 0) (σ.val 1) := by
    have hedge (e : N _⦋1⦌) : v e = G v (e.val 0) (e.val 1) := by
      have he : ![e.val 0, e.val 1] = e.val := by ext m; fin_cases m <;> rfl
      simp only [G]
      rw [dite_eq_left (he ▸ e.property)]
      exact congrArg v (Subtype.ext he.symm)
    rw [Fin.sum_univ_three, hedge, hedge, hedge]
    -- The faces of `σ` omit its vertices `0`, `1` and `2`.
    simp only [Fin.isValue, hδ, Fin.succAbove_zero, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.succAbove, Fin.castSucc_zero, zero_lt_one, ↓reduceIte,
      Fin.castSucc_one, lt_self_iff_false, Fin.reduceLT]
  have hmk (i j k : C.Index) (b : M) (hi : b ∈ C.openSet i) (hj : b ∈ C.openSet j)
      (hk : b ∈ C.openSet k) :
      (TopCat.openCoverTupleIntersection (X := TopCat.of M) C.openSet ![i, j, k]).Nonempty :=
    ⟨b, by rw [TopCat.mem_openCoverTupleIntersection]; intro m; fin_cases m <;> assumption⟩
  obtain ⟨v, hv⟩ := C.exists_forall_eq_add_sum_modTwo (n := 1) hE (hsum c hc) (hsum c' hc')
    (fun ⟨v, hv⟩ ↦ h ⟨G v, fun i j k b hi hj hk ↦
      (hv ⟨![i, j, k], hmk i j k b hi hj hk⟩).trans (hG v _)⟩)
    (fun ⟨v, hv⟩ ↦ h' ⟨G v, fun i j k b hi hj hk ↦
      (hv ⟨![i, j, k], hmk i j k b hi hj hk⟩).trans (hG v _)⟩)
  exact ⟨G v, fun i j k b hi hj hk ↦ (hv ⟨![i, j, k], hmk i j k b hi hj hk⟩).trans
    (congrArg (_ + ·) (hG v _))⟩

end SmoothGoodCover

end TauCeti
