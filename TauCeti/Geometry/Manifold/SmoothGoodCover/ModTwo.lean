/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
public import TauCeti.Geometry.Manifold.SmoothGoodCover.SingularCohomology
import Mathlib.Algebra.CharP.Two
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph

/-!
# Top cocycles modulo two on a smooth good cover

Let `M` be a closed connected manifold of dimension `n`, not assumed orientable. Its top cohomology
`Hⁿ(M; ℤ/2)` has at most one nonzero class (`TauCeti.singularCohomology_modTwo_eq_of_ne_zero`): by
universal coefficients it is the dual of `Hₙ(M; ℤ/2)`, which embeds in the local homology at any
point.

On a smooth good cover `C` of `M`, Čech cohomology with constant coefficients is the singular
cohomology of `M` (`TauCeti.SmoothGoodCover.cechHomologyLocallyConstantIsoSingularCohomology`). So
two `ℤ/2`-valued top cocycles on the nerve of `C` which are not coboundaries differ by a coboundary
(`TauCeti.SmoothGoodCover.exists_forall_eq_add_sum_modTwo`). Over a surface this is restated for
functions of three indices (`TauCeti.SmoothGoodCover.exists_forall_eq_add_modTwo`), the form in
which the second Stiefel-Whitney class of a principal `SO(3)`-bundle arises from lifts of its
transition functions to `SU(2)`.

The manifold lies in `Type`, as in the comparison of Čech and singular cohomology.

## Main results

* `TauCeti.singularCohomology_modTwo_eq_of_ne_zero`: `Hⁿ(M; ℤ/2)` has at most one nonzero class.
* `TauCeti.SmoothGoodCover.exists_forall_eq_add_sum_modTwo`,
  `TauCeti.SmoothGoodCover.exists_forall_eq_add_modTwo`: two top cocycles modulo two which are not
  coboundaries differ by a coboundary.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 3.26 and Theorem 3.2
  (top homology of a closed manifold, universal coefficients).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §8 and §15 (Čech and singular cohomology of a good cover).
-/

public section

noncomputable section

open CategoryTheory Module MonoidalCategory TopologicalSpace Set
open scoped Simplicial

namespace TauCeti

universe w

section TopClass

section Field

variable (k : Type w) [Field k] {M E : Type w} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- The top singular homology of a closed connected manifold over a field is at most a line: it
embeds in the field, by restriction to the local homology at a point. -/
private theorem exists_injective_singularHomology_top {n : ℕ} (hn : finrank ℝ E = n) :
    ∃ f : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (ModuleCat.of k k)).obj (TopCat.of M) : ModuleCat.{w} k) →ₗ[k] k, Function.Injective f := by
  obtain ⟨x⟩ := ‹ConnectedSpace M›.toNonempty
  let e := (localHomologySingletonIso (ModuleCat.of k k) (chartAt E x) (mem_chart_source E x) hn)
  exact ⟨e.toLinearEquiv.toLinearMap ∘ₗ singularHomologyToLocalHomology (ModuleCat.of k k) x n,
    e.toLinearEquiv.injective.comp (singularHomologyToLocalHomology_injective _ hn x)⟩

end Field

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

/-- **The top cohomology modulo two has at most one nonzero class.** Let `M` be a closed connected
`n`-manifold. Two nonzero classes in the singular cohomology `Hⁿ(M; ℤ/2)` are equal. -/
theorem singularCohomology_modTwo_eq_of_ne_zero {n : ℕ} (hn : finrank ℝ E = n)
    {a b : (TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ (ZMod 2)) n}
    (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  have : FiniteDimensional ℝ E := .of_locallyCompact_manifold M (modelWithCornersSelf ℝ E)
  let X := TopCat.of M
  let f := Int.castRingHom (ZMod 2)
  -- The `ℤ`-linear structure found by instance search is equal to that of a category of modules.
  suffices ∀ (L : Linear ℤ (ModuleCat.{0} ℤ)) (a b : @TopCat.singularCohomology _ _ _ _
      (ModuleCat.of ℤ ℤ) ℤ _ L (ModuleCat.of ℤ (ZMod 2)) X n), a ≠ 0 → b ≠ 0 → a = b from
    this _ a b ha hb
  clear! a b
  intro L a b ha hb
  obtain rfl := Subsingleton.elim L ModuleCat.instLinear
  let _ : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  -- Change the chain coefficients to `ULift ℤ`, read `ZMod 2` as the restriction of scalars of
  -- the unit module, and then read the cochains over `ℤ` as cochains over `ZMod 2`.
  let v : ModuleCat.of ℤ (ZMod 2) ≅
      (ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{0} (ZMod 2))) :=
    (AddEquiv.toIntLinearEquiv (M := ModuleCat.of ℤ (ZMod 2))
      (M₂ := (ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{0} (ZMod 2))))
      (AddEquiv.refl (ZMod 2))).toModuleIso
  let e := X.singularCohomologyChainCoefficientIso ℤ (ModuleCat.of ℤ (ZMod 2)) integralCoeffIso n ≪≫
    X.singularCohomologyValueIso ℤ v n ≪≫
      (asIso (X.restrictScalarsCohomologyMap f (ModuleCat.uliftUnitToRestrictScalars f) n)).symm
  -- Over the field `ZMod 2` the cohomology is the dual of a space embedded in the line `ZMod 2`.
  let F := X.singularCohomologyDualEquiv (k := ZMod 2) n
  obtain ⟨ι, hι⟩ := exists_injective_singularHomology_top (ZMod 2) (M := M) hn
  have key (x y : Dual (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} (ZMod 2)) n).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj X))
      (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
    have two (r s : ZMod 2) (hr : r ≠ 0) (hs : s ≠ 0) : r = s := by revert r s; decide
    ext u
    by_cases hu : u = 0
    · simp [hu]
    have huniq (w) (hw : w ≠ 0) : w = u :=
      hι (two _ _ (by simpa using hι.ne hw) (by simpa using hι.ne hu))
    have hne (z : Dual (ZMod 2) (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{0} (ZMod 2)) n).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj X))
        (hz : z ≠ 0) : z u ≠ 0 :=
      fun h ↦ hz (LinearMap.ext fun w ↦ by
        by_cases hw : w = 0
        · simp [hw]
        · simp [huniq w hw, h])
    exact two _ _ (hne x hx) (hne y hy)
  have hinj : Function.Injective fun c ↦ F (e.hom c) :=
    F.injective.comp e.toLinearEquiv.injective
  have hzero : F (e.hom 0) = 0 := (congrArg F (map_zero e.toLinearEquiv)).trans (map_zero F)
  exact hinj (key _ _ (fun h ↦ ha (hinj (h.trans hzero.symm)))
    fun h ↦ hb (hinj (h.trans hzero.symm)))

end TopClass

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
  have hsum (c : C.Index → C.Index → C.Index → ZMod 2)
      (hc : ∀ i j k l, ∀ b ∈ C.openSet i, b ∈ C.openSet j → b ∈ C.openSet k → b ∈ C.openSet l →
        c j k l + c i k l + c i j l + c i j k = 0) (τ : N _⦋2 + 1⦌) :
      ∑ m, F c (N.δ m τ) = 0 := by
    obtain ⟨b, hb⟩ := τ.property
    rw [TopCat.mem_openCoverTupleIntersection] at hb
    rw [Fin.sum_univ_four]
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
    rfl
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
