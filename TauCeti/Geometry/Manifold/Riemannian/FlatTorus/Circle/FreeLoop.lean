/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Circle.Cut
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.HomotopyClass
public import TauCeti.Topology.PathSpace.Moore.Comparison.FreeLoop
import TauCeti.AlgebraicTopology.UniversalCover.Torus.LoopSpace
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.PathSpace.Moore.Covering

/-!
# The free loop space of the flat circle from its broken-geodesic approximation

The free loop space `𝓛S¹` of the flat circle `S¹ = ℝ / ℤ` (`TauCeti.FlatTorus 1`) is approximated
by the closed broken geodesics `geoⁿ : 𝓛ⁿS¹ → 𝓛S¹` through the tuples of Abouzaid's distance cuts
`𝓛ⁿS¹ = {q ∈ (S¹)ⁿ⁺¹ | d(qᵢ, qᵢ₋₁) ≤ δᵢ}` (`TauCeti.Manifold.cyclicDistanceCutBrokenGeodesic`).
The path components of the cuts are indexed by the winding numbers of their tuples
(`TauCeti.FlatTorus.cyclicDistanceCutZerothHomotopyEquiv`). This file identifies these winding
numbers on the free loops, and shows that they index the path components of `𝓛S¹`, compatibly
with the broken geodesics and the maps of the sequence of cuts.

* **The winding number of a tuple is that of its broken geodesic.** Let `π : ℝ → S¹` be the
  projection (`TauCeti.FlatTorus.circleMk`). Every Moore path of `S¹` lifts through `π`
  (`IsCoveringMap.mooreLiftingFunction`), and when every cut-off is below `1 / 2` every
  lift `Γ` of the closed broken geodesic `geoⁿ(q)`, a loop of duration `L`, has displacement
  `Γ(L) - Γ(0)` equal to the winding number `k` of `q`
  (`TauCeti.FlatTorus.cyclicDistanceCutWinding_eq_sub_of_circleMk_comp_eq`). Indeed on each arc
  the loop stays within `1 / 2` of the vertex it leaves, where `π` is isometric, so the lift runs
  through the vertices of a lift of `q` of winding number `k`.
* **The winding number is compatible with the sequence of cuts**: repeating the first vertex,
  the map `𝓛ⁿS¹ → 𝓛ⁿ⁺¹S¹` of the approximation, keeps it
  (`TauCeti.FlatTorus.cyclicDistanceCutWinding_cyclicDistanceCutFunctor_map`).
* **The path components of `𝓛S¹` are indexed by the winding numbers**
  (`TauCeti.FlatTorus.mooreFreeLoopZerothHomotopyEquiv`). Every free loop is joined to a broken
  geodesic, and two broken geodesics joined in `𝓛S¹` come from tuples joined in a later cut
  (`TauCeti.Manifold.exists_cyclicDistanceCutBrokenGeodesic_comp_homotopic_of_compactSpace`,
  `TauCeti.Manifold.exists_cyclicDistanceCutFunctor_map_comp_homotopic`, applied to maps out of a
  point, as `TauCeti.Manifold.exists_joined_cyclicDistanceCutBrokenGeodesic` and
  `TauCeti.Manifold.exists_joined_cyclicDistanceCutFunctor_map`). So the component of `geoⁿ(q)` is
  determined by the winding number of `q`, and every integer occurs once the cut-offs add up to
  more than its absolute value. Read informally, this is the colimit of the components of the
  cuts, in which the component of winding number `k` of `𝓛ⁿS¹` maps to the component of winding
  number `k` of `𝓛ⁿ⁺¹S¹`; no colimit over the cuts is formalized here.
* **The index of a component is the winding number of each of its loops.** The loops along a path
  in `𝓛S¹` lift together to `ℝ`, so joined free loops have lifts with the same displacement
  (`TauCeti.FlatTorus.sub_eq_sub_of_joined`). Hence the component of every free loop `γ` is
  indexed by the displacement of its lifts
  (`TauCeti.FlatTorus.mooreFreeLoopZerothHomotopyEquiv_mk_eq_sub`), and the equivalence does not
  depend on the cut-offs
  (`TauCeti.FlatTorus.mooreFreeLoopZerothHomotopyEquiv_eq_mooreFreeLoopZerothHomotopyEquiv`).
* **Each path component is homotopy equivalent to the circle**
  (`TauCeti.FlatTorus.mooreFreeLoopPathComponentHomotopyEquiv`), through evaluation at the base
  point. The flat circle is homeomorphic to the unit circle `Circle`
  (`TauCeti.FlatTorus.homeomorphCircle`), a topological group whose contractible loops at `1` form
  a contractible space, and every path component of the free loop space of such a group is
  homotopy equivalent to the group (`TauCeti.MooreFreeLoopSpace.pathComponentGroupHomotopyEquiv`).
  So `𝓛S¹` has one path component for each winding number, each homotopy equivalent to `S¹`.

For the unit circle `Circle` of `ℂ` the same components are read off from the degree of a loop
(`Circle.mooreFreeLoopComponentsEquivInt`); here they come from the finite-dimensional
approximation through which Morse homology of the free loop space is defined.

## Main results

* `TauCeti.FlatTorus.cyclicDistanceCutWinding_eq_sub_of_circleMk_comp_eq`: the winding number of a
  tuple of the cut is the displacement of every lift of its broken geodesic.
* `TauCeti.FlatTorus.sub_eq_sub_of_joined`: joined free loops have lifts with the same
  displacement.
* `TauCeti.FlatTorus.mooreFreeLoopZerothHomotopyEquiv`: the path components of the free loop
  space of the flat circle are indexed by the integers, the component of `geoⁿ(q)` by the winding
  number of `q` (`TauCeti.FlatTorus.mooreFreeLoopZerothHomotopyEquiv_mk`), and the component of
  every free loop by the displacement of its lifts
  (`TauCeti.FlatTorus.mooreFreeLoopZerothHomotopyEquiv_mk_eq_sub`), whatever the cut-offs
  (`TauCeti.FlatTorus.mooreFreeLoopZerothHomotopyEquiv_eq_mooreFreeLoopZerothHomotopyEquiv`).
* `TauCeti.FlatTorus.mooreFreeLoopPathComponentHomotopyEquiv`: every path component of the free
  loop space of the flat circle is homotopy equivalent to the circle, through evaluation at the
  base point.

## References

* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §1.1 (lifts of paths in the
  circle).
-/

public section

noncomputable section

open Bundle CategoryTheory Function Metric Set TauCeti.Manifold
open scoped NNReal Manifold ContinuousMap

namespace TauCeti.FlatTorus

local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

/-! ### The winding number of a free loop -/

/-- A path `p` of free loops of the flat circle lifts to `ℝ` as a whole: there is a continuous
`Λ` on `[0, 1] × ℝ≥0` with `Λ (u, ·)` a lift of the loop `p u`. -/
private theorem exists_lift_path {γ γ' : MooreFreeLoopSpace (FlatTorus 1)} (p : Path γ γ') :
    ∃ Λ : C(unitInterval × ℝ≥0, ℝ), ∀ u t, circleMk (Λ (u, t)) = (p u).toMoorePath t := by
  have hg : Continuous fun x : ℝ × ℝ ↦ (p.extend x.1).toMoorePath x.2.toNNReal :=
    MoorePath.continuous_eval.comp ((MooreFreeLoopSpace.continuous_toMoorePath.comp
      (p.continuous_extend.comp continuous_fst)).prodMk
        (continuous_real_toNNReal.comp continuous_snd))
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
    ⟨left_mem_Icc.2 zero_le_one, mem_Ici.2 le_rfl⟩
  obtain ⟨F, hF, -, hFg⟩ := isCoveringMap_circleMk.exists_continuousOn_lift_of_convex
    ((convex_Icc 0 1).prod (convex_Ici 0)) hg.continuousOn h0 (circleMk_surjective _).choose_spec
  have hmem (x : unitInterval × ℝ≥0) : ((x.1 : ℝ), (x.2 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ) :=
    ⟨x.1.property, mem_Ici.2 x.2.property⟩
  refine ⟨⟨fun x ↦ F ((x.1 : ℝ), (x.2 : ℝ)), hF.comp_continuous (by fun_prop) hmem⟩,
    fun u t ↦ ?_⟩
  have h := hFg (hmem (u, t))
  simp only [Function.comp_apply, Real.toNNReal_coe, Path.extend_extends'] at h
  exact h

/-- A Moore path of the flat circle lifts to `ℝ`, by the lifting function of the covering
`π : ℝ → S¹` on Moore paths. -/
private theorem exists_circleMk_comp_eq_toMoorePath (γ : MoorePath (FlatTorus 1)) :
    ∃ Γ : C(ℝ≥0, ℝ), circleMk ∘ Γ = γ := by
  obtain ⟨s, hs⟩ := circleMk_surjective γ.source
  let p : C(ℝ, FlatTorus 1) := ⟨circleMk, continuous_circleMk⟩
  exact ⟨((isCoveringMap_circleMk : IsCoveringMap p).mooreLiftingFunction.lift s γ
    hs.symm).toContinuousMap, funext fun t ↦ MooreLiftingFunction.apply_lift (p := p) _ _ _ _ t⟩

/-- **Joined free loops of the flat circle have the same winding number**: lifts to `ℝ` of two free
loops joined by a path in the free loop space have the same displacement over the duration of the
loop. The loops along the path lift together, and the displacements of the lifts are integers
depending continuously on the parameter. -/
theorem sub_eq_sub_of_joined {γ γ' : MooreFreeLoopSpace (FlatTorus 1)} (hj : Joined γ γ')
    {Γ Γ' : C(ℝ≥0, ℝ)} (hΓ : circleMk ∘ Γ = γ.toMoorePath)
    (hΓ' : circleMk ∘ Γ' = γ'.toMoorePath) :
    Γ γ.length - Γ 0 = Γ' γ'.length - Γ' 0 := by
  set p := hj.somePath
  obtain ⟨Λ, hΛ⟩ := exists_lift_path p
  have hΛu (u : unitInterval) : circleMk ∘ Λ.curry u = (p u).toMoorePath :=
    funext fun t ↦ hΛ u t
  -- `Λ (u, (p u).length)` and `Λ (u, 0)` lift the same point, since `p u` is a loop, so their
  -- difference does not depend on `u`.
  have hu := sub_eq_sub_of_circleMk_comp_eq_circleMk_comp
    (f := fun u ↦ Λ (u, (p u).length)) (g := fun u ↦ Λ (u, 0))
    (Λ.continuous.comp (continuous_id.prodMk
      (MooreFreeLoopSpace.continuous_length.comp p.continuous)))
    (Λ.continuous.comp (continuous_id.prodMk continuous_const))
    (funext fun u ↦ by
      simp only [Function.comp_apply]
      rw [hΛ, hΛ, ← MooreFreeLoopSpace.length_toMoorePath, ← MoorePath.target_def,
        ← MoorePath.source_def, MooreFreeLoopSpace.target_toMoorePath,
        MooreFreeLoopSpace.source_toMoorePath]) 0 1
  -- At the ends of the path, the displacements of `Γ` and `Γ'` are those of `Λ (0, ·)` and
  -- `Λ (1, ·)`.
  have hγ : Γ γ.length - Γ 0 = Λ (0, (p 0).length) - Λ (0, 0) := by
    rw [show γ.length = (p 0).length by rw [Path.source]]
    exact sub_eq_sub_of_circleMk_comp_eq_circleMk_comp Γ.continuous (Λ.curry 0).continuous
      ((hΓ.trans (by rw [Path.source])).trans (hΛu 0).symm) _ _
  have hγ' : Γ' γ'.length - Γ' 0 = Λ (1, (p 1).length) - Λ (1, 0) := by
    rw [show γ'.length = (p 1).length by rw [Path.target]]
    exact sub_eq_sub_of_circleMk_comp_eq_circleMk_comp Γ'.continuous (Λ.curry 1).continuous
      ((hΓ'.trans (by rw [Path.target])).trans (hΛu 1).symm) _ _
  rw [hγ, hγ']
  linarith

/-! ### The winding number of a broken geodesic -/

section Lift

variable {r : ℝ} (hr : ∀ q : FlatTorus 1, IsNormalDomain 𝓘(ℝ, ℝ¹) (FlatTorus 1) q (ball 0 r))

include hr in
/-- Along the arc of a closed broken geodesic from `q i` to `q (i + 1)`, a lift of the loop ends at
the lift `b` of `q (i + 1)` when `b` is within `1 / 2` of the starting point of the lift of the
arc: the arc stays within its length `< 1 / 2` of `q i`, where the projection is isometric. -/
private theorem lift_apply_partialSum_succ {n : ℕ} (q : Fin (n + 1) → FlatTorus 1)
    (h : ∀ i, dist (q i) (q (i - 1)) < r) {Γ : C(ℝ≥0, ℝ)}
    (hΓ : circleMk ∘ Γ = (brokenGeodesicLoop hr n q h).toMoorePath) (i : Fin (n + 1)) {b : ℝ}
    (hb : circleMk b = q (i + 1))
    (hab : |b - Γ (Fin.partialSum (fun k ↦ nndist (q k) (q (k + 1))) i.castSucc)| < 1 / 2) :
    Γ (Fin.partialSum (fun k ↦ nndist (q k) (q (k + 1))) i.succ) = b := by
  set T := Fin.partialSum (fun k ↦ nndist (q k) (q (k + 1))) i.castSucc with hT
  set d := nndist (q i) (q (i + 1)) with hd
  set p : {p : FlatTorus 1 × FlatTorus 1 // dist p.1 p.2 < r} :=
    ⟨(q i, q (i + 1)), dist_add_one_lt_of_forall_dist_sub_one_lt h i⟩ with hp
  have hlift (t : ℝ≥0) : circleMk (Γ t) = (brokenGeodesicLoop hr n q h).toMoorePath t :=
    congrFun hΓ t
  have ha : circleMk (Γ T) = q i := by
    rw [hlift, brokenGeodesicLoop_apply_partialSum hr n q h i]
  -- On the arc, the loop is at the point of time `t` of the geodesic segment from `q i`, which is
  -- at distance `t` from `q i`.
  have hdist (t : ℝ≥0) (ht : t ≤ d) : dist (circleMk (Γ (T + t))) (q i) = t := by
    rw [hlift, brokenGeodesicLoop_apply_partialSum_add hr n q h i ht, ← hp]
    have h0 : geodesicSegment hr p 0 = q i :=
      (MoorePath.source_def _).symm.trans (source_geodesicSegment hr p)
    rw [← h0, dist_geodesicSegment_apply hr p (by rw [length_geodesicSegment]; exact ht) zero_le,
      NNReal.coe_zero, sub_zero, NNReal.abs_eq]
  have hdlt : (d : ℝ) < 1 / 2 := by
    rw [hd, coe_nndist, ← ha, ← hb]
    exact (dist_circleMk_circleMk_le _ _).trans_lt (by rwa [abs_sub_comm])
  -- So the lift stays within `1 / 2` of `Γ T` along the arc: otherwise it would reach distance
  -- exactly `1 / 2`, where the projection is isometric, at a time `s ≤ d < 1 / 2`.
  have hnear (t : ℝ≥0) (ht : t ≤ d) : |Γ (T + t) - Γ T| < 1 / 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have hg : ContinuousOn (fun s : ℝ≥0 ↦ |Γ (T + s) - Γ T|) (Icc 0 t) := by fun_prop
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hg
      ⟨by simp only [add_zero, sub_self, abs_zero]; norm_num, hcon⟩
    beta_reduce at hgs
    have hiso := dist_circleMk_circleMk_of_abs_sub_le hgs.le
    rw [ha, hdist s (hs.2.trans ht), hgs] at hiso
    have hst : (s : ℝ) ≤ d := by exact_mod_cast hs.2.trans ht
    linarith
  have hend : circleMk (Γ (T + d)) = q (i + 1) := by
    rw [hlift, brokenGeodesicLoop_apply_partialSum_add hr n q h i le_rfl, ← hp]
    calc geodesicSegment hr p d = geodesicSegment hr p (geodesicSegment hr p).length := by
          rw [length_geodesicSegment]
      _ = q (i + 1) := (MoorePath.target_def _).symm.trans (target_geodesicSegment hr p)
  rw [Fin.partialSum_succ, ← hT, ← hd]
  refine eq_of_circleMk_eq_of_abs_sub_lt_one (hend.trans hb.symm) ?_
  calc |Γ (T + d) - b| ≤ |Γ (T + d) - Γ T| + |b - Γ T| := by
        rw [abs_sub_comm b]
        exact abs_sub_le _ _ _
    _ < 1 / 2 + 1 / 2 := add_lt_add (hnear d le_rfl) hab
    _ = 1 := by norm_num

include hr in
/-- **The winding number of a tuple of the cut is the winding number of its broken geodesic**:
when every cut-off is less than `1 / 2`, every lift `Γ` to `ℝ` of the closed broken geodesic
`geoⁿ(q)` through a tuple `q` of the distance cut of the flat circle, a loop of duration `L`, has
displacement `Γ(L) - Γ(0)` the winding number of `q`. Such lifts exist
(`IsCoveringMap.mooreLiftingFunction`). -/
theorem cyclicDistanceCutWinding_eq_sub_of_circleMk_comp_eq {n : ℕ} {δ : Fin (n + 1) → ℝ}
    (hδr : ∀ i, δ i < r) (hδ : ∀ i, δ i < 1 / 2) (q : cyclicDistanceCut (X := FlatTorus 1) δ)
    {Γ : C(ℝ≥0, ℝ)} (hΓ : circleMk ∘ Γ = (cyclicDistanceCutBrokenGeodesic hr hδr q).toMoorePath) :
    (cyclicDistanceCutWinding q : ℝ) =
      Γ (cyclicDistanceCutBrokenGeodesic hr hδr q).length - Γ 0 := by
  rw [cyclicDistanceCutBrokenGeodesic_apply hr hδr q] at hΓ ⊢
  set h : ∀ i, dist (q.val i) (q.val (i - 1)) < r :=
    fun i ↦ (mem_cyclicDistanceCut.1 q.property i).trans_lt (hδr i)
  set w := cyclicDistanceCutWinding q
  obtain ⟨y, hy, hyq⟩ := exists_mem_cyclicDistanceCutLifts_cyclicDistanceCutWinding q
  -- Translate the lift of `q` so that it starts at `Γ 0`, which lies over `q 0`.
  have hΓ0 : circleMk (Γ 0) = q.val 0 := by
    rw [← Function.comp_apply (f := circleMk), hΓ, ← MoorePath.source_def,
      MooreFreeLoopSpace.source_toMoorePath, basepoint_brokenGeodesicLoop]
  obtain ⟨c, hc⟩ := circleMk_eq_circleMk_iff.1 (hΓ0.trans (congrFun hyq 0).symm)
  set y' : Fin (n + 1) → ℝ := fun i ↦ y i + c
  have hy' : y' ∈ cyclicDistanceCutLifts δ w := add_const_mem_cyclicDistanceCutLifts hy c
  have hy'q (i : Fin (n + 1)) : circleMk (y' i) = q.val i := by
    rw [circleMk_add_intCast]
    exact congrFun hyq i
  rw [mem_cyclicDistanceCutLifts_iff_zero_and_succ] at hy'
  -- The lift runs through the vertices of `y'`, at the partial sums of the edge lengths.
  have hvert (i : Fin (n + 1)) :
      Γ (Fin.partialSum (fun k ↦ nndist (q.val k) (q.val (k + 1))) i.castSucc) = y' i := by
    induction i using Fin.induction with
    | zero => rw [Fin.castSucc_zero, Fin.partialSum_zero, hc]
    | succ j ih =>
      rw [← Fin.succ_castSucc]
      refine lift_apply_partialSum_succ hr q.val h hΓ j.castSucc ?_ ?_
      · rw [Fin.coeSucc_eq_succ, hy'q]
      · rw [ih]
        exact (hy'.2 j).trans_lt (hδ _)
  -- The last arc ends at `y' 0 + w`, the lift of `q 0` closing the polygon.
  have hlast := lift_apply_partialSum_succ hr q.val h hΓ (Fin.last n) (b := y' 0 + w)
    (by rw [circleMk_add_intCast, hy'q, Fin.last_add_one])
    (by
      rw [hvert, show y' 0 + w - y' (Fin.last n) = y' 0 - y' (Fin.last n) + w by ring]
      exact hy'.1.trans_lt (hδ 0))
  rw [Fin.succ_last, ← length_brokenGeodesicLoop_eq_partialSum hr n q.val h] at hlast
  rw [hlast, hc]
  ring

end Lift

/-! ### The path components of the free loop space -/

section Components

variable {r : ℝ} (hr : ∀ q : FlatTorus 1, IsNormalDomain 𝓘(ℝ, ℝ¹) (FlatTorus 1) q (ball 0 r))
  {δ : (n : ℕ) → Fin (n + 1) → ℝ} (hpos : 0 < δ 0 0) (hlt : ∀ n i, δ n i < r)
  (hhalf : ∀ n i, δ n i < 1 / 2) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j)

include hpos hhalf hδ in
/-- Every integer is the winding number of a tuple of some distance cut, since the sum of the
cut-offs of `𝓛ⁿS¹` is at least `(n + 1) δ₀₀`. -/
private theorem exists_cyclicDistanceCutWinding_eq (k : ℤ) :
    ∃ n, ∃ q : cyclicDistanceCut (X := FlatTorus 1) (δ n), cyclicDistanceCutWinding q = k := by
  obtain ⟨N, hN⟩ := exists_nat_ge (|(k : ℝ)| / δ 0 0)
  have hge (i : Fin (N + 2)) : δ 0 0 ≤ δ (N + 1) i :=
    cutoff_le_of_forall_le_succ_of_lt hδ (Nat.succ_pos N) 0 i
  refine ⟨N + 1, (exists_cyclicDistanceCutWinding_eq_iff (fun i ↦ hpos.le.trans (hge i))
    (hhalf _) k).2 ?_⟩
  calc |(k : ℝ)| ≤ N * δ 0 0 := (div_le_iff₀ hpos).1 hN
    _ ≤ (N + 2 : ℕ) * δ 0 0 := by gcongr; exact_mod_cast Nat.le_add_right N 2
    _ = ∑ _i : Fin (N + 2), δ 0 0 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ ∑ i, δ (N + 1) i := Finset.sum_le_sum fun i _ ↦ hge i

/-- The path component of the free loop space containing the broken geodesics of winding
number `k`. -/
private def windingComponent (k : ℤ) : ZerothHomotopy (MooreFreeLoopSpace (FlatTorus 1)) :=
  ZerothHomotopy.mk (cyclicDistanceCutBrokenGeodesic hr
    (hlt (exists_cyclicDistanceCutWinding_eq hpos hhalf hδ k).choose)
    (exists_cyclicDistanceCutWinding_eq hpos hhalf hδ k).choose_spec.choose)

include hpos hhalf hδ in
/-- Two tuples of the same distance cut have broken geodesics joined in the free loop space exactly
when they have the same winding number: if the broken geodesics are joined, then so are the tuples
in a later cut. -/
private theorem joined_cyclicDistanceCutBrokenGeodesic_iff_of_eq {n : ℕ}
    (q q' : cyclicDistanceCut (X := FlatTorus 1) (δ n)) :
    Joined (cyclicDistanceCutBrokenGeodesic hr (hlt n) q)
        (cyclicDistanceCutBrokenGeodesic hr (hlt n) q') ↔
      cyclicDistanceCutWinding q = cyclicDistanceCutWinding q' := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk, hj⟩ := exists_joined_cyclicDistanceCutFunctor_map hr hpos hlt hδ h
    rw [← cyclicDistanceCutWinding_cyclicDistanceCutFunctor_map hpos.le hδ hhalf (homOfLE hk) q,
      ← cyclicDistanceCutWinding_cyclicDistanceCutFunctor_map hpos.le hδ hhalf (homOfLE hk) q']
    exact (joinedIn_cyclicDistanceCut_iff (hhalf _) (Subtype.property _) (Subtype.property _)).1
      ((joinedIn_iff_joined (Subtype.property _) (Subtype.property _)).2 hj)
  · exact ((joinedIn_iff_joined q.property q'.property).1
      ((joinedIn_cyclicDistanceCut_iff (hhalf _) q.property q'.property).2 h)).map
        (cyclicDistanceCutBrokenGeodesic hr (hlt n)).continuous

include hpos hhalf hδ in
/-- Two tuples of distance cuts have broken geodesics joined in the free loop space exactly when
they have the same winding number: both are pushed to a common later cut. -/
private theorem joined_cyclicDistanceCutBrokenGeodesic_iff {n m : ℕ}
    (q : cyclicDistanceCut (X := FlatTorus 1) (δ n))
    (q' : cyclicDistanceCut (X := FlatTorus 1) (δ m)) :
    Joined (cyclicDistanceCutBrokenGeodesic hr (hlt n) q)
        (cyclicDistanceCutBrokenGeodesic hr (hlt m) q') ↔
      cyclicDistanceCutWinding q = cyclicDistanceCutWinding q' := by
  rw [← cyclicDistanceCutWinding_cyclicDistanceCutFunctor_map hpos.le hδ hhalf
      (homOfLE (Nat.le_add_right n m)),
    ← cyclicDistanceCutWinding_cyclicDistanceCutFunctor_map hpos.le hδ hhalf
      (homOfLE (Nat.le_add_left m n)),
    ← cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutFunctor_map hr hlt hpos.le hδ
      (homOfLE (Nat.le_add_right n m)),
    ← cyclicDistanceCutBrokenGeodesic_cyclicDistanceCutFunctor_map hr hlt hpos.le hδ
      (homOfLE (Nat.le_add_left m n))]
  exact joined_cyclicDistanceCutBrokenGeodesic_iff_of_eq hr hpos hlt hhalf hδ _ _

/-- The component of the broken geodesic through a tuple is the component of the winding number of
the tuple. -/
private theorem windingComponent_cyclicDistanceCutWinding {n : ℕ}
    (q : cyclicDistanceCut (X := FlatTorus 1) (δ n)) :
    windingComponent hr hpos hlt hhalf hδ (cyclicDistanceCutWinding q) =
      ZerothHomotopy.mk (cyclicDistanceCutBrokenGeodesic hr (hlt n) q) :=
  ZerothHomotopy.sound ((joined_cyclicDistanceCutBrokenGeodesic_iff hr hpos hlt hhalf hδ _ q).2
    (exists_cyclicDistanceCutWinding_eq hpos hhalf hδ _).choose_spec.choose_spec).somePath

private theorem bijective_windingComponent :
    Bijective (windingComponent hr hpos hlt hhalf hδ) := by
  refine ⟨fun k k' hkk' ↦ ?_, fun γ ↦ ?_⟩
  · obtain ⟨hq, hq'⟩ := And.intro
      (exists_cyclicDistanceCutWinding_eq hpos hhalf hδ k).choose_spec.choose_spec
      (exists_cyclicDistanceCutWinding_eq hpos hhalf hδ k').choose_spec.choose_spec
    rw [← hq, ← hq']
    exact (joined_cyclicDistanceCutBrokenGeodesic_iff hr hpos hlt hhalf hδ _ _).1
      (Quotient.exact hkk')
  · induction γ with | mk γ =>
    obtain ⟨n, q, hq⟩ := exists_joined_cyclicDistanceCutBrokenGeodesic hr hpos hlt hδ γ
    exact ⟨_, (windingComponent_cyclicDistanceCutWinding hr hpos hlt hhalf hδ q).trans
      (ZerothHomotopy.sound hq.somePath)⟩

/-- **The path components of the free loop space of the flat circle are indexed by the
integers**, recovered from the distance cuts: the component of the closed broken geodesic through
a tuple `q` of a cut is indexed by the winding number of `q`
(`TauCeti.FlatTorus.mooreFreeLoopZerothHomotopyEquiv_mk`), which is the displacement of its lifts
to `ℝ` (`TauCeti.FlatTorus.cyclicDistanceCutWinding_eq_sub_of_circleMk_comp_eq`). Here the
cut-offs `δ n i` start positive, grow from each stage to the next, and are less than `1 / 2` and
than a radius `r` at which every tangent ball is a normal domain. -/
def mooreFreeLoopZerothHomotopyEquiv : ZerothHomotopy (MooreFreeLoopSpace (FlatTorus 1)) ≃ ℤ :=
  (Equiv.ofBijective _ (bijective_windingComponent hr hpos hlt hhalf hδ)).symm

/-- The component of the closed broken geodesic `geoⁿ(q)` through a tuple `q` of a distance cut is
indexed by the winding number of `q`. -/
theorem mooreFreeLoopZerothHomotopyEquiv_mk {n : ℕ}
    (q : cyclicDistanceCut (X := FlatTorus 1) (δ n)) :
    mooreFreeLoopZerothHomotopyEquiv hr hpos hlt hhalf hδ
        (ZerothHomotopy.mk (cyclicDistanceCutBrokenGeodesic hr (hlt n) q)) =
      cyclicDistanceCutWinding q := by
  rw [mooreFreeLoopZerothHomotopyEquiv, Equiv.symm_apply_eq, Equiv.ofBijective_apply,
    windingComponent_cyclicDistanceCutWinding]

/-- **The component of a free loop of the flat circle is indexed by its winding number**: for
every lift `Γ` to `ℝ` of a free loop `γ` of duration `L`, the index of the component of `γ` is the
displacement `Γ(L) - Γ(0)`. Such lifts exist (`IsCoveringMap.mooreLiftingFunction`). -/
theorem mooreFreeLoopZerothHomotopyEquiv_mk_eq_sub (γ : MooreFreeLoopSpace (FlatTorus 1))
    {Γ : C(ℝ≥0, ℝ)} (hΓ : circleMk ∘ Γ = γ.toMoorePath) :
    (mooreFreeLoopZerothHomotopyEquiv hr hpos hlt hhalf hδ (ZerothHomotopy.mk γ) : ℝ) =
      Γ γ.length - Γ 0 := by
  -- `γ` is joined to a broken geodesic, whose lifts have displacement the winding number.
  obtain ⟨n, q, hq⟩ := exists_joined_cyclicDistanceCutBrokenGeodesic hr hpos hlt hδ γ
  obtain ⟨Λ, hΛ⟩ := exists_circleMk_comp_eq_toMoorePath
    (cyclicDistanceCutBrokenGeodesic hr (hlt n) q).toMoorePath
  rw [← ZerothHomotopy.sound hq.somePath, mooreFreeLoopZerothHomotopyEquiv_mk,
    cyclicDistanceCutWinding_eq_sub_of_circleMk_comp_eq hr (hlt n) (hhalf n) q hΛ]
  exact sub_eq_sub_of_joined hq hΛ hΓ

/-- **The index of the components of the free loop space does not depend on the cut-offs**: the
equivalences built from any two admissible choices of normal radius and cut-offs agree, since both
send the component of a free loop to the displacement of its lifts. -/
theorem mooreFreeLoopZerothHomotopyEquiv_eq_mooreFreeLoopZerothHomotopyEquiv {r' : ℝ}
    (hr' : ∀ q : FlatTorus 1, IsNormalDomain 𝓘(ℝ, ℝ¹) (FlatTorus 1) q (ball 0 r'))
    {δ' : (n : ℕ) → Fin (n + 1) → ℝ} (hpos' : 0 < δ' 0 0) (hlt' : ∀ n i, δ' n i < r')
    (hhalf' : ∀ n i, δ' n i < 1 / 2) (hδ' : ∀ n i j, δ' n i ≤ δ' (n + 1) j) :
    mooreFreeLoopZerothHomotopyEquiv hr hpos hlt hhalf hδ =
      mooreFreeLoopZerothHomotopyEquiv hr' hpos' hlt' hhalf' hδ' := by
  ext x
  induction x with | mk γ =>
  obtain ⟨Γ, hΓ⟩ := exists_circleMk_comp_eq_toMoorePath γ.toMoorePath
  exact_mod_cast (mooreFreeLoopZerothHomotopyEquiv_mk_eq_sub hr hpos hlt hhalf hδ γ hΓ).trans
    (mooreFreeLoopZerothHomotopyEquiv_mk_eq_sub hr' hpos' hlt' hhalf' hδ' γ hΓ).symm

end Components

/-! ### The homotopy type of the path components -/

/-- **Every path component of the free loop space of the flat circle is homotopy equivalent to the
circle**: on the path component of a free Moore loop `γ` of `S¹ = ℝ / ℤ`, evaluation at the base
point is a homotopy equivalence onto `S¹`. With the indexing of the path components by the
integers (`TauCeti.FlatTorus.mooreFreeLoopZerothHomotopyEquiv`), `𝓛S¹` has one path component
for each winding number, each homotopy equivalent to `S¹`. Through the homeomorphism of `S¹` with
the unit circle (`TauCeti.FlatTorus.homeomorphCircle`) this is the statement for the topological
group `Circle` (`TauCeti.MooreFreeLoopSpace.pathComponentGroupHomotopyEquiv`). -/
def mooreFreeLoopPathComponentHomotopyEquiv (γ : MooreFreeLoopSpace (FlatTorus 1)) :
    pathComponent γ ≃ₕ FlatTorus 1 :=
  ((MooreFreeLoopSpace.mapHomeomorph homeomorphCircle).pathComponent rfl).toHomotopyEquiv.trans <|
    (MooreFreeLoopSpace.pathComponentGroupHomotopyEquiv _).trans
      homeomorphCircle.symm.toHomotopyEquiv

/-- `TauCeti.FlatTorus.mooreFreeLoopPathComponentHomotopyEquiv` is evaluation at the base
point. -/
@[simp]
theorem mooreFreeLoopPathComponentHomotopyEquiv_apply (γ : MooreFreeLoopSpace (FlatTorus 1))
    (δ : pathComponent γ) :
    mooreFreeLoopPathComponentHomotopyEquiv γ δ =
      (δ : MooreFreeLoopSpace (FlatTorus 1)).basepoint := by
  simp [mooreFreeLoopPathComponentHomotopyEquiv, -Homeomorph.symm_toHomotopyEquiv]

/-- The homotopy inverse of `TauCeti.FlatTorus.mooreFreeLoopPathComponentHomotopyEquiv γ` sends `x`
to the free loop `t ↦ γ(t) x` of duration one, the product being taken in the unit circle `Circle`
through `TauCeti.FlatTorus.homeomorphCircle`. -/
@[simp]
theorem coe_mooreFreeLoopPathComponentHomotopyEquiv_symm_apply
    (γ : MooreFreeLoopSpace (FlatTorus 1)) (x : FlatTorus 1) :
    ((mooreFreeLoopPathComponentHomotopyEquiv γ).symm x : MooreFreeLoopSpace (FlatTorus 1)) =
      MooreFreeLoopSpace.map homeomorphCircle.symm
        (MooreFreeLoopSpace.ofCircleMap
          (MooreFreeLoopSpace.toCircleMap (MooreFreeLoopSpace.map homeomorphCircle γ) *
            ContinuousMap.const Circle (homeomorphCircle x))) := by
  rw [mooreFreeLoopPathComponentHomotopyEquiv, ContinuousMap.HomotopyEquiv.symm_trans,
    ContinuousMap.HomotopyEquiv.symm_trans, ContinuousMap.HomotopyEquiv.trans_apply,
    ContinuousMap.HomotopyEquiv.trans_apply, ← Homeomorph.symm_toHomotopyEquiv,
    ← Homeomorph.symm_toHomotopyEquiv, Homeomorph.symm_symm, Homeomorph.coe_toHomotopyEquiv,
    Homeomorph.coe_toHomotopyEquiv, Homeomorph.coe_pathComponent_symm_apply,
    MooreFreeLoopSpace.coe_pathComponentGroupHomotopyEquiv_symm_apply,
    MooreFreeLoopSpace.mapHomeomorph_symm, MooreFreeLoopSpace.coe_mapHomeomorph,
    MooreFreeLoopSpace.coe_mapHomeomorph]

end TauCeti.FlatTorus
