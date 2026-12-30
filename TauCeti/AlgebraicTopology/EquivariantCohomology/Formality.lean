/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.TorusBorel
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Topology.Algebra.GroupAction.SubMulAction
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.AlgebraicTopology.Cohomology.TorusBorel.BettiNumber
import TauCeti.AlgebraicTopology.EquivariantCohomology.BettiNumber
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.Topology.FiberBundle.Associated.Action
import TauCeti.Topology.FiberBundle.Proper
import TauCeti.Topology.FiberBundle.Separation

/-!
# Equivariant formality from the total Betti number of the fixed locus

Let the torus `T = (S¹)^ι` act continuously on a compact Hausdorff space `M` whose homology over a
field `k` of characteristic zero is finite-dimensional, and suppose that an invariant open
neighbourhood `V` of the fixed locus retracts equivariantly onto a space `A` with trivial action,
such as `A = M^T`. Borel's inequality says that the total Betti number of `A` is at most that of
`M`. This file proves that, when the two are equal, `M` is **equivariantly formal**: at every finite
stage `ETₙ ×_T M → (CPⁿ)^ι` of the Borel construction, restriction to the fibre

`Hᵐ(ETₙ ×_T M; k) ⟶ Hᵐ(M; k)`

is surjective in every degree
(`surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_le`, in the namespace
`TauCeti.ComplexProjectiveSpace`). By the Leray–Hirsch theorem the cohomology of `ETₙ ×_T M` is then
free over that of `(CPⁿ)^ι`, on lifts of any basis of `H^*(M; k)`
(`exists_lerayHirsch_torusBorel_bijective_of_sum_bettiNumber_le`, in the same namespace). Odd
cohomology of `M` is allowed, so this applies to torus spaces with fixed components of positive
genus. The equality cannot be dropped: the circle acting on itself by translation has no fixed
points, and the class of degree one does not extend to `ETₙ ×_T S¹ = S²ⁿ⁺¹` for `n ≥ 1`.

## The proof

Since `T` is abelian, it also acts on `Yₙ = ETₙ ×_T M` itself, by `t • [x, v] = [x, t • v]`. The
class `[x, v]` is fixed exactly when `v` is, so the fixed locus lies in the open subspace
`ETₙ ×_T V`, which retracts equivariantly onto `ETₙ ×_T A = (CPⁿ)^ι × A`. Write `b` for total Betti
numbers. Borel's inequality for this action, and the bound on the cohomology of a fibration by the
cells of its base, give

`b((CPⁿ)^ι) b(A) ≤ b(Yₙ) ≤ b((CPⁿ)^ι) b(M)`.

If `b(M) ≤ b(A)`, both are equalities, so the second bound is attained in every degree
(`TauCeti.ComplexProjectiveSpace.bettiNumber_torusBorel_eq_of_sum_bettiNumber_le`), which forces
restriction to the fibre to be surjective
(`surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_le`, in the same namespace).

## Main results

All are in the namespace `TauCeti.ComplexProjectiveSpace`.

* `bettiNumber_torusBorel_eq_of_sum_bettiNumber_le`: the Betti numbers of `ETₙ ×_T M` are those of
  `(CPⁿ)^ι × M`.
* `surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_le`: every class
  extends to `ETₙ ×_T M`.
* `exists_lerayHirsch_torusBorel_bijective_of_sum_bettiNumber_le`: equivariant formality in the form
  of the Leray–Hirsch theorem.

## References

* A. Borel et al., *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, 1960,
  Chapters IV and XII.
* W.-Y. Hsiang, *Cohomology Theory of Topological Transformation Groups*, Ergebnisse der Mathematik
  85, 1975, Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §§2–3.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory ContinuousMap Metric Module MonoidalCategory
  TauCeti.AssociatedBundle Topology

universe u v

namespace TauCeti.ComplexProjectiveSpace

/-- The total space `(S²ⁿ⁺¹)^ι` of the finite torus model. -/
local notation "ET" ι:max n:max => ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

/-- The Betti numbers of the base `(CPⁿ)^ι`, a finite CW complex, vanish from some degree `L` on. -/
private theorem exists_bettiNumber_eq_zero {ι : Type u} [Finite ι] (k : Type u) [Field k] (n : ℕ) :
    ∃ L, ∀ j, L ≤ j → bettiNumber k (ι → ComplexProjectiveSpace n) j = 0 := by
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 (eventually_isZero_singularHomology_of_finiteCWType
    (ι → ComplexProjectiveSpace n) (ModuleCat.of k k))
  refine ⟨L, fun j hj ↦ ?_⟩
  have := ModuleCat.subsingleton_of_isZero (hL j hj)
  rw [bettiNumber_def, finrank_zero_of_subsingleton]

variable {ι : Type u} [Finite ι] {M : Type u} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  {A : Type u} [TopologicalSpace A] [MulAction (ι → sphere (0 : ℂ) 1) A]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) A] (k : Type u) [Field k] [CharZero k]
  [CompactSpace M] [T2Space M] [Small.{0} M]
  {V : SubMulAction (ι → sphere (0 : ℂ) 1) M} (hV : IsOpen (V : Set M))
  (hfix : SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) M ≤ V)
  (hA : ∀ (t : ι → sphere (0 : ℂ) 1) (v : A), t • v = v)
  (i : A →[ι → sphere (0 : ℂ) 1] V) (r : V →[ι → sphere (0 : ℂ) 1] A)
  (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
  (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id V))
  (hH : ∀ (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : V), H (s, t • v) = t • H (s, v))
  (hM : ∀ q, Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) q).obj
    (ModuleCat.of k k)).obj (TopCat.of M)))

include hV hfix hA hri hH hM

/-- The homology of `A` is finite-dimensional: `TauCeti.finite_singularHomology_of_torus_homotopy`
for the torus `(S¹)^ι` with `S¹` read as the unit sphere of `ℂ`, which is definitionally the type
`Circle`. -/
private theorem finite_singularHomology_retract (q : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of A)) := by
  let _ : MulAction (ι → Circle) M := inferInstanceAs (MulAction (ι → sphere (0 : ℂ) 1) M)
  let _ : MulAction (ι → Circle) A := inferInstanceAs (MulAction (ι → sphere (0 : ℂ) 1) A)
  have : ContinuousSMul (ι → Circle) M :=
    inferInstanceAs (ContinuousSMul (ι → sphere (0 : ℂ) 1) M)
  have : ContinuousSMul (ι → Circle) A :=
    inferInstanceAs (ContinuousSMul (ι → sphere (0 : ℂ) 1) A)
  let W : SubMulAction (ι → Circle) M := ⟨V, fun t _ hx ↦ V.smul_mem t hx⟩
  exact finite_singularHomology_of_torus_homotopy k (V := W) hV
    (fun x hx ↦ hfix (SubMulAction.mem_fixedPoints.2 (SubMulAction.mem_fixedPoints.1 hx))) hA
    ⟨i, fun t v ↦ i.map_smul' t v⟩ ⟨r, fun t v ↦ r.map_smul' t v⟩ hi hr hri H hH hM q

omit [CompactSpace M] [T2Space M] [Small.{0} M] hV hfix hA hri hH hM in
/-- Borel's inequality for an equivariant open embedding `j : Y → X` whose range contains the fixed
locus and whose source `Y` retracts equivariantly onto a space `A` with trivial action:
`TauCeti.sum_bettiNumber_le_of_isOpenEmbedding_of_torus_homotopy` with `S¹` read as the unit
sphere of `ℂ`. -/
private theorem sum_bettiNumber_le_of_isOpenEmbedding {X Y : Type u} [TopologicalSpace X]
    [MulAction (ι → sphere (0 : ℂ) 1) X] [ContinuousSMul (ι → sphere (0 : ℂ) 1) X] [CompactSpace X]
    [T2Space X] [Small.{0} X] [TopologicalSpace Y] [MulAction (ι → sphere (0 : ℂ) 1) Y]
    (hX : ∀ q, Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of X)))
    (j : Y →[ι → sphere (0 : ℂ) 1] X) (hj : IsOpenEmbedding j)
    (hfix : ∀ x : X, (∀ t : ι → sphere (0 : ℂ) 1, t • x = x) → x ∈ Set.range j)
    (hA : ∀ (t : ι → sphere (0 : ℂ) 1) (v : A), t • v = v)
    (i : A →[ι → sphere (0 : ℂ) 1] Y) (r : Y →[ι → sphere (0 : ℂ) 1] A)
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id Y))
    (hH : ∀ (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : Y), H (s, t • v) = t • H (s, v))
    {D : Finset ℕ} (hD : ∀ q ∉ D, bettiNumber k X q = 0) (s : Finset ℕ) :
    ∑ q ∈ s, bettiNumber k A q ≤ ∑ q ∈ D, bettiNumber k X q := by
  let _ : MulAction (ι → Circle) X := inferInstanceAs (MulAction (ι → sphere (0 : ℂ) 1) X)
  let _ : MulAction (ι → Circle) Y := inferInstanceAs (MulAction (ι → sphere (0 : ℂ) 1) Y)
  let _ : MulAction (ι → Circle) A := inferInstanceAs (MulAction (ι → sphere (0 : ℂ) 1) A)
  have : ContinuousSMul (ι → Circle) X :=
    inferInstanceAs (ContinuousSMul (ι → sphere (0 : ℂ) 1) X)
  have : ContinuousSMul (ι → Circle) A :=
    inferInstanceAs (ContinuousSMul (ι → sphere (0 : ℂ) 1) A)
  exact sum_bettiNumber_le_of_isOpenEmbedding_of_torus_homotopy k
    (⟨j, fun t y ↦ j.map_smul' t y⟩ : Y →[ι → Circle] X) hj hfix hA
    ⟨i, fun t v ↦ i.map_smul' t v⟩ ⟨r, fun t v ↦ r.map_smul' t v⟩ hi hr hri H hH hX hD s

/-- Borel's inequality for the torus acting fibrewise on its finite Borel construction. -/
private theorem sum_bettiNumber_torusBorel_le (n : ℕ) {D : Finset ℕ}
    (hD : ∀ q ∉ D, bettiNumber k (TotalSpace M (TorusBorel ι n M)) q = 0) (s : Finset ℕ) :
    ∑ q ∈ s, bettiNumber k (TotalSpace A (TorusBorel ι n A)) q ≤
      ∑ q ∈ D, bettiNumber k (TotalSpace M (TorusBorel ι n M)) q := by
  let P := MapFiber (torusModelProj ι n)
  have : Small.{0} (TotalSpace M (TorusBorel ι n M)) :=
    small_of_surjective isOpenQuotientMap_torusBorelMk.surjective
  -- The Borel construction of `V` is an invariant open subspace, which retracts onto that of `A`.
  let j : TotalSpace V (TorusBorel ι n V) →[ι → sphere (0 : ℂ) 1] TotalSpace M (TorusBorel ι n M) :=
    ⟨totalSpaceMap (P := P) V.subtype, fun _ z ↦ totalSpaceMap_smul _ (fun _ ↦ rfl) z⟩
  let i' : TotalSpace A (TorusBorel ι n A) →[ι → sphere (0 : ℂ) 1]
      TotalSpace V (TorusBorel ι n V) :=
    ⟨totalSpaceMap (P := P) i, fun t z ↦ totalSpaceMap_smul i (map_smul i t) z⟩
  let r' : TotalSpace V (TorusBorel ι n V) →[ι → sphere (0 : ℂ) 1]
      TotalSpace A (TorusBorel ι n A) :=
    ⟨totalSpaceMap (P := P) r, fun t z ↦ totalSpaceMap_smul r (map_smul r t) z⟩
  have hi' : Continuous i' := continuous_totalSpaceMap (P := P) i hi
  have hr' : Continuous r' := (continuous_totalSpaceMap _ hr : Continuous (totalSpaceMap r :
    TotalSpace V (TorusBorel ι n V) → TotalSpace A (TorusBorel ι n A)))
  let K := totalSpaceMapHomotopy P (f₀ := i.comp r) (f₁ := MulActionHom.id (ι → sphere (0 : ℂ) 1))
    (hf₀ := hi.comp hr) (hf₁ := continuous_id) H hH
  let H' : Homotopy ⟨i' ∘ r', hi'.comp hr'⟩ (ContinuousMap.id _) :=
    K.cast (ContinuousMap.ext fun z ↦ totalSpaceMap_comp r i z) (ContinuousMap.ext totalSpaceMap_id)
  refine sum_bettiNumber_le_of_isOpenEmbedding (ι := ι) (A := TotalSpace A (TorusBorel ι n A))
    (Y := TotalSpace V (TorusBorel ι n V)) k
    (fun q ↦ finite_singularHomology_torusBorel k n fun q' _ ↦ hM q') j
    (isOpenEmbedding_totalSpaceMap _ hV.isOpenEmbedding_subtypeVal) (fun z hz ↦ ?_) (fun t z ↦ ?_)
    i' r' hi' hr' (fun z ↦ ?_) H' (fun s t z ↦ ?_) hD s
  · -- The torus fixes `[x, v]` only when it fixes `v`.
    obtain ⟨b, w⟩ := z
    obtain ⟨p, v, rfl⟩ := exists_mk w
    exact (mk_mem_range_totalSpaceMap_iff _ p v).2 ⟨⟨v, hfix (SubMulAction.mem_fixedPoints.2
      fun t ↦ (smul_totalSpaceMk_mk_eq_iff t p v).1 (hz t))⟩, rfl⟩
  · obtain ⟨b, w⟩ := z
    obtain ⟨p, v, rfl⟩ := exists_mk w
    exact (smul_totalSpaceMk_mk_eq_iff t p v).2 (hA t v)
  · refine (totalSpaceMap_comp i r z).symm.trans ?_
    rw [show r.comp i = MulActionHom.id _ from MulActionHom.ext hri, totalSpaceMap_id]
  · refine (totalSpaceMapHomotopy_apply _ _ _).trans (Eq.trans ?_
      (congrArg (t • ·) (totalSpaceMapHomotopy_apply _ _ _).symm))
    exact totalSpaceMap_smul _ (hH s t) z

variable {D s : Finset ℕ} (hD : ∀ q ∉ D, bettiNumber k M q = 0)
  (hle : ∑ q ∈ D, bettiNumber k M q ≤ ∑ q ∈ s, bettiNumber k A q)

include hD hle

/-- **The Betti numbers of the Borel constructions of an equivariantly formal space.** Let the torus
`T = (S¹)^ι` act continuously on a compact Hausdorff space `M`, homeomorphic to a space in `Type`,
with finite-dimensional homology over a field `k` of characteristic zero. Let `V` be an invariant
open neighbourhood of the fixed locus with an equivariant deformation retraction onto a space `A`
with trivial action, such as `A = M^T`. If the Betti numbers of `M` vanish outside `D`, and their
sum is at most a sum of Betti numbers of `A`, then the Betti numbers of every finite Borel
construction are those of the product: `bₘ(ETₙ ×_T M) = ∑_{i + q = m} bᵢ((CPⁿ)^ι) b_q(M)`. -/
theorem bettiNumber_torusBorel_eq_of_sum_bettiNumber_le (n m : ℕ) :
    bettiNumber k (TotalSpace M (TorusBorel ι n M)) m = ∑ x ∈ Finset.antidiagonal m,
      bettiNumber k (ι → ComplexProjectiveSpace n) x.1 * bettiNumber k M x.2 := by
  obtain ⟨L, hc⟩ := exists_bettiNumber_eq_zero (ι := ι) k n
  -- All degrees of `D` and `s` are less than `N`.
  let N := (D ∪ s).sup id + 1
  have hN {q : ℕ} (hq : q ∈ D ∪ s) : q < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hq)
  have hb (j q : ℕ) (h : L ≤ j ∨ N ≤ q) :
      bettiNumber k (ι → ComplexProjectiveSpace n) j * bettiNumber k M q = 0 := by
    refine h.elim (fun h ↦ by rw [hc j h, zero_mul]) fun h ↦ ?_
    rw [hD q fun hq ↦ (hN (Finset.mem_union_left s hq)).not_ge h, mul_zero]
  -- The Betti numbers of `(CPⁿ)^ι × M` below `L + N` sum to at most those of `(CPⁿ)^ι × A`.
  have hsum := calc
    ∑ q ∈ Finset.range (L + N), ∑ x ∈ Finset.antidiagonal q,
        bettiNumber k (ι → ComplexProjectiveSpace n) x.1 * bettiNumber k M x.2
      = (∑ j ∈ Finset.range L, bettiNumber k (ι → ComplexProjectiveSpace n) j) *
          ∑ q ∈ D, bettiNumber k M q := by
        rw [sum_range_add_antidiagonal_of_support L N _ fun j q h ↦ hb j q h,
          ← Finset.sum_mul_sum, Finset.sum_subset (fun q hq ↦ Finset.mem_range.2
            (hN (Finset.mem_union_left s hq))) fun q _ hq ↦ hD q hq]
    _ ≤ (∑ j ∈ Finset.range L, bettiNumber k (ι → ComplexProjectiveSpace n) j) *
          ∑ q ∈ Finset.range N, bettiNumber k A q := Nat.mul_le_mul_left _ (hle.trans
            (Finset.sum_le_sum_of_subset fun q hq ↦ Finset.mem_range.2
              (hN (Finset.mem_union_right D hq))))
    _ = ∑ q ∈ Finset.range (L + N), ∑ x ∈ Finset.antidiagonal q,
          bettiNumber k (ι → ComplexProjectiveSpace n) x.1 *
            if x.2 < N then bettiNumber k A x.2 else 0 := by
        rw [sum_range_add_antidiagonal_of_support L N _ fun j q h ↦ h.elim
          (fun h ↦ by rw [hc j h, zero_mul]) fun h ↦ by simp [h.not_gt],
          Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q hq ↦ by
          simp [Finset.mem_range.1 hq]
    _ ≤ ∑ q ∈ Finset.range (L + N), ∑ x ∈ Finset.antidiagonal q,
          bettiNumber k (ι → ComplexProjectiveSpace n) x.1 * bettiNumber k A x.2 := by
        refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul_left _ ?_
        split_ifs <;> omega
  have hY (q : ℕ) (hq : L + N ≤ q) : bettiNumber k (TotalSpace M (TorusBorel ι n M)) q = 0 :=
    Nat.eq_zero_of_le_zero ((bettiNumber_torusBorel_le k n fun q' _ ↦ hM q').trans_eq
      (Finset.sum_eq_zero fun x hx ↦ hb x.1 x.2 (by rw [Finset.mem_antidiagonal] at hx; omega)))
  rcases le_or_gt (L + N) m with hm | hm
  · rw [hY m hm, Finset.sum_eq_zero fun x hx ↦ hb x.1 x.2 (by
      rw [Finset.mem_antidiagonal] at hx; omega)]
  -- Below `L + N`, compare with Borel's inequality for the action on the Borel construction.
  have hborel := sum_bettiNumber_torusBorel_le k hV hfix hA i r hi hr hri H hH hM n
    (fun q hq ↦ hY q (not_lt.1 fun h ↦ hq (Finset.mem_range.2 h))) (Finset.range (L + N))
  simp only [bettiNumber_torusBorel_of_trivial k n
    (fun q _ ↦ finite_singularHomology_retract k hV hfix hA i r hi hr hri H hH hM q) hA] at hborel
  exact (Finset.sum_eq_sum_iff_of_le fun q _ ↦ bettiNumber_torusBorel_le k n fun q' _ ↦ hM q').1
    (le_antisymm (Finset.sum_le_sum fun q _ ↦ bettiNumber_torusBorel_le k n fun q' _ ↦ hM q')
      (hsum.trans hborel)) m (Finset.mem_range.2 hm)

/-- **Equivariant formality from the total Betti number of the fixed locus.** Let the torus
`T = (S¹)^ι` act on `M`, and let `V` retract equivariantly onto `A`, as in
`TauCeti.ComplexProjectiveSpace.bettiNumber_torusBorel_eq_of_sum_bettiNumber_le`. If the total Betti
number of `M` over the field `k` of characteristic zero is at most that of `A`, then restriction
`Hᵐ(ETₙ ×_T M; k) ⟶ Hᵐ(M; k)` along every fibre inclusion `v ↦ [x₀, v]` is surjective in every
degree `m`. -/
theorem surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_le {n : ℕ}
    (x₀ : ET ι n) (m : ℕ) :
    Function.Surjective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (torusBorelFiberInclusion M x₀)) m) :=
  surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_le k n (fun q _ ↦ hM q)
    (bettiNumber_torusBorel_eq_of_sum_bettiNumber_le k hV hfix hA i r hi hr hri H hH hM hD hle
      n m).ge x₀

/-- **Equivariant formality from the total Betti number of the fixed locus, as a Leray–Hirsch
theorem.** Let the torus `T = (S¹)^ι` act on `M`, and let `V` retract equivariantly onto `A`, as in
`TauCeti.ComplexProjectiveSpace.bettiNumber_torusBorel_eq_of_sum_bettiNumber_le`. If the total Betti
number of `M` over the field `k` of characteristic zero is at most that of `A`, then all bases `b d`
of `Hᵈ(M; k)` have lifts `e d` along the fibre inclusion `v ↦ [x₀, v]` to classes of `ETₙ ×_T M` for
which the Leray–Hirsch map `(a_{d,j}) ↦ ∑ π^* a_{d,j} ⌣ e_{d,j}` from
`⨁_{d + q = m} ⨁_j H^q((CPⁿ)^ι; k)` to `Hᵐ(ETₙ ×_T M; k)` is bijective in every degree `m`. -/
theorem exists_lerayHirsch_torusBorel_bijective_of_sum_bettiNumber_le {n : ℕ} (x₀ : ET ι n)
    {κ : ℕ → Type v} [∀ d, DecidableEq (κ d)]
    (b : ∀ d, Basis (κ d) k ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{u} k)) k
      (𝟙_ (ModuleCat.{u} k)) d)) :
    ∃ e : ∀ d, κ d → (TopCat.of (TotalSpace M (TorusBorel ι n M))).singularCohomology
        (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) d,
      (∀ d j, TopCat.singularCohomologyMap (TopCat.ofHom (torusBorelFiberInclusion M x₀)) d
        (e d j) = b d j) ∧
      ∀ m, Function.Bijective (TopCat.lerayHirsch
        (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) m e) := by
  -- The surjectivity and `hM` have coefficients `ModuleCat.of k k`, which is `𝟙_ (ModuleCat k)` by
  -- definition, as `exists_lerayHirsch_torusBorel_bijective_of_surjective` expects.
  obtain ⟨e, he, hbij⟩ := exists_lerayHirsch_torusBorel_bijective_of_surjective (fun d ↦ ⇑(b d)) x₀
    (surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_le k hV hfix hA
      i r hi hr hri H hH hM hD hle x₀)
  exact ⟨e, he, fun m ↦ hbij m (fun d _ ↦ hM d)
    fun d _ ↦ ⟨(b d).linearIndependent, (b d).span_eq.ge⟩⟩

end TauCeti.ComplexProjectiveSpace
