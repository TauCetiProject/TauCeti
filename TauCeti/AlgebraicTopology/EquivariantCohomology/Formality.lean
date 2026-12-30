/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.TorusBorel
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Topology.Algebra.GroupAction.SubMulAction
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

/-- If `∑ b ≤ ∑ a`, then the convolutions with a finitely supported `c` satisfy the same inequality,
summed over a long enough range. -/
private theorem exists_sum_range_sum_antidiagonal_le {a b c : ℕ → ℕ} {L : ℕ}
    (hc : ∀ i, L ≤ i → c i = 0) {D s : Finset ℕ} (hb : ∀ q ∉ D, b q = 0)
    (h : ∑ q ∈ D, b q ≤ ∑ q ∈ s, a q) :
    ∃ K, (∀ m, K ≤ m → ∑ x ∈ Finset.antidiagonal m, c x.1 * b x.2 = 0) ∧
      ∑ m ∈ Finset.range K, ∑ x ∈ Finset.antidiagonal m, c x.1 * b x.2 ≤
        ∑ m ∈ Finset.range K, ∑ x ∈ Finset.antidiagonal m, c x.1 * a x.2 := by
  classical
  -- All degrees of `D` and `s` are less than `N`.
  let N := (D ∪ s).sup id + 1
  have hN {q : ℕ} (hq : q ∈ D ∪ s) : q < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hq)
  have hmaps {S : Finset ℕ} (hS : S ⊆ D ∪ s) :
      ∀ x ∈ Finset.range L ×ˢ S, x.1 + x.2 ∈ Finset.range (L + N) := fun x hx ↦ by
    have := hN (hS (Finset.mem_product.1 hx).2)
    have := Finset.mem_range.1 (Finset.mem_product.1 hx).1
    exact Finset.mem_range.2 (by omega)
  -- A nonzero product comes from a degree less than `L` and a degree in `D`.
  have hne {x : ℕ × ℕ} (hx : c x.1 * b x.2 ≠ 0) : x ∈ Finset.range L ×ˢ D :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 (not_le.1 fun hL ↦ hx (by rw [hc _ hL, zero_mul])),
      by_contra fun hD ↦ hx (by rw [hb _ hD, mul_zero])⟩
  refine ⟨L + N, fun m hm ↦ Finset.sum_eq_zero fun x hx ↦ by_contra fun hx₀ ↦ ?_, ?_⟩
  · have := Finset.mem_range.1 (hmaps Finset.subset_union_left x (hne hx₀))
    rw [Finset.mem_antidiagonal] at hx
    omega
  · calc
      _ ≤ ∑ m ∈ Finset.range (L + N), ∑ x ∈ Finset.range L ×ˢ D with x.1 + x.2 = m,
          c x.1 * b x.2 := Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum_of_ne_zero
            fun x hx hx₀ ↦ Finset.mem_filter.2 ⟨hne hx₀, Finset.mem_antidiagonal.1 hx⟩
      _ = (∑ i ∈ Finset.range L, c i) * ∑ q ∈ D, b q := by
        rw [Finset.sum_fiberwise_of_maps_to (hmaps Finset.subset_union_left),
          Finset.sum_mul_sum, Finset.sum_product]
      _ ≤ (∑ i ∈ Finset.range L, c i) * ∑ q ∈ s, a q := Nat.mul_le_mul_left _ h
      _ = ∑ m ∈ Finset.range (L + N), ∑ x ∈ Finset.range L ×ˢ s with x.1 + x.2 = m,
          c x.1 * a x.2 := by
        rw [Finset.sum_fiberwise_of_maps_to (hmaps Finset.subset_union_right),
          Finset.sum_mul_sum, Finset.sum_product]
      _ ≤ _ := Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum_of_subset fun x hx ↦
          Finset.mem_antidiagonal.2 (Finset.mem_filter.1 hx).2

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

/-- Borel's inequality for the torus `(S¹)^ι` with `S¹` read as the unit sphere of `ℂ`, which is
definitionally the type `Circle`. -/
private theorem finite_and_sum_bettiNumber_le :
    (∀ q, Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of A))) ∧
    ∀ D : Finset ℕ, (∀ q ∉ D, bettiNumber k M q = 0) → ∀ s : Finset ℕ,
      ∑ q ∈ s, bettiNumber k A q ≤ ∑ q ∈ D, bettiNumber k M q := by
  let _ : MulAction (ι → Circle) M := inferInstanceAs (MulAction (ι → sphere (0 : ℂ) 1) M)
  let _ : MulAction (ι → Circle) A := inferInstanceAs (MulAction (ι → sphere (0 : ℂ) 1) A)
  have : ContinuousSMul (ι → Circle) M :=
    inferInstanceAs (ContinuousSMul (ι → sphere (0 : ℂ) 1) M)
  have : ContinuousSMul (ι → Circle) A :=
    inferInstanceAs (ContinuousSMul (ι → sphere (0 : ℂ) 1) A)
  let W : SubMulAction (ι → Circle) M := ⟨V, fun t _ hx ↦ V.smul_mem t hx⟩
  let i' : A →[ι → Circle] W := ⟨i, fun t v ↦ i.map_smul' t v⟩
  let r' : W →[ι → Circle] A := ⟨r, fun t v ↦ r.map_smul' t v⟩
  have hfix' : SubMulAction.fixedPoints (ι → Circle) M ≤ W := fun x hx ↦
    hfix (SubMulAction.mem_fixedPoints.2 (SubMulAction.mem_fixedPoints.1 hx))
  exact ⟨finite_singularHomology_of_torus_homotopy k (V := W) hV hfix' hA i' r' hi hr hri H hH hM,
    fun D hD s ↦
      sum_bettiNumber_le_of_torus_homotopy k (V := W) hV hfix' hA i' r' hi hr hri H hH hM hD s⟩

omit [CompactSpace M] [T2Space M] [Small.{0} M] hV hfix hA hri hH hM in
/-- Borel's inequality for an equivariant open embedding `j : Y → X` whose range contains the fixed
locus and whose source `Y` retracts equivariantly onto a space `A` with trivial action. -/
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
  -- Transport the inclusion, the retraction and the homotopy to the range of `j`.
  let W : SubMulAction (ι → sphere (0 : ℂ) 1) X :=
    ⟨Set.range j, by rintro t _ ⟨y, rfl⟩; exact ⟨t • y, map_smul j t y⟩⟩
  let ψ : Y ≃ₜ W := hj.isEmbedding.toHomeomorph
  have hψ (t : ι → sphere (0 : ℂ) 1) (y : Y) : ψ (t • y) = t • ψ y :=
    Subtype.ext (map_smul j t y)
  have hψ' (t : ι → sphere (0 : ℂ) 1) (w : W) : ψ.symm (t • w) = t • ψ.symm w := by
    rw [ψ.symm_apply_eq, hψ, ψ.apply_symm_apply]
  let i' : A →[ι → sphere (0 : ℂ) 1] W :=
    ⟨fun v ↦ ψ (i v), fun t v ↦ (congrArg ψ (map_smul i t v)).trans (hψ t _)⟩
  let r' : W →[ι → sphere (0 : ℂ) 1] A :=
    ⟨fun w ↦ r (ψ.symm w), fun t w ↦ (congrArg r (hψ' t w)).trans (map_smul r t _)⟩
  have hi' : Continuous i' := ψ.continuous.comp hi
  have hr' : Continuous r' := hr.comp ψ.symm.continuous
  let H' : Homotopy ⟨i' ∘ r', hi'.comp hr'⟩ (ContinuousMap.id W) :=
    { toFun := fun x ↦ ψ (H (x.1, ψ.symm x.2))
      map_zero_left := fun w ↦ congrArg ψ (H.apply_zero _)
      map_one_left := fun w ↦ (congrArg ψ (H.apply_one _)).trans (ψ.apply_symm_apply w) }
  exact (finite_and_sum_bettiNumber_le k (V := W) hj.isOpen_range
    (fun x hx ↦ hfix x (SubMulAction.mem_fixedPoints.1 hx)) hA i' r' hi' hr'
    (fun v ↦ (congrArg r (ψ.symm_apply_apply _)).trans (hri v)) H'
    (fun s t w ↦ (congrArg (fun y ↦ ψ (H (s, y))) (hψ' t w)).trans
      ((congrArg ψ (hH s t _)).trans (hψ t _))) hX).2 D hD s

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
    (Y := TotalSpace V (TorusBorel ι n V)) k (finite_singularHomology_torusBorel k n hM) j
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
  -- The Betti numbers of the base vanish in large degrees.
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 (eventually_isZero_singularHomology_of_finiteCWType
    (ι → ComplexProjectiveSpace n) (ModuleCat.of k k))
  have hc (j : ℕ) (hj : L ≤ j) : bettiNumber k (ι → ComplexProjectiveSpace n) j = 0 := by
    have := ModuleCat.subsingleton_of_isZero (hL j hj)
    rw [bettiNumber_def, finrank_zero_of_subsingleton]
  obtain ⟨K, hK, hsum⟩ := exists_sum_range_sum_antidiagonal_le hc hD hle
  have hY (q : ℕ) (hq : K ≤ q) : bettiNumber k (TotalSpace M (TorusBorel ι n M)) q = 0 :=
    Nat.eq_zero_of_le_zero ((bettiNumber_torusBorel_le k n hM q).trans_eq (hK q hq))
  rcases le_or_gt K m with hm | hm
  · rw [hY m hm, hK m hm]
  -- Below `K`, compare with Borel's inequality for the action on the Borel construction.
  have hborel := sum_bettiNumber_torusBorel_le k hV hfix hA i r hi hr hri H hH hM n
    (fun q hq ↦ hY q (not_lt.1 fun h ↦ hq (Finset.mem_range.2 h))) (Finset.range K)
  simp only [bettiNumber_torusBorel_of_trivial k n
    (finite_and_sum_bettiNumber_le k hV hfix hA i r hi hr hri H hH hM).1 hA] at hborel
  exact (Finset.sum_eq_sum_iff_of_le fun q _ ↦ bettiNumber_torusBorel_le k n hM q).1
    (le_antisymm (Finset.sum_le_sum fun q _ ↦ bettiNumber_torusBorel_le k n hM q)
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
  surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_le k n hM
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
  obtain ⟨e, he, hbij⟩ := exists_lerayHirsch_torusBorel_bijective_of_surjective (fun d ↦ ⇑(b d)) x₀
    (surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_le k hV hfix hA
      i r hi hr hri H hH hM hD hle x₀)
  exact ⟨e, he, fun m ↦ hbij m (fun d _ ↦ hM d)
    fun d _ ↦ ⟨(b d).linearIndependent, (b d).span_eq.ge⟩⟩

end TauCeti.ComplexProjectiveSpace
