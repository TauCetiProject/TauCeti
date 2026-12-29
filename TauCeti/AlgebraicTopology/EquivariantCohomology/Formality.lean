/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.TorusBorel
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.Algebra.GroupAction.SubMulAction
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MorseInequalities
import TauCeti.AlgebraicTopology.Cohomology.Fibration.FiberBundle
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.EquivariantCohomology.BettiNumber
import TauCeti.AlgebraicTopology.Homotopy.Relative.CellDimension
import TauCeti.AlgebraicTopology.Singular.Kunneth.BettiNumber
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.FiberBundle.Associated.CommutingAction
import TauCeti.Topology.FiberBundle.Associated.Homotopy
import TauCeti.Topology.FiberBundle.Proper
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.Homotopy.SerreFibration.TotalSpace

/-!
# Rational equivariant formality from the Betti numbers of the fixed locus

Let the torus `T = (S¹)^ι` act continuously on a compact Hausdorff space `M` whose homology over a
field `k` of characteristic zero is finite-dimensional, and suppose that an invariant open
neighbourhood `V` of the fixed locus has an equivariant deformation retraction onto a space `A` with
trivial action, such as `A = M^T`: there are equivariant maps `i : A → V` and `r : V → A` with
`r ∘ i = id`, and a homotopy through equivariant maps from `i ∘ r` to the identity of `V`. Borel's
inequality (`TauCeti.sum_bettiNumber_le_of_torus_homotopy`) says that

`∑ b_q(A; k) ≤ ∑ b_q(M; k)`.

This file proves that if equality holds, then `M` is **equivariantly formal** over `k`, at every
finite stage of the Borel construction: every class of `H^*(M; k)` is the restriction of a class of
`ETₙ ×_T M` along the fibre inclusion `v ↦ [x₀, v]`
(`surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_le`), so the
Leray–Hirsch theorem describes `H^*(ETₙ ×_T M; k)` as a free module over `H^*((CPⁿ)^ι; k)`
on lifts of a basis of `H^*(M; k)`
(`exists_lerayHirsch_torusBorel_bijective_of_sum_bettiNumber_le`, both in the namespace
`TauCeti.ComplexProjectiveSpace`).

No vanishing of odd cohomology is assumed, as it is in
`TauCeti.ComplexProjectiveSpace.exists_lerayHirsch_torusBorel_bijective`. So the theorem applies to
torus actions with fixed components that have odd cohomology, for instance to the trivial action on
a two-torus. The equality of the total Betti numbers cannot be dropped: the circle acting on itself
by translation has no fixed points, and `ETₙ ×_T S¹ = S²ⁿ⁺¹` has no class of degree one for `n ≥ 1`.

## The proof

The proof works for the bundle `X = P ×_T M` associated with a principal `T`-bundle `P` whose base
`B` has a finite CW structure with a single zero-cell and no cells of odd dimension, as `(CPⁿ)^ι`
does. Let `c` be the number of cells of `B`, which is its total Betti number.

* **The upper bound.** The skeletal filtration of `B` gives `∑ b_q(X) ≤ c · ∑ b_q(M)`, and if
  equality holds, then the classes of `M` extend to `X`
  (`TauCeti.TopCat.epi_singularCohomologyMap_fiberInclusion_of_mul_sum_le`).
* **The lower bound.** Since `T` is commutative, it acts on `X` by `t • [p, v] = [p, t • v]`
  (`TauCeti.AssociatedBundle.smul_mk`). The fixed points of this action lie in
  `P ×_T V`, which retracts equivariantly onto `P ×_T A = B × A`. Borel's inequality for this action
  and the Künneth formula give `c · ∑ b_q(A) ≤ ∑ b_q(X)`.

So if `∑ b_q(M) ≤ ∑ b_q(A)`, the upper bound is attained.

## Main results

* `TauCeti.surjective_singularCohomologyMap_fiberInclusion_of_sum_bettiNumber_le`: the classes of
  `M` extend to the associated bundle `P ×_G M`, for a group `G` that is the image of a torus under
  a continuous homomorphism.
* `surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_le`, in the
  namespace `TauCeti.ComplexProjectiveSpace`: the classes of `M` extend to the finite Borel
  constructions.
* `exists_lerayHirsch_torusBorel_bijective_of_sum_bettiNumber_le`, in the same namespace: the
  Leray–Hirsch theorem for the finite Borel constructions.

## References

* A. Borel et al., *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, 1960,
  Chapter IV.
* W.-Y. Hsiang, *Cohomology Theory of Topological Transformation Groups*, Ergebnisse der Mathematik
  85, 1975, Chapter IV.
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §§2–3.
-/

public section

noncomputable section

open Bundle CategoryTheory ContinuousMap Metric Module MonoidalCategory Set
  TauCeti.AssociatedBundle Topology Topology.RelCWComplex

namespace TauCeti

local notation "Hk[" n ", " X "]" => _root_.TopCat.singularCohomology (𝟙_ (ModuleCat _)) _
  (𝟙_ (ModuleCat _)) X n

section Embedding

variable {ι : Type*} [Finite ι] {X W A : Type} [TopologicalSpace X] [TopologicalSpace W]
  [TopologicalSpace A] [MulAction (ι → Circle) X] [MulAction (ι → Circle) W]
  [MulAction (ι → Circle) A] [ContinuousSMul (ι → Circle) X]
  (k : Type) [Field k] [CharZero k] [CompactSpace X] [T2Space X]

/-- Borel's inequality for the fixed locus of a torus action, with the finiteness of the homology
of the fixed locus, for a neighbourhood of the fixed locus given as the image of an equivariant open
embedding `j : W → X`. -/
private theorem finite_and_sum_bettiNumber_le_of_isOpenEmbedding (j : W →[ι → Circle] X)
    (hj : IsOpenEmbedding j) (hfix : ∀ x : X, (∀ t : ι → Circle, t • x = x) → x ∈ range j)
    (hA : ∀ (t : ι → Circle) (v : A), t • v = v) (i : A →[ι → Circle] W) (r : W →[ι → Circle] A)
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id W))
    (hH : ∀ (s : unitInterval) (t : ι → Circle) (v : W), H (s, t • v) = t • H (s, v))
    (hX : ∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of X))) :
    (∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of A))) ∧
    ∀ {D : Finset ℕ}, (∀ q ∉ D, bettiNumber k X q = 0) → ∀ s : Finset ℕ,
      ∑ q ∈ s, bettiNumber k A q ≤ ∑ q ∈ D, bettiNumber k X q := by
  have : ContinuousSMul (ι → Circle) A := continuousSMul_of_forall_smul_eq_self hA
  let V : SubMulAction (ι → Circle) X :=
    ⟨range j, by rintro t _ ⟨w, rfl⟩; exact ⟨t • w, map_smul j t w⟩⟩
  let e : W ≃ₜ V := hj.isEmbedding.toHomeomorph
  have he (t : ι → Circle) (w : W) : e (t • w) = t • e w := Subtype.ext (map_smul j t w)
  have he' (t : ι → Circle) (v : V) : e.symm (t • v) = t • e.symm v := by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  have hV : IsOpen (V : Set X) := hj.isOpen_range
  have hfixV : SubMulAction.fixedPoints (ι → Circle) X ≤ V := fun x hx ↦
    hfix x (SubMulAction.mem_fixedPoints.1 hx)
  let i' : A →[ι → Circle] V :=
    ⟨e ∘ i, fun t v ↦ by simp only [Function.comp_apply, map_smul, he, id_eq]⟩
  let r' : V →[ι → Circle] A :=
    ⟨r ∘ e.symm, fun t v ↦ by simp only [Function.comp_apply, map_smul, he', id_eq]⟩
  have hi' : Continuous i' := e.continuous.comp hi
  have hr' : Continuous r' := hr.comp e.symm.continuous
  have hri' (v : A) : r' (i' v) = v :=
    (congrArg r (e.symm_apply_apply (i v))).trans (hri v)
  -- Conjugate the homotopy by the homeomorphism `e`.
  let H' : Homotopy ⟨i' ∘ r', hi'.comp hr'⟩ (ContinuousMap.id V) :=
    { toFun := fun x ↦ e (H (x.1, e.symm x.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun v ↦ congrArg e (H.apply_zero (e.symm v))
      map_one_left := fun v ↦ (congrArg e (H.apply_one (e.symm v))).trans (e.apply_symm_apply v) }
  have hH' (s : unitInterval) (t : ι → Circle) (v : V) : H' (s, t • v) = t • H' (s, v) :=
    (congrArg (fun w ↦ e (H (s, w))) (he' t v)).trans ((congrArg e (hH s t _)).trans (he t _))
  exact ⟨finite_singularHomology_of_torus_homotopy k hV hfixV hA i' r' hi' hr' hri' H' hH' hX,
    fun hD s ↦ sum_bettiNumber_le_of_torus_homotopy k hV hfixV hA i' r' hi' hr' hri' H' hH' hX hD s⟩

end Embedding

section Bound

variable {ι : Type*} [Finite ι] {G : Type} [Group G] [TopologicalSpace G]
  {B : Type} [TopologicalSpace B] [T2Space B] [CWComplex (univ : Set B)]
  [RelCWComplex.Finite (univ : Set B)]
  {P : B → Type} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {M W A : Type} [TopologicalSpace M] [TopologicalSpace W] [TopologicalSpace A]
  [MulAction G M] [MulAction G W] [MulAction G A] [ContinuousSMul G M] [ContinuousSMul G W]
  [MulAction (ι → Circle) M] [MulAction (ι → Circle) W] [MulAction (ι → Circle) A]
  [ContinuousSMul (ι → Circle) M]
  [SMulCommClass G (ι → Circle) M] [SMulCommClass G (ι → Circle) W]
  (k : Type) [Field k] [CharZero k] [CompactSpace M] [T2Space M]

/-- Borel's inequality for the action of a torus on `P ×_G M` through `M`, for an action commuting
with that of `G`. The fixed locus is `B × A`, where `A` is the fixed locus of `M`, on which `G` is
assumed to act trivially, and the Betti numbers of `B` are its numbers of cells. -/
private theorem sum_natCard_cell_mul_sum_bettiNumber_le
    (hodd : ∀ n, Odd n → IsEmpty (cell (univ : Set B) n)) (j : W →[G] M) (hj : IsOpenEmbedding j)
    (hjT : ∀ (t : ι → Circle) (v : W), j (t • v) = t • j v)
    (hfix : ∀ v : M, (∀ t : ι → Circle, t • v = v) → v ∈ range j)
    (hA : ∀ (g : G) (v : A), g • v = v) (hAT : ∀ (t : ι → Circle) (v : A), t • v = v)
    (i : A →[G] W) (hiT : ∀ (t : ι → Circle) (v : A), i (t • v) = t • i v)
    (r : W →[G] A) (hrT : ∀ (t : ι → Circle) (v : W), r (t • v) = t • r v)
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id W))
    (hH : ∀ (s : unitInterval) (g : G) (v : W), H (s, g • v) = g • H (s, v))
    (hHT : ∀ (s : unitInterval) (t : ι → Circle) (v : W), H (s, t • v) = t • H (s, v))
    (hX : ∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) q).obj
      (ModuleCat.of k k)).obj (TopCat.of (TotalSpace M (AssociatedBundle G P M)))))
    (hAfin : ∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k)
      q).obj (ModuleCat.of k k)).obj (TopCat.of A)))
    {D : Finset ℕ} (hD : ∀ q ∉ D, bettiNumber k (TotalSpace M (AssociatedBundle G P M)) q = 0)
    (S s : Finset ℕ) :
    (∑ n ∈ S, Nat.card (cell (univ : Set B) n)) * ∑ q ∈ s, bettiNumber k A q ≤
      ∑ q ∈ D, bettiNumber k (TotalSpace M (AssociatedBundle G P M)) q := by
  -- The trivial actions on `A` are continuous and commute.
  have : ContinuousSMul G A := continuousSMul_of_forall_smul_eq_self hA
  have : ContinuousSMul (ι → Circle) A := continuousSMul_of_forall_smul_eq_self hAT
  have : SMulCommClass G (ι → Circle) A := ⟨fun g t v ↦ by simp only [hA, hAT]⟩
  have : CompactSpace B := isCompact_univ_iff.1 (isCompact_iff_compactSpace.2 inferInstance)
  have h := (finite_and_sum_bettiNumber_le_of_isOpenEmbedding (ι := ι) k
    (X := TotalSpace M (AssociatedBundle G P M)) (W := TotalSpace W (AssociatedBundle G P W))
    (A := TotalSpace A (AssociatedBundle G P A))
    ⟨totalSpaceMap j, totalSpaceMap_smul j hjT⟩ (isOpenEmbedding_totalSpaceMap j hj)
    (fun z hz ↦ ?_) (fun t z ↦ ?_) ⟨totalSpaceMap i, totalSpaceMap_smul i hiT⟩
    ⟨totalSpaceMap r, totalSpaceMap_smul r hrT⟩ (continuous_totalSpaceMap i hi)
    (continuous_totalSpaceMap r hr) (fun z ↦ ?_)
    (compTotalSpaceMapHomotopy r i hr hi H hH) (fun s t z ↦ ?_) hX).2 hD
      ((S ×ˢ s).image fun x ↦ x.1 + x.2)
  · -- The Betti numbers of `P ×_G A = B × A` are given by the Künneth formula.
    have hB (n : ℕ) : bettiNumber k B n = Nat.card (cell (univ : Set B) n) :=
      ((Homeomorph.Set.univ B).toHomotopyEquiv.bettiNumber_eq k n).symm.trans
        (bettiNumber_eq_natCard_cell_of_forall_odd_isEmpty _ hodd n)
    have : FiniteCWType B := (Homeomorph.Set.univ B).symm.finiteCWType
    have := finite_singularHomology_of_finiteCWType B (ModuleCat.of k k)
    simp only [(prodHomeomorphOfTrivial P hA).toHomotopyEquiv.bettiNumber_eq k,
      bettiNumber_prod, hB] at h
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    exact (Finset.Nat.sum_le_sum_sum_antidiagonal
      (fun x hx ↦ Finset.mem_image_of_mem (fun x : ℕ × ℕ ↦ x.1 + x.2) hx) _).trans h
  -- The remaining hypotheses are checked on classes `[p, v]`.
  all_goals
    obtain ⟨b, w⟩ := z
    obtain ⟨p, v, rfl⟩ := exists_mk w
  · exact (mk_mem_range_totalSpaceMap_iff j p v).2
      (hfix v fun t ↦ smul_totalSpaceMk_mk_eq_self_iff.1 (hz t))
  · exact smul_totalSpaceMk_mk_eq_self_iff.2 (hAT t v)
  · exact (congrArg (totalSpaceMap r) (totalSpaceMap_mk i p v)).trans
      ((totalSpaceMap_mk r p (i v)).trans (by rw [hri]))
  · rw [TotalSpace.smul_mk, smul_mk, compTotalSpaceMapHomotopy_mk, compTotalSpaceMapHomotopy_mk,
      TotalSpace.smul_mk, smul_mk, hHT]

end Bound

/-! ### Extension of the classes of the fibre -/

section Total

variable {G : Type} [Group G] [TopologicalSpace G] {B : Type} [TopologicalSpace B] [T2Space B]
  [CWComplex (univ : Set B)] [RelCWComplex.Finite (univ : Set B)]
  {P : B → Type} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {M : Type} [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] (k : Type) [Field k]
  (hM : ∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) q).obj
    (ModuleCat.of k k)).obj (TopCat.of M)))

include hM

/-- If the total Betti number of `P ×_G M` is at least the number of cells of the base times that of
`M`, then the cohomology classes of `M` extend to `P ×_G M`. -/
private theorem surjective_singularCohomologyMap_fiberInclusion_of_forall_mul_sum_le
    [Subsingleton (cell (univ : Set B) 0)] [PathConnectedSpace (TotalSpace G P)] {D : Finset ℕ}
    (hD : ∀ q ∉ D, bettiNumber k M q = 0)
    (h : ∀ D' : Finset ℕ,
      (∀ q ∉ D', bettiNumber k (TotalSpace M (AssociatedBundle G P M)) q = 0) → ∀ S : Finset ℕ,
      (∑ n ∈ S, Nat.card (cell (univ : Set B) n)) * ∑ q ∈ D, bettiNumber k M q ≤
        ∑ q ∈ D', bettiNumber k (TotalSpace M (AssociatedBundle G P M)) q)
    (j : cell (univ : Set B) 0) (p : TotalSpace G P) (m : ℕ) :
    Function.Surjective (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{0} k)) (TopCat.ofHom (fiberInclusion G M p)) m) := by
  -- The universal coefficient theorem has the coefficients `ModuleCat.of k k`, which is
  -- `𝟙_ (ModuleCat k)` by definition.
  have hb (Y : Type) [TopologicalSpace Y] (q : ℕ) :
      finrank k (Hk[q, TopCat.of Y]) = bettiNumber k Y q :=
    (TopCat.finrank_singularCohomology _ q).trans (bettiNumber_def k Y q).symm
  have hMc (q : ℕ) : Module.Finite k (Hk[q, TopCat.of M]) :=
    (TopCat.finite_singularCohomology_iff _ q).2 (hM q)
  -- The base has cells in the degrees `n < N` only, so the total space has Betti numbers in the
  -- degrees `n + q` with `n < N` and `q ∈ D` only.
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set B)) (D := ∅))
  have hS (n : ℕ) (hn : n ∉ Finset.range N) : IsEmpty (cell (univ : Set B) n) :=
    hN n (not_lt.1 (Finset.mem_range.not.1 hn))
  simp only [← hb] at hD
  have hbound := h ((Finset.range N ×ˢ D).image fun x ↦ x.1 + x.2) (fun q hq ↦ ?_) (Finset.range N)
  · -- So the bound for the total dimension of the cohomology of the bundle is attained.
    simp only [← hb] at hbound
    exact (ModuleCat.epi_iff_surjective _).1
      (epi_singularCohomologyMap_fiberInclusion_of_trivializationAt _
        (TopCat.epi_singularCohomologyMap_fiberInclusion_of_mul_sum_le
          (AssociatedBundle G P M) k k (𝟙_ (ModuleCat.{0} k)) hMc hS hD hbound j m) p)
  · exact (hb _ q).symm.trans (TopCat.finrank_singularCohomology_totalSpace_eq_zero _ k k
      (𝟙_ (ModuleCat.{0} k)) (fun q _ ↦ hMc q) hS hD hq)

end Total

section Torus

variable {ι : Type*} [Finite ι] {G : Type} [Group G] [TopologicalSpace G]
  {ψ : (ι → Circle) →ₜ* G} (hψ : Function.Surjective ψ)
  {M : Type} [TopologicalSpace M] [MulAction G M] [ContinuousSMul G M] [CompactSpace M] [T2Space M]
  {A : Type} [TopologicalSpace A] [MulAction G A]
  (k : Type) [Field k] [CharZero k] {V : SubMulAction G M} (hV : IsOpen (V : Set M))
  (hfix : SubMulAction.fixedPoints G M ≤ V) (hA : ∀ (g : G) (v : A), g • v = v)
  (i : A →[G] V) (r : V →[G] A) (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
  (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id V))
  (hH : ∀ (s : unitInterval) (g : G) (v : V), H (s, g • v) = g • H (s, v))
  (hM : ∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) q).obj
    (ModuleCat.of k k)).obj (TopCat.of M)))
  {D s : Finset ℕ} (hD : ∀ q ∉ D, bettiNumber k M q = 0)
  (hle : ∑ q ∈ D, bettiNumber k M q ≤ ∑ q ∈ s, bettiNumber k A q)

include hψ hV hfix hA hri hH hM hD hle

/-- **Fibre classes extend when the fixed locus has the total Betti number of the space.** Let `G`
be a group that is the image of a torus `(S¹)^ι` under a continuous homomorphism `ψ`, acting
continuously on a compact Hausdorff space `M` with finite-dimensional homology over a field `k` of
characteristic zero. Let an invariant open neighbourhood `V` of the fixed locus have an equivariant
deformation retraction onto a space `A` with trivial action, such as `A = M^G`: there are
equivariant maps `i : A → V` and `r : V → A` with `r ∘ i = id`, and a homotopy `H` through
equivariant maps from `i ∘ r` to the identity of `V`. Suppose that the Betti numbers of `M` vanish
outside the finite set `D` and that their sum is at most the sum of the Betti numbers of `A` in some
finite set of degrees.

Let `P` be a principal `G`-bundle over a Hausdorff space with a finite CW structure with one
zero-cell and no cells of odd dimension. Then restriction along the fibre inclusion `v ↦ [p, v]`,
`Hᵐ(P ×_G M; k) ⟶ Hᵐ(M; k)`, is surjective in every degree. -/
theorem surjective_singularCohomologyMap_fiberInclusion_of_sum_bettiNumber_le {B : Type}
    [TopologicalSpace B] [T2Space B] (hB : HasConnectedEvenFiniteCWStructure B) {P : B → Type}
    [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]
    [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] (p : TotalSpace G P) (m : ℕ) :
    Function.Surjective (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{0} k)) (TopCat.ofHom (fiberInclusion G M p)) m) := by
  obtain ⟨_, _, h₀, hodd⟩ := hasConnectedEvenFiniteCWStructure_iff.1 hB
  obtain ⟨_, ⟨j⟩⟩ := Nat.card_eq_one_iff_unique.1 h₀
  -- The base has a single zero-cell and `G` is the image of a torus. So both are path connected,
  -- and so is the total space of `P`.
  let _ : Unique (cell (univ : Set B) 0) := uniqueOfSubsingleton j
  have := pathConnectedSpace_of_unique_cell_zero (univ : Set B)
  have : PathConnectedSpace B := (Homeomorph.Set.univ B).pathConnectedSpace
  have : PathConnectedSpace G := hψ.pathConnectedSpace (map_continuous ψ)
  -- As the image of a commutative group, `G` is commutative.
  let _ : CommGroup G := (ψ : (ι → Circle) →* G).commGroupOfSurjective hψ
  -- Let the torus act through `ψ`. By `MulAction.compHom_smul_def`, `t • v` is then definitionally
  -- `ψ t • v`.
  let _ : MulAction (ι → Circle) M := MulAction.compHom M (ψ : (ι → Circle) →* G)
  let _ : MulAction (ι → Circle) V := MulAction.compHom V (ψ : (ι → Circle) →* G)
  let _ : MulAction (ι → Circle) A := MulAction.compHom A (ψ : (ι → Circle) →* G)
  have : ContinuousSMul (ι → Circle) M := MulAction.continuousSMul_compHom (map_continuous ψ)
  have : SMulCommClass G (ι → Circle) M := ⟨fun g t v ↦ smul_comm g (ψ t) v⟩
  have : SMulCommClass G (ι → Circle) V := ⟨fun g t v ↦ smul_comm g (ψ t) v⟩
  have hfixV (v : M) (hv : ∀ t : ι → Circle, t • v = v) : v ∈ range V.subtype :=
    ⟨⟨v, hfix (SubMulAction.mem_fixedPoints.2 fun g ↦ by
      obtain ⟨t, rfl⟩ := hψ g
      exact hv t)⟩, rfl⟩
  have hjV : IsOpenEmbedding V.subtype := hV.isOpenEmbedding_subtypeVal
  have hAfin := (finite_and_sum_bettiNumber_le_of_isOpenEmbedding (ι := ι) k
    ⟨V.subtype, fun t v ↦ map_smul V.subtype (ψ t) v⟩ hjV hfixV (fun t v ↦ hA (ψ t) v)
    ⟨i, fun t v ↦ map_smul i (ψ t) v⟩ ⟨r, fun t v ↦ map_smul r (ψ t) v⟩ hi hr hri H
    (fun s t v ↦ hH s (ψ t) v) hM).1
  refine surjective_singularCohomologyMap_fiberInclusion_of_forall_mul_sum_le k hM hD
    (fun D' hD' S ↦ (Nat.mul_le_mul_left _ hle).trans ?_) j p m
  exact sum_natCard_cell_mul_sum_bettiNumber_le (ι := ι) (P := P) k hodd V.subtype hjV
    (fun t v ↦ map_smul V.subtype (ψ t) v) hfixV hA (fun t v ↦ hA (ψ t) v)
    i (fun t v ↦ map_smul i (ψ t) v) r (fun t v ↦ map_smul r (ψ t) v) hi hr hri H hH
    (fun s t v ↦ hH s (ψ t) v)
    (fun _ ↦ TopCat.finite_singularHomology_totalSpace _ k fun q _ ↦ hM q) hAfin hD' S s

end Torus

namespace ComplexProjectiveSpace

section Torus

/-- The total space `(S²ⁿ⁺¹)^ι` of the finite torus model. -/
local notation "ET" ι:max n:max => ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

variable {ι : Type} [Finite ι] {M : Type} [TopologicalSpace M] [MulAction (ι → sphere (0 : ℂ) 1) M]
  [ContinuousSMul (ι → sphere (0 : ℂ) 1) M] [CompactSpace M] [T2Space M]
  {A : Type} [TopologicalSpace A] [MulAction (ι → sphere (0 : ℂ) 1) A]
  (k : Type) [Field k] [CharZero k]
  {V : SubMulAction (ι → sphere (0 : ℂ) 1) M} (hV : IsOpen (V : Set M))
  (hfix : SubMulAction.fixedPoints (ι → sphere (0 : ℂ) 1) M ≤ V)
  (hA : ∀ (t : ι → sphere (0 : ℂ) 1) (v : A), t • v = v)
  (i : A →[ι → sphere (0 : ℂ) 1] V) (r : V →[ι → sphere (0 : ℂ) 1] A)
  (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
  (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id V))
  (hH : ∀ (s : unitInterval) (t : ι → sphere (0 : ℂ) 1) (v : V), H (s, t • v) = t • H (s, v))
  (hM : ∀ q, Module.Finite k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) q).obj
    (ModuleCat.of k k)).obj (TopCat.of M)))
  {D s : Finset ℕ} (hD : ∀ q ∉ D, bettiNumber k M q = 0)
  (hle : ∑ q ∈ D, bettiNumber k M q ≤ ∑ q ∈ s, bettiNumber k A q) {n : ℕ} (x₀ : ET ι n)

include hV hfix hA hri hH hM hD hle

/-- **Every class of a torus space extends to its Borel construction when the fixed locus has the
same total Betti number.** Let the torus `T = (S¹)^ι` act continuously on a compact Hausdorff space
`M` with finite-dimensional homology over a field `k` of characteristic zero, and let an invariant
open neighbourhood `V` of the fixed locus have an equivariant deformation retraction onto a space
`A` with trivial action, such as `A = M^T`: there are equivariant maps `i : A → V` and `r : V → A`
with `r ∘ i = id`, and a homotopy `H` through equivariant maps from `i ∘ r` to the identity of `V`.
If the Betti numbers of `M` vanish outside the finite set `D`, and their sum is at most the sum of
the Betti numbers of `A` in some finite set of degrees, then restriction along the fibre inclusion
`v ↦ [x₀, v]`, `Hᵐ(ETₙ ×_T M; k) ⟶ Hᵐ(M; k)`, is surjective in every degree `m`. -/
theorem surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_le (m : ℕ) :
    Function.Surjective (_root_.TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{0} k)) (k := k)
      (M := 𝟙_ (ModuleCat.{0} k)) (TopCat.ofHom (torusBorelFiberInclusion M x₀)) m) := by
  rw [torusBorelFiberInclusion_eq_fiberInclusion]
  exact surjective_singularCohomologyMap_fiberInclusion_of_sum_bettiNumber_le
    (ψ := (Circle.piContinuousMulEquivSphere ι).toContinuousMonoidHom)
    (Circle.piContinuousMulEquivSphere ι).surjective k hV hfix hA i r hi hr hri H hH hM hD hle
    ((hasConnectedEvenFiniteCWStructure (n := n)).pi ι) _ m

/-- **Rational equivariant formality of torus spaces from Betti numbers.** Let the torus
`T = (S¹)^ι` act continuously on a compact Hausdorff space `M` with finite-dimensional homology over
a field `k` of characteristic zero, and let an invariant open neighbourhood `V` of the fixed locus
have an equivariant deformation retraction onto a space `A` with trivial action, such as `A = M^T`:
there are equivariant maps `i : A → V` and `r : V → A` with `r ∘ i = id`, and a homotopy `H` through
equivariant maps from `i ∘ r` to the identity of `V`. Suppose that the Betti numbers of `M` vanish
outside the finite set `D`, and that their sum is at most the sum of the Betti numbers of `A` in
some finite set of degrees.

Then for all bases `b d` of `Hᵈ(M; k)` there exist lifts `e d` of `b d` along the fibre inclusion
`v ↦ [x₀, v]` to classes of the finite Borel construction `ETₙ ×_T M` for which the Leray–Hirsch map
`⨁_{d + q = m} ⨁_i H^q((CPⁿ)^ι; k) ⟶ Hᵐ(ETₙ ×_T M; k)`, `(a_{d,i}) ↦ ∑ π^* a_{d,i} ⌣ e_{d,i}`, is
bijective in every degree `m`. So the cohomology of `ETₙ ×_T M` is free over that of `(CPⁿ)^ι`, on
lifts of a basis of the cohomology of `M`. -/
theorem exists_lerayHirsch_torusBorel_bijective_of_sum_bettiNumber_le {κ : ℕ → Type*}
    [∀ d, DecidableEq (κ d)]
    (b : ∀ d, Basis (κ d) k
      ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) d)) :
    ∃ e : ∀ d, κ d → (TopCat.of (TotalSpace M (TorusBorel ι n M))).singularCohomology
        (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) d,
      (∀ d j, _root_.TopCat.singularCohomologyMap
        (TopCat.ofHom (torusBorelFiberInclusion M x₀)) d (e d j) = b d j) ∧
      ∀ m, Function.Bijective (TopCat.lerayHirsch
        (projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) m e) := by
  -- The finiteness hypothesis of the Leray–Hirsch theorem has the coefficients `𝟙_ (ModuleCat k)`,
  -- which is `ModuleCat.of k k` by definition.
  obtain ⟨e, he, h⟩ := exists_lerayHirsch_torusBorel_bijective_of_surjective (fun d ↦ ⇑(b d)) x₀ <|
    surjective_singularCohomologyMap_torusBorelFiberInclusion_of_sum_bettiNumber_le k hV hfix hA i r
      hi hr hri H hH hM hD hle x₀
  exact ⟨e, he, fun m ↦ h m (fun d _ ↦ hM d) fun d _ ↦ ⟨(b d).linearIndependent, (b d).span_eq.ge⟩⟩

end Torus

end ComplexProjectiveSpace

end TauCeti
