/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SaturatedSet.Basic
import TauCeti.LinearAlgebra.RootSystem.Base.SimplePairing
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.IntegralDominance
import TauCeti.LinearAlgebra.RootSystem.Isomorphism.SimpleRoots

/-!
# A based root datum is determined by its dominant weights and highest weights

Let `P` and `Q` be finite root pairings over a linearly ordered ring, such as root data over `ℤ`,
with bases `b` and `c`, and let `f` be a linear isomorphism of their weight modules. This file
proves that `f` extends to an isomorphism of root pairings carrying `b` to `c` as soon as it matches
the dominant weights and the dominance order on them. The coroots do not appear in this criterion:
they are recovered from the dominant chamber.

* The simple roots are the indecomposable elements of the monoid of natural combinations of simple
  roots, and every element of this monoid is a difference of two comparable dominant weights.
* If `x` is dominant and `αᵢ` is simple, then `x + sᵢ x = 2x - ⟨x, αᵢ^∨⟩ αᵢ` is dominant. Applying
  `f` and pairing with the simple coroot `βⱼ^∨` for `βⱼ = f αᵢ` gives `⟨x, αᵢ^∨⟩ ≤ ⟨f x, βⱼ^∨⟩`, and
  equality follows by symmetry.

The order may be replaced by the weights of irreducible representations in characteristic zero: for
dominant integral `μ`, the weights of the one with highest weight `μ` lie below `μ`, and `μ - αᵢ` is
a weight when `αᵢ` is a simple root with `⟨μ, αᵢ^∨⟩ ≠ 0`. Families of sets of weights with these
properties (`RootPairing.Base.IsHighestWeightFamily`, which asks the first one for every dominant
`μ`) already determine the simple roots. In this form the root datum of a reductive group in
characteristic zero is read off from its category of representations with the weight functor of a
maximal torus. In characteristic `p` Weyl modules have both properties, but irreducible
representations can fail the second: that of highest weight `p μ` is a Frobenius twist, with all its
weights in `p X`. In the geometric Satake equivalence the weights are the cocharacters of
a torus, and one of the two root pairings is `P.flip` with the base `b.flip`: the simple objects are
indexed by dominant coweights, and their weights are bounded by the dominance order for the simple
coroots.

## Main definitions

* `RootPairing.Base.IsHighestWeightFamily`: a family of sets of weights, indexed by highest weights;
  the set at a dominant `μ` is bounded above by `μ` in the dominance order, and the set at a dominant
  integral `μ` contains `μ - αᵢ` when `⟨μ, αᵢ^∨⟩ ≠ 0`.

## Main results

* `RootPairing.coroot'_apply_eq_of_forall_mem_dominantChamber_iff`: an isomorphism of weight modules
  matching the dominant chambers and a pair of simple roots matches their coroots.
* `RootPairing.exists_equiv_iff_rootLE`: an isomorphism of weight modules extends to an isomorphism
  of based root pairings if and only if it matches dominant weights and the order on them.
* `RootPairing.exists_equiv_of_isHighestWeightFamily`: it extends as soon as it matches dominant
  weights and two highest weight families.
* `RootPairing.exists_equiv_iff_image_saturatedSet`: it extends if and only if it matches dominant
  weights and saturated sets.

## References

* D. Kazhdan, M. Larsen, Y. Varshavsky, *On the Tannakian formalism and the Langlands conjectures*,
  Algebra Number Theory 8 (2014), 243–256.
* I. Mirković, K. Vilonen, *Geometric Langlands duality and representations of algebraic groups over
  commutative rings*, Ann. of Math. 166 (2007), 95–143, §7.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VI.11.
-/

public section

open TauCeti

namespace RootPairing

/-- **A family of sets of weights behaving like the weights of irreducible representations in
characteristic zero**, indexed by their highest weights: for dominant `μ` every member of `wt μ`
lies below `μ` in integral root dominance, and for dominant integral `μ` and a simple root `αᵢ` with
`⟨μ, αᵢ^∨⟩ ≠ 0`, the weight `μ - αᵢ` belongs to `wt μ`. Nothing is asked of `wt μ` when `μ` is not
dominant. -/
structure Base.IsHighestWeightFamily {ι R M N : Type*} [CommRing R] [Preorder R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)
    (wt : M → Set M) : Prop where
  /-- The weights lie below the highest weight. -/
  rootLE_of_mem {μ ν : M} (hμ : μ ∈ dominantChamber P b) (hν : ν ∈ wt μ) : P.rootLE b ν μ
  /-- A simple root not orthogonal to a dominant integral highest weight can be subtracted from
  it. -/
  sub_root_mem {μ : M} (hμ : μ ∈ dominantChamber P b)
    (hint : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i μ = n) {i : ι} (hi : i ∈ b.support)
    (hne : P.coroot' i μ ≠ 0) : μ - P.root i ∈ wt μ

/-- **Saturated sets form a highest weight family.** -/
theorem Base.isHighestWeightFamily_saturatedSet {ι R M N : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [Preorder R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : RootPairing ι R M N} [Finite ι] (b : P.Base) :
    b.IsHighestWeightFamily (P.saturatedSet b) where
  rootLE_of_mem _ hν := rootLE_of_mem_saturatedSet hν
  sub_root_mem {μ} _ hint i hi hne := by
    have := b.isCrystallographic
    have := b.isReduced
    obtain ⟨n, hn⟩ := hint i hi
    have hself := self_mem_saturatedSet hint
    have hrefl := reflection_mem_saturatedSet_iff (i := i).mpr hself
    rw [reflection_apply, hn, Nat.cast_smul_eq_nsmul] at hrefl
    simpa using sub_nsmul_root_mem_saturatedSet_of_le
      (Nat.one_le_iff_ne_zero.mpr fun h ↦ hne (by simp [hn, h])) hself hrefl

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} {b : P.Base} {c : Q.Base}

/-- If a linear map carries dominant weights to dominant weights and a simple root to a simple root,
then the coroot of the first is at most that of the second on dominant weights. -/
theorem coroot'_le_coroot'_apply_of_mem_dominantChamber {f : M →ₗ[R] M₂}
    (hdom : ∀ x ∈ dominantChamber P b, f x ∈ dominantChamber Q c) {i : ι} (hi : i ∈ b.support)
    {j : ι₂} (hj : j ∈ c.support) (hij : f (P.root i) = Q.root j) {x : M}
    (hx : x ∈ dominantChamber P b) : P.coroot' i x ≤ Q.coroot' j (f x) := by
  have h := (mem_dominantChamber Q c _).mp (hdom _ (add_reflection_mem_dominantChamber hx hi)) j hj
  simp only [reflection_apply, map_add, map_sub, map_smul, hij, root_coroot'_eq_pairing,
    pairing_same, smul_eq_mul] at h
  linarith

variable [Finite ι]

/-- **The coroot of a simple root is determined by the dominant chamber.** A linear isomorphism
matching the dominant weights and carrying a simple root to a simple root matches their coroots. -/
theorem coroot'_apply_eq_of_forall_mem_dominantChamber_iff {f : M ≃ₗ[R] M₂}
    (hdom : ∀ x, f x ∈ dominantChamber Q c ↔ x ∈ dominantChamber P b) {i : ι} (hi : i ∈ b.support)
    {j : ι₂} (hj : j ∈ c.support) (hij : f (P.root i) = Q.root j) (x : M) :
    Q.coroot' j (f x) = P.coroot' i x := by
  have := b.isCrystallographic
  have := b.isReduced
  have key {x : M} (hx : x ∈ dominantChamber P b) : Q.coroot' j (f x) = P.coroot' i x := by
    refine le_antisymm ?_ (coroot'_le_coroot'_apply_of_mem_dominantChamber (f := f.toLinearMap)
      (fun x ↦ (hdom x).mpr) hi hj hij hx)
    simpa using coroot'_le_coroot'_apply_of_mem_dominantChamber (f := f.symm.toLinearMap)
      (fun y hy ↦ (hdom _).mp (by simpa using hy)) hj hi (by simp [← hij]) ((hdom x).mpr hx)
  obtain ⟨μ, hμ, ν, hν, rfl⟩ := P.exists_mem_dominantChamber_sub_eq b x
  rw [map_sub, map_sub, map_sub, key hμ, key hν]

variable [Finite ι₂]

/-- **A based root pairing is determined by its dominant chamber and the monoid generated by its
simple roots.** -/
theorem exists_equiv_of_map_posRootCone_eq {f : M ≃ₗ[R] M₂}
    (hdom : ∀ x, f x ∈ dominantChamber Q c ↔ x ∈ dominantChamber P b)
    (hcone : (posRootCone P b).map (f : M →+ M₂) = posRootCone Q c) :
    ∃ e : P.Equiv Q, e.weightEquiv = f ∧ b.map e = c := by
  obtain ⟨e, he⟩ := b.exists_supportEquiv_of_map_posRootCone_eq c f hcone
  have hcoroot (i : b.support) (x : M) : Q.coroot' (e i) (f x) = P.coroot' i x :=
    coroot'_apply_eq_of_forall_mem_dominantChamber_iff hdom i.property (e i).property (he i) x
  exact ⟨b.equivOfSimple c f e he hcoroot, by simp, by simp⟩

/-- **A based root pairing is determined by its dominant weights and the dominance order on them.**
A linear isomorphism of weight modules extends to an isomorphism of root pairings carrying `b` to
`c` if and only if it matches the dominant weights and integral root dominance between dominant
weights. -/
theorem exists_equiv_iff_rootLE {f : M ≃ₗ[R] M₂} :
    (∃ e : P.Equiv Q, e.weightEquiv = f ∧ b.map e = c) ↔
      (∀ x, f x ∈ dominantChamber Q c ↔ x ∈ dominantChamber P b) ∧
        ∀ x ∈ dominantChamber P b, ∀ y ∈ dominantChamber P b,
          (Q.rootLE c (f x) (f y) ↔ P.rootLE b x y) := by
  classical
  have := b.isCrystallographic
  have := b.isReduced
  refine ⟨?_, fun ⟨hdom, hle⟩ ↦ exists_equiv_of_map_posRootCone_eq hdom ?_⟩
  · rintro ⟨e, rfl, rfl⟩
    exact ⟨fun x ↦ e.weightEquiv_mem_dominantChamber_map_iff b, fun x _ y _ ↦
      e.rootLE_weightEquiv_map_iff x y⟩
  · -- every weight is a difference of dominant ones, so the order on these determines the monoid
    have hmem (z : M) : f z ∈ posRootCone Q c ↔ z ∈ posRootCone P b := by
      obtain ⟨y, hy, x, hx, rfl⟩ := P.exists_mem_dominantChamber_sub_eq b z
      simpa only [rootLE_iff_sub_mem_posRootCone, map_sub] using hle x hx y hy
    ext y
    obtain ⟨z, rfl⟩ := f.surjective y
    simp [hmem]

omit [Finite ι₂] in
/-- A linear isomorphism matching dominant weights and two highest weight families carries the
simple roots of the first into the monoid generated by the simple roots of the second. -/
private theorem apply_root_mem_posRootCone {f : M ≃ₗ[R] M₂} {wt : M → Set M} {wt₂ : M₂ → Set M₂}
    (hdom : ∀ x, f x ∈ dominantChamber Q c ↔ x ∈ dominantChamber P b)
    (hP : b.IsHighestWeightFamily wt) (hQ : c.IsHighestWeightFamily wt₂)
    (hwt : ∀ x ∈ dominantChamber P b, f '' wt x = wt₂ (f x)) {i : ι} (hi : i ∈ b.support) :
    f (P.root i) ∈ posRootCone Q c := by
  have := b.isCrystallographic
  have := b.isReduced
  -- the sum `2ρ` of the positive roots pairs to `2` with every simple coroot
  have h2ρ := openDominantChamber_subset_dominantChamber P b
    (twoWeylVector_mem_openDominantChamber P b)
  have hmem := hP.sub_root_mem h2ρ
    (fun j hj ↦ ⟨2, by simp [coroot'_twoWeylVector P b hj]⟩) hi
    (by simp [coroot'_twoWeylVector P b hi])
  have hle := hQ.rootLE_of_mem ((hdom _).mpr h2ρ)
    (hwt _ h2ρ ▸ Set.mem_image_of_mem f hmem)
  rwa [rootLE_iff_sub_mem_posRootCone, map_sub, sub_sub_cancel] at hle

/-- **A based root pairing is determined by its dominant weights and a highest weight family**, such
as the weights of the irreducible representations in characteristic zero. A linear isomorphism of
weight modules that matches the dominant weights and carries a highest weight family for `b` to one
for `c` extends to an isomorphism of root pairings carrying `b` to `c`. -/
theorem exists_equiv_of_isHighestWeightFamily {f : M ≃ₗ[R] M₂} {wt : M → Set M} {wt₂ : M₂ → Set M₂}
    (hdom : ∀ x, f x ∈ dominantChamber Q c ↔ x ∈ dominantChamber P b)
    (hP : b.IsHighestWeightFamily wt) (hQ : c.IsHighestWeightFamily wt₂)
    (hwt : ∀ x ∈ dominantChamber P b, f '' wt x = wt₂ (f x)) :
    ∃ e : P.Equiv Q, e.weightEquiv = f ∧ b.map e = c := by
  refine exists_equiv_of_map_posRootCone_eq hdom (le_antisymm ?_ ?_)
  · rw [AddSubmonoid.map_le_iff_le_comap, posRootCone_def, AddSubmonoid.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    exact apply_root_mem_posRootCone hdom hP hQ hwt hi
  · rw [posRootCone_def Q, AddSubmonoid.closure_le]
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨f.symm (Q.root j), ?_, f.apply_symm_apply _⟩
    refine apply_root_mem_posRootCone (f := f.symm) (fun y ↦ by simp [← hdom]) hQ hP
      (fun y hy ↦ ?_) hj
    rw [← f.apply_symm_apply y, ← hwt _ ((hdom _).mp (by simpa using hy)), Set.image_image]
    simp

/-- **A based root pairing is determined by its dominant weights and its saturated sets.** A linear
isomorphism of weight modules extends to an isomorphism of root pairings carrying `b` to `c` if and
only if it matches the dominant weights and the saturated sets attached to them. -/
theorem exists_equiv_iff_image_saturatedSet {f : M ≃ₗ[R] M₂} :
    (∃ e : P.Equiv Q, e.weightEquiv = f ∧ b.map e = c) ↔
      (∀ x, f x ∈ dominantChamber Q c ↔ x ∈ dominantChamber P b) ∧
        ∀ x ∈ dominantChamber P b, f '' P.saturatedSet b x = Q.saturatedSet c (f x) := by
  refine ⟨?_, fun ⟨hdom, hsat⟩ ↦ exists_equiv_of_isHighestWeightFamily hdom
    b.isHighestWeightFamily_saturatedSet c.isHighestWeightFamily_saturatedSet hsat⟩
  rintro ⟨e, rfl, rfl⟩
  exact ⟨fun x ↦ e.weightEquiv_mem_dominantChamber_map_iff b, fun x _ ↦ e.image_saturatedSet x⟩

end RootPairing
