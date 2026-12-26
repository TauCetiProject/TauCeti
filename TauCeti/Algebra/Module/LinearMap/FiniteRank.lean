/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Linear maps with range in a finitely generated submodule

A linear map `f : M →ₗ[R] N` is of *finite rank* (`LinearMap.IsFiniteRank`) if its range is
contained in a finitely generated submodule of `N`. This is the notion of finite image used for
operators on Banach modules over a coefficient ring: the completely continuous operators
(`ContinuousLinearMap.IsCompletelyContinuous`) are those that, for every `ε > 0`, are uniformly
within `ε * ‖x‖` of a continuous map of finite rank; over Tate scalars this is approximation in
the operator norm.

Mathlib's `LinearMap.HasFiniteRange` asks the range itself to be finitely generated. Over a
general ring a submodule of a finitely generated module need not be finitely generated, so that
predicate is not stable under addition or under precomposition. Asking only for a finitely
generated submodule containing the range repairs this: maps of finite rank are closed under
addition, negation, scalar multiplication and composition on either side by arbitrary linear maps,
over any ring. Over a Noetherian ring the two notions coincide
(`LinearMap.isFiniteRank_iff_hasFiniteRange`).

Over a division ring, a finite-rank perturbation of the identity, or more generally of a linear
equivalence, is injective if and only if it is surjective: it restricts to an endomorphism of the
finite-dimensional range of the perturbation. This algebraic Fredholm alternative gives the
equivalence of injectivity, surjectivity and invertibility for `1 - u` with `u` completely
continuous (`ContinuousLinearMap.IsCompletelyContinuous.injective_one_sub_iff_surjective`).

For explicit linear functionals `φⱼ` and vectors `fⱼ`, the equation `u + ∑ⱼ φⱼ(u) fⱼ = h` in a
module over a commutative ring reduces to the linear system `cᵢ + ∑ⱼ φᵢ(fⱼ) cⱼ = φᵢ(h)` for the
coefficients `cᵢ = φᵢ(u)` (`TauCeti.one_add_sum_smulRight_apply_eq_and_iff`).

## Main definitions

* `LinearMap.IsFiniteRank`: the range of `f` is contained in a finitely generated submodule.

## Main results

* `LinearMap.HasFiniteRange.isFiniteRank`: a map with finitely generated range has finite rank.
* `LinearMap.isFiniteRank_iff_exists_fg_range_le_span`: in a scalar tower, the finitely generated
  submodule witnessing finite rank can be taken over the smaller ring and then spanned over the
  larger ring.
* `LinearMap.isFiniteRank_iff_hasFiniteRange`: over a Noetherian ring, finite rank is equivalent to
  finitely generated range.
* `LinearMap.IsFiniteRank.add`, `LinearMap.IsFiniteRank.smul`, `LinearMap.IsFiniteRank.comp_left`,
  `LinearMap.IsFiniteRank.comp_right`: the closure properties, with no Noetherian hypothesis.
* `LinearMap.HasFiniteRange.injective_one_add_iff_surjective`: over a division ring, `1 + F` is
  injective if and only if it is surjective when `F` has finitely generated range.
* `LinearMap.HasFiniteRange.injective_equiv_add_iff_surjective`: the same for `e + w` with `e` a
  linear equivalence and `w` of finitely generated range.
* `TauCeti.range_sum_smulRight_le`, `TauCeti.isFiniteRank_sum_smulRight`,
  `TauCeti.hasFiniteRange_sum_smulRight`: the map `u ↦ ∑ⱼ φⱼ(u) fⱼ` takes values in the span of
  the `fⱼ`, so it has finite rank, and finitely generated range over a Noetherian ring.
* `TauCeti.one_add_sum_smulRight_apply_eq_and_iff`, `TauCeti.mem_range_one_add_sum_smulRight_iff`,
  `TauCeti.finrank_ker_one_add_sum_smulRight`, `TauCeti.bijective_one_add_sum_smulRight_iff`: the
  linear system of `u + ∑ⱼ φⱼ(u) fⱼ = h` for linear functionals `φⱼ`, and what it says about
  solvability, the homogeneous solutions and unique solvability.

## References

* C. Johansson and J. Newton, *Extended eigenvarieties for overconvergent cohomology*,
  arXiv:1604.07739, §2.1.
-/

public section

open Submodule

namespace LinearMap

variable {R M N P : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

/-- A linear map is of **finite rank** if its range is contained in a finitely generated
submodule of its codomain. Over a Noetherian ring this is `LinearMap.HasFiniteRange`
(`LinearMap.isFiniteRank_iff_hasFiniteRange`); in general it is weaker. -/
def IsFiniteRank (f : M →ₗ[R] N) : Prop :=
  ∃ Q : Submodule R N, Q.FG ∧ range f ≤ Q

theorem isFiniteRank_iff {f : M →ₗ[R] N} :
    f.IsFiniteRank ↔ ∃ Q : Submodule R N, Q.FG ∧ range f ≤ Q :=
  Iff.rfl

/-- A linear map has finite rank if and only if all its values lie in a common finitely generated
submodule. -/
theorem isFiniteRank_iff_forall_mem {f : M →ₗ[R] N} :
    f.IsFiniteRank ↔ ∃ Q : Submodule R N, Q.FG ∧ ∀ x, f x ∈ Q :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ h (mem_range_self f x),
    fun h ↦ by rintro _ ⟨x, rfl⟩; exact h x⟩

/-- In a scalar tower, a linear map has finite rank if and only if its range lies in the
`R`-span of a finitely generated submodule over the smaller scalar ring `S`. -/
theorem isFiniteRank_iff_exists_fg_range_le_span (S : Type*) [Semiring S] [SMul S R]
    [Module S N] [IsScalarTower S R N] {f : M →ₗ[R] N} :
    f.IsFiniteRank ↔ ∃ L : Submodule S N, L.FG ∧ range f ≤ span R (L : Set N) := by
  rw [isFiniteRank_iff]
  have hspan (t : Finset N) : span R (span S (t : Set N) : Set N) = span R (t : Set N) :=
    span_span_of_tower S R _
  constructor
  · rintro ⟨Q, ⟨t, rfl⟩, h⟩
    exact ⟨span S (t : Set N), fg_span t.finite_toSet, h.trans (hspan t).ge⟩
  · rintro ⟨L, ⟨t, rfl⟩, h⟩
    exact ⟨span R (t : Set N), fg_span t.finite_toSet, h.trans (hspan t).le⟩

theorem HasFiniteRange.isFiniteRank {f : M →ₗ[R] N} (hf : f.HasFiniteRange) : f.IsFiniteRank :=
  ⟨range f, hf, le_rfl⟩

@[simp]
theorem IsFiniteRank.zero : (0 : M →ₗ[R] N).IsFiniteRank :=
  HasFiniteRange.zero.isFiniteRank

/-- Every linear map into a finitely generated module has finite rank. -/
@[simp]
theorem IsFiniteRank.of_finite_rng [Module.Finite R N] {f : M →ₗ[R] N} : f.IsFiniteRank :=
  ⟨⊤, Module.Finite.fg_top, le_top⟩

/-- The codomain of a surjective map of finite rank is finitely generated. -/
theorem IsFiniteRank.finite_of_surjective {f : M →ₗ[R] N} (hf : f.IsFiniteRank)
    (hs : Function.Surjective f) : Module.Finite R N := by
  obtain ⟨Q, hQ, h⟩ := hf
  rw [range_eq_top.mpr hs, top_le_iff] at h
  exact ⟨h ▸ hQ⟩

theorem IsFiniteRank.add {f g : M →ₗ[R] N} (hf : f.IsFiniteRank) (hg : g.IsFiniteRank) :
    (f + g).IsFiniteRank := by
  obtain ⟨Q₁, hQ₁, hf⟩ := hf
  obtain ⟨Q₂, hQ₂, hg⟩ := hg
  exact ⟨Q₁ ⊔ Q₂, hQ₁.sup hQ₂, (range_add_le f g).trans (sup_le_sup hf hg)⟩

/-- Postcomposing a map of finite rank with any linear map gives a map of finite rank. -/
theorem IsFiniteRank.comp_left {f : M →ₗ[R] N} (hf : f.IsFiniteRank) (g : N →ₗ[R] P) :
    (g ∘ₗ f).IsFiniteRank := by
  obtain ⟨Q, hQ, hf⟩ := hf
  exact ⟨Q.map g, hQ.map g, by rw [range_comp]; exact map_mono hf⟩

/-- Precomposing a map of finite rank with any linear map gives a map of finite rank. Unlike
`LinearMap.HasFiniteRange.comp_right`, this needs no Noetherian hypothesis. -/
theorem IsFiniteRank.comp_right {g : N →ₗ[R] P} (hg : g.IsFiniteRank) (f : M →ₗ[R] N) :
    (g ∘ₗ f).IsFiniteRank := by
  obtain ⟨Q, hQ, hg⟩ := hg
  exact ⟨Q, hQ, (range_comp_le_range f g).trans hg⟩

theorem IsFiniteRank.smul {S : Type*} [Monoid S] [DistribMulAction S N] [SMulCommClass R S N]
    {f : M →ₗ[R] N} (hf : f.IsFiniteRank) (c : S) : (c • f).IsFiniteRank := by
  have h : (c • LinearMap.id) ∘ₗ f = c • f := by ext; simp
  exact h ▸ hf.comp_left _

end Semiring

/-- If two endomorphisms differ by a map of finite rank, so do their `n`-th powers. -/
theorem IsFiniteRank.pow_sub_pow [Semiring R] [AddCommGroup M] [Module R M]
    {f g : Module.End R M} (h : (f - g).IsFiniteRank) (n : ℕ) :
    (f ^ n - g ^ n).IsFiniteRank := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Split the difference at the mixed product g ^ n * f.
    simpa only [← Module.End.mul_eq_comp, sub_mul, mul_sub, sub_add_sub_cancel, pow_succ]
      using (ih.comp_right f).add (h.comp_left (g ^ n))

section Ring

variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem IsFiniteRank.neg {f : M →ₗ[R] N} (hf : f.IsFiniteRank) : (-f).IsFiniteRank := by
  rwa [IsFiniteRank, range_neg]

/-- Finite rank is invariant under negation. -/
@[simp]
theorem IsFiniteRank.neg_iff {f : M →ₗ[R] N} : (-f).IsFiniteRank ↔ f.IsFiniteRank :=
  ⟨fun hf ↦ by simpa using hf.neg, IsFiniteRank.neg⟩

theorem IsFiniteRank.sub {f g : M →ₗ[R] N} (hf : f.IsFiniteRank) (hg : g.IsFiniteRank) :
    (f - g).IsFiniteRank :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Over a Noetherian ring, a map of finite rank has finitely generated range. -/
theorem IsFiniteRank.hasFiniteRange [IsNoetherianRing R] {f : M →ₗ[R] N} (hf : f.IsFiniteRank) :
    f.HasFiniteRange := by
  obtain ⟨Q, hQ, hf⟩ := hf
  exact hQ.of_le hf

/-- Over a Noetherian ring, a linear map has finite rank if and only if its range is finitely
generated. -/
theorem isFiniteRank_iff_hasFiniteRange [IsNoetherianRing R] {f : M →ₗ[R] N} :
    f.IsFiniteRank ↔ f.HasFiniteRange :=
  ⟨IsFiniteRank.hasFiniteRange, HasFiniteRange.isFiniteRank⟩

end Ring

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- For a linear map `F` with finitely generated range, `1 + F` is injective if and only if it is
surjective (the Fredholm alternative for finite-rank perturbations of the identity). -/
theorem HasFiniteRange.injective_one_add_iff_surjective {F : V →ₗ[K] V} (hF : F.HasFiniteRange) :
    Function.Injective (1 + F : V →ₗ[K] V) ↔ Function.Surjective (1 + F : V →ₗ[K] V) := by
  have : Module.Finite K (range F) := Module.Finite.iff_fg.mpr hF
  have hmaps : ∀ x ∈ range F, (1 + F) x ∈ range F := fun x hx ↦
    add_mem hx (mem_range_self F x)
  -- Since `(1 + F) x - x = F x ∈ range F`, the preimage of `range F` under `1 + F` is `range F`.
  have hmem : ∀ x, (1 + F) x ∈ range F → x ∈ range F := fun x hx ↦ by
    simpa using sub_mem hx (mem_range_self F x)
  -- On the finite-dimensional invariant subspace `range F`, injectivity and surjectivity of
  -- `1 + F` agree.
  have key := injOn_iff_surjOn hmaps
  constructor
  · -- Solve `(1 + F) r = F y` inside `range F`; then `(1 + F) (y - r) = y`.
    intro hinj y
    obtain ⟨r, -, hr⟩ := key.mp hinj.injOn (mem_range_self F y)
    exact ⟨y - r, by rw [map_sub, hr]; simp⟩
  · -- By `hmem`, every preimage of a point of `range F` already lies in `range F`.
    intro hsurj
    have hsurjOn : Set.SurjOn (1 + F : V →ₗ[K] V) (range F) (range F) := fun r hr ↦ by
      obtain ⟨x, rfl⟩ := hsurj r
      exact ⟨x, hmem _ hr, rfl⟩
    -- A kernel vector lies in `range F` by `hmem`, where `1 + F` is injective.
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    exact key.mpr hsurjOn (hmem x (hx ▸ zero_mem _)) (zero_mem _) (by simpa using hx)

/-- For a linear equivalence `e` and a linear map `w` with finitely generated range, `e + w` is
injective if and only if it is surjective. -/
theorem HasFiniteRange.injective_equiv_add_iff_surjective {W : Type*} [AddCommGroup W] [Module K W]
    {e : V ≃ₗ[K] W} {w : V →ₗ[K] W}
    (hw : w.HasFiniteRange) :
    Function.Injective ((e : V →ₗ[K] W) + w) ↔ Function.Surjective ((e : V →ₗ[K] W) + w) := by
  have h : (e : V →ₗ[K] W) + w = (e : V →ₗ[K] W) ∘ₗ (1 + (e.symm : W →ₗ[K] V) ∘ₗ w) := by
    ext; simp
  rw [h, coe_comp, LinearEquiv.coe_toLinearMap, EquivLike.comp_injective, EquivLike.comp_surjective]
  exact (hw.comp_left _).injective_one_add_iff_surjective

end DivisionRing

end LinearMap

namespace TauCeti

open Module
open scoped Matrix

/-! ### Reduction of finite-rank perturbations of the identity to linear systems -/

section SumSmulRight

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [Fintype ι]

/-- The map `u ↦ ∑ⱼ φⱼ(u) fⱼ` takes values in the span of the `fⱼ`. -/
theorem range_sum_smulRight_le (φ : ι → Module.Dual R M) (f : ι → N) :
    LinearMap.range (∑ j, (φ j).smulRight (f j)) ≤ Submodule.span R (Set.range f) := by
  rintro _ ⟨u, rfl⟩
  simpa using Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (φ j u) (Submodule.subset_span (Set.mem_range_self j))

/-- The map `u ↦ ∑ⱼ φⱼ(u) fⱼ` has finite rank. -/
theorem isFiniteRank_sum_smulRight (φ : ι → Module.Dual R M) (f : ι → N) :
    (∑ j, (φ j).smulRight (f j)).IsFiniteRank :=
  ⟨_, Submodule.fg_span (Set.finite_range f), range_sum_smulRight_le φ f⟩

end SumSmulRight

/-- Over a Noetherian ring, the map `u ↦ ∑ⱼ φⱼ(u) fⱼ` has finitely generated range. -/
theorem hasFiniteRange_sum_smulRight {R M N ι : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Fintype ι]
    (φ : ι → Module.Dual R M) (f : ι → N) :
    (∑ j, (φ j).smulRight (f j)).HasFiniteRange :=
  (isFiniteRank_sum_smulRight φ f).hasFiniteRange

section Functional

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- The `i`-th entry of `(1 + G) *ᵥ c`, for `Gᵢⱼ = φᵢ(fⱼ)`. -/
private theorem one_add_of_mulVec_apply (φ : ι → Module.Dual R M) (f : ι → M) (c : ι → R)
    (i : ι) : ((1 + Matrix.of fun i j ↦ φ i (f j)) *ᵥ c) i = c i + ∑ j, φ i (f j) * c j := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct]

/-- **Reduction of a finite-rank perturbation of the identity to a linear system.** Let
`K u = ∑ⱼ φⱼ(u) fⱼ` for linear functionals `φⱼ` and vectors `fⱼ`. A vector `u` solves
`u + K u = h` with coefficients `cᵢ = φᵢ(u)` exactly when `c` solves the linear system
`cᵢ + ∑ⱼ φᵢ(fⱼ) cⱼ = φᵢ(h)` and `u = h - ∑ⱼ cⱼ fⱼ`. So `u ↦ (φᵢ(u))ᵢ` and
`c ↦ h - ∑ⱼ cⱼ fⱼ` are inverse bijections between the solutions of the equation and those of the
system. -/
theorem one_add_sum_smulRight_apply_eq_and_iff (φ : ι → Module.Dual R M) (f : ι → M) {u h : M}
    {c : ι → R} :
    ((1 + ∑ j, (φ j).smulRight (f j) : Module.End R M) u = h ∧ (fun i ↦ φ i u) = c) ↔
      (1 + Matrix.of fun i j ↦ φ i (f j)) *ᵥ c = (fun i ↦ φ i h) ∧ u = h - ∑ j, c j • f j := by
  have hK : ∀ v : M, (1 + ∑ j, (φ j).smulRight (f j) : Module.End R M) v =
      v + ∑ j, φ j v • f j := fun v ↦ by simp
  rw [hK]
  constructor
  · -- Applying `φᵢ` to `u + ∑ⱼ cⱼ fⱼ = h` gives the `i`-th equation of the system.
    rintro ⟨hu, rfl⟩
    refine ⟨funext fun i ↦ ?_, eq_sub_of_add_eq hu⟩
    rw [one_add_of_mulVec_apply, ← hu]
    simp [map_sum, mul_comm]
  · -- The `i`-th equation of the system says that `h - ∑ⱼ cⱼ fⱼ` has coefficient `cᵢ`.
    rintro ⟨hc, rfl⟩
    have hu : ∀ i, φ i (h - ∑ j, c j • f j) = c i := fun i ↦ by
      rw [map_sub, map_sum, ← congrFun hc i, one_add_of_mulVec_apply]
      simp [mul_comm]
    simp [hu]

/-- **Solvability of a finite-rank perturbation of the identity.** `u + K u = h`, with
`K u = ∑ⱼ φⱼ(u) fⱼ`, has a solution exactly when the linear system
`cᵢ + ∑ⱼ φᵢ(fⱼ) cⱼ = φᵢ(h)` has one. -/
theorem mem_range_one_add_sum_smulRight_iff (φ : ι → Module.Dual R M) (f : ι → M) {h : M} :
    h ∈ LinearMap.range (1 + ∑ j, (φ j).smulRight (f j) : Module.End R M) ↔
      ∃ c, (1 + Matrix.of fun i j ↦ φ i (f j)) *ᵥ c = fun i ↦ φ i h := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨_, ((one_add_sum_smulRight_apply_eq_and_iff φ f).1 ⟨hu, rfl⟩).1⟩
  · rintro ⟨c, hc⟩
    exact ⟨_, ((one_add_sum_smulRight_apply_eq_and_iff φ f).2 ⟨hc, rfl⟩).1⟩

/-- The homogeneous equation `u + ∑ⱼ φⱼ(u) fⱼ = 0` has as many linearly independent solutions as
the homogeneous system `cᵢ + ∑ⱼ φᵢ(fⱼ) cⱼ = 0`: `u ↦ (φᵢ(u))ᵢ` is a linear isomorphism between
the two solution spaces, with inverse `c ↦ -∑ⱼ cⱼ fⱼ`. -/
theorem finrank_ker_one_add_sum_smulRight (φ : ι → Module.Dual R M) (f : ι → M) :
    finrank R (LinearMap.ker (1 + ∑ j, (φ j).smulRight (f j) : Module.End R M)) =
      finrank R (LinearMap.ker (1 + Matrix.of fun i j ↦ φ i (f j)).mulVecLin) := by
  set T := (1 + ∑ j, (φ j).smulRight (f j) : Module.End R M)
  set G := 1 + Matrix.of fun i j ↦ φ i (f j)
  -- The coefficient map `u ↦ (φᵢ(u))ᵢ` and the reconstruction `c ↦ -∑ⱼ cⱼ fⱼ`.
  let B : M →ₗ[R] ι → R := LinearMap.pi φ
  let A : (ι → R) →ₗ[R] M := -Fintype.linearCombination R f
  -- The homogeneous case of `one_add_sum_smulRight_apply_eq_and_iff`, in terms of `B` and `A`.
  have hmem : ∀ u c, (T u = 0 ∧ B u = c) ↔ (G.mulVecLin c = 0 ∧ u = A c) := fun u c ↦ by
    have hb : (fun i ↦ φ i (0 : M)) = 0 := funext fun _ ↦ map_zero _
    have hA : A c = 0 - ∑ j, c j • f j := by simp [A, Fintype.linearCombination_apply]
    rw [Matrix.mulVecLin_apply, hA, ← hb]
    exact one_add_sum_smulRight_apply_eq_and_iff φ f
  have hB : ∀ u ∈ LinearMap.ker T, B u ∈ LinearMap.ker G.mulVecLin :=
    fun u hu ↦ ((hmem u _).1 ⟨hu, rfl⟩).1
  have hA : ∀ c ∈ LinearMap.ker G.mulVecLin, A c ∈ LinearMap.ker T :=
    fun c hc ↦ ((hmem _ c).2 ⟨hc, rfl⟩).1
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap (B.restrict hB) (A.restrict hA) ?_ ?_)
  · ext c : 2
    exact ((hmem _ c).2 ⟨c.property, rfl⟩).2
  · ext u : 2
    exact ((hmem u _).1 ⟨u.property, rfl⟩).2.symm

end Functional

section FieldFunctional

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]

/-- **Fredholm's criterion for finite-rank perturbations of the identity.**
`u ↦ u + ∑ⱼ φⱼ(u) fⱼ` is bijective exactly when the matrix `1 + G`, `Gᵢⱼ = φᵢ(fⱼ)`, has nonzero
determinant. -/
theorem bijective_one_add_sum_smulRight_iff (φ : ι → Module.Dual K V) (f : ι → V) :
    Function.Bijective (1 + ∑ j, (φ j).smulRight (f j) : Module.End K V) ↔
      (1 + Matrix.of fun i j ↦ φ i (f j)).det ≠ 0 := by
  set G := 1 + Matrix.of fun i j ↦ φ i (f j)
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · -- A null vector `c` of `1 + G` gives the solution `-∑ⱼ cⱼ fⱼ` of the homogeneous equation,
    -- whose coefficients are `c`.
    refine fun hT ↦ Matrix.mulVec_injective_iff_isUnit.1 fun c c' hcc' ↦ ?_
    rw [← sub_eq_zero, ← Matrix.mulVec_sub] at hcc'
    have hc : G *ᵥ (c - c') = fun i ↦ φ i (0 : V) := by simpa [Pi.zero_def] using hcc'
    obtain ⟨hu, hcu⟩ := (one_add_sum_smulRight_apply_eq_and_iff φ f).2 ⟨hc, rfl⟩
    rw [← sub_eq_zero, ← hcu, hT.1 (hu.trans (map_zero _).symm)]
    simp [Pi.zero_def]
  · intro hG
    refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨hc, hu'⟩ := (one_add_sum_smulRight_apply_eq_and_iff φ f).1 ⟨hu, rfl⟩
      have h0 := Matrix.mulVec_injective_iff_isUnit.2 hG
        (hc.trans ((funext fun _ ↦ map_zero _).trans (Matrix.mulVec_zero G).symm))
      rw [hu']
      simp [congrFun h0]
    · obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hG fun i ↦ φ i h
      exact ⟨_, ((one_add_sum_smulRight_apply_eq_and_iff φ f).2 ⟨hc, rfl⟩).1⟩

end FieldFunctional

end TauCeti
