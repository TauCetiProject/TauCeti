/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Algebraic operations on smooth maps

This file complements Mathlib's algebraic structures on spaces of smooth maps with the pointwise
evaluation of finite sums, with the iterated derivatives of a difference of `C^n` maps between
normed spaces, with the pullback of smooth functions along a smooth map, and with the transport of
pointwise identities between scalar-valued smooth functions to identities in the algebra of smooth
functions. It also bundles the coordinate functions of a basis of a finite-dimensional space as
smooth functions, and defines the subgroup of `C^n` maps into a Lie group which are equal to `1`
on a neighbourhood of a given set.

## Main definitions

* `ContMDiffMap.ringHomOfFamily`: a pointwise differentiable family of ring homomorphisms,
  bundled as a ring homomorphism into differentiable functions.
* `Module.Basis.smoothCoord`: the `i`-th coordinate function of a basis, as a smooth function.
* `ContMDiffMap.nhdsOneSubgroup`, `ContMDiffMap.nhdsZeroAddSubgroup`: the `C^n` maps into a Lie
  group equal to `1` (or, additively, vanishing) on a neighbourhood of a set, as a subgroup.

## Main results

* `ContMDiffMap.coe_sum`, `ContMDiffMap.coe_prod`, `ContMDiffMap.coe_zpow`: the coercion of a
  finite sum or product, or of an integer power, of smooth maps is computed pointwise.
* `ContMDiffMap.coe_smul'`: the coercion of a scalar-valued smooth map multiplying a vector-valued
  one is the pointwise scalar product of their coercions.
* `ContMDiffMap.restrictMonoidHom_apply` and `ContMDiffMap.restrictAddMonoidHom_apply`: pointwise
  evaluation of restriction of smooth maps between open subsets.
* `ContMDiffMap.algebraMap_apply`: the scalars of the algebra of `C^n` functions are the constant
  functions.
* `ContMDiffMap.iteratedFDeriv_sub_apply`: the iterated derivatives of order at most `n` of a
  difference of `C^n` maps are the differences of their iterated derivatives.
* `ContMDiffMap.compRightAlgHom`: precomposition with a smooth map `φ : N → M`, as an algebra
  homomorphism `C^n⟮I, M; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] C^n⟮J, N; 𝓘(𝕜, A), A⟯`.
* `ContMDiffMap.evalAlgHom`: evaluation at a point, as an algebra homomorphism
  `C^n⟮I, M; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] A`.
* `ContMDiffMap.evalUnitsHom`: evaluation at a point of the units of `C^n⟮I, M; 𝓘(𝕜, A), A⟯`,
  as a group homomorphism to `Aˣ`.
* `ContMDiffMap.eq_zero_of_forall_mem_ker_evalAlgHom_smul_top`: the points of `M` separate the
  scalar `C^n` functions.
* `ContMDiffMap.instIsReduced`, `ContMDiffMap.instHasUniqueDiv`: the `C^n` maps into a reduced
  monoid with zero are reduced, and those into an additive monoid with unique division by
  positive integers inherit this property.
* `Diffeomorph.compRightAlgEquiv`: precomposition with a diffeomorphism, as an algebra
  isomorphism.
* `TauCeti.realNormedAlgebraContMDiffRing`: a normed field which is a normed algebra over `ℝ`,
  such as `ℂ`, is a smooth ring over `ℝ`.
* `TauCeti.sub_algebraMap_eq_sum_mul_sub_algebraMap`: the bundled form of a pointwise
  factorization of `g - g x` in the algebra of smooth functions.
-/

public section

open scoped ContDiff Manifold

namespace ContMDiffMap

/-- The coercion of a finite sum of smooth maps into a commutative additive Lie group is the
pointwise sum. -/
@[simp]
theorem coe_sum {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
    {G : Type*} [AddCommMonoid G] [TopologicalSpace G] [ChartedSpace H' G] [ContMDiffAdd I' n G]
    {ι : Type*} (s : Finset ι) (f : ι → C^n⟮I, N; I', G⟯) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) :=
  map_sum coeFnAddMonoidHom f s

/-- The coercion of a finite product of smooth maps into a commutative Lie group is the pointwise
product. -/
@[simp]
theorem coe_prod {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
    {G : Type*} [CommMonoid G] [TopologicalSpace G] [ChartedSpace H' G] [ContMDiffMul I' n G]
    {ι : Type*} (s : Finset ι) (f : ι → C^n⟮I, N; I', G⟯) :
    ⇑(∏ i ∈ s, f i) = ∏ i ∈ s, ⇑(f i) :=
  map_prod coeFnMonoidHom f s

/-- The coercion of an integer power of a smooth map into a Lie group is the pointwise power. -/
@[simp]
theorem coe_zpow {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H' G] [LieGroup I' n G]
    (f : C^n⟮I, N; I', G⟯) (k : ℤ) :
    ⇑(f ^ k) = ⇑f ^ k :=
  map_zpow coeFnMonoidHom f k

/-- Coercion to a function for a scalar-valued `C^n` map multiplying a vector-valued one (as
opposed to `ContMDiffMap.coe_smul`, which is multiplication by a constant scalar). -/
@[simp]
theorem coe_smul' {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {n : ℕ∞ω}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (f : C^n⟮I, N; 𝕜⟯) (g : C^n⟮I, N; 𝓘(𝕜, V), V⟯) :
    ⇑(f • g) = ⇑f • ⇑g :=
  rfl

/-- Pointwise evaluation of `ContMDiffMap.restrictMonoidHom`: restricting a `C^n` map from `V` to
`U ≤ V` evaluates it via `Set.inclusion h`. -/
@[to_additive (attr := simp) /-- Pointwise evaluation of `ContMDiffMap.restrictAddMonoidHom`:
restricting a `C^n` map from `V` to `U ≤ V` evaluates it via `Set.inclusion h`. -/]
theorem restrictMonoidHom_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
    {G : Type*} [Monoid G] [TopologicalSpace G] [ChartedSpace H' G] [ContMDiffMul I' n G]
    {U V : TopologicalSpace.Opens N} (h : U ≤ V) (f : C^n⟮I, V; I', G⟯) (x : U) :
    restrictMonoidHom I I' G h f x = f (Set.inclusion h x) :=
  rfl

/-- The image of a scalar `c` in the algebra of `C^n` functions is the constant function with
value `algebraMap 𝕜 A c`. -/
@[simp]
theorem algebraMap_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {n : ℕ∞ω}
    {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [ContMDiffRing 𝓘(𝕜, A) n A] (c : 𝕜) (x : N) :
    algebraMap 𝕜 C^n⟮I, N; 𝓘(𝕜, A), A⟯ c x = algebraMap 𝕜 A c :=
  (rfl)

/-- The iterated derivatives of order at most `n` of a difference of `C^n` maps between normed
spaces are the differences of their iterated derivatives. -/
theorem iteratedFDeriv_sub_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}
    (u v : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯) {i : ℕ} (hi : i ≤ n) (z : E) :
    iteratedFDeriv 𝕜 i ⇑(u - v) z = iteratedFDeriv 𝕜 i u z - iteratedFDeriv 𝕜 i v z := by
  rw [coe_sub, _root_.iteratedFDeriv_sub_apply (u.contMDiff.contDiff.contDiffAt.of_le hi)
    (v.contMDiff.contDiff.contDiffAt.of_le hi)]

section AlgHom

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] {n : ℕ∞ω}
  (A : Type*) [NormedRing A] [NormedAlgebra 𝕜 A] [ContMDiffRing 𝓘(𝕜, A) n A]

section RingHom

variable {R S : Type*} [Semiring R] [Semiring S] [TopologicalSpace S] [ChartedSpace H' S]
  [ContMDiffRing J n S] (f : M → R →+* S) (hf : ∀ a, ContMDiff I J n fun x ↦ f x a)

/-- A family of ring homomorphisms whose values vary differentiably in the parameter gives a
ring homomorphism into the semiring of differentiable functions. -/
def ringHomOfFamily : R →+* C^n⟮I, M; J, S⟯ where
  toFun a := ⟨fun x ↦ f x a, hf a⟩
  map_zero' := ContMDiffMap.ext fun x ↦ map_zero (f x)
  map_one' := ContMDiffMap.ext fun x ↦ map_one (f x)
  map_add' a b := ContMDiffMap.ext fun x ↦ map_add (f x) a b
  map_mul' a b := ContMDiffMap.ext fun x ↦ map_mul (f x) a b

@[simp]
theorem ringHomOfFamily_apply (a : R) (x : M) : ringHomOfFamily f hf a x = f x a :=
  (rfl)

end RingHom

variable (𝕜) in
/-- Precomposition with a `C^n` map `φ : N → M`, as an algebra homomorphism from the `C^n`
functions on `M` to the `C^n` functions on `N`: the pullback `f ↦ f ∘ φ` of functions along `φ`.
This is the smooth analogue of `ContinuousMap.compRightAlgHom`. -/
def compRightAlgHom (φ : C^n⟮J, N; I, M⟯) :
    C^n⟮I, M; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] C^n⟮J, N; 𝓘(𝕜, A), A⟯ where
  toFun f := f.comp φ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem compRightAlgHom_apply (φ : C^n⟮J, N; I, M⟯) (f : C^n⟮I, M; 𝓘(𝕜, A), A⟯) :
    compRightAlgHom 𝕜 A φ f = f.comp φ :=
  (rfl)

@[simp]
theorem compRightAlgHom_id :
    compRightAlgHom 𝕜 A (ContMDiffMap.id : C^n⟮I, M; I, M⟯) = AlgHom.id 𝕜 _ :=
  (rfl)

theorem compRightAlgHom_comp (φ : C^n⟮J, N; I, M⟯) (ψ : C^n⟮K, P; J, N⟯) :
    compRightAlgHom 𝕜 A (φ.comp ψ) = (compRightAlgHom 𝕜 A ψ).comp (compRightAlgHom 𝕜 A φ) :=
  (rfl)

variable {A} in
/-- Evaluation at a point `x : M`, as an algebra homomorphism from the `C^n` functions on `M`
to their values. This is the algebra version of `ContMDiffMap.evalRingHom`. -/
def evalAlgHom (x : M) : C^n⟮I, M; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] A where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
theorem evalAlgHom_apply (x : M) (f : C^n⟮I, M; 𝓘(𝕜, A), A⟯) : evalAlgHom x f = f x :=
  (rfl)

variable {A} in
/-- Evaluation at a point `x : M` of the units of the `C^n` functions, as a group homomorphism to
the units of their values: the value at `x` of an invertible function is invertible, with inverse
the value at `x` of the inverse function. -/
def evalUnitsHom (x : M) : (C^n⟮I, M; 𝓘(𝕜, A), A⟯)ˣ →* Aˣ :=
  Units.map (evalAlgHom x : C^n⟮I, M; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] A).toMonoidHom

variable {A} in
/-- The value of `evalUnitsHom x g` is the value of `g` at `x`. -/
@[simp]
theorem coe_evalUnitsHom_apply (x : M) (g : (C^n⟮I, M; 𝓘(𝕜, A), A⟯)ˣ) :
    (evalUnitsHom x g : A) = (g : C^n⟮I, M; 𝓘(𝕜, A), A⟯) x :=
  (rfl)

variable {A} in
/-- The value at `x` of the inverse of an invertible `C^n` function is a left inverse of the value
of the function: `g⁻¹ x * g x = 1`. -/
@[simp]
theorem coe_inv_mul_coe_apply (x : M) (g : (C^n⟮I, M; 𝓘(𝕜, A), A⟯)ˣ) :
    ((g⁻¹ : (C^n⟮I, M; 𝓘(𝕜, A), A⟯)ˣ) : C^n⟮I, M; 𝓘(𝕜, A), A⟯) x *
      (g : C^n⟮I, M; 𝓘(𝕜, A), A⟯) x = 1 := by
  rw [← coe_evalUnitsHom_apply, ← coe_evalUnitsHom_apply, map_inv, Units.inv_mul]

variable {A} in
/-- The value at `x` of the inverse of an invertible `C^n` function is a right inverse of the value
of the function: `g x * g⁻¹ x = 1`. -/
@[simp]
theorem coe_mul_coe_inv_apply (x : M) (g : (C^n⟮I, M; 𝓘(𝕜, A), A⟯)ˣ) :
    (g : C^n⟮I, M; 𝓘(𝕜, A), A⟯) x *
      ((g⁻¹ : (C^n⟮I, M; 𝓘(𝕜, A), A⟯)ˣ) : C^n⟮I, M; 𝓘(𝕜, A), A⟯) x = 1 := by
  rw [← coe_evalUnitsHom_apply, ← coe_evalUnitsHom_apply, map_inv, Units.mul_inv]

end AlgHom

/-- The points of `M` separate the scalar `C^n` functions: a function lying in
`ker (ev x) • C^n(M, 𝕜)` for every point `x` is zero. -/
theorem eq_zero_of_forall_mem_ker_evalAlgHom_smul_top {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} (f : C^n⟮I, M; 𝕜⟯)
    (hf : ∀ x, f ∈ RingHom.ker
      ((evalAlgHom x : C^n⟮I, M; 𝕜⟯ →ₐ[𝕜] 𝕜) : C^n⟮I, M; 𝕜⟯ →+* 𝕜) •
      (⊤ : Submodule C^n⟮I, M; 𝕜⟯ C^n⟮I, M; 𝕜⟯)) :
    f = 0 := by
  ext x
  have := hf x
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at this
  simpa using this

/-- The `C^n` maps with values in a reduced monoid with zero form a reduced monoid with zero: a
nilpotent map is pointwise nilpotent. -/
instance instIsReduced {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
    {R : Type*} [MonoidWithZero R] [TopologicalSpace R] [ChartedSpace H' R] [ContMDiffMul I' n R]
    [IsReduced R] : IsReduced C^n⟮I, M; I', R⟯ where
  eq_zero f := fun ⟨k, hk⟩ ↦ ext fun x ↦ IsNilpotent.eq_zero ⟨k, by simpa using congr($hk x)⟩

/-- If division by positive integers is unique in the target, it is unique for `C^n` maps, since an
equation `k • f = k • g` holds pointwise. -/
instance instHasUniqueDiv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
    {G : Type*} [AddMonoid G] [TopologicalSpace G] [ChartedSpace H' G] [ContMDiffAdd I' n G]
    [HasUniqueDiv G] : HasUniqueDiv C^n⟮I, M; I', G⟯ where
  nsmul_right_injective k hk f g h :=
    ext fun x ↦ nsmul_right_injective hk (by simpa using congr($h x))

section NhdsOneSubgroup

open Filter Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H' G] {n : ℕ∞ω} [LieGroup I' n G]

/-- The `C^n` maps into a Lie group `G` which are equal to `1` on a neighbourhood of `s`. -/
@[to_additive /-- The `C^n` maps into an additive Lie group `G` which vanish on a neighbourhood
of `s`. -/]
def nhdsOneSubgroup (s : Set M) : Subgroup C^n⟮I, M; I', G⟯ where
  carrier := {f | ∀ᶠ x in 𝓝ˢ s, f x = 1}
  one_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Eventually.of_forall fun _ ↦ rfl
  mul_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    filter_upwards [hf, hg] with x hfx hgx
    simp [hfx, hgx]
  inv_mem' {f} hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    filter_upwards [hf] with x hfx
    simp [hfx]

/-- A map lies in `nhdsOneSubgroup s` when it is equal to `1` on a neighbourhood of `s`. -/
@[to_additive (attr := simp)
  /-- A map lies in `nhdsZeroAddSubgroup s` when it vanishes on a neighbourhood of `s`. -/]
theorem mem_nhdsOneSubgroup_iff {s : Set M} {f : C^n⟮I, M; I', G⟯} :
    f ∈ nhdsOneSubgroup s ↔ ∀ᶠ x in 𝓝ˢ s, f x = 1 := by
  simp only [nhdsOneSubgroup]
  rfl

/-- A map in `nhdsOneSubgroup s` is equal to `1` at every point of `s`. -/
@[to_additive /-- A map in `nhdsZeroAddSubgroup s` vanishes at every point of `s`. -/]
theorem apply_eq_one_of_mem_nhdsOneSubgroup {s : Set M} {f : C^n⟮I, M; I', G⟯}
    (hf : f ∈ nhdsOneSubgroup s) {x : M} (hx : x ∈ s) : f x = 1 :=
  (mem_nhdsOneSubgroup_iff.1 hf).self_of_nhdsSet x hx

/-- Being equal to `1` near a larger set gives a smaller subgroup. -/
@[to_additive /-- Vanishing near a larger set gives a smaller subgroup. -/]
theorem nhdsOneSubgroup_antitone {s t : Set M} (hst : s ⊆ t) :
    nhdsOneSubgroup (I := I) (I' := I') (G := G) (n := n) t ≤ nhdsOneSubgroup s :=
  fun _ hf ↦ mem_nhdsOneSubgroup_iff.2
    ((mem_nhdsOneSubgroup_iff.1 hf).filter_mono (nhdsSet_mono hst))

/-- Every map is equal to `1` near the empty set. -/
@[to_additive (attr := simp) /-- Every map vanishes near the empty set. -/]
theorem nhdsOneSubgroup_empty :
    nhdsOneSubgroup (I := I) (I' := I') (G := G) (n := n) (∅ : Set M) = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ by simp

/-- Only the constant map `1` is equal to `1` near the whole manifold. -/
@[to_additive (attr := simp) /-- Only the zero map vanishes near the whole manifold. -/]
theorem nhdsOneSubgroup_univ :
    nhdsOneSubgroup (I := I) (I' := I') (G := G) (n := n) (Set.univ : Set M) = ⊥ :=
  eq_bot_iff.2 fun _ hf ↦ Subgroup.mem_bot.2 <| ext fun x ↦
    apply_eq_one_of_mem_nhdsOneSubgroup hf (Set.mem_univ x)

/-- Being equal to `1` near `s ∪ t` means being equal to `1` near `s` and near `t`. -/
@[to_additive /-- Vanishing near `s ∪ t` means vanishing near `s` and near `t`. -/]
theorem nhdsOneSubgroup_union (s t : Set M) :
    nhdsOneSubgroup (I := I) (I' := I') (G := G) (n := n) (s ∪ t) =
      nhdsOneSubgroup s ⊓ nhdsOneSubgroup t := by
  ext f
  simp [Subgroup.mem_inf, nhdsSet_union, eventually_sup]

end NhdsOneSubgroup

end ContMDiffMap

namespace Diffeomorph

open ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}
  (A : Type*) [NormedRing A] [NormedAlgebra 𝕜 A] [ContMDiffRing 𝓘(𝕜, A) n A]

variable (𝕜) in
/-- Precomposition with a `C^n` diffeomorphism `φ : N → M`, as an algebra isomorphism from the
`C^n` functions on `M` to the `C^n` functions on `N`, with inverse the precomposition with
`φ⁻¹`. -/
def compRightAlgEquiv (φ : N ≃ₘ^n⟮J, I⟯ M) : C^n⟮I, M; 𝓘(𝕜, A), A⟯ ≃ₐ[𝕜] C^n⟮J, N; 𝓘(𝕜, A), A⟯ :=
  AlgEquiv.ofAlgHom (compRightAlgHom 𝕜 A φ.toContMDiffMap)
    (compRightAlgHom 𝕜 A φ.symm.toContMDiffMap)
    (AlgHom.ext fun f ↦ ContMDiffMap.ext fun x ↦ congrArg f (φ.symm_apply_apply x))
    (AlgHom.ext fun f ↦ ContMDiffMap.ext fun x ↦ congrArg f (φ.apply_symm_apply x))

theorem coe_compRightAlgEquiv_apply (φ : N ≃ₘ^n⟮J, I⟯ M) (f : C^n⟮I, M; 𝓘(𝕜, A), A⟯) :
    ⇑(compRightAlgEquiv 𝕜 A φ f) = f ∘ φ :=
  (rfl)

@[simp]
theorem compRightAlgEquiv_apply (φ : N ≃ₘ^n⟮J, I⟯ M) (f : C^n⟮I, M; 𝓘(𝕜, A), A⟯) (x : N) :
    compRightAlgEquiv 𝕜 A φ f x = f (φ x) :=
  (rfl)

@[simp]
theorem compRightAlgEquiv_symm_apply (φ : N ≃ₘ^n⟮J, I⟯ M) (f : C^n⟮J, N; 𝓘(𝕜, A), A⟯) (x : M) :
    (compRightAlgEquiv 𝕜 A φ).symm f x = f (φ.symm x) :=
  (rfl)

end Diffeomorph

namespace TauCeti

/-- Multiplication and addition in a normed field which is a normed algebra over the real numbers,
such as `ℂ`, are smooth over the real numbers. -/
instance (priority := 100) realNormedAlgebraContMDiffRing {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {n : ℕ∞ω} : ContMDiffRing 𝓘(ℝ, 𝕜) n 𝕜 where
  toContMDiffAdd := instContMDiffAddSelf
  contMDiff_mul := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contDiff_mul.contMDiff

/-- **Hadamard's identity in the algebra of smooth functions.** A pointwise factorization of
`g - g x` through the functions `c i`, with coefficients `a i`, is an identity between the bundled
smooth maps themselves, the constants appearing as the images of `algebraMap`.

This is the pointwise-to-bundled transport: the hypothesis speaks of values, the conclusion of
elements of `C^n⟮I, M; 𝕜⟯`, and the two are related by evaluation being a ring homomorphism. -/
theorem sub_algebraMap_eq_sum_mul_sub_algebraMap {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
    {ι : Type*} [Fintype ι] (x : M) (g : C^n⟮I, M; 𝕜⟯) (a c : ι → C^n⟮I, M; 𝕜⟯)
    (h : ∀ y, g y - g x = ∑ i, a i y * (c i y - c i x)) :
    g - algebraMap 𝕜 C^n⟮I, M; 𝕜⟯ (g x) =
      ∑ i, a i * (c i - algebraMap 𝕜 C^n⟮I, M; 𝕜⟯ (c i x)) := by
  ext y
  calc
    (g - algebraMap 𝕜 C^n⟮I, M; 𝕜⟯ (g x)) y = g y - g x := rfl
    _ = ∑ i, a i y * (c i y - c i x) := h y
    _ = _ := by simp [Algebra.algebraMap_eq_smul_one]

end TauCeti

namespace Module.Basis

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] {ι : Type*}
  (b : Module.Basis ι 𝕜 E)

/-- The `i`-th coordinate function of a basis `b` of a finite-dimensional space, as a smooth
function. -/
noncomputable def smoothCoord (i : ι) : C^∞⟮𝓘(𝕜, E), E; 𝕜⟯ :=
  ⟨b.coord i, (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.contMDiff⟩

@[simp]
theorem smoothCoord_apply (i : ι) (x : E) : b.smoothCoord i x = b.coord i x :=
  (rfl)

end Module.Basis
