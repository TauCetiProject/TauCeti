/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Elementary.Basic
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Module

/-!
# The split maximal torus of a Kostant elementary group

Let `U_ℤ = kostantForm e h` act on a rational representation `V` through `ρ` and preserve an
additive subgroup `M ≤ V`. A **weight basis** of `M` is an integral basis `b : Basis η ℤ M` each of
whose vectors is a joint eigenvector of the designated Cartan operators `ρ(hⱼ)`, with integer
eigenvalues recorded by `wt : η → κ → ℤ`. Over any commutative ring `A` of points, the split torus
`𝔾ₘ^κ` then acts diagonally on `A ⊗[ℤ] M`: a point `s : κ → Aˣ` scales the basis vector `b x` by
the value `∏ⱼ sⱼ ^ wt x j` of the character `wt x`.

This is the split maximal torus of the pinning. What makes it a *pinned* torus rather than an
arbitrary diagonal group is its interaction with the root subgroups. If the designated root vector
`eᵢ` has weight `α`, meaning `⁅hⱼ, eᵢ⁆ = αⱼ eᵢ` for every `j`, then

```text
t(s) xᵢ(u) t(s)⁻¹ = xᵢ(α(s) u),
```

with `α(s) = ∏ⱼ sⱼ ^ αⱼ` the value at `s` of the same character. So the torus normalizes each root
subgroup, acting on its parameter by the root, and consequently normalizes the whole elementary
group `E(A) = ⟨xᵢ(u)⟩`. Nothing here divides by a factorial, so the equations hold over a value
ring of any characteristic.

The same equation has an infinitesimal form. The designated root vector `eᵢ` restricts to the
integral operator `kostantRootOperator` on `M`, the pinning's `X_α`; it raises weights by `α`,
so a torus point conjugates it to `α(s) X_α`. This is
`kostantTorusPoints_conj_kostantRootOperator`, the other half of what pins the root subgroups
against the torus.

The analogous statement for the worked `GLₙ` example is
`TauCeti.GeneralLinear.diagonalTorusPoints_mul_rootSubgroupPoints_mul_inv`; here the diagonal group
is cut down to rank `κ` by the weight function, and the character by which it acts on a root
subgroup is the root rather than a difference `εᵢ - εⱼ` of coordinates.

## Main declarations

* `TauCeti.UniversalEnvelopingAlgebra.IsCartanWeightVector`: a joint eigenvector of the designated
  Cartan operators with prescribed integer eigenvalues.
* `TauCeti.UniversalEnvelopingAlgebra.kostantCartanOperator`: a designated Cartan vector as an
  integral operator on a Kostant-stable subgroup.
* `TauCeti.UniversalEnvelopingAlgebra.kostantRootOperator`: a designated root vector as an
  integral operator on a Kostant-stable subgroup — the pinning's `X_α`.
* `TauCeti.UniversalEnvelopingAlgebra.kostantTorusPoints`: the split torus of rank `κ` on the
  points of a Kostant-stable lattice presented in a weight basis.
* `TauCeti.UniversalEnvelopingAlgebra.kostantCoordinateCocharacter`: the cocharacter supported at
  one coordinate of the split torus.
* `TauCeti.UniversalEnvelopingAlgebra.kostantTorusSubgroup`: the image of that torus in the general
  linear group of the base-changed lattice.
* `TauCeti.UniversalEnvelopingAlgebra.kostantTorusMatrix`: the same action in matrix coordinates.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.IsCartanWeightVector.integralDividedPower`: a divided power
  of a root vector of weight `α` raises the weight of a weight vector by a multiple of `α`.
* `TauCeti.UniversalEnvelopingAlgebra.weight_eq_add_of_repr_integralDividedPower_ne_zero`: the
  matrix entries of a divided power of a root vector in a weight basis shift weights by a multiple
  of the root.
* `TauCeti.UniversalEnvelopingAlgebra.IsCartanWeightVector.map`: a morphism of Lie modules
  preserves weight vectors and their weights.
* `TauCeti.UniversalEnvelopingAlgebra.kostantTorusPoints_tmul_of_isCartanWeightVector`: a torus
  point acts on a weight vector by the value of its character.
* `TauCeti.UniversalEnvelopingAlgebra.kostantCoordinateCocharacter_tmul_basis`: the coordinate
  cocharacter scales a weight vector by the corresponding coordinate of its weight.
* `TauCeti.UniversalEnvelopingAlgebra.kostantTorusPoints_mul_inv_weylReflectTorusPoint`: a torus
  point divided by its Weyl reflection is a value of the cocharacter supported at the reflecting
  index.
* `TauCeti.UniversalEnvelopingAlgebra.kostantTorusPoints_injective`: weights generating the whole
  character lattice make the torus a monomorphism on points.
* `TauCeti.UniversalEnvelopingAlgebra.basisMatrix_kostantTorusPoints_mem_upperTriangular`: a
  torus point is diagonal, hence upper triangular, in every ordering of a weight basis.
* `TauCeti.UniversalEnvelopingAlgebra.map_kostantTorusPoints`: naturality in the value ring.
* `TauCeti.UniversalEnvelopingAlgebra.mapScalarExtensionAutomorphisms_kostantTorusPoints`:
  scalar extension of a torus point is the torus point with mapped parameter.
* `TauCeti.UniversalEnvelopingAlgebra.mapScalarExtensionAutomorphisms_kostantCoordinateCocharacter`:
  the same for a coroot value.
* `TauCeti.UniversalEnvelopingAlgebra.kostantTorusPoints_conj_kostantRootSubgroupParam`: the
  pinning equation `t(s) xᵢ(u) t(s)⁻¹ = xᵢ(α(s) u)`.
* `TauCeti.UniversalEnvelopingAlgebra.torusCharacter_eq_one_of_commute_kostantRootSubgroupParam`:
  a torus point commuting with a faithful root subgroup is killed by its root.
* `TauCeti.UniversalEnvelopingAlgebra.isCartanWeightVector_coe_kostantRootOperator`: the root
  operator raises weights by the root `α`.
* `TauCeti.UniversalEnvelopingAlgebra.kostantTorusPoints_mul_baseChange_kostantRootOperator`: the
  torus intertwines the root operator up to the value of the root, and
  `TauCeti.UniversalEnvelopingAlgebra.kostantTorusPoints_conj_kostantRootOperator` is its
  conjugated form `t(s) X_α t(s)⁻¹ = α(s) X_α`.
* `TauCeti.UniversalEnvelopingAlgebra.map_kostantElementarySubgroup_conj_kostantTorusPoints`: the
  torus normalizes the elementary group.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §§4.4 and 7.1.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§26--27.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

open TensorProduct WithConv

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v w

-- Match tensor products to the `ℤ`-algebra instance stored by `CommAlgCat` objects.
attribute [local instance high] Algebra.toModule

-- Mathlib does not register the Lie ring of an associative ring as a global instance; the
-- commutator of two elements of the enveloping algebra is written with it below.
attribute [local instance 100] LieRing.ofAssociativeRing

section Representation

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L]
variable {ι : Type*} {κ : Type*}
variable {V : Type v} [AddCommGroup V] [Module ℚ V]

variable (e : ι → L) (h : κ → L)
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V)
variable (M : AddSubgroup V)
variable (hM : ∀ u ∈ kostantForm e h, ∀ v ∈ M, ρ u v ∈ M)

/-! ## Weight vectors -/

/-- A vector of `V` is a **weight vector of weight `μ`** when it is a joint eigenvector of the
designated Cartan operators `ρ(hⱼ)` with the integer eigenvalues `μ j`. -/
def IsCartanWeightVector (h : κ → L)
    (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V) (μ : κ → ℤ) (m : V) : Prop :=
  ∀ j, ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h j)) m = (μ j : ℚ) • m

/-- The pointwise characterization of a Cartan weight vector. -/
theorem isCartanWeightVector_iff {μ : κ → ℤ} {m : V} :
    IsCartanWeightVector h ρ μ m ↔
      ∀ j, ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h j)) m = (μ j : ℚ) • m :=
  Iff.rfl

/-- Being a weight vector is joint membership in the eigenspaces of the Cartan operators. -/
theorem isCartanWeightVector_iff_mem_eigenspace {μ : κ → ℤ} {m : V} :
    IsCartanWeightVector h ρ μ m ↔
      ∀ j, m ∈ Module.End.eigenspace (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h j)))
        ((μ j : ℚ)) := by
  simp [IsCartanWeightVector]

namespace IsCartanWeightVector

variable {h ρ}

/-- Zero is a weight vector of every weight. -/
theorem zero (μ : κ → ℤ) : IsCartanWeightVector h ρ μ (0 : V) := fun j => by simp

/-- The sum of two weight vectors of the same weight has that weight. -/
theorem add {μ : κ → ℤ} {m n : V} (hm : IsCartanWeightVector h ρ μ m)
    (hn : IsCartanWeightVector h ρ μ n) : IsCartanWeightVector h ρ μ (m + n) := fun j => by
  rw [map_add, hm j, hn j, smul_add]

/-- The negation of a weight vector has the same weight. -/
theorem neg {μ : κ → ℤ} {m : V} (hm : IsCartanWeightVector h ρ μ m) :
    IsCartanWeightVector h ρ μ (-m) := fun j => by
  rw [map_neg, hm j, smul_neg]

/-- The difference of two weight vectors of the same weight has that weight. -/
theorem sub {μ : κ → ℤ} {m n : V} (hm : IsCartanWeightVector h ρ μ m)
    (hn : IsCartanWeightVector h ρ μ n) : IsCartanWeightVector h ρ μ (m - n) := by
  rw [sub_eq_add_neg]
  exact hm.add hn.neg

/-- A rational multiple of a weight vector is a weight vector of the same weight. -/
theorem smul {μ : κ → ℤ} {m : V} (hm : IsCartanWeightVector h ρ μ m) (c : ℚ) :
    IsCartanWeightVector h ρ μ (c • m) := fun j => by
  rw [map_smul, hm j, smul_comm]

/-- If the root vector `eᵢ` has weight `α`, then applying its action `n` times to a weight vector
of weight `μ` produces a weight vector of weight `μ + n α`. -/
theorem pow_rootVector {i : ι} {α μ : κ → ℤ} {m : V}
    (hα : ∀ j, ⁅h j, e i⁆ = (α j : ℚ) • e i) (hm : IsCartanWeightVector h ρ μ m) (n : ℕ) :
    IsCartanWeightVector h ρ (μ + n • α)
      ((ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) ^ n) m) := by
  -- The image of `eᵢ` is an eigenvector of weight `α` for the adjoint action of the Cartan family.
  have hbr : ∀ j, ⁅ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h j)),
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))⁆ =
      (α j : ℚ) • ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) := fun j =>
    lie_map_ι_eq_smul ρ (hα j)
  induction n with
  | zero => simpa using hm
  | succ n ih =>
      intro j
      have hpow : (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) ^ (n + 1)) m =
          ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))
            ((ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) ^ n) m) := by
        rw [pow_succ', mul_apply_eq_comp]
      have hbrj := hbr j
      rw [LieRing.of_associative_ring_bracket] at hbrj
      have happ := congrArg (fun f : Module.End ℚ V =>
        f ((ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) ^ n) m)) hbrj
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at happ
      rw [ih j, map_smul, sub_eq_iff_eq_add, ← add_smul] at happ
      have hstep : (μ + (n + 1) • α) j = α j + (μ + n • α) j := by
        simp only [Pi.add_apply, Pi.smul_apply, succ_nsmul]
        abel
      rw [hpow, happ, hstep]
      push_cast
      module

/-- If the root vector `eᵢ` has weight `α`, its `n`-th divided power raises the weight of a weight
vector by `n α`. This is the statement that makes the torus act on a root subgroup through the
root. -/
theorem integralDividedPower {i : ι} {α μ : κ → ℤ} {m : V}
    (hα : ∀ j, ⁅h j, e i⁆ = (α j : ℚ) • e i) (hm : IsCartanWeightVector h ρ μ m) (n : ℕ) :
    IsCartanWeightVector h ρ (μ + n • α)
      (Associative.dividedPower n (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))) • m) := by
  rw [Associative.dividedPower_def, smul_assoc]
  exact (pow_rootVector e hα hm n).smul _

/-- **A morphism of Lie modules preserves weight vectors**: it carries a joint eigenvector of the
designated Cartan vectors to one of the same integral weight. -/
theorem map {M N : Type*} [AddCommGroup M] [Module ℚ M] [LieRingModule L M]
    [LieModule ℚ L M] [AddCommGroup N] [Module ℚ N] [LieRingModule L N] [LieModule ℚ L N]
    {μ : κ → ℤ} {m : M} (hm : IsCartanWeightVector h (representation ℚ L M) μ m)
    (f : M →ₗ⁅ℚ,L⁆ N) : IsCartanWeightVector h (representation ℚ L N) μ (f m) :=
  (isCartanWeightVector_iff _ _).2 fun j => by
    rw [← map_representation, (isCartanWeightVector_iff _ _).1 hm j, map_smul]

end IsCartanWeightVector

/-! ## Cartan operators on a stable subgroup -/

variable {η : Type*} (b : Module.Basis η ℤ M) (wt : η → κ → ℤ)

/-- A designated Cartan vector acting on a Kostant-stable additive subgroup, as an integral
operator. It is the restriction of `ρ(hⱼ)`, which preserves `M` because `hⱼ` lies in the Kostant
form. -/
noncomputable def kostantCartanOperator (j : κ) : Module.End ℤ M where
  toFun v := ⟨ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h j)) (v : V),
    hM _ (cartanVector_mem_kostantForm e h j) v v.property⟩
  map_add' v w := Subtype.ext (map_add _ (v : V) (w : V))
  map_smul' z v := Subtype.ext (map_zsmul _ z (v : V))

/-- The integral Cartan operator acts by the ambient representation. -/
@[simp] theorem coe_kostantCartanOperator_apply (j : κ) (v : M) :
    ((kostantCartanOperator e h ρ M hM j v : M) : V) =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h j)) (v : V) := (rfl)

/-- On a weight vector the integral Cartan operator is multiplication by the integer weight. -/
theorem kostantCartanOperator_apply_of_isCartanWeightVector {μ : κ → ℤ} {v : M}
    (hv : IsCartanWeightVector h ρ μ (v : V)) (j : κ) :
    kostantCartanOperator e h ρ M hM j v = μ j • v :=
  Subtype.ext (by rw [coe_kostantCartanOperator_apply, hv j, AddSubgroup.coe_zsmul,
    Int.cast_smul_eq_zsmul])

/-- In a weight basis, the integral Cartan operator is diagonal: it multiplies the `y`-th
coordinate by `wt y j`. -/
theorem repr_kostantCartanOperator
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V)) (j : κ) (m : M) (y : η) :
    b.repr (kostantCartanOperator e h ρ M hM j m) y = wt y j * b.repr m y :=
  b.repr_apply_eq_mul_of_apply_eq_smul b
    (fun x => kostantCartanOperator_apply_of_isCartanWeightVector e h ρ M hM (hwt x) j) m y

/-- A weight basis separates weights: a weight vector of weight `μ` has vanishing coordinates at
every basis vector of a different weight. No Kostant-stability assumption is needed. -/
theorem repr_eq_zero_of_isCartanWeightVector
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V))
    {μ : κ → ℤ} {m : M} (hm : IsCartanWeightVector h ρ μ (m : V)) {y : η} (hy : wt y ≠ μ) :
    b.repr m y = 0 := by
  -- The weight basis itself restricts the Cartan operators to the lattice.
  let f (j : κ) : Module.End ℤ M := b.constr ℤ fun x => wt x j • b x
  have hf (j : κ) (v : M) : ((f j v : M) : V) =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h j)) (v : V) := by
    have heq : M.subtype.toIntLinearMap.comp (f j) =
        ((ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (h j))).restrictScalars ℤ).comp
          M.subtype.toIntLinearMap := by
      apply b.ext
      intro x
      simp only [LinearMap.comp_apply, f, Module.Basis.constr_basis,
        AddMonoidHom.coe_toIntLinearMap, AddSubgroup.subtype_apply, AddSubgroup.coe_zsmul,
        LinearMap.restrictScalars_apply, (isCartanWeightVector_iff h ρ).1 (hwt x) j,
        Int.cast_smul_eq_zsmul]
    exact LinearMap.congr_fun heq v
  exact b.repr_eq_zero_of_weight_ne (f := f)
    (fun x j => b.constr_basis ℤ _ x)
    (fun j => Subtype.ext (by rw [hf, (isCartanWeightVector_iff h ρ).1 hm j,
      AddSubgroup.coe_zsmul, Int.cast_smul_eq_zsmul])) hy

/-- **A divided power of a root vector shifts weights by multiples of the root.** If `eᵢ` has weight
`α`, a nonzero matrix entry of its `n`-th divided power in a weight basis joins a weight `μ` to
`μ + n α`. The lattice only has to be stable under this divided power. -/
theorem weight_eq_add_of_repr_integralDividedPower_ne_zero
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V))
    {i : ι} {α : κ → ℤ} (hα : ∀ j, ⁅h j, e i⁆ = (α j : ℚ) • e i) (n : ℕ)
    (hn : ∀ v ∈ M, Associative.dividedPower n
      (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))) • v ∈ M) {x y : η}
    (hxy : b.repr (integralDividedPower (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))) M n hn
      (b x)) y ≠ 0) :
    wt y = wt x + n • α := by
  refine not_ne_iff.mp (mt (repr_eq_zero_of_isCartanWeightVector h ρ M b wt hwt ?_) hxy)
  rw [coe_integralDividedPower_apply]
  exact IsCartanWeightVector.integralDividedPower e hα (hwt x) n

/-! ## Root operators on a stable subgroup -/

section RootOperator

variable (i : ι)

/-- The designated root vector `eᵢ` acting on a Kostant-stable additive subgroup, as an integral
operator.

It is the first restricted divided power of `ρ(eᵢ)`, so it is the linear coefficient of the
divided-power exponential defining the root subgroup, and it is the root vector `X_α` of the
pinning. -/
noncomputable def kostantRootOperator : Module.End ℤ M :=
  integralDividedPower (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))) M 1
    (fun _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM i 1 hv)

/-- The integral root operator acts by the ambient representation of the root vector. -/
@[simp] theorem coe_kostantRootOperator_apply (v : M) :
    ((kostantRootOperator e h ρ M hM i v : M) : V) =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) (v : V) := by
  rw [kostantRootOperator, coe_integralDividedPower_one_apply, Module.End.smul_def]

/-- Powers of the integral root operator act by powers of the ambient representation of the root
vector. -/
@[simp] theorem coe_pow_kostantRootOperator (k : ℕ) (v : M) :
    (((kostantRootOperator e h ρ M hM i ^ k) v : M) : V) =
      (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i)) ^ k) (v : V) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      coe_kostantRootOperator_apply, ih]

/-- The integral root operators compute the ambient action on a product. -/
theorem coe_kostantRootOperator_mul_apply (k l : ι) (v : M) :
    (((kostantRootOperator e h ρ M hM k * kostantRootOperator e h ρ M hM l) v : M) : V) =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))
        (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l)) (v : V)) := by
  rw [mul_apply_eq_comp, coe_kostantRootOperator_apply, coe_kostantRootOperator_apply]

/-- The integral root operators compute the ambient action on a triple product. -/
theorem coe_kostantRootOperator_mul_mul_apply (k l n : ι) (v : M) :
    (((kostantRootOperator e h ρ M hM k * kostantRootOperator e h ρ M hM l *
        kostantRootOperator e h ρ M hM n) v : M) : V) =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k))
        (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l))
          (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e n)) (v : V))) := by
  rw [mul_apply_eq_comp, coe_kostantRootOperator_mul_apply, coe_kostantRootOperator_apply]

/-- A vanishing product of ambient root vectors makes the product of integral root operators
vanish. -/
theorem kostantRootOperator_mul_eq_zero {k l : ι}
    (hkl : ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k)) *
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l)) = 0) :
    kostantRootOperator e h ρ M hM k * kostantRootOperator e h ρ M hM l = 0 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [coe_kostantRootOperator_mul_apply, ← mul_apply_eq_comp, hkl]
  simp

/-- A triple-product identity of ambient root vectors transfers to the integral root
operators. -/
theorem kostantRootOperator_mul_mul_eq {k l n p : ι}
    (hkl : ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k)) *
        ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l)) *
        ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e n)) =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e p))) :
    kostantRootOperator e h ρ M hM k * kostantRootOperator e h ρ M hM l *
        kostantRootOperator e h ρ M hM n = kostantRootOperator e h ρ M hM p := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [coe_kostantRootOperator_mul_mul_apply, coe_kostantRootOperator_apply,
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, hkl]

/-- The bracket of integral root operators acts by the bracket of the ambient operators. -/
theorem coe_kostantRootOperator_lie_apply (k l : ι) (v : M) :
    ((⁅kostantRootOperator e h ρ M hM k, kostantRootOperator e h ρ M hM l⁆ v : M) : V) =
      ⁅ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k)),
        ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l))⁆ (v : V) := by
  simp only [Ring.lie_def, LinearMap.sub_apply, AddSubgroup.coe_sub,
    mul_apply_eq_comp, coe_kostantRootOperator_apply]

/-- A nested bracket of integral root operators acts by the ambient nested bracket. -/
theorem coe_kostantRootOperator_lie_lie_apply (k l n : ι) (v : M) :
    ((⁅⁅kostantRootOperator e h ρ M hM k, kostantRootOperator e h ρ M hM l⁆,
        kostantRootOperator e h ρ M hM n⁆ v : M) : V) =
      ⁅⁅ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k)),
        ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l))⁆,
        ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e n))⁆ (v : V) := by
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, AddSubgroup.coe_sub,
    coe_kostantRootOperator_apply, map_sub]

/-- A vanishing ambient bracket transfers to the integral root operators. -/
theorem kostantRootOperator_lie_eq_zero {k l : ι}
    (hkl : ⁅ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k)),
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l))⁆ = 0) :
    ⁅kostantRootOperator e h ρ M hM k, kostantRootOperator e h ρ M hM l⁆ = 0 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  simp only [coe_kostantRootOperator_lie_apply, hkl, LinearMap.zero_apply,
    ZeroMemClass.coe_zero]

/-- A vanishing right-nested ambient bracket transfers to the integral root operators. -/
theorem kostantRootOperator_lie_lie_eq_zero {k l n : ι}
    (hkln : ⁅ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k)),
      ⁅ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l)),
        ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e n))⁆⁆ = 0) :
    ⁅kostantRootOperator e h ρ M hM k,
      ⁅kostantRootOperator e h ρ M hM l, kostantRootOperator e h ρ M hM n⁆⁆ = 0 := by
  rw [← lie_skew, neg_eq_zero]
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [coe_kostantRootOperator_lie_lie_apply, ← lie_skew, hkln, neg_zero]
  simp

/-- A nested ambient bracket equal to a root operator transfers to the integral operators. -/
theorem kostantRootOperator_lie_lie_eq {k l n p : ι}
    (hkln : ⁅⁅ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e k)),
        ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e l))⁆,
        ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e n))⁆ =
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e p))) :
    ⁅⁅kostantRootOperator e h ρ M hM k, kostantRootOperator e h ρ M hM l⁆,
        kostantRootOperator e h ρ M hM n⁆ = kostantRootOperator e h ρ M hM p := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [coe_kostantRootOperator_lie_lie_apply, hkln, coe_kostantRootOperator_apply]

/-- The public unfolding equation of the integral root operator: it is the first restricted
divided power of `ρ(eᵢ)`, the linear coefficient of the divided-power exponential. -/
theorem kostantRootOperator_def :
    kostantRootOperator e h ρ M hM i =
      integralDividedPower (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))) M 1
        (fun _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem e h ρ hM i 1 hv) := by
  rw [kostantRootOperator]

include e hM in
/-- The integral root operator raises weights by the root: it is the first divided power of a
root vector of weight `α`. -/
theorem isCartanWeightVector_coe_kostantRootOperator {α μ : κ → ℤ} {v : M}
    (hα : ∀ j, ⁅h j, e i⁆ = (α j : ℚ) • e i)
    (hv : IsCartanWeightVector h ρ μ ((v : M) : V)) :
    IsCartanWeightVector h ρ (μ + α)
      ((kostantRootOperator e h ρ M hM i v : M) : V) := by
  have hstep := IsCartanWeightVector.integralDividedPower e hα hv 1
  rw [Associative.dividedPower_one, Module.End.smul_def] at hstep
  rw [coe_kostantRootOperator_apply]
  simpa only [one_smul] using hstep

end RootOperator

end Representation

/-! ## The split torus on points -/

section Torus

variable {κ : Type*} [Fintype κ]
variable {V : Type v} [AddCommGroup V]
variable (M : AddSubgroup V)
variable {η : Type*} (b : Module.Basis η ℤ M) (wt : η → κ → ℤ)

/-- The split maximal torus of rank `κ` on the `A`-points of a Kostant-stable lattice presented in
a weight basis: the point `s` scales the base-changed basis vector `b x` by the value at `s` of the
character `wt x`. -/
noncomputable def kostantTorusPoints (A : Type*) [CommRing A] [Algebra ℤ A] :
    (κ → Aˣ) →* LinearMap.GeneralLinearGroup A (A ⊗[ℤ] M) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv A (A ⊗[ℤ] M)).symm.toMonoidHom.comp
    (basisWeightTorus (b.baseChange A) wt)

/-- The image of the split weight torus in the general linear group of the base-changed lattice. -/
noncomputable def kostantTorusSubgroup (A : Type*) [CommRing A] [Algebra ℤ A] :
    Subgroup (LinearMap.GeneralLinearGroup A (A ⊗[ℤ] M)) :=
  (kostantTorusPoints M b wt A).range

-- The public defining equation below cannot itself be `rfl`: the module does not expose the body
-- of `kostantTorusSubgroup`, so the proof is delegated to this private helper.
private theorem kostantTorusSubgroup_eq_range_def (A : Type*) [CommRing A] [Algebra ℤ A] :
    kostantTorusSubgroup M b wt A = (kostantTorusPoints M b wt A).range :=
  rfl

/-- The defining equation of `kostantTorusSubgroup`: it is the range of the torus points
homomorphism, so Mathlib's `MonoidHom.mem_range` characterizes its elements. -/
theorem kostantTorusSubgroup_eq_range (A : Type*) [CommRing A] [Algebra ℤ A] :
    kostantTorusSubgroup M b wt A = (kostantTorusPoints M b wt A).range :=
  kostantTorusSubgroup_eq_range_def M b wt A

section Pointwise

variable {A : Type*} [CommRing A] [Algebra ℤ A]

/-- The linear automorphism underlying a torus point is the diagonal weight automorphism. -/
@[simp] theorem kostantTorusPoints_toLinearEquiv (s : κ → Aˣ) :
    (kostantTorusPoints M b wt A s).toLinearEquiv = basisWeightTorus (b.baseChange A) wt s := by
  rw [kostantTorusPoints]
  exact (LinearMap.GeneralLinearGroup.generalLinearEquiv A (A ⊗[ℤ] M)).apply_symm_apply _

/-- A torus point acts by the diagonal weight automorphism of the base-changed basis. -/
theorem kostantTorusPoints_apply (s : κ → Aˣ) (z : A ⊗[ℤ] M) :
    (kostantTorusPoints M b wt A s).val z = basisWeightTorus (b.baseChange A) wt s z := by
  rw [← LinearMap.GeneralLinearGroup.coe_toLinearEquiv, kostantTorusPoints_toLinearEquiv]

/-- **Spanning weights make the split torus a monomorphism on points.** When the weights of the
basis generate the whole character lattice, distinct torus points act differently on the
base-changed lattice, over every value ring. -/
theorem kostantTorusPoints_injective
    (hwt : Submodule.span ℤ (Set.range wt) = ⊤) :
    Function.Injective (kostantTorusPoints M b wt A) := by
  intro s t hst
  refine basisWeightTorus_injective (b.baseChange A) hwt ?_
  rw [← kostantTorusPoints_toLinearEquiv M b wt s, ← kostantTorusPoints_toLinearEquiv M b wt t,
    hst]

/-- A torus point scales a base-changed basis vector by the value of its weight character. -/
@[simp] theorem kostantTorusPoints_tmul_basis (s : κ → Aˣ) (a : A) (x : η) :
    (kostantTorusPoints M b wt A s).val (a ⊗ₜ[ℤ] b x) =
      ((torusCharacter s (wt x) : A) * a) ⊗ₜ[ℤ] b x := by
  rw [kostantTorusPoints_apply,
    basisWeightTorus_apply_of_repr_eq_zero (b.baseChange A) wt s (μ := wt x)
      (m := a ⊗ₜ[ℤ] (b x : M)) (fun y hy => by
        rw [Module.Basis.baseChange_repr_tmul, b.repr_self,
          Finsupp.single_eq_of_ne (show y ≠ x from fun hxy => hy (by rw [hxy]))]
        simp [Algebra.smul_def]),
    smul_tmul', smul_eq_mul]

/-- Reindexing a weight basis and its weights together does not change the torus action. -/
@[simp]
theorem kostantTorusPoints_reindex {η' : Type*} (f : η ≃ η') :
    kostantTorusPoints M (b.reindex f) (wt ∘ f.symm) A =
      kostantTorusPoints M b wt A := by
  refine MonoidHom.ext fun s => Units.ext <| (b.baseChange A).ext fun x => ?_
  have hx : b x = b.reindex f (f x) := by simp
  rw [Module.Basis.baseChange_apply, kostantTorusPoints_tmul_basis M b wt, hx,
    kostantTorusPoints_tmul_basis]
  simp

/-- **The commutation of a diagonal torus with a divided-power exponential.** Let a split torus act
diagonally on a basis of the lattice `M` through characters `wt`. If every divided power `x⁽ⁿ⁾`
raises these characters by `n α`, then the torus point `s` moves past `∑ₙ uⁿ x⁽ⁿ⁾` at the cost of
multiplying `u` by `α(s)`. -/
theorem kostantTorusPoints_mul_baseChangeExp {E : Type*} [Ring E] [Algebra ℚ E] [Module E V]
    (x : E) (hM : ∀ n, ∀ v ∈ M, Associative.dividedPower n x • v ∈ M) {α : κ → ℤ}
    (hwt : ∀ n i j, b.repr (integralDividedPower x M n (hM n) (b i)) j ≠ 0 →
      wt j = wt i + n • α) (s : κ → Aˣ) (u : A) :
    (kostantTorusPoints M b wt A s).val * baseChangeExp x M hM u =
      baseChangeExp x M hM ((torusCharacter s α : A) * u) *
        (kostantTorusPoints M b wt A s).val := by
  refine (b.baseChange A).ext fun i => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, Module.Basis.baseChange_apply,
    kostantTorusPoints_tmul_basis, baseChangeExp_tmul, baseChangeExp_tmul, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [kostantTorusPoints_apply,
    basisWeightTorus_apply_of_repr_eq_zero (b.baseChange A) wt s (μ := wt i + n • α)
      (fun j hj => ?_),
    smul_tmul', smul_eq_mul, torusCharacter_add, torusCharacter_nsmul]
  · push_cast
    ring_nf
  · rw [Module.Basis.baseChange_repr_tmul, not_ne_iff.mp (mt (hwt n i j) hj),
      Algebra.smul_def, map_zero, zero_mul]

end Pointwise

/-! ### Coordinate cocharacters -/

section CoordinateCocharacter

variable [DecidableEq κ]
variable (A : Type*) [CommRing A] [Algebra ℤ A]

/-- The cocharacter of the Kostant weight torus supported at the coordinate `c`. Its value at `u`
scales a weight vector of weight `μ` by `u ^ μ(c)`. -/
noncomputable def kostantCoordinateCocharacter (c : κ) :
    Aˣ →* LinearMap.GeneralLinearGroup A (A ⊗[ℤ] M) :=
  (kostantTorusPoints M b wt A).comp (MonoidHom.mulSingle (fun _ : κ ↦ Aˣ) c)

-- The public evaluation equation below cannot unfold `kostantCoordinateCocharacter` itself: the
-- module system only lets an exported theorem unfold exposed definitions.
private theorem kostantCoordinateCocharacter_apply_def (c : κ) (u : Aˣ) :
    kostantCoordinateCocharacter M b wt A c u =
      kostantTorusPoints M b wt A (Pi.mulSingle c u) := rfl

/-- Evaluating the coordinate cocharacter at `u` gives the torus point supported at `c`. -/
-- Not `@[simp]`: it would rewrite under `kostantCoordinateCocharacter_tmul_basis`, whose left-hand
-- side simp would then reach through `kostantTorusPoints_tmul_basis`, so `simpNF` rejects that
-- lemma. This mirrors `kostantTorusPoints_apply`, which is not `@[simp]` either.
theorem kostantCoordinateCocharacter_apply (c : κ) (u : Aˣ) :
    kostantCoordinateCocharacter M b wt A c u =
      kostantTorusPoints M b wt A (Pi.mulSingle c u) :=
  kostantCoordinateCocharacter_apply_def M b wt A c u

/-- The coordinate cocharacter scales a weight vector by the corresponding weight coordinate. -/
@[simp] theorem kostantCoordinateCocharacter_tmul_basis (c : κ)
    (u : Aˣ) (a : A) (x : η) :
    (kostantCoordinateCocharacter M b wt A c u).val (a ⊗ₜ[ℤ] b x) =
      (((u ^ wt x c : Aˣ) : A) * a) ⊗ₜ[ℤ] b x := by
  rw [kostantCoordinateCocharacter_apply, kostantTorusPoints_tmul_basis,
    torusCharacter_mulSingle]

/-- **A torus point divided by its Weyl reflection is a coordinate-cocharacter value.** The
reflection `s_α` changes only the `c`-th coordinate of a point, dividing it by the value `α(s)`, so
the quotient is the value at `α(s)` of the cocharacter supported at `c`. This is the image under
the torus of `TauCeti.mul_inv_weylReflectTorusPoint`, the same identity in `κ → Aˣ`. -/
theorem kostantTorusPoints_mul_inv_weylReflectTorusPoint (α : κ → ℤ)
    (c : κ) (s : κ → Aˣ) :
    kostantTorusPoints M b wt A s *
        (kostantTorusPoints M b wt A (weylReflectTorusPoint α c s))⁻¹ =
      kostantCoordinateCocharacter M b wt A c (torusCharacter s α) := by
  rw [kostantCoordinateCocharacter_apply, ← map_inv, ← map_mul, mul_inv_weylReflectTorusPoint]

end CoordinateCocharacter

section Naturality

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Naturality of the torus in the value ring, on a base-changed basis vector. -/
theorem map_kostantTorusPoints_tmul_basis (φ : A →+* B) (s : κ → Aˣ)
    (a : A) (x : η) :
    TensorProduct.map φ.toIntAlgHom.toLinearMap LinearMap.id
        ((kostantTorusPoints M b wt A s).val (a ⊗ₜ[ℤ] b x)) =
      (kostantTorusPoints M b wt B fun j => Units.map (φ : A →* B) (s j)).val
        (TensorProduct.map φ.toIntAlgHom.toLinearMap LinearMap.id (a ⊗ₜ[ℤ] b x)) := by
  rw [kostantTorusPoints_tmul_basis, TensorProduct.map_tmul, TensorProduct.map_tmul]
  simp only [LinearMap.id_coe, id_eq, AlgHom.toLinearMap_apply, RingHom.toIntAlgHom_apply,
    map_mul, kostantTorusPoints_tmul_basis]
  rw [← map_torusCharacter φ s (wt x)]
  simp

/-- The torus on points is natural in the value ring. -/
theorem map_kostantTorusPoints (φ : A →+* B) (s : κ → Aˣ) (z : A ⊗[ℤ] M) :
    TensorProduct.map φ.toIntAlgHom.toLinearMap LinearMap.id
        ((kostantTorusPoints M b wt A s).val z) =
      (kostantTorusPoints M b wt B fun j => Units.map (φ : A →* B) (s j)).val
        (TensorProduct.map φ.toIntAlgHom.toLinearMap LinearMap.id z) := by
  -- Both sides are additive, so it suffices to treat a pure tensor, and then to expand its
  -- second factor in the basis.
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul a m =>
      conv_lhs => rw [← b.linearCombination_repr m]
      conv_rhs => rw [← b.linearCombination_repr m]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.tmul_sum]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [TensorProduct.tmul_smul, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
        map_kostantTorusPoints_tmul_basis]

end Naturality

section CommAlgCatNaturality

variable {A B : CommAlgCat.{w} ℤ}

/-- **Scalar extension of a torus point.** Extending the scalars of the torus point `s` along a
morphism of value rings gives the torus point whose parameter is mapped into the target ring. -/
theorem mapScalarExtensionAutomorphisms_kostantTorusPoints (φ : A ⟶ B) (s : κ → Aˣ) :
    GeneralLinear.mapScalarExtensionAutomorphisms (V := M) φ (kostantTorusPoints M b wt A s) =
      kostantTorusPoints M b wt B fun j => Units.map φ.hom.toRingHom.toMonoidHom (s j) := by
  refine Units.ext (Module.Basis.ext (b.baseChange B) fun x => ?_)
  have hchar := congrArg Units.val (map_torusCharacter φ.hom.toRingHom s (wt x))
  simp only [Units.coe_map, MonoidHom.coe_ofClass] at hchar
  rw [Module.Basis.baseChange_apply, GeneralLinear.mapScalarExtensionAutomorphisms_tmul,
    kostantTorusPoints_tmul_basis, kostantTorusPoints_tmul_basis, one_smul,
    GeneralLinear.scalarExtensionMap_tmul, map_mul]
  simp only [map_one, mul_one]
  exact congrArg (· ⊗ₜ[ℤ] (b x : M)) hchar

/-- **Scalar extension of a coroot value.** Extending the scalars of the value at `u` of the
cocharacter supported at `c` along a morphism of value rings gives its value at the image of
`u`. -/
theorem mapScalarExtensionAutomorphisms_kostantCoordinateCocharacter [DecidableEq κ] (φ : A ⟶ B)
    (c : κ) (u : Aˣ) :
    GeneralLinear.mapScalarExtensionAutomorphisms (V := M) φ
        (kostantCoordinateCocharacter M b wt A c u) =
      kostantCoordinateCocharacter M b wt B c (Units.map φ.hom.toRingHom.toMonoidHom u) := by
  rw [kostantCoordinateCocharacter_apply, kostantCoordinateCocharacter_apply,
    mapScalarExtensionAutomorphisms_kostantTorusPoints]
  congr 1
  funext k
  exact Pi.apply_mulSingle (fun _ => Units.map φ.hom.toRingHom.toMonoidHom) (fun _ => map_one _)
    c u k

end CommAlgCatNaturality

end Torus

/-! ## Matrix coordinates -/

section Matrix

variable {κ : Type*}
variable {V : Type v} [AddCommGroup V]
variable (M : AddSubgroup V)
variable [Fintype κ] {n : ℕ} (b : Module.Basis (Fin n) ℤ M) (wt : Fin n → κ → ℤ)
variable {A : Type*} [CommRing A] [Algebra ℤ A]

/-- The torus attached to a weight basis, in the matrix coordinates of that basis. -/
noncomputable def kostantTorusMatrix :
    (κ → Aˣ) →* Matrix.GeneralLinearGroup (Fin n) A :=
  (Units.map (LinearMap.toMatrixAlgEquiv (b.baseChange A)).toMonoidHom).comp
    (kostantTorusPoints M b wt A)

/-- Writing a Kostant torus point in the chosen basis gives `kostantTorusMatrix`. -/
@[simp]
theorem basisMatrix_kostantTorusPoints (s : κ → Aˣ) :
    Units.map (LinearMap.toMatrixAlgEquiv (b.baseChange A)).toMulEquiv
        (kostantTorusPoints M b wt A s) =
      kostantTorusMatrix M b wt s := by
  rw [kostantTorusMatrix, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe]

private theorem kostantTorusMatrix_coe (s : κ → Aˣ) :
    (kostantTorusMatrix M b wt s : Matrix (Fin n) (Fin n) A) =
      LinearMap.toMatrix (b.baseChange A) (b.baseChange A)
        (kostantTorusPoints M b wt A s).toLinearEquiv.toLinearMap :=
  rfl

/-- In a weight basis, a torus point is the diagonal matrix of its weight characters. -/
@[simp]
theorem kostantTorusMatrix_apply (s : κ → Aˣ) :
    kostantTorusMatrix M b wt s =
      Matrix.GeneralLinearGroup.diagonal fun i => torusCharacter s (wt i) := by
  apply Units.ext
  rw [kostantTorusMatrix_coe]
  have hlinear := congrArg LinearEquiv.toLinearMap
    (kostantTorusPoints_toLinearEquiv M b wt s)
  rw [hlinear, basisWeightTorus_apply, toMatrix_basisDiagonal,
      Matrix.GeneralLinearGroup.coe_diagonal_apply]

/-- **The matrix torus is natural in the value ring.** Applying a ring homomorphism entrywise to a
torus point written in a weight basis gives the torus point of the transported parameters. The
`p ^ k`-power Frobenius is the case
`TauCeti.UniversalEnvelopingAlgebra.map_iterateFrobenius_kostantTorusMatrix`. -/
-- Not `@[simp]`: `kostantTorusMatrix_apply` already simplifies the left-hand side to its
-- diagonal form, so `simpNF` rejects this higher-level equation as not being in normal form.
theorem map_kostantTorusMatrix {B : Type*} [CommRing B] [Algebra ℤ B] (φ : A →+* B) (s : κ → Aˣ) :
    Matrix.GeneralLinearGroup.map φ (kostantTorusMatrix M b wt s) =
      kostantTorusMatrix M b wt fun j => Units.map (φ : A →* B) (s j) := by
  refine Matrix.GeneralLinearGroup.ext fun r c => ?_
  simp only [Matrix.GeneralLinearGroup.map_apply, kostantTorusMatrix_apply,
      Matrix.GeneralLinearGroup.coe_diagonal_apply_apply]
  split_ifs
  · rw [← map_torusCharacter φ s (wt r), Units.coe_map, MonoidHom.coe_ofClass]
  · exact map_zero φ

end Matrix

section Triangular

variable {κ : Type*} [Fintype κ]
variable {V : Type v} [AddCommGroup V]
variable (M : AddSubgroup V)
variable {η : Type*} [Fintype η] [LinearOrder η] (b : Module.Basis η ℤ M) (wt : η → κ → ℤ)

/-- A torus point acts diagonally on a weight basis, so its matrix is upper triangular for every
order on the basis. -/
theorem basisMatrix_kostantTorusPoints_mem_upperTriangular (A : Type*) [CommRing A]
    (s : κ → Aˣ) :
    Units.map (LinearMap.toMatrixAlgEquiv (b.baseChange A)).toMulEquiv
        (kostantTorusPoints M b wt A s) ∈ upperTriangularGroup η A := by
  rw [UpperTriangularGroup.mem_iff]
  intro r s' (hsr : s' < r)
  simp only [Units.coe_map, MonoidHom.coe_ofClass, MulEquiv.coe_mk, AlgEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe, LinearMap.toMatrixAlgEquiv_apply, Module.Basis.baseChange_apply,
    kostantTorusPoints_tmul_basis, Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self]
  simp [hsr.ne]

end Triangular

section Representation

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L]
variable {ι : Type*} {κ : Type*}
variable {V : Type v} [AddCommGroup V] [Module ℚ V]

variable (e : ι → L) (h : κ → L)
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V)
variable (M : AddSubgroup V)
variable (hM : ∀ u ∈ kostantForm e h, ∀ v ∈ M, ρ u v ∈ M)

variable [Fintype κ]
variable {η : Type*} (b : Module.Basis η ℤ M) (wt : η → κ → ℤ)
variable {A : Type*} [CommRing A] [Algebra ℤ A]

/-- A torus point acts on a weight vector by the value of the corresponding character. -/
theorem kostantTorusPoints_tmul_of_isCartanWeightVector
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V))
    {μ : κ → ℤ} {m : M} (hm : IsCartanWeightVector h ρ μ (m : V)) (s : κ → Aˣ) (a : A) :
    (kostantTorusPoints M b wt A s).val (a ⊗ₜ[ℤ] m) =
      ((torusCharacter s μ : A) * a) ⊗ₜ[ℤ] m := by
  rw [kostantTorusPoints_apply,
    basisWeightTorus_apply_of_repr_eq_zero (b.baseChange A) wt s (μ := μ) (m := a ⊗ₜ[ℤ] m)
      (fun x hx => by
        rw [Module.Basis.baseChange_repr_tmul,
          repr_eq_zero_of_isCartanWeightVector h ρ M b wt hwt hm hx]
        simp [Algebra.smul_def]),
    smul_tmul', smul_eq_mul]

/-! ## The pinning equation -/

section Pinning

/-- **The pinning equation for the torus and a root subgroup.** If the designated root vector `eᵢ`
has weight `α`, then the torus point `s` conjugates the root-subgroup element with parameter `u`
into the one with parameter `α(s) u`. -/
theorem kostantTorusPoints_mul_kostantRootSubgroupPoints
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V))
    {i : ι} {α : κ → ℤ} (hα : ∀ j, ⁅h j, e i⁆ = (α j : ℚ) • e i)
    (hnil : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (s : κ → Aˣ) (f g : WithConv (SymmetricAlgebra ℤ ℤ →ₐ[ℤ] A))
    (hg : Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) g) =
      (torusCharacter s α : A) *
        Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A) f)) :
    kostantTorusPoints M b wt A s * kostantRootSubgroupPoints e h ρ M hM i hnil f =
      kostantRootSubgroupPoints e h ρ M hM i hnil g * kostantTorusPoints M b wt A s := by
  rw [Units.ext_iff, Units.val_mul, Units.val_mul, kostantRootSubgroupPoints_val,
    kostantRootSubgroupPoints_val, hg]
  refine kostantTorusPoints_mul_baseChangeExp M b wt _ _ (fun n x y hy => ?_) s _
  exact weight_eq_add_of_repr_integralDividedPower_ne_zero e h ρ M b wt hwt hα n _ hy

/-! ### The pinning equation for the root vector -/

variable (i : ι) {α : κ → ℤ}

include e hM in
/-- The base-changed root operator carries a basis tensor to a tensor of weight `wt x + α`, on
which a torus point acts by the product of the two characters. This is the single basis-vector
calculation behind the two intertwining statements below. -/
private theorem kostantTorusPoints_baseChange_kostantRootOperator_tmul_basis
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V))
    (hα : ∀ j, ⁅h j, e i⁆ = (α j : ℚ) • e i) (s : κ → Aˣ) (a : A) (x : η) :
    (kostantTorusPoints M b wt A s).val
        ((kostantRootOperator e h ρ M hM i).baseChange A (a ⊗ₜ[ℤ] (b x : M))) =
      ((torusCharacter s α : A) * ((torusCharacter s (wt x) : A) * a)) ⊗ₜ[ℤ]
        kostantRootOperator e h ρ M hM i (b x) := by
  rw [LinearMap.baseChange_tmul,
    kostantTorusPoints_tmul_of_isCartanWeightVector h ρ M b wt hwt
      (isCartanWeightVector_coe_kostantRootOperator e h ρ M hM i hα (hwt x)) s a,
    torusCharacter_add, Units.val_mul, mul_assoc,
    mul_left_comm (torusCharacter s (wt x) : A)]

include e hM in
/-- **The torus acts on the root operator through the root.** A torus point intertwines the
base-changed root operator with itself, up to the value `α(s)` of the root.

This is the infinitesimal form of the pinning equation
`kostantTorusPoints_conj_kostantRootSubgroupParam`. -/
theorem kostantTorusPoints_mul_baseChange_kostantRootOperator
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V))
    (hα : ∀ j, ⁅h j, e i⁆ = (α j : ℚ) • e i) (s : κ → Aˣ) :
    (kostantTorusPoints M b wt A s).val *
        (kostantRootOperator e h ρ M hM i).baseChange A =
      (torusCharacter s α : A) •
        ((kostantRootOperator e h ρ M hM i).baseChange A *
          (kostantTorusPoints M b wt A s).val) := by
  refine (b.baseChange A).ext fun x => ?_
  rw [mul_apply_eq_comp, Module.Basis.baseChange_apply,
    kostantTorusPoints_baseChange_kostantRootOperator_tmul_basis e h ρ M hM b wt i hwt hα]
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, kostantTorusPoints_tmul_basis,
    LinearMap.baseChange_tmul, smul_tmul', smul_eq_mul]

include e hM in
/-- **The pinning relation for the root vector**, in conjugated form: `t(s) X_α t(s)⁻¹` is
`α(s) X_α`. It says that the tangent vector of the root subgroup lies in the `α`-weight space of
the adjoint action of the split maximal torus. -/
theorem kostantTorusPoints_conj_kostantRootOperator
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V))
    (hα : ∀ j, ⁅h j, e i⁆ = (α j : ℚ) • e i) (s : κ → Aˣ) :
    (kostantTorusPoints M b wt A s).val *
        (kostantRootOperator e h ρ M hM i).baseChange A *
        ((kostantTorusPoints M b wt A s)⁻¹).val =
      (torusCharacter s α : A) • (kostantRootOperator e h ρ M hM i).baseChange A := by
  rw [kostantTorusPoints_mul_baseChange_kostantRootOperator e h ρ M hM b wt i hwt hα s,
    smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]

end Pinning

/-! ## The torus inside the elementary group -/

section Elementary

/-- **The pinning equation with the parameter read in the value ring.** Conjugation by the torus
point `s` carries the root-subgroup element `xᵢ(u)` to `xᵢ(α(s) u)`, where `α` is the weight of the
root vector `eᵢ`. -/
theorem kostantTorusPoints_conj_kostantRootSubgroupParam
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V))
    {i : ι} {α : κ → ℤ} (hα : ∀ j, ⁅h j, e i⁆ = (α j : ℚ) • e i)
    (hnil : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (A : CommAlgCat.{w} ℤ) (s : κ → Aˣ) (t : Multiplicative A) :
    kostantTorusPoints M b wt A s * kostantRootSubgroupParam e h ρ M hM i hnil A t *
        (kostantTorusPoints M b wt A s)⁻¹ =
      kostantRootSubgroupParam e h ρ M hM i hnil A
        (Multiplicative.ofAdd ((torusCharacter s α : A) * Multiplicative.toAdd t)) := by
  rw [mul_inv_eq_iff_eq_mul, kostantRootSubgroupParam_apply, kostantRootSubgroupParam_apply]
  refine kostantTorusPoints_mul_kostantRootSubgroupPoints e h ρ M hM b wt hwt hα hnil s _ _ ?_
  simp

/-- **A torus point commuting with a faithful root subgroup is killed by its root.** If the root
vector `eᵢ` has weight `α`, the root subgroup `xᵢ` is injective over `A`, and `t(s)` commutes
with `xᵢ(1)`, then the root character `α` takes the value one at `s`. -/
theorem torusCharacter_eq_one_of_commute_kostantRootSubgroupParam
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V))
    {i : ι} {α : κ → ℤ} (hα : ∀ j, ⁅h j, e i⁆ = (α j : ℚ) • e i)
    (hnil : IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (A : CommAlgCat.{w} ℤ)
    (hinj : Function.Injective (kostantRootSubgroupParam e h ρ M hM i hnil A)) {s : κ → Aˣ}
    (hcomm : Commute (kostantTorusPoints M b wt A s)
      (kostantRootSubgroupParam e h ρ M hM i hnil A (Multiplicative.ofAdd 1))) :
    torusCharacter s α = 1 := by
  have hconj := kostantTorusPoints_conj_kostantRootSubgroupParam e h ρ M hM b wt hwt hα hnil
    A s (Multiplicative.ofAdd 1)
  rw [hcomm.eq, mul_inv_cancel_right] at hconj
  have hval := congrArg Multiplicative.toAdd (hinj hconj)
  rw [toAdd_ofAdd, toAdd_ofAdd, mul_one] at hval
  exact Units.ext hval.symm

include e hM in
/-- **The torus normalizes the elementary group.** Conjugation by a torus point permutes the root
subgroups, acting on the parameter of the `i`-th one through the root `α i`, so it carries the
group they generate onto itself. -/
theorem map_kostantElementarySubgroup_conj_kostantTorusPoints
    (hwt : ∀ x, IsCartanWeightVector h ρ (wt x) ((b x : M) : V))
    (α : ι → κ → ℤ) (hα : ∀ i j, ⁅h j, e i⁆ = (α i j : ℚ) • e i)
    (hnil : ∀ i, IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
    (A : CommAlgCat.{w} ℤ) (s : κ → Aˣ) :
    Subgroup.map (MulAut.conj (kostantTorusPoints M b wt A s)).toMonoidHom
        (kostantElementarySubgroup e h ρ M hM hnil A) =
      kostantElementarySubgroup e h ρ M hM hnil A := by
  have hconj : ∀ (i : ι) (t : Multiplicative A),
      (MulAut.conj (kostantTorusPoints M b wt A s)).toMonoidHom
          (kostantRootSubgroupParam e h ρ M hM i (hnil i) A t) =
        kostantRootSubgroupParam e h ρ M hM i (hnil i) A
          (Multiplicative.ofAdd ((torusCharacter s (α i) : A) * Multiplicative.toAdd t)) :=
    fun i t => kostantTorusPoints_conj_kostantRootSubgroupParam e h ρ M hM b wt hwt (hα i)
      (hnil i) A s t
  rw [kostantElementarySubgroup_eq_closure, MonoidHom.map_closure]
  congr 1
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, t, rfl⟩ := by simpa only [Set.mem_iUnion, Set.mem_range] using hz
    exact Set.mem_iUnion.2 ⟨i, _, (hconj i t).symm⟩
  · intro y hy
    obtain ⟨i, t, rfl⟩ := by simpa only [Set.mem_iUnion, Set.mem_range] using hy
    refine ⟨kostantRootSubgroupParam e h ρ M hM i (hnil i) A
      (Multiplicative.ofAdd ((↑(torusCharacter s (α i))⁻¹ : A) * Multiplicative.toAdd t)),
      Set.mem_iUnion.2 ⟨i, Set.mem_range_self _⟩, ?_⟩
    rw [hconj i]
    congr 1
    simp only [toAdd_ofAdd, ← mul_assoc, Units.mul_inv, one_mul, ofAdd_toAdd]

end Elementary

end Representation

end TauCeti.UniversalEnvelopingAlgebra
