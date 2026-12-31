/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Cone
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Bimodule
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Hom

/-!
# The augmentation of the module of cubical chains of a space

The module `⨁ n, C^□_n(Y; R)` of normalized cubical chains of a space `Y`
(`TauCeti.cubicalChainModule`) has the **augmentation** `ε : ⨁ n, C^□_n(Y; R) → R`: the augmentation
of `0`-chains, extended by zero to the chains of positive dimension. It vanishes on boundaries, so
it is a chain map to `R` placed in degree zero with zero differential.

When a topological monoid `G` acts on `Y` from the left, the augmentation is linear over the
augmentation of the DG algebra `C^□_*(G; R)` (`TauCeti.cubicalChainModuleAugmentation_smul`):
`ε (a · m) = ε(a) ε(m)`. In other words, `ε` is linear for the action of `C^□_*(G; R)` on `R`
through its augmentation. More generally, pushing chains forward along a map `f : Y → Y'` that is
constant on the orbits is linear over the augmentation
(`TauCeti.cubicalChainModuleLinearMap_smul_of_apply_smul`): `f_* (a · m) = ε(a) f_* m`, since a
chain of positive dimension of `G` acts by families of translates, which `f` collapses to degenerate
cubes. For `Y'` a point this is the multiplicativity of `ε`.

The point chain `[y]` of a point `y` (`TauCeti.cubicalChainModulePoint`) is a cycle of augmentation
`1` in degree `0`, and for a left action the point chain of `g` takes it to `[g • y]`
(`TauCeti.cubicalChainPoint_smul_cubicalChainModulePoint`); for a right action it takes it to
`[y · g]` (`TauCeti.op_cubicalChainPoint_smul_cubicalChainModulePoint`).

A homotopy `H` from a constant map at `v` to the identity of `Y` gives, through the cone on cubical
chains (`TauCeti.NormalizedCubicalChain.cone`), an `R`-linear contracting homotopy `K` of the
augmented module (`TauCeti.cubicalChainModuleCone`):

`d (K m) + K (d m) = m - ε(m) • [v]`.

The homotopy `K` is only `R`-linear: a contraction of `Y` need not commute with the action of `G`.
It still shows that for a contractible space `Y` a cycle of augmentation zero is a boundary
(`TauCeti.exists_cubicalChainModuleDifferential_eq_of_augmentation_eq_zero`), of a homogeneous
chain if the cycle is homogeneous
(`TauCeti.exists_mem_cubicalChainGrading_cubicalChainDifferential_eq`). Together with the
vanishing on boundaries and the surjectivity of `ε`, this says that the augmentation induces an
isomorphism from the cohomology of `⨁ n, C^□_n(Y; R)` onto `R` in degree zero: it is a
quasi-isomorphism.

The chain homotopy of a homotopy equivalence (`TauCeti.cubicalChainModuleHomotopy`) is stated for
spaces with a right monoid action and in a single universe. The cone is explicit and needs neither,
so it also applies to the chains of a space with a left action alone.

## Main definitions

* `TauCeti.cubicalChainModuleAugmentation Y G R`: the augmentation `⨁ n, C^□_n(Y; R) → R`.
* `TauCeti.cubicalChainModulePoint Y G R y`: the point chain `[y]`, a cycle of augmentation `1`.
* `TauCeti.cubicalChainModuleCone R H`: the contracting homotopy of the module given by a homotopy
  `H` from a constant map to the identity.

## Main results

* `TauCeti.cubicalChainModuleAugmentation_differential`: `ε ∘ d = 0`.
* `TauCeti.cubicalChainModuleAugmentation_mem`: `ε` preserves degrees, so it vanishes on the
  chains of positive dimension (`TauCeti.cubicalChainModuleAugmentation_eq_zero_of_mem`).
* `TauCeti.cubicalChainModuleLinearMap_smul_of_apply_smul`: pushing forward along a map constant on
  the orbits is linear over the augmentation.
* `TauCeti.cubicalChainModuleAugmentation_smul`: `ε (a · m) = ε(a) ε(m)` for a left action.
* `TauCeti.cubicalChainModuleAugmentation_sum_smul_of_augmentation_eq_one_apply`: the augmentation
  of a combination, for a left action, of chains whose augmentations form a column of the identity
  matrix.
* `TauCeti.cubicalChainModuleAugmentation_surjective`: `ε` is onto when `Y` has a point.
* `TauCeti.cubicalChainModuleAugmentation_linearMap`: `ε` is natural for push-forwards of chains.
* `TauCeti.cubicalChainModuleAugmentation_symm_cubicalChainModuleEquiv_eq_augment`: on the direct
  sum of the chains of all dimensions, `ε` is the augmentation of the component of dimension `0`.
* `TauCeti.cubicalChainModuleLinearMap_const`: pushing chains forward to a point multiplies the
  chain of the point by the augmentation.
* `TauCeti.cubicalChainPoint_smul_cubicalChainModulePoint`: for a left action,
  `[g] · [y] = [g • y]`.
* `TauCeti.op_cubicalChainPoint_smul_cubicalChainModulePoint`: for a right action,
  `[y] · [g] = [y · g]`.
* `TauCeti.cubicalChainModuleDifferential_cone_add_cone_differential`:
  `d (K m) + K (d m) = m - ε(m) • [v]`.
* `TauCeti.cubicalChainModuleDifferential_cone_cubicalChainModulePoint`: `d (K [y]) = [y] - [v]`.
* `TauCeti.exists_cubicalChainModuleDifferential_eq_of_augmentation_eq_zero`: for a contractible
  space, a cycle of augmentation zero is a boundary.
* `TauCeti.exists_mem_cubicalChainGrading_cubicalChainDifferential_eq`: a homogeneous one bounds a
  homogeneous chain, on the direct sum of the chains of all dimensions.
* `TauCeti.bijective_cohomologyMap_cubicalChainAugmentation`: for a contractible topological
  monoid `G`, the augmentation of the DG algebra `C^□_*(G; R)` is a quasi-isomorphism.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapters II and VII.
-/

public section

noncomputable section

namespace TauCeti

open NormalizedCubicalChain

section Augmentation

variable (Y G : Type*) [TopologicalSpace Y] (R : Type*) [CommRing R]

/-- The **augmentation of the module of cubical chains**: the augmentation of `0`-chains, and zero
on the chains of positive dimension. -/
def cubicalChainModuleAugmentation : cubicalChainModule Y G R →ₗ[R] R :=
  cubicalChainModuleDesc (cubicalChainAugmentLof Y R)

variable {Y G R}

/-- The augmentation on the chains of dimension `n`. -/
theorem cubicalChainModuleAugmentation_lof (n : ℕ) (c : NormalizedCubicalChain Y R n) :
    cubicalChainModuleAugmentation Y G R (cubicalChainModuleLof Y G R n c) =
      cubicalChainAugmentLof Y R n c :=
  cubicalChainModuleDesc_lof _ c

/-- The augmentation of a `0`-chain. -/
@[simp]
theorem cubicalChainModuleAugmentation_lof_zero (c : NormalizedCubicalChain Y R 0) :
    cubicalChainModuleAugmentation Y G R (cubicalChainModuleLof Y G R 0 c) = augment Y R c := by
  rw [cubicalChainModuleAugmentation_lof, cubicalChainAugmentLof_zero]

/-- The augmentation vanishes on the chains of positive dimension. -/
@[simp]
theorem cubicalChainModuleAugmentation_lof_succ (k : ℕ) (c : NormalizedCubicalChain Y R (k + 1)) :
    cubicalChainModuleAugmentation Y G R (cubicalChainModuleLof Y G R (k + 1) c) = 0 := by
  rw [cubicalChainModuleAugmentation_lof, cubicalChainAugmentLof_of_ne_zero (Nat.succ_ne_zero k)]

/-- **The augmentation vanishes on boundaries.** -/
@[simp]
theorem cubicalChainModuleAugmentation_differential (m : cubicalChainModule Y G R) :
    cubicalChainModuleAugmentation Y G R (cubicalChainModuleDifferential Y G R m) = 0 := by
  induction m using cubicalChainModule.induction_on with
  | add m m' hm hm' => rw [map_add, map_add, hm, hm', add_zero]
  | lof n c =>
    rcases n with _ | k
    · rw [cubicalChainModuleDifferential_lof_zero, map_zero]
    · rw [cubicalChainModuleDifferential_lof_succ]
      rcases k with _ | j
      · rw [cubicalChainModuleAugmentation_lof_zero, ← LinearMap.comp_apply, augment_boundary,
          LinearMap.zero_apply]
      · rw [cubicalChainModuleAugmentation_lof_succ]

/-- **The augmentation preserves degrees**: it sends the chains of cohomological degree `i` to the
degree-`i` part of the trivially graded ground ring, so it vanishes outside degree zero. -/
theorem cubicalChainModuleAugmentation_mem {i : ℤ} {m : cubicalChainModule Y G R}
    (hm : m ∈ cubicalChainModuleGrading Y G R i) :
    cubicalChainModuleAugmentation Y G R m ∈ trivialGrading R R i := by
  rcases mem_cubicalChainModuleGrading_iff.1 hm with rfl | ⟨n, c, hn, rfl⟩
  · rw [map_zero]
    exact zero_mem _
  · rw [cubicalChainModuleAugmentation_lof, mem_trivialGrading_iff]
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · exact Or.inl (by omega)
    · exact Or.inr (cubicalChainAugmentLof_of_ne_zero (by omega) c)

/-- **The augmentation vanishes outside degree zero**: it is zero on the chains of nonzero
cohomological degree. -/
theorem cubicalChainModuleAugmentation_eq_zero_of_mem {i : ℤ} (hi : i ≠ 0)
    {m : cubicalChainModule Y G R} (hm : m ∈ cubicalChainModuleGrading Y G R i) :
    cubicalChainModuleAugmentation Y G R m = 0 :=
  ((mem_trivialGrading_iff _ _).1 (cubicalChainModuleAugmentation_mem hm)).resolve_left hi

/-- The augmentation is onto as soon as the space has a point. -/
theorem cubicalChainModuleAugmentation_surjective (y : Y) :
    Function.Surjective (cubicalChainModuleAugmentation Y G R) := fun r ↦
  ⟨cubicalChainModuleLof Y G R 0 (r • ofCube Y R (SingularCube.point y)), by
    rw [cubicalChainModuleAugmentation_lof_zero, map_smul, augment_ofCube, smul_eq_mul,
      _root_.mul_one]⟩

/-- **Pushing chains forward preserves their augmentation**: `ε (f_* m) = ε m`. -/
@[simp]
theorem cubicalChainModuleAugmentation_linearMap {Y' G' : Type*} [TopologicalSpace Y']
    (f : C(Y, Y')) (m : cubicalChainModule Y G R) :
    cubicalChainModuleAugmentation Y' G' R (cubicalChainModuleLinearMap R f m) =
      cubicalChainModuleAugmentation Y G R m := by
  induction m using cubicalChainModule.induction_on with
  | add m m' hm hm' => simp only [map_add, hm, hm']
  | lof n c =>
    rw [cubicalChainModuleLinearMap_lof]
    rcases n with _ | k
    · rw [cubicalChainModuleAugmentation_lof_zero, cubicalChainModuleAugmentation_lof_zero,
        ← LinearMap.comp_apply, augment_map]
    · simp

/-- The augmentation of a chain of the direct sum, read in the module of cubical chains, is the
augmentation of its component of dimension `0`. -/
theorem cubicalChainModuleAugmentation_symm_cubicalChainModuleEquiv_eq_augment
    (a : normalizedCubicalChainAlgebra Y R) :
    cubicalChainModuleAugmentation Y G R ((cubicalChainModuleEquiv Y G R).symm a) =
      augment Y R (a 0) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | of n y =>
    rw [← DirectSum.lof_eq_of R, cubicalChainModuleEquiv_symm_lof,
      cubicalChainModuleAugmentation_lof]
    rcases n with _ | n
    · rw [cubicalChainAugmentLof_zero, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · rw [cubicalChainAugmentLof_of_ne_zero n.succ_ne_zero, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ (by omega), map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, DirectSum.add_apply, map_add]

end Augmentation

section PointChain

variable (Y G : Type*) [TopologicalSpace Y] (R : Type*) [CommRing R]

/-- The **point chain** `[y]` of a point `y`: the `0`-chain of the singular point at `y`, in the
module of cubical chains of `Y`. -/
def cubicalChainModulePoint (y : Y) : cubicalChainModule Y G R :=
  cubicalChainModuleLof Y G R 0 (ofCube Y R (SingularCube.point y))

variable {Y G R}

/-- Unfold `TauCeti.cubicalChainModulePoint`. -/
theorem cubicalChainModulePoint_def (y : Y) :
    cubicalChainModulePoint Y G R y =
      cubicalChainModuleLof Y G R 0 (ofCube Y R (SingularCube.point y)) :=
  (rfl)

/-- The point chain `[y]` lies in degree `0`. -/
theorem cubicalChainModulePoint_mem (y : Y) :
    cubicalChainModulePoint Y G R y ∈ cubicalChainModuleGrading Y G R 0 :=
  mem_cubicalChainModuleGrading_iff.2 (Or.inr ⟨0, _, by simp, rfl⟩)

/-- The point chain `[y]` is a cycle. -/
@[simp]
theorem cubicalChainModuleDifferential_cubicalChainModulePoint (y : Y) :
    cubicalChainModuleDifferential Y G R (cubicalChainModulePoint Y G R y) = 0 :=
  cubicalChainModuleDifferential_lof_zero _

/-- The augmentation of the point chain `[y]` is `1`. -/
@[simp]
theorem cubicalChainModuleAugmentation_cubicalChainModulePoint (y : Y) :
    cubicalChainModuleAugmentation Y G R (cubicalChainModulePoint Y G R y) = 1 := by
  simp [cubicalChainModulePoint_def]

/-- **Pushing chains forward to a point chain**: the push-forward of `m` along the constant map at
`y` is `ε(m) • [y]`. -/
@[simp]
theorem cubicalChainModuleLinearMap_const {X H : Type*} [TopologicalSpace X] (y : Y)
    (m : cubicalChainModule X H R) :
    cubicalChainModuleLinearMap (G' := G) R (ContinuousMap.const X y) m =
      cubicalChainModuleAugmentation X H R m • cubicalChainModulePoint Y G R y := by
  induction m using cubicalChainModule.induction_on with
  | add m m' hm hm' => rw [map_add, map_add, hm, hm', add_smul]
  | lof n c =>
    rw [cubicalChainModuleLinearMap_lof]
    rcases n with _ | n
    · rw [map_const_zero, map_smul, cubicalChainModuleAugmentation_lof_zero,
        cubicalChainModulePoint_def]
    · rw [map_const_succ, LinearMap.zero_apply, map_zero,
        cubicalChainModuleAugmentation_lof_succ, zero_smul]

end PointChain

section LeftAction

variable {G Y H : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {R : Type*} [CommRing R]

/-- **The augmentation is linear over the augmentation of the chain algebra**: for the left action
of the chains of `G`, `ε (a · m) = ε(a) ε(m)`. -/
theorem cubicalChainModuleAugmentation_smul (a : normalizedCubicalChainAlgebra G R)
    (m : cubicalChainModule Y H R) :
    cubicalChainModuleAugmentation Y H R (a • m) =
      cubicalChainAugmentation G R a * cubicalChainModuleAugmentation Y H R m := by
  induction m using cubicalChainModule.induction_on with
  | add m m' hm hm' => rw [smul_add, map_add, hm, hm', map_add, mul_add]
  | lof q c =>
    induction a using DirectSum.induction_on with
    | zero => rw [zero_smul, map_zero, map_zero, zero_mul]
    | add a a' ha ha' => rw [add_smul, map_add, ha, ha', map_add, add_mul]
    | of p x =>
      rw [← DirectSum.lof_eq_of R, lof_smul_cubicalChainModuleLof,
        cubicalChainModuleAugmentation_lof, cubicalChainModuleAugmentation_lof,
        cubicalChainAugmentation_lof]
      rcases p with _ | p
      · rcases q with _ | q
        · rw [cubicalChainAugmentLof_zero, cubicalChainAugmentLof_zero,
            cubicalChainAugmentLof_zero, augment_leftAct]
        · rw [cubicalChainAugmentLof_of_ne_zero (Nat.succ_ne_zero q),
            cubicalChainAugmentLof_of_ne_zero (by omega), mul_zero]
      · rw [cubicalChainAugmentLof_of_ne_zero (Nat.succ_ne_zero p),
          cubicalChainAugmentLof_of_ne_zero (by omega), zero_mul]

/-- If the augmentations of the chains `σ z` form the column `y` of the identity matrix, the
augmentation of `Σ_z u z • σ z`, for the left action of the chains of `G`, is that of `u y`. -/
theorem cubicalChainModuleAugmentation_sum_smul_of_augmentation_eq_one_apply {Q : Type*} [Fintype Q]
    [DecidableEq Q] (u : Q → normalizedCubicalChainAlgebra G R) (σ : Q → cubicalChainModule Y H R)
    (y : Q)
    (hσ : ∀ z, cubicalChainModuleAugmentation Y H R (σ z) = (1 : Matrix Q Q R) z y) :
    cubicalChainModuleAugmentation Y H R (∑ z, u z • σ z) = cubicalChainAugmentation G R (u y) := by
  simp [cubicalChainModuleAugmentation_smul, hσ, Matrix.one_apply]

/-- **Points act on point chains through the action**: the point chain of `g` takes the point chain
`[y]` to `[g • y]`. -/
@[simp]
theorem cubicalChainPoint_smul_cubicalChainModulePoint (g : G) (y : Y) :
    cubicalChainPoint G R g • cubicalChainModulePoint Y H R y =
      cubicalChainModulePoint Y H R (g • y) := by
  rw [cubicalChainPoint_def, cubicalChainModulePoint_def, cubicalChainModulePoint_def,
    lof_smul_cubicalChainModuleLof, leftAct_ofCube_point]

omit [ContinuousMul G] in
/-- Pushing the left action forward along a map that is constant on the orbits only sees the chain
of `G` through its push-forward to the unit: if `f (g • y) = f y`, then
`f_* (a · c) = f_* ((1)_* a · c)`. -/
theorem map_leftAct_eq_map_leftAct_map_const_one {Y' : Type*} [TopologicalSpace Y']
    (f : C(Y, Y')) (hf : ∀ (g : G) (y : Y), f (g • y) = f y) {p q : ℕ}
    (a : NormalizedCubicalChain G R p)
    (c : NormalizedCubicalChain Y R q) :
    map R f (p + q) (leftAct G Y R p q a c) =
      map R f (p + q) (leftAct G Y R p q (map R (ContinuousMap.const G 1) p a) c) := by
  have key : f.comp (leftActMap G Y) =
      (f.comp (leftActMap G Y)).comp ((ContinuousMap.const G (1 : G)).prodMap (.id Y)) := by
    ext x
    simp [hf]
  rw [leftAct_def, leftAct_def, ← LinearMap.comp_apply (map R f (p + q)), ← map_comp, key,
    map_comp, LinearMap.comp_apply, map_crossProduct, map_id, LinearMap.id_apply, map_comp,
    LinearMap.comp_apply]

omit [ContinuousMul G] in
/-- A `0`-chain of `G` acts through its augmentation after pushing forward along a map that is
constant on the orbits: if `f (g • y) = f y`, then `f_* (a · c) = ε(a) f_* c` for `a` of
dimension `0`, up to reindexing along `0 + q = q`. -/
theorem map_leftAct_zero_of_apply_smul {Y' : Type*} [TopologicalSpace Y']
    (f : C(Y, Y')) (hf : ∀ (g : G) (y : Y), f (g • y) = f y) {q : ℕ}
    (a : NormalizedCubicalChain G R 0) (c : NormalizedCubicalChain Y R q) :
    map R f (0 + q) (leftAct G Y R 0 q a c) =
      augment G R a • cast R (Nat.zero_add q).symm (map R f q c) := by
  rw [map_leftAct_eq_map_leftAct_map_const_one f hf, map_const_zero, ← one_def, map_smul,
    LinearMap.smul_apply, map_smul, ← map_cast]
  congr 2
  conv_rhs => rw [← one_leftAct (G := G) c]
  rw [NormalizedCubicalChain.cast_cast, NormalizedCubicalChain.cast_rfl]

/-- **Pushing forward along a map constant on the orbits is linear over the augmentation**: if
`f (g • y) = f y` for all `g` and `y`, then `f_* (a · m) = ε(a) f_* m`. A chain of positive
dimension of `G` acts by families of translates, which `f` collapses to degenerate cubes, and a
`0`-chain acts through the sum of its coefficients. -/
theorem cubicalChainModuleLinearMap_smul_of_apply_smul {Y' H' : Type*} [TopologicalSpace Y']
    (f : C(Y, Y')) (hf : ∀ (g : G) (y : Y), f (g • y) = f y)
    (a : normalizedCubicalChainAlgebra G R) (m : cubicalChainModule Y H R) :
    cubicalChainModuleLinearMap (G' := H') R f (a • m) =
      cubicalChainAugmentation G R a • cubicalChainModuleLinearMap R f m := by
  induction m using cubicalChainModule.induction_on with
  | add m m' hm hm' => rw [smul_add, map_add, hm, hm', map_add, smul_add]
  | lof q c =>
    induction a using DirectSum.induction_on with
    | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
    | add a a' ha ha' => rw [add_smul, map_add, ha, ha', map_add, add_smul]
    | of p z =>
      rw [← DirectSum.lof_eq_of R, lof_smul_cubicalChainModuleLof,
        cubicalChainModuleLinearMap_lof, cubicalChainModuleLinearMap_lof,
        cubicalChainAugmentation_lof]
      rcases p with _ | p
      · rw [map_leftAct_zero_of_apply_smul f hf, map_smul, cubicalChainAugmentLof_zero,
          cubicalChainModuleLof_cast]
      · rw [map_leftAct_eq_map_leftAct_map_const_one f hf, map_const_succ, LinearMap.zero_apply,
          map_zero, LinearMap.zero_apply, map_zero, map_zero,
          cubicalChainAugmentLof_of_ne_zero (Nat.succ_ne_zero p), zero_smul]

end LeftAction

section RightAction

open MulOpposite

variable {G Y : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace Y]
  [MulAction Gᵐᵒᵖ Y] [ContinuousSMul Gᵐᵒᵖ Y] {R : Type*} [CommRing R]

/-- **Points act on point chains through the action, on the right**: the point chain of `g` takes
the point chain `[y]` to `[y · g]`. -/
@[simp]
theorem op_cubicalChainPoint_smul_cubicalChainModulePoint (g : G) (y : Y) :
    op (cubicalChainPoint G R g) • cubicalChainModulePoint Y G R y =
      cubicalChainModulePoint Y G R (op g • y) := by
  rw [cubicalChainPoint_def, cubicalChainModulePoint_def, cubicalChainModulePoint_def,
    op_lof_smul_cubicalChainModuleLof, act_ofCube_point]

end RightAction

section Cone

variable {Y G : Type*} [TopologicalSpace Y] (R : Type*) [CommRing R] {v : Y}

/-- The **contracting homotopy of the module of chains** given by a homotopy `H` from the constant
map at `v` to the identity of `Y`: the cone on chains of each dimension along `H`, raising the
dimension by one. It is `R`-linear but need not be linear over any monoid acting on `Y`. -/
def cubicalChainModuleCone (H : (ContinuousMap.const Y v).Homotopy (ContinuousMap.id Y)) :
    cubicalChainModule Y G R →ₗ[R] cubicalChainModule Y G R :=
  cubicalChainModuleDesc fun n ↦ cubicalChainModuleLof Y G R (n + 1) ∘ₗ cone R H n

variable {R}

/-- The contracting homotopy on a chain of dimension `n` is its cone, of dimension `n + 1`. -/
@[simp]
theorem cubicalChainModuleCone_lof (H : (ContinuousMap.const Y v).Homotopy (ContinuousMap.id Y))
    (n : ℕ) (c : NormalizedCubicalChain Y R n) :
    cubicalChainModuleCone (G := G) R H (cubicalChainModuleLof Y G R n c) =
      cubicalChainModuleLof Y G R (n + 1) (cone R H n c) :=
  cubicalChainModuleDesc_lof _ c

/-- **The cone is a contracting homotopy of the augmented module**:
`d (K m) + K (d m) = m - ε(m) • [v]`, where `[v]` is the `0`-chain of the point `v`. -/
theorem cubicalChainModuleDifferential_cone_add_cone_differential
    (H : (ContinuousMap.const Y v).Homotopy (ContinuousMap.id Y)) (m : cubicalChainModule Y G R) :
    cubicalChainModuleDifferential Y G R (cubicalChainModuleCone R H m) +
        cubicalChainModuleCone R H (cubicalChainModuleDifferential Y G R m) =
      m - cubicalChainModuleAugmentation Y G R m • cubicalChainModulePoint Y G R v := by
  induction m using cubicalChainModule.induction_on with
  | add m m' hm hm' =>
    simp only [map_add, add_smul]
    rw [add_add_add_comm, hm, hm']
    abel
  | lof n c =>
    rcases n with _ | k
    · rw [cubicalChainModuleCone_lof, cubicalChainModuleDifferential_lof_succ,
        cubicalChainModuleDifferential_lof_zero, map_zero, add_zero, boundary_cone_zero,
        map_sub, map_smul, cubicalChainModuleAugmentation_lof_zero, cubicalChainModulePoint_def]
    · rw [cubicalChainModuleCone_lof, cubicalChainModuleDifferential_lof_succ,
        cubicalChainModuleDifferential_lof_succ, cubicalChainModuleCone_lof, ← map_add,
        boundary_cone_add_cone_boundary, cubicalChainModuleAugmentation_lof_succ,
        zero_smul, sub_zero]

/-- **The cone on a point chain bounds it to the cone point**: `d (K [y]) = [y] - [v]`. -/
@[simp]
theorem cubicalChainModuleDifferential_cone_cubicalChainModulePoint
    (H : (ContinuousMap.const Y v).Homotopy (ContinuousMap.id Y)) (y : Y) :
    cubicalChainModuleDifferential Y G R
        (cubicalChainModuleCone R H (cubicalChainModulePoint Y G R y)) =
      cubicalChainModulePoint Y G R y - cubicalChainModulePoint Y G R v := by
  simpa using
    cubicalChainModuleDifferential_cone_add_cone_differential H (cubicalChainModulePoint Y G R y)

/-- **Acyclicity of the augmented chains of a contractible space**: a cycle of augmentation zero in
the module of cubical chains of a contractible space is a boundary. -/
theorem exists_cubicalChainModuleDifferential_eq_of_augmentation_eq_zero [ContractibleSpace Y]
    {m : cubicalChainModule Y G R} (hd : cubicalChainModuleDifferential Y G R m = 0)
    (hε : cubicalChainModuleAugmentation Y G R m = 0) :
    ∃ n, cubicalChainModuleDifferential Y G R n = m := by
  obtain ⟨v, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic Y).1 ‹_›
  refine ⟨cubicalChainModuleCone R H.symm m, ?_⟩
  have key := cubicalChainModuleDifferential_cone_add_cone_differential H.symm m
  rwa [hd, map_zero, add_zero, hε, zero_smul, sub_zero] at key

/-- **Homogeneous cycles of augmentation zero of a contractible space are boundaries**: a cycle of
cohomological degree `i`, of augmentation zero if `i = 0`, is the boundary of a chain of degree
`i - 1`. -/
theorem exists_mem_cubicalChainGrading_cubicalChainDifferential_eq [ContractibleSpace Y] {i : ℤ}
    {z : normalizedCubicalChainAlgebra Y R}
    (hz : z ∈ cubicalChainGrading Y R i) (hd : cubicalChainDifferential Y R z = 0)
    (hε : i = 0 → augment Y R (z 0) = 0) :
    ∃ w ∈ cubicalChainGrading Y R (i - 1), cubicalChainDifferential Y R w = z := by
  set e := cubicalChainModuleEquiv Y Unit R
  have hz' : e.symm z ∈ cubicalChainModuleGrading Y Unit R i :=
    mem_cubicalChainModuleGrading.2 (by rwa [e.apply_symm_apply])
  obtain ⟨n, hn⟩ := exists_cubicalChainModuleDifferential_eq_of_augmentation_eq_zero
    (G := Unit) (m := e.symm z)
    (by rw [← cubicalChainModuleEquiv_symm_differential, hd, map_zero])
    (by
      by_cases hi : i = 0
      · rw [cubicalChainModuleAugmentation_symm_cubicalChainModuleEquiv_eq_augment, hε hi]
      · exact cubicalChainModuleAugmentation_eq_zero_of_mem hi hz')
  -- The component of degree `i - 1` of a chain bounded by the homogeneous cycle also bounds it.
  refine ⟨e (DirectSum.decompose (cubicalChainModuleGrading Y Unit R) n (i - 1)),
    mem_cubicalChainModuleGrading.1 (SetLike.coe_mem _), ?_⟩
  rw [← cubicalChainModuleEquiv_differential, ← decompose_cubicalChainModuleDifferential, hn,
    DirectSum.decompose_of_mem_same _ hz', e.apply_symm_apply]

end Cone

section Monoid

variable {G : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G] {R : Type*} [CommRing R]

/-- On the chains of a topological monoid, the augmentation of the module of cubical chains is the
augmentation of the DG algebra of cubical chains, read through the equivalence of the two. -/
@[simp]
theorem cubicalChainModuleAugmentation_symm_cubicalChainModuleEquiv
    (a : normalizedCubicalChainAlgebra G R) :
    cubicalChainModuleAugmentation G G R ((cubicalChainModuleEquiv G G R).symm a) =
      cubicalChainAugmentation G R a := by
  rw [cubicalChainModuleAugmentation_symm_cubicalChainModuleEquiv_eq_augment,
    cubicalChainAugmentation_eq_augment]

/-- **The chains of a contractible topological monoid are quasi-isomorphic to the ground ring**:
the augmentation `C^□_*(G; R) → R` of the DG algebra of cubical chains induces a bijection on
cohomology. -/
theorem bijective_cohomologyMap_cubicalChainAugmentation [ContractibleSpace G] :
    Function.Bijective (cubicalChainAugmentation G R).cohomologyMap := by
  refine (cubicalChainAugmentation G R).bijective_cohomologyMap_iff_forall.2 fun a hda hea ↦ ?_
  obtain ⟨m, hm⟩ := exists_cubicalChainModuleDifferential_eq_of_augmentation_eq_zero
    (m := (cubicalChainModuleEquiv G G R).symm a)
    (by rw [← cubicalChainModuleEquiv_symm_differential, hda, map_zero])
    (by rw [cubicalChainModuleAugmentation_symm_cubicalChainModuleEquiv, hea])
  exact ⟨cubicalChainModuleEquiv G G R m, by
    rw [← cubicalChainModuleEquiv_differential, hm, LinearEquiv.apply_symm_apply]⟩

end Monoid

end TauCeti
