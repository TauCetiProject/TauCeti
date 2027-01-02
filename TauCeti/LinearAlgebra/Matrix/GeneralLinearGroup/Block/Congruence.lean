/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.upperTriangularCongruenceSubgroup`, `TauCeti.parahoricSubgroup`,
-- `TauCeti.unitriangularSubgroup`, and `Matrix.GeneralLinearGroup.map_surjective`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
-- `TauCeti.BlockTriangularGroup.diagBlocks` reads off the diagonal blocks, and
-- `TauCeti.sumIsRightLeviEquiv` splits them for two blocks.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic

/-!
# Two-depth block congruence subgroups and their Levi quotients

Let `R` be a commutative ring, `lev : m → α` a ranking of the indices of square matrices by a
linear order, and `J`, `K` ideals of `R`. The **block congruence subgroup**
`P_lev(J, K) ⊆ GL_m(R)` consists of the invertible matrices that are block upper triangular for
`lev` modulo `K` and block upper unitriangular for `lev` modulo `J`: the entries below the diagonal
blocks lie in `K ⊓ J`, and the diagonal blocks are congruent to identity matrices modulo `J`.

Over the valuation ring `O` of a nonarchimedean local field with uniformizer `ϖ`, and for
`c ≥ b ≥ 0`, `c ≥ 1`, these are the standard deep levels at `p` of the theory of ordinary parts:

* for the identity ranking of a linearly ordered `m`, `P_id(ϖ^b, ϖ^c)` is the Iwahori level
  `Iw(b, c)` of matrices upper triangular modulo `ϖ^c` with diagonal congruent to `1` modulo
  `ϖ^b` (`TauCeti.blockCongruenceSubgroup_id_eq_inf`);
* for the two blocks of `m ⊕ n` ranked by `Sum.isRight`, so that `g = (A B; C D)`,
  `P(ϖ^b, ϖ^c)` consists of the `g` with `C ≡ 0 mod ϖ^c` and `A ≡ 1`, `D ≡ 1 mod ϖ^b`
  (`TauCeti.mem_blockCongruenceSubgroup_isRight_iff`); for `m = n` it is the Siegel level
  `P(b, c)` of `GL_{2n}(O)`, and `P(0, 1)`, with `J = ⊤` and `K = (ϖ)`, is the Siegel
  parahoric.

The membership condition only involves `K ⊓ J`, so one may always assume `K ≤ J`
(`TauCeti.blockCongruenceSubgroup_inf_right`). Then reducing modulo `J` and reading off the
diagonal blocks is a homomorphism from `P_lev(⊤, K)` to the Levi factor
`∏ₐ GL {i // lev i = a} (R ⧸ J)` whose kernel is `P_lev(J, K)`. When `J` lies in the Jacobson
radical, for instance when `R` is local and `J` is proper, invertible matrices lift modulo `J`, so
it is surjective, and

`P_lev(⊤, K) ⧸ P_lev(J, K) ≃* ∏ₐ GL {i // lev i = a} (R ⧸ J)`.

For the two blocks of `m ⊕ n` this reads `P(⊤, K) ⧸ P(J, K) ≃* GL_m(R ⧸ J) × GL_n(R ⧸ J)`, the
diamond quotient `P(0, c) ⧸ P(b, c) ≃ GL_n(O ⧸ ϖ^b) × GL_n(O ⧸ ϖ^b)` of the Siegel levels.

## Main declarations

* `TauCeti.blockCongruenceSubgroup lev J K`: the subgroup `P_lev(J, K)` of `GL_m(R)`.
* `TauCeti.mem_blockCongruenceSubgroup_iff`: membership through the entries.
* `TauCeti.blockCongruenceSubgroup_mono`: the subgroups grow with both ideals.
* `TauCeti.finiteIndex_blockCongruenceSubgroup`: `P_lev(J, K)` has finite index when
  `R ⧸ (K ⊓ J)` is finite.
* `TauCeti.blockCongruenceSubgroup_top_left_eq_parahoricSubgroup`: `P_lev(⊤, K)` is the parahoric
  congruence subgroup `TauCeti.parahoricSubgroup` of the dual ranking.
* `TauCeti.blockCongruenceSubgroup_id_eq_inf`: the identity ranking gives the Iwahori levels.
* `TauCeti.BlockCongruenceSubgroup.exists_blockUDL`: the Iwahori decomposition of `P_lev(⊤, K)`
  for `K` in the Jacobson radical, as block upper unitriangular, block diagonal, and block lower
  unitriangular factors, the last one congruent to the identity modulo `K`.
* `TauCeti.BlockCongruenceSubgroup.exists_eq_unitriangular_mul_levi_mul_unitriangular`: the same
  decomposition in `GL_m(R)`, with factors in the block unitriangular and Levi subgroups.
* `TauCeti.mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup`: the block unitriangular
  elements of the image of a principal congruence subgroup, in terms of their entries.
* `TauCeti.diagGL_mul_mul_inv_mem_map_ker`: conjugation by a diagonal matrix maps the block
  upper unitriangular matrices of level `J` to matrices of level `J' J`, if the ratios of its
  entries between any two blocks are images of elements of an ideal `J'`.
* `TauCeti.mem_range_generalLinearGroupMap_iff_of_mem_unitriangularSubgroup`: a block unitriangular
  matrix lifts along a ring homomorphism exactly when its entries above the diagonal blocks do.
* `TauCeti.mem_range_generalLinearGroupMap_of_mul_mem_of_mem_leviSubgroup`: for a ring homomorphism
  `R → S`, if the product of a block diagonal and a block upper unitriangular matrix over `S` is in
  the image of `GL m R`, then so is the block diagonal factor.
* `TauCeti.BlockCongruenceSubgroup.diagBlocks`: the diagonal blocks modulo `J`, with kernel
  `P_lev(J, K)` (`TauCeti.BlockCongruenceSubgroup.ker_diagBlocks`), surjective for `J` in the
  Jacobson radical (`TauCeti.BlockCongruenceSubgroup.diagBlocks_surjective`).
* `TauCeti.BlockCongruenceSubgroup.quotientEquiv`: `P_lev(⊤, K) ⧸ P_lev(J, K)` is the Levi factor
  modulo `J`.
* `TauCeti.mem_blockCongruenceSubgroup_isRight_iff`: membership for two blocks, in terms of the
  blocks `A`, `C` and `D`.
* `TauCeti.BlockCongruenceSubgroup.sumQuotientEquiv`: for two blocks,
  `P(⊤, K) ⧸ P(J, K) ≃* GL_m(R ⧸ J) × GL_n(R ⧸ J)`.

## References

* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.13 (the Siegel levels `P(b, c)`).
* P. Allen, F. Calegari, A. Caraiani, T. Gee, D. Helm, B. Le Hung, J. Newton, P. Scholze,
  R. Taylor and J. Thorne, *Potential automorphy over CM fields*, Ann. of Math. 197 (2023), §5.1
  (the Iwahori levels `Iw(b, c)`).
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R]

section Ranking

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] (lev : m → α)

/-- The **block congruence subgroup** `P_lev(J, K)` of `GL_m(R)`: the invertible matrices that are
block upper triangular for the ranking `lev` modulo `K` and block upper unitriangular for `lev`
modulo `J`, that is, the intersection of the preimages of `blockTriangularGroup (R ⧸ K) lev` and of
`unitriangularSubgroup lev (R ⧸ J)` under reduction. -/
def blockCongruenceSubgroup (J K : Ideal R) : Subgroup (GL m R) :=
  (blockTriangularGroup (R ⧸ K) lev).comap (GeneralLinearGroup.map (Ideal.Quotient.mk K)) ⊓
    (unitriangularSubgroup lev (R ⧸ J)).comap (GeneralLinearGroup.map (Ideal.Quotient.mk J))

variable {lev} {J J' K K' : Ideal R}

/-- Membership in the block congruence subgroup `P_lev(J, K)`: the entries below the diagonal
blocks lie in `K ⊓ J`, and the diagonal blocks are congruent to identity matrices modulo `J`. -/
@[simp]
theorem mem_blockCongruenceSubgroup_iff {g : GL m R} :
    g ∈ blockCongruenceSubgroup lev J K ↔
      (∀ ⦃i j⦄, lev j < lev i → (g : Matrix m m R) i j ∈ K ⊓ J) ∧
        ∀ ⦃i j⦄, lev i = lev j → (g : Matrix m m R) i j - (1 : Matrix m m R) i j ∈ J := by
  simp only [blockCongruenceSubgroup, Subgroup.mem_inf, Subgroup.mem_comap,
    mem_blockTriangularGroup_iff, mem_unitriangularSubgroup, blockUnitriangular_iff,
    BlockTriangular, GeneralLinearGroup.map_apply, Ideal.Quotient.eq_zero_iff_mem,
    ← Matrix.map_one (Ideal.Quotient.mk J) (map_zero _) (map_one _), Matrix.map_apply,
    Ideal.Quotient.eq, Submodule.mem_inf]
  grind

/-- Membership in the block congruence subgroup `P_lev(J, K)` for `K ≤ J`: the entries below the
diagonal blocks lie in `K`, and the diagonal blocks are congruent to identity matrices modulo
`J`. -/
theorem mem_blockCongruenceSubgroup_iff_of_le (hKJ : K ≤ J) {g : GL m R} :
    g ∈ blockCongruenceSubgroup lev J K ↔
      (∀ ⦃i j⦄, lev j < lev i → (g : Matrix m m R) i j ∈ K) ∧
        ∀ ⦃i j⦄, lev i = lev j → (g : Matrix m m R) i j - (1 : Matrix m m R) i j ∈ J := by
  rw [mem_blockCongruenceSubgroup_iff, inf_eq_left.mpr hKJ]

/-- The block congruence subgroup only depends on `K` through `K ⊓ J`. -/
@[simp]
theorem blockCongruenceSubgroup_inf_right :
    blockCongruenceSubgroup lev J (K ⊓ J) = blockCongruenceSubgroup lev J K := by
  ext g
  simp only [mem_blockCongruenceSubgroup_iff, inf_assoc, inf_idem]

/-- The block congruence subgroup grows with both ideals. -/
theorem blockCongruenceSubgroup_mono (hJ : J ≤ J') (hK : K ≤ K') :
    blockCongruenceSubgroup lev J K ≤ blockCongruenceSubgroup lev J' K' := fun _ hg ↦ by
  rw [mem_blockCongruenceSubgroup_iff] at hg ⊢
  exact ⟨fun _ _ h ↦ inf_le_inf hK hJ (hg.1 h), fun _ _ h ↦ hJ (hg.2 h)⟩

/-- Modulo the unit ideal for the diagonal blocks, the block congruence subgroup is the parahoric
congruence subgroup of the dual ranking: the invertible matrices that are block upper triangular
for `lev` modulo `K`. -/
theorem blockCongruenceSubgroup_top_left_eq_parahoricSubgroup :
    blockCongruenceSubgroup lev ⊤ K = parahoricSubgroup (OrderDual.toDual ∘ lev) K := by
  ext g
  simp

/-- Modulo the unit ideal, every invertible matrix lies in the block congruence subgroup. -/
@[simp]
theorem blockCongruenceSubgroup_top_top : blockCongruenceSubgroup lev (⊤ : Ideal R) ⊤ = ⊤ := by
  ext g
  simp

/-- Every invertible block upper triangular matrix lies in `P_lev(⊤, K)`. -/
theorem blockTriangularGroup_le_blockCongruenceSubgroup :
    blockTriangularGroup R lev ≤ blockCongruenceSubgroup lev ⊤ K := fun _ hg ↦
  (mem_blockCongruenceSubgroup_iff_of_le le_top).mpr
    ⟨fun _ _ h ↦ by
      rw [mem_blockTriangularGroup_iff.mp hg h]
      exact zero_mem K, fun _ _ _ ↦ Submodule.mem_top⟩

/-- Every block upper unitriangular matrix lies in `P_lev(J, K)`, for all ideals `J` and `K`. -/
theorem unitriangularSubgroup_le_blockCongruenceSubgroup :
    unitriangularSubgroup lev R ≤ blockCongruenceSubgroup lev J K := fun g hg ↦ by
  rw [mem_unitriangularSubgroup] at hg
  rw [mem_blockCongruenceSubgroup_iff]
  exact ⟨fun i j h ↦ by simp [hg.blockTriangular h],
    fun i j h ↦ by simp [hg.apply_of_eq h]⟩

/-- For `K ≤ J`, the block lower unitriangular elements of `P_lev(⊤, K)` lie in `P_lev(J, K)`:
their entries below the diagonal blocks lie in `K`, and their diagonal blocks are identity
matrices. -/
theorem unitriangularSubgroup_toDual_inf_le_blockCongruenceSubgroup (hKJ : K ≤ J) :
    unitriangularSubgroup (OrderDual.toDual ∘ lev) R ⊓ blockCongruenceSubgroup lev ⊤ K ≤
      blockCongruenceSubgroup lev J K := fun g hg ↦ by
  obtain ⟨hN, hNK⟩ := Subgroup.mem_inf.mp hg
  rw [mem_unitriangularSubgroup] at hN
  rw [mem_blockCongruenceSubgroup_iff_of_le le_top] at hNK
  rw [mem_blockCongruenceSubgroup_iff_of_le hKJ]
  exact ⟨hNK.1, fun i j h ↦ by simp [hN.apply_of_eq (congrArg OrderDual.toDual h)]⟩

/-- The principal congruence subgroup modulo `K ⊓ J` is contained in the block congruence
subgroup `P_lev(J, K)`. -/
theorem ker_map_quotientMk_le_blockCongruenceSubgroup :
    (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (K ⊓ J))).ker ≤
      blockCongruenceSubgroup lev J K := by
  intro g hg
  have hgij := (GeneralLinearGroup.mem_ker_map_quotientMk_iff (K ⊓ J)).mp hg
  rw [mem_blockCongruenceSubgroup_iff]
  refine ⟨fun i j h ↦ ?_, fun i j _ ↦ (hgij i j).2⟩
  exact GeneralLinearGroup.apply_mem_of_mem_ker_map_quotientMk hg (ne_of_apply_ne lev h.ne')

/-- The block congruence subgroup `P_lev(J, K)` has finite index in `GL_m(R)` when `R ⧸ (K ⊓ J)` is
finite. -/
instance finiteIndex_blockCongruenceSubgroup [Finite (R ⧸ K ⊓ J)] :
    (blockCongruenceSubgroup lev J K).FiniteIndex :=
  Subgroup.finiteIndex_of_le ker_map_quotientMk_le_blockCongruenceSubgroup

/-! ### The diagonal blocks modulo `J` -/

namespace BlockCongruenceSubgroup

/-- For `K ≤ J`, the reduction modulo `J` of an element of `P_lev(⊤, K)` is block upper triangular
for `lev`. -/
theorem blockTriangular_map_mk (hKJ : K ≤ J) {g : GL m R}
    (hg : g ∈ blockCongruenceSubgroup lev ⊤ K) :
    ((g : Matrix m m R).map (Ideal.Quotient.mk J)).BlockTriangular lev := fun i j h ↦ by
  simpa [Ideal.Quotient.eq_zero_iff_mem] using
    hKJ ((mem_blockCongruenceSubgroup_iff_of_le le_top).mp hg |>.1 h)

/-- For `K ≤ J`, reduction modulo `J` maps `P_lev(⊤, K)` into the block triangular matrices over
`R ⧸ J`. -/
private theorem map_mem_blockTriangularGroup (hKJ : K ≤ J)
    (g : blockCongruenceSubgroup lev ⊤ K) :
    GeneralLinearGroup.map (Ideal.Quotient.mk J) (g : GL m R) ∈
      blockTriangularGroup (R ⧸ J) lev :=
  mem_blockTriangularGroup_iff.mpr (blockTriangular_map_mk hKJ g.property)

variable (lev) in
/-- The **diagonal blocks modulo `J`** of an element of `P_lev(⊤, K)`, for `K ≤ J`: the projection
onto the Levi factor `∏ₐ GL {i // lev i = a} (R ⧸ J)`, through reduction modulo `J`. -/
def diagBlocks (hKJ : K ≤ J) :
    blockCongruenceSubgroup lev ⊤ K →* ((a : α) → GL {i // lev i = a} (R ⧸ J)) :=
  (BlockTriangularGroup.diagBlocks (R ⧸ J) lev).comp
    (((GeneralLinearGroup.map (Ideal.Quotient.mk J)).domRestrict
      (blockCongruenceSubgroup lev ⊤ K)).codRestrict _ fun g ↦ by
        simpa only [MonoidHom.domRestrict_apply] using map_mem_blockTriangularGroup hKJ g)

/-- The diagonal block `a` modulo `J` is the diagonal block `a`, reduced modulo `J`. -/
@[simp]
theorem coe_diagBlocks_apply (hKJ : K ≤ J) (g : blockCongruenceSubgroup lev ⊤ K) (a : α) :
    (diagBlocks lev hKJ g a : Matrix {i // lev i = a} {i // lev i = a} (R ⧸ J)) =
      (((g : GL m R) : Matrix m m R).toSquareBlock lev a).map (Ideal.Quotient.mk J) := by
  rw [diagBlocks, MonoidHom.comp_apply, BlockTriangularGroup.diagBlocks_apply,
    BlockTriangularGroup.coe_diagBlock]
  ext i j
  simp [toSquareBlock_def]

/-- The kernel of the diagonal blocks modulo `J` is `P_lev(J, K)`. -/
theorem ker_diagBlocks (hKJ : K ≤ J) :
    (diagBlocks lev hKJ).ker =
      (blockCongruenceSubgroup lev J K).subgroupOf (blockCongruenceSubgroup lev ⊤ K) := by
  ext g
  have hg := (mem_blockCongruenceSubgroup_iff_of_le le_top).mp g.property
  rw [diagBlocks, MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
    BlockTriangularGroup.mem_ker_diagBlocks_iff, Subgroup.mem_subgroupOf,
    mem_blockCongruenceSubgroup_iff_of_le hKJ]
  simp only [MonoidHom.codRestrict_apply, MonoidHom.domRestrict_apply,
    GeneralLinearGroup.map_apply,
    ← Matrix.map_one (Ideal.Quotient.mk J) (map_zero _) (map_one _), Matrix.map_apply,
    Ideal.Quotient.eq]
  exact ⟨fun h ↦ ⟨hg.1, h⟩, fun h ↦ h.2⟩

/-- For `K ≤ J`, the block congruence subgroup `P_lev(J, K)` is normal in `P_lev(⊤, K)`. -/
theorem normal_subgroupOf (hKJ : K ≤ J) :
    ((blockCongruenceSubgroup lev J K).subgroupOf (blockCongruenceSubgroup lev ⊤ K)).Normal :=
  ker_diagBlocks (lev := lev) hKJ ▸ (diagBlocks lev hKJ).normal_ker

/-- If `J` lies in the Jacobson radical, the diagonal blocks modulo `J` are arbitrary: every
element of the Levi factor over `R ⧸ J` is the diagonal blocks modulo `J` of some element of
`P_lev(⊤, K)`. -/
theorem diagBlocks_surjective (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R) :
    Function.Surjective (diagBlocks lev hKJ) := by
  have := isLocalHom_of_le_jacobson hJ
  intro h
  choose l hl using fun a ↦
    GeneralLinearGroup.map_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective (h a)
  set x := BlockTriangularGroup.blockDiagonalHom R lev l
  have hx : (x : GL m R) ∈ blockCongruenceSubgroup lev ⊤ K :=
    blockTriangularGroup_le_blockCongruenceSubgroup x.property
  refine ⟨⟨x, hx⟩, funext fun a ↦ Units.ext ?_⟩
  have hxa := congrFun (BlockTriangularGroup.diagBlocks_blockDiagonalHom l) a
  rw [BlockTriangularGroup.diagBlocks_apply] at hxa
  rw [coe_diagBlocks_apply, ← hl a, ← hxa]
  ext i j
  simp [x]

/-- If `K ≤ J` and `J` lies in the Jacobson radical, the diagonal blocks modulo `J` identify the
quotient of `P_lev(⊤, K)` by `P_lev(J, K)` with the Levi factor `∏ₐ GL {i // lev i = a} (R ⧸ J)`.
The normality of `P_lev(J, K)` is `TauCeti.BlockCongruenceSubgroup.normal_subgroupOf`. -/
noncomputable def quotientEquiv (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R)
    [((blockCongruenceSubgroup lev J K).subgroupOf (blockCongruenceSubgroup lev ⊤ K)).Normal] :
    blockCongruenceSubgroup lev ⊤ K ⧸
        (blockCongruenceSubgroup lev J K).subgroupOf (blockCongruenceSubgroup lev ⊤ K) ≃*
      ((a : α) → GL {i // lev i = a} (R ⧸ J)) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_diagBlocks hKJ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (diagBlocks_surjective hKJ hJ))

/-- The identification of the quotient sends a class to the diagonal blocks modulo `J` of a
representative. -/
@[simp]
theorem quotientEquiv_mk (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R)
    [((blockCongruenceSubgroup lev J K).subgroupOf (blockCongruenceSubgroup lev ⊤ K)).Normal]
    (g : blockCongruenceSubgroup lev ⊤ K) :
    quotientEquiv hKJ hJ (g : blockCongruenceSubgroup lev ⊤ K ⧸
        (blockCongruenceSubgroup lev J K).subgroupOf (blockCongruenceSubgroup lev ⊤ K)) =
      diagBlocks lev hKJ g :=
  (rfl)

end BlockCongruenceSubgroup

open BlockCongruenceSubgroup in
/-- If `K ≤ J` and `J` lies in the Jacobson radical, the index of `P_lev(J, K)` in `P_lev(⊤, K)` is
the order of the Levi factor `∏ₐ GL {i // lev i = a} (R ⧸ J)`. -/
theorem relIndex_blockCongruenceSubgroup (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R) :
    (blockCongruenceSubgroup lev J K).relIndex (blockCongruenceSubgroup lev ⊤ K) =
      Nat.card ((a : α) → GL {i // lev i = a} (R ⧸ J)) := by
  rw [Subgroup.relIndex, ← ker_diagBlocks hKJ, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (diagBlocks_surjective hKJ hJ), Subgroup.card_top]

/-! ### The Iwahori decomposition -/

namespace BlockCongruenceSubgroup

/-- **Iwahori decomposition of `P_lev(⊤, K)`.** If `K` lies in the Jacobson radical, every element
of `P_lev(⊤, K)` is a product `U * D * N` of a block upper unitriangular matrix `U`, a block
diagonal matrix `D` with unit determinant, and a block lower unitriangular matrix `N` whose entries
below the diagonal blocks lie in `K`. For the identity ranking, this refines the two-factor
Iwahori factorization `TauCeti.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul`. -/
theorem exists_blockUDL (hK : K ≤ Ring.jacobson R) {q : GL m R}
    (hq : q ∈ blockCongruenceSubgroup lev ⊤ K) :
    ∃ U D N : Matrix m m R, U.BlockUnitriangular lev ∧ D.BlockTriangular lev ∧
      D.BlockTriangular (OrderDual.toDual ∘ lev) ∧ N.BlockUnitriangular (OrderDual.toDual ∘ lev) ∧
      (∀ ⦃i j⦄, lev j < lev i → N i j ∈ K) ∧ IsUnit D.det ∧ (q : Matrix m m R) = U * D * N := by
  have := isLocalHom_of_le_jacobson hK
  set f := (Ideal.Quotient.mk K).mapMatrix (m := m)
  -- Modulo `K`, `q` is block upper triangular for `lev`, with unit determinant.
  have hqK : (f q).BlockTriangular lev := blockTriangular_map_mk le_rfl hq
  have hqdet : IsUnit (f q).det := by
    rw [← RingHom.map_det]
    exact (isUnits_det_units q).map _
  -- The ranking `toDual ∘ toDual ∘ lev` orders blocks as `lev` does.
  have hlt {i j : m} :
      (OrderDual.toDual ∘ OrderDual.toDual ∘ lev) j <
        (OrderDual.toDual ∘ OrderDual.toDual ∘ lev) i ↔ lev j < lev i :=
    OrderDual.toDual_lt_toDual.trans OrderDual.toDual_lt_toDual
  -- The block `LDU` factorization for the dual ranking is a `UDN` factorization for `lev`. Its
  -- trailing blocks are units modulo `K`, hence units, since `K` is in the Jacobson radical.
  obtain ⟨U, D, N, hU, hD, hD', hN, hUDN⟩ :=
    exists_blockLDU (b := OrderDual.toDual ∘ lev) (q : Matrix m m R) fun i ↦ by
      refine isUnit_of_map_unit (Ideal.Quotient.mk K) _ ?_
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← map_toSquareBlockProp]
      exact BlockTriangular.isUnit_det_toSquareBlockProp_of_toDual
        (b := OrderDual.toDual ∘ lev) (fun _ _ h ↦ hqK (hlt.mp h)) hqdet
        fun _ _ h₁ h₂ ↦ h₁.trans_lt h₂
  have hU' : U.BlockUnitriangular lev := blockUnitriangular_iff.mpr
    ⟨fun _ _ h ↦ hU.blockTriangular (hlt.mpr h), fun _ _ h ↦ hU.apply_of_eq (by simp [h])⟩
  have hDlev : D.BlockTriangular lev := fun _ _ h ↦ hD' (hlt.mpr h)
  have hDdet : IsUnit D.det := by
    have := isUnits_det_units q
    rwa [hUDN, det_mul, det_mul, hU'.det_eq_one, hN.det_eq_one, one_mul, mul_one] at this
  refine ⟨U, D, N, hU', hDlev, hD, hN, fun i j hij ↦ ?_, hDdet, hUDN⟩
  -- Modulo `K`, `N = (U * D)⁻¹ * q` is block upper triangular for `lev`.
  have hX : (f (U * D)).BlockTriangular lev := by
    rw [map_mul]
    exact (hU'.map (Ideal.Quotient.mk K)).blockTriangular.mul fun _ _ h ↦ by simp [f, hDlev h]
  have hXdet : IsUnit (f (U * D)).det := by
    rw [← RingHom.map_det, det_mul, hU'.det_eq_one, one_mul]
    exact hDdet.map _
  have hfN : f N = (f (U * D))⁻¹ * f q := by
    rw [hUDN, map_mul (f := f) (U * D), nonsing_inv_mul_cancel_left _ _ hXdet]
  let := (f (U * D)).invertibleOfIsUnitDet hXdet
  have hNij := congrFun (congrFun hfN i) j
  rw [((blockTriangular_inv_of_blockTriangular hX).mul hqK) hij] at hNij
  simpa [f, Ideal.Quotient.eq_zero_iff_mem] using hNij

/-- **Iwahori decomposition of `P_lev(⊤, K)` in `GL_m(R)`.** If `K` lies in the Jacobson radical,
every element of `P_lev(⊤, K)` is a product `u * d * n` with `u` block upper unitriangular, `d` in
the block diagonal Levi subgroup and `n ∈ P_lev(⊤, K)` block lower unitriangular. This is
`TauCeti.BlockCongruenceSubgroup.exists_blockUDL` with the factors in subgroups of `GL_m(R)`. -/
theorem exists_eq_unitriangular_mul_levi_mul_unitriangular (hK : K ≤ Ring.jacobson R)
    {q : GL m R} (hq : q ∈ blockCongruenceSubgroup lev ⊤ K) :
    ∃ u ∈ unitriangularSubgroup lev R, ∃ d ∈ leviSubgroup lev R,
      ∃ n ∈ unitriangularSubgroup (OrderDual.toDual ∘ lev) R ⊓ blockCongruenceSubgroup lev ⊤ K,
        q = u * d * n := by
  obtain ⟨U, D, N, hU, hD, hD', hN, hNK, hDdet, hUDN⟩ := exists_blockUDL hK hq
  refine ⟨GeneralLinearGroup.mk'' U hU.isUnit_det, by
    rwa [mem_unitriangularSubgroup, GeneralLinearGroup.val_mk''],
    GeneralLinearGroup.mk'' D hDdet, (mem_leviSubgroup lev).mpr fun i j hij ↦ ?_,
    GeneralLinearGroup.mk'' N hN.isUnit_det, Subgroup.mem_inf.mpr ⟨by
      rwa [mem_unitriangularSubgroup, GeneralLinearGroup.val_mk''],
      (mem_blockCongruenceSubgroup_iff_of_le le_top).mpr
        ⟨fun _ _ h ↦ hNK h, fun _ _ _ ↦ Submodule.mem_top⟩⟩, Units.ext ?_⟩
  · rw [GeneralLinearGroup.val_mk'']
    exact hij.lt_or_gt.elim (fun h ↦ hD' (OrderDual.toDual_lt_toDual.mpr h)) fun h ↦ hD h
  · simpa only [Units.val_mul, GeneralLinearGroup.val_mk''] using hUDN

end BlockCongruenceSubgroup

/-- Let `S` be an `R`-algebra. A block unitriangular matrix over `S` lies in the image of the
principal congruence subgroup of level `J` of `GL_m(R)` if and only if its entries above the
diagonal blocks lie in the image of `J`. -/
theorem mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup {S : Type*}
    [CommRing S] [Algebra R S] {u : GL m S} (hu : u ∈ unitriangularSubgroup lev S) :
    u ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk J)).ker.map
        (GeneralLinearGroup.map (algebraMap R S)) ↔
      ∀ ⦃i j⦄, lev i < lev j → u i j ∈ algebraMap R S '' J := by
  constructor
  · rintro ⟨g, hg, rfl⟩ i j hij
    exact ⟨_, GeneralLinearGroup.apply_mem_of_mem_ker_map_quotientMk hg (ne_of_apply_ne lev hij.ne),
      (GeneralLinearGroup.map_apply _ i j g).symm⟩
  · intro h
    choose! x hxJ hx using fun i j ↦ @h i j
    let g : GL m R := BlockTriangularGroup.blockUnipotentGL (b := lev) fun p ↦ x p.val.1 p.val.2
    refine ⟨g, (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).2 fun i j ↦ ?_,
      Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    · obtain rfl | hij := eq_or_ne i j
      · simp [g]
      · by_cases h : lev i < lev j
        · simpa [g, hij, h] using hxJ i j h
        · simp [g, hij, h]
    · rw [GeneralLinearGroup.map_apply]
      by_cases h : lev i < lev j
      · simp [g, h, ne_of_apply_ne lev h.ne, hx i j h]
      · rw [blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 hu) i j
          (not_lt.1 h)]
        obtain rfl | hij := eq_or_ne i j
        · simp [g]
        · simp [g, hij, h]

/-- Let `S` be an `R`-algebra, and suppose that the ratios `c i / c j` with `lev i < lev j` are
images of elements of an ideal `J'` of `R`. Then conjugation by the diagonal matrix of `c` maps the
block unitriangular matrices of level `J` to matrices of level `J' J`. -/
theorem diagGL_mul_mul_inv_mem_map_ker {S : Type*} [CommRing S] [Algebra R S] {c : m → Sˣ}
    (hc : ∀ ⦃i j⦄, lev i < lev j → (c i : S) * ((c j)⁻¹ : Sˣ) ∈ algebraMap R S '' J') {u : GL m S}
    (hu : u ∈ unitriangularSubgroup lev S)
    (huJ : u ∈ (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk J)).ker.map
      (GeneralLinearGroup.map (algebraMap R S))) :
    GeneralLinearGroup.diagonal c * u * (GeneralLinearGroup.diagonal c)⁻¹ ∈
      (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (J' * J))).ker.map
        (GeneralLinearGroup.map (algebraMap R S)) := by
  refine (mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup
    (diagGL_mul_mul_inv_mem_unitriangularSubgroup c hu)).2 fun i j hij ↦ ?_
  obtain ⟨x, hx, hxu⟩ := (mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup hu).1 huJ hij
  obtain ⟨y, hy, hyc⟩ := hc hij
  exact ⟨y * x, Ideal.mul_mem_mul hy hx, by
    rw [map_mul, hxu, hyc, diagGL_mul_mul_inv_apply, mul_right_comm]⟩

/-- Let `f : R → S` be a ring homomorphism. A block unitriangular matrix over `S` is the image of an
invertible matrix over `R` if and only if its entries above the diagonal blocks lie in the image of
`f`. -/
theorem mem_range_generalLinearGroupMap_iff_of_mem_unitriangularSubgroup {S : Type*}
    [CommRing S] {f : R →+* S} {u : GL m S} (hu : u ∈ unitriangularSubgroup lev S) :
    u ∈ (GeneralLinearGroup.map (n := m) f).range ↔ ∀ ⦃i j⦄, lev i < lev j → u i j ∈ f.range := by
  let := f.toAlgebra
  have hker : (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk (⊤ : Ideal R))).ker = ⊤ :=
    eq_top_iff.2 fun g _ ↦ (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).2 fun _ _ ↦ trivial
  have key := mem_map_ker_map_quotientMk_iff_of_mem_unitriangularSubgroup (J := (⊤ : Ideal R)) hu
  rw [hker, ← MonoidHom.range_eq_map] at key
  simpa [RingHom.algebraMap_toAlgebra] using key

/-- Let `f : R → S` be a ring homomorphism, `g` a block diagonal and `u` a block upper unitriangular
matrix over `S`. If `g * u` is the image of an invertible matrix over `R`, then so is `g`. -/
theorem mem_range_generalLinearGroupMap_of_mul_mem_of_mem_leviSubgroup {S : Type*} [CommRing S]
    {f : R →+* S} {g u : GL m S} (hg : g ∈ leviSubgroup lev S)
    (hu : u ∈ unitriangularSubgroup lev S)
    (h : g * u ∈ (GeneralLinearGroup.map (n := m) f).range) :
    g ∈ (GeneralLinearGroup.map (n := m) f).range := by
  obtain ⟨p, hp⟩ := h
  let q : blockTriangularGroup S lev :=
    Subgroup.inclusion leviSubgroup_le_blockTriangularGroup ⟨g, hg⟩ *
      ⟨u, unitriangularSubgroup_le_blockTriangularGroup lev hu⟩
  have hq : leviProjection lev S q = ⟨g, hg⟩ := by
    rw [map_mul, leviProjection_inclusion, (leviProjection_eq_one_iff _).2 hu, mul_one]
  have hqp : ((q⁻¹ : blockTriangularGroup S lev) : GL m S) = GeneralLinearGroup.map f p⁻¹ := by
    rw [map_inv, hp, Subgroup.coe_inv, Subgroup.coe_mul, Subgroup.coe_inclusion]
  -- `g⁻¹` is the block diagonal part of the image of `p⁻¹`, so the entries of `u = g⁻¹ (g u)` are
  -- in the image of `f`, and `u` lifts to an invertible matrix over `R`.
  have hgi (i j : m) : (g⁻¹ : GL m S).val i j ∈ f.range := by
    have hgq : (g⁻¹ : GL m S) = leviProjection lev S q⁻¹ := by
      rw [map_inv, hq, Subgroup.coe_inv]
    rw [hgq, coe_leviProjection, blockDiagonalPart_apply, hqp]
    split_ifs
    · exact ⟨_, (GeneralLinearGroup.map_apply f i j p⁻¹).symm⟩
    · exact zero_mem _
  have hui (i j : m) : u.val i j ∈ f.range := by
    rw [← inv_mul_cancel_left g u, ← hp, Units.val_mul, Matrix.mul_apply]
    exact sum_mem fun k _ ↦ mul_mem (hgi i k)
      ⟨_, (GeneralLinearGroup.map_apply f k j p).symm⟩
  obtain ⟨v, hv⟩ := (mem_range_generalLinearGroupMap_iff_of_mem_unitriangularSubgroup hu).2
    fun i j _ ↦ hui i j
  exact ⟨p * v⁻¹, by rw [map_mul, map_inv, hp, hv, mul_inv_cancel_right]⟩

end Ranking

/-! ### The Iwahori levels -/

section Iwahori

variable {m : Type*} [Fintype m] [LinearOrder m] {J K : Ideal R}

/-- For the identity ranking of a linearly ordered index type, the block congruence subgroup
`P_id(J, K)` is the Iwahori level: the invertible matrices that are upper triangular modulo `K`
and upper unitriangular modulo `J`. -/
theorem blockCongruenceSubgroup_id_eq_inf :
    blockCongruenceSubgroup (id : m → m) J K =
      upperTriangularCongruenceSubgroup m K ⊓ upperUnitriangularCongruenceSubgroup m J := by
  ext g
  simp only [mem_blockCongruenceSubgroup_iff, id, Submodule.mem_inf, Subgroup.mem_inf,
    mem_upperTriangularCongruenceSubgroup_iff, mem_upperUnitriangularCongruenceSubgroup_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i j h ↦ (h₁ h).1, fun i j h ↦ (h₁ h).2, fun i ↦ by simpa using h₂ (rfl : i = i)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun i j h ↦ ⟨h₁ h, h₂ h⟩, fun i j h ↦ ?_⟩
    subst h
    simpa using h₃ i

end Iwahori

/-! ### Two blocks -/

section Sum

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {J K : Ideal R}

/-- Membership in the block congruence subgroup of `m ⊕ n` ranked by `Sum.isRight`, for `K ≤ J`:
writing `g = (A B; C D)` in blocks, `C ≡ 0` modulo `K`, and `A ≡ 1`, `D ≡ 1` modulo `J`. -/
theorem mem_blockCongruenceSubgroup_isRight_iff (hKJ : K ≤ J) {g : GL (m ⊕ n) R} :
    g ∈ blockCongruenceSubgroup Sum.isRight J K ↔
      (∀ i j, (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ i j ∈ K) ∧
        (∀ i j, ((g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ - 1) i j ∈ J) ∧
          ∀ i j, ((g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ - 1) i j ∈ J := by
  rw [mem_blockCongruenceSubgroup_iff_of_le hKJ]
  simp [Sum.forall, toBlocks₁₁, toBlocks₂₁, toBlocks₂₂, Matrix.one_apply]

namespace BlockCongruenceSubgroup

/-- The **diagonal blocks modulo `J`** for the two blocks of `m ⊕ n`, for `K ≤ J`: the
homomorphism `P(⊤, K) →* GL_m(R ⧸ J) × GL_n(R ⧸ J)` sending `(A B; C D)` to `A` and `D` modulo
`J`. -/
def sumDiagBlocks (hKJ : K ≤ J) :
    blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) ⊤ K →* GL m (R ⧸ J) × GL n (R ⧸ J) :=
  (sumIsRightLeviEquiv m n (R ⧸ J) : _ →* GL m (R ⧸ J) × GL n (R ⧸ J)).comp
    (diagBlocks Sum.isRight hKJ)

/-- The first component of `sumDiagBlocks` is the upper-left block, reduced modulo `J`. -/
@[simp]
theorem coe_sumDiagBlocks_fst (hKJ : K ≤ J)
    (g : blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) ⊤ K) :
    ((sumDiagBlocks hKJ g).1 : Matrix m m (R ⧸ J)) =
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁.map (Ideal.Quotient.mk J) := by
  ext i j
  simp [sumDiagBlocks, toSquareBlock_def, toBlocks₁₁]

/-- The second component of `sumDiagBlocks` is the lower-right block, reduced modulo `J`. -/
@[simp]
theorem coe_sumDiagBlocks_snd (hKJ : K ≤ J)
    (g : blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) ⊤ K) :
    ((sumDiagBlocks hKJ g).2 : Matrix n n (R ⧸ J)) =
      ((g : GL (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂.map (Ideal.Quotient.mk J) := by
  ext i j
  simp [sumDiagBlocks, toSquareBlock_def, toBlocks₂₂]

/-- The kernel of `sumDiagBlocks` is `P(J, K)`. -/
theorem ker_sumDiagBlocks (hKJ : K ≤ J) :
    (sumDiagBlocks (m := m) (n := n) hKJ).ker =
      (blockCongruenceSubgroup Sum.isRight J K).subgroupOf
        (blockCongruenceSubgroup Sum.isRight ⊤ K) := by
  rw [sumDiagBlocks, MonoidHom.ker_mulEquiv_comp, ker_diagBlocks]

/-- If `J` lies in the Jacobson radical, `sumDiagBlocks` is surjective. -/
theorem sumDiagBlocks_surjective (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R) :
    Function.Surjective (sumDiagBlocks (m := m) (n := n) hKJ) :=
  (sumIsRightLeviEquiv m n (R ⧸ J)).surjective.comp (diagBlocks_surjective hKJ hJ)

/-- If `K ≤ J` and `J` lies in the Jacobson radical, the upper-left and lower-right blocks modulo
`J` identify the quotient of `P(⊤, K)` by `P(J, K)` with `GL_m(R ⧸ J) × GL_n(R ⧸ J)`. For `m = n`,
`J = 𝔭 ^ b` and `K = 𝔭 ^ c` this is the diamond quotient `P(0, c) ⧸ P(b, c)` of the Siegel
levels. -/
noncomputable def sumQuotientEquiv (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R)
    [((blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) J K).subgroupOf
      (blockCongruenceSubgroup Sum.isRight ⊤ K)).Normal] :
    blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) ⊤ K ⧸
        (blockCongruenceSubgroup Sum.isRight J K).subgroupOf
          (blockCongruenceSubgroup Sum.isRight ⊤ K) ≃*
      GL m (R ⧸ J) × GL n (R ⧸ J) :=
  (quotientEquiv hKJ hJ).trans (sumIsRightLeviEquiv m n (R ⧸ J))

/-- The identification of the quotient sends a class to the upper-left and lower-right blocks
modulo `J` of a representative. -/
@[simp]
theorem sumQuotientEquiv_mk (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R)
    [((blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) J K).subgroupOf
      (blockCongruenceSubgroup Sum.isRight ⊤ K)).Normal]
    (g : blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) ⊤ K) :
    sumQuotientEquiv hKJ hJ (g : blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) ⊤ K ⧸
        (blockCongruenceSubgroup Sum.isRight J K).subgroupOf
          (blockCongruenceSubgroup Sum.isRight ⊤ K)) =
      sumDiagBlocks hKJ g :=
  (rfl)

end BlockCongruenceSubgroup

open BlockCongruenceSubgroup in
/-- If `K ≤ J` and `J` lies in the Jacobson radical, the index of `P(J, K)` in `P(⊤, K)` for the two
blocks of `m ⊕ n` is `#GL_m(R ⧸ J) · #GL_n(R ⧸ J)`. -/
theorem relIndex_blockCongruenceSubgroup_isRight (hKJ : K ≤ J) (hJ : J ≤ Ring.jacobson R) :
    (blockCongruenceSubgroup (Sum.isRight : m ⊕ n → Bool) J K).relIndex
        (blockCongruenceSubgroup Sum.isRight ⊤ K) =
      Nat.card (GL m (R ⧸ J)) * Nat.card (GL n (R ⧸ J)) := by
  rw [Subgroup.relIndex, ← ker_sumDiagBlocks hKJ, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (sumDiagBlocks_surjective hKJ hJ), Subgroup.card_top,
    Nat.card_prod]

end Sum

end TauCeti
