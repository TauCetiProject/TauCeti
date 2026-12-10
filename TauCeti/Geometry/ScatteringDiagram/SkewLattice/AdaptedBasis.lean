/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import TauCeti.Algebra.Lie.Graded.ChangeDegree
public import TauCeti.Algebra.PositiveDegrees.Cone
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.Ray
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic

import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.PositiveDegrees.Basis
import TauCeti.Algebra.PositiveDegrees.Grading
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Adapted bases of a skew lattice datum

An adapted basis for a `TauCeti.SkewLatticeDatum` consists of a `ℤ`-basis `e` of `N`, a subset
`I_uf ⊆ I` whose image spans `N_uf`, and positive natural multipliers `(d_i)_{i ∈ I}` such that
`d_i • e_i` span `N°`. Both `I_uf` and `d_i` are uniquely determined by the underlying basis `e`
(`e_i ∈ N_uf ↔ i ∈ I_uf` and `d_i = κ(e_i)`), giving extensionality on `basis` alone.

An adapted basis induces `ℤ`-bases on `N_uf` and `N°`. The basis of `N°` has a dual basis on
`M° = Hom(N°, ℤ)`. The vectors `(e_i)_{i ∈ I_uf}` generate the positive monoid `N_B^+`, with its
`PositiveDegrees` structure and corresponding lattice-rational cone in `ℝ ⊗[ℤ] N`. These identify
the completed Baker–Campbell–Hausdorff groups via `TauCeti.PositiveDegrees.changeDegreeEquiv`.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1.1.
* T. Nakanishi, *Cluster algebras and scattering diagrams*, MSJ Memoirs 41, Mathematical
  Society of Japan, 2023, §§1–3.
-/

public section

noncomputable section

open scoped TensorProduct

universe u

namespace TauCeti.SkewLatticeDatum

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]

/-- A `ℤ`-basis of `N` adapted to the unfrozen sublattice `N_uf` and dual sublattice `N°` of a
`SkewLatticeDatum`. -/
structure AdaptedBasis (d : SkewLatticeDatum N) (I : Type*) where
  /-- The underlying `ℤ`-basis of `N`. -/
  basis : Module.Basis I ℤ N
  /-- The index subset of unfrozen basis vectors. -/
  unfrozenIndex : Set I
  /-- The unfrozen basis vectors span `N_uf`. -/
  span_unfrozen : Submodule.span ℤ (basis '' unfrozenIndex) = d.unfrozen
  /-- Positive integer multipliers scaling the basis vectors to a basis of `N°`. -/
  weight : I → ℕ
  /-- Positivity of the multipliers `weight`. -/
  weight_pos : ∀ i, 0 < weight i
  /-- The rescaled basis vectors `(weight i) • (basis i)` span `N°`. -/
  span_dualSublattice :
    Submodule.span ℤ (Set.range fun i ↦ weight i • basis i) = d.dualSublattice

namespace AdaptedBasis

variable {d : SkewLatticeDatum N} {I : Type*} (B : d.AdaptedBasis I)

include B in
/-- The index type of an adapted basis is finite. -/
theorem finite_index : Finite I :=
  Module.Finite.finite_basis B.basis

/-- A vector lies in `N_uf` if and only if its support in `B.basis` lies in `B.unfrozenIndex`. -/
theorem mem_unfrozen_iff {n : N} :
    n ∈ d.unfrozen ↔ ∀ i, B.basis.repr n i ≠ 0 → i ∈ B.unfrozenIndex := by
  rw [← B.span_unfrozen, B.basis.mem_span_image]
  simp [Set.subset_def]

/-- A basis vector `B.basis i` lies in `N_uf` if and only if `i ∈ B.unfrozenIndex`. -/
@[simp]
theorem basis_mem_unfrozen_iff (i : I) : B.basis i ∈ d.unfrozen ↔ i ∈ B.unfrozenIndex := by
  rw [← B.span_unfrozen]
  exact B.basis.self_mem_span_image

/-- A rescaled basis vector `B.weight i • B.basis i` lies in `N°`. -/
@[simp]
theorem weight_smul_basis_mem (i : I) : B.weight i • B.basis i ∈ d.dualSublattice := by
  rw [← B.span_dualSublattice]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The `ℤ`-basis of `N_uf` formed by the unfrozen vectors of `B`. -/
def unfrozenBasis : Module.Basis B.unfrozenIndex ℤ d.unfrozen :=
  have hli : LinearIndependent ℤ (fun i : B.unfrozenIndex ↦ B.basis i.val) :=
    B.basis.linearIndependent.comp _ Subtype.val_injective
  have hspan :
      Submodule.span ℤ (Set.range fun i : B.unfrozenIndex ↦ B.basis i.val) = d.unfrozen := by
    rw [← B.span_unfrozen]
    congr 1
    ext x
    simp
  (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)

/-- The underlying vector in `N` of `B.unfrozenBasis i` is `B.basis i`. -/
@[simp]
theorem unfrozenBasis_apply (i : B.unfrozenIndex) : (B.unfrozenBasis i : N) = B.basis i.val := by
  simp [unfrozenBasis, Module.Basis.span_apply]

/-- Coordinates of `x ∈ N_uf` in `B.unfrozenBasis` agree with coordinates in `B.basis`. -/
@[simp]
theorem unfrozenBasis_repr (x : d.unfrozen) (i : B.unfrozenIndex) :
    B.unfrozenBasis.repr x i = B.basis.repr x.val i.val := by
  classical
  have hcoord : B.unfrozenBasis.coord i = (B.basis.coord i.val).comp d.unfrozen.subtype := by
    refine B.unfrozenBasis.ext fun j ↦ ?_
    simp [Module.Basis.coord_apply, Finsupp.single_apply, Subtype.val_injective.eq_iff]
  simpa [Module.Basis.coord_apply] using DFunLike.congr_fun hcoord x

/-- The `ℤ`-basis of `N°` given by the rescaled vectors `B.weight i • B.basis i`. -/
def dualSublatticeBasis : Module.Basis I ℤ d.dualSublattice :=
  have hli : LinearIndependent ℤ (fun i ↦ B.weight i • B.basis i) := by
    have hreg : ∀ i : I, IsRightRegular (B.weight i : ℤ) := fun i a b h ↦
      mul_right_cancel₀ (Int.natCast_ne_zero.mpr (B.weight_pos i).ne') h
    convert B.basis.linearIndependent.smul_of_isRightRegular hreg using 1
    ext i
    simp [natCast_zsmul]
  (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ B.span_dualSublattice)

/-- The underlying vector in `N` of `B.dualSublatticeBasis i` is `B.weight i • B.basis i`. -/
@[simp]
theorem dualSublatticeBasis_apply (i : I) :
    (B.dualSublatticeBasis i : N) = B.weight i • B.basis i := by
  simp [dualSublatticeBasis, Module.Basis.span_apply]

/-- The rescaled basis vector, regarded as an element of `N°`, is the corresponding
vector of `dualSublatticeBasis`. -/
theorem mk_weight_smul_basis_eq_dualSublatticeBasis (i : I) :
    (⟨B.weight i • B.basis i, B.weight_smul_basis_mem i⟩ : d.dualSublattice) =
      B.dualSublatticeBasis i :=
  Subtype.ext (B.dualSublatticeBasis_apply i).symm

/-- The `i`-th coordinate of `x ∈ N°` in `B.basis` is `B.weight i` times its coordinate in
`B.dualSublatticeBasis`. -/
theorem weight_mul_dualSublatticeBasis_repr (x : d.dualSublattice) (i : I) :
    (B.weight i : ℤ) * B.dualSublatticeBasis.repr x i = B.basis.repr x.val i := by
  classical
  have hcoord : (B.weight i : ℤ) • B.dualSublatticeBasis.coord i =
      (B.basis.coord i).comp d.dualSublattice.subtype := by
    refine B.dualSublatticeBasis.ext fun j ↦ ?_
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
      dualSublatticeBasis_apply, map_nsmul, nsmul_eq_mul]
    split_ifs with h <;> simp [h]
  simpa [Module.Basis.coord_apply, smul_eq_mul] using DFunLike.congr_fun hcoord x

/-- A vector `n ∈ N` lies in `N°` if and only if each coordinate `B.basis.repr n i` is divisible
by `B.weight i`. -/
theorem mem_dualSublattice_iff {n : N} :
    n ∈ d.dualSublattice ↔ ∀ i, (B.weight i : ℤ) ∣ B.basis.repr n i := by
  constructor
  · intro hn i
    exact ⟨B.dualSublatticeBasis.repr ⟨n, hn⟩ i,
      (B.weight_mul_dualSublatticeBasis_repr ⟨n, hn⟩ i).symm⟩
  · intro hdvd
    have := B.finite_index
    let := Fintype.ofFinite I
    choose q hq using hdvd
    rw [← B.basis.sum_repr n]
    refine d.dualSublattice.sum_mem fun i _ ↦ ?_
    rw [hq i, mul_comm, ← smul_smul, natCast_zsmul]
    exact d.dualSublattice.smul_mem (q i) (B.weight_smul_basis_mem i)

/-- The ray multiplier `κ(e_i)` equals `B.weight i`. -/
@[simp]
theorem rayMultiplier_basis (i : I) : d.rayMultiplier (B.basis i) = B.weight i := by
  refine d.rayMultiplier_eq_of_isPrimitive (B.basis.isPrimitive i) (B.weight_pos i)
    (B.weight_smul_basis_mem i) fun m hm hmem ↦ ?_
  have hdvd := (B.mem_dualSublattice_iff.mp hmem) i
  rw [map_nsmul, B.basis.repr_self, Finsupp.smul_single, Finsupp.single_eq_same, nsmul_eq_mul,
    mul_one, Int.natCast_dvd_natCast] at hdvd
  exact Nat.le_of_dvd hm hdvd

/-- The ray generator of `B.basis i` is `B.weight i • B.basis i`. -/
@[simp]
theorem rayGenerator_basis (i : I) :
    (d.rayGenerator (B.basis i) : N) = B.weight i • B.basis i := by
  obtain ⟨k, _, hk, hgen⟩ := d.exists_pos_nat_rayMultiplier_of_isPrimitive (B.basis.isPrimitive i)
  have heq : k = B.weight i := Nat.cast_injective (R := ℚ) (hk.symm.trans (B.rayMultiplier_basis i))
  rwa [heq] at hgen

/-- An adapted basis is uniquely determined by its underlying `ℤ`-basis of `N`. -/
@[ext]
theorem ext {B₁ B₂ : d.AdaptedBasis I} (h : B₁.basis = B₂.basis) : B₁ = B₂ := by
  have huf : B₁.unfrozenIndex = B₂.unfrozenIndex := by
    ext i
    rw [← B₁.basis_mem_unfrozen_iff, ← B₂.basis_mem_unfrozen_iff, h]
  have hw : B₁.weight = B₂.weight := by
    ext i
    apply Nat.cast_injective (R := ℚ)
    rw [← B₁.rayMultiplier_basis, ← B₂.rayMultiplier_basis, h]
  cases B₁
  cases B₂
  simp only at h huf hw
  subst h huf hw
  rfl

/-- If either `i` or `j` is unfrozen, then `{B.basis i, B.basis j} * B.weight j` is an integer. -/
theorem form_basis_mul_weight_den_eq_one {i j : I}
    (h : i ∈ B.unfrozenIndex ∨ j ∈ B.unfrozenIndex) :
    (d.form (B.basis i) (B.basis j) * (B.weight j : ℚ)).den = 1 := by
  have hmul : d.form (B.basis i) (B.basis j) * (B.weight j : ℚ) =
      d.form (B.basis i) (B.weight j • B.basis j) := by
    rw [map_nsmul, nsmul_eq_mul, mul_comm]
  rw [hmul]
  rcases h with hi | hj
  · exact d.form_unfrozen_dualSublattice_den_eq_one ((B.basis_mem_unfrozen_iff i).mpr hi)
      (B.weight_smul_basis_mem j)
  · exact d.form_unfrozen_inf_dualSublattice_den_eq_one (B.basis i)
      ⟨d.unfrozen.nsmul_mem ((B.basis_mem_unfrozen_iff j).mpr hj) _, B.weight_smul_basis_mem j⟩

section DualBasis

/-- Pairing `B.basis i` with the `j`th dual basis vector of `B.dualSublatticeBasis` gives
`(B.weight i)⁻¹` on the diagonal and `0` off the diagonal. -/
theorem pair_basis_dualSublatticeDualBasis [DecidableEq I] (i j : I) :
    letI : Finite I := B.finite_index
    d.pair (B.basis i) (B.dualSublatticeBasis.dualBasis j) =
      if i = j then (B.weight i : ℚ)⁻¹ else 0 := by
  have : Finite I := B.finite_index
  rw [d.pair_eq_div_of_nsmul_mem (B.weight_pos i).ne' (B.weight_smul_basis_mem i),
    B.mk_weight_smul_basis_eq_dualSublatticeBasis, B.dualSublatticeBasis.dualBasis_apply_self]
  split_ifs with h
  · rw [Int.cast_one, one_div]
  · simp

/-- Explicit expansion of `d.pair n φ` in the adapted basis `B` and its dual basis. -/
theorem pair_eq_sum [Fintype I] (n : N) (φ : Module.Dual ℤ d.dualSublattice) :
    d.pair n φ =
      ∑ i, (B.basis.repr n i : ℚ) * (φ (B.dualSublatticeBasis i) : ℚ) / B.weight i := by
  conv_lhs => rw [← B.basis.sum_repr n]
  simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [d.pair_eq_div_of_nsmul_mem (B.weight_pos i).ne' (B.weight_smul_basis_mem i),
    B.mk_weight_smul_basis_eq_dualSublatticeBasis, ← mul_div_assoc]

end DualBasis

section PositiveDegrees

/-- The positive monoid `N_B^+` of nonnegative integer combinations of the unfrozen basis vectors
of `B`. -/
def posMonoid : AddSubmonoid N where
  carrier := {n | (∀ i, 0 ≤ B.basis.repr n i) ∧ (∀ i, i ∉ B.unfrozenIndex → B.basis.repr n i = 0)}
  add_mem' {a b} ha hb := ⟨fun i ↦ by simp [add_nonneg (ha.1 i) (hb.1 i)],
    fun i hi ↦ by simp [ha.2 i hi, hb.2 i hi]⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Membership in `B.posMonoid`. -/
@[simp]
theorem mem_posMonoid_iff {n : N} :
    n ∈ B.posMonoid ↔
      (∀ i, 0 ≤ B.basis.repr n i) ∧ (∀ i, i ∉ B.unfrozenIndex → B.basis.repr n i = 0) :=
  Iff.rfl

/-- Every element of `B.posMonoid` lies in the unfrozen sublattice `N_uf`. -/
theorem mem_unfrozen_of_mem_posMonoid {n : N} (hn : n ∈ B.posMonoid) : n ∈ d.unfrozen :=
  B.mem_unfrozen_iff.mpr fun i hni ↦ by_contra fun hi ↦ hni (hn.2 i hi)

/-- `B.posMonoid` is the additive submonoid generated by the unfrozen basis vectors. -/
theorem posMonoid_eq_closure :
    B.posMonoid = AddSubmonoid.closure (B.basis '' B.unfrozenIndex) := by
  classical
  have := B.finite_index
  let := Fintype.ofFinite B.unfrozenIndex
  have hmap : B.posMonoid =
      B.unfrozenBasis.positiveDegrees.monoid.map d.unfrozen.subtype.toAddMonoidHom := by
    ext n
    constructor
    · intro hn
      refine ⟨⟨n, B.mem_unfrozen_of_mem_posMonoid hn⟩, ?_, rfl⟩
      exact (B.unfrozenBasis.mem_positiveDegrees_monoid _).2 fun i ↦ by
        simpa only [B.unfrozenBasis_repr] using hn.1 i
    · rintro ⟨x, hx, rfl⟩
      have hnonneg := (B.unfrozenBasis.mem_positiveDegrees_monoid x).1 hx
      have hzero i (hi : i ∉ B.unfrozenIndex) : B.basis.repr x.val i = 0 := by
        by_contra hne
        exact hi (B.mem_unfrozen_iff.mp x.property i hne)
      rw [LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply]
      exact ⟨fun i ↦ by
        by_cases hi : i ∈ B.unfrozenIndex
        · simpa only [B.unfrozenBasis_repr] using hnonneg ⟨i, hi⟩
        · rw [hzero i hi], hzero⟩
  rw [hmap, B.unfrozenBasis.positiveDegrees_monoid_eq_closure, AddMonoidHom.map_mclosure,
    ← Set.range_comp]
  congr 1
  simp [Function.comp_def, ← Set.image_eq_range]

/-- The set `N_B^+ \ {0}` of nonzero positive lattice vectors. -/
def posSet : Set N :=
  {n | n ∈ B.posMonoid ∧ n ≠ 0}

/-- Membership in `B.posSet`. -/
@[simp]
theorem mem_posSet_iff {n : N} : n ∈ B.posSet ↔ n ∈ B.posMonoid ∧ n ≠ 0 :=
  Iff.rfl

/-- On `B.posMonoid`, the indicator functional sums all `B.basis` coordinates. -/
private theorem constr_indicator_eq_sum_of_mem_posMonoid [Fintype I] {n : N}
    (hn : n ∈ B.posMonoid) :
    (B.basis.constr ℤ (Set.indicator B.unfrozenIndex (fun _ ↦ (1 : ℤ)))) n =
      ∑ i, B.basis.repr n i := by
  classical
  simp only [Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply, smul_eq_mul,
    Set.indicator_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [mul_one]
  · rw [mul_zero, hn.2 i hi]

/-- The nonnegative monoid generated by the unfrozen basis vectors is finitely generated. -/
theorem fg_posMonoid : B.posMonoid.FG := by
  have := B.finite_index
  rw [B.posMonoid_eq_closure]
  exact (AddSubmonoid.fg_iff _).mpr ⟨_, rfl, (Set.toFinite B.unfrozenIndex).image B.basis⟩

private theorem constr_indicator_pos {n : N} (hn : n ∈ B.posMonoid) (hn0 : n ≠ 0) :
    0 < (B.basis.constr ℤ (Set.indicator B.unfrozenIndex (fun _ ↦ (1 : ℤ)))) n := by
  classical
  have := B.finite_index
  let := Fintype.ofFinite I
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (B.basis.repr.injective.ne hn0)
  rw [map_zero, Finsupp.zero_apply] at hi
  rw [B.constr_indicator_eq_sum_of_mem_posMonoid hn]
  exact Finset.sum_pos' (fun j _ ↦ hn.1 j)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hn.1 i) hi.symm⟩

/-- Total unfrozen coordinate degree on `B.posMonoid`, making it `PositiveDegrees N`. -/
def positiveDegrees : PositiveDegrees N :=
  PositiveDegrees.ofFG B.fg_posMonoid
    (B.basis.constr ℤ (Set.indicator B.unfrozenIndex (fun _ ↦ (1 : ℤ)))).toAddMonoidHom
    (fun hn hn0 ↦ B.constr_indicator_pos hn hn0)

/-- The allowed monoid of `B.positiveDegrees` is `B.posMonoid`. -/
@[simp]
theorem positiveDegrees_monoid : B.positiveDegrees.monoid = B.posMonoid :=
  PositiveDegrees.ofFG_monoid B.fg_posMonoid _ (fun hn hn0 ↦ B.constr_indicator_pos hn hn0)

private theorem positiveDegrees_degree :
    B.positiveDegrees.degree =
      (B.basis.constr ℤ (Set.indicator B.unfrozenIndex (fun _ ↦ (1 : ℤ)))).toAddMonoidHom :=
  PositiveDegrees.ofFG_degree B.fg_posMonoid _ (fun hn hn0 ↦ B.constr_indicator_pos hn hn0)

/-- On an unfrozen basis vector, `B.positiveDegrees.degree` is `1`. -/
@[simp]
theorem positiveDegrees_degree_basis_of_mem {i : I} (hi : i ∈ B.unfrozenIndex) :
    B.positiveDegrees.degree (B.basis i) = 1 := by
  rw [B.positiveDegrees_degree]
  simp [Module.Basis.constr_basis, Set.indicator_of_mem hi]

/-- On a frozen basis vector, `B.positiveDegrees.degree` is `0`. -/
@[simp]
theorem positiveDegrees_degree_basis_of_notMem {i : I} (hi : i ∉ B.unfrozenIndex) :
    B.positiveDegrees.degree (B.basis i) = 0 := by
  rw [B.positiveDegrees_degree]
  simp [Module.Basis.constr_basis, Set.indicator_of_notMem hi]

/-- Formula for `B.positiveDegrees.degree n` as the sum of the unfrozen basis coordinates. -/
theorem positiveDegrees_degree_eq_sum [Fintype I] [DecidablePred (· ∈ B.unfrozenIndex)] (n : N) :
    B.positiveDegrees.degree n =
      ∑ i with i ∈ B.unfrozenIndex, B.basis.repr n i := by
  rw [B.positiveDegrees_degree]
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.toAddMonoidHom_coe]
  simp only [Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply, smul_eq_mul,
    Set.indicator_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

/-- The rational cone in `ℝ ⊗[ℤ] N` spanned by the unfrozen basis rays `1 ⊗ₜ B.basis i`. -/
def posCone : PointedCone ℝ (ℝ ⊗[ℤ] N) :=
  PointedCone.hull ℝ ((fun i ↦ (1 ⊗ₜ[ℤ] B.basis i : ℝ ⊗[ℤ] N)) '' B.unfrozenIndex)

/-- Coordinates of points in `B.posCone` with respect to `B.basis.baseChange ℝ`. -/
theorem mem_posCone_iff {v : ℝ ⊗[ℤ] N} :
    v ∈ B.posCone ↔
      (∀ i, 0 ≤ (B.basis.baseChange ℝ).repr v i) ∧
        (∀ i, i ∉ B.unfrozenIndex → (B.basis.baseChange ℝ).repr v i = 0) := by
  have himg : ((fun i ↦ (1 ⊗ₜ[ℤ] B.basis i : ℝ ⊗[ℤ] N)) '' B.unfrozenIndex) =
      (B.basis.baseChange ℝ) '' B.unfrozenIndex := by
    ext w
    simp [Module.Basis.baseChange_apply]
  rw [posCone, himg, PointedCone.mem_hull_image_iff_linearCombination]
  constructor
  · rintro ⟨c, hcA, hc0, rfl⟩
    have hrepr : (B.basis.baseChange ℝ).repr
        (Finsupp.linearCombination ℝ (B.basis.baseChange ℝ) c) = c :=
      (B.basis.baseChange ℝ).repr_linearCombination c
    rw [hrepr]
    exact ⟨hc0, fun i hi ↦ Finsupp.notMem_support_iff.mp fun his ↦
      hi ((Finsupp.mem_supported _ _).1 hcA his)⟩
  · rintro ⟨h0, hzero⟩
    refine ⟨(B.basis.baseChange ℝ).repr v, (Finsupp.mem_supported _ _).2 fun i hi ↦ ?_,
      h0, (B.basis.baseChange ℝ).linearCombination_repr v⟩
    exact by_contra fun hnot ↦ Finsupp.mem_support_iff.mp hi (hzero i hnot)

/-- The positive cone `B.posCone` is lattice rational for `n ↦ 1 ⊗ₜ n`. -/
theorem isLatticeRational_posCone :
    TauCeti.Toric.IsLatticeRational (TensorProduct.mk ℤ ℝ N 1).toAddMonoidHom B.posCone := by
  classical
  have := B.finite_index
  rw [TauCeti.Toric.isLatticeRational_iff]
  refine ⟨(Set.toFinite B.unfrozenIndex).toFinset.image B.basis, ?_⟩
  rw [posCone]
  congr 1
  ext v
  simp

/-- `B.posMonoid` consists precisely of the lattice points of `B.posCone`. -/
theorem posMonoid_eq_comap_posCone :
    B.posMonoid = B.posCone.toAddSubmonoid.comap (TensorProduct.mk ℤ ℝ N 1).toAddMonoidHom := by
  ext n
  rw [AddSubmonoid.mem_comap, Submodule.mem_toAddSubmonoid, LinearMap.toAddMonoidHom_coe,
    TensorProduct.mk_apply, B.mem_posMonoid_iff, B.mem_posCone_iff]
  simp [Module.Basis.baseChange_repr_tmul]

/-- `B.positiveDegrees` and `PositiveDegrees.ofCone` on `B.posCone` share the same allowed
monoid. -/
theorem positiveDegrees_monoid_eq_ofCone (δ : N →+ ℤ)
    (hδ : ∀ {n}, (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) ∈ B.posCone → n ≠ 0 → 0 < δ n) :
    B.positiveDegrees.monoid =
      (PositiveDegrees.ofCone B.isLatticeRational_posCone
        Toric.isIntegralLattice_mk_one δ hδ).monoid := by
  rw [positiveDegrees_monoid, B.posMonoid_eq_comap_posCone]
  exact (PositiveDegrees.ofCone_monoid _ _ _ _).symm

/-- Canonical equivalence of completed BCH groups between `B.positiveDegrees` and any cone
grading on `B.posCone`. -/
def completedBCHGroupEquivOfCone [DecidableEq N] {L : Type u} [LieRing L] [LieAlgebra ℚ L]
    (ℒ : N → Submodule ℚ L) [GradedLieAlgebra ℒ] [IsPositiveGrading B.positiveDegrees ℒ]
    (δ : N →+ ℤ) (hδ : ∀ {n}, (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) ∈ B.posCone → n ≠ 0 → 0 < δ n) :
    haveI := IsPositiveGrading.of_monoid_eq (ℒ := ℒ) (B.positiveDegrees_monoid_eq_ofCone δ hδ)
    B.positiveDegrees.completedBCHGroup ℒ ≃*
      (PositiveDegrees.ofCone B.isLatticeRational_posCone Toric.isIntegralLattice_mk_one δ
        hδ).completedBCHGroup ℒ :=
  haveI := IsPositiveGrading.of_monoid_eq (ℒ := ℒ) (B.positiveDegrees_monoid_eq_ofCone δ hδ)
  B.positiveDegrees.changeDegreeEquiv
    (PositiveDegrees.ofCone B.isLatticeRational_posCone Toric.isIntegralLattice_mk_one δ hδ) ℒ
    (B.positiveDegrees_monoid_eq_ofCone δ hδ)

end PositiveDegrees

end AdaptedBasis

section DirectedNormal

variable {d : SkewLatticeDatum N}

/-- Pairing with a directed normal expands the skew form along any finite basis of `N`. -/
theorem pair_directedNormal_eq_sum (d : SkewLatticeDatum N) {I : Type*} [Fintype I]
    (b : Module.Basis I ℤ N) (x : N) (n : d.unfrozen) :
    d.pair x (d.directedNormal n) = ∑ j, (b.repr n.val j : ℚ) * d.form x (b j) := by
  rw [d.pair_directedNormal]
  conv_lhs => rw [← b.sum_repr n.val]
  simp only [map_sum, map_zsmul, zsmul_eq_mul]

/-- In a rank-two basis `b`, the directed normal `-p₁^*(n)` pairs with `b 0` to give
`n_1 * {e_0, e_1}`. -/
theorem pair_basis_zero_directedNormal (b : Module.Basis (Fin 2) ℤ N) (n : d.unfrozen) :
    d.pair (b 0) (d.directedNormal n) = (b.repr n.val 1 : ℚ) * d.form (b 0) (b 1) := by
  simp only [d.pair_directedNormal_eq_sum b, Fin.sum_univ_two, d.form_self, mul_zero, zero_add]

/-- In a rank-two basis `b`, the directed normal `-p₁^*(n)` pairs with `b 1` to give
`-n_0 * {e_0, e_1}`. -/
theorem pair_basis_one_directedNormal (b : Module.Basis (Fin 2) ℤ N) (n : d.unfrozen) :
    d.pair (b 1) (d.directedNormal n) = -(b.repr n.val 0 : ℚ) * d.form (b 0) (b 1) := by
  rw [d.pair_directedNormal_eq_sum b, Fin.sum_univ_two, d.form_self, mul_zero, add_zero,
    d.form_skew (b 1) (b 0), mul_neg, neg_mul]

end DirectedNormal

section Example

/-- Scaling map `ℤ² → ℤ²` sending `(e₀, e₁)` to `(2 e₀, 4 e₁)`. -/
private def rankTwoScaleMap : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
  (Matrix.diagonal fun i ↦ ((![2, 4] : Fin 2 → ℕ) i : ℤ)).mulVecLin

private theorem rankTwoScaleMap_range_finiteIndex :
    (LinearMap.range rankTwoScaleMap).toAddSubgroup.FiniteIndex := by
  have hinj : Function.Injective rankTwoScaleMap := fun x y h ↦ funext fun i ↦ by
    have hi := congrFun h i
    simp only [rankTwoScaleMap, Matrix.mulVecLin_diagonal, LinearMap.pi_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ (by fin_cases i <;> decide) hi
  have : Finite ((Fin 2 → ℤ) ⧸ LinearMap.range rankTwoScaleMap) :=
    Submodule.finiteQuotientOfFreeOfRankEq _ (LinearMap.finrank_range_of_inj hinj)
  have : Finite ((Fin 2 → ℤ) ⧸ (LinearMap.range rankTwoScaleMap).toAddSubgroup) := this
  exact AddSubgroup.finiteIndex_of_finite_quotient

private theorem rankTwoScaleMap_even {x y : Fin 2 → ℤ} (hy : y ∈ LinearMap.range rankTwoScaleMap) :
    (2 : ℤ) ∣ x 0 * y 1 - x 1 * y 0 := by
  obtain ⟨z, rfl⟩ := hy
  simp only [rankTwoScaleMap, Matrix.mulVecLin_diagonal, LinearMap.pi_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  refine ⟨x 0 * (2 * z 1) - x 1 * z 0, ?_⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  ring

/-- Rank-two skew lattice datum with `{e₀, e₁} = 1/2` and multipliers `(2, 4)`. -/
private def rankTwoExampleDatum : SkewLatticeDatum (Fin 2 → ℤ) :=
  let form : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℚ := LinearMap.mk₂ ℤ
    (fun x y ↦ ((x 0 * y 1 - x 1 * y 0 : ℤ) : ℚ) / 2)
    (fun x₁ x₂ y ↦ by simp only [Pi.add_apply, Int.cast_add, Int.cast_sub, Int.cast_mul]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]; ring)
    (fun x y₁ y₂ ↦ by simp only [Pi.add_apply, Int.cast_add, Int.cast_sub, Int.cast_mul]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]; ring)
  { unfrozen := ⊤, unfrozen_saturated := ClosureOperator.isClosed_top _,
    dualSublattice := LinearMap.range rankTwoScaleMap,
    dualSublattice_finiteIndex := rankTwoScaleMap_range_finiteIndex, form := form,
    form_skew := fun x y ↦ by
      simp only [form, LinearMap.mk₂_apply, Int.cast_sub, Int.cast_mul]
      ring,
    form_unfrozen_dualSublattice_den_eq_one := fun {x y} _ hy ↦ by
      obtain ⟨k, hk⟩ := rankTwoScaleMap_even (x := x) hy
      simp only [form, LinearMap.mk₂_apply, hk, Int.cast_mul, Int.cast_ofNat]
      rw [mul_div_cancel_left₀ _ two_ne_zero, Rat.den_intCast],
    form_unfrozen_inf_dualSublattice_den_eq_one := fun x {y} hy ↦ by
      obtain ⟨k, hk⟩ := rankTwoScaleMap_even (x := x) hy.2
      simp only [form, LinearMap.mk₂_apply, hk, Int.cast_mul, Int.cast_ofNat]
      rw [mul_div_cancel_left₀ _ two_ne_zero, Rat.den_intCast] }

/-- Non-integral `ℚ`-valued rank-two skew lattice datum (`{e₀, e₁} = 1/2`, multipliers `(2, 4)`)
exhibiting integrality of `{·, κ(n) n}` despite fractional `{e₀, e₁}`. -/
example :
    ∃ (d : SkewLatticeDatum (Fin 2 → ℤ)),
      d.form (Pi.single 0 1) (Pi.single 1 1) = 1 / 2 ∧
      d.rayMultiplier (Pi.single 0 1) = 2 ∧
      d.rayMultiplier (Pi.single 1 1) = 4 ∧
      ∀ x, (d.form x (d.rayGenerator (Pi.single 1 1) : Fin 2 → ℤ)).den = 1 := by
  let b := Pi.basisFun ℤ (Fin 2)
  let B : rankTwoExampleDatum.AdaptedBasis (Fin 2) :=
    { basis := b, unfrozenIndex := Set.univ,
      span_unfrozen := by simp [rankTwoExampleDatum, b.span_eq],
      weight := ![2, 4], weight_pos := fun i ↦ by fin_cases i <;> decide,
      span_dualSublattice := by
        dsimp only [rankTwoExampleDatum]
        rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
        apply congrArg (Submodule.span ℤ ∘ Set.range)
        funext i
        symm
        simpa [rankTwoScaleMap, b, LinearMap.comp_apply, LinearMap.coe_single,
          ← natCast_zsmul] using
          DFunLike.congr_fun (Matrix.diagonal_comp_single
            (fun j ↦ ((![2, 4] : Fin 2 → ℕ) j : ℤ)) i) 1 }
  refine ⟨rankTwoExampleDatum, ?_, ?_, ?_, fun x ↦
    rankTwoExampleDatum.form_rayGenerator_den_eq_one x (by simp [rankTwoExampleDatum])⟩
  · norm_num [rankTwoExampleDatum, LinearMap.mk₂_apply, Pi.single_apply]
  · simpa [B, b] using B.rayMultiplier_basis 0
  · simpa [B, b] using B.rayMultiplier_basis 1

end Example

end TauCeti.SkewLatticeDatum
