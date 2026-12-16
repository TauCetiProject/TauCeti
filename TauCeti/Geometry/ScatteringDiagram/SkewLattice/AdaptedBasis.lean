/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import TauCeti.Algebra.PositiveDegrees.FinitelyGenerated
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.Ray

import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring
import TauCeti.Algebra.PositiveDegrees.Basis

/-!
# Adapted bases of a skew lattice datum

An adapted basis for a `TauCeti.SkewLatticeDatum` consists of a `ℤ`-basis `e` of `N`, a subset
`I_uf ⊆ I` whose image spans `N_uf`, and positive natural multipliers `(d_i)_{i ∈ I}` such that
`d_i • e_i` span `N°`. Both `I_uf` and `d_i` are uniquely determined by the underlying basis `e`
(`e_i ∈ N_uf ↔ i ∈ I_uf` and `d_i = κ(e_i)`), giving extensionality on `basis` alone.

An adapted basis induces `ℤ`-bases on `N_uf` and `N°`. The basis of `N°` has a dual basis on
`M° = Hom(N°, ℤ)`. Adapted bases support transport along `SkewLatticeDatum.Equiv`
(`AdaptedBasis.map`), index relabelling (`AdaptedBasis.reindex`), identification with a free
coordinate model on `I → ℤ` (`AdaptedBasis.freeModelDatum`, `AdaptedBasis.equivFreeModel`), and
rational/integral exchange pairings `ε_{ij} = {e_i, e_j} d_j` (`AdaptedBasis.exchangeEntry`,
`AdaptedBasis.exchangeEntryInt`). The vectors `(e_i)_{i ∈ I_uf}` generate the positive monoid
`N_B^+`, with its `PositiveDegrees` structure. The corresponding lattice-rational cone in
`ℝ ⊗[ℤ] N` is in `TauCeti.Geometry.ScatteringDiagram.SkewLattice.Cone`.

## References

* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1.1.
* T. Nakanishi, *Cluster algebras and scattering diagrams*, MSJ Memoirs 41, Mathematical
  Society of Japan, 2023, §§1–3.
-/

public section

noncomputable section

open scoped TensorProduct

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
  refine d.rayMultiplier_eq_of_isPrimitive_of_isLeast (B.basis.isPrimitive i)
    ⟨⟨B.weight_pos i, B.weight_smul_basis_mem i⟩, ?_⟩
  rintro m ⟨hm, hmem⟩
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
  simpa only [Int.cast_natCast] using d.form_mul_intCast_den_eq_one_of_zsmul_mem
    (k := B.weight j) (by simpa only [natCast_zsmul] using B.weight_smul_basis_mem j)
    (h.imp (B.basis_mem_unfrozen_iff i).mpr (B.basis_mem_unfrozen_iff j).mpr)

section DualBasis

/-- Pairing `B.basis i` with the `j`th dual basis vector of `B.dualSublatticeBasis` gives
`(B.weight i)⁻¹` on the diagonal and `0` off the diagonal. -/
theorem pair_basis_dualBasis_dualSublatticeBasis [DecidableEq I] (i j : I) :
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
  rw [B.positiveDegrees_degree, LinearMap.toAddMonoidHom_coe]
  simp only [Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply, smul_eq_mul,
    Set.indicator_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

end PositiveDegrees

section MapAndReindex

variable {N N₁ N₂ N₃ : Type*}
  [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  [AddCommGroup N₁] [Module.Finite ℤ N₁] [Module.Free ℤ N₁]
  [AddCommGroup N₂] [Module.Finite ℤ N₂] [Module.Free ℤ N₂]
  [AddCommGroup N₃] [Module.Finite ℤ N₃] [Module.Free ℤ N₃]
  {d : SkewLatticeDatum N} {d₁ : SkewLatticeDatum N₁} {d₂ : SkewLatticeDatum N₂}
  {d₃ : SkewLatticeDatum N₃} {I I' I'' : Type*}

/-- Transport an adapted basis along a skew lattice datum equivalence. -/
def map (B : d₁.AdaptedBasis I) (e : d₁.Equiv d₂) : d₂.AdaptedBasis I where
  basis := B.basis.map e.toLinearEquiv
  unfrozenIndex := B.unfrozenIndex
  span_unfrozen := by
    have himg : B.basis.map e.toLinearEquiv '' B.unfrozenIndex =
        (e.toLinearEquiv : N₁ →ₗ[ℤ] N₂) '' (B.basis '' B.unfrozenIndex) := by
      rw [← Set.image_comp]
      rfl
    rw [himg, ← Submodule.map_span, B.span_unfrozen]
    ext x
    rw [Submodule.mem_map_equiv, ← e.symm_apply, ← e.apply_mem_unfrozen_iff (e.symm x),
      e.apply_symm_apply]
  weight := B.weight
  weight_pos := B.weight_pos
  span_dualSublattice := by
    have hrange : (Set.range fun i ↦ B.weight i • (B.basis.map e.toLinearEquiv) i) =
        (e.toLinearEquiv : N₁ →ₗ[ℤ] N₂) '' Set.range fun i ↦ B.weight i • B.basis i := by
      simp_rw [Module.Basis.map_apply, ← LinearEquiv.coe_toLinearMap, ← map_nsmul]
      exact Set.range_comp' (e.toLinearEquiv : N₁ →ₗ[ℤ] N₂) _
    rw [hrange, ← Submodule.map_span, B.span_dualSublattice]
    ext x
    rw [Submodule.mem_map_equiv, ← e.symm_apply, ← e.apply_mem_dualSublattice_iff (e.symm x),
      e.apply_symm_apply]

@[simp]
theorem map_basis (B : d₁.AdaptedBasis I) (e : d₁.Equiv d₂) :
    (B.map e).basis = B.basis.map e.toLinearEquiv :=
  (rfl)

theorem map_basis_apply (B : d₁.AdaptedBasis I) (e : d₁.Equiv d₂) (i : I) :
    (B.map e).basis i = e (B.basis i) :=
  (rfl)

@[simp]
theorem map_unfrozenIndex (B : d₁.AdaptedBasis I) (e : d₁.Equiv d₂) :
    (B.map e).unfrozenIndex = B.unfrozenIndex :=
  (rfl)

@[simp]
theorem map_weight (B : d₁.AdaptedBasis I) (e : d₁.Equiv d₂) :
    (B.map e).weight = B.weight :=
  (rfl)

@[simp]
theorem map_refl (B : d.AdaptedBasis I) : B.map (Equiv.refl d) = B := by
  ext i
  simp

@[simp]
theorem map_trans (B : d₁.AdaptedBasis I) (e₁ : d₁.Equiv d₂) (e₂ : d₂.Equiv d₃) :
    B.map (e₁.trans e₂) = (B.map e₁).map e₂ := by
  ext i
  simp

/-- Relabel the index set of an adapted basis along a bijection. -/
def reindex (B : d.AdaptedBasis I) (e : I ≃ I') : d.AdaptedBasis I' where
  basis := B.basis.reindex e
  unfrozenIndex := e '' B.unfrozenIndex
  span_unfrozen := by
    have himg : B.basis.reindex e '' (e '' B.unfrozenIndex) = B.basis '' B.unfrozenIndex := by
      rw [← Set.image_comp]
      congr 1
      ext i
      simp
    rw [himg, B.span_unfrozen]
  weight := B.weight ∘ e.symm
  weight_pos i := B.weight_pos (e.symm i)
  span_dualSublattice := by
    have hrange : (Set.range fun i ↦ (B.weight ∘ e.symm) i • (B.basis.reindex e) i) =
        Set.range fun i ↦ B.weight i • B.basis i := by
      simpa only [Function.comp_def, Module.Basis.reindex_apply] using
        EquivLike.range_comp (fun j ↦ B.weight j • B.basis j) e.symm
    rw [hrange, B.span_dualSublattice]

@[simp]
theorem reindex_basis (B : d.AdaptedBasis I) (e : I ≃ I') :
    (B.reindex e).basis = B.basis.reindex e :=
  (rfl)

theorem reindex_basis_apply (B : d.AdaptedBasis I) (e : I ≃ I') (i : I') :
    (B.reindex e).basis i = B.basis (e.symm i) := by
  rw [reindex_basis, Module.Basis.reindex_apply]

@[simp]
theorem reindex_unfrozenIndex (B : d.AdaptedBasis I) (e : I ≃ I') :
    (B.reindex e).unfrozenIndex = e '' B.unfrozenIndex :=
  (rfl)

theorem mem_reindex_unfrozenIndex_iff (B : d.AdaptedBasis I) (e : I ≃ I') (i : I') :
    i ∈ (B.reindex e).unfrozenIndex ↔ e.symm i ∈ B.unfrozenIndex := by
  simp [Equiv.image_eq_preimage_symm]

@[simp]
theorem reindex_weight (B : d.AdaptedBasis I) (e : I ≃ I') (i : I') :
    (B.reindex e).weight i = B.weight (e.symm i) :=
  (rfl)

@[simp]
theorem reindex_refl (B : d.AdaptedBasis I) : B.reindex (_root_.Equiv.refl I) = B := by
  ext i
  simp

theorem reindex_trans (B : d.AdaptedBasis I) (e₁ : I ≃ I') (e₂ : I' ≃ I'') :
    B.reindex (e₁.trans e₂) = (B.reindex e₁).reindex e₂ := by
  ext i
  simp

theorem map_reindex (B : d₁.AdaptedBasis I) (f : d₁.Equiv d₂) (e : I ≃ I') :
    (B.reindex e).map f = (B.map f).reindex e := by
  ext i
  simp

end MapAndReindex

section FreeModel

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  {d : SkewLatticeDatum N} {I : Type*} [Fintype I]

/-- The free-lattice `SkewLatticeDatum` on `I → ℤ` induced by an adapted basis `B` via its
coordinate isomorphism `B.basis.equivFun : N ≃ₗ[ℤ] (I → ℤ)`. -/
def freeModelDatum (B : d.AdaptedBasis I) : SkewLatticeDatum (I → ℤ) where
  unfrozen := d.unfrozen.map B.basis.equivFun.toLinearMap
  unfrozen_saturated := by
    rw [Submodule.isClosed_saturation_iff]
    intro c hc x hcx
    rw [Submodule.mem_map_equiv] at hcx ⊢
    exact d.mem_unfrozen_of_zsmul_mem (nonZeroDivisors.ne_zero hc)
      (by simpa only [map_zsmul] using hcx)
  dualSublattice := d.dualSublattice.map B.basis.equivFun.toLinearMap
  dualSublattice_finiteIndex := by
    rw [Submodule.map_toAddSubgroup]
    exact AddSubgroup.FiniteIndex.map_of_surjective _ B.basis.equivFun.surjective
  form := d.form.compl₁₂ B.basis.equivFun.symm.toLinearMap B.basis.equivFun.symm.toLinearMap
  form_skew x y := d.form_skew (B.basis.equivFun.symm x) (B.basis.equivFun.symm y)
  form_unfrozen_dualSublattice_den_eq_one {x y} hx hy := by
    rw [Submodule.mem_map_equiv] at hx hy
    exact d.form_unfrozen_dualSublattice_den_eq_one hx hy
  form_unfrozen_inf_dualSublattice_den_eq_one x {y} hy :=
    d.form_unfrozen_inf_dualSublattice_den_eq_one (B.basis.equivFun.symm x)
      ⟨(Submodule.mem_map_equiv d.unfrozen).mp hy.1,
        (Submodule.mem_map_equiv d.dualSublattice).mp hy.2⟩

@[simp]
theorem freeModelDatum_unfrozen (B : d.AdaptedBasis I) :
    B.freeModelDatum.unfrozen = d.unfrozen.map B.basis.equivFun.toLinearMap :=
  (rfl)

@[simp]
theorem freeModelDatum_dualSublattice (B : d.AdaptedBasis I) :
    B.freeModelDatum.dualSublattice = d.dualSublattice.map B.basis.equivFun.toLinearMap :=
  (rfl)

@[simp]
theorem freeModelDatum_form (B : d.AdaptedBasis I) (x y : I → ℤ) :
    B.freeModelDatum.form x y = d.form (B.basis.equivFun.symm x) (B.basis.equivFun.symm y) :=
  (rfl)

/-- Every adapted basis `B` identifies its fixed data `d` with the free model `B.freeModelDatum`
on `I → ℤ`, carrying `B.basis` to the standard basis `Pi.basisFun ℤ I`. -/
def equivFreeModel (B : d.AdaptedBasis I) : d.Equiv B.freeModelDatum where
  toLinearEquiv := B.basis.equivFun
  map_unfrozen_iff x := by simp [Submodule.mem_map_equiv]
  map_dualSublattice_iff x := by simp [Submodule.mem_map_equiv]
  map_form x y := by
    rw [freeModelDatum_form, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

@[simp]
theorem equivFreeModel_apply (B : d.AdaptedBasis I) (x : N) :
    B.equivFreeModel x = B.basis.equivFun x :=
  (rfl)

theorem equivFreeModel_basis (B : d.AdaptedBasis I) (i : I) :
    B.equivFreeModel (B.basis i) = Pi.basisFun ℤ I i := by
  classical
  ext j
  simp [Pi.single_apply, eq_comm]

theorem map_equivFreeModel_basis (B : d.AdaptedBasis I) :
    (B.map B.equivFreeModel).basis = Pi.basisFun ℤ I := by
  classical
  ext i j
  simp [Pi.single_apply, eq_comm]

end FreeModel

section ExchangeEntry

variable {N N₁ N₂ : Type*}
  [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  [AddCommGroup N₁] [Module.Finite ℤ N₁] [Module.Free ℤ N₁]
  [AddCommGroup N₂] [Module.Finite ℤ N₂] [Module.Free ℤ N₂]
  {d : SkewLatticeDatum N} {d₁ : SkewLatticeDatum N₁} {d₂ : SkewLatticeDatum N₂}
  {I I' : Type*}

/-- The rational exchange pairing `ε_{ij} = {e_i, e_j} d_j` for an adapted basis. -/
def exchangeEntry (B : d.AdaptedBasis I) (i j : I) : ℚ :=
  d.form (B.basis i) (B.basis j) * (B.weight j : ℚ)

theorem exchangeEntry_def (B : d.AdaptedBasis I) (i j : I) :
    B.exchangeEntry i j = d.form (B.basis i) (B.basis j) * (B.weight j : ℚ) :=
  (rfl)

@[simp]
theorem exchangeEntry_self (B : d.AdaptedBasis I) (i : I) : B.exchangeEntry i i = 0 := by
  simp [exchangeEntry_def]

/-- Weighted skew-symmetry `ε_{ij} d_i = -ε_{ji} d_j`. -/
theorem exchangeEntry_mul_weight (B : d.AdaptedBasis I) (i j : I) :
    B.exchangeEntry i j * (B.weight i : ℚ) = -(B.exchangeEntry j i * (B.weight j : ℚ)) := by
  simp only [exchangeEntry_def, d.form_skew (B.basis j)]
  ring

@[simp]
theorem exchangeEntry_map (B : d₁.AdaptedBasis I) (e : d₁.Equiv d₂) (i j : I) :
    (B.map e).exchangeEntry i j = B.exchangeEntry i j := by
  simp [exchangeEntry_def]

@[simp]
theorem exchangeEntry_reindex (B : d.AdaptedBasis I) (e : I ≃ I') (i j : I') :
    (B.reindex e).exchangeEntry i j = B.exchangeEntry (e.symm i) (e.symm j) := by
  simp [exchangeEntry_def]

/-- The integer exchange pairing `ε_{ij} = {e_i, e_j} d_j` when at least one of `i, j` is
unfrozen. -/
def exchangeEntryInt (B : d.AdaptedBasis I) (i j : I)
    (h : i ∈ B.unfrozenIndex ∨ j ∈ B.unfrozenIndex) : ℤ :=
  (⟨(B.exchangeEntry i j).num,
    Rat.intCast_num_of_den_eq_one (B.form_basis_mul_weight_den_eq_one h)⟩ :
      {z : ℤ // (z : ℚ) = B.exchangeEntry i j}).val

/-- Casting `B.exchangeEntryInt i j h` to `ℚ` recovers `B.exchangeEntry i j`. -/
@[simp]
theorem intCast_exchangeEntryInt (B : d.AdaptedBasis I) (i j : I)
    (h : i ∈ B.unfrozenIndex ∨ j ∈ B.unfrozenIndex) :
    (B.exchangeEntryInt i j h : ℚ) = B.exchangeEntry i j :=
  Rat.intCast_num_of_den_eq_one (B.form_basis_mul_weight_den_eq_one h)

/-- For an unfrozen index `k`, `B.exchangeEntryInt k i` is the pairing of `p₁*(e_k)` with the
`i`-th rescaled dual-sublattice basis vector. -/
theorem exchangeEntryInt_eq_skewMap (B : d.AdaptedBasis I) {k : I} (hk : k ∈ B.unfrozenIndex)
    (i : I) :
    B.exchangeEntryInt k i (Or.inl hk) =
      d.skewMap ⟨B.basis k, (B.basis_mem_unfrozen_iff k).mpr hk⟩ (B.dualSublatticeBasis i) := by
  apply Int.cast_injective (α := ℚ)
  rw [B.intCast_exchangeEntryInt k i (Or.inl hk), exchangeEntry_def, d.intCast_skewMap_apply,
    B.dualSublatticeBasis_apply, map_nsmul, nsmul_eq_mul, mul_comm]

/-- For an unfrozen index `k`, `B.exchangeEntryInt k i` is the negative of the directed-normal
evaluation at the `i`-th rescaled dual-sublattice basis vector. -/
theorem exchangeEntryInt_eq_neg_directedNormal (B : d.AdaptedBasis I) {k : I}
    (hk : k ∈ B.unfrozenIndex) (i : I) :
    B.exchangeEntryInt k i (Or.inl hk) =
      -(d.directedNormal ⟨B.basis k, (B.basis_mem_unfrozen_iff k).mpr hk⟩
        (B.dualSublatticeBasis i)) := by
  rw [B.exchangeEntryInt_eq_skewMap hk i, SkewLatticeDatum.directedNormal_def,
    LinearMap.neg_apply, neg_neg]

@[simp]
theorem exchangeEntryInt_self (B : d.AdaptedBasis I) (i : I)
    (h : i ∈ B.unfrozenIndex ∨ i ∈ B.unfrozenIndex) :
    B.exchangeEntryInt i i h = 0 := by
  apply Int.cast_injective (α := ℚ)
  simp

/-- Weighted skew-symmetry `ε_{ij} d_i = -ε_{ji} d_j` in `ℤ` whenever `i` or `j` is unfrozen. -/
theorem exchangeEntryInt_mul_weight (B : d.AdaptedBasis I) {i j : I}
    (h : i ∈ B.unfrozenIndex ∨ j ∈ B.unfrozenIndex) :
    B.exchangeEntryInt i j h * (B.weight i : ℤ) =
      -(B.exchangeEntryInt j i h.symm * (B.weight j : ℤ)) := by
  apply Int.cast_injective (α := ℚ)
  push_cast
  simpa using B.exchangeEntry_mul_weight i j

@[simp]
theorem exchangeEntryInt_map (B : d₁.AdaptedBasis I) (e : d₁.Equiv d₂) (i j : I)
    (h : i ∈ (B.map e).unfrozenIndex ∨ j ∈ (B.map e).unfrozenIndex) :
    (B.map e).exchangeEntryInt i j h =
      B.exchangeEntryInt i j (by simpa only [map_unfrozenIndex] using h) := by
  apply Int.cast_injective (α := ℚ)
  simp

@[simp]
theorem exchangeEntryInt_reindex (B : d.AdaptedBasis I) (e : I ≃ I') (i j : I')
    (h : i ∈ (B.reindex e).unfrozenIndex ∨ j ∈ (B.reindex e).unfrozenIndex) :
    (B.reindex e).exchangeEntryInt i j h =
      B.exchangeEntryInt (e.symm i) (e.symm j)
        (h.imp (B.mem_reindex_unfrozenIndex_iff e i).mp
          (B.mem_reindex_unfrozenIndex_iff e j).mp) := by
  apply Int.cast_injective (α := ℚ)
  simp

end ExchangeEntry

end AdaptedBasis

end TauCeti.SkewLatticeDatum
