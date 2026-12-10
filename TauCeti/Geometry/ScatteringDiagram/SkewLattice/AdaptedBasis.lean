/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.ChangeDegree
public import TauCeti.Algebra.PositiveDegrees.Cone
public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.Ray
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.PositiveDegrees.Grading
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Adapted bases of a skew lattice datum

An adapted basis for a `TauCeti.SkewLatticeDatum` consists of a `ℤ`-basis `e` of `N`, a subset
`I_uf ⊆ I` whose image spans `N_uf`, and positive natural multipliers `(d_i)_{i ∈ I}` such that
`d_i • e_i` span `N°`. Both `I_uf` and `d_i` are uniquely determined by the underlying basis `e`
(`e_i ∈ N_uf ↔ i ∈ I_uf` and `d_i = κ(e_i)`), giving extensionality on `basis` alone.

An adapted basis induces `ℤ`-bases on `N_uf`, `N°`, and `M° = Hom(N°, ℤ)`, together with the
positive monoid `N_B^+` spanned by `(e_i)_{i ∈ I_uf}`, a `PositiveDegrees` structure, and the
corresponding lattice-rational cone in `ℝ ⊗[ℤ] N` identifying the completed Baker–Campbell–Hausdorff
group via `TauCeti.PositiveDegrees.changeDegreeEquiv`.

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
  classical
  rw [B.mem_unfrozen_iff]
  refine ⟨fun h ↦ h i (by simp), fun hi j hj ↦ ?_⟩
  rw [B.basis.repr_self, Finsupp.single_apply] at hj
  split_ifs at hj with hij
  · exact hij ▸ hi
  · exact absurd rfl hj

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
  have h : (1 ⊗ₜ[ℤ] (d.rayGenerator (B.basis i) : N) : ℚ ⊗[ℤ] N) =
      1 ⊗ₜ[ℤ] (B.weight i • B.basis i) := by
    rw [← d.rayMultiplier_smul_tmul, B.rayMultiplier_basis,
      Nat.cast_smul_eq_nsmul, ← natCast_zsmul, ← TensorProduct.tmul_smul, natCast_zsmul]
  refine B.basis.repr.injective (Finsupp.ext fun j ↦ Int.cast_injective (α := ℚ) ?_)
  have hq := congrArg (fun z ↦ (B.basis.baseChange ℚ).repr z j) h
  simp only [Module.Basis.baseChange_repr_tmul, map_nsmul, B.basis.repr_self, Finsupp.smul_single,
    nsmul_eq_mul, mul_one, zsmul_eq_mul] at hq ⊢
  exact_mod_cast hq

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
theorem form_basis_mul_weight_den {i j : I}
    (h : i ∈ B.unfrozenIndex ∨ j ∈ B.unfrozenIndex) :
    (d.form (B.basis i) (B.basis j) * (B.weight j : ℚ)).den = 1 := by
  have hmul : d.form (B.basis i) (B.basis j) * (B.weight j : ℚ) =
      d.form (B.basis i) (B.weight j • B.basis j) := by
    rw [map_nsmul, nsmul_eq_mul, mul_comm]
  rw [hmul]
  rcases h with hi | hj
  · exact d.form_unfrozen_dualSublattice_den ((B.basis_mem_unfrozen_iff i).mpr hi)
      (B.weight_smul_basis_mem j)
  · exact d.form_unfrozen_inf_dualSublattice_den (B.basis i)
      ⟨d.unfrozen.nsmul_mem ((B.basis_mem_unfrozen_iff j).mpr hj) _, B.weight_smul_basis_mem j⟩

section DualBasis

/-- The `ℤ`-basis of `M° = Hom(N°, ℤ)` dual to `B.dualSublatticeBasis`. -/
def dualBasis : Module.Basis I ℤ (Module.Dual ℤ d.dualSublattice) :=
  haveI := B.finite_index
  by classical exact B.dualSublatticeBasis.dualBasis

/-- Coordinates of `φ ∈ M°` in `B.dualBasis` are its values on `B.dualSublatticeBasis i`. -/
@[simp]
theorem dualBasis_repr (φ : Module.Dual ℤ d.dualSublattice) (i : I) :
    B.dualBasis.repr φ i = φ (B.dualSublatticeBasis i) := by
  have := B.finite_index
  classical
  rw [dualBasis]
  exact B.dualSublatticeBasis.dualBasis_repr φ i

/-- Evaluating `B.dualBasis i` on `B.dualSublatticeBasis j` gives `1` if `j = i` and `0`
otherwise. -/
theorem dualBasis_apply_dualSublatticeBasis [DecidableEq I] (i j : I) :
    B.dualBasis i (B.dualSublatticeBasis j) = if j = i then 1 else 0 := by
  rw [← B.dualBasis_repr, B.dualBasis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Pairing `B.basis i` with `B.dualBasis j` gives `(B.weight i)⁻¹` on the diagonal and `0` off
the diagonal. -/
theorem pair_basis_dualBasis [DecidableEq I] (i j : I) :
    d.pair (B.basis i) (B.dualBasis j) = if i = j then (B.weight i : ℚ)⁻¹ else 0 := by
  rw [d.pair_eq_div_of_nsmul_mem (B.weight_pos i).ne' (B.weight_smul_basis_mem i)]
  have hsub : (⟨B.weight i • B.basis i, B.weight_smul_basis_mem i⟩ : d.dualSublattice) =
      B.dualSublatticeBasis i := by
    ext1
    simp
  rw [hsub, B.dualBasis_apply_dualSublatticeBasis j i]
  split_ifs with h
  · rw [h, Int.cast_one, one_div]
  · simp

/-- Explicit expansion of `d.pair n φ` in the adapted basis `B` and its dual basis. -/
theorem pair_eq_sum [Fintype I] (n : N) (φ : Module.Dual ℤ d.dualSublattice) :
    d.pair n φ =
      ∑ i, (B.basis.repr n i : ℚ) * (B.dualBasis.repr φ i : ℚ) / (B.weight i : ℚ) := by
  classical
  have hn : d.pair n φ = ∑ i, (B.basis.repr n i : ℚ) * d.pair (B.basis i) φ := by
    conv_lhs => rw [← B.basis.sum_repr n]
    simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, zsmul_eq_mul]
  rw [hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hφ : d.pair (B.basis i) φ =
      ∑ j, (B.dualBasis.repr φ j : ℚ) * d.pair (B.basis i) (B.dualBasis j) := by
    conv_lhs => rw [← B.dualBasis.sum_repr φ]
    simp only [map_sum, map_zsmul, zsmul_eq_mul]
  rw [hφ]
  simp only [B.pair_basis_dualBasis, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  ring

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

/-- `B.posMonoid` is the additive submonoid generated by the unfrozen basis vectors. -/
theorem posMonoid_eq_closure :
    B.posMonoid = AddSubmonoid.closure (B.basis '' B.unfrozenIndex) := by
  classical
  have := B.finite_index
  let := Fintype.ofFinite I
  apply le_antisymm
  · intro n hn
    rw [← B.basis.sum_repr n]
    refine AddSubmonoid.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ B.unfrozenIndex
    · have hnn : 0 ≤ B.basis.repr n i := hn.1 i
      have hmem := AddSubmonoid.nsmul_mem (AddSubmonoid.closure (B.basis '' B.unfrozenIndex))
        (AddSubmonoid.subset_closure ⟨i, hi, rfl⟩) (B.basis.repr n i).toNat
      simpa only [← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg hnn] using hmem
    · rw [hn.2 i hi, zero_smul]
      exact zero_mem _
  · refine AddSubmonoid.closure_le.2 ?_
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · simp [B.basis.repr_self, Finsupp.single_apply, ite_nonneg]
    · rw [B.basis.repr_self, Finsupp.single_apply]
      split_ifs with hij
      · exact absurd (hij ▸ hi) hj
      · rfl

/-- Every element of `B.posMonoid` lies in the unfrozen sublattice `N_uf`. -/
theorem mem_unfrozen_of_mem_posMonoid {n : N} (hn : n ∈ B.posMonoid) : n ∈ d.unfrozen :=
  B.mem_unfrozen_iff.mpr fun i hni ↦ by_contra fun hi ↦ hni (hn.2 i hi)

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
  conv_lhs => rw [← B.basis.sum_repr n]
  simp only [map_sum, map_zsmul, Module.Basis.constr_basis, smul_eq_mul, Set.indicator_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [mul_one]
  · rw [mul_zero, hn.2 i hi]

/-- Total unfrozen coordinate degree on `B.posMonoid`, making it `PositiveDegrees N`. -/
def positiveDegrees : PositiveDegrees N where
  monoid := B.posMonoid
  degree := (B.basis.constr ℤ (Set.indicator B.unfrozenIndex (fun _ ↦ (1 : ℤ)))).toAddMonoidHom
  degree_pos {n} hn hn0 := by
    classical
    have := B.finite_index
    let := Fintype.ofFinite I
    obtain ⟨i₀, hi₀⟩ : ∃ i, B.basis.repr n i ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hn0 (B.basis.repr.injective (Finsupp.ext fun i ↦ by simpa using h0 i))
    rw [LinearMap.toAddMonoidHom_coe, B.constr_indicator_eq_sum_of_mem_posMonoid hn]
    have hi₀_pos : 0 < B.basis.repr n i₀ := lt_of_le_of_ne (hn.1 i₀) hi₀.symm
    exact Finset.sum_pos' (fun i _ ↦ hn.1 i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
  finite_le k := by
    classical
    have := B.finite_index
    let := Fintype.ofFinite I
    have hS : (Set.univ.pi fun _ : I ↦ Set.Icc (0 : ℤ) (k : ℤ)).Finite :=
      Set.Finite.pi fun _ ↦ Set.finite_Icc (0 : ℤ) (k : ℤ)
    have hinj : Function.Injective (fun n : N ↦ (B.basis.repr n : I → ℤ)) :=
      fun n₁ n₂ h ↦ B.basis.repr.injective (DFunLike.coe_injective h)
    refine (hS.preimage hinj.injOn).subset fun n ⟨hn, hle⟩ i _ ↦ ⟨hn.1 i, ?_⟩
    have hsum : ∑ j, B.basis.repr n j ≤ (k : ℤ) := by
      simpa only [LinearMap.toAddMonoidHom_coe,
        B.constr_indicator_eq_sum_of_mem_posMonoid hn] using hle
    exact (Finset.single_le_sum (fun j _ ↦ hn.1 j) (Finset.mem_univ i)).trans hsum

/-- The allowed monoid of `B.positiveDegrees` is `B.posMonoid`. -/
@[simp]
theorem positiveDegrees_monoid : B.positiveDegrees.monoid = B.posMonoid := by
  unfold positiveDegrees
  rfl

/-- On an unfrozen basis vector, `B.positiveDegrees.degree` is `1`. -/
@[simp]
theorem positiveDegrees_degree_basis_of_mem {i : I} (hi : i ∈ B.unfrozenIndex) :
    B.positiveDegrees.degree (B.basis i) = 1 := by
  unfold positiveDegrees
  simp [Module.Basis.constr_basis, Set.indicator_of_mem hi]

/-- On a frozen basis vector, `B.positiveDegrees.degree` is `0`. -/
@[simp]
theorem positiveDegrees_degree_basis_of_notMem {i : I} (hi : i ∉ B.unfrozenIndex) :
    B.positiveDegrees.degree (B.basis i) = 0 := by
  unfold positiveDegrees
  simp [Module.Basis.constr_basis, Set.indicator_of_notMem hi]

/-- Formula for `B.positiveDegrees.degree n` as the sum of the unfrozen basis coordinates. -/
theorem positiveDegrees_degree_eq_sum [Fintype I] [DecidablePred (· ∈ B.unfrozenIndex)] (n : N) :
    B.positiveDegrees.degree n =
      ∑ i with i ∈ B.unfrozenIndex, B.basis.repr n i := by
  unfold positiveDegrees
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.toAddMonoidHom_coe]
  conv_lhs => rw [← B.basis.sum_repr n]
  simp only [map_sum, map_zsmul, Module.Basis.constr_basis, smul_eq_mul, Set.indicator_apply,
    mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

/-- The canonical lattice embedding `n ↦ 1 ⊗ₜ n` into `ℝ ⊗[ℤ] N` is an integral lattice. -/
theorem isIntegralLattice_tmulOne :
    TauCeti.Toric.IsIntegralLattice (TensorProduct.mk ℤ ℝ N 1).toAddMonoidHom :=
  TauCeti.Toric.isIntegralLattice_iff.mpr
    ⟨inferInstance, inferInstance, LinearEquiv.refl ℝ (ℝ ⊗[ℤ] N), fun _ ↦ rfl⟩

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
  change n ∈ B.posMonoid ↔ (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) ∈ B.posCone
  rw [B.mem_posMonoid_iff, B.mem_posCone_iff]
  simp [Module.Basis.baseChange_repr_tmul]

/-- `B.positiveDegrees` and `PositiveDegrees.ofCone` on `B.posCone` share the same allowed
monoid. -/
theorem positiveDegrees_monoid_eq_ofCone (δ : N →+ ℤ)
    (hδ : ∀ {n}, (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) ∈ B.posCone → n ≠ 0 → 0 < δ n) :
    B.positiveDegrees.monoid =
      (PositiveDegrees.ofCone B.isLatticeRational_posCone
        isIntegralLattice_tmulOne δ hδ).monoid := by
  rw [positiveDegrees_monoid, B.posMonoid_eq_comap_posCone]
  exact (PositiveDegrees.ofCone_monoid _ _ _ _).symm

/-- Canonical equivalence of completed BCH groups between `B.positiveDegrees` and any cone
grading on `B.posCone`. -/
def completedBCHGroupEquivOfCone [DecidableEq N] {L : Type u} [LieRing L] [LieAlgebra ℚ L]
    (ℒ : N → Submodule ℚ L) [GradedLieAlgebra ℒ] [IsPositiveGrading B.positiveDegrees ℒ]
    (δ : N →+ ℤ) (hδ : ∀ {n}, (1 ⊗ₜ[ℤ] n : ℝ ⊗[ℤ] N) ∈ B.posCone → n ≠ 0 → 0 < δ n) :
    haveI := IsPositiveGrading.of_monoid_eq (ℒ := ℒ) (B.positiveDegrees_monoid_eq_ofCone δ hδ)
    B.positiveDegrees.completedBCHGroup ℒ ≃*
      (PositiveDegrees.ofCone B.isLatticeRational_posCone isIntegralLattice_tmulOne δ
        hδ).completedBCHGroup ℒ :=
  haveI := IsPositiveGrading.of_monoid_eq (ℒ := ℒ) (B.positiveDegrees_monoid_eq_ofCone δ hδ)
  B.positiveDegrees.changeDegreeEquiv
    (PositiveDegrees.ofCone B.isLatticeRational_posCone isIntegralLattice_tmulOne δ hδ) ℒ
    (B.positiveDegrees_monoid_eq_ofCone δ hδ)

end PositiveDegrees

end AdaptedBasis

section RankTwo

variable {d : SkewLatticeDatum N}

/-- In a rank-two adapted basis, the directed normal `p₁^*(n)` pairs with `B.basis 0` to give
`n_1 * {e_0, e_1}`. -/
theorem pair_basis_zero_directedNormal (B : d.AdaptedBasis (Fin 2)) (n : d.unfrozen) :
    d.pair (B.basis 0) (d.directedNormal n) =
      (B.basis.repr n.val 1 : ℚ) * d.form (B.basis 0) (B.basis 1) := by
  rw [d.pair_directedNormal]
  have hn : n.val = B.basis.repr n.val 0 • B.basis 0 + B.basis.repr n.val 1 • B.basis 1 := by
    conv_lhs => rw [← B.basis.sum_repr n.val]
    rw [Fin.sum_univ_two]
  conv_lhs => rw [hn]
  rw [map_add, map_zsmul, map_zsmul, d.form_self, zsmul_eq_mul, mul_zero, zero_add, zsmul_eq_mul]

/-- In a rank-two adapted basis, the directed normal `p₁^*(n)` pairs with `B.basis 1` to give
`-n_0 * {e_0, e_1}`. -/
theorem pair_basis_one_directedNormal (B : d.AdaptedBasis (Fin 2)) (n : d.unfrozen) :
    d.pair (B.basis 1) (d.directedNormal n) =
      -(B.basis.repr n.val 0 : ℚ) * d.form (B.basis 0) (B.basis 1) := by
  rw [d.pair_directedNormal]
  have hn : n.val = B.basis.repr n.val 0 • B.basis 0 + B.basis.repr n.val 1 • B.basis 1 := by
    conv_lhs => rw [← B.basis.sum_repr n.val]
    rw [Fin.sum_univ_two]
  conv_lhs => rw [hn]
  rw [map_add, map_zsmul, map_zsmul, d.form_self, d.form_skew (B.basis 0) (B.basis 1)]
  simp only [zsmul_eq_mul, mul_zero, add_zero]
  ring

end RankTwo

section Example

/-- Scaling map `ℤ² → ℤ²` sending `(e₀, e₁)` to `(2 e₀, 4 e₁)`. -/
private def rankTwoScaleMap : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
  (Pi.basisFun ℤ (Fin 2)).constr ℤ fun i ↦ (![2, 4] : Fin 2 → ℕ) i • Pi.basisFun ℤ (Fin 2) i

private theorem rankTwoScaleMap_apply (x : Fin 2 → ℤ) (i : Fin 2) :
    rankTwoScaleMap x i = ((![2, 4] : Fin 2 → ℕ) i : ℤ) * x i := by
  let b := Pi.basisFun ℤ (Fin 2)
  have hx : x = x 0 • b 0 + x 1 • b 1 := by
    ext j
    fin_cases j <;> simp [b]
  rw [hx, map_add, map_zsmul, map_zsmul, rankTwoScaleMap, b.constr_basis, b.constr_basis]
  fin_cases i <;> simp [b, mul_comm]

private theorem rankTwoScaleMap_range_finiteIndex :
    (LinearMap.range rankTwoScaleMap).toAddSubgroup.FiniteIndex := by
  have hinj : Function.Injective rankTwoScaleMap := fun x y h ↦ funext fun i ↦ by
    have hi := congrFun h i
    rw [rankTwoScaleMap_apply, rankTwoScaleMap_apply] at hi
    exact mul_left_cancel₀ (by fin_cases i <;> decide) hi
  have : Finite ((Fin 2 → ℤ) ⧸ LinearMap.range rankTwoScaleMap) :=
    Submodule.finiteQuotientOfFreeOfRankEq _ (LinearMap.finrank_range_of_inj hinj)
  have : Finite ((Fin 2 → ℤ) ⧸ (LinearMap.range rankTwoScaleMap).toAddSubgroup) := this
  exact AddSubgroup.finiteIndex_of_finite_quotient

private theorem rankTwoScaleMap_even {x y : Fin 2 → ℤ} (hy : y ∈ LinearMap.range rankTwoScaleMap) :
    (2 : ℤ) ∣ x 0 * y 1 - x 1 * y 0 := by
  obtain ⟨z, rfl⟩ := hy
  rw [rankTwoScaleMap_apply z 0, rankTwoScaleMap_apply z 1]
  exact ⟨x 0 * (2 * z 1) - x 1 * z 0, by simp; ring⟩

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
    form_skew := fun x y ↦ by simp [form]; ring,
    form_unfrozen_dualSublattice_den := fun {x y} _ hy ↦ by
      obtain ⟨k, hk⟩ := rankTwoScaleMap_even (x := x) hy
      simp only [form, LinearMap.mk₂_apply, hk, Int.cast_mul, Int.cast_ofNat]
      rw [mul_div_cancel_left₀ _ two_ne_zero, Rat.den_intCast],
    form_unfrozen_inf_dualSublattice_den := fun x {y} hy ↦ by
      obtain ⟨k, hk⟩ := rankTwoScaleMap_even (x := x) hy.2
      simp only [form, LinearMap.mk₂_apply, hk, Int.cast_mul, Int.cast_ofNat]
      rw [mul_div_cancel_left₀ _ two_ne_zero, Rat.den_intCast] }

/-- Non-integral `ℚ`-valued rank-two skew lattice datum (`{e₀, e₁} = 1/2`, multipliers `(2, 4)`)
exhibiting integrality of `{·, κ(n) n}` despite fractional `{e₀, e₁}`. -/
example :
    ∃ (d : SkewLatticeDatum (Fin 2 → ℤ)),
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
        congr 1; ext v; simp [rankTwoScaleMap, b] }
  refine ⟨rankTwoExampleDatum, ?_, ?_, fun x ↦
    rankTwoExampleDatum.form_rayGenerator_den x (by simp [rankTwoExampleDatum])⟩
  · simpa [B, b] using B.rayMultiplier_basis 0
  · simpa [B, b] using B.rayMultiplier_basis 1

end Example

end TauCeti.SkewLatticeDatum
