/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.SkewLattice.AdaptedBasis
public import Mathlib.Algebra.Order.Group.PosPart

import TauCeti.Algebra.Order.Ring.PosPart.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Signed mutation of adapted bases

An adapted basis `B` of a `TauCeti.SkewLatticeDatum` carries a `ℤ`-basis `e` of `N`, an unfrozen
index subset `I_uf ⊆ I`, and positive weights `d_i` scaling `e_i` to a basis of `N°`.
Its rational exchange entries are `ε_{ij} = {e_i, e_j} d_j` (`exchangeEntry`), which are integral
whenever at least one of `i, j` is unfrozen (`exchangeEntry_den_eq_one`, `exchangeEntryInt`).

For each unfrozen index `k` and sign `ε = ±1`, signed mutation (`AdaptedBasis.mutate`) sends
`e_k ↦ -e_k` and `e_i ↦ e_i + [ε ε_{ik}]₊ e_k` for `i ≠ k`, keeping the unfrozen index set
and all weights unchanged. Opposite signs are mutually inverse (`mutate_mutate_neg`), and
mutating twice with the same sign agrees with transporting `B` along the ambient pivot
transvection automorphism `mutationTransvection` (`mutate_mutate_self`). Mutation commutes with
forgetting the frozen basis vectors (`mutate_unfrozenBasis_self`, `mutate_unfrozenBasis_of_ne`),
lattice equivalences (`map_mutate`), and index relabelling (`reindex_mutate`).

## References

* M. Gross, P. Hacking, and S. Keel, *Birational geometry of cluster algebras*,
  Algebraic Geometry 2 (2015), §2, (2.3)–(2.4).
* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  J. Amer. Math. Soc. 31 (2018), 497–608, §1.1 and Appendix B.
-/

public section

noncomputable section

namespace TauCeti.SkewLatticeDatum

namespace AdaptedBasis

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
      ext x
      simp only [Set.mem_image, Module.Basis.map_apply, Equiv.toLinearEquiv_apply,
        LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨B.basis i, ⟨i, hi, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, rfl⟩
    rw [himg, ← Submodule.map_span, B.span_unfrozen]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (e.apply_mem_unfrozen_iff y).mpr hy
    · intro hx
      refine ⟨e.symm x, (e.apply_mem_unfrozen_iff (e.symm x)).mp ?_, e.apply_symm_apply x⟩
      simpa only [Equiv.apply_symm_apply] using hx
  weight := B.weight
  weight_pos := B.weight_pos
  span_dualSublattice := by
    have hrange : (Set.range fun i ↦ B.weight i • (B.basis.map e.toLinearEquiv) i) =
        (e.toLinearEquiv : N₁ →ₗ[ℤ] N₂) '' Set.range fun i ↦ B.weight i • B.basis i := by
      ext x
      simp only [Set.mem_range, Set.mem_image, Module.Basis.map_apply, Equiv.toLinearEquiv_apply,
        LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨B.weight i • B.basis i, ⟨i, rfl⟩, map_nsmul _ _ _⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (map_nsmul _ _ _).symm⟩
    rw [hrange, ← Submodule.map_span, B.span_dualSublattice]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (e.apply_mem_dualSublattice_iff y).mpr hy
    · intro hx
      refine ⟨e.symm x, (e.apply_mem_dualSublattice_iff (e.symm x)).mp ?_, e.apply_symm_apply x⟩
      simpa only [Equiv.apply_symm_apply] using hx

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
      ext x
      simp only [Set.mem_image, Module.Basis.reindex_apply]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, by simp⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨e i, ⟨i, hi, rfl⟩, by simp⟩
    rw [himg, B.span_unfrozen]
  weight := B.weight ∘ e.symm
  weight_pos i := B.weight_pos (e.symm i)
  span_dualSublattice := by
    have hrange : (Set.range fun i ↦ (B.weight ∘ e.symm) i • (B.basis.reindex e) i) =
        Set.range fun i ↦ B.weight i • B.basis i := by
      ext x
      simp only [Set.mem_range, Function.comp_apply, Module.Basis.reindex_apply]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e i, by simp⟩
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

/-- When at least one index is unfrozen, `B.exchangeEntry i j` is an integer. -/
theorem exchangeEntry_den_eq_one (B : d.AdaptedBasis I) {i j : I}
    (h : i ∈ B.unfrozenIndex ∨ j ∈ B.unfrozenIndex) :
    (B.exchangeEntry i j).den = 1 :=
  B.form_basis_mul_weight_den_eq_one h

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
    Rat.intCast_num_of_den_eq_one (B.exchangeEntry_den_eq_one h)⟩ :
      {z : ℤ // (z : ℚ) = B.exchangeEntry i j}).val

/-- Casting `B.exchangeEntryInt i j h` to `ℚ` recovers `B.exchangeEntry i j`. -/
@[simp]
theorem intCast_exchangeEntryInt (B : d.AdaptedBasis I) (i j : I)
    (h : i ∈ B.unfrozenIndex ∨ j ∈ B.unfrozenIndex) :
    (B.exchangeEntryInt i j h : ℚ) = B.exchangeEntry i j :=
  Rat.intCast_num_of_den_eq_one (B.exchangeEntry_den_eq_one h)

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

/-- Weight compatibility of signed mutation coefficients:
`d_i [ε ε_{ik}]₊ = d_k [-ε ε_{ki}]₊` for unfrozen `k`. -/
theorem weight_mul_posPart_exchangeEntryInt (B : d.AdaptedBasis I) {k : I}
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) (i : I) :
    (B.weight i : ℤ) * ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ =
      (B.weight k : ℤ) * (-(ε : ℤ) * B.exchangeEntryInt k i (Or.inl hk))⁺ := by
  have hi : (0 : ℤ) ≤ B.weight i := Int.natCast_nonneg _
  have hk_nn : (0 : ℤ) ≤ B.weight k := Int.natCast_nonneg _
  rw [← TauCeti.posPart_mul_of_nonneg_left hi, ← TauCeti.posPart_mul_of_nonneg_left hk_nn]
  congr 1
  have hskew := B.exchangeEntryInt_mul_weight (i := i) (j := k) (Or.inr hk)
  linear_combination (ε : ℤ) * hskew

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

section Transvection

variable {N : Type*} [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  {d : SkewLatticeDatum N} {I : Type*}

private def mutationTransvectionMap (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) : N →ₗ[ℤ] N where
  toFun n := n + ((ε : ℤ) * (d.form n (B.weight k • B.basis k)).num) • B.basis k
  map_add' x y := by
    have hk_mem : B.weight k • B.basis k ∈ d.unfrozen ⊓ d.dualSublattice :=
      ⟨d.unfrozen.nsmul_mem ((B.basis_mem_unfrozen_iff k).mpr hk) _, B.weight_smul_basis_mem k⟩
    have hnum : (d.form (x + y) (B.weight k • B.basis k)).num =
        (d.form x (B.weight k • B.basis k)).num +
          (d.form y (B.weight k • B.basis k)).num := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [d.intCast_form_num_of_mem_unfrozen_inf_dualSublattice (x + y) hk_mem,
        d.intCast_form_num_of_mem_unfrozen_inf_dualSublattice x hk_mem,
        d.intCast_form_num_of_mem_unfrozen_inf_dualSublattice y hk_mem, map_add,
        LinearMap.add_apply]
    rw [hnum, mul_add, add_smul]
    abel
  map_smul' c x := by
    have hk_mem : B.weight k • B.basis k ∈ d.unfrozen ⊓ d.dualSublattice :=
      ⟨d.unfrozen.nsmul_mem ((B.basis_mem_unfrozen_iff k).mpr hk) _, B.weight_smul_basis_mem k⟩
    have hnum : (d.form (c • x) (B.weight k • B.basis k)).num =
        c * (d.form x (B.weight k • B.basis k)).num := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [d.intCast_form_num_of_mem_unfrozen_inf_dualSublattice (c • x) hk_mem,
        d.intCast_form_num_of_mem_unfrozen_inf_dualSublattice x hk_mem, map_zsmul,
        LinearMap.smul_apply, zsmul_eq_mul]
    rw [hnum, RingHom.id_apply, smul_add, mul_left_comm, ← smul_eq_mul, smul_assoc]

private theorem mutationTransvectionMap_add_smul_basis (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) (x : N) (a : ℤ) :
    B.mutationTransvectionMap k hk ε (x + a • B.basis k) =
      B.mutationTransvectionMap k hk ε x + a • B.basis k := by
  simp only [mutationTransvectionMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_zsmul,
    map_nsmul, d.form_self, smul_zero, Rat.num_zero, mul_zero, zero_smul, add_zero]

private theorem mutationTransvectionMap_comp_neg (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε₁ ε₂ : ℤˣ) (h : ε₁ = -ε₂) (x : N) :
    B.mutationTransvectionMap k hk ε₁ (B.mutationTransvectionMap k hk ε₂ x) = x := by
  subst h
  change B.mutationTransvectionMap k hk (-ε₂)
      (x + ((ε₂ : ℤ) * (d.form x (B.weight k • B.basis k)).num) • B.basis k) = x
  rw [B.mutationTransvectionMap_add_smul_basis]
  simp only [mutationTransvectionMap, LinearMap.coe_mk, AddHom.coe_mk, Units.val_neg, neg_mul,
    neg_smul, add_assoc, neg_add_cancel, add_zero]

private theorem mutationTransvectionMap_mem_dualSublattice (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) {x : N} (hx : x ∈ d.dualSublattice) :
    B.mutationTransvectionMap k hk ε x ∈ d.dualSublattice := by
  have hk_uf : B.basis k ∈ d.unfrozen := (B.basis_mem_unfrozen_iff k).mpr hk
  have hden : (d.form x (B.basis k)).den = 1 :=
    d.form_dualSublattice_unfrozen_den_eq_one hx hk_uf
  have hk_mem : B.weight k • B.basis k ∈ d.unfrozen ⊓ d.dualSublattice :=
    ⟨d.unfrozen.nsmul_mem hk_uf _, B.weight_smul_basis_mem k⟩
  have hnum : (d.form x (B.weight k • B.basis k)).num =
      (B.weight k : ℤ) * (d.form x (B.basis k)).num := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [d.intCast_form_num_of_mem_unfrozen_inf_dualSublattice x hk_mem,
      Rat.intCast_num_of_den_eq_one hden, map_nsmul, nsmul_eq_mul]
  change x + ((ε : ℤ) * (d.form x (B.weight k • B.basis k)).num) • B.basis k ∈
    d.dualSublattice
  rw [hnum, mul_left_comm, ← smul_smul, Nat.cast_smul_eq_nsmul ℤ, smul_comm (B.weight k)]
  exact d.dualSublattice.add_mem hx (d.dualSublattice.smul_mem _ (B.weight_smul_basis_mem k))

private theorem mutationTransvectionMap_form (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) (x y : N) :
    d.form (B.mutationTransvectionMap k hk ε x) (B.mutationTransvectionMap k hk ε y) =
      d.form x y := by
  have hk_mem : B.weight k • B.basis k ∈ d.unfrozen ⊓ d.dualSublattice :=
    ⟨d.unfrozen.nsmul_mem ((B.basis_mem_unfrozen_iff k).mpr hk) _, B.weight_smul_basis_mem k⟩
  have hx : ((d.form x (B.weight k • B.basis k)).num : ℚ) =
      (B.weight k : ℚ) * d.form x (B.basis k) := by
    rw [d.intCast_form_num_of_mem_unfrozen_inf_dualSublattice x hk_mem, map_nsmul, nsmul_eq_mul]
  have hy : ((d.form y (B.weight k • B.basis k)).num : ℚ) =
      (B.weight k : ℚ) * d.form y (B.basis k) := by
    rw [d.intCast_form_num_of_mem_unfrozen_inf_dualSublattice y hk_mem, map_nsmul, nsmul_eq_mul]
  change d.form (x + _ • B.basis k) (y + _ • B.basis k) = d.form x y
  simp only [map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
    d.form_self, mul_zero, add_zero, Int.cast_mul, hx, hy, d.form_skew (B.basis k) y]
  ring

/-- The fixed-data transvection automorphism `n ↦ n + ε {n, d_k e_k} e_k` associated to mutating
`B` twice with the same sign `ε` at unfrozen index `k`. -/
def mutationTransvection (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) : d.Equiv d where
  toLinearEquiv :=
    { B.mutationTransvectionMap k hk ε with
      invFun := B.mutationTransvectionMap k hk (-ε)
      left_inv := B.mutationTransvectionMap_comp_neg k hk (-ε) ε rfl
      right_inv := B.mutationTransvectionMap_comp_neg k hk ε (-ε) (neg_neg ε).symm }
  map_unfrozen_iff x := by
    have hk_uf : B.basis k ∈ d.unfrozen := (B.basis_mem_unfrozen_iff k).mpr hk
    let c : ℤ := (ε : ℤ) * (d.form x (B.weight k • B.basis k)).num
    change x + c • B.basis k ∈ d.unfrozen ↔ x ∈ d.unfrozen
    constructor
    · intro h
      simpa [c] using d.unfrozen.sub_mem h (d.unfrozen.smul_mem c hk_uf)
    · intro h
      exact d.unfrozen.add_mem h (d.unfrozen.smul_mem c hk_uf)
  map_dualSublattice_iff x := by
    constructor
    · intro hx
      have hback := B.mutationTransvectionMap_mem_dualSublattice k hk (-ε) hx
      change B.mutationTransvectionMap k hk (-ε) (B.mutationTransvectionMap k hk ε x) ∈
        d.dualSublattice at hback
      rwa [B.mutationTransvectionMap_comp_neg k hk (-ε) ε rfl x] at hback
    · exact B.mutationTransvectionMap_mem_dualSublattice k hk ε
  map_form := B.mutationTransvectionMap_form k hk ε

@[simp]
theorem mutationTransvection_apply (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) (n : N) :
    B.mutationTransvection k hk ε n =
      n + ((ε : ℤ) * (d.form n (B.weight k • B.basis k)).num) • B.basis k := by
  change (B.mutationTransvection k hk ε).toLinearEquiv n = _
  rfl

theorem mutationTransvection_apply_basis (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) (i : I) :
    B.mutationTransvection k hk ε (B.basis i) =
      B.basis i + ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk)) • B.basis k := by
  have hk_mem : B.weight k • B.basis k ∈ d.unfrozen ⊓ d.dualSublattice :=
    ⟨d.unfrozen.nsmul_mem ((B.basis_mem_unfrozen_iff k).mpr hk) _, B.weight_smul_basis_mem k⟩
  have hnum : (d.form (B.basis i) (B.weight k • B.basis k)).num =
      B.exchangeEntryInt i k (Or.inr hk) := by
    apply Int.cast_injective (α := ℚ)
    rw [d.intCast_form_num_of_mem_unfrozen_inf_dualSublattice (B.basis i) hk_mem,
      B.intCast_exchangeEntryInt i k (Or.inr hk), exchangeEntry_def, map_nsmul, nsmul_eq_mul,
      mul_comm (B.weight k : ℚ)]
  rw [mutationTransvection_apply, hnum]

@[simp]
theorem mutationTransvection_symm (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) :
    (B.mutationTransvection k hk ε).symm = B.mutationTransvection k hk (-ε) := by
  ext n
  rw [Equiv.symm_apply]
  rfl

end Transvection

section Mutate

variable {N N₁ N₂ : Type*}
  [AddCommGroup N] [Module.Finite ℤ N] [Module.Free ℤ N]
  [AddCommGroup N₁] [Module.Finite ℤ N₁] [Module.Free ℤ N₁]
  [AddCommGroup N₂] [Module.Finite ℤ N₂] [Module.Free ℤ N₂]
  {d : SkewLatticeDatum N} {d₁ : SkewLatticeDatum N₁} {d₂ : SkewLatticeDatum N₂}
  {I I' : Type*} [DecidableEq I]

private def mutationLinearMap (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) : N →ₗ[ℤ] N :=
  B.basis.constr ℤ fun i ↦
    if i = k then -B.basis k
    else B.basis i + ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ • B.basis k

private theorem mutationLinearMap_basis (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) (i : I) :
    B.mutationLinearMap k hk ε (B.basis i) =
      if i = k then -B.basis k
      else B.basis i + ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ • B.basis k :=
  B.basis.constr_basis ℤ _ i

private theorem mutationLinearMap_involutive (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    Function.Involutive (B.mutationLinearMap k hk ε) := by
  intro x
  have hcomp : (B.mutationLinearMap k hk ε).comp (B.mutationLinearMap k hk ε) = LinearMap.id := by
    refine B.basis.ext fun i ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, B.mutationLinearMap_basis]
    split_ifs with hi
    · subst hi
      simp [B.mutationLinearMap_basis]
    · simp [B.mutationLinearMap_basis, hi, smul_neg]
  exact DFunLike.congr_fun hcomp x

private def mutationLinearEquiv (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) : N ≃ₗ[ℤ] N :=
  LinearEquiv.ofInvolutive (B.mutationLinearMap k hk ε)
    (B.mutationLinearMap_involutive k hk ε)

private theorem mutationLinearEquiv_basis (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) (i : I) :
    B.mutationLinearEquiv k hk ε (B.basis i) =
      if i = k then -B.basis k
      else B.basis i + ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ • B.basis k :=
  B.mutationLinearMap_basis k hk ε i

private theorem mutate_span_unfrozen (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    Submodule.span ℤ (B.basis.map (B.mutationLinearEquiv k hk ε) '' B.unfrozenIndex) =
      d.unfrozen := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩
    rw [Module.Basis.map_apply, B.mutationLinearEquiv_basis]
    have hk_uf : B.basis k ∈ d.unfrozen := (B.basis_mem_unfrozen_iff k).mpr hk
    have hbi : B.basis i ∈ d.unfrozen := (B.basis_mem_unfrozen_iff i).mpr hi
    split_ifs
    · exact d.unfrozen.neg_mem hk_uf
    · exact d.unfrozen.add_mem hbi (d.unfrozen.smul_mem _ hk_uf)
  · rw [← B.span_unfrozen, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hk_mem : -B.basis k ∈
        Submodule.span ℤ (B.basis.map (B.mutationLinearEquiv k hk ε) '' B.unfrozenIndex) := by
      refine Submodule.subset_span ⟨k, hk, ?_⟩
      simp [Module.Basis.map_apply, B.mutationLinearEquiv_basis]
    by_cases hik : i = k
    · subst hik
      simpa using Submodule.neg_mem _ hk_mem
    · have hbi : B.basis i + ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ • B.basis k ∈
          Submodule.span ℤ (B.basis.map (B.mutationLinearEquiv k hk ε) '' B.unfrozenIndex) := by
        refine Submodule.subset_span ⟨i, hi, ?_⟩
        simp [Module.Basis.map_apply, B.mutationLinearEquiv_basis, hik]
      have hadd := Submodule.add_mem _ hbi
        (Submodule.smul_mem _ ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ hk_mem)
      simpa [smul_neg, add_assoc] using hadd

private theorem mutate_span_dualSublattice (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    Submodule.span ℤ (Set.range fun j ↦
      B.weight j • (B.basis.map (B.mutationLinearEquiv k hk ε)) j) = d.dualSublattice := by
  have hsmul (i : I) (a : ℤ) :
      B.weight i • a • B.basis k = ((B.weight i : ℤ) * a) • B.basis k := by
    rw [← Nat.cast_smul_eq_nsmul ℤ (B.weight i), smul_smul]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    dsimp only
    rw [Module.Basis.map_apply, B.mutationLinearEquiv_basis]
    have hk_mem : B.weight k • B.basis k ∈ d.dualSublattice := B.weight_smul_basis_mem k
    have hbi : B.weight i • B.basis i ∈ d.dualSublattice := B.weight_smul_basis_mem i
    split_ifs with hik
    · subst hik
      rw [smul_neg]
      exact d.dualSublattice.neg_mem hk_mem
    · rw [smul_add, hsmul, B.weight_mul_posPart_exchangeEntryInt hk ε i, mul_comm, ← smul_smul,
        Nat.cast_smul_eq_nsmul ℤ]
      exact d.dualSublattice.add_mem hbi (d.dualSublattice.smul_mem _ hk_mem)
  · rw [← B.span_dualSublattice, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hk_mem : B.weight k • (-B.basis k) ∈ Submodule.span ℤ (Set.range fun j ↦
        B.weight j • (B.basis.map (B.mutationLinearEquiv k hk ε)) j) := by
      refine Submodule.subset_span ⟨k, ?_⟩
      simp [Module.Basis.map_apply, B.mutationLinearEquiv_basis]
    by_cases hik : i = k
    · subst hik
      rw [smul_neg] at hk_mem
      simpa using Submodule.neg_mem _ hk_mem
    · have hbi : B.weight i •
          (B.basis i + ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ • B.basis k) ∈
          Submodule.span ℤ (Set.range fun j ↦
            B.weight j • (B.basis.map (B.mutationLinearEquiv k hk ε)) j) := by
        refine Submodule.subset_span ⟨i, ?_⟩
        simp [Module.Basis.map_apply, B.mutationLinearEquiv_basis, hik]
      rw [smul_add, hsmul, B.weight_mul_posPart_exchangeEntryInt hk ε i, mul_comm, ← smul_smul,
        Nat.cast_smul_eq_nsmul ℤ] at hbi
      have hadd := Submodule.add_mem _ hbi
        (Submodule.smul_mem _ (-(ε : ℤ) * B.exchangeEntryInt k i (Or.inl hk))⁺ hk_mem)
      simpa [smul_neg, add_assoc] using hadd

/-- Signed mutation of an adapted basis at an unfrozen direction `k` with sign `ε ∈ {1, -1}`:
`e'_k = -e_k` and `e'_i = e_i + [ε ε_{ik}]₊ e_k` for `i ≠ k`, retaining `I_uf` and weights. -/
def mutate (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    d.AdaptedBasis I where
  basis := B.basis.map (B.mutationLinearEquiv k hk ε)
  unfrozenIndex := B.unfrozenIndex
  span_unfrozen := B.mutate_span_unfrozen k hk ε
  weight := B.weight
  weight_pos := B.weight_pos
  span_dualSublattice := B.mutate_span_dualSublattice k hk ε

@[simp]
theorem mutate_unfrozenIndex (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    (B.mutate k hk ε).unfrozenIndex = B.unfrozenIndex :=
  (rfl)

@[simp]
theorem mutate_weight (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    (B.mutate k hk ε).weight = B.weight :=
  (rfl)

@[simp]
theorem mutate_basis_self (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) :
    (B.mutate k hk ε).basis k = -B.basis k := by
  change B.mutationLinearEquiv k hk ε (B.basis k) = -B.basis k
  simp [B.mutationLinearEquiv_basis]

theorem mutate_basis_of_ne (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ)
    {i : I} (hi : i ≠ k) :
    (B.mutate k hk ε).basis i =
      B.basis i + ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ • B.basis k := by
  change B.mutationLinearEquiv k hk ε (B.basis i) = _
  simp [B.mutationLinearEquiv_basis, hi]

/-- Mutating an adapted basis negates the pivot vector in `B.unfrozenBasis`. -/
theorem mutate_unfrozenBasis_self (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) :
    ((B.mutate k hk ε).unfrozenBasis ⟨k, by simpa using hk⟩ : N) =
      -(B.unfrozenBasis ⟨k, hk⟩ : N) := by
  simp

/-- Away from the pivot, `unfrozenBasis` mutates by the signed exchange formula restricted to
unfrozen vectors. -/
theorem mutate_unfrozenBasis_of_ne (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) {i : I} (hi : i ∈ B.unfrozenIndex) (hik : i ≠ k) :
    ((B.mutate k hk ε).unfrozenBasis ⟨i, by simpa using hi⟩ : N) =
      (B.unfrozenBasis ⟨i, hi⟩ : N) + ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk))⁺ •
        (B.unfrozenBasis ⟨k, hk⟩ : N) := by
  simp [B.mutate_basis_of_ne k hk ε hik]

@[simp]
theorem exchangeEntry_mutate_self_right (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) (i : I) :
    (B.mutate k hk ε).exchangeEntry i k = -B.exchangeEntry i k := by
  by_cases hi : i = k
  · subst hi; simp
  · simp [exchangeEntry_def, B.mutate_basis_of_ne k hk ε hi]

@[simp]
theorem exchangeEntry_mutate_self_left (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) (j : I) :
    (B.mutate k hk ε).exchangeEntry k j = -B.exchangeEntry k j := by
  rw [exchangeEntry_def, exchangeEntry_def, mutate_basis_self, mutate_weight, map_neg,
    LinearMap.neg_apply, neg_mul]
  by_cases hj : j = k
  · subst hj; simp
  · rw [B.mutate_basis_of_ne k hk ε hj, map_add, map_zsmul, d.form_self, smul_zero, add_zero]

@[simp]
theorem exchangeEntryInt_mutate_self_right (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) (i : I)
    (h : i ∈ (B.mutate k hk ε).unfrozenIndex ∨ k ∈ (B.mutate k hk ε).unfrozenIndex) :
    (B.mutate k hk ε).exchangeEntryInt i k h = -B.exchangeEntryInt i k (Or.inr hk) := by
  apply Int.cast_injective (α := ℚ)
  simp

@[simp]
theorem exchangeEntryInt_mutate_self_left (B : d.AdaptedBasis I) (k : I)
    (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ) (j : I)
    (h : k ∈ (B.mutate k hk ε).unfrozenIndex ∨ j ∈ (B.mutate k hk ε).unfrozenIndex) :
    (B.mutate k hk ε).exchangeEntryInt k j h = -B.exchangeEntryInt k j (Or.inl hk) := by
  apply Int.cast_injective (α := ℚ)
  simp

/-- Opposite-sign mutations of an adapted basis are mutually inverse. -/
@[simp]
theorem mutate_mutate_neg (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ)
    (hk' : k ∈ (B.mutate k hk ε).unfrozenIndex) :
    (B.mutate k hk ε).mutate k hk' (-ε) = B := by
  ext i
  by_cases hi : i = k
  · subst hi
    simp
  · rw [(B.mutate k hk ε).mutate_basis_of_ne k hk' (-ε) hi,
      B.mutate_basis_of_ne k hk ε hi]
    simp [smul_neg, add_assoc]

/-- Mutating twice with the same sign equals transporting the adapted basis along the pivot
transvection automorphism. -/
theorem mutate_mutate_self (B : d.AdaptedBasis I) (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ)
    (hk' : k ∈ (B.mutate k hk ε).unfrozenIndex) :
    (B.mutate k hk ε).mutate k hk' ε = B.map (B.mutationTransvection k hk ε) := by
  ext i
  rw [map_basis_apply, B.mutationTransvection_apply_basis]
  by_cases hi : i = k
  · subst hi; simp
  · rw [(B.mutate k hk ε).mutate_basis_of_ne k hk' ε hi,
      B.mutate_basis_of_ne k hk ε hi, B.exchangeEntryInt_mutate_self_right k hk ε i _,
      B.mutate_basis_self, mul_neg, smul_neg, add_assoc, ← sub_eq_add_neg, ← sub_smul]
    simpa [negPart_def] using congrArg (fun c : ℤ ↦ B.basis i + c • B.basis k)
      (posPart_sub_negPart ((ε : ℤ) * B.exchangeEntryInt i k (Or.inr hk)))

/-- Transporting along a skew lattice equivalence commutes with signed mutation. -/
theorem map_mutate (B : d₁.AdaptedBasis I) (e : d₁.Equiv d₂) (k : I) (hk : k ∈ B.unfrozenIndex)
    (ε : ℤˣ) (hk' : k ∈ (B.map e).unfrozenIndex) :
    (B.map e).mutate k hk' ε = (B.mutate k hk ε).map e := by
  ext i
  by_cases hi : i = k
  · subst hi; simp
  · rw [(B.map e).mutate_basis_of_ne k hk' ε hi, map_basis_apply, map_basis_apply,
      map_basis_apply, B.mutate_basis_of_ne k hk ε hi]
    simp [map_add]

/-- Relabelling the index set commutes with signed mutation. -/
theorem reindex_mutate {I' : Type*} [DecidableEq I'] (B : d.AdaptedBasis I) (e : I ≃ I')
    (k : I) (hk : k ∈ B.unfrozenIndex) (ε : ℤˣ)
    (hk' : e k ∈ (B.reindex e).unfrozenIndex) :
    (B.reindex e).mutate (e k) hk' ε = (B.mutate k hk ε).reindex e := by
  ext i
  by_cases hi : i = e k
  · subst hi; simp
  · have hsymm : e.symm i ≠ k := fun h ↦ hi (by simpa [h] using (e.apply_symm_apply i).symm)
    rw [(B.reindex e).mutate_basis_of_ne _ hk' ε hi, reindex_basis_apply, reindex_basis_apply,
      reindex_basis_apply, B.mutate_basis_of_ne k hk ε hsymm]
    simp

/-- Apply a list of signed mutations at unfrozen directions in reading order. -/
def mutateWord (B : d.AdaptedBasis I) :
    (w : List (I × ℤˣ)) → (∀ p ∈ w, p.1 ∈ B.unfrozenIndex) → d.AdaptedBasis I
  | [], _ => B
  | (k, ε) :: w, hw =>
    (B.mutate k (hw (k, ε) (by simp)) ε).mutateWord w fun p hp ↦ by
      simpa using hw p (by simp [hp])

@[simp]
theorem mutateWord_nil (B : d.AdaptedBasis I)
    (hw : ∀ p ∈ ([] : List (I × ℤˣ)), p.1 ∈ B.unfrozenIndex) :
    B.mutateWord [] hw = B :=
  (rfl)

@[simp]
theorem mutateWord_cons (B : d.AdaptedBasis I) (k : I) (ε : ℤˣ) (w : List (I × ℤˣ))
    (hw : ∀ p ∈ (k, ε) :: w, p.1 ∈ B.unfrozenIndex) :
    B.mutateWord ((k, ε) :: w) hw =
      (B.mutate k (hw (k, ε) (by simp)) ε).mutateWord w fun p hp ↦ by
        simpa using hw p (by simp [hp]) :=
  (rfl)

@[simp]
theorem mutateWord_unfrozenIndex (B : d.AdaptedBasis I) (w : List (I × ℤˣ))
    (hw : ∀ p ∈ w, p.1 ∈ B.unfrozenIndex) :
    (B.mutateWord w hw).unfrozenIndex = B.unfrozenIndex := by
  induction w generalizing B with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨k, ε⟩
    rw [mutateWord_cons, ih, B.mutate_unfrozenIndex]

@[simp]
theorem mutateWord_weight (B : d.AdaptedBasis I) (w : List (I × ℤˣ))
    (hw : ∀ p ∈ w, p.1 ∈ B.unfrozenIndex) :
    (B.mutateWord w hw).weight = B.weight := by
  induction w generalizing B with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨k, ε⟩
    rw [mutateWord_cons, ih, B.mutate_weight]

theorem mutateWord_append (B : d.AdaptedBasis I) (u v : List (I × ℤˣ))
    (hu : ∀ p ∈ u, p.1 ∈ B.unfrozenIndex)
    (hv : ∀ p ∈ v, p.1 ∈ (B.mutateWord u hu).unfrozenIndex) :
    B.mutateWord (u ++ v) (fun p hp ↦ by
      rcases List.mem_append.mp hp with h | h
      · exact hu p h
      · simpa only [mutateWord_unfrozenIndex] using hv p h) =
      (B.mutateWord u hu).mutateWord v hv := by
  induction u generalizing B with
  | nil => rfl
  | cons p u ih =>
    rcases p with ⟨k, ε⟩
    simp only [List.cons_append, mutateWord_cons]
    exact ih (B.mutate k (hu (k, ε) (by simp)) ε) _ _

/-- Reversing a signed mutation word and negating every sign inverts its action. -/
theorem mutateWord_reverse_neg (B : d.AdaptedBasis I) (w : List (I × ℤˣ))
    (hw : ∀ p ∈ w, p.1 ∈ B.unfrozenIndex) :
    (B.mutateWord w hw).mutateWord (w.reverse.map fun p ↦ (p.1, -p.2)) (fun p hp ↦ by
      simp only [List.mem_map, List.mem_reverse] at hp
      rcases hp with ⟨q, hq, rfl⟩
      simpa only [mutateWord_unfrozenIndex] using hw q hq) = B := by
  induction w generalizing B with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨k, ε⟩
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, mutateWord_cons]
    rw [mutateWord_append]
    · simp only [ih, mutateWord_cons, mutateWord_nil, B.mutate_mutate_neg]
    · intro q hq
      simp only [List.mem_map, List.mem_reverse] at hq
      rcases hq with ⟨r, hr, rfl⟩
      simpa only [mutateWord_unfrozenIndex, mutate_unfrozenIndex] using hw r (by simp [hr])
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      simp only [mutateWord_unfrozenIndex, mutate_unfrozenIndex]
      exact hw (k, ε) (by simp)

/-- Congruence for `mutateWord` under equality of the starting adapted basis. -/
theorem mutateWord_congr {B₁ B₂ : d.AdaptedBasis I} (h : B₁ = B₂) (w : List (I × ℤˣ))
    (hw₁ : ∀ p ∈ w, p.1 ∈ B₁.unfrozenIndex) (hw₂ : ∀ p ∈ w, p.1 ∈ B₂.unfrozenIndex) :
    B₁.mutateWord w hw₁ = B₂.mutateWord w hw₂ := by
  subst h
  rfl

/-- Transporting along a skew lattice equivalence commutes with signed mutation words. -/
theorem map_mutateWord (B : d₁.AdaptedBasis I) (e : d₁.Equiv d₂) (w : List (I × ℤˣ))
    (hw : ∀ p ∈ w, p.1 ∈ B.unfrozenIndex) :
    (B.map e).mutateWord w (fun p hp ↦ by simpa using hw p hp) =
      (B.mutateWord w hw).map e := by
  induction w generalizing B with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨k, ε⟩
    simp only [mutateWord_cons]
    refine (mutateWord_congr (B.map_mutate e k (hw (k, ε) (by simp)) ε _) w _
      (fun p hp ↦ by simpa using hw p (by simp [hp]))).trans ?_
    exact ih (B.mutate k (hw (k, ε) (by simp)) ε) _

/-- Index relabelling commutes with signed mutation words. -/
theorem reindex_mutateWord {I' : Type*} [DecidableEq I'] (B : d.AdaptedBasis I) (e : I ≃ I')
    (w : List (I × ℤˣ)) (hw : ∀ p ∈ w, p.1 ∈ B.unfrozenIndex) :
    (B.reindex e).mutateWord (w.map fun p ↦ (e p.1, p.2)) (fun p hp ↦ by
      simp only [List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      exact (B.mem_reindex_unfrozenIndex_iff e (e q.1)).mpr (by simpa using hw q hq)) =
      (B.mutateWord w hw).reindex e := by
  induction w generalizing B with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨k, ε⟩
    simp only [List.map_cons, mutateWord_cons]
    refine (mutateWord_congr (B.reindex_mutate e k (hw (k, ε) (by simp)) ε _) _ _
      (fun p hp ↦ by
        simp only [List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        simpa [Equiv.image_eq_preimage_symm] using hw q (by simp [hq]))).trans ?_
    exact ih (B.mutate k (hw (k, ε) (by simp)) ε) _

end Mutate

end AdaptedBasis

end TauCeti.SkewLatticeDatum
