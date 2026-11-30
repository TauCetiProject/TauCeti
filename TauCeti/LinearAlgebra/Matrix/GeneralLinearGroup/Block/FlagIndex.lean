/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block

/-!
# The complete flag index inside a parahoric

Refining a block flag to a complete flag amounts to choosing a flag in each diagonal block.
Accordingly, for the triangular congruence subgroup `B`, its containing parahoric `P`, and the
block diagonal subgroup `L`, the relative indices `[P : B]` and `[L : L ∩ B]` agree. This lets one
count a complete flag by first counting block flags and then counting their refinements.

The flag count is used in `New.FrobeniusCycle.index_mul_finrank_defectConditions_le` in
`grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1).
-/

public section

open Matrix

namespace TauCeti

variable {m α R : Type*} [Fintype m] [LinearOrder α] [CommRing R]

namespace BlockTriangularGroup

/-- An invertible block upper triangular matrix is upper triangular if and only if its diagonal
blocks are upper triangular, provided the block labelling is monotone in the matrix index. -/
theorem mem_upperTriangularGroup_iff_diagBlocks [LinearOrder m] {b : m → α} (hb : Monotone b)
    (g : blockTriangularGroup R b) :
    (g : GL m R) ∈ upperTriangularGroup m R ↔
      ∀ a, ((diagBlocks R b g a : GL {i // b i = a} R) :
        Matrix {i // b i = a} {i // b i = a} R).IsUpperTriangular := by
  constructor
  · intro hg a i j hji
    simpa only [diagBlocks_apply, coe_diagBlock, toSquareBlock_def, of_apply, id_eq] using
      UpperTriangularGroup.mem_iff.mp hg hji
  · intro hg
    apply UpperTriangularGroup.mem_iff.mpr
    intro i j hji
    obtain h | h := (hb hji.le).lt_or_eq
    · exact mem_blockTriangularGroup_iff.mp g.property h
    · simpa only [diagBlocks_apply, coe_diagBlock, toSquareBlock_def, of_apply] using
        hg (b i) (i := ⟨i, rfl⟩) (j := ⟨j, h⟩) hji

/-- Inserting diagonal blocks gives an element of the Levi subgroup with the same labels. -/
theorem blockDiagonalHom_mem_leviSubgroup [DecidableEq m] [Fintype α] {b : m → α}
    (u : (a : α) → GL {i // b i = a} R) :
    (blockDiagonalHom R b u : GL m R) ∈ leviSubgroup b R := by
  apply (mem_leviSubgroup b).mpr
  intro i j hij
  rw [coe_blockDiagonalHom, reindex_apply, submatrix_apply, blockDiagonal'_apply, dite_eq_right]
  simpa only [Equiv.sigmaFiberEquiv_symm_apply_fst] using hij

end BlockTriangularGroup

open BlockTriangularGroup

variable [LinearOrder m]

/-- The finite-label comparison, using the homomorphism that reduces the diagonal blocks. -/
private theorem relIndex_upperTriangularCongruenceSubgroup_parahoricSubgroup_of_finite
    [Finite α] {b : m → α} (hb : Monotone b) {I : Ideal R} (hI : I ≤ Ring.jacobson R) :
    (upperTriangularCongruenceSubgroup m I).relIndex (parahoricSubgroup (OrderDual.toDual ∘ b) I) =
      (upperTriangularCongruenceSubgroup m I).relIndex (leviSubgroup b R) := by
  let := Fintype.ofFinite α
  let B := upperTriangularCongruenceSubgroup m I
  let P := parahoricSubgroup (OrderDual.toDual ∘ b) I
  let L := leviSubgroup b R
  let ρ := GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)
  let Q := blockTriangularGroup (R ⧸ I) b
  have hL : L ≤ P := leviSubgroup_le_parahoricSubgroup (OrderDual.toDual ∘ b) I
  have hred (g : P) : ρ (g : GL m R) ∈ Q :=
    mem_blockTriangularGroup_iff.mpr fun _ _ hij ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_parahoricSubgroup _ I |>.mp g.property _ _ hij)
  -- The kernel consists of matrices with identity diagonal blocks modulo `I`.
  let δ := (diagBlocks (R ⧸ I) b).comp ((ρ.comp P.subtype).codRestrict Q hred)
  have hker : δ.ker ≤ B.subgroupOf P := by
    intro g hg
    refine Subgroup.mem_subgroupOf.mpr (map_mem_upperTriangularGroup_iff.mp ?_)
    apply (mem_upperTriangularGroup_iff_diagBlocks hb (⟨ρ g, hred g⟩ : Q)).mpr
    have hd : diagBlocks (R ⧸ I) b (⟨ρ g, hred g⟩ : Q) = 1 := MonoidHom.mem_ker.mp hg
    rw [hd]
    intro a
    simpa only [Pi.one_apply, Units.val_one] using
      (Matrix.blockTriangular_one (R := R ⧸ I) (b := (id : {i // b i = a} → {i // b i = a})))
  -- Each invertible residue block lifts, and the lifts assemble into a Levi element.
  have htop : (L.subgroupOf P).map δ = ⊤ := by
    refine eq_top_iff.mpr fun t _ ↦ ?_
    let := isLocalHom_of_le_jacobson hI
    choose u hu using fun a ↦ GeneralLinearGroup.map_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective (t a)
    let g := blockDiagonalHom R b u
    have hg : (g : GL m R) ∈ L := blockDiagonalHom_mem_leviSubgroup u
    let l : P := ⟨g, hL hg⟩
    refine ⟨l, hg, ?_⟩
    have hδl : δ l = diagBlocks (R ⧸ I) b (⟨ρ (g : GL m R), hred l⟩ : Q) := rfl
    rw [hδl]
    funext a
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    have hentry : g.val.val i j = (u a).val i j := by
      simpa only [diagBlocks_apply, coe_diagBlock, toSquareBlock_def, of_apply] using
        congrArg (fun z : GL {i // b i = a} R ↦ z.val i j)
          (congrFun (diagBlocks_blockDiagonalHom u) a)
    simp only [diagBlocks_apply, coe_diagBlock, toSquareBlock_def, of_apply, ρ,
      GeneralLinearGroup.map_apply]
    rw [hentry]
    exact congrArg (fun z : GL {i // b i = a} (R ⧸ I) ↦ z.val i j) (hu a)
  let H := B.subgroupOf P
  have hpre : (H.map δ).comap δ = H := by
    rw [Subgroup.comap_map_eq, sup_eq_left.mpr hker]
  have hrange : δ.range = ⊤ := top_unique (htop ▸ Subgroup.map_le_range _ _)
  calc
    B.relIndex P = ((H.map δ).comap δ).index := congrArg Subgroup.index hpre.symm
    _ = (H.map δ).relIndex δ.range := (H.map δ).index_comap δ
    _ = (H.map δ).relIndex ((L.subgroupOf P).map δ) := by rw [htop, hrange]
    _ = H.relIndex (L.subgroupOf P) := by rw [← Subgroup.relIndex_comap, hpre]
    _ = B.relIndex L := Subgroup.relIndex_subgroupOf hL

/-- For an ideal in the Jacobson radical, the index of the triangular congruence subgroup
inside a containing parahoric equals the index of its intersection with the block diagonal
subgroup. Use the dual index order for lower triangular congruences. -/
theorem relIndex_upperTriangularCongruenceSubgroup_parahoricSubgroup
    {τ : m → α} (hτ : Antitone τ) {I : Ideal R} (hI : I ≤ Ring.jacobson R) :
    (upperTriangularCongruenceSubgroup m I).relIndex (parahoricSubgroup τ I) =
      (upperTriangularCongruenceSubgroup m I).relIndex (leviSubgroup τ R) := by
  classical
  let b : m → (Set.range τ)ᵒᵈ := fun i ↦ OrderDual.toDual ⟨τ i, Set.mem_range_self i⟩
  have := (Set.finite_range τ).to_subtype
  have hb : Monotone b := fun _ _ h ↦ hτ h
  have hP : parahoricSubgroup (OrderDual.toDual ∘ b) I = parahoricSubgroup τ I := by
    ext g
    simp only [mem_parahoricSubgroup]
    rfl
  have hb_eq (i j : m) : b i = b j ↔ τ i = τ j :=
    ⟨congrArg (fun s : (Set.range τ)ᵒᵈ ↦ s.val),
      fun h ↦ congrArg OrderDual.toDual (Subtype.ext h)⟩
  have hL : leviSubgroup b R = leviSubgroup τ R := by
    ext g
    simp only [mem_leviSubgroup, ne_eq, hb_eq]
  rw [← hP, ← hL]
  exact relIndex_upperTriangularCongruenceSubgroup_parahoricSubgroup_of_finite hb hI

end TauCeti
