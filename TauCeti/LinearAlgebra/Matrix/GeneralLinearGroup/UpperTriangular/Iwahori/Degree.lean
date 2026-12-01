/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# The number of cosets in a dominant pro-`p` Iwahori double coset

Let `K` be a field with a valuation subring `𝒪` and valuation `v`, and let `I₁ ⊆ GL_m(K)` be the
image of the pro-`p` Iwahori subgroup `TauCeti.iwahoriOne m 𝒪`. For a diagonal matrix `t` that
is *dominant*, `v (t i) ≤ v (t j)` for `i ≤ j`, the cosets `h I₁` contained in `I₁ t I₁` are in
bijection with `I₁ ⧸ (I₁ ∩ t I₁ t⁻¹)`, and this file counts them:

`[I₁ : I₁ ∩ t I₁ t⁻¹] = ∏_{i < j} [𝒪 : {x | v x ≤ v (t i / t j)}]`

(`TauCeti.relIndex_toConjAct_diagGL_smul_map_iwahoriOne`). This number is the degree of `t`: on
`I₁`-fixed vectors of a smooth representation the operator of `I₁ t I₁` is the degree times
`U_t = e_{I₁} ∘ ρ(t)`
(`Representation.doubleCosetOperator_diagGL_apply_eq_prod_relIndex_smul_uOperator`). For the ring
of integers of a nonarchimedean local field with residue field of `q` elements, the factor at
`(i, j)` is classically `q ^ (ord (t i) - ord (t j)) = |t j / t i|`; the indices are not
converted to absolute values here.

## The count

By the Iwahori factorisation every `k ∈ I₁` is `u * l` with `u ∈ I₁` upper unitriangular and `l`
lower triangular; conjugation by the dominant `t⁻¹` keeps `l` in `I₁`, so `k` and `u` have the
same coset modulo `I₁ ∩ t I₁ t⁻¹`. An upper-unitriangular `w` lies in `t I₁ t⁻¹` exactly when
`v (w i j) ≤ v (t i / t j)` for `i < j`
(`TauCeti.diagGL_inv_mul_mul_mem_map_iwahoriOne_iff`). For a family `c` of classes
`c (i, j) ∈ 𝒪 ⧸ {x | v x ≤ v (t i / t j)}` let `r c ∈ I₁` be the upper-unitriangular matrix with
chosen representatives as entries. Then `c ↦ r c` is injective modulo `I₁ ∩ t I₁ t⁻¹`: the
entries of `u⁻¹ * r c` determine `c`, column by column from the bottom up, since multiplying by
the upper-unitriangular `u⁻¹` changes an entry only by entries below it. When there are finitely
many families, this injectivity for a fixed `u` makes the families of classes of the entries of
`u⁻¹ * r c` exhaust all families, so some `r c` has the coset of `u`; otherwise both sides of the
count are infinite, and both indices are `0`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §2.
* The count by upper-unitriangular representatives follows grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
  `grh/src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` (`New.iwahoriDegree`,
  `New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul`); here it is stated as an index for an
  arbitrary valuation subring, the infinite case included.
-/

public section

namespace TauCeti

open Matrix
open scoped Pointwise

variable {K : Type*} [Field K] (A : ValuationSubring K) {m : Type*} [Fintype m] [LinearOrder m]

/-- **Conjugating an upper-unitriangular matrix into `I₁`.** For an upper-unitriangular `u` and a
diagonal `t`, the conjugate `(diag t)⁻¹ * u * diag t` lies in the pro-`p` Iwahori subgroup `I₁`
exactly when `v (u i j) ≤ v (t i / t j)` for all `i < j`; equivalently, `u` lies in
`diag t * I₁ * (diag t)⁻¹`. -/
theorem diagGL_inv_mul_mul_mem_map_iwahoriOne_iff {t : m → Kˣ} {u : GL m K}
    (hu : u ∈ upperUnitriangularGroup m K) :
    (diagGL t)⁻¹ * u * diagGL t ∈
        (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ↔
      ∀ ⦃i j⦄, i < j → A.valuation ((u : Matrix m m K) i j) ≤ A.valuation ((t i : K) / t j) := by
  -- Conjugation divides the entry `(i, j)` by `t i / t j`.
  have hdiv (i j : m) : A.valuation ((((t i)⁻¹ : Kˣ) : K) * (u : Matrix m m K) i j * t j) ≤ 1 ↔
      A.valuation ((u : Matrix m m K) i j) ≤ A.valuation ((t i : K) / t j) := by
    have hpos : 0 < A.valuation ((t i : K) / t j) := by simp [pos_iff_ne_zero]
    rw [← div_le_one₀ hpos, ← map_div₀, Units.val_inv_eq_inv_val]
    congr! 2
    field_simp
  have hu' := UpperUnitriangularGroup.mem_iff.mp hu
  have hlow {i j : m} (hji : j < i) : (u : Matrix m m K) i j = 0 := hu'.isUpperTriangular hji
  rw [mem_map_iwahoriOne_iff]
  simp only [diagGL_inv_mul_mul_apply]
  refine ⟨fun ⟨h1, _, _⟩ i j _ ↦ (hdiv i j).mp (h1 i j), fun h ↦ ⟨fun i j ↦ ?_, fun i j hji ↦ ?_,
    fun i ↦ ?_⟩⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hdiv i j).mpr (h hij)
    · simp [hu'.apply_diag]
    · simp [hlow hji]
  · simp [hlow hji]
  · simp [hu'.apply_diag]

/-! ### Upper-unitriangular representatives of the cosets -/

section Representatives

variable {A} (t : m → Kˣ)

/-- The families of classes `c (i, j) ∈ 𝒪 ⧸ {x | v x ≤ v (t i / t j)}` over the pairs `i < j`. -/
private abbrev Classes : Type _ :=
  ∀ p : {p : m × m // p.1 < p.2}, A.toSubring.toAddSubgroup ⧸
    (A.valuation.leAddSubgroup (A.valuation ((t p.val.1 : K) / t p.val.2))).addSubgroupOf
      A.toSubring.toAddSubgroup

variable {t}

omit [Fintype m] [LinearOrder m] in
/-- Two elements of `𝒪` have the same class modulo `{x | v x ≤ γ}` exactly when
`v (a - b) ≤ γ`. -/
private theorem mk_eq_mk_iff_valuation_sub_le {γ : A.ValueGroup}
    (a b : A.toSubring.toAddSubgroup) :
    (QuotientAddGroup.mk a : A.toSubring.toAddSubgroup ⧸
        (A.valuation.leAddSubgroup γ).addSubgroupOf A.toSubring.toAddSubgroup) =
        QuotientAddGroup.mk b ↔
      A.valuation ((a : K) - b) ≤ γ := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, Valuation.mem_leAddSubgroup_iff]
  simp [Valuation.map_sub_swap, neg_add_eq_sub]

omit [Fintype m] [LinearOrder m] in
/-- An element of `𝒪` has the zero class modulo `{x | v x ≤ γ}` exactly when `v a ≤ γ`. -/
private theorem mk_eq_zero_iff_valuation_le {γ : A.ValueGroup}
    (a : A.toSubring.toAddSubgroup) :
    (QuotientAddGroup.mk a : A.toSubring.toAddSubgroup ⧸
        (A.valuation.leAddSubgroup γ).addSubgroupOf A.toSubring.toAddSubgroup) = 0 ↔
      A.valuation (a : K) ≤ γ := by
  simpa using mk_eq_mk_iff_valuation_sub_le a 0

/-- The upper-unitriangular matrix whose entries above the diagonal are the chosen representatives
of a family of classes. -/
private noncomputable def classRep (c : Classes (A := A) t) : upperUnitriangularGroup m K :=
  upperUnitriangularOfEntries fun p ↦ ((Quotient.out (c p) : A.toSubring.toAddSubgroup) : K)

/-- The entries of `classRep c`: `1` on the diagonal, the representatives above it, `0` below. -/
private theorem classRep_apply (c : Classes (A := A) t) (i j : m) :
    ((classRep c : GL m K) : Matrix m m K) i j =
      if i = j then 1 else if h : i < j then
        ((Quotient.out (c ⟨(i, j), h⟩) : A.toSubring.toAddSubgroup) : K) else 0 := by
  rw [classRep, coe_upperUnitriangularOfEntries_apply]
  split_ifs with h1 h2
  · subst h1
    exact unitDiagonalMatrixOfEntries_apply_self _ _ _
  · exact unitDiagonalMatrixOfEntries_apply_of_mem _ _ h1 h2
  · exact unitDiagonalMatrixOfEntries_apply_of_notMem _ _ h1 h2

/-- The representative `classRep c` lies in the pro-`p` Iwahori subgroup `I₁`. -/
private theorem classRep_mem_map_iwahoriOne (c : Classes (A := A) t) :
    (classRep c : GL m K) ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  rw [mem_map_iwahoriOne_iff]
  refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [classRep_apply]
    split_ifs with hij h
    · simp
    · exact (A.valuation_le_one_iff _).mpr (Quotient.out (c ⟨(i, j), h⟩)).property
    · simp
  · simp [classRep_apply, hji.ne', hji.not_gt]
  · simp

/-- Two families of classes agree when, for one upper-unitriangular `u`, the entries of
`u⁻¹ * classRep c` and `u⁻¹ * classRep d` are congruent modulo `{x | v x ≤ v (t i / t j)}`. The
entries are compared column by column, from the bottom up: multiplying on the left by `u⁻¹`
changes an entry only by multiples of the entries below it. -/
private theorem eq_of_valuation_inv_mul_classRep_sub_le {u : GL m K}
    (hu : u ∈ upperUnitriangularGroup m K) {c d : Classes (A := A) t}
    (h : ∀ p : {p : m × m // p.1 < p.2},
      A.valuation (((u⁻¹ * classRep c : GL m K) : Matrix m m K) p.val.1 p.val.2 -
        ((u⁻¹ * classRep d : GL m K) : Matrix m m K) p.val.1 p.val.2) ≤
          A.valuation ((t p.val.1 : K) / t p.val.2)) :
    c = d := by
  have hu' : ((u⁻¹ : GL m K) : Matrix m m K).IsUpperUnitriangular :=
    UpperUnitriangularGroup.mem_iff.mp (inv_mem hu)
  suffices ∀ j i (hij : i < j), c ⟨(i, j), hij⟩ = d ⟨(i, j), hij⟩ from
    funext fun ⟨(i, j), hij⟩ ↦ this j i hij
  intro j i
  induction i using WellFoundedGT.induction with | ind i ih =>
  intro hij
  -- Below row `i`, column `j` of `classRep c - classRep d` vanishes.
  set D : Matrix m m K :=
    ((classRep c : GL m K) : Matrix m m K) - ((classRep d : GL m K) : Matrix m m K)
  have hD : ∀ a, i < a → D a j = 0 := by
    intro a hia
    rcases lt_trichotomy a j with haj | rfl | hja
    · simp [D, classRep_apply, haj.ne, haj, ih a hia haj]
    · simp [D]
    · simp [D, classRep_apply, hja.ne', hja.not_gt]
  have hsub : ((u⁻¹ * classRep c : GL m K) : Matrix m m K) i j -
      ((u⁻¹ * classRep d : GL m K) : Matrix m m K) i j =
        ((Quotient.out (c ⟨(i, j), hij⟩) : A.toSubring.toAddSubgroup) : K) -
          ((Quotient.out (d ⟨(i, j), hij⟩) : A.toSubring.toAddSubgroup) : K) := by
    rw [Units.val_mul, Units.val_mul, ← Matrix.sub_apply, ← Matrix.mul_sub,
      hu'.mul_apply_of_forall_lt_eq_zero D hD]
    simp [D, classRep_apply, hij.ne, hij]
  have hv := h ⟨(i, j), hij⟩
  rw [hsub] at hv
  rw [← QuotientAddGroup.out_eq' (c _), ← QuotientAddGroup.out_eq' (d _),
    mk_eq_mk_iff_valuation_sub_le]
  exact hv

/-- Let `u` be upper unitriangular with `u⁻¹ * k ∈ t I₁ t⁻¹` for some `k ∈ I₁`. Then
`classRep c` has the coset of `k` modulo `I₁ ∩ t I₁ t⁻¹` exactly when the entries of
`u⁻¹ * classRep c` satisfy the valuation bounds `v (·) ≤ v (t i / t j)`. -/
private theorem mk_classRep_eq_mk_iff {k : (iwahoriOne m A).map
      (GeneralLinearGroup.map (algebraMap A K))} {u : GL m K}
    (hu : u ∈ upperUnitriangularGroup m K)
    (hk : (diagGL t)⁻¹ * (u⁻¹ * k) * diagGL t ∈
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
    (c : Classes (A := A) t) :
    (QuotientGroup.mk ⟨classRep c, classRep_mem_map_iwahoriOne c⟩ :
        _ ⧸ (ConjAct.toConjAct (diagGL t) •
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).subgroupOf
          ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))) =
        QuotientGroup.mk k ↔
      ∀ p : {p : m × m // p.1 < p.2},
        A.valuation (((u⁻¹ * classRep c : GL m K) : Matrix m m K) p.val.1 p.val.2) ≤
          A.valuation ((t p.val.1 : K) / t p.val.2) := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_conjAct_smul_iff]
  -- Factor the conjugate of `(classRep c)⁻¹ * k` through `u`.
  have heq : (diagGL t)⁻¹ * (((⟨classRep c, classRep_mem_map_iwahoriOne c⟩ :
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))⁻¹ * k : _) : GL m K) *
        diagGL t = ((diagGL t)⁻¹ * (u⁻¹ * classRep c) * diagGL t)⁻¹ *
          ((diagGL t)⁻¹ * (u⁻¹ * k) * diagGL t) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  rw [heq, Subgroup.mul_mem_cancel_right _ hk, inv_mem_iff,
    diagGL_inv_mul_mul_mem_map_iwahoriOne_iff A (mul_mem (inv_mem hu) (classRep c).property)]
  exact ⟨fun h p ↦ h p.property, fun h i j hij ↦ h ⟨(i, j), hij⟩⟩

/-- With finitely many families of classes, for a dominant `t` every coset of
`I₁ ∩ t I₁ t⁻¹` in `I₁` is that of a representative `classRep c`. -/
private theorem exists_mk_classRep_eq_mk [Finite (Classes (A := A) t)]
    (ht : Monotone fun i ↦ A.valuation (t i : K))
    (k : (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) :
    ∃ c : Classes (A := A) t,
      (QuotientGroup.mk ⟨classRep c, classRep_mem_map_iwahoriOne c⟩ :
        _ ⧸ (ConjAct.toConjAct (diagGL t) •
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).subgroupOf
          ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))) =
        QuotientGroup.mk k := by
  -- By the Iwahori factorisation `k = u * l`, and the dominant `t` conjugates `l` into `I₁`.
  obtain ⟨u, hu, hu_mem, hlow⟩ :=
    A.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul k.property
  have hk : (diagGL t)⁻¹ * (u⁻¹ * k) * diagGL t ∈
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) :=
    diagGL_inv_mul_mul_mem_map_iwahoriOne_of_isLowerTriangular A ht
      (mul_mem (inv_mem hu_mem) k.property) hlow
  -- The classes of the entries of `u⁻¹ * classRep c` determine `c`, so every family occurs.
  have hint (c : Classes (A := A) t) (p : {p : m × m // p.1 < p.2}) :
      ((u⁻¹ * classRep c : GL m K) : Matrix m m K) p.val.1 p.val.2 ∈
        A.toSubring.toAddSubgroup :=
    (A.valuation_le_one_iff _).mp (((mem_map_iwahoriOne_iff A).mp
      (mul_mem (inv_mem hu_mem) (classRep_mem_map_iwahoriOne c))).1 _ _)
  let Ψ : Classes (A := A) t → Classes (A := A) t := fun c p ↦
    QuotientAddGroup.mk ⟨_, hint c p⟩
  have hΨ : Ψ.Injective := by
    intro c d hcd
    exact eq_of_valuation_inv_mul_classRep_sub_le hu fun p ↦
      (mk_eq_mk_iff_valuation_sub_le _ _).mp (congrFun hcd p)
  obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp hΨ) 0
  exact ⟨c, (mk_classRep_eq_mk_iff hu hk c).mpr fun p ↦
    (mk_eq_zero_iff_valuation_le _).mp (congrFun hc p)⟩

end Representatives

/-- **The number of cosets in a dominant pro-`p` Iwahori double coset.** For a diagonal `t` with
weakly increasing valuations along `m`, the index of `I₁ ∩ t I₁ t⁻¹` in the pro-`p` Iwahori
subgroup `I₁` (the number of cosets `h I₁` in `I₁ t I₁`) is the product over the pairs `i < j` of
the indices `[𝒪 : {x | v x ≤ v (t i / t j)}]`. -/
theorem relIndex_toConjAct_diagGL_smul_map_iwahoriOne {t : m → Kˣ}
    (ht : Monotone fun i ↦ A.valuation (t i : K)) :
    (ConjAct.toConjAct (diagGL t) •
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))).relIndex
        ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) =
      ∏ p : {p : m × m // p.1 < p.2},
        (A.valuation.leAddSubgroup (A.valuation ((t p.val.1 : K) / t p.val.2))).relIndex
          A.toSubring.toAddSubgroup := by
  classical
  set I : Subgroup (GL m K) := (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))
  -- The cosets of the representatives `classRep c`, over all families `c` of classes.
  set f : Classes (A := A) t → I ⧸ (ConjAct.toConjAct (diagGL t) • I).subgroupOf I :=
    fun c ↦ QuotientGroup.mk ⟨classRep c, classRep_mem_map_iwahoriOne c⟩
  have hf_inj : f.Injective := by
    intro c d hcd
    -- Compare with `u = classRep d`, for which `u⁻¹ * classRep d = 1`.
    have h := (mk_classRep_eq_mk_iff (k := ⟨classRep d, classRep_mem_map_iwahoriOne d⟩)
      (classRep d).property (by simp [one_mem]) c).mp hcd
    refine eq_of_valuation_inv_mul_classRep_sub_le (classRep d).property fun p ↦ ?_
    simpa [p.property.ne] using h p
  have hf_surj [Finite (Classes (A := A) t)] : f.Surjective := fun q ↦
    QuotientGroup.induction_on q fun k ↦ exists_mk_classRep_eq_mk ht k
  -- Count: the families of classes are in bijection with the cosets, or both are infinite.
  have hcard : Nat.card (Classes (A := A) t) =
      ∏ p : {p : m × m // p.1 < p.2},
        (A.valuation.leAddSubgroup (A.valuation ((t p.val.1 : K) / t p.val.2))).relIndex
          A.toSubring.toAddSubgroup := by
    simp only [Nat.card_pi, AddSubgroup.relIndex, AddSubgroup.index]
  rw [← hcard, Subgroup.relIndex, Subgroup.index]
  by_cases hfin : Finite (Classes (A := A) t)
  · exact (Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm
  · rw [not_finite_iff_infinite] at hfin
    have := Infinite.of_injective f hf_inj
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]

end TauCeti
