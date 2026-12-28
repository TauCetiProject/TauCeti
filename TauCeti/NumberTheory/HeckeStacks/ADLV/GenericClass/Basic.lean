/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.NewtonOrder
import TauCeti.NumberTheory.HeckeStacks.ADLV.GeneralLinearGroup
import TauCeti.RingTheory.DiscreteValuationRing.Valuation

/-!
# The occurring classes and the generic class of a double coset

Let `σ` be an endomorphism of a group `H`, let `I` be a subgroup and let `w ∈ H`. The set
`B(H)_w` of *occurring classes* consists of the `σ`-conjugacy classes `[b]` for which the affine
Deligne–Lusztig set `X_w(b) = {g I | g⁻¹ b σ(g) ∈ I w I}` is nonempty. It is the set of the classes
of the elements of `I w I`.

For `H = GL_n(L)` the *generic class* of `w` is the greatest occurring class in the Newton order
(`MonoidHom.TwistedConjClasses.NewtonLE`). There is at most one if `σ` preserves a valuation `v`
with `v π ≠ 1`, fixes `π` and has elements of every minimal period.

This file proves the upper bound: let `L` be the fraction field of a complete discrete valuation
ring `O` with algebraically closed residue field of characteristic `p`, let `σ` be a lift of a
nontrivial power of the Frobenius which fixes a uniformizer `π`, and let `I` be the Iwahori subgroup
of the matrices over `O` which are upper triangular modulo `π`. Then the classes which occur for an
element `(a, s)` of the Iwahori–Weyl group `ℤ ^ n ⋊ S_n` are acceptable for its translation part,
that is, their Newton slopes are majorized by `-a`. The reason is that `I w I` lies in
`GL_n(O) π ^ (-a) GL_n(O)`, for which the occurring classes are exactly the acceptable ones.

## Main definitions

* `TauCeti.ADLV.occurringClasses σ I w`: the set `B(H)_w`.
* `TauCeti.ADLV.IsGenericClass σ π I w c`: the class `c` is the greatest element of `B(GL_n(L))_w`
  in the Newton order.

## Main results

* `TauCeti.ADLV.mk_mem_occurringClasses_iff`: `[b]` occurs for `w` if and only if `X_w(b)` is
  nonempty.
* `TauCeti.ADLV.occurringClasses_congr` and `TauCeti.ADLV.isGenericClass_congr`: the occurring
  classes and the generic class depend only on the double coset `I w I`.
* `TauCeti.ADLV.IsGenericClass.exists_hasNewtonSlopes`: two generic classes for the same element have
  a common tuple of Newton slopes, if `σ` preserves a valuation `v` with `v π ≠ 1`.
* `TauCeti.ADLV.IsGenericClass.eq`: the generic class is unique, if moreover `σ` fixes `π` and has
  elements of every minimal period.
* `TauCeti.ADLV.occurringClasses_diagonal_zpow`: the classes which occur in
  `GL_n(O) π ^ μ GL_n(O)` are the acceptable classes for `μ`.
* `TauCeti.ADLV.occurringClasses_iwahoriWeylLift_subset`: the upper bound at Iwahori level.

## References

* [He21] X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math.
  Pi 9 (2021), e9, §4.1 and Theorem 4.4.
* E. Viehmann, *Truncations of level 1 of elements in the loop group of a reductive group*, Ann. of
  Math. 179 (2014), 1009–1040, Corollary 5.6.
* E. Milićević and E. Viehmann, *Generic Newton points and the Newton poset in Iwahori-double
  cosets*, Forum Math. Sigma 8 (2020), e50.
-/

public section

open Equiv Function IsLocalRing Matrix MonoidHom TauCeti.GeneralLinear
open scoped MatrixGroups

namespace TauCeti.ADLV

/-! ### Occurring classes -/

section Group

variable {H : Type*} [Group H] {σ : H →* H} {I J : Subgroup H} {b w w' : H}
  {c : σ.TwistedConjClasses}

/-- **The occurring classes** `B(H)_w`: the `σ`-conjugacy classes of the elements of `I w I`. The
class of `b` occurs exactly when the affine Deligne–Lusztig set `X_w(b)` is nonempty
(`TauCeti.ADLV.mk_mem_occurringClasses_iff`). -/
def occurringClasses (σ : H →* H) (I : Subgroup H) (w : H) : Set σ.TwistedConjClasses :=
  TwistedConjClasses.mk σ '' DoubleCoset.doubleCoset w I I

/-- A class occurs for `w` exactly when it is the class of an element of `I w I`. -/
theorem mem_occurringClasses_iff :
    c ∈ occurringClasses σ I w ↔
      ∃ x ∈ DoubleCoset.doubleCoset w I I, TwistedConjClasses.mk σ x = c :=
  Iff.rfl

/-- **The class of `b` occurs for `w` if and only if `X_w(b)` is nonempty.** -/
@[simp]
theorem mk_mem_occurringClasses_iff :
    TwistedConjClasses.mk σ b ∈ occurringClasses σ I w ↔
      (affineDeligneLusztigPoints σ I b w).Nonempty := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨g, rfl⟩ := TwistedConjClasses.mk_eq_mk_iff.1 h.symm
    refine ⟨g, mem_affineDeligneLusztigPoints_iff.2 ⟨g, ?_, rfl⟩⟩
    convert hx using 1
    rw [twistedConjugate_apply]
    group
  · rintro ⟨_, hq⟩
    obtain ⟨g, hg, -⟩ := mem_affineDeligneLusztigPoints_iff.1 hq
    exact ⟨_, hg, by rw [twistedConjugate_apply, TwistedConjClasses.mk_inv_mul_mul]⟩

variable (σ I w) in
/-- The class of `w` occurs for `w`. -/
theorem mk_self_mem_occurringClasses : TwistedConjClasses.mk σ w ∈ occurringClasses σ I w :=
  ⟨w, DoubleCoset.mem_doubleCoset_self I I w, rfl⟩

/-- **The occurring classes depend only on the double coset** `I w I`. -/
theorem occurringClasses_congr
    (h : DoubleCoset.doubleCoset w I I = DoubleCoset.doubleCoset w' I I) :
    occurringClasses σ I w = occurringClasses σ I w' := by
  rw [occurringClasses, occurringClasses, h]

/-- The set of occurring classes grows with the double coset. -/
theorem occurringClasses_subset_of_mem_doubleCoset (hIJ : I ≤ J)
    (hw : w ∈ DoubleCoset.doubleCoset w' J J) :
    occurringClasses σ I w ⊆ occurringClasses σ J w' := by
  refine Set.image_mono fun x hx ↦ ?_
  rw [← DoubleCoset.doubleCoset_eq_of_mem hw]
  obtain ⟨y, hy, z, hz, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
  exact DoubleCoset.mem_doubleCoset.2 ⟨y, hIJ hy, z, hIJ hz, rfl⟩

/-- If every element of `I w I` is `σ`-conjugate to `w` by an element of `I`, then the class of `w`
is the only one which occurs for `w`. -/
theorem occurringClasses_eq_singleton
    (hw : ∀ x ∈ DoubleCoset.doubleCoset w I I, ∃ g ∈ I, σ.twistedConjugate x g = w) :
    occurringClasses σ I w = {TwistedConjClasses.mk σ w} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mk_self_mem_occurringClasses σ I w, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, -, hg⟩ := hw x hx
  rw [← hg, twistedConjugate_apply, TwistedConjClasses.mk_inv_mul_mul]

end Group

/-! ### The generic class for `GL_n` -/

section GenericClass

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L] {σ : L →+* L} {π : L}
  {I : Subgroup (GL ι L)} {w w' : GL ι L}
  {c c' : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses}

/-- **The generic class** `[b_w]`: the class `c` occurs for `w`, and every class which occurs for
`w` lies below `c` in the Newton order. -/
def IsGenericClass (σ : L →+* L) (π : L) (I : Subgroup (GL ι L)) (w : GL ι L)
    (c : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses) : Prop :=
  c ∈ occurringClasses (GeneralLinearGroup.map σ) I w ∧
    ∀ d ∈ occurringClasses (GeneralLinearGroup.map σ) I w, d.NewtonLE π c

/-- Unfolding `TauCeti.ADLV.IsGenericClass`. -/
theorem isGenericClass_iff : IsGenericClass σ π I w c ↔
    c ∈ occurringClasses (GeneralLinearGroup.map σ) I w ∧
      ∀ d ∈ occurringClasses (GeneralLinearGroup.map σ) I w, d.NewtonLE π c :=
  Iff.rfl

/-- **The generic class depends only on the double coset** `I w I`. -/
theorem isGenericClass_congr
    (h : DoubleCoset.doubleCoset w I I = DoubleCoset.doubleCoset w' I I) :
    IsGenericClass σ π I w c ↔ IsGenericClass σ π I w' c := by
  rw [isGenericClass_iff, isGenericClass_iff, occurringClasses_congr h]

/-- Two generic classes for the same element have a common tuple of Newton slopes, if `σ` preserves
a valuation `v` with `v π ≠ 1`. -/
theorem IsGenericClass.exists_hasNewtonSlopes {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1) (h : IsGenericClass σ π I w c)
    (h' : IsGenericClass σ π I w c') :
    ∃ s : ι → ℚ, c.HasNewtonSlopes π s ∧ c'.HasNewtonSlopes π s :=
  (TwistedConjClasses.newtonLE_both_iff_exists_hasNewtonSlopes hv hvπ).1 ⟨h'.2 c h.1, h.2 c' h'.1⟩

/-- **The generic class is unique**, if `σ` preserves a valuation `v` with `v π ≠ 1`, fixes `π` and
has elements of every minimal period. -/
theorem IsGenericClass.eq {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1) (hσπ : σ π = π)
    (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n) (h : IsGenericClass σ π I w c)
    (h' : IsGenericClass σ π I w c') : c = c' :=
  (h'.2 c h.1).antisymm hv hvπ hσπ hper (h.2 c' h'.1)

/-- If all classes which occur for `w` are acceptable for `μ` and the ordinary class, the class of
the diagonal matrix with entries `ϖ ^ μ i`, occurs for `w`, then it is the generic class. -/
theorem isGenericClass_mk_diagonal_zpow {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) {ϖ : Lˣ} (hvϖ : v ϖ ≠ 1) {μ : ι → ℤ}
    (h : occurringClasses (GeneralLinearGroup.map σ) I w ⊆ acceptableClasses σ (ϖ : L) μ)
    (hμ : TwistedConjClasses.mk _ (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ μ i) ∈
      occurringClasses (GeneralLinearGroup.map σ) I w) :
    IsGenericClass σ (ϖ : L) I w (.mk _ (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ μ i)) :=
  ⟨hμ, fun _ hd ↦ (mem_acceptableClasses_iff_newtonLE hv hvϖ).1 (h hd)⟩

end GenericClass

/-! ### The upper bound -/

section DiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}
  (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
  {n : ℕ} {u : Lˣ} (hu : (u : L) = algebraMap O L π)

include hσ hf hφ hπ hφπ hu

/-- **The classes which occur at hyperspecial level are the acceptable ones**: the set
`B(GL_n)_{π ^ μ}` for the double coset `GL_n(O) π ^ μ GL_n(O)` is `B(GL_n, {μ})`. Here `μ` is any
integral vector, not necessarily decreasing. -/
theorem occurringClasses_diagonal_zpow (μ : Fin n → ℤ) :
    occurringClasses (GeneralLinearGroup.map σ) (GeneralLinearGroup.map (algebraMap O L)).range
        (GeneralLinearGroup.diagonal fun i ↦ u ^ μ i) = acceptableClasses σ (u : L) μ := by
  have hv := IsDiscreteValuationRing.valuation_map_eq_of_irreducible hσ
    (hφπ.symm ▸ hπ : Irreducible (φ π))
  have hvπ := IsDiscreteValuationRing.valuation_algebraMap_of_irreducible L hπ
  -- sort the entries of `μ` by a permutation matrix
  let τ := Tuple.sortDesc μ
  let K : Subgroup (GL (Fin n) L) := (GeneralLinearGroup.map (algebraMap O L)).range
  have hP (e : Perm (Fin n)) : permutationGL e ∈ K := ⟨permutationGL e, map_permutationGL _ e⟩
  have hτ : (GeneralLinearGroup.diagonal fun i ↦ u ^ (μ ∘ τ) i) ∈ DoubleCoset.doubleCoset
      (GeneralLinearGroup.diagonal fun i ↦ u ^ μ i) (K : Set (GL (Fin n) L)) K := by
    refine DoubleCoset.mem_doubleCoset.2 ⟨_, hP τ⁻¹, _, hP τ, ?_⟩
    rw [permutationGL_mul_diagGL, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    simp
  ext c
  obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
  have hb := (IsDiscreteValuationRing.newtonVectorEquiv_mk_eq_iff hσ hf hφ hπ hφπ (b := b)).1 rfl
  rw [mk_mem_occurringClasses_iff, ← affineDeligneLusztigPoints_congr _ _
      (DoubleCoset.doubleCoset_eq_of_mem hτ),
    affineDeligneLusztigPoints_nonempty_iff_mem_admissibleNewtonVectors hσ hf hφ hπ hφπ hu
      (Tuple.antitone_sortDesc μ), hu, ← acceptableClasses_comp_perm τ,
    mem_acceptableClasses_iff_mem_admissibleNewtonVectors hv hvπ (Tuple.antitone_sortDesc μ)
      (IsNewtonVector.antitone (Subtype.property _)) (TwistedConjClasses.hasNewtonSlopes_mk.2 hb)]

/-- **The upper bound at Iwahori level**: the classes which occur for an element `(a, s)` of the
Iwahori–Weyl group of `GL_n`, for the Iwahori subgroup `I`, are acceptable for `-a`. -/
theorem occurringClasses_iwahoriWeylLift_subset
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin n)) (Fin n)) :
    occurringClasses (GeneralLinearGroup.map σ)
        ((iwahori (Fin n) O).map (GeneralLinearGroup.map (algebraMap O L))) (iwahoriWeylLift u w) ⊆
      acceptableClasses σ (u : L) fun i ↦ -(w.left i).toAdd := by
  rw [← occurringClasses_diagonal_zpow hσ hf hφ hπ hφπ hu]
  refine occurringClasses_subset_of_mem_doubleCoset (Subgroup.map_le_range _ _) ?_
  rw [iwahoriWeylLift_apply]
  exact DoubleCoset.mem_doubleCoset.2 ⟨1, one_mem _, permutationGL w.right,
    ⟨permutationGL w.right, map_permutationGL _ _⟩, by rw [one_mul]⟩

end DiscreteValuationRing

end TauCeti.ADLV
