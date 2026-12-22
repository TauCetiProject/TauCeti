/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.PhaseSum.Orthogonality
public import TauCeti.QuantumGroups.RootOfUnity.DotOrbit
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Basis

/-!
# Nonsingularity of the matrix of Weyl phase sums on level-`ℓ` alcoves

Let `P` be a finite, reduced, irreducible, crystallographic root pairing over a linearly ordered
field, with a base, Weyl vector `ρ`, a symmetrizer `d` and a level `ℓ > 0`. Let `Λ` be the lattice
of integral weights, `(-, -)` an invariant form and `e` an additive character with values in a
domain.

The translations of the affine Weyl group of the level-`ℓ` pairing `P_ℓ` are the lattice `M_ℓ`
spanned by the `ℓ_β β`. Suppose that `M_ℓ` is the whole phase radical of `Λ`, so that no further
translation of `Λ` preserves the phases. Then the matrix of the Weyl phase sums `B(λ + ρ, μ + ρ)`,
for `λ, μ` in the set of dominant integral weights `λ` with `λ + ρ` in the fundamental alcove of
`P_ℓ`, is nonsingular (`RootPairing.Base.det_weylPhaseSum_ne_zero_of_phaseRadical_eq`).

For an arbitrary symmetrizer this set can differ from the alcove `C_ℓ`, and nothing is claimed about
`C_ℓ`. The two sets agree, and the statement holds for `C_ℓ`, in the following cases.

* Every `d_β` is prime to `ℓ`, the lacing number does not divide `ℓ`, and `M_ℓ` is the phase radical
  (`RootPairing.Base.det_weylPhaseSum_levelAlcove_ne_zero_of_coprime`).
* Every `d_β` divides `ℓ`, and `d_θ` is the lacing number for the highest root `θ`. With the
  normalized form and the condition on `e` below, `M_ℓ` is then the phase radical
  (`RootPairing.Base.det_weylPhaseSum_levelAlcove_ne_zero_of_dvd`).

In these cases the matrix is, up to the factor `B(ρ, ρ)`, the one that the Kac–Peterson formula
gives for the `S`-matrix.

Let the form be normalized by `(β, x) = d_β ⟨x, β^∨⟩`, and let `e((x, y)) = 1` exactly when
`(x, y) ∈ ℓ ℤ`, for `x, y ∈ Λ`. Then the condition on the radical holds when every `d_β` divides `ℓ`
(`RootPairing.Base.phaseRadical_eq_of_dvd`), and for every `ℓ` when `Λ` is the root lattice, as in
types `E₈`, `F₄` and `G₂` (`RootPairing.Base.phaseRadical_eq_of_le_rootSpan`).

For the quantum group let `(x, y) ∈ L⁻¹ ℤ` for `x, y ∈ Λ`, and `e(t) = s^{2 L t}` for `t ∈ L⁻¹ ℤ`,
with `s` a primitive `l L`-th root of unity. The condition on `e` holds when `l = 2 ℓ`, and also
when `l = ℓ` and `l` and `L` are odd.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006), 1245–1277, arXiv:math/0308281v2, §2 and §6.
-/

public section

open Set Function Submodule TauCeti

namespace RootPairing.Base

variable {ι K M N A : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [Fintype ι] [Nonempty ι]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
  [Invertible (2 : K)] {d : ι → ℕ} (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ] (b : P.Base)
  [CommRing A] {B : P.InvariantForm} {e : AddChar K A}

omit [Fintype ι] [Nonempty ι] [LinearOrder K] [IsStrictOrderedRing K] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible] [Invertible (2 : K)] in
/-- The lattice of integral weights consists of the weights at which every coroot is an integer. -/
private theorem mem_weightLattice {x : M} :
    x ∈ P.flip.coweightLattice.toAddSubgroup ↔ ∀ i, ∃ n : ℤ, P.coroot' i x = n :=
  -- the roots of `P.flip` are the coroots of `P`
  P.flip.mem_coweightLattice

omit [Fintype ι] [Nonempty ι] [LinearOrder K] [IsStrictOrderedRing K] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible] [Invertible (2 : K)] in
/-- The lattice of integral weights is stable under the Weyl group. -/
private theorem smul_mem_weightLattice (w : P.weylGroup) :
    ∀ x ∈ P.flip.coweightLattice.toAddSubgroup, w • x ∈ P.flip.coweightLattice.toAddSubgroup := by
  intro x hx
  have hw : Equiv.weightHom P w ∈ Subgroup.closure (range P.flip.coreflection) := by
    have h : Equiv.weightHom P w ∈ ((Equiv.weightHom P).domRestrict P.weylGroup).range := ⟨w, rfl⟩
    rwa [range_weylGroup_weightHom] at h
  have h := P.flip.mem_coweightLattice_of_mem_closure_range_coreflection hw hx
  rwa [Equiv.weightHom_apply_eq_smul] at h

omit [Fintype ι] [Nonempty ι] [P.IsIrreducible] [Invertible (2 : K)] in
/-- The affine map `x ↦ w x + t` lies in the level-`ℓ` affine Weyl group for `t ∈ M_ℓ`. -/
private theorem exists_mem_affineWeylGroup [Finite ι] (w : P.weylGroup) {t : M}
    (ht : t ∈ span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)) :
    ∃ f ∈ (P.levelPairing hd ℓ).affineWeylGroup, f.linear = Equiv.weightHom P w ∧
      ∀ x, f x = w • x + t := by
  let f : M ≃ᵃ[K] M := (Equiv.weightHom P w).toAffineEquiv.trans (AffineEquiv.constVAdd K M t)
  have hf (x : M) : f x = w • x + t := by
    -- `constVAdd` adds `t` on the left, by definition
    change t + Equiv.weightHom P w x = w • x + t
    rw [Equiv.weightHom_apply_eq_smul, add_comm]
    -- `Subgroup.smul_def` is the definition of the action of a subgroup
    rfl
  have hlin : f.linear = Equiv.weightHom P w := by
    ext x
    -- composing with a translation does not change the linear part, by definition
    rfl
  refine ⟨f, (P.mem_affineWeylGroup_levelPairing_iff hd ℓ).mpr ⟨?_, ?_⟩, hlin, hf⟩
  · rw [hlin, ← range_weylGroup_weightHom]
    exact ⟨w, rfl⟩
  · rwa [hf, smul_zero, zero_add]

omit [Fintype ι] [Nonempty ι] [LinearOrder K] [IsStrictOrderedRing K] [P.IsReduced]
  [P.IsIrreducible] [Invertible (2 : K)] in
/-- The lattice `M_ℓ` has finite index in the lattice of integral weights. -/
private theorem relIndex_levelLattice_ne_zero [Finite ι] [CharZero K] [P.IsRootSystem]
    (b : P.Base) :
    (span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)).toAddSubgroup.relIndex
      P.flip.coweightLattice.toAddSubgroup ≠ 0 := by
  classical
  set T := span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)
  have hQ : (P.flip.corootSpan ℤ).toAddSubgroup.relIndex
      P.flip.coweightLattice.toAddSubgroup ≠ 0 := by
    rw [b.flip.relIndex_corootSpan_coweightLattice, Int.natAbs_ne_zero]
    exact Matrix.nondegenerate_iff_det_ne_zero.mp b.flip.cartanMatrix_nondegenerate
  have hℓ {x : M} (hx : x ∈ P.flip.corootSpan ℤ) : ℓ • x ∈ T := by
    induction hx using span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      have h : ℓ • P.flip.coroot i = ℓ.gcd (d i) • ((rootLevel d ℓ i : K) • P.root i) := by
        rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K, smul_smul, ← Nat.cast_mul,
          mul_comm, rootLevel_mul_gcd]
        -- the coroots of `P.flip` are the roots of `P`, by definition
        rfl
      exact h ▸ nsmul_mem (subset_span (mem_range_self i)) _
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_comm]; exact zsmul_mem hx a
  have : Module.Finite ℤ P.flip.coweightLattice :=
    Module.Finite.of_basis b.flip.coweightLatticeBasis
  have hfin : Finite (P.flip.coweightLattice ⧸ T.comap P.flip.coweightLattice.subtype) := by
    refine Module.finite_of_fg_torsion _ fun c ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨n, hn, -, hy⟩ := AddSubgroup.exists_nsmul_mem_of_relIndex_ne_zero hQ y.property
    refine ⟨⟨((ℓ * n : ℕ) : ℤ), mem_nonZeroDivisors_of_ne_zero (by
      exact_mod_cast mul_ne_zero (NeZero.ne ℓ) (Nat.pos_iff_ne_zero.mp hn))⟩, ?_⟩
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    -- membership in `T.comap` is membership of the underlying weight in `T`, by definition
    change (((ℓ * n : ℕ) : ℤ) • y : M) ∈ T
    rw [Nat.cast_smul_eq_nsmul, mul_smul]
    exact hℓ hy.1
  exact (@AddSubgroup.finiteIndex_of_finite_quotient _ _ _ hfin).index_ne_zero

omit [Fintype ι] [Nonempty ι] [P.IsIrreducible] [LinearOrder K] [IsStrictOrderedRing K]
  [P.IsReduced] [Invertible (2 : K)] [NeZero ℓ] in
/-- The phase radical of the weight lattice is `M_ℓ` if the coordinates `c_j` in the simple roots of
an integral weight have `c_j ∈ ℓ_j ℤ` as soon as `c_j d_j ∈ ℓ ℤ`. -/
private theorem phaseRadical_eq_of_forall_repr [CharZero K] [P.IsRootSystem] (b : P.Base)
    (hB : ∀ i x, B.form (P.root i) x = d i * P.coroot' i x)
    (he : ∀ x ∈ P.flip.coweightLattice, ∀ y ∈ P.flip.coweightLattice,
      e (B.form x y) = 1 ↔ ∃ n : ℤ, B.form x y = n * ℓ)
    (hc : ∀ t ∈ P.flip.coweightLattice, ∀ (j : b.support) (n : ℤ),
      b.toWeightBasis.repr t j * d j = n * ℓ →
        ∃ m : ℤ, b.toWeightBasis.repr t j = m * rootLevel d ℓ j) :
    B.phaseRadical e P.flip.coweightLattice.toAddSubgroup =
      (span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)).toAddSubgroup := by
  classical
  apply le_antisymm
  · intro t ht
    obtain ⟨htΛ, ht⟩ := InvariantForm.mem_phaseRadical.mp ht
    -- pair `t` with the fundamental weights
    have hm (j : b.support) : ∃ m : ℤ, b.toWeightBasis.repr t j = m * rootLevel d ℓ j := by
      have hϖ := b.flip.fundamentalCoweightBasis_mem_coweightLattice j
      obtain ⟨n, hn⟩ := (he t htΛ _ hϖ).mp (ht _ hϖ)
      refine hc t htΛ j n (hn ▸ ?_)
      conv_rhs => rw [← b.toWeightBasis.sum_repr t]
      have hδ (i : b.support) : P.coroot' i (b.flip.fundamentalCoweightBasis j) =
          if i = j then 1 else 0 := b.flip.root'_fundamentalCoweightBasis i j
      simp [hB, hδ]
    choose m hm using hm
    rw [← b.toWeightBasis.sum_repr t]
    refine sum_mem fun j _ ↦ ?_
    rw [hm, mul_smul, Int.cast_smul_eq_zsmul, toWeightBasis_apply]
    exact zsmul_mem (subset_span (mem_range_self (j : ι))) _
  · refine (span_le (p := AddSubgroup.toIntSubmodule _)).mpr ?_
    rintro _ ⟨i, rfl⟩
    -- `AddSubgroup.toIntSubmodule` does not change the underlying set
    change (rootLevel d ℓ i : K) • P.root i ∈ B.phaseRadical e _
    have hmem : (rootLevel d ℓ i : K) • P.root i ∈ P.flip.coweightLattice := by
      rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem (P.flip.coroot_mem_coweightLattice i) _
    refine InvariantForm.mem_phaseRadical.mpr ⟨hmem, fun y hy ↦ (he _ hmem y hy).mpr ?_⟩
    obtain ⟨n, hn⟩ := mem_weightLattice.mp hy i
    -- `ℓ_i d_i` is a multiple of `ℓ`
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right ℓ (d i)
    have hlev : (rootLevel d ℓ i : K) * d i = ℓ * k := by
      have h : rootLevel d ℓ i * d i = ℓ * k := by
        conv_lhs => rw [hk, ← mul_assoc, rootLevel_mul_gcd]
      exact_mod_cast h
    refine ⟨n * k, ?_⟩
    rw [map_smul, LinearMap.smul_apply, hB, hn, smul_eq_mul, ← mul_assoc, hlev]
    push_cast
    ring

omit [Fintype ι] [Nonempty ι] [P.IsIrreducible] [LinearOrder K] [IsStrictOrderedRing K]
  [P.IsReduced] [Invertible (2 : K)] in
/-- **The phase radical when every `d_β` divides `ℓ`.** If the form is normalized by
`(β, x) = d_β ⟨x, β^∨⟩`, and `e((x, y)) = 1` exactly when `(x, y) ∈ ℓ ℤ` for integral weights `x`
and `y`, then the phase radical of the weight lattice is the lattice `M_ℓ` spanned by the `ℓ_β β`.
-/
theorem phaseRadical_eq_of_dvd [CharZero K] [P.IsRootSystem] (b : P.Base) (h : ∀ i, d i ∣ ℓ)
    (hB : ∀ i x, B.form (P.root i) x = d i * P.coroot' i x)
    (he : ∀ x ∈ P.flip.coweightLattice, ∀ y ∈ P.flip.coweightLattice,
      e (B.form x y) = 1 ↔ ∃ n : ℤ, B.form x y = n * ℓ) :
    B.phaseRadical e P.flip.coweightLattice.toAddSubgroup =
      (span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)).toAddSubgroup := by
  refine b.phaseRadical_eq_of_forall_repr hB he fun t _ j n hn ↦ ⟨n, ?_⟩
  have hlev : (rootLevel d ℓ j : K) * d j = ℓ := by exact_mod_cast rootLevel_mul_of_dvd (h j)
  have hdj : (d j : K) ≠ 0 := right_ne_zero_of_mul (hlev ▸ NeZero.ne (ℓ : K))
  exact mul_right_cancel₀ hdj (by rw [hn, mul_assoc, hlev])

omit [Fintype ι] [Nonempty ι] [P.IsIrreducible] [LinearOrder K] [IsStrictOrderedRing K]
  [P.IsReduced] [Invertible (2 : K)] in
/-- **The phase radical when the weight lattice is the root lattice.** For every level `ℓ`, if the
form is normalized by `(β, x) = d_β ⟨x, β^∨⟩`, and `e((x, y)) = 1` exactly when `(x, y) ∈ ℓ ℤ` for
integral weights `x` and `y`, then the phase radical is the lattice `M_ℓ` spanned by the `ℓ_β β`. -/
theorem phaseRadical_eq_of_le_rootSpan [CharZero K] [P.IsRootSystem] (b : P.Base)
    (h : P.flip.coweightLattice ≤ P.rootSpan ℤ)
    (hB : ∀ i x, B.form (P.root i) x = d i * P.coroot' i x)
    (he : ∀ x ∈ P.flip.coweightLattice, ∀ y ∈ P.flip.coweightLattice,
      e (B.form x y) = 1 ↔ ∃ n : ℤ, B.form x y = n * ℓ) :
    B.phaseRadical e P.flip.coweightLattice.toAddSubgroup =
      (span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)).toAddSubgroup := by
  classical
  refine b.phaseRadical_eq_of_forall_repr hB he fun t ht j n hn ↦ ?_
  -- the coordinates of `t` in the simple roots are integers
  obtain ⟨c, hc⟩ : ∃ c : ℤ, b.toWeightBasis.repr t j = c := by
    have ht' : t ∈ span ℤ (P.root '' b.support) := by
      rw [b.span_int_root_support]
      exact h ht
    clear ht hn
    induction ht' using span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have := b.toWeightBasis_repr_root ⟨i, hi⟩
      rw [this, Finsupp.single_apply]
      split_ifs
      exacts [⟨1, Int.cast_one.symm⟩, ⟨0, Int.cast_zero.symm⟩]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨a', ha'⟩ := hy
      exact ⟨a + a', by rw [map_add, _root_.add_apply, ha, ha', Int.cast_add]⟩
    | smul a x _ hx =>
      obtain ⟨a', ha'⟩ := hx
      exact ⟨a * a', by rw [map_zsmul, _root_.smul_apply, ha', zsmul_eq_mul, Int.cast_mul]⟩
  rw [hc] at hn ⊢
  have hn : c * d j = n * ℓ := by exact_mod_cast hn
  have hdvd : ℓ ∣ c.natAbs * d j := by
    have h := Int.natAbs_dvd_natAbs.mpr (Dvd.intro_left n hn.symm)
    simpa [Int.natAbs_mul] using h
  have hg : 0 < ℓ.gcd (d j) := Nat.gcd_pos_of_pos_left _ (NeZero.pos ℓ)
  have hlev : rootLevel d ℓ j ∣ c.natAbs := by
    rw [rootLevel_def]
    refine (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
      (Nat.dvd_of_mul_dvd_mul_right hg ?_)
    rwa [mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  obtain ⟨m, hm⟩ := Int.natCast_dvd.mpr hlev
  exact ⟨m, by rw [hm]; push_cast; ring⟩

omit [Fintype ι] in
/-- A regular integral weight `y` is moved into the fundamental alcove of `P_ℓ` by an element of the
level-`ℓ` affine Weyl group: `y = w (z + ρ + t)` with `w ∈ W`, `t ∈ M_ℓ`, `z` dominant integral, and
`z + ρ` in the alcove. -/
private theorem exists_sub_smul_add_weylVector_eq_smul [Finite ι] {y : M}
    (hy : y ∈ P.flip.coweightLattice.toAddSubgroup)
    (hreg : ∀ j (n : ℤ), P.coroot' j y ≠ n * rootLevel d ℓ j) :
    ∃ (w : P.weylGroup) (z : M), ((∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i z = n) ∧
      z + weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ)) ∧
      ∃ t ∈ (span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)).toAddSubgroup,
        y - w • (z + weylVector P b) = w • t := by
  set ρ := weylVector P b
  obtain ⟨z, ⟨hz, f, hf, hzf⟩, -⟩ :=
    b.existsUnique_dotAction_add_weylVector_mem_fundamentalAlcove_levelPairing hd (x := y - ρ)
      (fun i hi ↦ by
        obtain ⟨n, hn⟩ := mem_weightLattice.mp hy i
        exact ⟨n - 1, by rw [map_sub, hn, coroot'_weylVector P b hi]; push_cast; rfl⟩)
      (by simpa only [ρ, sub_add_cancel] using hreg)
  obtain ⟨hlin, h0⟩ := (P.mem_affineWeylGroup_levelPairing_iff hd ℓ).mp hf
  rw [← range_weylGroup_weightHom] at hlin
  obtain ⟨w, hw⟩ := hlin
  have hfy : z + ρ = w • y + f 0 := by
    rw [hzf, AffineEquiv.dotAction_apply, sub_add_cancel, sub_add_cancel,
      AffineEquiv.apply_eq_linear_add f y, ← hw]
    -- the action of the Weyl group on weights is the action through `weightHom`
    rfl
  refine ⟨w⁻¹, z, hz, -f 0, neg_mem h0, ?_⟩
  rw [hfy, smul_add, inv_smul_smul, smul_neg]
  abel

omit [Fintype ι] in
/-- **Nonsingularity on the alcove.** If the lattice `M_ℓ` of the level-`ℓ` affine Weyl group is the
phase radical of the weight lattice, the matrix of the `B(λ + ρ, μ + ρ)` is nonsingular, for `λ`
and `μ` in a finite set `C` that consists of the dominant integral weights `λ` with `λ + ρ` in the
fundamental alcove of `P_ℓ`. -/
theorem det_weylPhaseSum_ne_zero_of_phaseRadical_eq [Finite ι] [Fintype P.weylGroup]
    [IsDomain A] {C : Set M} [Fintype C] [DecidableEq C]
    (hC : ∀ y, y ∈ C ↔ (∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i y = n) ∧
      y + weylVector P b ∈ fundamentalAlcove (P.levelPairing hd ℓ) (b.levelPairing hd ℓ))
    (hrad : B.phaseRadical e P.flip.coweightLattice.toAddSubgroup =
      (span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)).toAddSubgroup) :
    (Matrix.of fun x y : C ↦
      weylPhaseSum P b B e (x + weylVector P b) (y + weylVector P b)).det ≠ 0 := by
  have hfin : (B.phaseRadical e P.flip.coweightLattice.toAddSubgroup).relIndex
      P.flip.coweightLattice.toAddSubgroup ≠ 0 := hrad ▸ relIndex_levelLattice_ne_zero b
  set ρ := weylVector P b
  have hΛ := smul_mem_weightLattice (P := P)
  have hint {x : M} (hx : ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n) :
      x + ρ ∈ P.flip.coweightLattice.toAddSubgroup :=
    mem_weightLattice.mpr <| P.exists_intCast_eq_coroot'_of_forall_mem_support b fun i hi ↦ by
      obtain ⟨n, hn⟩ := hx i hi
      exact ⟨n + 1, by rw [coroot'_add_weylVector P b hi, hn, Int.cast_add, Int.cast_one]⟩
  refine det_weylPhaseSum_ne_zero b (σ := fun x : C ↦ (x : M) + ρ) hΛ hfin
    (fun x ↦ hint fun i hi ↦ ?_) (fun w w' x y h ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨n, hn⟩ := ((hC x).mp x.property).1 i hi
    exact ⟨n, by rw [hn, Int.cast_natCast]⟩
  · -- `x + ρ` and `y + ρ` lie in the alcove and are related by an element of `W_ℓ`
    rw [hrad] at h
    obtain ⟨f, hf, hflin, hfx⟩ := exists_mem_affineWeylGroup hd w (neg_mem h)
    obtain ⟨g, hg, hglin, hgx⟩ := exists_mem_affineWeylGroup hd w' (d := d) (ℓ := ℓ) (zero_mem _)
    have hfg : f (x + ρ) = g (y + ρ) := by rw [hfx, hgx]; abel
    have h1 : g⁻¹ * f = 1 := eq_of_mem_affineWeylGroup_of_apply_mem_fundamentalAlcove
      (b.levelPairing hd ℓ) (mul_mem (inv_mem hg) hf) (one_mem _) (x := (x : M) + ρ)
      (by simpa [AffineEquiv.mul_def, AffineEquiv.inv_def, hfg] using ((hC y).mp y.property).2)
      (by simpa using ((hC x).mp x.property).2)
    have h2 : f = g := (inv_mul_eq_one.mp h1).symm
    subst h2
    refine ⟨Subtype.ext (Equiv.weightHom_injective P (hflin.symm.trans hglin)), Subtype.ext ?_⟩
    exact add_right_cancel (f.injective hfg)
  · by_cases hreg : ∀ j (n : ℤ), P.coroot' j y ≠ n * rootLevel d ℓ j
    · -- a regular weight is moved into the alcove by an element `f = w + t` of `W_ℓ`
      left
      obtain ⟨w, z, hz, t, ht, h⟩ := b.exists_sub_smul_add_weylVector_eq_smul hd hy hreg
      exact ⟨w, ⟨z, (hC z).mpr hz⟩, h ▸ InvariantForm.smul_mem_phaseRadical hΛ _ (hrad ▸ ht)⟩
    · -- a weight on a wall is fixed by a reflection modulo `M_ℓ`
      right
      push Not at hreg
      obtain ⟨j, n, hn⟩ := hreg
      refine fun x hx ↦ weylPhaseSum_eq_zero_of_sub_smul_mem_phaseRadical b hΛ (i := j) hx ?_
      have h : y - weylGroup.ofIdx P j • y = n • ((rootLevel d ℓ j : K) • P.root j) := by
        have hs : weylGroup.ofIdx P j • y = P.reflection j y := by simp
        rw [hs, reflection_apply, hn, sub_sub_cancel, mul_smul, Int.cast_smul_eq_zsmul]
      rw [h, hrad]
      exact zsmul_mem (subset_span (mem_range_self j)) n

include hd in
/-- **The Weyl phase sums on `C_ℓ` form a nonsingular matrix, when the lacing number does not divide
`ℓ`**, every `d_β` is prime to `ℓ`, and `M_ℓ` is the phase radical of the weight lattice. In types
`F₄` and `G₂`, `RootPairing.Base.phaseRadical_eq_of_le_rootSpan` gives the last condition for the
normalized form and a character `e` with `e((x, y)) = 1` exactly when `(x, y) ∈ ℓ ℤ`. -/
theorem det_weylPhaseSum_levelAlcove_ne_zero_of_coprime [Fintype P.weylGroup]
    [IsDomain A] [Fintype (b.levelAlcove ℓ)] [DecidableEq (b.levelAlcove ℓ)]
    (hm : ¬b.lacingNumber ∣ (ℓ : ℤ)) (h : ∀ i, ℓ.Coprime (d i))
    (hrad : B.phaseRadical e P.flip.coweightLattice.toAddSubgroup =
      (span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)).toAddSubgroup) :
    (Matrix.of fun x y : b.levelAlcove ℓ ↦
      weylPhaseSum P b B e (x + weylVector P b) (y + weylVector P b)).det ≠ 0 :=
  b.det_weylPhaseSum_ne_zero_of_phaseRadical_eq hd
    (fun _ ↦ mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_coprime hd hm h) hrad

include hd in
/-- **The Weyl phase sums on `C_ℓ` form a nonsingular matrix, when every `d_β` divides `ℓ`** and
`d_θ` is the lacing number, for the normalized invariant form and an additive character `e` with
`e((x, y)) = 1` exactly when `(x, y) ∈ ℓ ℤ`, for integral weights `x` and `y`. -/
theorem det_weylPhaseSum_levelAlcove_ne_zero_of_dvd [Fintype P.weylGroup] [IsDomain A]
    [Fintype (b.levelAlcove ℓ)] [DecidableEq (b.levelAlcove ℓ)] (h : ∀ i, d i ∣ ℓ)
    (hθ : (d b.highestRoot : ℤ) = b.lacingNumber)
    (hB : ∀ i x, B.form (P.root i) x = d i * P.coroot' i x)
    (he : ∀ x ∈ P.flip.coweightLattice, ∀ y ∈ P.flip.coweightLattice,
      e (B.form x y) = 1 ↔ ∃ n : ℤ, B.form x y = n * ℓ) :
    (Matrix.of fun x y : b.levelAlcove ℓ ↦
      weylPhaseSum P b B e (x + weylVector P b) (y + weylVector P b)).det ≠ 0 :=
  b.det_weylPhaseSum_ne_zero_of_phaseRadical_eq hd
    (fun _ ↦ mem_levelAlcove_iff_add_weylVector_mem_fundamentalAlcove_of_dvd hd h hθ)
    (b.phaseRadical_eq_of_dvd h hB he)

end RootPairing.Base
