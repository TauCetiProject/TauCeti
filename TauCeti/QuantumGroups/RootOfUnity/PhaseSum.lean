/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.PhaseSum.Orthogonality
public import TauCeti.QuantumGroups.RootOfUnity.DotOrbit
public import TauCeti.QuantumGroups.RootOfUnity.ReductiveAlcove.Basic
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.LinearAlgebra.RootSystem.InvariantForm.Coefficients

/-!
# Nonsingularity of the matrix of Weyl phase sums on level-`ℓ` alcoves

Let `P` be a finite, reduced, crystallographic root system over a linearly ordered field, with a
base, Weyl vector `ρ`, a symmetrizer `d` and a level `ℓ > 0`. Let `Λ` be the lattice of integral
weights, `(-, -)` an invariant form and `e` an additive character with values in a domain.

The translations of the affine Weyl group of the level-`ℓ` pairing `P_ℓ` are the lattice `M_ℓ`
spanned by the `ℓ_β β`. Suppose that `M_ℓ` is the whole phase radical of `Λ`, so that no further
translation of `Λ` preserves the phases. Then the matrix of the Weyl phase sums `B(λ + ρ, μ + ρ)`
is nonsingular, for `λ, μ` in the alcove `RootPairing.Base.rootLevelAlcove` of the dominant integral
weights `λ` with `⟨λ + ρ, β^∨⟩ < ℓ_β` for every positive root `β`
(`RootPairing.Base.det_weylPhaseSum_rootLevelAlcove_ne_zero`). The root system need not be
irreducible.

Let now `P` be irreducible. For an arbitrary symmetrizer this alcove can differ from the alcove
`RootPairing.Base.levelAlcove`, which is defined by one inequality, and nothing is claimed about the
latter. The two agree, and the statement holds for `levelAlcove`, in the following cases.

* Every `d_β` is prime to `ℓ`, the lacing number does not divide `ℓ`, and `M_ℓ` is the phase radical
  (`RootPairing.Base.det_weylPhaseSum_levelAlcove_ne_zero_of_coprime`).
* Every `d_β` divides `ℓ`, `d_θ` is the lacing number for the highest root `θ`, and `M_ℓ` is the
  phase radical (`RootPairing.Base.det_weylPhaseSum_levelAlcove_ne_zero_of_dvd`).

Let the form be normalized by `(β, x) = d_β ⟨x, β^∨⟩`, and let `e((x, y)) = 1` exactly when
`(x, y) ∈ ℓ ℤ`, for `x, y ∈ Λ`. Then the condition on the radical holds when every `d_β` divides `ℓ`
(`RootPairing.phaseRadical_eq_of_dvd`), and for every `ℓ` when `Λ` is the root lattice, as in
types `E₈`, `F₄` and `G₂` (`RootPairing.phaseRadical_eq_of_le_rootSpan`).

For the quantum group let `(x, y) ∈ L⁻¹ ℤ` for `x, y ∈ Λ`, and `e(t) = s^{2 L t}` for `t ∈ L⁻¹ ℤ`,
with `s` a primitive `l L`-th root of unity. The condition on `e` holds when `l = 2 ℓ`, and also
when `l = ℓ` and `l` and `L` are odd. For this form and character, the matrix is, up to the factor
`B(ρ, ρ)`, the one that the Kac–Peterson formula gives for the `S`-matrix.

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

omit [Fintype ι] [Nonempty ι] [P.IsIrreducible] [LinearOrder K] [IsStrictOrderedRing K]
  [P.IsReduced] [Invertible (2 : K)] in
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
      have hϖ := b.flip.fundamentalCoweightBasis_mem_coweightLattice (b.flipSupportEquiv.symm j)
      obtain ⟨n, hn⟩ := (he t htΛ _ hϖ).mp (ht _ hϖ)
      refine hc t htΛ j n (hn ▸ ?_)
      conv_rhs => rw [← b.toWeightBasis.sum_repr t]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, toWeightBasis_apply,
        hB, coroot'_fundamentalCoweightBasis_flip]
      simp
    choose m hm using hm
    rw [← b.toWeightBasis.sum_repr t]
    refine sum_mem fun j _ ↦ ?_
    rw [hm, mul_smul, Int.cast_smul_eq_zsmul, toWeightBasis_apply]
    exact zsmul_mem (subset_span (mem_range_self (j : ι))) _
  · refine (span_le (p := AddSubgroup.toIntSubmodule _)).mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe]
    have hmem : (rootLevel d ℓ i : K) • P.root i ∈ P.flip.coweightLattice := by
      rw [Nat.cast_smul_eq_nsmul, ← P.flip_coroot]
      exact nsmul_mem (P.flip.coroot_mem_coweightLattice i) _
    refine InvariantForm.mem_phaseRadical.mpr ⟨hmem, fun y hy ↦ (he _ hmem y hy).mpr ?_⟩
    obtain ⟨n, hn⟩ : ∃ n : ℤ, P.coroot' i y = n := by
      simpa only [flip_root'] using P.flip.mem_coweightLattice.mp hy i
    -- `d_i ℓ_i` is a multiple of `ℓ`
    obtain ⟨k, hk⟩ := (natCast_rootLevel_dvd_iff (d := d) (ℓ := ℓ) i _).mp dvd_rfl
    have hk : (d i * rootLevel d ℓ i : K) = ℓ * k := by exact_mod_cast hk
    refine ⟨n * k, ?_⟩
    rw [map_smul, LinearMap.smul_apply, hB, hn, smul_eq_mul, Int.cast_mul]
    linear_combination (n : K) * hk

omit [Fintype ι] [Nonempty ι] [P.IsIrreducible] [LinearOrder K] [IsStrictOrderedRing K]
  [Invertible (2 : K)] in
/-- **The phase radical when every `d_β` divides `ℓ`.** If the form is normalized by
`(β, x) = d_β ⟨x, β^∨⟩`, and `e((x, y)) = 1` exactly when `(x, y) ∈ ℓ ℤ` for integral weights `x`
and `y`, then the phase radical of the weight lattice is the lattice `M_ℓ` spanned by the `ℓ_β β`.
-/
theorem _root_.RootPairing.phaseRadical_eq_of_dvd [CharZero K] [Finite ι] [P.IsRootSystem]
    (h : ∀ i, d i ∣ ℓ)
    (hB : ∀ i x, B.form (P.root i) x = d i * P.coroot' i x)
    (he : ∀ x ∈ P.flip.coweightLattice, ∀ y ∈ P.flip.coweightLattice,
      e (B.form x y) = 1 ↔ ∃ n : ℤ, B.form x y = n * ℓ) :
    B.phaseRadical e P.flip.coweightLattice.toAddSubgroup =
      (span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)).toAddSubgroup := by
  obtain ⟨b⟩ := P.nonempty_base
  refine b.phaseRadical_eq_of_forall_repr hB he fun t _ j n hn ↦ ⟨n, ?_⟩
  have hlev : (rootLevel d ℓ j : K) * d j = ℓ := by exact_mod_cast rootLevel_mul_of_dvd (h j)
  have hdj : (d j : K) ≠ 0 := right_ne_zero_of_mul (hlev ▸ NeZero.ne (ℓ : K))
  exact mul_right_cancel₀ hdj (by rw [hn, mul_assoc, hlev])

omit [Fintype ι] [Nonempty ι] [P.IsIrreducible] [LinearOrder K] [IsStrictOrderedRing K]
  [Invertible (2 : K)] in
/-- **The phase radical when the weight lattice is the root lattice.** For every level `ℓ`, if the
form is normalized by `(β, x) = d_β ⟨x, β^∨⟩`, and `e((x, y)) = 1` exactly when `(x, y) ∈ ℓ ℤ` for
integral weights `x` and `y`, then the phase radical is the lattice `M_ℓ` spanned by the `ℓ_β β`. -/
theorem _root_.RootPairing.phaseRadical_eq_of_le_rootSpan [CharZero K] [Finite ι] [P.IsRootSystem]
    (h : P.flip.coweightLattice ≤ P.rootSpan ℤ)
    (hB : ∀ i x, B.form (P.root i) x = d i * P.coroot' i x)
    (he : ∀ x ∈ P.flip.coweightLattice, ∀ y ∈ P.flip.coweightLattice,
      e (B.form x y) = 1 ↔ ∃ n : ℤ, B.form x y = n * ℓ) :
    B.phaseRadical e P.flip.coweightLattice.toAddSubgroup =
      (span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)).toAddSubgroup := by
  classical
  obtain ⟨b⟩ := P.nonempty_base
  refine b.phaseRadical_eq_of_forall_repr hB he fun t ht j n hn ↦ ?_
  -- the coordinates of `t` in the simple roots are integers
  obtain ⟨c, hc⟩ : ∃ c : ℤ, b.toWeightBasis.repr t j = c := by
    refine ⟨b.toWeightBasisInt.repr ⟨t, h ht⟩ j, ?_⟩
    have hs := congrArg (fun x : P.rootSpan ℤ ↦ b.toWeightBasis.repr (x : M) j)
      (b.toWeightBasisInt.sum_repr ⟨t, h ht⟩)
    simpa [Finsupp.single_apply] using hs.symm
  rw [hc] at hn ⊢
  have hn : c * d j = n * ℓ := by exact_mod_cast hn
  have hdvd : (ℓ : ℤ) ∣ d j * c := Dvd.intro_left n (by rw [← hn, mul_comm])
  obtain ⟨m, rfl⟩ := (natCast_rootLevel_dvd_iff _ _).mpr hdvd
  exact ⟨m, by push_cast; ring⟩

omit [Fintype ι] [Nonempty ι] [P.IsIrreducible] in
include hd in
/-- **Nonsingularity on the alcove.** If the lattice `M_ℓ` of the level-`ℓ` affine Weyl group is the
phase radical of the weight lattice, the matrix of the `B(λ + ρ, μ + ρ)` is nonsingular, for `λ`
and `μ` in the alcove of the dominant integral weights `λ` with `⟨λ + ρ, β^∨⟩ < ℓ_β` for every
positive root `β`. The root pairing need not be irreducible. -/
theorem det_weylPhaseSum_rootLevelAlcove_ne_zero [Finite ι] [P.IsRootSystem] [Fintype P.weylGroup]
    [IsDomain A] [Fintype (b.rootLevelAlcove d ℓ)] [DecidableEq (b.rootLevelAlcove d ℓ)]
    (hrad : B.phaseRadical e P.flip.coweightLattice.toAddSubgroup =
      (span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)).toAddSubgroup) :
    (Matrix.of fun x y : b.rootLevelAlcove d ℓ ↦
      weylPhaseSum P b B e (x + weylVector P b) (y + weylVector P b)).det ≠ 0 := by
  have hfin : (B.phaseRadical e P.flip.coweightLattice.toAddSubgroup).relIndex
      P.flip.coweightLattice.toAddSubgroup ≠ 0 :=
    hrad ▸ P.relIndex_span_rootLevel_smul_root_ne_zero ℓ d
  set ρ := weylVector P b
  have hpos (x : b.rootLevelAlcove d ℓ) (j : ι) (hj : b.IsPos j) :
      0 < P.coroot' j (x + ρ) ∧ P.coroot' j (x + ρ) < rootLevel d ℓ j :=
    have hx := mem_rootLevelAlcove_iff.mp x.property
    ⟨coroot'_add_weylVector_pos (mem_dominantChamber_of_forall_exists_natCast hx.1) hj, hx.2 j hj⟩
  have hΛ (w : P.weylGroup) (x : M) (hx : x ∈ P.flip.coweightLattice.toAddSubgroup) :
      w • x ∈ P.flip.coweightLattice.toAddSubgroup :=
    P.weylGroup_smul_mem_coweightLattice_flip w hx
  have hint {x : M} (hx : ∀ i ∈ b.support, ∃ n : ℤ, P.coroot' i x = n) :
      x + ρ ∈ P.flip.coweightLattice.toAddSubgroup := by
    refine P.flip.mem_coweightLattice.mpr ?_
    simp only [flip_root']
    exact P.exists_intCast_eq_coroot'_of_sub_weylVector b
      (by simpa only [ρ, add_sub_cancel_right] using hx)
  refine b.det_weylPhaseSum_ne_zero (σ := fun x : b.rootLevelAlcove d ℓ ↦ (x : M) + ρ) hΛ hfin
    (fun x ↦ hint fun i hi ↦ ?_) (fun w w' x y h ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨n, hn⟩ := (mem_rootLevelAlcove_iff.mp x.property).1 i hi
    exact ⟨n, by rw [hn, Int.cast_natCast]⟩
  · -- `x + ρ` and `y + ρ` lie in the alcove and are related by an element of `W_ℓ`
    rw [hrad] at h
    obtain ⟨f, hf, hflin, hfx⟩ :=
      P.exists_mem_affineWeylGroup_levelPairing_apply_eq_smul_add hd ℓ w (neg_mem h)
    obtain ⟨g, hg, hglin, hgx⟩ :=
      P.exists_mem_affineWeylGroup_levelPairing_apply_eq_smul_add hd ℓ w' (zero_mem _)
    have hfg : f (x + ρ) = g (y + ρ) := by rw [hfx, hgx]; abel
    have h1 : g⁻¹ * f = 1 := b.eq_one_of_mem_affineWeylGroup_levelPairing_of_forall_coroot'_lt hd
      (mul_mem (inv_mem hg) hf) (hpos x)
      (by simpa [AffineEquiv.mul_def, AffineEquiv.inv_def, hfg] using hpos y)
    have h2 : f = g := (inv_mul_eq_one.mp h1).symm
    subst h2
    refine ⟨Subtype.ext (Equiv.weightHom_injective P (hflin.symm.trans hglin)), Subtype.ext ?_⟩
    exact add_right_cancel (f.injective hfg)
  · by_cases hreg : ∀ j (n : ℤ), P.coroot' j y ≠ n * rootLevel d ℓ j
    · -- a regular weight is moved into the alcove by an element `f = w + t` of `W_ℓ`
      left
      obtain ⟨w, z, t, hz, ht, rfl⟩ := b.exists_eq_smul_add_weylVector_add hd
        (fun i _ ↦ by simpa only [flip_root'] using P.flip.mem_coweightLattice.mp hy i) hreg
      refine ⟨w, ⟨z, mem_rootLevelAlcove_iff.mpr hz⟩, ?_⟩
      rw [smul_add w (z + ρ), add_sub_cancel_left]
      exact InvariantForm.smul_mem_phaseRadical hΛ _ (hrad ▸ ht)
    · -- a weight on a wall is fixed by a reflection modulo `M_ℓ`
      right
      push Not at hreg
      obtain ⟨j, n, hn⟩ := hreg
      exact fun x hx ↦ b.weylPhaseSum_eq_zero_of_smul_root_mem_phaseRadical hΛ hx
        (hrad ▸ subset_span (mem_range_self j)) hn

omit [Fintype ι] [Nonempty ι] [P.IsIrreducible] in
include hd in
/-- `RootPairing.Base.det_weylPhaseSum_rootLevelAlcove_ne_zero` for a set `C` equal to the alcove,
to transport the statement to `RootPairing.Base.levelAlcove`. -/
private theorem det_weylPhaseSum_ne_zero_of_eq [Finite ι] [P.IsRootSystem] [Fintype P.weylGroup]
    [IsDomain A] {C : Set M} [Fintype C] [DecidableEq C] (hC : b.rootLevelAlcove d ℓ = C)
    (hrad : B.phaseRadical e P.flip.coweightLattice.toAddSubgroup =
      (span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)).toAddSubgroup) :
    (Matrix.of fun x y : C ↦
      weylPhaseSum P b B e (x + weylVector P b) (y + weylVector P b)).det ≠ 0 := by
  subst hC
  exact b.det_weylPhaseSum_rootLevelAlcove_ne_zero hd hrad

include hd in
/-- **The Weyl phase sums on `levelAlcove` form a nonsingular matrix, when the lacing number does
not divide `ℓ`**, every `d_β` is prime to `ℓ`, and `M_ℓ` is the phase radical of the weight lattice.
In types `F₄` and `G₂`, `RootPairing.phaseRadical_eq_of_le_rootSpan` gives the last condition
for the normalized form and a character `e` with `e((x, y)) = 1` exactly when `(x, y) ∈ ℓ ℤ`. -/
theorem det_weylPhaseSum_levelAlcove_ne_zero_of_coprime [Fintype P.weylGroup]
    [IsDomain A] [Fintype (b.levelAlcove ℓ)] [DecidableEq (b.levelAlcove ℓ)]
    (hm : ¬b.lacingNumber ∣ (ℓ : ℤ)) (h : ∀ i, ℓ.Coprime (d i))
    (hrad : B.phaseRadical e P.flip.coweightLattice.toAddSubgroup =
      (span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)).toAddSubgroup) :
    (Matrix.of fun x y : b.levelAlcove ℓ ↦
      weylPhaseSum P b B e (x + weylVector P b) (y + weylVector P b)).det ≠ 0 :=
  b.det_weylPhaseSum_ne_zero_of_eq hd
    (rootLevelAlcove_eq_levelAlcove_of_coprime hm fun j _ ↦ h j) hrad

include hd in
/-- **The Weyl phase sums on `levelAlcove` form a nonsingular matrix, when every `d_β` divides
`ℓ`**, `d_θ` is the lacing number, and `M_ℓ` is the phase radical of the weight lattice.
`RootPairing.phaseRadical_eq_of_dvd` gives the last condition for the normalized form and a
character `e` with `e((x, y)) = 1` exactly when `(x, y) ∈ ℓ ℤ`. -/
theorem det_weylPhaseSum_levelAlcove_ne_zero_of_dvd [Fintype P.weylGroup] [IsDomain A]
    [Fintype (b.levelAlcove ℓ)] [DecidableEq (b.levelAlcove ℓ)] (h : ∀ i, d i ∣ ℓ)
    (hθ : (d b.highestRoot : ℤ) = b.lacingNumber)
    (hrad : B.phaseRadical e P.flip.coweightLattice.toAddSubgroup =
      (span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i)).toAddSubgroup) :
    (Matrix.of fun x y : b.levelAlcove ℓ ↦
      weylPhaseSum P b B e (x + weylVector P b) (y + weylVector P b)).det ≠ 0 :=
  b.det_weylPhaseSum_ne_zero_of_eq hd (rootLevelAlcove_eq_levelAlcove_of_dvd hd h hθ) hrad

end RootPairing.Base
