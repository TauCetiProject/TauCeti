/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Graded.LinearMap
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Nilpotence of homogeneous endomorphisms of nonzero degree

Let `𝒜 : ℤ → Submodule R M` be an exhaustive grading of `M` (its pieces span `M`) with only
finitely many nonzero pieces. An endomorphism of nonzero degree `c` moves each piece `𝒜 p` into
`𝒜 (p + c)`, so a long enough power carries every nonzero piece outside the finite support of the
grading. Hence the endomorphism is nilpotent, with one exponent for the whole module, without any
finiteness assumption on `M` itself. This applies for instance to the raising and lowering
operators of a finite-support integer-graded vector space.

More generally, an endomorphism that strictly raises the degree, sending each piece into the sum
of the pieces of higher degree without being homogeneous, is nilpotent for the same reason. Without
exhaustiveness, one of its powers still kills every piece.

For an exhaustive grading by any additive monoid, a homogeneous endomorphism of degree `q` is
locally nilpotent if for every degree `a` some piece of degree `a + n • q` vanishes. An example is
an endomorphism of negative degree for a `ℤ`-grading that vanishes below some degree.

The same argument, applied to left multiplication, shows that in a semiring graded by submodules
`E a * E b ≤ E (a + b)` with finitely many nonzero pieces, every element of positive degree is
nilpotent.

## Main results

* `LinearMap.exists_iSup_le_ker_pow_of_le_comap_iSup_lt`: an endomorphism that strictly raises the
  degree of a finite-support `ℤ`-grading kills every piece after finitely many steps.
* `LinearMap.isNilpotent_of_le_comap_iSup_lt`: an endomorphism that strictly raises the degree of
  an exhaustive finite-support `ℤ`-grading is nilpotent.
* `LinearMap.IsHomogeneous.isNilpotent`: an endomorphism of nonzero degree for an
  exhaustive finite-support `ℤ`-grading is nilpotent.
* `LinearMap.IsHomogeneous.exists_pow_apply_eq_zero`: an endomorphism of degree `q` for an
  exhaustive grading by any additive monoid is locally nilpotent if for every degree `a` some piece
  of degree `a + n • q` vanishes.
* `Submodule.isNilpotent_of_mem_iSup_pos`: in a semiring with a finite-support `ℤ`-grading by
  submodules, every element of positive degree is nilpotent.
-/

public section

namespace LinearMap

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {𝒜 : ℤ → Submodule R M}

/-- An endomorphism that strictly raises the degree of a `ℤ`-grading with finitely many nonzero
pieces kills all the pieces after finitely many steps: if it sends each piece `𝒜 p` into the sum of
the pieces of degree greater than `p`, one power of it carries every piece past the top of the
support. The grading need not be exhaustive. -/
theorem exists_iSup_le_ker_pow_of_le_comap_iSup_lt (hfin : {a | 𝒜 a ≠ ⊥}.Finite)
    {f : Module.End R M} (hf : ∀ p, 𝒜 p ≤ (⨆ (q) (_ : p < q), 𝒜 q).comap f) :
    ∃ n : ℕ, ⨆ a, 𝒜 a ≤ ker (f ^ n) := by
  -- `F n` is the sum of the pieces of degree at least `n`, and `f` maps it into `F (n + 1)`.
  set F : ℤ → Submodule R M := fun n ↦ ⨆ (q) (_ : n ≤ q), 𝒜 q
  have hstep (n : ℤ) : F n ≤ (F (n + 1)).comap f :=
    iSup₂_le fun p hp ↦ (hf p).trans <| Submodule.comap_mono <|
      iSup₂_le fun q hq ↦ le_iSup₂_of_le (f := fun q (_ : n + 1 ≤ q) ↦ 𝒜 q) q (by omega) le_rfl
  have hpow (k : ℕ) (n : ℤ) : F n ≤ (F (n + k)).comap (f ^ k) := by
    induction k with
    | zero => intro v hv; simpa using hv
    | succ k ih =>
      intro v hv
      rw [Submodule.mem_comap, pow_succ', mul_apply_eq_comp, Nat.cast_succ, ← add_assoc]
      exact hstep _ (ih hv)
  -- the support lies in `[lo, hi]`, so every piece lies in `F lo`, and `F (hi + 1) = ⊥`
  obtain ⟨hi, hhi⟩ := hfin.bddAbove
  obtain ⟨lo, hlo⟩ := hfin.bddBelow
  have hbot {p : ℤ} (hp : p ∉ {a | 𝒜 a ≠ ⊥}) : 𝒜 p = ⊥ := by simpa using hp
  have hle : ⨆ a, 𝒜 a ≤ F lo := iSup_le fun p ↦ by
    by_cases hp : lo ≤ p
    · exact le_iSup₂_of_le p hp le_rfl
    · exact (hbot fun h ↦ hp (hlo h)).le.trans bot_le
  have hFbot : F (lo + (hi + 1 - lo).toNat) = ⊥ :=
    eq_bot_iff.mpr <| iSup₂_le fun p hp ↦ (hbot fun h ↦ by have := hhi h; omega).le
  refine ⟨(hi + 1 - lo).toNat, fun v hv ↦ ?_⟩
  have hv := hpow (hi + 1 - lo).toNat lo (hle hv)
  rwa [Submodule.mem_comap, hFbot, Submodule.mem_bot] at hv

/-- An endomorphism that strictly raises the degree of an exhaustive `ℤ`-grading with finitely
many nonzero pieces is nilpotent: if it sends each piece `𝒜 p` into the sum of the pieces of degree
greater than `p`, a long enough power carries everything past the top of the support. -/
theorem isNilpotent_of_le_comap_iSup_lt (h𝒜 : ⨆ a, 𝒜 a = ⊤) (hfin : {a | 𝒜 a ≠ ⊥}.Finite)
    {f : Module.End R M} (hf : ∀ p, 𝒜 p ≤ (⨆ (q) (_ : p < q), 𝒜 q).comap f) :
    IsNilpotent f := by
  obtain ⟨n, hn⟩ := exists_iSup_le_ker_pow_of_le_comap_iSup_lt hfin hf
  exact ⟨n, ker_eq_top.mp (top_le_iff.mp (h𝒜 ▸ hn))⟩

/-- An endomorphism of nonzero degree for an exhaustive `ℤ`-grading with finitely many nonzero
pieces is nilpotent. -/
theorem IsHomogeneous.isNilpotent (h𝒜 : ⨆ a, 𝒜 a = ⊤) (hfin : {a | 𝒜 a ≠ ⊥}.Finite)
    {f : Module.End R M} {c : ℤ} (hf : IsHomogeneous f 𝒜 𝒜 c) (hc : c ≠ 0) :
    IsNilpotent f := by
  rcases lt_or_gt_of_ne hc with hc | hc
  · -- reverse the grading, so that `f` raises the degree by `-c > 0`
    refine isNilpotent_of_le_comap_iSup_lt (𝒜 := fun a ↦ 𝒜 (-a))
      (by rwa [← (Equiv.neg ℤ).iSup_comp] at h𝒜) (hfin.preimage neg_injective.injOn)
      fun p x hx ↦ ?_
    refine le_iSup₂_of_le (f := fun q (_ : p < q) ↦ 𝒜 (-q)) (p - c) (by omega) le_rfl ?_
    simpa [neg_sub, sub_eq_neg_add] using hf.map_mem hx
  · exact isNilpotent_of_le_comap_iSup_lt h𝒜 hfin fun p x hx ↦
      le_iSup₂_of_le (f := fun q (_ : p < q) ↦ 𝒜 q) (p + c) (by omega) le_rfl (hf.map_mem hx)

/-- Suppose that the pieces of a grading by any additive monoid span the module, and that `f` is
homogeneous of degree `q`. If for every degree `a` some piece of degree `a + n • q` is zero, then
`f` is locally nilpotent. The pieces may be submodules over another semiring `S` than the one over
which `f` is linear. -/
theorem IsHomogeneous.exists_pow_apply_eq_zero {S ι : Type*} [Semiring S] [Module S M]
    [AddMonoid ι] {𝒜 : ι → Submodule S M}
    {f : Module.End R M} {q : ι} (hf : IsHomogeneous f 𝒜 𝒜 q) (htop : ⨆ a, 𝒜 a = ⊤)
    (hbot : ∀ a, ∃ n : ℕ, 𝒜 (a + n • q) = ⊥) (x : M) : ∃ n, (f ^ n) x = 0 := by
  have hx : x ∈ ⨆ n, f.iterateKer n := by
    refine Submodule.iSup_induction 𝒜 (motive := (· ∈ ⨆ n, f.iterateKer n))
      (htop ▸ Submodule.mem_top) (fun a y hy ↦ ?_) (zero_mem _) fun _ _ ↦ add_mem
    obtain ⟨n, hn⟩ := hbot a
    -- By definition `f.iterateKer n` is the kernel of `f ^ n`.
    exact Submodule.mem_iSup_of_mem n (mem_ker.2 ((hf.pow n).apply_eq_zero_of_eq_bot hn hy))
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_chain f.iterateKer x).1 hx
  exact ⟨n, mem_ker.1 hn⟩

end LinearMap

namespace Submodule

variable {R A : Type*} [Semiring R] [Semiring A] [Module R A] [IsScalarTower R A A]
  {E : ℤ → Submodule R A}

/-- **Elements of positive degree are nilpotent.** In a semiring with a `ℤ`-grading by
submodules `E` that multiply as `E a * E b ≤ E (a + b)` and of which only finitely many are
nonzero, every element of the sum of the pieces of positive degree is nilpotent: left
multiplication by it strictly raises the degree, so one of its powers kills every piece, and in
particular the element itself. The grading need not be exhaustive, and the scalars need not
commute with `A`, so that `E` may for instance consist of left ideals. -/
theorem isNilpotent_of_mem_iSup_pos (hmul : ∀ a b, E a * E b ≤ E (a + b))
    (hfin : {a | E a ≠ ⊥}.Finite) {x : A} (hx : x ∈ ⨆ (k : ℤ) (_ : 0 < k), E k) :
    IsNilpotent x := by
  -- left multiplication by `x` is only additive, so view the pieces as additive submonoids
  have hf (p : ℤ) : (E p).restrictScalars ℕ ≤
      (⨆ (q) (_ : p < q), (E q).restrictScalars ℕ).comap (LinearMap.mulLeft ℕ x) := fun y hy ↦ by
    simp only [mem_comap, ← restrictScalars_iSup, restrictScalars_mem,
      LinearMap.mulLeft_apply] at hy ⊢
    refine (?_ : (⨆ (k : ℤ) (_ : 0 < k), E k) * E p ≤ ⨆ (q) (_ : p < q), E q)
      (mul_mem_mul hx hy)
    simp only [iSup_mul]
    exact iSup₂_le fun k hk ↦ (hmul k p).trans <|
      le_iSup₂_of_le (f := fun q (_ : p < q) ↦ E q) (k + p) (by omega) le_rfl
  obtain ⟨n, hn⟩ := LinearMap.exists_iSup_le_ker_pow_of_le_comap_iSup_lt
    (by simpa only [ne_eq, restrictScalars_eq_bot_iff] using hfin) hf
  have hx' := hn <| by
    rw [← restrictScalars_iSup, restrictScalars_mem]
    exact (iSup₂_le fun k _ ↦ le_iSup E k : ⨆ (k : ℤ) (_ : 0 < k), E k ≤ ⨆ a, E a) hx
  rw [LinearMap.mem_ker, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, ← pow_succ] at hx'
  exact ⟨n + 1, hx'⟩

end Submodule
