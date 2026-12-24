/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Nat.Cast.SetInterval
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
public import Mathlib.RingTheory.Nakayama
public import TauCeti.Algebra.Module.GradedModule.Generated
import TauCeti.Algebra.Module.GradedModule.HomogeneousGenerators
import TauCeti.Algebra.Module.GradedModule.Span
public import TauCeti.LinearAlgebra.Graded.ExtendByZero

/-!
# Graded Nakayama and detection of generating degrees

For a bounded-below internally graded module, the positive-degree part of the algebra cannot
surject onto the whole module unless the module is zero. More generally, homogeneous generators
modulo the positive-degree action generate the module itself. In particular, over a nonnegatively
graded algebra, a bounded-below module is generated in degree `d` exactly when every homogeneous
piece outside degree `d` lies in `A₊ M`.

The last criterion expresses concentration of `M / A₊ M` in degree `d` without choosing a
presentation of that quotient. It detects the generating degrees of terms of minimal graded
projective resolutions: maps to modules annihilated by `A₊` see precisely this quotient.
Neither projectivity nor semisimplicity is needed for the generation criterion. Boundedness below
is essential; no finite-generation hypothesis is required when a lower bound is supplied.

The positive-degree action `A₊ M` is itself a homogeneous submodule, stable under degree-zero
scalars: its degree-`p` components are sums of products `a • y` with `a` of positive degree `i`
and `y` of degree `p - i`. Over a nonnegatively graded scalar semiring, every finitely generated
graded `A`-module is automatically bounded below (`exists_piece_eq_bot_of_lt_of_moduleFinite`),
giving the generating-degree criterion
`isGeneratedInDegree_iff_piece_le_positive_smul_top_of_moduleFinite` without an explicit bound.

Nakayama's lemma also extends from finitely generated modules to graded modules with finitely
generated graded pieces, over an arbitrary index set: a homogeneous submodule `N` of
`M = ⨁ᵢ Mᵢ` with `N + I • M = M`, for `I` in the Jacobson radical, is all of `M`
(`Submodule.IsHomogeneous.eq_top_of_sup_smul_eq_top`). Taking degree-`i` components gives
`Mᵢ ≤ N + I • Mᵢ`, and Nakayama's lemma applies in each degree. This is the form used for crystal
lattices, which are graded by weights with finitely generated weight spaces but are not finitely
generated.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of graded rings*, Section 2.3, for graded modules.
* A. Beilinson, V. Ginzburg and W. Soergel, *Koszul duality patterns in representation theory*,
  Section 1.2, for detection of linearity via the generating degrees of minimal resolutions.
-/

public section

namespace TauCeti.Graded

/-- For a naturally graded algebra, the action of its irrelevant ideal on a module, restricted
to the base scalars, is the action of the positive pieces of the grading extended to integers. -/
theorem restrictScalars_irrelevant_smul_top {R A M : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    ((HomogeneousIdeal.irrelevant 𝒜).toIdeal • (⊤ : Submodule A M)).restrictScalars R =
      (⨆ (d : ℤ) (_ : 0 < d), extendByZero 𝒜 d) • (⊤ : Submodule R M) := by
  have hirrelevant : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.toAddSubmonoid =
      ⨆ (d : ℕ) (_ : 0 < d), (𝒜 d).toAddSubmonoid :=
    HomogeneousIdeal.irrelevant_eq_iSup 𝒜
  apply Submodule.toAddSubmonoid_injective
  rw [Submodule.toAddSubmonoid_restrictScalars, Submodule.smul_toAddSubmonoid,
    Submodule.smul_toAddSubmonoid]
  congr 1
  rw [hirrelevant, Submodule.iSup_toAddSubmonoid]
  simp_rw [Submodule.iSup_toAddSubmonoid]
  simp_rw [← Set.mem_Ioi]
  rw [← Int.ofNat_zero, ← Nat.image_cast_int_Ioi, iSup_image]
  simp only [extendByZero_natCast]

end TauCeti.Graded

namespace TauCeti.InternalGrading

open _root_.DirectSum

universe uk uA uM

section Semiring

variable {k : Type uk} [Semiring k] {A : Type uA} [Semiring A] [Module k A]
  {M : Type uM} [AddCommMonoid M] [Module k M] [Module A M]
  (𝒜 : ℤ → Submodule k A) [DirectSum.Decomposition 𝒜]
  {G : InternalGrading k M ℤ} [SetLike.GradedSMul 𝒜 G.piece]

/-- Over a nonnegatively graded scalar semiring, an internally graded module finitely generated
over `A` has grading bounded below: all homogeneous pieces strictly below some degree vanish. -/
theorem exists_piece_eq_bot_of_lt_of_moduleFinite [Module.Finite A M]
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) :
    ∃ b : ℤ, ∀ p < b, G.piece p = ⊥ := by
  obtain ⟨b, hb⟩ := GradedModule.exists_forall_lt_forall_mem_piece_eq_zero 𝒜 G.piece id
    (fun i hi ↦ (Submodule.eq_bot_iff _).mp (h𝒜 i hi)) fun i j a ha x hx ↦ by
      rw [id_eq, add_comm]
      exact SetLike.GradedSMul.smul_mem ha hx
  exact ⟨b, fun p hp ↦ (Submodule.eq_bot_iff _).mpr (hb p hp)⟩

end Semiring

variable {k : Type uk} [CommSemiring k] {A : Type uA} [Semiring A] [Algebra k A]
  {M : Type uM} [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]
  (𝒜 : ℤ → Submodule k A) {G : InternalGrading k M ℤ} [SetLike.GradedSMul 𝒜 G.piece]

/-- The degree-`p` component of an element of `A₊ M` is a sum of products `a • y` with `a` of
some positive degree `i` and `y` of degree `p - i`. -/
theorem decompose_mem_span_of_mem_positive_smul_top {x : M}
    (hx : x ∈ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M)) (p : ℤ) :
    (decompose G.piece x p : M) ∈ Submodule.span k
      {z | ∃ i, 0 < i ∧ ∃ a ∈ 𝒜 i, ∃ y ∈ G.piece (p - i), a • y = z} := by
  classical
  set S := Submodule.span k {z | ∃ i, 0 < i ∧ ∃ a ∈ 𝒜 i, ∃ y ∈ G.piece (p - i), a • y = z}
  refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) (fun x y hx hy => ?_)
  · refine Submodule.iSup_induction _ (motive := fun a =>
      (decompose G.piece (a • y) p : M) ∈ S) ha (fun i a ha => ?_) ?_ ?_
    · refine Submodule.iSup_induction _ (motive := fun a =>
        (decompose G.piece (a • y) p : M) ∈ S) ha (fun hi a ha => ?_) ?_ ?_
      · let f : M →ₗ[k] M := Algebra.lsmul k k M a
        have hf : LinearMap.IsHomogeneous f G.piece G.piece i :=
          LinearMap.isHomogeneous_def.mpr fun q z hz => by
            simpa [f, add_comm] using SetLike.GradedSMul.smul_mem ha hz
        have h := hf.map_decompose (p - i) y
        rw [sub_add_cancel] at h
        simpa only [f, Algebra.lsmul_apply] using h ▸ Submodule.subset_span
          ⟨i, hi, a, ha, _, (decompose G.piece y (p - i)).property, rfl⟩
      · simp
      · intro a b ha hb
        simpa only [add_smul, decompose_add, DirectSum.add_apply, Submodule.coe_add] using
          S.add_mem ha hb
    · simp
    · intro a b ha hb
      simpa only [add_smul, decompose_add, DirectSum.add_apply, Submodule.coe_add] using
        S.add_mem ha hb
  · simpa only [decompose_add, DirectSum.add_apply, Submodule.coe_add] using S.add_mem hx hy

/-- A component of `A₊ M` lies in an `A`-submodule if all lower-degree pieces do. The positive
scalar lowers the degree of the module component needed to compute that component. -/
theorem decompose_mem_of_mem_positive_smul_top (U : Submodule A M) {p : ℤ}
    (hU : ∀ q < p, ∀ x ∈ G.piece q, x ∈ U) {x : M}
    (hx : x ∈ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M)) :
    (decompose G.piece x p : M) ∈ U := by
  refine (Submodule.span_le (p := U.restrictScalars k)).mpr ?_
    (decompose_mem_span_of_mem_positive_smul_top 𝒜 hx p)
  rintro _ ⟨i, hi, a, -, y, hy, rfl⟩
  exact U.smul_mem a (hU (p - i) (by omega) y hy)

/-- **Graded Nakayama for homogeneous generators.** In a bounded-below graded module, if each
homogeneous piece lies in the sum of a homogeneous `A`-submodule and the positive-degree action
on the module, then that submodule is the whole module. This is generation modulo `A₊`. -/
theorem eq_top_of_piece_le_sup_positive_smul_top (U : Submodule A M)
    (hhom : SetLike.IsHomogeneous G.piece U) (b : ℤ)
    (hbelow : ∀ p < b, G.piece p = ⊥)
    (hU : ∀ p, G.piece p ≤ U.restrictScalars k ⊔
      (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M)) : U = ⊤ := by
  have pieces : ∀ n : ℕ, ∀ x ∈ G.piece (b + n), x ∈ U := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hU _ hx)
      have lower : ∀ q < b + n, ∀ x ∈ G.piece q, x ∈ U := by
        intro q hq x hx
        by_cases hqb : q < b
        · rw [hbelow q hqb] at hx
          have hz : x = 0 := by simpa using hx
          rw [hz]
          exact U.zero_mem
        · have heq : b + (q - b).toNat = q := by omega
          exact ih (q - b).toNat (by omega) x (heq.symm ▸ hx)
      rw [← decompose_of_mem_same G.piece hx, decompose_add,
        DirectSum.add_apply, Submodule.coe_add]
      exact U.add_mem (hhom _ hy)
        (decompose_mem_of_mem_positive_smul_top 𝒜 U lower hz)
  apply top_unique
  intro x _
  classical
  rw [← sum_support_decompose G.piece x]
  refine U.sum_mem fun p _ => ?_
  by_cases hp : p < b
  · have hz := (Submodule.eq_bot_iff _).mp (hbelow p hp) _ (decompose G.piece x p).property
    rw [hz]
    exact U.zero_mem
  · have heq : b + (p - b).toNat = p := by omega
    exact pieces (p - b).toNat _ (heq.symm ▸ (decompose G.piece x p).property)

/-- **Graded Nakayama.** A bounded-below graded module satisfying `A₊ M = M` is zero. -/
theorem subsingleton_of_positive_smul_top_eq_top (b : ℤ)
    (hbelow : ∀ p < b, G.piece p = ⊥)
    (h : (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M) = ⊤) :
    Subsingleton M := by
  have hbot : (⊥ : Submodule A M) = ⊤ :=
    eq_top_of_piece_le_sup_positive_smul_top 𝒜 ⊥ (by
      intro p x hx
      have hx : x = 0 := by simpa using hx
      simp [hx]) b hbelow (by simp [h])
  exact subsingleton_of_forall_eq 0 fun x => by
    have hx : x ∈ (⊥ : Submodule A M) := hbot.symm ▸ Submodule.mem_top
    simpa using hx

/-- **Graded Nakayama below a degree.** In a bounded-below graded module, if every homogeneous
piece below degree `e` lies in `A₊ M`, then all those pieces vanish. -/
theorem piece_eq_bot_of_piece_le_positive_smul_top (b : ℤ) (hbelow : ∀ p < b, G.piece p = ⊥)
    {e : ℤ} (h : ∀ p < e, G.piece p ≤ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M))
    {p : ℤ} (hp : p < e) : G.piece p = ⊥ := by
  induction hn : (p - b).toNat using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hpb : p < b
    · exact hbelow p hpb
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
    have hU := decompose_mem_of_mem_positive_smul_top 𝒜 (⊥ : Submodule A M) (p := p)
      (fun q hq y hy ↦ by
        have hq' : G.piece q = ⊥ := if hqb : q < b then hbelow q hqb else
          ih (q - b).toNat (by omega) (hq.trans hp) rfl
        rw [hq'] at hy
        simpa using hy) (h p hp hx)
    rwa [decompose_of_mem_same G.piece hx, Submodule.mem_bot] at hU

/-- The positive-degree action `A₊ M` is a homogeneous submodule. -/
theorem isHomogeneous_positive_smul_top :
    SetLike.IsHomogeneous G.piece ((⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M)) := by
  intro p x hx
  refine Submodule.span_le.mpr ?_ (decompose_mem_span_of_mem_positive_smul_top 𝒜 hx p)
  rintro _ ⟨i, hi, a, ha, y, -, rfl⟩
  exact Submodule.smul_mem_smul (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ha))
    Submodule.mem_top

variable {𝒜} in
/-- Degree-zero scalars preserve the positive-degree action `A₊ M`. -/
theorem smul_mem_positive_smul_top [SetLike.GradedMul 𝒜] {a : A} (ha : a ∈ 𝒜 0) {x : M}
    (hx : x ∈ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M)) :
    a • x ∈ (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M) := by
  have hmul : ∀ b ∈ ⨆ (i : ℤ) (_ : 0 < i), 𝒜 i, a * b ∈ ⨆ (i : ℤ) (_ : 0 < i), 𝒜 i := by
    intro b hb
    refine Submodule.iSup_induction _ (motive := fun b => a * b ∈ ⨆ (i : ℤ) (_ : 0 < i), 𝒜 i)
      hb (fun i b hb => ?_) (by simp) (fun b c hb hc => by simpa [mul_add] using add_mem hb hc)
    refine Submodule.iSup_induction _ (motive := fun b => a * b ∈ ⨆ (i : ℤ) (_ : 0 < i), 𝒜 i)
      hb (fun hi b hb => ?_) (by simp) (fun b c hb hc => by simpa [mul_add] using add_mem hb hc)
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (by simpa using SetLike.GradedMul.mul_mem ha hb))
  refine Submodule.smul_induction_on hx (fun b hb y _ => ?_) (fun x y hx hy => ?_)
  · rw [← mul_smul]
    exact Submodule.smul_mem_smul (hmul b hb) Submodule.mem_top
  · simpa only [smul_add] using Submodule.add_mem _ hx hy

variable [DirectSum.Decomposition 𝒜]

/-- A bounded-below module over a nonnegatively graded scalar semiring is generated in degree `d`
exactly when its homogeneous pieces outside degree `d` lie in `A₊ M`. Equivalently, its quotient
by the positive-degree action is concentrated in degree `d`. -/
theorem isGeneratedInDegree_iff_piece_le_positive_smul_top (h𝒜 : ∀ i < 0, 𝒜 i = ⊥)
    (b : ℤ) (hbelow : ∀ p < b, G.piece p = ⊥) (d : ℤ) :
    G.IsGeneratedInDegree A d ↔
      ∀ p, p ≠ d → G.piece p ≤
        (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M) := by
  constructor
  · intro hG p hp
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · simp [hG.piece_eq_bot_of_lt 𝒜 h𝒜 hlt]
    · exact hG.piece_le_smul_top 𝒜 hgt
  · intro hG
    have hspan := eq_top_of_piece_le_sup_positive_smul_top 𝒜
      (Submodule.span A (G.piece d : Set M)) (isHomogeneous_span_piece 𝒜 d) b hbelow
      fun p => by
        by_cases hp : p = d
        · subst p
          exact le_sup_of_le_left fun x hx => Submodule.subset_span hx
        · exact le_sup_of_le_right (hG p hp)
    exact (G.isGeneratedInDegree_iff d).mpr fun x => hspan.symm ▸ Submodule.mem_top

/-- The generating-degree criterion for a module finite over the grading's scalar semiring.
Its internal grading has finite support, which supplies the lower bound automatically. -/
theorem isGeneratedInDegree_iff_piece_le_positive_smul_top_of_finite [Module.Finite k M]
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (d : ℤ) :
    G.IsGeneratedInDegree A d ↔
      ∀ p, p ≠ d → G.piece p ≤
        (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M) := by
  obtain ⟨b, hb⟩ := G.exists_piece_eq_bot_of_lt_of_finite
  exact isGeneratedInDegree_iff_piece_le_positive_smul_top 𝒜 h𝒜 b hb d

/-- The generating-degree criterion for a module finitely generated over `A` when `𝒜` is
nonnegatively graded. -/
theorem isGeneratedInDegree_iff_piece_le_positive_smul_top_of_moduleFinite [Module.Finite A M]
    (h𝒜 : ∀ i < 0, 𝒜 i = ⊥) (d : ℤ) :
    G.IsGeneratedInDegree A d ↔
      ∀ p, p ≠ d → G.piece p ≤
        (⨆ (i : ℤ) (_ : 0 < i), 𝒜 i) • (⊤ : Submodule k M) := by
  obtain ⟨b, hb⟩ := exists_piece_eq_bot_of_lt_of_moduleFinite 𝒜 h𝒜 (G := G)
  exact isGeneratedInDegree_iff_piece_le_positive_smul_top 𝒜 h𝒜 b hb d

end TauCeti.InternalGrading

namespace TauCeti.InternalGrading

/-- Homogeneous lifts of generators modulo the irrelevant ideal generate a bounded-below
module over a naturally graded algebra. No finite-generation hypothesis is needed. -/
theorem span_eq_top_of_span_quotient_irrelevant {k A M ι : Type*} [CommSemiring k]
    [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] (G : InternalGrading k M ℤ)
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    [SetLike.GradedSMul (Graded.extendByZero 𝒜) G.piece] (x : ι → M)
    (hx : ∀ i, ∃ d, x i ∈ G.piece d) (b : ℤ) (hbelow : ∀ p < b, G.piece p = ⊥)
    (hspan : Submodule.span A (Set.range fun i =>
      ((HomogeneousIdeal.irrelevant 𝒜).toIdeal • (⊤ : Submodule A M)).mkQ (x i)) = ⊤) :
    Submodule.span A (Set.range x) = ⊤ := by
  let := Graded.gradedAlgebraExtendByZero 𝒜
  have hsup : (HomogeneousIdeal.irrelevant 𝒜).toIdeal • (⊤ : Submodule A M) ⊔
      Submodule.span A (Set.range x) = ⊤ := by
    rwa [← Submodule.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp]
  refine eq_top_of_piece_le_sup_positive_smul_top (Graded.extendByZero 𝒜) _
    (isHomogeneous_span_of_gradedSMul (Graded.extendByZero 𝒜) _
      (Set.forall_mem_range.mpr hx)) b hbelow ?_
  intro p
  rw [← Graded.restrictScalars_irrelevant_smul_top 𝒜, ← Submodule.restrictScalars_sup,
    sup_comm, hsup, Submodule.restrictScalars_top]
  exact le_top

end TauCeti.InternalGrading

section Module

open DirectSum

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]
  {ℳ : ι → Submodule R M} [Decomposition ℳ]

/-- **Graded Nakayama for submodules.** Let `M = ⨁ᵢ Mᵢ` be a graded module over a commutative ring
whose graded pieces `Mᵢ` are finitely generated, and let `I` be an ideal in the Jacobson radical.
A homogeneous submodule `N` with `N + I • M = M` is all of `M`. The pieces need not be finitely
many, so `M` itself need not be finitely generated. -/
theorem Submodule.IsHomogeneous.eq_top_of_sup_smul_eq_top {N : Submodule R M}
    (hN : N.IsHomogeneous ℳ) (hfg : ∀ i, (ℳ i).FG) {I : Ideal R} (hI : I ≤ Ring.jacobson R)
    (h : N ⊔ I • ⊤ = ⊤) : N = ⊤ := by
  -- Nakayama in each piece: the degree-`i` component of `N + I • M` lies in `N + I • Mᵢ`.
  have hpiece (i : ι) : ℳ i ≤ N := by
    refine Submodule.le_of_le_smul_of_le_jacobson (hfg i) hI fun x hx ↦ ?_
    obtain ⟨n, hn, y, hy, rfl⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top (x := x))
    have hy' : (decompose ℳ y i : M) ∈ I • ℳ i := by
      refine Submodule.smul_induction_on hy (fun a ha m _ ↦ ?_) fun y z hy hz ↦ ?_
      · rw [decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
        exact Submodule.smul_mem_smul ha (decompose ℳ m i).property
      · rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
        exact add_mem hy hz
    rw [← decompose_of_mem_same ℳ hx, decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact Submodule.add_mem_sup (hN i hn) hy'
  rw [eq_top_iff, ← (Decomposition.isInternal ℳ).submodule_iSup_eq_top]
  exact iSup_le hpiece

end Module
