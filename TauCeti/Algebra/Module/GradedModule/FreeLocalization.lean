/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Module.GradedModule.Coarsen
import TauCeti.Algebra.Module.GradedModule.Nakayama
import TauCeti.Algebra.Module.GradedModule.Span
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Graded local-to-global freeness over weighted polynomial rings

Let `k` be a field and `P = k[X_σ]` a polynomial ring with positive integer weights `d : σ → ℕ`.
For any `ℕ`-graded `P`-module `M = ⨁_{n : ℕ} ℳ n`:

* **Graded Nakayama.** Homogeneous elements lifting a `k`-spanning family of `M ⧸ P₊ M` span `M`
  over `P` (`TauCeti.GradedModule.span_range_eq_top_of_span_range_quotient_mk_eq_top`).
* **Local-to-global freeness.** When `σ` is finite and `M` is finitely generated over `P`, if the
  localization `M_{P₊}` at the irrelevant ideal `P₊` is a free module over `P_{P₊}`, then every
  homogeneous `k`-basis of `M ⧸ P₊ M` lifts to a finite homogeneous `P`-basis of `M`
  (`TauCeti.GradedModule.exists_homogeneous_basis_of_free_localization` and
  `TauCeti.GradedModule.free_of_free_localization`).

## Main results

* `TauCeti.GradedModule.span_range_eq_top_of_span_range_quotient_mk_eq_top`: graded Nakayama for
  positively weighted polynomial modules.
* `TauCeti.GradedModule.exists_homogeneous_basis_of_free_localization` and
  `TauCeti.GradedModule.free_of_free_localization`: finite positively graded `k[X_σ]`-modules
  that are free at `P₊` admit a finite homogeneous `k[X_σ]`-basis.

## References

* L. Smith, *Polynomial invariants of finite groups. A survey of recent developments*,
  Bull. Amer. Math. Soc. **34** (1997), 211–250, pp. 219–220.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Univ. Press (1993), § 1.5 and § 2.1.
-/

public section

open DirectSum IsLocalRing MvPolynomial TauCeti

namespace TauCeti.GradedModule

variable {k σ M : Type*} [Field k] [Finite σ] {d : σ → ℕ}
  [AddCommGroup M] [Module k M] [Module (MvPolynomial σ k) M]
  [IsScalarTower k (MvPolynomial σ k) M]

omit [Finite σ] in
/-- For positive weights, a polynomial in `idealOfVars` has zero weight-zero component. -/
private theorem weightedHomogeneousComponent_zero_of_mem_idealOfVars
    (hd : ∀ i, 0 < d i) {p : MvPolynomial σ k} (hp : p ∈ idealOfVars σ k) :
    weightedHomogeneousComponent d 0 p = 0 := by
  have hmem : weightedHomogeneousComponent d 0 p ∈ weightedHomogeneousSubmodule k d 0 :=
    weightedHomogeneousComponent_mem d p 0
  have hC := (mem_weightedHomogeneousSubmodule ..).1 hmem |>.eq_C_coeff_zero hd
  have hc : (weightedHomogeneousComponent d 0 p).coeff 0 = 0 := by
    simp only [coeff_weightedHomogeneousComponent, map_zero, ↓reduceIte]
    exact MvPolynomial.mem_idealOfVars_iff.1 hp
  rwa [hc, map_zero] at hC

omit [Finite σ] [IsScalarTower k (MvPolynomial σ k) M] in
/-- Coarsening an `ℕ`-grading compatible with `d`-weighted `MvPolynomial σ k`-multiplication yields
a `ℤ`-graded `GradedSMul` instance. -/
private theorem gradedSMul_coarsen_weighted
    (ℳ : ℕ → Submodule k M) [DirectSum.Decomposition ℳ]
    (hsmul : ∀ (j n : ℕ) (p : MvPolynomial σ k),
      p ∈ weightedHomogeneousSubmodule k d j → ∀ m ∈ ℳ n, p • m ∈ ℳ (j + n)) :
    SetLike.GradedSMul (weightedHomogeneousSubmodule k (fun j ↦ (d j : ℤ)))
      (InternalGrading.ofDecomposition (coarsenGrading ℳ (Nat.castAddMonoidHom ℤ))).piece := by
  refine ⟨fun {i j p m} hp hm ↦ ?_⟩
  rw [InternalGrading.ofDecomposition_piece] at hm ⊢
  rcases lt_or_ge i 0 with hi | hi
  · have hpbot : p ∈ (⊥ : Submodule k (MvPolynomial σ k)) := by
      rwa [weightedHomogeneousSubmodule_eq_bot_of_neg (fun j ↦ Int.natCast_nonneg _) hi] at hp
    rw [(Submodule.mem_bot k).1 hpbot, zero_smul]
    exact zero_mem _
  · lift i to ℕ using hi
    have hp' : p ∈ weightedHomogeneousSubmodule k d i := fun e he ↦ by
      have h1 := (mem_weightedHomogeneousSubmodule ..).1 hp he
      simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at h1 ⊢
      exact_mod_cast h1
    refine coarsenGrading_induction hm (fun n hn y hy ↦ ?_) (by simp)
      fun y z hy hz ↦ by rw [smul_add]; exact add_mem hy hz
    rw [← hn]
    exact mem_coarsenGrading_of_mem (Nat.castAddMonoidHom ℤ) (hsmul i n p hp' y hy)

omit [Finite σ] in
/-- For positive weights, every element of `P₊ • M` lies in the positive-weight action on `M`. -/
private theorem idealOfVars_smul_top_le_positive_smul_top
    (hd : ∀ i, 0 < d i) {x : M} (hx : x ∈ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M)) :
    x ∈ (⨆ (i : ℤ) (_ : 0 < i),
      weightedHomogeneousSubmodule k (fun j ↦ (d j : ℤ)) i) • (⊤ : Submodule k M) := by
  refine Submodule.smul_induction_on hx (fun p hp m _ ↦ ?_) fun _ _ hu hv ↦ add_mem hu hv
  rw [← sum_weightedHomogeneousComponent d p,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p), Finset.sum_smul]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [weightedHomogeneousComponent_zero_of_mem_idealOfVars hd hp, zero_smul]
    exact zero_mem _
  · refine Submodule.smul_mem_smul
      (Submodule.mem_iSup_of_mem (j : ℤ) <| Submodule.mem_iSup_of_mem (by omega) fun e he ↦ ?_)
      Submodule.mem_top
    have hmem := weightedHomogeneousComponent_mem d p j he
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at hmem ⊢
    exact_mod_cast hmem

omit [Finite σ] in
/-- **Graded Nakayama for weighted polynomial modules.** If homogeneous elements `b i ∈ ℳ (e i)`
map to a `k`-spanning family of `M ⧸ P₊ M`, then they span `M` over `P = k[X_σ]`. -/
theorem span_range_eq_top_of_span_range_quotient_mk_eq_top
    (hd : ∀ i, 0 < d i) (ℳ : ℕ → Submodule k M) [DirectSum.Decomposition ℳ]
    (hsmul : ∀ (j n : ℕ) (p : MvPolynomial σ k),
      p ∈ weightedHomogeneousSubmodule k d j → ∀ m ∈ ℳ n, p • m ∈ ℳ (j + n))
    {ι : Type*} (b : ι → M) (hb : ∀ i, ∃ e, b i ∈ ℳ e)
    (hspan : Submodule.span k (Set.range (fun i ↦
      (Submodule.Quotient.mk (b i) : M ⧸ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M)))) =
        ⊤) :
    Submodule.span (MvPolynomial σ k) (Set.range b) = ⊤ := by
  classical
  set P := MvPolynomial σ k
  set P₀ := idealOfVars σ k
  set U := Submodule.span P (Set.range b)
  set I : Submodule P M := P₀ • ⊤
  let 𝒜 : ℤ → Submodule k P := weightedHomogeneousSubmodule k (fun j ↦ (d j : ℤ))
  let := weightedGradedAlgebra k (fun j ↦ (d j : ℤ))
  let G : InternalGrading k M ℤ :=
    InternalGrading.ofDecomposition (coarsenGrading ℳ (Nat.castAddMonoidHom ℤ))
  have := gradedSMul_coarsen_weighted ℳ hsmul
  have hhom : SetLike.IsHomogeneous G.piece U :=
    InternalGrading.isHomogeneous_span_of_gradedSMul 𝒜 (Set.range b) fun _ ⟨i, hi⟩ ↦ by
      obtain ⟨e, he⟩ := hb i
      exact ⟨e, by rw [InternalGrading.ofDecomposition_piece]; exact hi ▸
        mem_coarsenGrading_of_mem (Nat.castAddMonoidHom ℤ) he⟩
  have hbelow : ∀ p < (0 : ℤ), G.piece p = ⊥ := fun p hp ↦ (Submodule.eq_bot_iff _).2 fun x hx ↦ by
    rw [InternalGrading.ofDecomposition_piece] at hx
    exact coarsenGrading_induction hx (fun n hn _ _ ↦ False.elim (by
      simp only [Nat.coe_castAddMonoidHom] at hn; omega)) rfl fun y z hy hz ↦ by simp [hy, hz]
  -- Reduce to checking each homogeneous piece modulo `U` lies in `𝒜₊ • ⊤`.
  refine InternalGrading.eq_top_of_piece_le_sup_positive_smul_top 𝒜 U hhom 0 hbelow fun p x _ ↦ ?_
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (hspan ▸ Submodule.mem_top (x := (Submodule.Quotient.mk x : M ⧸ I)))
  set q : M := c.sum fun i a ↦ a • b i
  have hqU : q ∈ U := U.sum_mem fun i _ ↦
    Submodule.smul_of_tower_mem U _ (Submodule.subset_span ⟨i, rfl⟩)
  have hsmul_mk (a : k) (m : M) :
      a • (Submodule.Quotient.mk m : M ⧸ I) = Submodule.Quotient.mk (a • m) := by
    rw [← algebraMap_smul P a m, ← Submodule.Quotient.mk_smul, algebraMap_smul]
  have hxq : x - q ∈ I := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero, ← hc,
      ← I.mkQ_apply, map_finsuppSum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only
      rw [I.mkQ_apply, hsmul_mk]
  rw [← add_sub_cancel q x]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hqU)
    (Submodule.mem_sup_right (idealOfVars_smul_top_le_positive_smul_top hd hxq))

omit [Finite σ] [Module k M] [IsScalarTower k (MvPolynomial σ k) M] in
/-- Additive closure step for clearing denominators in `exists_smul_mk_mem_of_mem_map_smul`. -/
private theorem exists_smul_mk_mem_add {y₁ y₂ : LocalizedModule (idealOfVars σ k).primeCompl M}
    {m₁ m₂ : M} {t₁ t₂ : (idealOfVars σ k).primeCompl}
    (hm₁ : m₁ ∈ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M))
    (hm₂ : m₂ ∈ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M))
    (ht₁ : (t₁ : MvPolynomial σ k) • y₁ = LocalizedModule.mk m₁ 1)
    (ht₂ : (t₂ : MvPolynomial σ k) • y₂ = LocalizedModule.mk m₂ 1) :
    ∃ (m : M) (t : (idealOfVars σ k).primeCompl),
      m ∈ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M) ∧
        (t : MvPolynomial σ k) • (y₁ + y₂) = LocalizedModule.mk m 1 := by
  refine ⟨(t₂ : MvPolynomial σ k) • m₁ + (t₁ : MvPolynomial σ k) • m₂, t₁ * t₂,
    add_mem (Submodule.smul_mem _ _ hm₁) (Submodule.smul_mem _ _ hm₂), ?_⟩
  rw [smul_add, Submonoid.coe_mul, mul_comm (t₁ : MvPolynomial σ k), mul_smul, ht₁,
    mul_comm (t₂ : MvPolynomial σ k) (t₁ : MvPolynomial σ k), mul_smul, ht₂]
  simp only [LocalizedModule.smul'_mk, LocalizedModule.mk_add_mk, one_smul, one_mul]

omit [Finite σ] [Module k M] [IsScalarTower k (MvPolynomial σ k) M] in
/-- Clearing denominators from `(P₊ · R₀) • L` down to `P₊ • M`. -/
private theorem exists_smul_mk_mem_of_mem_map_smul
    {y : LocalizedModule (idealOfVars σ k).primeCompl M}
    (hy : y ∈ (idealOfVars σ k).map (algebraMap (MvPolynomial σ k)
      (Localization.AtPrime (idealOfVars σ k))) •
      (⊤ : Submodule (Localization.AtPrime (idealOfVars σ k))
        (LocalizedModule (idealOfVars σ k).primeCompl M))) :
    ∃ (m : M) (t : (idealOfVars σ k).primeCompl),
      m ∈ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M) ∧
        (t : MvPolynomial σ k) • y = LocalizedModule.mk m 1 := by
  classical
  set P := MvPolynomial σ k
  set P₀ := idealOfVars σ k
  set R₀ := Localization.AtPrime P₀
  refine Submodule.smul_induction_on hy (fun r hr z _ ↦ ?_) fun y₁ y₂ hy₁ hy₂ ↦ ?_
  · induction z using LocalizedModule.induction_on with | h x v =>
    rw [Ideal.map] at hr
    induction hr using Submodule.span_induction with
    | zero => exact ⟨0, 1, zero_mem _, by simp⟩
    | mem _ h =>
      obtain ⟨p, hp, rfl⟩ := h
      refine ⟨p • x, v, Submodule.smul_mem_smul hp Submodule.mem_top, ?_⟩
      rw [algebraMap_smul, smul_comm]
      conv_lhs =>
        arg 2
        rw [LocalizedModule.smul'_mk, ← Submonoid.smul_def v x, LocalizedModule.mk_cancel]
      rw [LocalizedModule.smul'_mk]
    | add r₁ r₂ _ _ h₁ h₂ =>
      obtain ⟨m₁, t₁, hm₁, htm₁⟩ := h₁
      obtain ⟨m₂, t₂, hm₂, htm₂⟩ := h₂
      simpa only [add_smul] using exists_smul_mk_mem_add hm₁ hm₂ htm₁ htm₂
    | smul a r _ hr =>
      obtain ⟨m, t, hm, htm⟩ := hr
      obtain ⟨⟨c, u⟩, hcu⟩ := IsLocalization.mk'_surjective P₀.primeCompl a
      refine ⟨c • m, u * t, Submodule.smul_mem _ _ hm, ?_⟩
      have hu_a : algebraMap P R₀ (u : P) * a = algebraMap P R₀ c := by
        rw [← hcu, IsLocalization.mk'_spec']
      rw [smul_eq_mul, mul_smul, Submonoid.coe_mul, mul_smul, smul_comm (t : P) a,
        ← algebraMap_smul R₀ (u : P), ← mul_smul, hu_a, algebraMap_smul R₀ c, htm,
        LocalizedModule.smul'_mk]
  · obtain ⟨m₁, t₁, hm₁, htm₁⟩ := hy₁
    obtain ⟨m₂, t₂, hm₂, htm₂⟩ := hy₂
    exact exists_smul_mk_mem_add hm₁ hm₂ htm₁ htm₂

omit [Finite σ] [Module k M] [IsScalarTower k (MvPolynomial σ k) M] in
/-- Clearing denominators across a finite `R₀`-linear combination in `LocalizedModule`. -/
private theorem common_denom_fraction_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → M)
    (f : ι → Localization.AtPrime (idealOfVars σ k)) :
    ∃ (p p' : ι → MvPolynomial σ k) (u : ι → (idealOfVars σ k).primeCompl)
      (U : (idealOfVars σ k).primeCompl),
      (∀ j, IsLocalization.mk' (Localization.AtPrime (idealOfVars σ k)) (p j) (u j) = f j) ∧
      (∀ j ∈ s, p' j = p j * ∏ l ∈ s.erase j, (u l : MvPolynomial σ k)) ∧
      ((U : MvPolynomial σ k) • ∑ j ∈ s,
        f j • LocalizedModule.mk (b j) (1 : (idealOfVars σ k).primeCompl) =
        ∑ j ∈ s, p' j • LocalizedModule.mk (b j) (1 : (idealOfVars σ k).primeCompl)) := by
  classical
  let P := MvPolynomial σ k
  let P₀ := idealOfVars σ k
  let R₀ := Localization.AtPrime P₀
  choose pu hu using fun j ↦ IsLocalization.mk'_surjective P₀.primeCompl (f j)
  let p (j : ι) : P := (pu j).1
  let u (j : ι) : P₀.primeCompl := (pu j).2
  let U : P₀.primeCompl := ∏ j ∈ s, u j
  let p' (j : ι) : P := p j * ∏ l ∈ s.erase j, (u l : P)
  refine ⟨p, p', u, U, hu, fun _ _ ↦ rfl, ?_⟩
  have hmk_eq (j : ι) (hj : j ∈ s) :
      f j = algebraMap P R₀ (p' j) * IsLocalization.mk' R₀ 1 U := by
    rw [← hu j, ← IsLocalization.mk'_one (M := P₀.primeCompl) R₀, ← IsLocalization.mk'_mul,
      mul_one, one_mul]
    refine IsLocalization.mk'_eq_of_eq ?_
    simp only [p', U]
    push_cast
    rw [← Finset.mul_prod_erase s (fun l ↦ (u l : P)) hj]
    ring
  have hU1 : algebraMap P R₀ (U : P) * IsLocalization.mk' R₀ 1 U = 1 := by
    rw [← IsLocalization.mk'_one (M := P₀.primeCompl) R₀, ← IsLocalization.mk'_mul,
      mul_one, one_mul, IsLocalization.mk'_self']
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [← algebraMap_smul R₀ (U : P), smul_smul, hmk_eq j hj, mul_left_comm, hU1, mul_one,
    algebraMap_smul]

omit [Finite σ] in
/-- Modulo `P₊ • M`, any polynomial scalar `q : k[X_σ]` acts through its constant coefficient. -/
private theorem quotient_mk_smul_eq_coeff_zero (q : MvPolynomial σ k) (x : M) :
    (Submodule.Quotient.mk (q • x) :
        M ⧸ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M)) =
      q.coeff 0 • Submodule.Quotient.mk x := by
  symm
  rw [← algebraMap_smul (MvPolynomial σ k) (q.coeff 0) (Submodule.Quotient.mk x),
    ← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, ← sub_smul,
    Submodule.Quotient.mk_eq_zero]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [MvPolynomial.mem_idealOfVars_iff]
  simp [MvPolynomial.algebraMap_eq, sub_self]

omit [Finite σ] in
/-- If elements `b : ι → M` are `k`-linearly independent modulo `P₊ • M` and a polynomial linear
combination of their localizations lies in `(P₊ · R₀) • M_{P₊}`, then every coefficient lies in
`P₊`. -/
private theorem mem_idealOfVars_of_sum_smul_mk_mem_map_smul {ι : Type*} (b : ι → M)
    (hli : LinearIndependent k (fun i ↦
      (Submodule.Quotient.mk (b i) :
        M ⧸ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M))))
    {s : Finset ι} {p' : ι → MvPolynomial σ k}
    (hmem : (∑ j ∈ s, p' j • LocalizedModule.mk (b j) (1 : (idealOfVars σ k).primeCompl)) ∈
      (idealOfVars σ k).map
          (algebraMap (MvPolynomial σ k) (Localization.AtPrime (idealOfVars σ k))) •
        (⊤ : Submodule (Localization.AtPrime (idealOfVars σ k))
          (LocalizedModule (idealOfVars σ k).primeCompl M)))
    {i : ι} (hi : i ∈ s) :
    p' i ∈ idealOfVars σ k := by
  classical
  let P := MvPolynomial σ k
  let P₀ := idealOfVars σ k
  let L := LocalizedModule P₀.primeCompl M
  obtain ⟨m, t, hm, ht⟩ := exists_smul_mk_mem_of_mem_map_smul hmem
  have hmk_sum : ((t : P) • ∑ j ∈ s, p' j • LocalizedModule.mk (b j) 1 : L) =
      LocalizedModule.mk (∑ j ∈ s, ((t : P) * p' j) • b j) 1 := by
    rw [Finset.smul_sum]
    simp_rw [← LocalizedModule.mkLinearMap_apply P₀.primeCompl M, ← map_smul, ← map_sum, mul_smul]
  obtain ⟨w, hw⟩ := LocalizedModule.mk_eq.1 (hmk_sum.symm.trans ht)
  have hquot : (∑ j ∈ s, (((w : P) * (t : P) * p' j).coeff 0) •
      (Submodule.Quotient.mk (b j) : M ⧸ P₀ • (⊤ : Submodule P M))) = 0 := by
    have hrhs : (Submodule.Quotient.mk ((w : P) • ∑ j ∈ s, ((t : P) * p' j) • b j) :
        M ⧸ P₀ • (⊤ : Submodule P M)) = 0 := by
      simp only [one_smul, Submonoid.smul_def] at hw
      rw [hw, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem _ _ hm
    rw [Finset.smul_sum, ← (P₀ • (⊤ : Submodule P M)).mkQ_apply, map_sum] at hrhs
    simpa only [Submodule.mkQ_apply, ← mul_smul, ← mul_assoc, P, P₀,
      quotient_mk_smul_eq_coeff_zero] using hrhs
  have hcoeff0 := (linearIndependent_iff'.1 hli) s _ hquot i hi
  simp only [← constantCoeff_eq, map_mul, mul_eq_zero] at hcoeff0
  have hw0 : (w : P).coeff 0 ≠ 0 := fun h ↦ w.property (MvPolynomial.mem_idealOfVars_iff.2 h)
  have ht0 : (t : P).coeff 0 ≠ 0 := fun h ↦ t.property (MvPolynomial.mem_idealOfVars_iff.2 h)
  exact MvPolynomial.mem_idealOfVars_iff.2 <| by
    rw [← constantCoeff_eq]
    exact hcoeff0.resolve_left (by simp [constantCoeff_eq, hw0, ht0])

omit [Finite σ] in
/-- Elements of `M` whose classes modulo `P₊ M` are `k`-linearly independent remain linearly
independent modulo the maximal ideal after localizing at `P₊`. -/
private theorem linearIndependent_residue_localizedModule
    {ι : Type*} (b : ι → M)
    (hli : LinearIndependent k (fun i ↦
      (Submodule.Quotient.mk (b i) : M ⧸ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M)))) :
    LinearIndependent
      (Localization.AtPrime (idealOfVars σ k) ⧸
        maximalIdeal (Localization.AtPrime (idealOfVars σ k)))
      (fun i ↦ (Submodule.Quotient.mk (LocalizedModule.mk (b i) 1) :
        LocalizedModule (idealOfVars σ k).primeCompl M ⧸
          maximalIdeal (Localization.AtPrime (idealOfVars σ k)) •
            (⊤ : Submodule (Localization.AtPrime (idealOfVars σ k))
              (LocalizedModule (idealOfVars σ k).primeCompl M)))) := by
  classical
  set P := MvPolynomial σ k
  set P₀ := idealOfVars σ k
  set R₀ := Localization.AtPrime P₀
  set L := LocalizedModule P₀.primeCompl M
  set 𝔪 := maximalIdeal R₀
  rw [linearIndependent_iff']
  intro s c hc i hi
  by_contra hci0
  choose r hr using fun j ↦ Ideal.Quotient.mk_surjective (c j)
  obtain ⟨p, p', u, U, hu, hp', hsum_clear⟩ := common_denom_fraction_sum s b r
  have hsum_mem : (∑ j ∈ s, p' j • LocalizedModule.mk (b j) 1 : L) ∈ 𝔪 • (⊤ : Submodule R₀ L) := by
    have hq0 : (Submodule.Quotient.mk (∑ j ∈ s, r j • LocalizedModule.mk (b j) 1 : L) :
        L ⧸ 𝔪 • (⊤ : Submodule R₀ L)) = 0 := by
      rw [← (𝔪 • (⊤ : Submodule R₀ L)).mkQ_apply, map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hc
      rw [LinearMap.map_smul, (𝔪 • (⊤ : Submodule R₀ L)).mkQ_apply,
        ← algebraMap_smul (R₀ ⧸ 𝔪) (r j), Ideal.Quotient.algebraMap_eq, hr j]
    rw [← hsum_clear, ← algebraMap_smul R₀ (U : P)]
    exact Submodule.smul_mem _ _ ((Submodule.Quotient.mk_eq_zero _).1 hq0)
  dsimp only [𝔪] at hsum_mem
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at hsum_mem
  have hpi : p' i ∈ P₀ := mem_idealOfVars_of_sum_smul_mk_mem_map_smul b hli hsum_mem hi
  have hmem_pi : p i ∈ P₀ := by
    rw [hp' i hi] at hpi
    have hprod_not : (∏ l ∈ s.erase i, (u l : P)) ∉ P₀ :=
      (Ideal.IsPrime.prod_mem_iff (p := P₀)).not.2 fun ⟨l, _, hl⟩ ↦ (u l).property hl
    exact (Ideal.IsPrime.mem_or_mem inferInstance hpi).resolve_right hprod_not
  have hri : r i ∈ 𝔪 := by
    dsimp only [𝔪]
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← hu i, IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hmem_pi)
  exact hci0 (by rw [← hr i, Ideal.Quotient.eq_zero_iff_mem]; exact hri)

omit [Finite σ] [Module k M] [IsScalarTower k (MvPolynomial σ k) M] in
/-- A `P`-spanning family `b : ι → M` spans `M_{P₊}` over `P_{P₊}`. -/
private theorem surjective_linearCombination_localizedModule {ι : Type*} [Fintype ι] (b : ι → M)
    (hspan : Submodule.span (MvPolynomial σ k) (Set.range b) = ⊤) :
    Function.Surjective (Fintype.linearCombination (Localization.AtPrime (idealOfVars σ k))
      fun i ↦ LocalizedModule.mk (b i) (1 : (idealOfVars σ k).primeCompl)) := fun y ↦ by
  set P := MvPolynomial σ k
  set P₀ := idealOfVars σ k
  set R₀ := Localization.AtPrime P₀
  induction y using LocalizedModule.induction_on with | h m u =>
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (hspan ▸ Submodule.mem_top (x := m))
  refine ⟨fun i ↦ IsLocalization.mk' R₀ (c i) u, ?_⟩
  refine (IsLocalizedModule.smul_inj (LocalizedModule.mkLinearMap P₀.primeCompl M) u _ _).1 ?_
  rw [Submonoid.smul_def]
  conv_rhs =>
    rw [Submonoid.smul_def, LocalizedModule.smul'_mk, ← Submonoid.smul_def u m,
      LocalizedModule.mk_cancel]
  have hsmul_g : (u : P) • Fintype.linearCombination R₀
      (fun i ↦ LocalizedModule.mk (b i) (1 : P₀.primeCompl))
      (fun i ↦ IsLocalization.mk' R₀ (c i) u) =
      ∑ i, c i • LocalizedModule.mk (b i) (1 : P₀.primeCompl) := by
    simp only [Fintype.linearCombination_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← algebraMap_smul R₀ (u : P), smul_smul, ← IsLocalization.mk'_one (M := P₀.primeCompl) R₀,
      ← IsLocalization.mk'_mul, one_mul, IsLocalization.mk'_mul_cancel_left, algebraMap_smul]
  rw [hsmul_g]
  simp_rw [← LocalizedModule.mkLinearMap_apply P₀.primeCompl M, ← map_smul, ← map_sum]
  congr 1
  simpa [Finsupp.sum_fintype] using hc

/-- Elements spanning `M` whose residue classes modulo `P₊ M` are `k`-linearly independent
are `P`-linearly independent whenever the localization `M_{P₊}` is finite free. -/
private theorem linearIndependent_of_free_localization
    {ι : Type*} [Finite ι] (b : ι → M)
    (hspan : Submodule.span (MvPolynomial σ k) (Set.range b) = ⊤)
    (hli : LinearIndependent k (fun i ↦
      (Submodule.Quotient.mk (b i) : M ⧸ idealOfVars σ k • (⊤ : Submodule (MvPolynomial σ k) M))))
    [Module.Finite (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)]
    [Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)] :
    LinearIndependent (MvPolynomial σ k) b := by
  classical
  let := Fintype.ofFinite ι
  set P := MvPolynomial σ k
  set P₀ := idealOfVars σ k
  set R₀ := Localization.AtPrime P₀
  set L := LocalizedModule P₀.primeCompl M
  let g : (ι → R₀) →ₗ[R₀] L := Fintype.linearCombination R₀ fun i ↦ LocalizedModule.mk (b i) 1
  have hg_surj : Function.Surjective g := surjective_linearCombination_localizedModule b hspan
  have hliR := linearIndependent_residue_localizedModule b hli
  let := Ideal.Quotient.field (maximalIdeal R₀)
  have : Module.Finite (R₀ ⧸ maximalIdeal R₀) (L ⧸ maximalIdeal R₀ • (⊤ : Submodule R₀ L)) :=
    Module.Finite.of_restrictScalars_finite R₀ _ _
  have hcard : Fintype.card ι ≤ Module.finrank R₀ L := by
    rw [← TauCeti.IsLocalRing.finrank_quotient_maximalIdeal_smul_top_eq]
    exact hliR.fintype_card_le_finrank
  have : IsNoetherianRing P := inferInstance
  have : IsNoetherianRing R₀ := IsLocalization.isNoetherianRing P₀.primeCompl R₀ inferInstance
  have hg_inj : Function.Injective g :=
    (OrzechProperty.bijective_of_surjective_of_finrank_le g hg_surj
      (by simpa [Module.finrank_pi] using hcard)).1
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc₀ : g (fun j ↦ algebraMap P R₀ (c j)) = 0 := by
    have : g (fun j ↦ algebraMap P R₀ (c j)) = LocalizedModule.mk (∑ j, c j • b j) 1 := by
      simp only [g, Fintype.linearCombination_apply,
        ← LocalizedModule.mkLinearMap_apply P₀.primeCompl M, algebraMap_smul, ← map_smul, ← map_sum]
    rw [this, hc, LocalizedModule.zero_mk]
  have hci0 : algebraMap P R₀ (c i) = 0 := congr_fun (hg_inj (hc₀.trans (map_zero g).symm)) i
  exact IsLocalization.injective (M := P₀.primeCompl) (S := R₀) (fun x hx ↦
    mem_nonZeroDivisors_of_ne_zero fun hx0 ↦
      Ideal.mem_primeCompl_iff.1 hx (hx0 ▸ Ideal.zero_mem _))
    (hci0.trans (map_zero (algebraMap P R₀)).symm)

/-- **Graded local-to-global freeness over `k[X_σ]`.** Every finite positively `ℕ`-graded module
over `P = k[X_σ]` whose localization at the irrelevant ideal `P₊` is free admits a finite `P`-basis
of homogeneous elements. -/
theorem exists_homogeneous_basis_of_free_localization
    (hd : ∀ i, 0 < d i) (ℳ : ℕ → Submodule k M) [DirectSum.Decomposition ℳ]
    (hsmul : ∀ (j n : ℕ) (p : MvPolynomial σ k),
      p ∈ weightedHomogeneousSubmodule k d j → ∀ m ∈ ℳ n, p • m ∈ ℳ (j + n))
    [Module.Finite (MvPolynomial σ k) M]
    [Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (MvPolynomial σ k) M), ∀ i, ∃ e, b i ∈ ℳ e := by
  classical
  set P := MvPolynomial σ k
  set P₀ := idealOfVars σ k
  set R₀ := Localization.AtPrime P₀
  set L := LocalizedModule P₀.primeCompl M
  let S : Set (M ⧸ P₀ • (⊤ : Submodule P M)) :=
    {y | ∃ e, ∃ m ∈ ℳ e, (Submodule.Quotient.mk m : M ⧸ P₀ • (⊤ : Submodule P M)) = y}
  obtain ⟨t, hts, htspan, htli⟩ := exists_linearIndependent k S
  replace htspan : Submodule.span k t = ⊤ := by
    refine htspan.trans (eq_top_iff.2 fun y _ ↦ ?_)
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← DirectSum.sum_support_decompose ℳ m, ← (P₀ • (⊤ : Submodule P M)).mkQ_apply, map_sum]
    exact Submodule.sum_mem _ fun e _ ↦
      Submodule.subset_span ⟨e, _, SetLike.coe_mem _, (P₀ • (⊤ : Submodule P M)).mkQ_apply _⟩
  choose e b hb hbt using fun y : t ↦ hts y.property
  have hmk : (fun y : t ↦ (Submodule.Quotient.mk (b y) : M ⧸ P₀ • (⊤ : Submodule P M))) =
      Subtype.val := funext hbt
  have hli_k : LinearIndependent k (fun y : t ↦
      (Submodule.Quotient.mk (b y) : M ⧸ P₀ • (⊤ : Submodule P M))) :=
    hmk ▸ htli
  have hspan_k : Submodule.span k (Set.range fun y : t ↦
      (Submodule.Quotient.mk (b y) : M ⧸ P₀ • (⊤ : Submodule P M))) = ⊤ := by
    rwa [hmk, Subtype.range_coe]
  let := Ideal.Quotient.field (maximalIdeal R₀)
  have : Module.Finite (R₀ ⧸ maximalIdeal R₀) (L ⧸ maximalIdeal R₀ • (⊤ : Submodule R₀ L)) :=
    Module.Finite.of_restrictScalars_finite R₀ _ _
  have : Finite t := (linearIndependent_residue_localizedModule b hli_k).finite
  have : Fintype t := Fintype.ofFinite t
  have hspan_P := span_range_eq_top_of_span_range_quotient_mk_eq_top hd ℳ hsmul b
    (fun y ↦ ⟨e y, hb y⟩) hspan_k
  have hli_P := linearIndependent_of_free_localization b hspan_P hli_k
  let B : Module.Basis t P M := Module.Basis.mk hli_P hspan_P.ge
  let eqv := Fintype.equivFin t
  refine ⟨Fintype.card t, B.reindex eqv, fun i ↦ ⟨e (eqv.symm i), ?_⟩⟩
  simpa [B] using hb (eqv.symm i)

/-- A finite positively `ℕ`-graded module over `k[X_σ]` that is free after localizing at the
irrelevant ideal is globally free over `k[X_σ]`. -/
theorem free_of_free_localization
    (hd : ∀ i, 0 < d i) (ℳ : ℕ → Submodule k M) [DirectSum.Decomposition ℳ]
    (hsmul : ∀ (j n : ℕ) (p : MvPolynomial σ k),
      p ∈ weightedHomogeneousSubmodule k d j → ∀ m ∈ ℳ n, p • m ∈ ℳ (j + n))
    [Module.Finite (MvPolynomial σ k) M]
    [Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)] :
    Module.Free (MvPolynomial σ k) M := by
  obtain ⟨_, b, -⟩ := exists_homogeneous_basis_of_free_localization hd ℳ hsmul
  exact Module.Free.of_basis b

end TauCeti.GradedModule
