/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Module.ULift
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Ruzsa's modelling lemma

This file proves Ruzsa's modelling lemma in the two standard additive-combinatorial settings:
torsion-free abelian groups and vector spaces over a prime field `𝔽_p`.

* In a torsion-free abelian group `G`, every finite subset `A` admits a Freiman `k`-isomorphism
  into `ℤ` preserving `#(k • A - k • A)`, and for every `k ≥ 1` and every `q ≥ #(k • A - k • A)`
  there exist `A' ⊆ A` with `#A ≤ k * #A'` and `φ : G → ZMod q` that is a Freiman
  `k`-isomorphism from `A'` onto `φ '' A'`.
* In a `ZMod p`-vector space `G` (`p` prime), for every finite subset `A` and every `s ≥ 1`, there
  exist `m : ℕ` with `p ^ m ≤ 1 + (p - 1) * #((s • A - s • A).erase 0)` and a `ZMod p`-linear map
  `φ : G →ₗ[ZMod p] (Fin m → ZMod p)` that is a Freiman `s`-isomorphism from `A` onto `φ '' A`.
  When `A` is nonempty, lifting along `ULift` yields a finite `ZMod p`-vector space `G'` in any
  universe with `Fintype.card G' ≤ p * #(s • A - s • A)`.

## Main results

* `AddMonoidHomClass.isAddFreimanIso_iff`: an additive homomorphism `f : F` is a Freiman
  `k`-isomorphism on `A` (for `1 ≤ k`) if and only if `ker f ∩ (k • A - k • A) ⊆ {0}`.
* `Finset.exists_isAddFreimanIso_int`: every finite subset `A` of a torsion-free abelian group is
  Freiman `k`-isomorphic to a finite subset of `ℤ` with the same `#(k • A - k • A)`.
* `Finset.exists_isAddFreimanIso_zmod_int` and `Finset.exists_isAddFreimanIso_zmod`: Ruzsa's
  modelling lemma in `ℤ` and in arbitrary torsion-free abelian groups.
* `Finset.exists_linearMap_isAddFreimanIso_fin` and `Finset.exists_linearMap_isAddFreimanIso`:
  Ruzsa's modelling lemma in vector spaces over `ZMod p`.
* `Finset.isAddFreimanIso_two_intCast_Ico`: concrete check for `A = {0, 1, …, n - 1} ⊆ ℤ`.

## References

* I. Z. Ruzsa, *Sumsets and structure*, in *Combinatorial Number Theory and Additive Group Theory*,
  Birkhäuser, 2009, Theorem 3.5.
* B. Green and I. Z. Ruzsa, *Freiman's theorem in an arbitrary abelian group*, J. Lond. Math. Soc.
  75 (2007), 163–175, Proposition 6.1.
* T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Anal. PDE 5 (2012), 627–655, Lemma 11.2.
-/

public section

open scoped Pointwise

/-! ### Sumsets, multisets, and Freiman isomorphisms from homomorphisms -/

section SumsetMultiset

variable {F G H : Type*}

namespace Finset

/-- The sum of a multiset of `k` elements of `A` lies in the `k`-fold sumset `k • A`. -/
lemma multiset_sum_mem_nsmul [AddCommMonoid G] [DecidableEq G] {A : Finset G} {s : Multiset G}
    {k : ℕ} (hsA : ∀ ⦃x⦄, x ∈ s → x ∈ A) (hs : Multiset.card s = k) : s.sum ∈ k • A := by
  induction s using Multiset.induction_on generalizing k with
  | empty => cases hs; simp
  | cons a s ih =>
    cases k with
    | zero => simp at hs
    | succ k =>
      have hsum := ih (fun x hx => hsA (Multiset.mem_cons_of_mem hx)) (by simpa using hs)
      rw [Multiset.sum_cons, add_comm a, succ_nsmul]
      exact Finset.add_mem_add hsum (hsA (Multiset.mem_cons_self a s))

/-- Every element of `k • A` is the sum of a multiset of `k` elements of `A`. -/
lemma exists_multiset_sum_eq_of_mem_nsmul [AddCommMonoid G] [DecidableEq G] {A : Finset G}
    {k : ℕ} {x : G} (hx : x ∈ k • A) :
    ∃ s : Multiset G, (∀ ⦃a⦄, a ∈ s → a ∈ A) ∧ Multiset.card s = k ∧ s.sum = x := by
  induction k generalizing x with
  | zero => rw [zero_nsmul, Finset.mem_zero] at hx; exact ⟨0, by simp, by simp, hx.symm⟩
  | succ k ih =>
    rw [succ_nsmul, Finset.mem_add] at hx
    rcases hx with ⟨y, hy, a, ha, rfl⟩
    rcases ih hy with ⟨s, hsA, hs, rfl⟩
    refine ⟨a ::ₘ s, fun b hb => (Multiset.mem_cons.mp hb).elim (fun h => h ▸ ha) (fun h => hsA h),
      by simp [hs], by rw [Multiset.sum_cons, add_comm]⟩

/-- For `1 ≤ k`, the difference set `A - A` is contained in `k • A - k • A`. -/
lemma sub_mem_nsmul_sub_nsmul [AddCommGroup G] [DecidableEq G] {A : Finset G} {k : ℕ}
    (hk : 1 ≤ k) {a b : G} (ha : a ∈ A) (hb : b ∈ A) : a - b ∈ k • A - k • A := by
  have h1 : (k - 1) • a + a ∈ k • A := by
    rw [← Nat.sub_add_cancel hk, succ_nsmul]; exact add_mem_add (nsmul_mem_nsmul ha) ha
  have h2 : (k - 1) • a + b ∈ k • A := by
    rw [← Nat.sub_add_cancel hk, succ_nsmul]; exact add_mem_add (nsmul_mem_nsmul ha) hb
  rw [show a - b = ((k - 1) • a + a) - ((k - 1) • a + b) by abel]
  exact Finset.sub_mem_sub h1 h2

/-- If `A` is nonempty, then `0 ∈ k • A - k • A`. -/
lemma zero_mem_nsmul_sub_nsmul [AddCommGroup G] [DecidableEq G] {A : Finset G} (hA : A.Nonempty)
    (k : ℕ) : (0 : G) ∈ k • A - k • A := by
  rcases hA with ⟨a, ha⟩
  simpa using Finset.sub_mem_sub (Finset.nsmul_mem_nsmul (n := k) ha)
    (Finset.nsmul_mem_nsmul (n := k) ha)

end Finset

/-- An additive homomorphism `f` is a Freiman `k`-isomorphism on `A` (for `1 ≤ k`) if and only if
its kernel meets `k • A - k • A` trivially. -/
theorem AddMonoidHomClass.isAddFreimanIso_iff [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    [FunLike F G H] [AddMonoidHomClass F G H] (f : F) {A : Finset G} {k : ℕ} (hk : 1 ≤ k) :
    IsAddFreimanIso k (A : Set G) (f '' (A : Set G)) f ↔
      ∀ d ∈ k • A - k • A, f d = 0 → d = 0 := by
  constructor
  · intro hf d hd hfd
    rcases Finset.mem_sub.mp hd with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.exists_multiset_sum_eq_of_mem_nsmul hx with ⟨s, hsA, hs, rfl⟩
    rcases Finset.exists_multiset_sum_eq_of_mem_nsmul hy with ⟨t, htA, ht, rfl⟩
    have hst : (s.map f).sum = (t.map f).sum := by
      rw [← map_multiset_sum, ← map_multiset_sum, ← sub_eq_zero, ← map_sub]; exact hfd
    exact sub_eq_zero.mpr
      ((hf.map_sum_eq_map_sum (fun _ ha => hsA ha) (fun _ ha => htA ha) hs ht).mp hst)
  · intro hker
    refine ⟨⟨Set.mapsTo_image f _, fun _ ha _ hb hab => sub_eq_zero.mp (hker _
        (Finset.sub_mem_nsmul_sub_nsmul hk ha hb) (by rw [map_sub, hab, sub_self])),
        Set.surjOn_image f _⟩, fun s t hsA htA hs ht => ?_⟩
    rw [← map_multiset_sum, ← map_multiset_sum]
    refine ⟨fun hst => sub_eq_zero.mp (hker _ ?_ (by rw [map_sub, hst, sub_self])),
      fun hst => by rw [hst]⟩
    exact Finset.sub_mem_sub (Finset.multiset_sum_mem_nsmul hsA hs)
      (Finset.multiset_sum_mem_nsmul htA ht)

/-- Every element of `k • A` lies in any submodule containing `A`. -/
private lemma mem_submodule_of_mem_nsmul {R : Type*} [Ring R] [AddCommGroup G] [Module R G]
    [DecidableEq G] {V : Submodule R G} {A : Finset G} (hAV : ∀ a ∈ A, a ∈ V) {k : ℕ} {x : G}
    (hx : x ∈ k • A) : x ∈ V := by
  rcases Finset.exists_multiset_sum_eq_of_mem_nsmul hx with ⟨s, hsA, _, rfl⟩
  exact V.multiset_sum_mem s fun a ha => hAV a (hsA ha)

/-- Mapping a finite set by an additive homomorphism does not increase the number of nonzero
elements. -/
private lemma card_image_erase_zero_le [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    [DecidableEq H] [FunLike F G H] [AddMonoidHomClass F G H] (f : F) (D : Finset G) :
    ((D.image f).erase 0).card ≤ (D.erase 0).card := by
  have hsub : (D.image f).erase 0 ⊆ (D.erase 0).image f := fun y hy => by
    rcases Finset.mem_erase.mp hy with ⟨hy0, hyimg⟩
    rcases Finset.mem_image.mp hyimg with ⟨d, hd, rfl⟩
    exact Finset.mem_image_of_mem f
      (Finset.mem_erase.mpr ⟨fun h0 => hy0 (by rw [h0, map_zero]), hd⟩)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end SumsetMultiset

/-! ### Reduction from torsion-free abelian groups to `ℤ` -/

section TorsionFreeToInt

/-- Base-`B` evaluation of an integer vector with all entries of absolute value strictly less than
`B` vanishes if and only if the vector is zero. -/
private lemma baseEval_eq_zero_iff {r B : ℕ} (hB : 0 < B) {v : Fin r → ℤ}
    (hv : ∀ i, (v i).natAbs < B) :
    (∑ i : Fin r, (B : ℤ) ^ (i : ℕ) * v i) = 0 ↔ v = 0 := by
  constructor
  · intro hsum
    induction r with
    | zero => ext i; exact Fin.elim0 i
    | succ r ih =>
      rw [Fin.sum_univ_succ] at hsum
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc] at hsum
      rw [← Finset.mul_sum] at hsum
      have hdvd : (B : ℤ) ∣ v 0 :=
        ⟨-(∑ i : Fin r, (B : ℤ) ^ (i : ℕ) * v i.succ), by linarith⟩
      have hv0 : v 0 = 0 :=
        Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hdvd) (hv 0))
      rw [hv0, zero_add] at hsum
      have htail := (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB))
      have hsucc : (fun i : Fin r => v i.succ) = 0 := ih (fun i => hv i.succ) htail
      ext i; exact Fin.cases hv0 (fun j => congrFun hsucc j) i
  · rintro rfl; simp

/-- For any finite subset `F` of `Fin r → ℤ`, there exists an additive homomorphism
`ψ : (Fin r → ℤ) →+ ℤ` whose kernel meets `F` trivially. -/
private lemma exists_addMonoidHom_int_of_fin {r : ℕ} (F : Finset (Fin r → ℤ)) :
    ∃ ψ : (Fin r → ℤ) →+ ℤ, ∀ x ∈ F, ψ x = 0 → x = 0 := by
  let B : ℕ := 1 + F.sup (fun v => Finset.univ.sup (fun i : Fin r => (v i).natAbs))
  let ψ : (Fin r → ℤ) →+ ℤ :=
    { toFun := fun v => ∑ i : Fin r, (B : ℤ) ^ (i : ℕ) * v i
      map_zero' := by simp
      map_add' := fun u v => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  refine ⟨ψ, fun x hx hψ => (baseEval_eq_zero_iff (Nat.add_pos_left Nat.zero_lt_one _) ?_).mp hψ⟩
  intro i
  have h1 := Finset.le_sup (f := fun j : Fin r => (x j).natAbs) (Finset.mem_univ i)
  have h2 := Finset.le_sup (f := fun v => Finset.univ.sup (fun j : Fin r => (v j).natAbs)) hx
  exact Nat.lt_of_le_of_lt (h1.trans h2) (Nat.lt_add_of_pos_left Nat.zero_lt_one)

/-- For `ψ : G → ℤ` agreeing with `f : S →+ ℤ` on a subgroup containing `A`, `k • A - k • A`
commutes with `Finset.image ψ`. -/
private lemma image_nsmul_sub_nsmul_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Submodule ℤ G} {f : S →+ ℤ} {ψ : G → ℤ} (hψ : ∀ x (hx : x ∈ S), ψ x = f ⟨x, hx⟩)
    {A : Finset G} (hAS : ∀ a ∈ A, a ∈ S) (k : ℕ) :
    k • A.image ψ - k • A.image ψ = (k • A - k • A).image ψ := by
  have hS : ∀ {n x}, x ∈ n • A → x ∈ S := fun hx => mem_submodule_of_mem_nsmul hAS hx
  have hadd : ∀ {x y}, x ∈ S → y ∈ S → ψ (x + y) = ψ x + ψ y := fun hx hy => by
    rw [hψ _ (add_mem hx hy), hψ _ hx, hψ _ hy, ← map_add]; rfl
  have hsub : ∀ {x y}, x ∈ S → y ∈ S → ψ (x - y) = ψ x - ψ y := fun hx hy => by
    rw [hψ _ (sub_mem hx hy), hψ _ hx, hψ _ hy, ← map_sub]; rfl
  have hnsmul : ∀ n : ℕ, n • A.image ψ = (n • A).image ψ := fun n => by
    induction n with
    | zero =>
      ext z; simp only [zero_nsmul, Finset.mem_zero, Finset.mem_image, exists_eq_left,
        hψ 0 (zero_mem S)]
      exact ⟨fun h => (map_zero f).trans h.symm, fun h => h.symm.trans (map_zero f)⟩
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul, ih]; ext z; simp only [Finset.mem_add, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨a, ha, rfl⟩, h⟩ =>
          ⟨x + a, ⟨x, hx, a, ha, rfl⟩, (hadd (hS hx) (hAS a ha)).trans h⟩,
        fun ⟨_, ⟨x, hx, a, ha, rfl⟩, h⟩ =>
          ⟨ψ x, ⟨x, hx, rfl⟩, ψ a, ⟨a, ha, rfl⟩, (hadd (hS hx) (hAS a ha)).symm.trans h⟩⟩
  rw [hnsmul k]; ext z; simp only [Finset.mem_sub, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ =>
      ⟨x - y, ⟨x, hx, y, hy, rfl⟩, (hsub (hS hx) (hS hy)).trans h⟩,
    fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ =>
      ⟨ψ x, ⟨x, hx, rfl⟩, ψ y, ⟨y, hy, rfl⟩, (hsub (hS hx) (hS hy)).symm.trans h⟩⟩

/-- If `ψ : G → ℤ` agrees with `f : S →+ ℤ` on a subgroup `S` containing `A` and has trivial kernel
on `A - A`, `k • A - k • A`, and `(k • A - k • A) - (k • A - k • A)`, then `ψ` is a Freiman
`k`-isomorphism on `A` preserving `#(k • A - k • A)`. -/
private lemma isAddFreimanIso_int_of_addHom {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Submodule ℤ G} (f : S →+ ℤ) {ψ : G → ℤ} (hψ : ∀ x (hx : x ∈ S), ψ x = f ⟨x, hx⟩)
    {A : Finset G} (hAS : ∀ a ∈ A, a ∈ S) (k : ℕ)
    (hkerA : ∀ d ∈ A - A, ψ d = 0 → d = 0)
    (hkerK : ∀ d ∈ k • A - k • A, ψ d = 0 → d = 0)
    (hkerD : ∀ d ∈ (k • A - k • A) - (k • A - k • A), ψ d = 0 → d = 0) :
    IsAddFreimanIso k (A : Set G) (ψ '' (A : Set G)) ψ ∧
      (k • A.image ψ - k • A.image ψ).card = (k • A - k • A).card := by
  have hS : ∀ x ∈ k • A, x ∈ S := fun _ hx => mem_submodule_of_mem_nsmul hAS hx
  have hsub : ∀ x ∈ S, ∀ y ∈ S, ψ (x - y) = ψ x - ψ y := fun x hx y hy => by
    rw [hψ _ (sub_mem hx hy), hψ _ hx, hψ _ hy, ← map_sub]; rfl
  have hsum : ∀ (s : Multiset G), (∀ a ∈ s, a ∈ A) →
      ∃ hsS : s.sum ∈ S, (s.map ψ).sum = f ⟨s.sum, hsS⟩ := fun s hsA => by
    induction s using Multiset.induction_on with
    | empty => exact ⟨zero_mem S, (map_zero f).symm⟩
    | cons a s ih =>
      rcases ih (fun x hx => hsA x (Multiset.mem_cons_of_mem hx)) with ⟨hsS, hms⟩
      have haS := hAS a (hsA a (Multiset.mem_cons_self a s))
      refine ⟨by rw [Multiset.sum_cons]; exact add_mem haS hsS, ?_⟩
      rw [Multiset.map_cons, Multiset.sum_cons, hψ a haS, hms, ← map_add]
      exact congrArg f (Subtype.ext (Multiset.sum_cons a s).symm)
  refine ⟨⟨⟨Set.mapsTo_image ψ _, fun a ha b hb hab => sub_eq_zero.mp
      (hkerA _ (Finset.sub_mem_sub ha hb) (by rw [hsub _ (hAS _ ha) _ (hAS _ hb), hab, sub_self])),
      Set.surjOn_image ψ _⟩, fun s t hsA htA hs ht => ?_⟩, ?_⟩
  · rcases hsum s (fun a ha => hsA ha) with ⟨hsS, hms⟩
    rcases hsum t (fun a ha => htA ha) with ⟨htS, hmt⟩
    rw [hms, hmt]
    refine ⟨fun heq => sub_eq_zero.mp (hkerK _ ?_ ?_), fun heq => congrArg f (Subtype.ext heq)⟩
    · exact Finset.sub_mem_sub (Finset.multiset_sum_mem_nsmul hsA hs)
        (Finset.multiset_sum_mem_nsmul htA ht)
    · rw [hsub _ hsS _ htS, hψ _ hsS, hψ _ htS, heq, sub_self]
  · rw [image_nsmul_sub_nsmul_eq hψ hAS k]
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    rcases Finset.mem_sub.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Finset.mem_sub.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    exact sub_eq_zero.mp (hkerD _ (Finset.sub_mem_sub hx hy)
      (by rw [hsub _ (sub_mem (hS _ hx₁) (hS _ hx₂)) _ (sub_mem (hS _ hy₁) (hS _ hy₂)),
        hxy, sub_self]))

namespace Finset

/-- Every finite subset `A` of a torsion-free abelian group `G` admits a Freiman `k`-isomorphism
`ψ : G → ℤ` preserving the cardinality of `k • A - k • A`. -/
theorem exists_isAddFreimanIso_int {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    [DecidableEq G] (A : Finset G) (k : ℕ) :
    ∃ ψ : G → ℤ, IsAddFreimanIso k (A : Set G) (ψ '' (A : Set G)) ψ ∧
      (k • A.image ψ - k • A.image ψ).card = (k • A - k • A).card := by
  classical
  let S : Submodule ℤ G := Submodule.span ℤ (A : Set G)
  have : Module.Finite ℤ S := Module.Finite.span_of_finite ℤ A.finite_toSet
  have : HasUniqueDiv G := IsAddTorsionFree.hasUniqueDiv
  have : Module.IsTorsionFree ℤ S :=
    S.injective_subtype.moduleIsTorsionFree S.subtype fun _ _ => rfl
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := S)
  let e : S ≃ₗ[ℤ] (Fin r → ℤ) := b.equivFun
  let F : Finset G := ((k • A - k • A) - (k • A - k • A)) ∪ (k • A - k • A) ∪ (A - A)
  let coords : G → (Fin r → ℤ) := fun x => if hx : x ∈ S then e ⟨x, hx⟩ else 0
  obtain ⟨h, hh⟩ := exists_addMonoidHom_int_of_fin (F.image coords)
  let f : S →+ ℤ := h.comp e.toAddMonoidHom
  let ψ : G → ℤ := fun x => if hx : x ∈ S then f ⟨x, hx⟩ else 0
  have hψ : ∀ x (hx : x ∈ S), ψ x = f ⟨x, hx⟩ := fun x hx => by simp [ψ, hx]
  have hkerF : ∀ d ∈ F, d ∈ S → ψ d = 0 → d = 0 := fun d hd hdS hψd => by
    have hcoord0 : coords d = 0 := hh (coords d) (Finset.mem_image_of_mem coords hd)
      (by simpa [ψ, f, coords, hdS] using hψd)
    have he0 : e ⟨d, hdS⟩ = 0 := by simpa [coords, hdS] using hcoord0
    exact congrArg Subtype.val (e.injective (he0.trans e.map_zero.symm))
  have hAS : ∀ a ∈ A, a ∈ S := fun _ ha => Submodule.subset_span ha
  have hDS : ∀ d ∈ k • A - k • A, d ∈ S := fun _ hd => by
    rcases Finset.mem_sub.mp hd with ⟨_, hx, _, hy, rfl⟩
    exact sub_mem (mem_submodule_of_mem_nsmul hAS hx) (mem_submodule_of_mem_nsmul hAS hy)
  refine ⟨ψ, isAddFreimanIso_int_of_addHom f hψ hAS k ?_ ?_ ?_⟩
  · intro _ hd
    rcases Finset.mem_sub.mp hd with ⟨_, ha, _, hb, rfl⟩
    exact hkerF _ (Finset.mem_union_right _ hd) (sub_mem (hAS _ ha) (hAS _ hb))
  · exact fun d hd => hkerF d (Finset.mem_union_left _ (Finset.mem_union_right _ hd)) (hDS d hd)
  · intro _ hd
    rcases Finset.mem_sub.mp hd with ⟨_, hx, _, hy, rfl⟩
    exact hkerF _ (Finset.mem_union_left _ (Finset.mem_union_left _ hd))
      (sub_mem (hDS _ hx) (hDS _ hy))

end Finset

end TorsionFreeToInt

/-! ### Ruzsa modelling in `ℤ` and torsion-free abelian groups -/

section RuzsaZMod

/-- If `k ≥ 1` natural numbers all lie in the same bucket `(k * u) / P = j` (for `P > 0`), then
their sum lies in `[j * P, (j + 1) * P)`. -/
private lemma bucket_sum_bounds {P k j : ℕ} (hP : 0 < P) (hk : 1 ≤ k) {s : Multiset ℕ}
    (hs : Multiset.card s = k) (hbucket : ∀ u ∈ s, (k * u) / P = j) :
    j * P ≤ s.sum ∧ s.sum < (j + 1) * P := by
  have hlower : k * (j * P) ≤ k * s.sum := by
    calc k * (j * P) = (s.map (k * ·)).card • (j * P) := by simp [hs]
      _ ≤ (s.map (k * ·)).sum := Multiset.card_nsmul_le_sum fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
          rw [← hbucket u hu]; exact Nat.div_mul_le_self (k * u) P
      _ = k * s.sum := by rw [Multiset.sum_map_mul_left]; simp
  have hupper : k * (s.sum + 1) ≤ k * ((j + 1) * P) := by
    calc k * (s.sum + 1) = (s.map (fun u => k * u + 1)).sum := by
          rw [Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.map_const',
            Multiset.sum_replicate, smul_eq_mul, mul_one, hs]; simp [mul_add]
      _ ≤ (s.map (fun u => k * u + 1)).card • ((j + 1) * P) :=
          Multiset.sum_le_card_nsmul _ _ fun x hx => by
            rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
            have hlt : k * u < (j + 1) * P := calc
              k * u < P * ((k * u) / P + 1) := Nat.lt_mul_div_succ (k * u) hP
              _ = (j + 1) * P := by rw [hbucket u hu, mul_comm]
            omega
      _ = k * ((j + 1) * P) := by simp [hs]
  exact ⟨Nat.le_of_mul_le_mul_left hlower hk,
    Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_left hupper hk)⟩

/-- Averaging over nonzero dilations modulo a prime `P`: if `D` has at most `q - 1` integers not
vanishing modulo `P`, some nonzero `t : ZMod P` avoids mapping any `x ∈ D` onto a positive multiple
of `q` strictly less than `P`. -/
private lemma exists_good_dilation_zmod {P q : ℕ} [Fact P.Prime] (hq : 1 ≤ q) {D : Finset ℤ}
    (hDcard : D.card ≤ q - 1) (hDne : ∀ x ∈ D, (x : ZMod P) ≠ 0) :
    ∃ t : ZMod P, t ≠ 0 ∧
      ∀ x ∈ D, ∀ c : ℕ, 1 ≤ c → c * q < P → t * (x : ZMod P) ≠ ((c * q : ℕ) : ZMod P) := by
  have hP2 : 2 ≤ P := (Fact.out : P.Prime).two_le
  let K : ℕ := (P - 1) / q
  let B : Finset (ZMod P) := (Finset.Icc 1 K).image (fun c : ℕ => ((c * q : ℕ) : ZMod P))
  let U : Finset (ZMod P) := Finset.univ.erase 0
  let bad : ℤ → Finset (ZMod P) := fun x => U.filter (fun t => t * (x : ZMod P) ∈ B)
  have hBcard : B.card ≤ K := Finset.card_image_le.trans (by simp [Nat.card_Icc])
  have hbad_le : ∀ x ∈ D, (bad x).card ≤ K := fun x hx => by
    have hsub : bad x ⊆ B.image (fun b => b * (x : ZMod P)⁻¹) := fun t ht =>
      Finset.mem_image.mpr ⟨t * (x : ZMod P), (Finset.mem_filter.mp ht).right, by
        rw [mul_assoc, mul_inv_cancel₀ (hDne x hx), mul_one]⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hBcard)
  have hlt : (D.biUnion bad).card < U.card := by
    have hUcard : U.card = P - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    have hstrict : (q - 1) * K < P - 1 := by
      have hmul : q * K ≤ P - 1 := Nat.mul_div_le (P - 1) q
      rcases Nat.eq_zero_or_pos K with hK0 | hKpos
      · rw [hK0, mul_zero]; omega
      · cases q with
        | zero => omega
        | succ q' => simp only [Nat.succ_sub_one, Nat.succ_mul] at hmul ⊢; omega
    calc (D.biUnion bad).card ≤ ∑ x ∈ D, (bad x).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ D, K := Finset.sum_le_sum hbad_le
      _ = D.card * K := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (q - 1) * K := Nat.mul_le_mul_right K hDcard
      _ < U.card := hUcard ▸ hstrict
  obtain ⟨t, htU, htBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t, (Finset.mem_erase.mp htU).left, fun x hx c hc1 hcq heq => htBad ?_⟩
  refine Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨htU, heq ▸ ?_⟩⟩
  exact Finset.mem_image_of_mem _
    (Finset.mem_Icc.mpr ⟨hc1, (Nat.le_div_iff_mul_le hq).mpr (by omega)⟩)

/-- Every element of `k • A` in `ℤ` has absolute value at most `k * A.sup Int.natAbs`. -/
private lemma natAbs_le_of_mem_nsmul {A : Finset ℤ} {k : ℕ} {x : ℤ} (hx : x ∈ k • A) :
    x.natAbs ≤ k * A.sup (fun a => a.natAbs) := by
  induction k generalizing x with
  | zero => rw [zero_nsmul, Finset.mem_zero] at hx; simp [hx]
  | succ k ih =>
    rw [succ_nsmul, Finset.mem_add] at hx
    rcases hx with ⟨y, hy, a, ha, rfl⟩
    calc (y + a).natAbs ≤ y.natAbs + a.natAbs := Int.natAbs_add_le y a
      _ ≤ k * A.sup (fun b => b.natAbs) + A.sup (fun b => b.natAbs) :=
          Nat.add_le_add (ih hy) (Finset.le_sup (f := fun b => b.natAbs) ha)
      _ = (k + 1) * A.sup (fun b => b.natAbs) := by rw [Nat.succ_mul]

/-- The canonical representative in `{0, …, P - 1}` of `t * (a : ZMod P)`. -/
private def zmodRep {P : ℕ} (t : ZMod P) (a : ℤ) : ℕ :=
  (t * (a : ZMod P)).val

/-- The sum of residue representatives `zmodRep t a` over a multiset `s` reduces modulo `P` to
`t * s.sum`. -/
private lemma natCast_sum_map_zmodRep {P : ℕ} [NeZero P] (t : ZMod P) (s : Multiset ℤ) :
    ((s.map (zmodRep t)).sum : ZMod P) = t * (s.sum : ZMod P) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, zmodRep, Nat.cast_add, Int.cast_add,
      ZMod.natCast_zmod_val, ih, mul_add]

/-- Casting the sum of a mapped multiset into `ZMod q` commutes with summing. -/
private lemma sum_map_natCast_zmod (q : ℕ) (r : ℤ → ℕ) (s : Multiset ℤ) :
    (s.map (fun a : ℤ => (r a : ZMod q))).sum = ((s.map r).sum : ZMod q) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, ih]

/-- One-sided reverse implication for Ruzsa's modelling map in `ℤ`: when `T ≤ S` lie in the same
interval `[j * P, (j + 1) * P)` and agree modulo `q`, the underlying multiset sums agree. -/
private lemma sum_eq_of_map_mod_eq_le {P q k j : ℕ} [Fact P.Prime] {A : Finset ℤ} {t : ZMod P}
    (ht : t ≠ 0) (hDne : ∀ d ∈ (k • A - k • A).erase 0, (d : ZMod P) ≠ 0)
    (hgood : ∀ d ∈ (k • A - k • A).erase 0, ∀ c : ℕ, 1 ≤ c → c * q < P →
      t * (d : ZMod P) ≠ ((c * q : ℕ) : ZMod P))
    {s₁ s₂ : Multiset ℤ} (hs₁A : ∀ ⦃a⦄, a ∈ s₁ → a ∈ A) (hs₂A : ∀ ⦃a⦄, a ∈ s₂ → a ∈ A)
    (hs₁ : Multiset.card s₁ = k) (hs₂ : Multiset.card s₂ = k)
    (hS : j * P ≤ (s₁.map (zmodRep t)).sum ∧ (s₁.map (zmodRep t)).sum < (j + 1) * P)
    (hT : j * P ≤ (s₂.map (zmodRep t)).sum ∧ (s₂.map (zmodRep t)).sum < (j + 1) * P)
    (hmod : ((s₁.map (zmodRep t)).sum : ZMod q) = ((s₂.map (zmodRep t)).sum : ZMod q))
    (hle : (s₂.map (zmodRep t)).sum ≤ (s₁.map (zmodRep t)).sum) :
    s₁.sum = s₂.sum := by
  set S := (s₁.map (zmodRep t)).sum
  set T := (s₂.map (zmodRep t)).sum
  by_contra hne
  have hd : s₁.sum - s₂.sum ∈ (k • A - k • A).erase 0 :=
    Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne,
      Finset.sub_mem_sub (Finset.multiset_sum_mem_nsmul hs₁A hs₁)
        (Finset.multiset_sum_mem_nsmul hs₂A hs₂)⟩
  have hdiffP : ((S - T : ℕ) : ZMod P) = t * ((s₁.sum - s₂.sum : ℤ) : ZMod P) := by
    rw [Nat.cast_sub hle, natCast_sum_map_zmodRep, natCast_sum_map_zmodRep, Int.cast_sub, mul_sub]
  have hST : T < S := lt_of_le_of_ne hle fun hEq => by
    rw [hEq, Nat.sub_self, Nat.cast_zero] at hdiffP
    exact mul_ne_zero ht (hDne _ hd) hdiffP.symm
  rcases (ZMod.natCast_eq_zero_iff (S - T) q).mp (by rw [Nat.cast_sub hle, hmod, sub_self]) with
    ⟨c, hc⟩
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hc; omega
  have hS' : S < j * P + P := by simpa [add_one_mul] using hS.right
  have hcq : c * q < P := by rw [mul_comm, ← hc]; omega
  exact hgood _ hd c hc1 hcq (by rw [← hdiffP, hc, mul_comm])

/-- If `S` and `T` lie in `[j * P, (j + 1) * P)` and are congruent modulo `P`, then `S = T`. -/
private lemma eq_of_zmod_eq_of_mem_bucket {P j S T : ℕ}
    (hS : j * P ≤ S ∧ S < (j + 1) * P) (hT : j * P ≤ T ∧ T < (j + 1) * P)
    (hPeq : (S : ZMod P) = (T : ZMod P)) : S = T := by
  have haux : ∀ {a b : ℕ}, j * P ≤ a → a < (j + 1) * P → j * P ≤ b → b ≤ a →
      (a : ZMod P) = (b : ZMod P) → a = b := fun {a b} _ ha _ hba hab => by
    have ha' : a < j * P + P := by simpa [add_one_mul] using ha
    have h0 := Nat.eq_zero_of_dvd_of_lt
      ((ZMod.natCast_eq_zero_iff (a - b) P).mp (by rw [Nat.cast_sub hba, hab, sub_self])) (by omega)
    omega
  rcases le_total T S with hle | hle
  · exact haux hS.left hS.right hT.left hle hPeq
  · exact (haux hT.left hT.right hS.left hle hPeq.symm).symm

/-- On a single bucket `A' = {a ∈ A | (k * zmodRep t a) / P = j}` for a good dilation `t`, the map
`a ↦ (zmodRep t a : ZMod q)` is a Freiman `k`-isomorphism. -/
private lemma isAddFreimanIso_mod_of_good_dilation {P q k : ℕ} [Fact P.Prime] (hk : 1 ≤ k)
    {A : Finset ℤ} {t : ZMod P} (ht : t ≠ 0) (j : Fin k)
    (hDne : ∀ d ∈ (k • A - k • A).erase 0, (d : ZMod P) ≠ 0)
    (hgood : ∀ d ∈ (k • A - k • A).erase 0, ∀ c : ℕ, 1 ≤ c → c * q < P →
      t * (d : ZMod P) ≠ ((c * q : ℕ) : ZMod P)) :
    let φ : ℤ → ZMod q := fun a => (zmodRep t a : ZMod q)
    let A' : Finset ℤ := A.filter (fun a => (k * zmodRep t a) / P = j.val)
    IsAddFreimanIso k (A' : Set ℤ) (φ '' (A' : Set ℤ)) φ := by
  intro φ A'
  have hPpos : 0 < P := (Fact.out : P.Prime).pos
  have hmap : ∀ ⦃s₁ s₂ : Multiset ℤ⦄, (∀ ⦃a⦄, a ∈ s₁ → a ∈ (A' : Set ℤ)) →
      (∀ ⦃a⦄, a ∈ s₂ → a ∈ (A' : Set ℤ)) → Multiset.card s₁ = k → Multiset.card s₂ = k →
      ((s₁.map φ).sum = (s₂.map φ).sum ↔ s₁.sum = s₂.sum) := by
    intro s₁ s₂ hs₁A hs₂A hs₁ hs₂
    have hS := bucket_sum_bounds hPpos hk (j := j.val) (s := s₁.map (zmodRep t)) (by simp [hs₁])
      fun _ hu => by
        rcases Multiset.mem_map.mp hu with ⟨_, ha, rfl⟩
        exact (Finset.mem_filter.mp (hs₁A ha)).right
    have hT := bucket_sum_bounds hPpos hk (j := j.val) (s := s₂.map (zmodRep t)) (by simp [hs₂])
      fun _ hu => by
        rcases Multiset.mem_map.mp hu with ⟨_, ha, rfl⟩
        exact (Finset.mem_filter.mp (hs₂A ha)).right
    rw [sum_map_natCast_zmod, sum_map_natCast_zmod]
    refine ⟨fun hmod => ?_, fun hsum => ?_⟩
    · rcases le_total (s₂.map (zmodRep t)).sum (s₁.map (zmodRep t)).sum with hle | hle
      · exact sum_eq_of_map_mod_eq_le ht hDne hgood
          (fun _ ha => (Finset.mem_filter.mp (hs₁A ha)).left)
          (fun _ ha => (Finset.mem_filter.mp (hs₂A ha)).left) hs₁ hs₂ hS hT hmod hle
      · exact (sum_eq_of_map_mod_eq_le ht hDne hgood
          (fun _ ha => (Finset.mem_filter.mp (hs₂A ha)).left)
          (fun _ ha => (Finset.mem_filter.mp (hs₁A ha)).left) hs₂ hs₁ hT hS hmod.symm hle).symm
    · rw [eq_of_zmod_eq_of_mem_bucket hS hT
        (by rw [natCast_sum_map_zmodRep, natCast_sum_map_zmodRep, hsum])]
  refine ⟨⟨Set.mapsTo_image φ _, fun a ha b hb hab => ?_, Set.surjOn_image φ _⟩, hmap⟩
  have hrep : (Multiset.replicate k a).sum = (Multiset.replicate k b).sum :=
    (hmap (fun _ hx => by rw [(Multiset.mem_replicate.mp hx).right]; exact ha)
      (fun _ hx => by rw [(Multiset.mem_replicate.mp hx).right]; exact hb)
      (by simp) (by simp)).mp (by simp [hab])
  simp only [Multiset.sum_replicate, nsmul_eq_mul] at hrep
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega)) hrep

/-- Pigeonhole principle into `Fin k`: some fiber of `f : α → Fin k` on `A` has cardinality at
least `#A / k`. -/
private lemma exists_card_le_mul_filter {α : Type*} (A : Finset α) {k : ℕ} (hk : 1 ≤ k)
    (f : α → Fin k) : ∃ j : Fin k, A.card ≤ k * (A.filter (fun a => f a = j)).card := by
  classical
  have hsum : ∑ j : Fin k, (A.filter (fun a => f a = j)).card = A.card := by
    rw [← Finset.card_biUnion (fun _ _ _ _ hij =>
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => hij (h1.symm.trans h2))]
    congr 1; ext a; simp
  by_contra hall
  push Not at hall
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
    fun j _ => hall j
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

namespace Finset

/-- **Ruzsa's modelling lemma in `ℤ`**: for any finite subset `A ⊆ ℤ`, any `k ≥ 1`, and any
`q ≥ #(k • A - k • A)`, there exist `A' ⊆ A` with `#A ≤ k * #A'` and a map `φ : ℤ → ZMod q` that
is a Freiman `k`-isomorphism from `A'` onto `φ '' A'`. -/
theorem exists_isAddFreimanIso_zmod_int (A : Finset ℤ) {k : ℕ} (hk : 1 ≤ k) (q : ℕ)
    (hq : (k • A - k • A).card ≤ q) :
    ∃ A' ⊆ A, ∃ φ : ℤ → ZMod q, A.card ≤ k * A'.card ∧
      IsAddFreimanIso k (A' : Set ℤ) (φ '' (A' : Set ℤ)) φ := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, Finset.Subset.refl _, fun _ => 0, by simp, by simp⟩
  have h0 : (0 : ℤ) ∈ k • A - k • A := zero_mem_nsmul_sub_nsmul hA k
  have hq1 : 1 ≤ q := (Finset.one_le_card.mpr ⟨0, h0⟩).trans hq
  obtain ⟨P, hPge, hPprime⟩ :=
    Nat.exists_infinite_primes (max 2 (2 * k * A.sup (fun a => a.natAbs) + 1))
  have : Fact P.Prime := ⟨hPprime⟩
  have hDcard : ((k • A - k • A).erase 0).card ≤ q - 1 := by
    rw [Finset.card_erase_of_mem h0]; omega
  have hDne : ∀ d ∈ (k • A - k • A).erase 0, (d : ZMod P) ≠ 0 := fun _ hd hzero => by
    rcases Finset.mem_erase.mp hd with ⟨hd0, hdK⟩
    rcases Finset.mem_sub.mp hdK with ⟨x, hx, y, hy, rfl⟩
    have hlt : (x - y).natAbs < P := by
      have hx' := natAbs_le_of_mem_nsmul hx
      have hy' := natAbs_le_of_mem_nsmul hy
      have hsub := Int.natAbs_sub_le x y
      have hPgt : 2 * k * A.sup (fun a => a.natAbs) < P :=
        lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right 2 _).trans hPge)
      nlinarith
    exact hd0 (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) P).mp hzero)) hlt))
  obtain ⟨t, ht0, hgood⟩ := exists_good_dilation_zmod hq1 hDcard hDne
  let bucket : ℤ → Fin k := fun a => ⟨(k * zmodRep t a) / P,
    (Nat.div_lt_iff_lt_mul hPprime.pos).mpr (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hk)⟩
  obtain ⟨j, hj⟩ := exists_card_le_mul_filter A hk bucket
  have hfilt : A.filter (fun a => bucket a = j) =
      A.filter (fun a => (k * zmodRep t a) / P = j.val) := by ext a; simp [bucket, Fin.ext_iff]
  rw [hfilt] at hj
  exact ⟨_, Finset.filter_subset _ _, fun a => (zmodRep t a : ZMod q), hj,
    isAddFreimanIso_mod_of_good_dilation hk ht0 j hDne hgood⟩

/-- **Ruzsa's modelling lemma in torsion-free abelian groups** (Ruzsa 2009, Theorem 3.5): for any
finite subset `A` of a torsion-free abelian group `G`, any `k ≥ 1`, and any `q ≥ #(k • A - k • A)`,
there exist `A' ⊆ A` with `#A ≤ k * #A'` and a map `φ : G → ZMod q` that is a Freiman
`k`-isomorphism from `A'` onto `φ '' A'`. -/
theorem exists_isAddFreimanIso_zmod {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    [DecidableEq G] (A : Finset G) {k : ℕ} (hk : 1 ≤ k) (q : ℕ)
    (hq : (k • A - k • A).card ≤ q) :
    ∃ A' ⊆ A, ∃ φ : G → ZMod q, A.card ≤ k * A'.card ∧
      IsAddFreimanIso k (A' : Set G) (φ '' (A' : Set G)) φ := by
  obtain ⟨ψ, hψiso, hψcard⟩ := exists_isAddFreimanIso_int A k
  obtain ⟨B', hB'sub, φ₀, hB'card, hφ₀iso⟩ :=
    exists_isAddFreimanIso_zmod_int (A.image ψ) hk q (by rwa [hψcard])
  let A' : Finset G := A.filter (fun a => ψ a ∈ B')
  have hA'sub : A' ⊆ A := Finset.filter_subset _ _
  have himgA' : A'.image ψ = B' := by
    ext y
    simp only [Finset.mem_image, A', Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, hy⟩, ha⟩ => ha ▸ hy, fun hy => by
      rcases Finset.mem_image.mp (hB'sub hy) with ⟨a, ha, rfl⟩; exact ⟨a, ⟨ha, hy⟩, rfl⟩⟩
  have hA'card : A'.card = B'.card := by
    rw [← himgA']; exact (Finset.card_image_of_injOn (hψiso.bijOn.injOn.mono
      (Finset.coe_subset.mpr hA'sub))).symm
  have hψA' : IsAddFreimanIso k (A' : Set G) (B' : Set ℤ) ψ := by
    refine hψiso.subset (Finset.coe_subset.mpr hA'sub) ?_
    rw [← himgA', Finset.coe_image]
    exact ⟨Set.mapsTo_image ψ _, hψiso.bijOn.injOn.mono (Finset.coe_subset.mpr hA'sub),
      Set.surjOn_image ψ _⟩
  refine ⟨A', hA'sub, φ₀ ∘ ψ, ?_, ?_⟩
  · rw [← Finset.card_image_of_injOn hψiso.bijOn.injOn, hA'card]; exact hB'card
  · have hcomp := hφ₀iso.comp hψA'
    rwa [Set.image_comp, ← Finset.coe_image, himgA']

end Finset

end RuzsaZMod

/-! ### Ruzsa modelling in vector spaces over `𝔽_p` -/

section RuzsaZModP

/-- If a finite `ZMod p`-vector space `V` has cardinality strictly greater than
`1 + (p - 1) * #(D.erase 0)`, then some nonzero vector `v : V` spans a line meeting `D` only at
`0`. -/
private lemma exists_line_disjoint_of_card_gt {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] [DecidableEq V] {D : Finset V}
    (hcard : 1 + (p - 1) * (D.erase 0).card < Fintype.card V) :
    ∃ v : V, v ≠ 0 ∧ ∀ d ∈ D, d ∈ Submodule.span (ZMod p) {v} → d = 0 := by
  let S : Finset (ZMod p) := Finset.univ.erase 0
  let U : Finset V := insert 0 (S.biUnion fun c => (D.erase 0).image (fun d => c • d))
  have hScard : S.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hUle : U.card ≤ 1 + (p - 1) * (D.erase 0).card := by
    have hbi : (S.biUnion fun c => (D.erase 0).image (fun d => c • d)).card ≤
        (p - 1) * (D.erase 0).card :=
      Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans <|
        by rw [Finset.sum_const, hScard, smul_eq_mul]
    calc U.card ≤ (S.biUnion fun c => (D.erase 0).image (fun d => c • d)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ 1 + (p - 1) * (D.erase 0).card := by omega
  have hUlt : U.card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]; exact lt_of_le_of_lt hUle hcard
  obtain ⟨v, _, hvU⟩ := Finset.exists_mem_notMem_of_card_lt_card hUlt
  refine ⟨v, fun h0 => hvU (h0 ▸ Finset.mem_insert_self 0 _), fun d hd hspan => ?_⟩
  rcases Submodule.mem_span_singleton.mp hspan with ⟨c, hcv⟩
  by_contra hd0
  have hc0 : c ≠ 0 := fun hc => by rw [hc, zero_smul] at hcv; exact hd0 hcv.symm
  exact hvU (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c⁻¹,
    Finset.mem_erase.mpr ⟨inv_ne_zero hc0, Finset.mem_univ _⟩,
    Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr ⟨hd0, hd⟩, by rw [← hcv, inv_smul_smul₀ hc0]⟩⟩))

/-- Iterative quotienting by lines in a finite `ZMod p`-vector space `V` in `Type`: given a finite
set `D : Finset V`, there is a linear map `φ : V →ₗ[ZMod p] W` into a finite `ZMod p`-vector space
`W` of cardinality at most `1 + (p - 1) * #(D.erase 0)` whose kernel meets `D` trivially. -/
private lemma exists_linearMap_ker_disjoint_of_fintype {p : ℕ} [Fact p.Prime] :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
      (D : Finset V), Fintype.card V = n →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (ZMod p) W) (_ : Fintype W)
        (φ : V →ₗ[ZMod p] W),
        Fintype.card W ≤ 1 + (p - 1) * (D.erase 0).card ∧ ∀ d ∈ D, φ d = 0 → d = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ _ D hVn
    by_cases hle : Fintype.card V ≤ 1 + (p - 1) * (D.erase 0).card
    · exact ⟨V, inferInstance, inferInstance, inferInstance, LinearMap.id, hle, fun _ _ h => h⟩
    push Not at hle
    obtain ⟨v, hv0, hline⟩ := exists_line_disjoint_of_card_gt hle
    classical
    let L : Submodule (ZMod p) V := Submodule.span (ZMod p) {v}
    have hcard_prod : Fintype.card V = Fintype.card L * Fintype.card (V ⧸ L) := by
      simpa [Nat.card_eq_fintype_card] using Submodule.card_eq_card_quotient_mul_card L
    have hL2 : 2 ≤ Fintype.card L := Fintype.one_lt_card_iff.mpr
      ⟨⟨0, zero_mem L⟩, ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩,
        fun h => hv0 (congrArg Subtype.val h).symm⟩
    have hQlt : Fintype.card (V ⧸ L) < n := by
      have : 0 < Fintype.card (V ⧸ L) := Fintype.card_pos; nlinarith
    obtain ⟨W, _, _, _, ψ, hWcard, hψker⟩ := ih _ hQlt (V ⧸ L) (D.image L.mkQ) rfl
    refine ⟨W, inferInstance, inferInstance, inferInstance, ψ.comp L.mkQ,
      hWcard.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (card_image_erase_zero_le L.mkQ D)) 1), fun d hd h0 => ?_⟩
    exact hline d hd ((Submodule.Quotient.mk_eq_zero L).mp
      (hψker (L.mkQ d) (Finset.mem_image_of_mem L.mkQ hd) h0))

namespace Finset

/-- **Ruzsa's modelling lemma in vector spaces over `𝔽_p` (coordinate-space form)**: for a prime
`p`, any finite subset `A` of a `ZMod p`-vector space `G`, and any `s ≥ 1`, there exist `m : ℕ`
with `p ^ m ≤ 1 + (p - 1) * #((s • A - s • A).erase 0)` and a `ZMod p`-linear map
`φ : G →ₗ[ZMod p] (Fin m → ZMod p)` that is a Freiman `s`-isomorphism from `A` onto `φ '' A`. -/
theorem exists_linearMap_isAddFreimanIso_fin {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod p) G] [DecidableEq G] (A : Finset G) {s : ℕ} (hs : 1 ≤ s) :
    ∃ (m : ℕ) (φ : G →ₗ[ZMod p] (Fin m → ZMod p)),
      p ^ m ≤ 1 + (p - 1) * ((s • A - s • A).erase 0).card ∧
      IsAddFreimanIso s (A : Set G) (φ '' (A : Set G)) φ := by
  classical
  let V : Submodule (ZMod p) G := Submodule.span (ZMod p) (A : Set G)
  obtain ⟨U, hVU⟩ := Submodule.exists_isCompl V
  have : Module.Finite (ZMod p) V := Module.Finite.span_of_finite (ZMod p) A.finite_toSet
  let bV := Module.finBasis (ZMod p) V
  let π : G →ₗ[ZMod p] (Fin (Module.finrank (ZMod p) V) → ZMod p) :=
    bV.equivFun.toLinearMap.comp (V.projectionOnto U hVU)
  have hπinj : ∀ x ∈ V, π x = 0 → x = 0 := fun x hx h0 => by
    have hb0 : bV.equivFun ⟨x, hx⟩ = 0 := by
      simpa [π, V.projectionOnto_apply_of_mem_left hVU hx] using h0
    exact congrArg Subtype.val (bV.equivFun.injective (hb0.trans bV.equivFun.map_zero.symm))
  obtain ⟨W, _, _, _, ψ, hWcard, hψker⟩ :=
    exists_linearMap_ker_disjoint_of_fintype (p := p) _ _ ((s • A - s • A).image π) rfl
  let bW := Module.finBasis (ZMod p) W
  let m : ℕ := Module.finrank (ZMod p) W
  let φ : G →ₗ[ZMod p] (Fin m → ZMod p) := bW.equivFun.toLinearMap.comp (ψ.comp π)
  have hpm : p ^ m = Fintype.card W := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := W), ZMod.card]
  refine ⟨m, φ, ?_, (AddMonoidHomClass.isAddFreimanIso_iff φ hs).mpr fun d hd hφd => ?_⟩
  · rw [hpm]
    exact hWcard.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (card_image_erase_zero_le π (s • A - s • A))) 1)
  · have hψ0 : ψ (π d) = 0 := bW.equivFun.injective (hφd.trans bW.equivFun.map_zero.symm)
    have hπ0 : π d = 0 := hψker (π d) (Finset.mem_image_of_mem π hd) hψ0
    rcases Finset.mem_sub.mp hd with ⟨_, hx, _, hy, rfl⟩
    have hAV : ∀ a ∈ A, a ∈ V := fun _ ha => Submodule.subset_span ha
    exact hπinj _ (sub_mem (mem_submodule_of_mem_nsmul hAV hx)
      (mem_submodule_of_mem_nsmul hAV hy)) hπ0

/-- **Ruzsa's modelling lemma in vector spaces over `𝔽_p`** (Green–Ruzsa 2007, Proposition 6.1):
for a prime `p`, a nonempty finite subset `A` of a `ZMod p`-vector space `G`, and `s ≥ 1`, there
exist a finite `ZMod p`-vector space `G'` (in any universe `u`) with
`Fintype.card G' ≤ p * #(s • A - s • A)` and a `ZMod p`-linear map `φ : G →ₗ[ZMod p] G'` that is a
Freiman `s`-isomorphism from `A` onto `φ '' A`. -/
theorem exists_linearMap_isAddFreimanIso.{u} {p : ℕ} [Fact p.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod p) G] [DecidableEq G] (A : Finset G) (hA : A.Nonempty) (s : ℕ) (hs : 1 ≤ s) :
    ∃ (G' : Type u) (_ : AddCommGroup G') (_ : Module (ZMod p) G') (_ : Fintype G')
      (φ : G →ₗ[ZMod p] G'), Fintype.card G' ≤ p * (s • A - s • A).card ∧
      IsAddFreimanIso s (A : Set G) (φ '' (A : Set G)) φ := by
  obtain ⟨m, φ₀, hpm, hiso⟩ := exists_linearMap_isAddFreimanIso_fin (p := p) A hs
  let e : ULift.{u} (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p) := ULift.moduleEquiv
  let φ : G →ₗ[ZMod p] ULift.{u} (Fin m → ZMod p) := e.symm.toLinearMap.comp φ₀
  have hbound : Fintype.card (ULift.{u} (Fin m → ZMod p)) ≤ p * (s • A - s • A).card := by
    rw [Fintype.card_ulift, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have herase := Finset.card_erase_add_one (zero_mem_nsmul_sub_nsmul hA s)
    calc p ^ m ≤ 1 + (p - 1) * ((s • A - s • A).erase 0).card := hpm
      _ ≤ p + p * ((s • A - s • A).erase 0).card :=
          Nat.add_le_add (Fact.out : p.Prime).one_le (Nat.mul_le_mul_right _ (Nat.sub_le p 1))
      _ = p * (s • A - s • A).card := by rw [← herase, Nat.mul_add, mul_one, add_comm]
  refine ⟨ULift.{u} (Fin m → ZMod p), inferInstance, inferInstance, inferInstance, φ, hbound, ?_⟩
  have heiso : IsAddFreimanIso s (φ₀ '' (A : Set G)) (e.symm '' (φ₀ '' (A : Set G))) e.symm :=
    AddEquivClass.isAddFreimanIso e.symm.toAddEquiv
      ⟨Set.mapsTo_image _ _, e.symm.injective.injOn, Set.surjOn_image _ _⟩
  have hcomp := heiso.comp hiso
  rwa [← Set.image_comp] at hcomp

end Finset

end RuzsaZModP

/-! ### Concrete checks and sharpness examples -/

section Examples

namespace Finset

/-- The difference set `2 • A - 2 • A` of `A = {0, 1, …, n - 1} ⊆ ℤ` is the symmetric interval
`[-(2 * (n - 1)), 2 * (n - 1)]` (empty when `n = 0`). -/
lemma two_nsmul_sub_two_nsmul_Ico_int (n : ℕ) :
    let A : Finset ℤ := Finset.Ico 0 (n : ℤ)
    2 • A - 2 • A = Finset.Icc (-(2 * ((n : ℤ) - 1))) (2 * ((n : ℤ) - 1)) := by
  intro A
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [A]
  have h2A : 2 • A = Finset.Icc (0 : ℤ) (2 * ((n : ℤ) - 1)) := by
    rw [two_nsmul]; ext x; simp only [Finset.mem_add, A, Finset.mem_Ico, Finset.mem_Icc]
    exact ⟨fun ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, _⟩ => by omega, fun ⟨_, _⟩ =>
      ⟨min x ((n : ℤ) - 1), ⟨by omega, by omega⟩,
        x - min x ((n : ℤ) - 1), ⟨by omega, by omega⟩, by omega⟩⟩
  rw [h2A]; ext x; simp only [Finset.mem_sub, Finset.mem_Icc]
  refine ⟨fun ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, _⟩ => by omega, fun ⟨_, _⟩ => ?_⟩
  by_cases hx : 0 ≤ x
  · exact ⟨x, ⟨hx, by omega⟩, 0, ⟨le_refl 0, by omega⟩, sub_zero x⟩
  · exact ⟨0, ⟨le_refl 0, by omega⟩, -x, ⟨by omega, by omega⟩, by omega⟩

/-- Concrete check for `A = {0, 1, …, n - 1} ⊆ ℤ`: `#(2 • A - 2 • A) = 4 * n - 3`, and reduction
modulo `q` is a Freiman `2`-isomorphism on all of `A` for every `q ≥ 4 * n - 3`. -/
theorem isAddFreimanIso_two_intCast_Ico {n q : ℕ} (hq : 4 * n - 3 ≤ q) :
    let A : Finset ℤ := Finset.Ico 0 (n : ℤ)
    (2 • A - 2 • A).card = 4 * n - 3 ∧
      IsAddFreimanIso 2 (A : Set ℤ)
        ((Int.castAddHom (ZMod q)) '' (A : Set ℤ)) (Int.castAddHom (ZMod q)) := by
  intro A
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [A]
  have heq := two_nsmul_sub_two_nsmul_Ico_int n
  have hcard : (2 • A - 2 • A).card = 4 * n - 3 := by rw [heq, Int.card_Icc]; omega
  refine ⟨hcard, (AddMonoidHomClass.isAddFreimanIso_iff _ (by omega)).mpr fun d hd h0 => ?_⟩
  rw [heq, Finset.mem_Icc] at hd
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt
    (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd d q).mp h0)) (by omega))

end Finset

/-- Concrete check: for a subspace `V` of `Fin n → ZMod p`, the linear projection onto `V` is a
Freiman `s`-isomorphism with `Fintype.card V ≤ p * #(s • A - s • A)`. -/
example {p n s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) (V : Submodule (ZMod p) (Fin n → ZMod p))
    [DecidablePred (· ∈ V)] :
    let A : Finset (Fin n → ZMod p) := Finset.univ.filter (· ∈ V)
    ∃ (φ : (Fin n → ZMod p) →ₗ[ZMod p] V),
      Fintype.card V ≤ p * (s • A - s • A).card ∧
      IsAddFreimanIso s (A : Set (Fin n → ZMod p)) (φ '' (A : Set (Fin n → ZMod p))) φ := by
  intro A
  obtain ⟨U, hVU⟩ := Submodule.exists_isCompl V
  let φ : (Fin n → ZMod p) →ₗ[ZMod p] V := V.projectionOnto U hVU
  have hsub : A ⊆ s • A - s • A := fun _ hx => by
    simpa using Finset.sub_mem_nsmul_sub_nsmul hs hx
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_mem V⟩)
  have hcard : Fintype.card V ≤ p * (s • A - s • A).card := by
    have hAcard : Fintype.card V = A.card := by simpa [A] using Fintype.card_subtype (· ∈ V)
    calc Fintype.card V = 1 * A.card := by rw [one_mul, hAcard]
      _ ≤ p * (s • A - s • A).card :=
          Nat.mul_le_mul (Fact.out : p.Prime).one_le (Finset.card_le_card hsub)
  refine ⟨φ, hcard, (AddMonoidHomClass.isAddFreimanIso_iff φ hs).mpr fun d hd hφd => ?_⟩
  rcases Finset.mem_sub.mp hd with ⟨_, hx, _, hy, rfl⟩
  have hAV : ∀ a ∈ A, a ∈ V := fun _ ha => (Finset.mem_filter.mp ha).right
  have hdV := sub_mem (mem_submodule_of_mem_nsmul hAV hx) (mem_submodule_of_mem_nsmul hAV hy)
  exact congrArg Subtype.val ((V.projectionOnto_apply_of_mem_left hVU hdV).symm.trans hφd)

/-- Sharpness of `[IsAddTorsionFree G]` in `exists_isAddFreimanIso_zmod`: on `ZMod 2 × ZMod 2`,
the 3-element set `A = {(0, 0), (1, 0), (0, 1)}` satisfies `#(2 • A - 2 • A) ≤ 5`, yet no subset
`A' ⊆ A` with `#A ≤ 2 * #A'` admits a Freiman `2`-isomorphism into `ZMod 5`. -/
example :
    let A : Finset (ZMod 2 × ZMod 2) := {(0, 0), (1, 0), (0, 1)}
    (2 • A - 2 • A).card ≤ 5 ∧
      ¬ ∃ A' ⊆ A, ∃ φ : ZMod 2 × ZMod 2 → ZMod 5, A.card ≤ 2 * A'.card ∧
        IsAddFreimanIso 2 (A' : Set (ZMod 2 × ZMod 2)) (φ '' (A' : Set (ZMod 2 × ZMod 2))) φ := by
  intro A
  refine ⟨(Finset.card_le_univ _).trans (by decide), ?_⟩
  rintro ⟨A', _, φ, hcard, hiso⟩
  have hA : A.card = 3 := by decide
  rcases Finset.one_lt_card.mp (by omega : 1 < A'.card) with ⟨a, ha, b, hb, hab⟩
  have hadd : ∀ x y : ZMod 2 × ZMod 2, x + x = y + y := by decide
  have hφ : φ a + φ a = φ b + φ b := (hiso.add_eq_add ha ha hb hb).mpr (hadd a b)
  have h2ne : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact hab (hiso.bijOn.injOn ha hb (mul_left_cancel₀ h2ne (by simpa [two_mul] using hφ)))

/-- Sharpness of `1 ≤ k` in `exists_isAddFreimanIso_zmod`: at `k = 0`, `A = {0} ⊆ ℤ` satisfies
`#(0 • A - 0 • A) ≤ 1`, yet `1 = #A ≤ 0 * #A'` is impossible. -/
example :
    let A : Finset ℤ := {0}
    (0 • A - 0 • A).card ≤ 1 ∧
      ¬ ∃ A' ⊆ A, ∃ φ : ℤ → ZMod 1, A.card ≤ 0 * A'.card ∧
        IsAddFreimanIso 0 (A' : Set ℤ) (φ '' (A' : Set ℤ)) φ := by
  intro A
  refine ⟨by simp [A], fun ⟨_, _, _, hcard, _⟩ => by simp [A] at hcard⟩

/-- Sharpness of `(k • A - k • A).card ≤ q` in `exists_isAddFreimanIso_zmod`: for
`A = {0, 1, 2} ⊆ ℤ` and `k = 2`, taking `q = 2` fails because any `A' ⊆ A` with `3 ≤ 2 * #A'` has
distinct elements `a ≠ b`, whose images in `ZMod 2` satisfy `φ a + φ a = φ b + φ b`. -/
example :
    let A : Finset ℤ := {0, 1, 2}
    ¬ ∃ A' ⊆ A, ∃ φ : ℤ → ZMod 2, A.card ≤ 2 * A'.card ∧
      IsAddFreimanIso 2 (A' : Set ℤ) (φ '' (A' : Set ℤ)) φ := by
  intro A
  rintro ⟨A', _, φ, hcard, hiso⟩
  have hA : A.card = 3 := by decide
  rcases Finset.one_lt_card.mp (by omega : 1 < A'.card) with ⟨a, ha, b, hb, hab⟩
  have hz : ∀ x : ZMod 2, x + x = 0 := by decide
  have hadd : a + a = b + b := (hiso.add_eq_add ha ha hb hb).mp (by rw [hz, hz])
  omega

/-- Sharpness of `A.Nonempty` in `exists_linearMap_isAddFreimanIso`: for `A = ∅`,
`#(1 • A - 1 • A) = 0`, so `Fintype.card G' ≤ 2 * 0` cannot hold for any additive group `G'`. -/
example :
    ¬ ∃ (G' : Type) (_ : AddCommGroup G') (_ : Module (ZMod 2) G') (_ : Fintype G')
      (φ : ZMod 2 →ₗ[ZMod 2] G'),
      Fintype.card G' ≤ 2 * ((1 • (∅ : Finset (ZMod 2)) - 1 • (∅ : Finset (ZMod 2))).card) ∧
      IsAddFreimanIso 1 ((∅ : Finset (ZMod 2)) : Set (ZMod 2))
        (φ '' ((∅ : Finset (ZMod 2)) : Set (ZMod 2))) φ := by
  rintro ⟨_, _, _, _, _, hcard, _⟩
  simp at hcard

/-- Sharpness of `1 ≤ s` in `exists_linearMap_isAddFreimanIso`: at `s = 0`, for
`A = Finset.univ ⊆ (Fin 2 → ZMod 2)` (`#A = 4`), `#(0 • A - 0 • A) = 1`, so `Fintype.card G' ≤ 2`
prevents any map `φ` from being injective on `A`. -/
example :
    let A : Finset (Fin 2 → ZMod 2) := Finset.univ
    ¬ ∃ (G' : Type) (_ : AddCommGroup G') (_ : Module (ZMod 2) G') (_ : Fintype G')
      (φ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] G'),
      Fintype.card G' ≤ 2 * (0 • A - 0 • A).card ∧
      IsAddFreimanIso 0 (A : Set (Fin 2 → ZMod 2))
        (φ '' (A : Set (Fin 2 → ZMod 2))) φ := by
  intro A
  rintro ⟨G', _, _, _, φ, hcard, hiso⟩
  have h0 : (0 • A - 0 • A).card = 1 := by simp
  rw [h0, mul_one] at hcard
  have hle := Fintype.card_le_of_injective φ fun _ _ hxy =>
    hiso.bijOn.injOn (Finset.mem_univ _) (Finset.mem_univ _) hxy
  have h4 : Fintype.card (Fin 2 → ZMod 2) = 4 := by decide
  omega

end Examples
