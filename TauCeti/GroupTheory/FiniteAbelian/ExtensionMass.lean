/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.Group.Hom.SurjectionCount
public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import TauCeti.GroupTheory.Index.Exact

/-!
# The mass of the extensions of two finite abelian `p`-groups

Let `G` and `K` be finite abelian groups. The short exact sequences `0 → K → B → G → 0`, with the
isomorphisms of sequences that are the identity on `K` and on `G`, form a groupoid: its
isomorphism classes are the elements of `Ext(G, K)` and every automorphism group is
`Hom(G, K)`, so its cardinality is `|Ext(G, K)| / |Hom(G, K)| = 1`. Sorting the sequences by the
isomorphism class of their middle term `B`, a sequence is a pair `(ι, f)`, and two pairs on the
same `B` are isomorphic exactly when an automorphism of `B` carries one to the other, so

`∑_{[B]} #{(ι, f) : 0 → K → B → G → 0 exact} / |Aut B| = 1`.

When `|G| |K| = p ^ n`, the middle terms are the finite abelian `p`-groups of order `p ^ n`,
represented by the groups `A_μ = TauCeti.FinAbPGroupClass.toGroup p ⟨n, μ⟩` for the partitions
`μ` of `n`, and the identity becomes a finite sum. Grouping the surjections onto `G` by the class
of their kernel, it gives the surjection-weighted class count behind the moments of the
Cohen–Lenstra distribution.

## Main results

* `TauCeti.FinAbPGroupClass.sum_natCard_exact_div_natCard_addEquiv`: the extension mass
  `∑_μ #{(ι, f) : 0 → K → A_μ → G → 0 exact} / |Aut A_μ| = 1`.
* `TauCeti.FinAbPGroupClass.sum_natCard_surjective_ker_div_natCard_addEquiv`:
  `∑_μ #{f : A_μ ↠ G | ker f ≃ K} / |Aut A_μ| = 1 / |Aut K|`.
* `TauCeti.FinAbPGroupClass.sum_surjCard_div_natCard_addEquiv`: for `|G| = p ^ g`,
  `∑_{|B| = p ^ (g + m)} |Sur(B, G)| / |Aut B| = ∑_{|K| = p ^ m} 1 / |Aut K|`.

## Proof

We avoid computing `Ext` by fixing a presentation `0 → F → F → G → 0` of `G` by the maps `D` and
`π`, with `F = ℤ ^ r`. Given an exact sequence `(ι, f)` and a lift `φ : F →+ B` of `π` through `f`,
the map `(x, k) ↦ φ x + ι k` is a surjection `F × K →+ B` whose kernel is the graph
`{(D y, ψ y)}` of a homomorphism `ψ : F →+ K`. Conversely a surjection `Φ : F × K →+ B` with such
a graph as kernel restricts to an exact sequence, and `Φ` is recovered from the sequence and the
lift `Φ ∘ inl`. The lifts of `π` form a torsor under `Hom(F, K)`, and the graphs are in bijection
with `Hom(F, K)`. Counting the surjections by their kernels
(`TauCeti.natCard_surjective_ker_eq_mul`) therefore gives
`∑_μ #{(ι, f)} |Hom(F, K)| / |Aut A_μ| = #{graphs} = |Hom(F, K)|`, and `Hom(F, K) ≃ K ^ r` is
finite and nonempty.

## References

* M. M. Wood, *Random integral matrices and the Cohen–Lenstra heuristics*, Amer. J. Math. 141
  (2019); arXiv:1504.04391, proof of Lemma 3.2, where the extension groupoid is used to compute
  the moments of the Cohen–Lenstra distribution.
-/

public section

open Function

namespace TauCeti

section Presentation

variable {F G K B : Type*} [AddCommGroup F] [AddCommGroup G] [AddCommGroup K] [AddCommGroup B]

/-- The homomorphism `ι⁻¹ ∘ g`, for `g` with values in the range of an injective `ι`. -/
private noncomputable def preimageHom (ι : K →+ B) (hι : Injective ι) (g : F →+ B)
    (hg : ∀ x, g x ∈ ι.range) : F →+ K :=
  (AddMonoidHom.ofInjective hι).symm.toAddMonoidHom.comp (g.codRestrict ι.range hg)

private theorem apply_preimageHom (ι : K →+ B) (hι : Injective ι) (g : F →+ B)
    (hg : ∀ x, g x ∈ ι.range) (x : F) : ι (preimageHom ι hι g hg x) = g x := by
  have h := AddMonoidHom.ofInjective_apply hι
    (x := (AddMonoidHom.ofInjective hι).symm (g.codRestrict ι.range hg x))
  rw [AddEquiv.apply_symm_apply] at h
  exact h.symm

/-- The subgroups of `F × K` that are graphs `{(D x, ψ x)}` over the image of `D`. -/
private def graphFamily (D : F →+ F) : Set (AddSubgroup (F × K)) :=
  Set.range fun ψ : F →+ K ↦ (D.prod ψ).range

variable {π : F →+ G} {D : F →+ F}

/-- A homomorphism `φ : F →+ B` lifting `π` through the end `f` of a short exact sequence
`0 → K → B → G → 0`, together with the inclusion `ι : K →+ B`, defines a surjection
`F × K →+ B` whose kernel is a graph over the image of `D`. -/
private theorem coprod_mem_graphFamily (hπ : Surjective π) (hDπ : Exact D π)
    {ι : K →+ B} {f : B →+ G} (hι : Injective ι) (hιf : Exact ι f) {φ : F →+ B}
    (hφ : f.comp φ = π) :
    Surjective (φ.coprod ι) ∧ (φ.coprod ι).ker ∈ graphFamily (K := K) D := by
  have hφx (x : F) : f (φ x) = π x := DFunLike.congr_fun hφ x
  refine ⟨fun b ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hπ (f b)
    obtain ⟨k, hk⟩ := (hιf (b - φ x)).1 (by rw [map_sub, hφx, hx, sub_self])
    exact ⟨(x, k), by simp [hk]⟩
  · have hg (y : F) : φ (D y) ∈ ι.range := by
      obtain ⟨k, hk⟩ := (hιf (φ (D y))).1 (by rw [hφx]; exact hDπ.apply_apply_eq_zero y)
      exact ⟨k, hk⟩
    refine ⟨-preimageHom ι hι (φ.comp D) hg, ?_⟩
    ext ⟨x, k⟩
    simp only [AddMonoidHom.mem_range, AddMonoidHom.prod_apply, neg_apply,
      Prod.mk.injEq, AddMonoidHom.mem_ker, AddMonoidHom.coprod_apply]
    constructor
    · rintro ⟨y, rfl, rfl⟩
      rw [map_neg, apply_preimageHom, AddMonoidHom.comp_apply, add_neg_cancel]
    · intro h
      have hx : π x = 0 := by
        have := congrArg f h
        rwa [map_add, map_zero, hιf.apply_apply_eq_zero, add_zero, hφx] at this
      obtain ⟨y, rfl⟩ := (hDπ x).1 hx
      refine ⟨y, rfl, hι ?_⟩
      rw [map_neg, apply_preimageHom, AddMonoidHom.comp_apply]
      exact neg_eq_of_add_eq_zero_right h

/-- A surjection `Φ : F × K →+ B` whose kernel is a graph over the image of `D` restricts to an
injection `ι : K →+ B`, and induces a surjection `f : B →+ G` with `f ∘ Φ = π ∘ fst`, which
make `0 → K → B → G → 0` exact. -/
private theorem exists_exact_of_mem_graphFamily (hπ : Surjective π) (hD : Injective D)
    (hDπ : Exact D π) {Φ : F × K →+ B} (hΦ : Surjective Φ)
    (hker : Φ.ker ∈ graphFamily (K := K) D) :
    ∃ f : B →+ G, f.comp Φ = π.comp (AddMonoidHom.fst F K) ∧
      Injective (Φ.comp (AddMonoidHom.inr F K)) ∧ Surjective f ∧
      Exact (Φ.comp (AddMonoidHom.inr F K)) f := by
  obtain ⟨ψ, hψ⟩ := hker
  have hmem (y : F) : Φ (D y, ψ y) = 0 := by
    rw [← AddMonoidHom.mem_ker, ← hψ]
    exact ⟨y, rfl⟩
  have hle : Φ.ker ≤ (π.comp (AddMonoidHom.fst F K)).ker := by
    rw [← hψ]
    rintro _ ⟨y, rfl⟩
    exact hDπ.apply_apply_eq_zero y
  set f := AddMonoidHom.liftOfSurjective Φ hΦ ⟨_, hle⟩
  have hf : f.comp Φ = π.comp (AddMonoidHom.fst F K) :=
    AddMonoidHom.liftOfRightInverse_comp _ _ _ _
  have hfx (z : F × K) : f (Φ z) = π z.1 := DFunLike.congr_fun hf z
  refine ⟨f, hf, fun k k' hkk' ↦ ?_, fun g ↦ ?_, fun b ↦ ?_⟩
  · have h0 : Φ (0, k - k') = 0 := by
      have hkk'' : Φ (0, k) = Φ (0, k') := hkk'
      rw [← sub_self (0 : F), ← Prod.mk_sub_mk, map_sub, hkk'', sub_self]
    rw [← AddMonoidHom.mem_ker, ← hψ] at h0
    obtain ⟨y, hy⟩ := h0
    simp only [AddMonoidHom.prod_apply, Prod.mk.injEq] at hy
    have hy0 : y = 0 := hD (by rw [hy.1, map_zero])
    rw [← sub_eq_zero, ← hy.2, hy0, map_zero]
  · obtain ⟨x, rfl⟩ := hπ g
    exact ⟨Φ (x, 0), hfx _⟩
  · obtain ⟨⟨x, k⟩, rfl⟩ := hΦ b
    rw [hfx]
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := (hDπ x).1 hx
      refine ⟨k - ψ y, ?_⟩
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.inr_apply]
      rw [← sub_zero (Φ (D y, k)), ← hmem y, ← map_sub, Prod.mk_sub_mk, sub_self]
    · rintro ⟨k', hk'⟩
      have := congrArg f hk'
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.inr_apply, hfx, map_zero] at this
      exact this.symm

/-- Over a projective `ℤ`-module, `π` lifts through every surjection onto `G`. -/
private theorem exists_comp_eq [Module.Projective ℤ F] (π : F →+ G) {f : B →+ G}
    (hf : Surjective f) : ∃ φ : F →+ B, f.comp φ = π := by
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property f.toIntLinearMap π.toIntLinearMap hf
  exact ⟨φ.toAddMonoidHom, AddMonoidHom.ext fun x ↦ LinearMap.congr_fun hφ x⟩

private theorem comp_coprod {ι : K →+ B} {f : B →+ G} (hιf : Exact ι f) {φ : F →+ B}
    (hφ : f.comp φ = π) : f.comp (φ.coprod ι) = π.comp (AddMonoidHom.fst F K) := by
  ext ⟨x, k⟩
  simp [← hφ, hιf.apply_apply_eq_zero]

/-- A homomorphism `Φ : F × K →+ B` which restricts to `ι` on `K` and induces `f` with
`f ∘ Φ = π ∘ fst` agrees on `F` with `φ + ι ∘ ψ`, for any lift `φ` of `π` through `f` and some
`ψ : F →+ K`. -/
private theorem exists_coprod_eq {Φ : F × K →+ B} {f : B →+ G}
    (hι : Injective (Φ.comp (AddMonoidHom.inr F K))) (hιf : Exact (Φ.comp (AddMonoidHom.inr F K)) f)
    (hf : f.comp Φ = π.comp (AddMonoidHom.fst F K)) {φ : F →+ B} (hφ : f.comp φ = π) :
    ∃ ψ : F →+ K, (φ + (Φ.comp (AddMonoidHom.inr F K)).comp ψ).coprod
      (Φ.comp (AddMonoidHom.inr F K)) = Φ := by
  have hfx (z : F × K) : f (Φ z) = π z.1 := DFunLike.congr_fun hf z
  have hg (x : F) : (Φ.comp (AddMonoidHom.inl F K) - φ) x ∈
      (Φ.comp (AddMonoidHom.inr F K)).range := by
    obtain ⟨k, hk⟩ := (hιf ((Φ.comp (AddMonoidHom.inl F K) - φ) x)).1 (by
      rw [sub_apply, map_sub, AddMonoidHom.comp_apply, hfx, ← AddMonoidHom.comp_apply f φ x, hφ]
      simp)
    exact ⟨k, hk⟩
  refine ⟨preimageHom _ hι _ hg, ?_⟩
  ext ⟨x, k⟩
  have h1 := apply_preimageHom _ hι _ hg x
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.inr_apply, AddMonoidHom.inl_apply,
    sub_apply] at h1
  simp only [AddMonoidHom.coprod_apply, add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.inr_apply, h1, add_sub_cancel, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- The surjections `F × K →+ B` with kernel a graph over the image of `D` are the short exact
sequences `0 → K → B → G → 0`, each counted `|Hom(F, K)|` times: once for each lift of `π`. -/
private theorem natCard_surjective_ker_mem_graphFamily [Module.Projective ℤ F]
    (hπ : Surjective π) (hD : Injective D) (hDπ : Exact D π) :
    Nat.card {Φ : F × K →+ B // Surjective Φ ∧ Φ.ker ∈ graphFamily (K := K) D} =
      Nat.card {q : (K →+ B) × (B →+ G) //
        Injective q.fst ∧ Surjective q.snd ∧ Exact q.fst q.snd} * Nat.card (F →+ K) := by
  classical
  rw [← Nat.card_prod]
  -- Fix a lift `φ₀ f` of `π` through each surjection `f`; the other lifts are `φ₀ f + ι ∘ ψ`.
  let φ₀ : (B →+ G) → (F →+ B) := fun f ↦
    if hf : Surjective f then (exists_comp_eq π hf).choose else 0
  have hφ₀ {f : B →+ G} (hf : Surjective f) : f.comp (φ₀ f) = π := by
    simp only [φ₀, hf, ↓reduceDIte]
    exact (exists_comp_eq π hf).choose_spec
  have hlift {ι : K →+ B} {f : B →+ G} (hf : Surjective f) (hιf : Exact ι f) (ψ : F →+ K) :
      f.comp (φ₀ f + ι.comp ψ) = π := by
    ext x
    simp [← hφ₀ hf, hιf.apply_apply_eq_zero]
  refine (Nat.card_eq_of_bijective (fun r ↦ ⟨(φ₀ r.1.val.snd + r.1.val.fst.comp r.2).coprod
      r.1.val.fst, coprod_mem_graphFamily hπ hDπ r.1.property.1 r.1.property.2.2
        (hlift r.1.property.2.1 r.1.property.2.2 r.2)⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨⟨ι, f⟩, hι, hf, hιf⟩, ψ⟩ ⟨⟨⟨ι', f'⟩, hι', hf', hιf'⟩, ψ'⟩ h
    have h' := congrArg Subtype.val h
    dsimp only at h'
    have hιι : ι = ι' := by
      simpa using congrArg (·.comp (AddMonoidHom.inr F K)) h'
    subst hιι
    have hff : f = f' := by
      have hs := (coprod_mem_graphFamily hπ hDπ hι hιf (hlift hf hιf ψ)).1
      rw [← AddMonoidHom.cancel_right hs, comp_coprod hιf (hlift hf hιf ψ), h',
        comp_coprod hιf' (hlift hf' hιf' ψ')]
    subst hff
    have hψ : ψ = ψ' := by
      have h'' := congrArg (·.comp (AddMonoidHom.inl F K)) h'
      simp only [AddMonoidHom.coprod_comp_inl, add_right_inj] at h''
      ext x
      exact hι (DFunLike.congr_fun h'' x)
    subst hψ
    rfl
  · rintro ⟨Φ, hΦ, hker⟩
    obtain ⟨f, hf, hι, hfs, hιf⟩ := exists_exact_of_mem_graphFamily hπ hD hDπ hΦ hker
    obtain ⟨ψ, hψ⟩ := exists_coprod_eq hι hιf hf (hφ₀ hfs)
    exact ⟨(⟨(_, f), hι, hfs, hιf⟩, ψ), Subtype.ext hψ⟩

/-- Distinct homomorphisms `ψ` have distinct graphs over the image of an injective `D`. -/
private theorem injective_graph (hD : Injective D) :
    Injective fun ψ : F →+ K ↦ (D.prod ψ).range := by
  intro ψ ψ' (h : (D.prod ψ).range = (D.prod ψ').range)
  ext x
  obtain ⟨y, hy⟩ : (D x, ψ x) ∈ (D.prod ψ').range := h ▸ ⟨x, rfl⟩
  simp only [AddMonoidHom.prod_apply, Prod.mk.injEq] at hy
  rw [← hy.2, hD hy.1]

end Presentation

/-- Summing the sizes of the fibres of a relation that assigns a unique index to each element. -/
private theorem sum_natCard_and_of_existsUnique {α ι : Type*} [Fintype ι] (P : α → Prop)
    (Q : α → ι → Prop) [Finite {a // P a}] (h : ∀ a, P a → ∃! i, Q a i) :
    ∑ i, Nat.card {a // P a ∧ Q a i} = Nat.card {a // P a} := by
  let c : {a // P a} → ι := fun a ↦ (h a.val a.property).exists.choose
  have hc (a : {a // P a}) (i : ι) : c a = i ↔ Q a.val i :=
    ⟨fun hi ↦ hi ▸ (h a.val a.property).exists.choose_spec,
      fun hi ↦ ((h a.val a.property).unique (h a.val a.property).exists.choose_spec hi)⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv c), Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.card_congr <|
    ((Equiv.subtypeEquivRight fun a ↦ hc a i).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter P (Q · i))).symm

section PGroup

variable {p : ℕ}

/-- A group of order `p ^ m` is isomorphic to the representative of exactly one partition of
`m`. -/
private theorem existsUnique_partition_nonempty_addEquiv (hp : p.Prime) {H : Type*}
    [AddCommGroup H] {m : ℕ} (hH : Nat.card H = p ^ m) :
    ∃! ν : m.Partition, Nonempty (H ≃+ FinAbPGroupClass.toGroup p ⟨m, ν⟩) := by
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; exact pow_ne_zero _ hp.ne_zero)
  obtain ⟨⟨m', ν⟩, hν, huniq⟩ := FinAbPGroupClass.existsUnique_nonempty_addEquiv_toGroup hp H
    (IsAddPGroup.of_card hH)
  obtain rfl : m' = m := by
    obtain ⟨e⟩ := hν
    have h := Nat.card_congr e.toEquiv
    rw [hH, FinAbPGroupClass.card_toGroup] at h
    exact (Nat.pow_right_injective hp.two_le h).symm
  exact ⟨ν, hν, fun ν' hν' ↦ by simpa using huniq ⟨m', ν'⟩ hν'⟩

variable {F G K : Type*} [AddCommGroup F] [AddCommGroup G] [AddCommGroup K]
  {π : F →+ G} {D : F →+ F}

open FinAbPGroupClass in
/-- **The extension mass, through a presentation of `G`.** If `0 → F → F → G → 0` is exact, with
`F` projective, and `|G| |K| = p ^ n`, the short exact sequences `0 → K → A_μ → G → 0` weighted by
`1 / |Aut A_μ|` have total mass one. -/
private theorem sum_natCard_exact_div_of_presentation [Module.Projective ℤ F] [Finite (F →+ K)]
    (hp : p.Prime) (hπ : Surjective π) (hD : Injective D) (hDπ : Exact D π) {n : ℕ}
    (hn : Nat.card G * Nat.card K = p ^ n) :
    ∑ μ : n.Partition, (Nat.card {q : (K →+ toGroup p ⟨n, μ⟩) × (toGroup p ⟨n, μ⟩ →+ G) //
        Injective q.fst ∧ Surjective q.snd ∧ Exact q.fst q.snd} : ℚ) /
      Nat.card (toGroup p ⟨n, μ⟩ ≃+ toGroup p ⟨n, μ⟩) = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  -- Each graph `N` has a quotient `(F × K) ⧸ N` of order `p ^ n`, so of exactly one type `μ`.
  have hcls (N : AddSubgroup (F × K)) (hN : N ∈ graphFamily (K := K) D) :
      ∃! μ : n.Partition, Nonempty ((F × K) ⧸ N ≃+ toGroup p ⟨n, μ⟩) := by
    obtain ⟨f, -, hι, hf, hιf⟩ := exists_exact_of_mem_graphFamily hπ hD hDπ
      (QuotientAddGroup.mk'_surjective N) (by rwa [QuotientAddGroup.ker_mk'])
    exact existsUnique_partition_nonempty_addEquiv hp
      ((AddMonoidHom.card_eq_card_mul_card_of_exact _ f hι hιf.addMonoidHom_ker_eq.symm hf).trans
        ((mul_comm _ _).trans hn))
  have : Finite {N : AddSubgroup (F × K) // N ∈ graphFamily (K := K) D} :=
    Set.finite_range _ |>.to_subtype
  have hsum := sum_natCard_and_of_existsUnique _ _ hcls
  rw [show Nat.card {N : AddSubgroup (F × K) // N ∈ graphFamily (K := K) D} =
      Nat.card (F →+ K) from Nat.card_range_of_injective (injective_graph hD)] at hsum
  have hh : (Nat.card (F →+ K) : ℚ) ≠ 0 := by
    have : Nonempty (F →+ K) := ⟨0⟩
    exact_mod_cast Nat.card_pos.ne'
  -- The exact sequences into `A_μ` are counted `|Hom(F, K)|` times by the surjections with graph
  -- kernels, which are `|Aut A_μ|` times the graphs of type `μ`.
  have hμ (μ : n.Partition) :
      (Nat.card {q : (K →+ toGroup p ⟨n, μ⟩) × (toGroup p ⟨n, μ⟩ →+ G) //
          Injective q.fst ∧ Surjective q.snd ∧ Exact q.fst q.snd} : ℚ) /
        Nat.card (toGroup p ⟨n, μ⟩ ≃+ toGroup p ⟨n, μ⟩) =
      Nat.card {N : AddSubgroup (F × K) // N ∈ graphFamily (K := K) D ∧
        Nonempty ((F × K) ⧸ N ≃+ toGroup p ⟨n, μ⟩)} / Nat.card (F →+ K) := by
    have h := natCard_surjective_ker_mem_graphFamily (K := K) (B := toGroup p ⟨n, μ⟩) hπ hD hDπ
    rw [natCard_surjective_ker_eq_mul (fun N : AddSubgroup (F × K) ↦ N ∈ graphFamily (K := K) D)]
      at h
    have hA : (Nat.card (toGroup p ⟨n, μ⟩ ≃+ toGroup p ⟨n, μ⟩) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (natCard_addEquiv_pos _).ne'
    rw [div_eq_div_iff hA hh]
    exact_mod_cast h.symm
  simp_rw [hμ, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hh]
  exact_mod_cast hsum

/-- A finite abelian `p`-group `G` has a presentation `0 → ℤʳ → ℤʳ → G → 0`. -/
private theorem exists_presentation (hp : p.Prime) (G : Type*) [AddCommGroup G] [Finite G]
    (hG : IsAddPGroup p G) : ∃ (r : ℕ) (π : (Fin r → ℤ) →+ G) (D : (Fin r → ℤ) →+ (Fin r → ℤ)),
      Surjective π ∧ Injective D ∧ Exact D π := by
  obtain ⟨A, ⟨e⟩⟩ := FinAbPGroupClass.exists_nonempty_addEquiv_toGroup hp G hG
  set d : Fin (A.2.parts.sort (· ≥ ·)).length → ℕ := fun i ↦ p ^ (A.2.parts.sort (· ≥ ·))[i]
  have hd (i) : NeZero (d i) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨_, e.symm.toAddMonoidHom.comp (AddMonoidHom.piMap fun i ↦ Int.castAddHom (ZMod (d i))),
    AddMonoidHom.piMap fun i ↦ AddMonoidHom.mulLeft (d i : ℤ), ?_, ?_, fun x ↦ ?_⟩
  · refine e.symm.surjective.comp fun y ↦ ⟨fun i ↦ ((y i).cast : ℤ), funext fun i ↦ ?_⟩
    simp
  · intro x y h
    funext i
    have := congrFun h i
    simp only [AddMonoidHom.piMap_apply, AddMonoidHom.coe_mulLeft] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (hd i).ne) this
  · simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, comp_apply,
      AddEquiv.map_eq_zero_iff, Set.mem_range, funext_iff, AddMonoidHom.piMap_apply,
      Int.coe_castAddHom, AddMonoidHom.coe_mulLeft, Pi.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec.symm⟩,
      fun ⟨y, hy⟩ i ↦ ⟨y i, (hy i).symm⟩⟩

/-- Homomorphisms from `ℤʳ` to a finite group form a finite set. -/
private theorem finite_addMonoidHom_pi_int (r : ℕ) (K : Type*) [AddCommGroup K] [Finite K] :
    Finite ((Fin r → ℤ) →+ K) := by
  have : Finite (ℤ →+ K) := Finite.of_injective (fun f : ℤ →+ K ↦ f 1)
    fun _ _ h ↦ AddMonoidHom.ext_int h
  exact Finite.of_equiv _ (Pi.addMonoidHomAddEquiv (fun _ ↦ ℤ) K).toEquiv.symm

namespace FinAbPGroupClass

/-- **The mass of the extensions of two finite abelian `p`-groups.** Let `G` and `K` be groups
with `|G| |K| = p ^ n`. Counting each short exact sequence `0 → K → A_μ → G → 0` into the
representative `A_μ` of a class of order `p ^ n` with weight `1 / |Aut A_μ|`, the total mass is
one: the groupoid of extensions of `G` by `K`, with the isomorphisms that are the identity on `K`
and on `G`, has cardinality `|Ext(G, K)| / |Hom(G, K)| = 1`. -/
theorem sum_natCard_exact_div_natCard_addEquiv (hp : p.Prime) (K G : Type*) [AddCommGroup K]
    [AddCommGroup G] {n : ℕ} (hn : Nat.card G * Nat.card K = p ^ n) :
    ∑ μ : n.Partition, (Nat.card {q : (K →+ toGroup p ⟨n, μ⟩) × (toGroup p ⟨n, μ⟩ →+ G) //
        Injective q.fst ∧ Surjective q.snd ∧ Exact q.fst q.snd} : ℚ) /
      Nat.card (toGroup p ⟨n, μ⟩ ≃+ toGroup p ⟨n, μ⟩) = 1 := by
  have hGK : Nat.card G * Nat.card K ≠ 0 := hn ▸ pow_ne_zero _ hp.ne_zero
  have : Finite G := Nat.finite_of_card_ne_zero (left_ne_zero_of_mul hGK)
  have : Finite K := Nat.finite_of_card_ne_zero (right_ne_zero_of_mul hGK)
  obtain ⟨r, π, D, hπ, hD, hDπ⟩ :=
    exists_presentation hp G (IsAddPGroup.of_card_dvd_pow (Dvd.intro _ hn))
  have := finite_addMonoidHom_pi_int r K
  exact sum_natCard_exact_div_of_presentation hp hπ hD hDπ hn

/-- **The surjections with a given kernel.** Let `G` and `K` be groups with `|G| |K| = p ^ n`.
Summed over the classes of order `p ^ n`, the number of surjections `A_μ →+ G` with kernel
isomorphic to `K`, divided by `|Aut A_μ|`, is `1 / |Aut K|`. For `G = K = ℤ/p`, the groups
`ℤ/p²` and `(ℤ/p)²` contribute `(p - 1) / (p (p - 1))` and `(p² - 1) / ((p² - 1) (p² - p))`, which
add up to `1 / (p - 1)`. -/
theorem sum_natCard_surjective_ker_div_natCard_addEquiv (hp : p.Prime) (K G : Type*)
    [AddCommGroup K] [AddCommGroup G] {n : ℕ} (hn : Nat.card G * Nat.card K = p ^ n) :
    ∑ μ : n.Partition, (Nat.card {f : toGroup p ⟨n, μ⟩ →+ G //
        Surjective f ∧ Nonempty (f.ker ≃+ K)} : ℚ) /
      Nat.card (toGroup p ⟨n, μ⟩ ≃+ toGroup p ⟨n, μ⟩) = (Nat.card (K ≃+ K) : ℚ)⁻¹ := by
  have h := sum_natCard_exact_div_natCard_addEquiv hp K G hn
  simp_rw [natCard_exact_eq_mul, Nat.cast_mul, mul_div_right_comm, ← Finset.sum_mul] at h
  exact eq_inv_of_mul_eq_one_left h

/-- **The surjection-weighted class count.** For a group `G` of order `p ^ g` and `m ≥ 0`, the
number of surjections from the classes of order `p ^ (g + m)` onto `G`, weighted by
`1 / |Aut A_μ|`, is the sum of `1 / |Aut A_ν|` over the classes of order `p ^ m`, the possible
kernels: `∑_{|B| = p ^ (g + m)} |Sur(B, G)| / |Aut B| = ∑_{|K| = p ^ m} 1 / |Aut K|`. -/
theorem sum_surjCard_div_natCard_addEquiv (hp : p.Prime) (G : Type*) [AddCommGroup G] {g : ℕ}
    (hG : Nat.card G = p ^ g) (m : ℕ) :
    ∑ μ : (g + m).Partition, (surjCard (toGroup p ⟨g + m, μ⟩) G : ℚ) /
        Nat.card (toGroup p ⟨g + m, μ⟩ ≃+ toGroup p ⟨g + m, μ⟩) =
      ∑ ν : m.Partition, (Nat.card (toGroup p ⟨m, ν⟩ ≃+ toGroup p ⟨m, ν⟩) : ℚ)⁻¹ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
  -- Sort the surjections by the class of their kernel, a group of order `p ^ m`.
  have hsurj (μ : (g + m).Partition) : surjCard (toGroup p ⟨g + m, μ⟩) G =
      ∑ ν : m.Partition, Nat.card {f : toGroup p ⟨g + m, μ⟩ →+ G //
        Surjective f ∧ Nonempty (f.ker ≃+ toGroup p ⟨m, ν⟩)} := by
    have : Finite (toGroup p ⟨g + m, μ⟩ →+ G) := FunLike.finite _
    rw [surjCard_def]
    refine (sum_natCard_and_of_existsUnique (fun f : toGroup p ⟨g + m, μ⟩ →+ G ↦ Surjective f)
      (fun f ν ↦ Nonempty (f.ker ≃+ toGroup p ⟨m, ν⟩)) fun f hf ↦
        existsUnique_partition_nonempty_addEquiv hp (H := f.ker) ?_).symm
    have h := AddMonoidHom.card_eq_card_mul_card_of_exact f.ker.subtype f
      f.ker.subtype_injective (AddSubgroup.range_subtype _) hf
    rw [hG, card_toGroup, pow_add, mul_comm] at h
    exact (Nat.mul_right_cancel (pow_pos hp.pos g) h).symm
  simp_rw [hsurj, Nat.cast_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ sum_natCard_surjective_ker_div_natCard_addEquiv hp _ G ?_
  rw [hG, card_toGroup, pow_add]

end FinAbPGroupClass

end PGroup

end TauCeti
