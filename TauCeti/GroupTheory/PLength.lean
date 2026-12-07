/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.PiCore

/-!
# The upper p-series and p-length at most one

The first three terms of the upper p-series are `O_{p'}(G)`, `O_{p',p}(G)` and
`O_{p',p,p'}(G)`. Each new term is the preimage of the appropriate core in the quotient by
the previous term. We call the latter two terms `upperPCore` and `upperPPrimeCore`.

A finite group has p-length at most one if its quotient by `O_{p'}(G)` has a normal Sylow
p-subgroup. This is equivalent to `O_{p',p,p'}(G) = G`, to the index of `O_{p',p}(G)` being
prime to p, and to `O_{p',p}(G)` containing a Sylow p-subgroup of G. These criteria do not
require solvability; in a solvable group they are the usual p-length condition.

We prove that this condition passes to surjective images, is unchanged on factoring out a
normal p'-subgroup, and gives the factorizations `O_{p',p}(G) = O_{p'}(G) ⊔ S` and
`O_{p'}(G) ⊔ N_G(S) = G` for every Sylow p-subgroup S.

## References

* H. Bender and G. Glauberman, *Local Analysis for the Odd Order Theorem*, Chapter I, §1
  (the upper p-series, the definition before Lemma 1.1, and Lemma 1.21), §6, Lemma 6.6,
  and §10, p. 75 (the criteria before Theorem 10.6).
* G. Gonthier et al., *A Machine-Checked Proof of the Odd Order Theorem*, ITP 2013:
  the Mathematical Components odd-order development, `BGsection1`, notably
  `plength1_pseries2_quo` and the Lemma 1.21 results on quotients and normal p'-subgroups.
-/

public section

namespace TauCeti

open Subgroup

variable (p : ℕ) (G : Type*) [Group G]

/-- The second term `O_{p',p}(G)` of the upper p-series. -/
def upperPCore : Subgroup G :=
  (piCore {p} (G ⧸ piCore {p}ᶜ G)).comap (QuotientGroup.mk' (piCore {p}ᶜ G))

instance upperPCore_characteristic : (upperPCore p G).Characteristic :=
  Characteristic.comap_quotient_mk (piCore_characteristic :
    (piCore {p} (G ⧸ piCore {p}ᶜ G)).Characteristic)

/-- The third term `O_{p',p,p'}(G)` of the upper p-series. -/
def upperPPrimeCore : Subgroup G :=
  (piCore {p}ᶜ (G ⧸ upperPCore p G)).comap (QuotientGroup.mk' (upperPCore p G))

instance upperPPrimeCore_characteristic : (upperPPrimeCore p G).Characteristic :=
  Characteristic.comap_quotient_mk (piCore_characteristic :
    (piCore {p}ᶜ (G ⧸ upperPCore p G)).Characteristic)

variable {p G}

/-- Membership in the second term is membership in the p-core after quotienting by the p'-core. -/
@[simp]
theorem mem_upperPCore {x : G} : x ∈ upperPCore p G ↔
    QuotientGroup.mk' (piCore {p}ᶜ G) x ∈ piCore {p} (G ⧸ piCore {p}ᶜ G) := Iff.rfl

/-- Membership in the third term is membership in the p'-core of the quotient by the second. -/
@[simp]
theorem mem_upperPPrimeCore {x : G} : x ∈ upperPPrimeCore p G ↔
    QuotientGroup.mk' (upperPCore p G) x ∈ piCore {p}ᶜ (G ⧸ upperPCore p G) := Iff.rfl

/-- The first term of the upper p-series lies in the second. -/
theorem piCore_compl_le_upperPCore : piCore {p}ᶜ G ≤ upperPCore p G := by
  simpa only [upperPCore, QuotientGroup.ker_mk'] using
    (ker_le_comap (QuotientGroup.mk' (piCore {p}ᶜ G)) (piCore {p} (G ⧸ piCore {p}ᶜ G)))

/-- The second term of the upper p-series lies in the third. -/
theorem upperPCore_le_upperPPrimeCore : upperPCore p G ≤ upperPPrimeCore p G := by
  simpa only [upperPPrimeCore, QuotientGroup.ker_mk'] using
    (ker_le_comap (QuotientGroup.mk' (upperPCore p G)) (piCore {p}ᶜ (G ⧸ upperPCore p G)))

/-- The image of the second term in the quotient by the first is its p-core. -/
@[simp]
theorem map_upperPCore : (upperPCore p G).map (QuotientGroup.mk' (piCore {p}ᶜ G)) =
    piCore {p} (G ⧸ piCore {p}ᶜ G) :=
  map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _

/-- The image of the third term in the quotient by the second is its p'-core. -/
@[simp]
theorem map_upperPPrimeCore : (upperPPrimeCore p G).map (QuotientGroup.mk' (upperPCore p G)) =
    piCore {p}ᶜ (G ⧸ upperPCore p G) :=
  map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _

/-- The index of the second term is the index of the p-core in the quotient by the first. -/
theorem index_upperPCore : (upperPCore p G).index =
    (piCore {p} (G ⧸ piCore {p}ᶜ G)).index :=
  index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)

/-- The third upper p-series term is the whole group exactly when the quotient by the
second term is a p'-group. -/
theorem upperPPrimeCore_eq_top_iff [Finite G] : upperPPrimeCore p G = ⊤ ↔
    IsPiGroup {p}ᶜ (G ⧸ upperPCore p G) := by
  rw [upperPPrimeCore, ← piCore_eq_top_iff]
  exact ⟨fun h => (comap_injective (QuotientGroup.mk'_surjective _))
    (h.trans (comap_top _).symm), fun h => by rw [h, comap_top]⟩

/-- The third term fills the group exactly when the second has index prime to p. -/
theorem upperPPrimeCore_eq_top_iff_not_dvd_index [Finite G] (hp : p.Prime) :
    upperPPrimeCore p G = ⊤ ↔ ¬ p ∣ (upperPCore p G).index := by
  rw [upperPPrimeCore_eq_top_iff, isPiGroup_compl_singleton_iff hp, index_eq_card]

variable (p G) in
/-- A group has **p-length at most one** if its quotient by the p'-core has a normal
Sylow p-subgroup. For finite solvable groups this is the usual p-length condition. -/
def HasPLengthAtMostOne : Prop :=
  ∃ P : Sylow p (G ⧸ piCore {p}ᶜ G), P.Normal

/-- The defining normal-Sylow criterion for p-length at most one. -/
theorem hasPLengthAtMostOne_iff_exists_normal_sylow : HasPLengthAtMostOne p G ↔
    ∃ P : Sylow p (G ⧸ piCore {p}ᶜ G), P.Normal := Iff.rfl

private def pPrimeCoreQuotientMap {H : Type*} [Group H] (p : ℕ)
    (f : G →* H) (hf : Function.Surjective f) :
    G ⧸ piCore {p}ᶜ G →* H ⧸ piCore {p}ᶜ H :=
  QuotientGroup.map (piCore {p}ᶜ G) (piCore {p}ᶜ H) f
    (map_le_iff_le_comap.mp (map_piCore_le f hf))

private theorem pPrimeCoreQuotientMap_surjective {H : Type*} [Group H] (p : ℕ)
    (f : G →* H) (hf : Function.Surjective f) :
    Function.Surjective (pPrimeCoreQuotientMap p f hf) :=
  QuotientGroup.map_surjective_of_surjective _ _ f
    ((QuotientGroup.mk'_surjective _).comp hf) _

section Finite

variable [Finite G] [Fact p.Prime]

/-- The p-length condition is equivalent to the second upper p-series term having index
prime to p. -/
theorem hasPLengthAtMostOne_iff_not_dvd_index : HasPLengthAtMostOne p G ↔
    ¬ p ∣ (upperPCore p G).index := by
  rw [index_upperPCore]
  refine ⟨fun ⟨P, hP⟩ => ?_, fun h => ?_⟩
  · rw [P.piCore_eq_of_normal]
    exact P.not_dvd_index
  · let P := ((isPiGroup_singleton_iff Fact.out).mp
      (isPiGroup_piCore {p} (G ⧸ piCore {p}ᶜ G))).toSylow h
    refine ⟨P, ?_⟩
    simp only [P, IsPGroup.toSylow_coe]
    infer_instance

/-- The upper p-series reaches the whole group at its third term exactly when the group
has p-length at most one. -/
theorem hasPLengthAtMostOne_iff_upperPPrimeCore_eq_top :
    HasPLengthAtMostOne p G ↔ upperPPrimeCore p G = ⊤ := by
  rw [hasPLengthAtMostOne_iff_not_dvd_index,
    upperPPrimeCore_eq_top_iff_not_dvd_index Fact.out]

/-- Equivalently, the quotient by `O_{p',p}(G)` is a p'-group. -/
theorem hasPLengthAtMostOne_iff_isPiGroup_quotient : HasPLengthAtMostOne p G ↔
    IsPiGroup {p}ᶜ (G ⧸ upperPCore p G) := by
  rw [hasPLengthAtMostOne_iff_upperPPrimeCore_eq_top, upperPPrimeCore_eq_top_iff]

/-- **Bender–Glauberman, Lemma 6.6(a).** In a group of p-length at most one,
`O_{p',p}(G)` is the join of `O_{p'}(G)` and any Sylow p-subgroup. -/
theorem HasPLengthAtMostOne.upperPCore_eq_sup (h : HasPLengthAtMostOne p G)
    (S : Sylow p G) : upperPCore p G = piCore {p}ᶜ G ⊔ S := by
  obtain ⟨P, hP⟩ := h
  have hmap : S.map (QuotientGroup.mk' (piCore {p}ᶜ G)) = piCore {p} (G ⧸ piCore {p}ᶜ G) := by
    rw [P.piCore_eq_of_normal]
    exact P.maximal_isPGroup.eq_of_ge (S.isPGroup.map _)
      (P.isPGroup.le_sylow_of_normal (S.mapSurjective (QuotientGroup.mk'_surjective _)))
  rw [upperPCore, ← hmap, comap_map_eq, QuotientGroup.ker_mk', sup_comm]

/-- In a group of p-length at most one, every Sylow p-subgroup lies in `O_{p',p}(G)`. -/
theorem HasPLengthAtMostOne.sylow_le_upperPCore (h : HasPLengthAtMostOne p G)
    (S : Sylow p G) : (S : Subgroup G) ≤ upperPCore p G := by
  rw [h.upperPCore_eq_sup S]
  exact le_sup_right

/-- The second upper p-series term contains a Sylow p-subgroup exactly when the group has
p-length at most one. -/
theorem hasPLengthAtMostOne_iff_exists_sylow_le : HasPLengthAtMostOne p G ↔
    ∃ S : Sylow p G, (S : Subgroup G) ≤ upperPCore p G := by
  refine ⟨fun h => ⟨Sylow.nonempty.some, h.sylow_le_upperPCore _⟩, fun ⟨S, hS⟩ => ?_⟩
  exact hasPLengthAtMostOne_iff_not_dvd_index.mpr
    (fun hd => S.not_dvd_index (hd.trans (index_dvd_of_le hS)))

/-- **Bender–Glauberman, Lemma 6.6(a).** In a group of p-length at most one, the p'-core
and the normalizer of any Sylow p-subgroup generate the whole group. -/
theorem HasPLengthAtMostOne.sup_normalizer_eq_top (h : HasPLengthAtMostOne p G)
    (S : Sylow p G) : piCore {p}ᶜ G ⊔ normalizer (S : Set G) = ⊤ := by
  have hFrattini := S.normalizer_sup_eq_top' (h.sylow_le_upperPCore S)
  have hSN : (S : Subgroup G) ≤ normalizer (S : Set G) := le_normalizer
  rwa [h.upperPCore_eq_sup S, sup_left_comm, sup_of_le_left hSN] at hFrattini

/-- Every finite p'-group has p-length at most one. -/
theorem IsPiGroup.hasPLengthAtMostOne (h : IsPiGroup {p}ᶜ G) :
    HasPLengthAtMostOne p G := by
  apply hasPLengthAtMostOne_iff_exists_sylow_le.mpr
  refine ⟨Sylow.nonempty.some, ?_⟩
  have htop : upperPCore p G = ⊤ := top_le_iff.mp
    ((piCore_eq_top_iff.mpr h) ▸ piCore_compl_le_upperPCore)
  rw [htop]
  exact le_top

/-- Every finite p-group has p-length at most one. -/
theorem _root_.IsPGroup.hasPLengthAtMostOne (h : IsPGroup p G) : HasPLengthAtMostOne p G := by
  apply hasPLengthAtMostOne_iff_not_dvd_index.mpr
  have hcore : piCore {p} (G ⧸ piCore {p}ᶜ G) = ⊤ :=
    piCore_eq_top_iff.mpr ((isPiGroup_singleton_iff Fact.out).mpr (h.to_quotient _))
  rw [index_upperPCore, hcore, index_top]
  exact (Fact.out : p.Prime).not_dvd_one

/-- P-length at most one passes to every surjective image. -/
theorem HasPLengthAtMostOne.of_surjective {H : Type*} [Group H]
    (h : HasPLengthAtMostOne p G) (f : G →* H) (hf : Function.Surjective f) :
    HasPLengthAtMostOne p H := by
  let q := pPrimeCoreQuotientMap p f hf
  have hq := pPrimeCoreQuotientMap_surjective p f hf
  obtain ⟨P, hP⟩ := h
  refine ⟨P.mapSurjective hq, ?_⟩
  rw [Sylow.coe_mapSurjective]
  exact hP.map q hq

omit [Finite G] [Fact p.Prime] in
/-- A surjection with p'-kernel reflects p-length at most one. -/
theorem HasPLengthAtMostOne.of_surjective_of_isPiGroup_ker {H : Type*} [Group H]
    (h : HasPLengthAtMostOne p H) (f : G →* H) (hf : Function.Surjective f)
    (hker : IsPiGroup {p}ᶜ f.ker) : HasPLengthAtMostOne p G := by
  let q := pPrimeCoreQuotientMap p f hf
  have hq := pPrimeCoreQuotientMap_surjective p f hf
  have hpre : (piCore {p}ᶜ H).comap f = piCore {p}ᶜ G := by
    rw [← map_piCore_of_isPiGroup_ker f hf hker, comap_map_eq_self (le_piCore hker)]
  have hqi : Function.Injective q := by
    apply (MonoidHom.ker_eq_bot_iff q).mp
    simp only [q, pPrimeCoreQuotientMap, QuotientGroup.ker_map, hpre, QuotientGroup.map_mk'_self]
  obtain ⟨P, hP⟩ := h
  have hrange : (P : Subgroup (H ⧸ piCore {p}ᶜ H)) ≤ q.range := by
    rw [q.range_eq_top_of_surjective hq]
    exact le_top
  refine ⟨P.comapOfInjective q hqi hrange, ?_⟩
  rw [Sylow.coe_comapOfInjective]
  infer_instance

/-- **Bender–Glauberman, Lemma 1.21(b).** Factoring out a normal p'-subgroup does not
change whether a finite group has p-length at most one. -/
theorem _root_.Subgroup.hasPLengthAtMostOne_quotient_iff (N : Subgroup G) [N.Normal]
    (hN : IsPiGroup {p}ᶜ N) : HasPLengthAtMostOne p (G ⧸ N) ↔ HasPLengthAtMostOne p G := by
  refine ⟨fun h => h.of_surjective_of_isPiGroup_ker (QuotientGroup.mk' N)
    (QuotientGroup.mk'_surjective N) ?_, fun h =>
      h.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)⟩
  rwa [QuotientGroup.ker_mk']

omit [Finite G] [Fact p.Prime] in
/-- Being of p-length at most one is invariant under isomorphism. -/
theorem _root_.MulEquiv.hasPLengthAtMostOne_iff {H : Type*} [Group H] (e : G ≃* H) :
    HasPLengthAtMostOne p G ↔ HasPLengthAtMostOne p H := by
  refine ⟨fun h => h.of_surjective_of_isPiGroup_ker e.symm.toMonoidHom e.symm.surjective ?_,
    fun h => h.of_surjective_of_isPiGroup_ker e.toMonoidHom e.surjective ?_⟩
  · rw [MonoidHom.ker_eq_bot_iff _ |>.mpr e.symm.injective]
    exact .of_bot
  · rw [MonoidHom.ker_eq_bot_iff _ |>.mpr e.injective]
    exact .of_bot

end Finite

end TauCeti
