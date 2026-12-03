/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.GroupTheory.PiCore
import TauCeti.GroupTheory.PGroup.ConjugateElements

/-!
# The subgroup `Z*_p(G)`

For a prime `p`, the subgroup `Z*_p(G)` (`TauCeti.zStar p G`) of a group `G` is the preimage of
the centre of `G ⧸ O_{p'}(G)`, where `O_{p'}(G) = TauCeti.piCore {p}ᶜ G` is the largest normal
subgroup of order prime to `p`. For `p = 2` it is the subgroup `Z*(G)` of Glauberman's Z* theorem:
the elements that are central modulo the largest normal subgroup of odd order. The Z* theorem
says that an involution commuting with none of its other conjugates lies in `Z*(G)`.

For an element `t` of a finite group the following are equivalent:

* `t ∈ Z*_p(G)`;
* every commutator `⁅g, t⁆` lies in `O_{p'}(G)` (`TauCeti.mem_zStar_iff`), equivalently
  `⁅G, ⟨t⟩⁆ ≤ O_{p'}(G)` (`TauCeti.mem_zStar_iff_commutator_le`);
* the existence form: some normal subgroup of order prime to `p` contains every commutator
  `⁅g, t⁆` (`TauCeti.mem_zStar_iff_exists_normal`, and for `p = 2` with odd order and the
  commutators written out, `TauCeti.mem_zStar_two_iff_exists_odd`);
* when `t` has `p`-power order: `G = C_G(t) O_{p'}(G)`
  (`TauCeti.mem_zStar_iff_centralizer_sup_eq_top`).

The existence form is the conclusion in which the Z* theorem and the Brauer–Suzuki theorem are
stated, since it mentions no core. The file also records how `Z*_p` behaves under the operations
used in an order induction: a surjective homomorphism maps `Z*_p` into `Z*_p`
(`TauCeti.map_zStar_le`), with equality of preimages when its kernel has order prime to `p`
(`TauCeti.comap_zStar_of_isPiGroup_ker`, `TauCeti.mk_mem_zStar_quotient_iff`), and an element of
`Z*_p(G)` lying in a subgroup `H` lies in `Z*_p(H)` (`TauCeti.subgroupOf_zStar_le`). For a finite
`p`-group, `Z*_p(G)` is the centre (`IsPGroup.zStar_eq_center`).

## References

* G. Glauberman, *Central elements in core-free groups*, J. Algebra 4 (1966), 403–420.
* R. M. Guralnick, H. P. Tong-Viet and G. Tracey, *Weakly subnormal subgroups and variations of
  the Baer–Suzuki theorem*, Theorem 5.1.
* R. Waldecker, *Isolated Involutions in Finite Groups*, Mem. Amer. Math. Soc. 226 (2013).
-/

public section

open Subgroup
open scoped commutatorElement Pointwise

namespace TauCeti

variable (p : ℕ) (G : Type*) [Group G]

/-- The subgroup **`Z*_p(G)`**: the preimage of the centre of `G ⧸ O_{p'}(G)` under the quotient
map, where `O_{p'}(G) = TauCeti.piCore {p}ᶜ G`. It is defined as Mathlib's
`upperCentralSeriesStep` of the core, the subgroup of elements whose commutators all lie in the
core; `TauCeti.zStar_eq_comap_center` identifies it with the preimage of the centre. For `p = 2`
this is the `Z*(G)` of Glauberman's Z* theorem. -/
def zStar : Subgroup G :=
  upperCentralSeriesStep (piCore {p}ᶜ G)

instance zStar_characteristic : (zStar p G).Characteristic := by
  unfold zStar
  infer_instance

variable {p G} {H : Type*} [Group H]

/-- `Z*_p(G)` is the preimage of the centre of `G ⧸ O_{p'}(G)`. -/
theorem zStar_eq_comap_center :
    zStar p G = (center (G ⧸ piCore {p}ᶜ G)).comap (QuotientGroup.mk' (piCore {p}ᶜ G)) :=
  upperCentralSeriesStep_eq_comap_center _

/-- An element lies in `Z*_p(G)` iff its image in `G ⧸ O_{p'}(G)` is central. -/
theorem mem_zStar_iff_mk_mem_center {t : G} :
    t ∈ zStar p G ↔ (t : G ⧸ piCore {p}ᶜ G) ∈ center (G ⧸ piCore {p}ᶜ G) := by
  rw [zStar_eq_comap_center, mem_comap, QuotientGroup.mk'_apply]

/-- An element `t` lies in `Z*_p(G)` iff every commutator `⁅g, t⁆ = g t g⁻¹ t⁻¹` lies in
`O_{p'}(G)`. -/
theorem mem_zStar_iff {t : G} : t ∈ zStar p G ↔ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ piCore {p}ᶜ G :=
  (mem_upperCentralSeriesStep _ t).trans <| forall_congr' fun g ↦ by
    rw [← commutatorElement_inv, inv_mem_iff, commutatorElement_def]

/-- An element `t` lies in `Z*_p(G)` iff `⁅G, ⟨t⟩⁆ ≤ O_{p'}(G)`. -/
theorem mem_zStar_iff_commutator_le {t : G} :
    t ∈ zStar p G ↔ ⁅(⊤ : Subgroup G), zpowers t⁆ ≤ piCore {p}ᶜ G := by
  refine ⟨fun h ↦ commutator_le.mpr fun g _ s hs ↦ ?_, fun h ↦ mem_zStar_iff.mpr fun g ↦
    commutator_le.mp h g (mem_top g) t (mem_zpowers t)⟩
  exact mem_zStar_iff.mp (zpowers_le.mpr h hs) g

/-- The `p'`-core lies in `Z*_p(G)`. -/
theorem piCore_le_zStar : piCore {p}ᶜ G ≤ zStar p G := fun t ht ↦
  mem_zStar_iff.mpr fun g ↦
    mul_mem ((inferInstance : (piCore {p}ᶜ G).Normal).conj_mem t ht g) (inv_mem ht)

/-- The centre lies in `Z*_p(G)`. -/
theorem center_le_zStar : center G ≤ zStar p G := fun t ht ↦
  mem_zStar_iff.mpr fun g ↦ by
    simp [mem_center_iff.mp ht g]

/-- If the `p'`-core is trivial, then `Z*_p(G)` is the centre. -/
theorem zStar_eq_center_of_piCore_eq_bot (h : piCore {p}ᶜ G = ⊥) : zStar p G = center G := by
  ext t
  simp only [mem_zStar_iff, h, mem_bot, mul_inv_eq_iff_eq_mul, one_mul, mem_center_iff]

/-- **The existence form of `t ∈ Z*_p(G)`.** In a finite group, `t ∈ Z*_p(G)` iff some normal
subgroup of order prime to `p` contains every commutator `g t g⁻¹ t⁻¹`. -/
theorem mem_zStar_iff_exists_normal [Finite G] (hp : p.Prime) {t : G} :
    t ∈ zStar p G ↔
      ∃ N : Subgroup G, N.Normal ∧ ¬ p ∣ Nat.card N ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  refine ⟨fun h ↦ ⟨_, inferInstance, (isPiGroup_compl_singleton_iff hp).mp
    (isPiGroup_piCore _ G), mem_zStar_iff.mp h⟩, ?_⟩
  rintro ⟨N, hN, hpN, h⟩
  exact mem_zStar_iff.mpr fun g ↦ (le_piCore_compl_singleton_iff hp).mpr hpN (h g)

/-- **The existence form of `t ∈ Z*(G)`.** In a finite group, `t ∈ Z*_2(G)` iff some normal
subgroup of odd order contains every commutator `g t g⁻¹ t⁻¹`. This is the conclusion of
Glauberman's Z* theorem in a form that mentions no core. -/
theorem mem_zStar_two_iff_exists_odd [Finite G] {t : G} :
    t ∈ zStar 2 G ↔
      ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  simp only [mem_zStar_iff_exists_normal Nat.prime_two, ← Nat.not_even_iff_odd, even_iff_two_dvd]

/-- **`Z*_p(G)` through centralizers.** In a finite group, an element `t` of `p`-power order lies
in `Z*_p(G)` iff `G = C_G(t) O_{p'}(G)`. -/
theorem mem_zStar_iff_centralizer_sup_eq_top [Finite G] [Fact p.Prime] {t : G}
    (ht : IsPGroup p (zpowers t)) :
    t ∈ zStar p G ↔ centralizer {t} ⊔ piCore {p}ᶜ G = ⊤ := by
  refine ⟨fun h ↦ eq_top_iff.mpr fun g _ ↦ ?_, fun h ↦ mem_zStar_iff.mpr fun g ↦ ?_⟩
  · -- The conjugate `g t g⁻¹` is a `p`-element in the coset `t O_{p'}(G)`, hence an
    -- `O_{p'}(G)`-conjugate `n⁻¹ t n` of `t`, and then `n g` centralizes `t`.
    have hx : IsPGroup p (zpowers (g * t * g⁻¹)) := by
      have := ht.map (MulAut.conj g).toMonoidHom
      rwa [MonoidHom.map_zpowers] at this
    obtain ⟨n, hn, hnx⟩ := exists_mem_conj_eq_of_mul_inv_mem
      ((isPiGroup_compl_singleton_iff Fact.out).mp (isPiGroup_piCore _ G)) ht hx
      (mem_zStar_iff.mp h g)
    have hc : n * g ∈ centralizer {t} := by
      rw [mem_centralizer_singleton_iff]
      calc n * g * t = n * (g * t * g⁻¹) * n⁻¹ * (n * g) := by group
        _ = t * (n * g) := by rw [hnx]
    rw [show g = n⁻¹ * (n * g) by group]
    exact mul_mem (mem_sup_right (inv_mem hn)) (mem_sup_left hc)
  · -- Write `g = c n` with `c ∈ C_G(t)` and `n ∈ O_{p'}(G)`; then `⁅g, t⁆ = c ⁅n, t⁆ c⁻¹`.
    have hg : g ∈ ((centralizer {t} : Set G) * (piCore {p}ᶜ G : Set G)) := by
      rw [← mul_normal, h]
      exact mem_top g
    obtain ⟨c, hc, n, hn, rfl⟩ := hg
    have hct : Commute c t := mem_centralizer_singleton_iff.mp hc
    have hN : (piCore {p}ᶜ G).Normal := inferInstance
    have hn' : n * t * n⁻¹ * t⁻¹ ∈ piCore {p}ᶜ G := by
      simpa only [mul_assoc] using mul_mem hn (hN.conj_mem _ (inv_mem hn) t)
    convert hN.conj_mem _ hn' c using 1
    simp only [mul_inv_rev, mul_assoc, (hct.inv_inv).eq]

/-- A surjective homomorphism maps `Z*_p(G)` into `Z*_p(H)`. -/
theorem map_zStar_le (f : G →* H) (hf : Function.Surjective f) :
    (zStar p G).map f ≤ zStar p H := by
  rintro _ ⟨t, ht, rfl⟩
  refine mem_zStar_iff.mpr fun y ↦ ?_
  obtain ⟨g, rfl⟩ := hf y
  simpa using map_piCore_le f hf (mem_map_of_mem f (mem_zStar_iff.mp ht g))

/-- For a surjective homomorphism whose kernel has order prime to `p`, `Z*_p(G)` is the preimage
of `Z*_p(H)`. -/
theorem comap_zStar_of_isPiGroup_ker (f : G →* H) (hf : Function.Surjective f)
    (hker : IsPiGroup {p}ᶜ f.ker) : (zStar p H).comap f = zStar p G := by
  ext t
  rw [mem_comap, mem_zStar_iff, mem_zStar_iff, hf.forall]
  refine forall_congr' fun g ↦ ?_
  rw [← map_piCore_of_isPiGroup_ker f hf hker, ← map_inv, ← map_inv, ← map_mul, ← map_mul,
    ← map_mul, ← mem_comap, comap_map_eq_self (le_piCore hker)]

/-- If `N` is a normal subgroup of order prime to `p`, then the image of `t` in `G ⧸ N` lies in
`Z*_p(G ⧸ N)` iff `t ∈ Z*_p(G)`. -/
theorem mk_mem_zStar_quotient_iff (hp : p.Prime) {N : Subgroup G} [N.Normal]
    (hN : ¬ p ∣ Nat.card N) {t : G} : (t : G ⧸ N) ∈ zStar p (G ⧸ N) ↔ t ∈ zStar p G := by
  rw [← comap_zStar_of_isPiGroup_ker (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    (by rwa [QuotientGroup.ker_mk', isPiGroup_compl_singleton_iff hp]), mem_comap,
    QuotientGroup.mk'_apply]

/-- In a finite group, an element of `Z*_p(G)` lying in a subgroup `K` lies in `Z*_p(K)`. -/
theorem subgroupOf_zStar_le [Finite G] (K : Subgroup G) :
    (zStar p G).subgroupOf K ≤ zStar p K := by
  have hle : (piCore {p}ᶜ G).subgroupOf K ≤ piCore {p}ᶜ K :=
    le_piCore ((isPiGroup_piCore _ G).comap_of_ker_isPiGroup _ K.subtype
      (by rw [ker_subtype]; exact .of_bot))
  intro t ht
  rw [mem_subgroupOf, mem_zStar_iff] at ht
  exact mem_zStar_iff.mpr fun g ↦ hle (by simpa [mem_subgroupOf] using ht g)

end TauCeti

namespace IsPGroup

open TauCeti

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- In a finite `p`-group the `p'`-core is trivial, so `Z*_p(G)` is the centre. -/
theorem zStar_eq_center (hG : IsPGroup p G) : zStar p G = center G := by
  refine zStar_eq_center_of_piCore_eq_bot (eq_bot_of_card_eq _ ?_)
  refine ((hG.to_subgroup _).card_eq_or_dvd).resolve_right ?_
  exact (isPiGroup_compl_singleton_iff Fact.out).mp (isPiGroup_piCore _ G)

end IsPGroup
