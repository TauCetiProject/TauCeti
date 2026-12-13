/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FixedPointFree
public import TauCeti.GroupTheory.Subgroup.Simple

/-!
# Simplicity from the centralizer of an involution

Let `z` be an involution of a finite group `G` with centralizer `C`, and suppose that there is a
conjugate `y` of `z` such that `z * y` is again a conjugate of `z`, so that `z`, `y` and `z * y`
are the involutions of a four-group. Then a normal subgroup of `G` that meets `C` trivially is
trivial (`Subgroup.eq_bot_of_disjoint_centralizer_of_isConj`), which is the first hypothesis of
the criterion `TauCeti.isSimpleGroup_of_normalClosure_eq_top_of_forall_exists_conj_notMem`. So `G`
is simple as soon as the conjugates of `C` generate `G` and no proper nontrivial normal subgroup
of `C` is closed under fusion in `G`
(`TauCeti.isSimpleGroup_of_normalClosure_centralizer_eq_top_of_isConj_mul`).

When the normal subgroups of `C` are known, the last condition is a finite check. The file states
the case in which they are `⊥`, `Z`, `Q` and `⊤`: it suffices that an element of `Z` has a
conjugate in `C` outside `Z`, and an element of `Q` a conjugate in `C` outside `Q`
(`TauCeti.isSimpleGroup_of_normalClosure_centralizer_eq_top_of_forall_normal_eq`).

This is the argument proving that the Monster is simple. There `z` is a `2B` involution, `C` is
its centralizer of shape `2^{1+24}.Co₁`, with `Z` its centre and `Q` its normal extraspecial
subgroup, and the conjugating elements are powers of the triality element. The normal subgroups
of such a group `C` are listed by `Subgroup.Normal.eq_bot_or_eq_or_eq_or_eq_top`. The criterion
also applies to the alternating group on five letters, with `z = (1 2)(3 4)`: its centralizer is a
four-group, whose three involutions are conjugate.

## Main results

* `TauCeti.isSimpleGroup_of_normalClosure_centralizer_eq_top_of_isConj_mul`: simplicity of a
  finite group from the centralizer of an involution in a four-group of conjugate involutions.
* `TauCeti.isSimpleGroup_of_normalClosure_centralizer_eq_top_of_forall_normal_eq`: the case of a
  centralizer whose normal subgroups are `⊥`, `Z`, `Q` and `⊤`.

## References

* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  Lemma 5.4 and Theorem 5.6.
* S. Carnahan, *Why do the symmetries of the monster vertex algebra form a finite simple group?*,
  arXiv:2206.15391, Theorem 4.12.
-/

public section

open Subgroup

namespace TauCeti

variable {G : Type*} [Group G] [Finite G] {z y : G}

/-- **Simplicity from the centralizer of an involution.** Let `z` be an involution of a nontrivial
finite group `G`, and `y` a conjugate of `z` such that `z * y` is also a conjugate of `z`. Suppose
that the conjugates of the centralizer `C` of `z` generate `G`, and that every proper nontrivial
normal subgroup `K` of `C` has an element with a `G`-conjugate that lies in `C` and not in `K`.
Then `G` is simple. -/
theorem isSimpleGroup_of_normalClosure_centralizer_eq_top_of_isConj_mul [Nontrivial G]
    (hz : z ^ 2 = 1) (hy : IsConj z y) (hzy : IsConj z (z * y))
    (hgen : normalClosure (centralizer {z} : Set G) = ⊤)
    (hfusion : ∀ (K : Subgroup (centralizer {z})) [K.Normal], K ≠ ⊥ → K ≠ ⊤ →
      ∃ k ∈ K, ∃ g : G, ∃ h : g * k * g⁻¹ ∈ centralizer {z},
        (⟨g * k * g⁻¹, h⟩ : centralizer {z}) ∉ K) :
    IsSimpleGroup G :=
  isSimpleGroup_of_normalClosure_eq_top_of_forall_exists_conj_notMem hgen
    (fun _ _ hN ↦ eq_bot_of_disjoint_centralizer_of_isConj hz (IsConj.refl z) hy hzy hN) hfusion

/-- **Simplicity from an involution centralizer with a normal series of length three.** Let `z`
be an involution of a finite group `G`, and `y` a conjugate of `z` such that `z * y` is also a
conjugate of `z`. Suppose that the conjugates of the centralizer `C` of `z` generate `G`, that the
normal subgroups of `C` are `⊥`, `Z`, `Q` and `⊤`, that some element of `Z` has a `G`-conjugate
in `C` outside `Z`, and that some element of `Q` has a `G`-conjugate in `C` outside `Q`. Then `G`
is simple. -/
theorem isSimpleGroup_of_normalClosure_centralizer_eq_top_of_forall_normal_eq
    {Z Q : Subgroup (centralizer {z})} (hz : z ^ 2 = 1) (hy : IsConj z y)
    (hzy : IsConj z (z * y)) (hgen : normalClosure (centralizer {z} : Set G) = ⊤)
    (hnormal : ∀ (K : Subgroup (centralizer {z})) [K.Normal], K = ⊥ ∨ K = Z ∨ K = Q ∨ K = ⊤)
    (hZ : ∃ k ∈ Z, ∃ g : G, ∃ h : g * k * g⁻¹ ∈ centralizer {z},
      (⟨g * k * g⁻¹, h⟩ : centralizer {z}) ∉ Z)
    (hQ : ∃ k ∈ Q, ∃ g : G, ∃ h : g * k * g⁻¹ ∈ centralizer {z},
      (⟨g * k * g⁻¹, h⟩ : centralizer {z}) ∉ Q) :
    IsSimpleGroup G := by
  -- The element of `Z` with a conjugate outside `Z` is not the identity, so `G` is nontrivial.
  have : Nontrivial G := by
    obtain ⟨k, -, g, h, hg⟩ := hZ
    refine ⟨⟨k, 1, fun hk1 ↦ hg ?_⟩⟩
    have h1 : (⟨g * k * g⁻¹, h⟩ : centralizer {z}) = 1 :=
      Subtype.ext (by simp only [hk1, mul_one, mul_inv_cancel, coe_one])
    rw [h1]
    exact Z.one_mem
  refine isSimpleGroup_of_normalClosure_centralizer_eq_top_of_isConj_mul hz hy hzy hgen
    fun K _ hK hK' ↦ ?_
  obtain rfl | rfl | h := (hnormal K).resolve_left hK
  exacts [hZ, hQ, absurd h hK']

end TauCeti
