/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Frame
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.FixedPointFree

/-!
# Normal subgroups of `Co₁` meet the monomial subgroup

Let `E = 2¹²` be the group of sign changes `ε_c` of the Leech lattice `Λ ⊆ ℚ^(Fin 24)` at the
words `c` of the extended binary Golay code, a normal subgroup of the monomial subgroup
`N = 2¹² : M₂₄` of `Co₀ = Aut(Λ)`. This file shows that a nontrivial normal subgroup of
`Co₁ = Co₀ / {±1}` contains a nontrivial element of the image of `N`.

The argument has two steps.

* *Centralizers of large groups of sign changes are monomial.* Let `S` be a set of codewords such
  that the sum of two words outside `S` lies in `S`; for instance the whole code, or a subgroup of
  index two in it. If an isometry `g` of `Λ` commutes up to sign with `ε_c` for every `c` in `S`,
  then every such `ε_c` multiplies `g (4 e₀)` by a sign, so every `c` in `S` is constant on the
  support of `g (4 e₀)`. Any three coordinates of the Golay code are independent
  (`TauCeti.BinaryGolay.puncture_code_eq_top`), so there are codewords with values `(1, 0, 0)`
  and `(0, 0, 1)` on three given coordinates; neither is constant on them, and neither is their
  sum. Hence the support of `g (4 e₀)` has at most two elements, and a vector of norm `8` with
  this property is some `±4 eₘ`. So `g` fixes the frame class of `Λ / 2Λ` and lies in `N`
  (`TauCeti.Sporadic.Co0.mem_monomialSubgroup_of_forall_mul_signChangeHom_eq_or_eq_neg_mul`).
* *Some large group of sign changes has a fixed point.* The image of `E` in `Co₁` has exponent
  two, so by `Subgroup.exists_le_and_not_disjoint_centralizer_and_relIndex_dvd_two` a nontrivial
  normal subgroup `K` of `Co₁` contains a nontrivial element centralized by a subgroup of that
  image which is the whole image or has index two in it. By the first step this element lies in
  the image of `N`.

Together with the fact that a normal subgroup of `Co₁` containing a nontrivial element of the
image of `N` is everything, this gives the simplicity of `Co₁`; that fact is not proved here.

## Main declarations

* `TauCeti.Sporadic.Co0.mem_monomialSubgroup_of_forall_mul_signChangeHom_eq_or_eq_neg_mul`: an
  isometry of the Leech lattice commuting up to sign with enough sign changes lies in the monomial
  subgroup.
* `TauCeti.Sporadic.Co1.centralizer_le_map_monomialSubgroup`: the centralizer in `Co₁` of a
  subgroup containing the sign changes of a subgroup of index at most two of the Golay code lies
  in the image of the monomial subgroup.
* `TauCeti.Sporadic.Co1.eq_bot_of_disjoint_map_monomialSubgroup`: a normal subgroup of `Co₁`
  meeting the image of the monomial subgroup trivially is trivial.
* `TauCeti.Sporadic.Co0.le_zpowers_neg_of_inf_monomialSubgroup_le`: a normal subgroup of `Co₀`
  meeting the monomial subgroup inside `{±1}` lies in `{±1}`.

## References

* J. H. Conway, *A group of order 8,315,553,613,086,720,000*, Bull. London Math. Soc. **1**
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 10, §3.
* D. Gorenstein, *Finite Groups*, Chapter 10, §1 (involutions acting without fixed points).
-/

public section

namespace TauCeti.Sporadic

open IntegralLattice

namespace Co0

/-- If an isometry `g` of the Leech lattice commutes up to sign with the sign change at a Golay
codeword `c`, then `c` is constant on the support of `g (4 e₀)`: the sign change multiplies
`4 e₀`, hence `g (4 e₀)`, by a sign. -/
private theorem toAdd_apply_eq_of_mul_signChangeHom_eq_or_eq_neg_mul {g : Co0}
    {c : Multiplicative BinaryGolay.code.toAddSubgroup}
    (hg : g * signChangeHom c = signChangeHom c * g ∨
      g * signChangeHom c = Isometry.neg leechLattice * (signChangeHom c * g)) {k l : Fin 24}
    (hk : g (Pi.single 0 4) k ≠ 0) (hl : g (Pi.single 0 4) l ≠ 0) :
    (c.toAdd : Fin 24 → ZMod 2) k = (c.toAdd : Fin 24 → ZMod 2) l := by
  obtain ⟨s, hs⟩ : ∃ s : ℚ, signChangeHom c (Pi.single 0 4) = s • (Pi.single 0 4 : Fin 24 → ℚ) := by
    by_cases h : (c.toAdd : Fin 24 → ZMod 2) 0 = 0
    · exact ⟨1, funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi, h]⟩
    · exact ⟨-1, funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi, h]⟩
  obtain ⟨t, ht⟩ : ∃ t : ℚ, ∀ i,
      signChangeHom c (g (Pi.single 0 4)) i = t * g (Pi.single 0 4) i := by
    rcases hg with h | h
    · refine ⟨s, fun i ↦ ?_⟩
      have hi := congrArg (fun f : Co0 ↦ f (Pi.single 0 4) i) h
      simp only [Isometry.mul_apply, hs, map_smul, Pi.smul_apply, smul_eq_mul] at hi
      exact hi.symm
    · refine ⟨-s, fun i ↦ ?_⟩
      have hi := congrArg (fun f : Co0 ↦ f (Pi.single 0 4) i) h
      simp only [Isometry.mul_apply, Isometry.neg_apply, hs, map_smul, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul] at hi
      linarith
  have key (i : Fin 24) (hi : g (Pi.single 0 4) i ≠ 0) :
      (c.toAdd : Fin 24 → ZMod 2) i = 0 ↔ t = 1 := by
    have h := ht i
    rw [signChangeHom_apply] at h
    split_ifs at h with hc
    · exact iff_of_true hc (mul_right_cancel₀ hi (by rw [one_mul, ← h]))
    · exact iff_of_false hc fun h1 ↦ hi (by rw [h1] at h; linarith)
  refine ZMod.val_injective 2 ?_
  rw [ZMod.val_eq_ite_mod_two, ZMod.val_eq_ite_mod_two]
  exact if_congr (not_congr ((key k hk).trans (key l hl).symm)) rfl rfl

/-- If an isometry `g` of the Leech lattice commutes up to sign with the sign changes at the words
of a set `S` of Golay codewords such that the sum of two words outside `S` lies in `S`, then
`g (4 e₀)` has at most two nonzero coordinates: three coordinates are separated by two codewords
that, like their sum, are not constant on them. -/
private theorem apply_single_eq_zero_of_forall_mul_signChangeHom_eq_or_eq_neg_mul {g : Co0}
    {S : Set (Multiplicative BinaryGolay.code.toAddSubgroup)}
    (hS : ∀ c d, c ∉ S → d ∉ S → c * d ∈ S)
    (hg : ∀ c ∈ S, g * signChangeHom c = signChangeHom c * g ∨
      g * signChangeHom c = Isometry.neg leechLattice * (signChangeHom c * g))
    {j k l : Fin 24} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hj : g (Pi.single 0 4) j ≠ 0) (hk : g (Pi.single 0 4) k ≠ 0) :
    g (Pi.single 0 4) l = 0 := by
  by_contra hl
  -- Some codewords `c` and `d` take the values `(1, 0, 0)` and `(0, 0, 1)` at `j`, `k`, `l`.
  have hs : ({j, k, l} : Set (Fin 24)).ncard ≤ 7 :=
    (Set.ncard_eq_three.mpr ⟨j, k, l, hjk, hjl, hkl, rfl⟩).le.trans (by norm_num)
  have hw (v : ({j, k, l} : Set (Fin 24)) → ZMod 2) :
      ∃ c ∈ BinaryGolay.code, ∀ i : ({j, k, l} : Set (Fin 24)), c i = v i :=
    mem_puncture.mp (BinaryGolay.puncture_code_eq_top hs ▸ Submodule.mem_top)
  obtain ⟨c, hc, hcv⟩ := hw fun i ↦ (Pi.single j 1 : Fin 24 → ZMod 2) i
  obtain ⟨d, hd, hdv⟩ := hw fun i ↦ (Pi.single l 1 : Fin 24 → ZMod 2) i
  have hj' : j ∈ ({j, k, l} : Set (Fin 24)) := Set.mem_insert j _
  have hk' : k ∈ ({j, k, l} : Set (Fin 24)) := Set.mem_insert_of_mem j (Set.mem_insert k _)
  have hcj : c j = 1 := by rw [hcv ⟨j, hj'⟩, Pi.single_eq_same]
  have hck : c k = 0 := by rw [hcv ⟨k, hk'⟩, Pi.single_eq_of_ne hjk.symm]
  have hdj : d j = 0 := by rw [hdv ⟨j, hj'⟩, Pi.single_eq_of_ne hjl]
  have hdk : d k = 0 := by rw [hdv ⟨k, hk'⟩, Pi.single_eq_of_ne hkl]
  have hdl : d l = 1 := by
    rw [hdv ⟨l, Set.mem_insert_of_mem j (Set.mem_insert_of_mem k rfl)⟩, Pi.single_eq_same]
  -- The words `c`, `d` and `c + d` take two values on `j`, `k`, `l`, so none of them is in `S`.
  have hcS : Multiplicative.ofAdd (⟨c, hc⟩ : BinaryGolay.code.toAddSubgroup) ∉ S := fun h ↦ by
    simpa only [toAdd_ofAdd, AddSubgroup.coe_mk, hcj, hck, one_ne_zero] using
      toAdd_apply_eq_of_mul_signChangeHom_eq_or_eq_neg_mul (hg _ h) hj hk
  have hdS : Multiplicative.ofAdd (⟨d, hd⟩ : BinaryGolay.code.toAddSubgroup) ∉ S := fun h ↦ by
    simpa only [toAdd_ofAdd, AddSubgroup.coe_mk, hdk, hdl, zero_ne_one] using
      toAdd_apply_eq_of_mul_signChangeHom_eq_or_eq_neg_mul (hg _ h) hk hl
  simpa only [toAdd_mul, toAdd_ofAdd, AddSubgroup.coe_add, AddSubgroup.coe_mk, Pi.add_apply,
    hcj, hck, hdj, hdk, add_zero, one_ne_zero] using
    toAdd_apply_eq_of_mul_signChangeHom_eq_or_eq_neg_mul (hg _ (hS _ _ hcS hdS)) hj hk

/-- **Isometries commuting up to sign with enough sign changes are monomial.** Let `S` be a set
of words of the extended binary Golay code such that the sum of two words outside `S` lies in
`S`; for instance the whole code, or a subgroup of index two in it. An isometry `g` of the Leech
lattice such that, for every `c` in `S`, the sign change `ε_c` satisfies `g ε_c = ε_c g` or
`g ε_c = -ε_c g` lies in the monomial subgroup `2¹² : M₂₄`.

Every word of `S` is constant on the support of `g (4 e₀)`, which therefore has at most two
elements, so `g (4 e₀)` is some `±4 eₘ` and `g` fixes the frame class. -/
theorem mem_monomialSubgroup_of_forall_mul_signChangeHom_eq_or_eq_neg_mul {g : Co0}
    {S : Set (Multiplicative BinaryGolay.code.toAddSubgroup)}
    (hS : ∀ c d, c ∉ S → d ∉ S → c * d ∈ S)
    (hg : ∀ c ∈ S, g * signChangeHom c = signChangeHom c * g ∨
      g * signChangeHom c = Isometry.neg leechLattice * (signChangeHom c * g)) :
    g ∈ monomialSubgroup := by
  -- No three distinct coordinates of `g (4 e₀)` are nonzero.
  obtain ⟨i, j, h⟩ : ∃ i j : Fin 24, ∀ k, k ≠ i → k ≠ j → g (Pi.single 0 4) k = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨k₁, -, -, hk₁⟩ := hcon 0 0
    obtain ⟨k₂, hk₂₁, -, hk₂⟩ := hcon k₁ k₁
    obtain ⟨k₃, hk₃₁, hk₃₂, hk₃⟩ := hcon k₁ k₂
    exact hk₃ (apply_single_eq_zero_of_forall_mul_signChangeHom_eq_or_eq_neg_mul hS hg
      hk₂₁.symm hk₃₁.symm hk₃₂.symm hk₁ hk₂)
  have hnorm : g.carrierEquiv (leechFrameVector 0) ∈ leechLattice.vectorsOfNorm 8 := by
    rw [mem_vectorsOfNorm, Isometry.coe_carrierEquiv_apply, Isometry.norm_apply,
      norm_leechFrameVector]
  obtain ⟨m, hm⟩ := exists_eq_leechFrameVector_or_eq_neg_of_forall_apply_eq_zero hnorm
    (by simpa [coe_leechFrameVector] using h)
  -- The image `±4 eₘ` of the frame vector `4 e₀` represents the frame class.
  have hclass := (mem_vectorsOfNorm_and_mk_eq_leechFrameClass_iff.mpr ⟨m, hm⟩).2
  rw [← Isometry.reductionHom_apply_mk, mk_leechFrameVector] at hclass
  exact (reductionHom_apply_leechFrameClass_eq_iff g).mp hclass

end Co0

namespace Co1

/-- **Centralizers of large groups of sign changes in `Co₁` are monomial.** Let `F` be a subgroup
of `Co₁` that contains the image of the group `2¹²` of sign changes at Golay codewords, or meets
that image in a subgroup of index two. Then the centralizer of `F` in `Co₁` lies in the image of
the monomial subgroup `2¹² : M₂₄`. -/
theorem centralizer_le_map_monomialSubgroup {F : Subgroup Co1}
    (hF : F.relIndex (Co0.signChangeHom.range.map (QuotientGroup.mk' _)) ∣ 2) :
    Subgroup.centralizer (F : Set Co1) ≤ Co0.monomialSubgroup.map (QuotientGroup.mk' _) := by
  -- The codewords whose sign change has its image in `F` form a subgroup of index at most two.
  have hS : (F.comap ((QuotientGroup.mk' _).comp Co0.signChangeHom)).index ∣ 2 := by
    rwa [Subgroup.index_comap, ← MonoidHom.map_range]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨g, Co0.mem_monomialSubgroup_of_forall_mul_signChangeHom_eq_or_eq_neg_mul
    (S := F.comap ((QuotientGroup.mk' _).comp Co0.signChangeHom)) (fun c d hc hd ↦ ?_)
    fun c hc ↦ ?_, rfl⟩
  · rcases (Nat.dvd_prime Nat.prime_two).mp hS with h1 | h2
    · exact absurd (Subgroup.index_eq_one.mp h1 ▸ Subgroup.mem_top c) hc
    · exact (Subgroup.mul_mem_iff_of_index_two h2).mpr (iff_of_false hc hd)
  -- Commuting in `Co₁` is commuting up to an element of `{±1}` in `Co₀`.
  · have h := (Subgroup.mem_centralizer_iff.mp hq _ (Subgroup.mem_comap.mp hc)).symm
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem, Isometry.mem_zpowers_neg_iff] at h
    exact h.imp div_eq_one.mp div_eq_iff_eq_mul.mp

/-- **Normal subgroups of `Co₁` meet the monomial subgroup.** A normal subgroup of `Co₁` that
meets the image of the monomial subgroup `2¹² : M₂₄` trivially is trivial.

The image of the group of sign changes has exponent two, so a nontrivial normal subgroup contains
a nontrivial element centralized by a subgroup of that image of index at most two
(`Subgroup.exists_le_and_not_disjoint_centralizer_and_relIndex_dvd_two`), and such an element is
monomial (`TauCeti.Sporadic.Co1.centralizer_le_map_monomialSubgroup`). -/
theorem eq_bot_of_disjoint_map_monomialSubgroup {K : Subgroup Co1} [K.Normal]
    (h : Disjoint K (Co0.monomialSubgroup.map (QuotientGroup.mk' _))) : K = ⊥ := by
  by_contra hK
  obtain ⟨F, -, hF, hEF⟩ := Subgroup.exists_le_and_not_disjoint_centralizer_and_relIndex_dvd_two
    (E := Co0.signChangeHom.range.map (QuotientGroup.mk' _)) (N := K) (by
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      rw [← map_pow, Co0.signChangeHom_sq, map_one]) Subgroup.le_normalizer_of_normal hK
  exact hF (h.mono_right (centralizer_le_map_monomialSubgroup hEF))

end Co1

/-- **Normal subgroups of `Co₀` meet the monomial subgroup.** A normal subgroup of the isometry
group of the Leech lattice whose intersection with the monomial subgroup `2¹² : M₂₄` lies in
`{±1}` itself lies in `{±1}`. -/
theorem Co0.le_zpowers_neg_of_inf_monomialSubgroup_le {K : Subgroup Co0} [K.Normal]
    (h : K ⊓ Co0.monomialSubgroup ≤ Subgroup.zpowers (Isometry.neg leechLattice)) :
    K ≤ Subgroup.zpowers (Isometry.neg leechLattice) := by
  have : (K.map (QuotientGroup.mk' (Subgroup.zpowers (Isometry.neg leechLattice)))).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
  -- The kernel `{±1}` of the projection to `Co₁` lies in the monomial subgroup.
  have hker : (QuotientGroup.mk' (Subgroup.zpowers (Isometry.neg leechLattice))).ker ≤
      Co0.monomialSubgroup := by
    rw [QuotientGroup.ker_mk']
    exact Subgroup.zpowers_le.mpr Co0.neg_mem_monomialSubgroup
  have hbot := Co1.eq_bot_of_disjoint_map_monomialSubgroup
    (K := K.map (QuotientGroup.mk' _)) (Subgroup.disjoint_def.mpr fun {q} hK hN ↦ by
      obtain ⟨k, hk, rfl⟩ := hK
      rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self hker] at hN
      exact (QuotientGroup.eq_one_iff k).mpr (h ⟨hk, hN⟩))
  rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot

end TauCeti.Sporadic
