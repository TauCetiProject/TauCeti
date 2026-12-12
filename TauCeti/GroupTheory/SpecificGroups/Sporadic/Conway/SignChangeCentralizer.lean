/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Frame
import TauCeti.GroupTheory.FixedPointFree

/-!
# Normal subgroups of `Co₁` meet the monomial subgroup

Let `E = 2¹²` be the group of sign changes `ε_c` of the Leech lattice `Λ ⊆ ℚ^(Fin 24)` at the
words `c` of the extended binary Golay code, a normal subgroup of the monomial subgroup
`N = 2¹² : M₂₄` of `Co₀ = Aut(Λ)`. This file shows that a nontrivial normal subgroup of
`Co₁ = Co₀ / {±1}` contains a nontrivial element of the image of `N`.

The argument has two steps.

* *Centralizers of large groups of sign changes are monomial.* Let `S` be a set of codewords that
  is the whole code or the complement of a coset of a subgroup of index two: the sum of two words
  outside `S` lies in `S`. If an isometry `g` of `Λ` commutes up to sign with `ε_c` for every `c`
  in `S`, then every such `ε_c` multiplies `g (4 e₀)` by a sign, so every `c` in `S` is constant
  on the support of `g (4 e₀)`. Any three coordinates of the Golay code are independent
  (`TauCeti.BinaryGolay.exists_mem_code_forall_apply_eq`), so there are codewords with values
  `(1, 0, 0)` and `(0, 0, 1)` on three given coordinates; neither is constant on them, and
  neither is their sum. Hence the support of `g (4 e₀)` has at most two elements, and a vector of
  norm `8` with this property is some `±4 eₘ`. So `g` fixes the frame class of `Λ / 2Λ` and lies
  in `N` (`TauCeti.Sporadic.Co0.mem_monomialSubgroup_of_forall_mul_eq_or`).
* *Some large group of sign changes has a fixed point.* The image of `E` in `Co₁` has exponent
  two, so by `Subgroup.exists_le_not_disjoint_centralizer` a nontrivial normal subgroup `K` of
  `Co₁` contains a nontrivial element centralized by a subgroup of that image which is the whole
  image or has index two in it. By the first step this element lies in the image of `N`.

Together with the fact that a normal subgroup of `Co₁` containing a nontrivial element of the
image of `N` is everything, this gives the simplicity of `Co₁`; that fact is not proved here.

## Main declarations

* `TauCeti.Sporadic.Co0.mem_monomialSubgroup_of_forall_mul_eq_or`: an isometry of the Leech
  lattice commuting up to sign with enough sign changes lies in the monomial subgroup.
* `TauCeti.Sporadic.Co1.centralizer_le_map_monomialSubgroup`: the centralizer in `Co₁` of a
  subgroup containing enough sign changes lies in the image of the monomial subgroup.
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
private theorem toAdd_apply_eq_of_mul_eq_or {g : Co0}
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
  have hzmod : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  exact hzmod _ _ ((key k hk).trans (key l hl).symm)

/-- **Isometries commuting up to sign with enough sign changes are monomial.** Let `S` be a set
of words of the extended binary Golay code such that the sum of two words outside `S` lies in
`S`. An isometry `g` of the Leech lattice such that, for every `c` in `S`, the sign change `ε_c`
satisfies `g ε_c = ε_c g` or `g ε_c = -ε_c g` lies in the monomial subgroup `2¹² : M₂₄`.

Every word of `S` is constant on the support of `g (4 e₀)`, which therefore has at most two
elements, so `g (4 e₀)` is some `±4 eₘ` and `g` fixes the frame class. -/
theorem mem_monomialSubgroup_of_forall_mul_eq_or {g : Co0}
    {S : Set (Multiplicative BinaryGolay.code.toAddSubgroup)}
    (hS : ∀ c d, c ∉ S → d ∉ S → c * d ∈ S)
    (hg : ∀ c ∈ S, g * signChangeHom c = signChangeHom c * g ∨
      g * signChangeHom c = Isometry.neg leechLattice * (signChangeHom c * g)) :
    g ∈ monomialSubgroup := by
  -- No three distinct coordinates of `g (4 e₀)` are nonzero.
  have h3 {j k l : Fin 24} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
      (hj : g (Pi.single 0 4) j ≠ 0) (hk : g (Pi.single 0 4) k ≠ 0)
      (hl : g (Pi.single 0 4) l ≠ 0) : False := by
    have hs : ({j, k, l} : Set (Fin 24)).ncard ≤ 7 :=
      (Set.ncard_eq_three.mpr ⟨j, k, l, hjk, hjl, hkl, rfl⟩).le.trans (by norm_num)
    obtain ⟨c, hc, hcv⟩ := BinaryGolay.exists_mem_code_forall_apply_eq hs (Pi.single j 1)
    obtain ⟨d, hd, hdv⟩ := BinaryGolay.exists_mem_code_forall_apply_eq hs (Pi.single l 1)
    have hcj : c j = 1 := by simpa using hcv j (by simp)
    have hck : c k = 0 := by simpa [hjk.symm] using hcv k (by simp)
    have hdj : d j = 0 := by simpa [hjl] using hdv j (by simp)
    have hdk : d k = 0 := by simpa [hkl] using hdv k (by simp)
    have hdl : d l = 1 := by simpa using hdv l (by simp)
    -- The words `c`, `d` and `c + d` take two values on `j`, `k`, `l`, so none of them is in `S`.
    have hcS : Multiplicative.ofAdd (⟨c, hc⟩ : BinaryGolay.code.toAddSubgroup) ∉ S := fun h ↦ by
      simpa [hcj, hck] using toAdd_apply_eq_of_mul_eq_or (hg _ h) hj hk
    have hdS : Multiplicative.ofAdd (⟨d, hd⟩ : BinaryGolay.code.toAddSubgroup) ∉ S := fun h ↦ by
      simpa [hdk, hdl] using toAdd_apply_eq_of_mul_eq_or (hg _ h) hk hl
    simpa [hcj, hck, hdj, hdk] using toAdd_apply_eq_of_mul_eq_or (hg _ (hS _ _ hcS hdS)) hj hk
  obtain ⟨i, j, h⟩ : ∃ i j : Fin 24, ∀ k, k ≠ i → k ≠ j → g (Pi.single 0 4) k = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨k₁, -, -, hk₁⟩ := hcon 0 0
    obtain ⟨k₂, hk₂₁, -, hk₂⟩ := hcon k₁ k₁
    obtain ⟨k₃, hk₃₁, hk₃₂, hk₃⟩ := hcon k₁ k₂
    exact h3 hk₂₁.symm hk₃₁.symm hk₃₂.symm hk₁ hk₂ hk₃
  have hnorm : g.carrierEquiv (leechFrameVector 0) ∈ leechLattice.vectorsOfNorm 8 := by
    rw [mem_vectorsOfNorm, Isometry.coe_carrierEquiv_apply, Isometry.norm_apply,
      norm_leechFrameVector]
  obtain ⟨m, hm⟩ := exists_eq_leechFrameVector_or_eq_neg_of_forall_apply_eq_zero hnorm
    (by simpa [coe_leechFrameVector] using h)
  rw [← reductionHom_apply_leechFrameClass_eq_iff, leechFrameClass_def,
    Isometry.reductionHom_apply_mk, ← leechFrameClass_def]
  exact (mem_vectorsOfNorm_and_mk_eq_leechFrameClass_iff.mpr ⟨m, hm⟩).2

end Co0

namespace Co1

/-- **Centralizers of large groups of sign changes in `Co₁` are monomial.** Let `F` be a subgroup
of `Co₁` such that the product of two sign changes at Golay codewords whose images lie outside `F`
has its image in `F`; for instance the image of the group `2¹²` of sign changes, or of a subgroup
of index two in it. Then the centralizer of `F` in `Co₁` lies in the image of the monomial
subgroup `2¹² : M₂₄`. -/
theorem centralizer_le_map_monomialSubgroup {F : Subgroup Co1}
    (hF : ∀ c d : Multiplicative BinaryGolay.code.toAddSubgroup,
      (Co0.signChangeHom c : Co1) ∉ F → (Co0.signChangeHom d : Co1) ∉ F →
        (Co0.signChangeHom (c * d) : Co1) ∈ F) :
    Subgroup.centralizer (F : Set Co1) ≤ Co0.monomialSubgroup.map (QuotientGroup.mk' _) := by
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨g, Co0.mem_monomialSubgroup_of_forall_mul_eq_or
    (S := {c | (Co0.signChangeHom c : Co1) ∈ F}) hF fun c hc ↦ ?_, rfl⟩
  -- Commuting in `Co₁` is commuting up to an element of `{±1}` in `Co₀`.
  have h := Subgroup.mem_centralizer_iff.mp hq _ hc
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, eq_comm, QuotientGroup.eq,
    Isometry.mem_zpowers_neg_iff] at h
  refine h.imp (fun h ↦ inv_mul_eq_one.mp h) fun h ↦ Isometry.ext fun x ↦ ?_
  have hx := congrArg (fun f : Co0 ↦ f x) (eq_mul_of_inv_mul_eq h)
  simp only [Isometry.mul_apply, Isometry.neg_apply, map_neg] at hx ⊢
  rw [hx, neg_neg]

/-- **Normal subgroups of `Co₁` meet the monomial subgroup.** A normal subgroup of `Co₁` that
meets the image of the monomial subgroup `2¹² : M₂₄` trivially is trivial.

The image of the group of sign changes has exponent two, so a nontrivial normal subgroup contains
a nontrivial element centralized by a subgroup of that image of index at most two
(`Subgroup.exists_le_not_disjoint_centralizer`), and such an element is monomial
(`TauCeti.Sporadic.Co1.centralizer_le_map_monomialSubgroup`). -/
theorem eq_bot_of_disjoint_map_monomialSubgroup {K : Subgroup Co1} [K.Normal]
    (h : Disjoint K (Co0.monomialSubgroup.map (QuotientGroup.mk' _))) : K = ⊥ := by
  by_contra hK
  have hsq (c : Multiplicative BinaryGolay.code.toAddSubgroup) : Co0.signChangeHom c ^ 2 = 1 := by
    refine Isometry.ext fun x ↦ funext fun i ↦ ?_
    rw [sq, Isometry.mul_apply]
    simp only [Co0.signChangeHom_apply, Isometry.one_apply]
    split_ifs <;> simp
  obtain ⟨F, -, hF, hEF⟩ := Subgroup.exists_le_not_disjoint_centralizer
    (E := ((QuotientGroup.mk' _).comp Co0.signChangeHom).range) (N := K) (by
      rintro _ ⟨c, rfl⟩
      rw [MonoidHom.comp_apply, ← map_pow, hsq, map_one]) hK
  exact hF (h.mono_right (centralizer_le_map_monomialSubgroup fun c d hc hd ↦ by
    simpa using hEF _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ hc hd))

end Co1

/-- **Normal subgroups of `Co₀` meet the monomial subgroup.** A normal subgroup of the isometry
group of the Leech lattice whose intersection with the monomial subgroup `2¹² : M₂₄` lies in
`{±1}` itself lies in `{±1}`. -/
theorem Co0.le_zpowers_neg_of_inf_monomialSubgroup_le {K : Subgroup Co0} [K.Normal]
    (h : K ⊓ Co0.monomialSubgroup ≤ Subgroup.zpowers (Isometry.neg leechLattice)) :
    K ≤ Subgroup.zpowers (Isometry.neg leechLattice) := by
  have : (K.map (QuotientGroup.mk' (Subgroup.zpowers (Isometry.neg leechLattice)))).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
  have hbot := Co1.eq_bot_of_disjoint_map_monomialSubgroup
    (K := K.map (QuotientGroup.mk' _)) (Subgroup.disjoint_def.mpr fun {q} hK hN ↦ by
      obtain ⟨k, hk, rfl⟩ := hK
      obtain ⟨n, hn, hkn⟩ := hN
      -- The elements `k` and `n` differ by `±1`, which is monomial.
      have hz : n⁻¹ * k ∈ Subgroup.zpowers (Isometry.neg leechLattice) :=
        QuotientGroup.eq.mp hkn
      have hkN : k ∈ Co0.monomialSubgroup := by
        have := mul_mem hn ((Subgroup.zpowers_le.mpr Co0.neg_mem_monomialSubgroup) hz)
        rwa [mul_inv_cancel_left] at this
      exact (QuotientGroup.eq_one_iff k).mpr (h ⟨hk, hkN⟩))
  rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot

end TauCeti.Sporadic
