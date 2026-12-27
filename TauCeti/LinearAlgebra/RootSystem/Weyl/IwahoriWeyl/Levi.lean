/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Levi.Pairing
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.AlcoveShift
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NewtonPoint

/-!
# Alcoves and twisted norms for a standard Levi subgroup

Let `P` be a root datum with cocharacter lattice `N` and base `b`, and let `J` be a set of simple
roots. The Iwahori–Weyl group `N ⋊ W_J` of the standard Levi subgroup `M_J` embeds in the group
`N ⋊ W` of `P` (`RootPairing.Base.leviInclusion`). This file compares the shifts of the fundamental
alcoves and the translation parts of twisted norms along this embedding.

The fundamental alcove of `M_J` contains that of `P`. An element of `N ⋊ W_J` can preserve the
former and move the latter, so the lengths for `M_J` and for `P` differ.

## Main results

* `RootPairing.Base.alcoveShift_leviBase`: the shifts of the fundamental alcoves agree along the
  roots of `M_J`.
* `RootPairing.Base.sub_sum_mem_corootSpan_leviPairing`: the translation part of a twisted norm in
  `N ⋊ W_J`, modulo the coroot lattice of `M_J`.

## References

* U. Görtz, X. He and S. Nie, *P-alcoves and nonemptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, §3 (the Iwahori–Weyl group of a standard Levi
  subgroup).
-/

public section

open MonoidHom Set TauCeti

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} {J : Set b.support}

/-- **The shifts of the fundamental alcove for `M_J`** are the shifts for `P` along the roots of
`M_J`. -/
@[simp]
theorem alcoveShift_leviBase [Finite ι] (f : (b.leviPairing J).extendedAffineWeylGroup)
    (i : leviRoots P b J) :
    (b.leviBase J).alcoveShift f i = b.alcoveShift (b.leviInclusion J f) i := by
  classical
  simp only [alcoveShift_def, coe_weylGroupToPerm_symm_leviPairing, isPos_leviBase_iff,
    leviPairing_root', coe_leviInclusion]

/-- **The translation part of a twisted norm in a Levi subgroup.** Let `σ` be conjugation by `δ`,
which permutes the roots of the Levi subgroup of `J`. Let `f` be an element of the Iwahori–Weyl
group of this Levi subgroup, and let `n` be an admissible exponent for `f`, that is, `n ≠ 0` and
`σⁿ f = f`, and the `n`-th twisted norm of `f` is the translation by some `x`. Then `x` is the sum
of the translates `δⁱ (f 0)` for `i < n`, modulo the coroot lattice of the Levi subgroup. -/
theorem sub_sum_mem_corootSpan_leviPairing {δ : P.Aut}
    {σ : P.extendedAffineWeylGroup →* P.extendedAffineWeylGroup} {n : ℕ} {x : N}
    (hσ : ∀ f, σ f = P.conjExtendedAffineWeylGroup δ f)
    (hJ : ∀ i, δ.indexEquiv i ∈ leviRoots P b J ↔ i ∈ leviRoots P b J)
    {f : (b.leviPairing J).extendedAffineWeylGroup}
    (hf : P.extendedAffineWeylGroup.subtype.IsNormTranslation σ (b.leviInclusion J f) n x) :
    x - ∑ i ∈ Finset.range n, ((δ.coweightEquiv.symm : N →ₗ[ℤ] N) ^ i) (f.val 0) ∈
      (b.leviPairing J).corootSpan ℤ := by
  let τ := ((b.leviPairing J).conjExtendedAffineWeylGroup (leviAut hJ)).toMonoidHom
  have hτ (u) : τ u = (b.leviPairing J).conjExtendedAffineWeylGroup (leviAut hJ) u := rfl
  have h := twistedNorm_apply_zero_sub_sum_mem_corootSpan hτ f n
  have h0 : (τ.twistedNorm n f).val 0 = x := by
    rw [← coe_leviInclusion, map_twistedNorm (b.leviInclusion J) (τ' := σ) fun u ↦ by
      rw [hτ, hσ, leviInclusion_conjExtendedAffineWeylGroup],
      twistedNorm_eq_cocharacterTranslation hf]
    simp
  rwa [h0, coweightEquiv_leviAut] at h

end RootPairing.Base
