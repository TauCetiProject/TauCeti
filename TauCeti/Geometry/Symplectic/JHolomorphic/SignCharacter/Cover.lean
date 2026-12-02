/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.IndexNSmul
public import TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.TorusWeight
public import TauCeti.GroupTheory.Index.DomRestrict
public import TauCeti.LinearAlgebra.FreeModule.Int
public import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.CharP.Two

/-!
# The twist labels of the finite covers of a square-zero torus

In Taubes's count of embedded pseudoholomorphic curves, a square-zero torus `C` with
`Λ = H₁(C; ℤ)` carries the determinant signs `s χ` of its normal operator twisted by its sign
characters `χ : Λ → ℤ/2`, and from them the label `(σ, i) = (s 0, TauCeti.twistIndex s)` of its
local series `TauCeti.torusWeightSeries`. A finite connected cover `C'` of `C` is the torus with
`H₁(C'; ℤ) = H`, a subgroup of finite index of `Λ`, and the normal operator of `C'` is the
pullback of that of `C`. This file describes the signs and the label of `C'` in terms of those
of `C`.

**The signs of a cover.** The sections of the real line of a sign character `φ : H → ℤ/2` over
`C'` are, pushed forward to `C`, the sections of a flat real bundle of rank `[Λ : H]`, which
splits into the lines of the sign characters `χ` of `Λ` restricting to `φ` and into planes on
which the holonomy has nonreal eigenvalues. So the operator of `C'` twisted by `φ` splits as the
sum of the operators of `C` twisted by these `χ` and of operators commuting with a complex
structure, whose determinant sign is `+`. The signs that this splitting prescribes for `C'` are
therefore (`TauCeti.coverTwistSign`)

`s' φ = ∏ s χ`, over the sign characters `χ` of `Λ` with `χ|H = φ`,

which is `+` when `φ` is not a restriction
(`TauCeti.coverTwistSign_eq_one_of_forall_domRestrict_ne`). That the oriented determinant signs
of the twisted normal operators of `C'` are these products is an analytic statement not proved
here; at the level of kernels, the splitting is proved for double covers in
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DoubleCover`, and for covers of every
finite degree its consequence modulo `2`, for spaces of twisted maps, that the dimension for a
twist `φ` of the cover is the sum of those for the twists `χ` of `C` with `χ|H = φ`, in
`TauCeti.finrank_signTwisted_domRestrict_inf_modEq_finsum`. For the normal operator,
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.OddCover` states it only for the untwisted
operator of the cover (`φ = 0`).

**Covers of odd degree.** If `[Λ : H]` is odd, restriction is a bijection of sign characters
(`AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime`), so `s' (χ|H) = s χ`
(`TauCeti.coverTwistSign_domRestrict_of_odd_index`) and the cover has the label of `C`
(`TauCeti.twistIndex_coverTwistSign_of_odd_index`).

**Double covers.** For a nonzero sign character `ι` and `H = ker ι`, the characters restricting
like `χ` are `χ` and `χ + ι`, so `s' (χ|H) = s χ * s (χ + ι)`
(`TauCeti.coverTwistSign_ker_domRestrict`); in particular the untwisted sign of the double cover
is `s 0 * s ι` (`TauCeti.coverTwistSign_ker_zero`). On a torus the only nonzero sign character of
`ker ι` that is a restriction is `χ|H` for `χ ∉ {0, ι}`, so the double cover has twist index `1`
or `0` according as `s χ * s (χ + ι)` is `-1` or not
(`TauCeti.twistIndex_coverTwistSign_ker`). When no sign vanishes this is the parity of the twist
index of `C` corrected by the sign of `ι`
(`TauCeti.twistIndex_coverTwistSign_ker_of_ne_zero`).

**Period doubling.** Along a generic path of almost complex structures a torus `C` undergoes
period doubling when the sign `s ι` of one of its twisted operators changes, and a torus in
twice the class of `C`, near the double cover of `C` defined by `ι`, appears on one side. Taubes's
weights are unchanged because of the identities `TauCeti.torusWeightSeries_castSucc` and
`TauCeti.torusWeightSeries_succ`. In terms of the signs they read
`f_(C) = f_(C after the flip) · f_(C')(t ^ 2)`, where `C'` is the double cover defined by `ι` with
the signs `s'` of `C` before the flip (`TauCeti.torusWeightSeries_eq_mul_expand_coverTwistSign`).
This identity of power series is consistent with the torus born in twice the class carrying the
label of this double cover; that it does carry it would follow once the cover signs are
identified with the determinant signs of the cover, which is not proved here.

## Main definitions

* `TauCeti.coverTwistSign`: the signs of the sign characters of a finite cover.

## Main results

* `TauCeti.twistIndex_coverTwistSign_of_odd_index`: covers of odd degree keep the twist index.
* `TauCeti.coverTwistSign_ker_domRestrict`, `TauCeti.twistIndex_coverTwistSign_ker`: the signs
  and the twist index of a double cover.
* `TauCeti.torusWeightSeries_eq_mul_expand_coverTwistSign`: period doubling in terms of the signs.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

open Module PowerSeries

namespace TauCeti

variable {Λ : Type*} [AddCommGroup Λ]

/-- The **signs of a finite cover**. For a subgroup `H` of `Λ = H₁(C; ℤ)`, the `H₁` of a finite
cover `C'` of the torus `C`, and signs `s` on the sign characters of `C`, the sign of a sign
character `φ : H → ℤ/2` of `C'` is the product of the signs `s χ` of the sign characters `χ` of
`C` restricting to `φ`. This is the determinant sign that the splitting of the operator of `C'`
twisted by `φ`, pushed forward to `C`, prescribes: the twists by the `χ` contribute `s χ`, and
the remaining summands commute with a complex structure and contribute `+`. -/
noncomputable def coverTwistSign (H : AddSubgroup Λ) (s : (Λ →+ ZMod 2) → SignType)
    (φ : H →+ ZMod 2) : SignType :=
  ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.domRestrict H = φ}, s χ

theorem coverTwistSign_def (H : AddSubgroup Λ) (s : (Λ →+ ZMod 2) → SignType)
    (φ : H →+ ZMod 2) :
    coverTwistSign H s φ = ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.domRestrict H = φ}, s χ := (rfl)

/-- A sign character of the cover that is not the restriction of a sign character of `C` has sign
`+`. -/
theorem coverTwistSign_eq_one_of_forall_domRestrict_ne {H : AddSubgroup Λ} {φ : H →+ ZMod 2}
    (hφ : ∀ χ : Λ →+ ZMod 2, χ.domRestrict H ≠ φ) (s : (Λ →+ ZMod 2) → SignType) :
    coverTwistSign H s φ = 1 := by
  rw [coverTwistSign_def,
    Set.eq_empty_of_forall_notMem (s := {χ : Λ →+ ZMod 2 | χ.domRestrict H = φ}) hφ,
    finprod_mem_empty]

/-! ### Covers of odd degree -/

section Odd

variable {H : AddSubgroup Λ}

/-- On a cover of odd degree, the restriction of a sign character `χ` of `C` has the sign of `χ`:
it is the restriction of no other sign character. -/
@[simp]
theorem coverTwistSign_domRestrict_of_odd_index (hH : Odd H.index)
    (s : (Λ →+ ZMod 2) → SignType) (χ : Λ →+ ZMod 2) :
    coverTwistSign H s (χ.domRestrict H) = s χ := by
  have hinj := (AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime H
    (Nat.coprime_two_right.2 hH)).1
  rw [coverTwistSign_def, show {ψ : Λ →+ ZMod 2 | ψ.domRestrict H = χ.domRestrict H} = {χ} from
    Set.ext fun ψ ↦ hinj.eq_iff, finprod_mem_singleton]

/-- A cover of odd degree has the twist index of `C`. -/
@[simp]
theorem twistIndex_coverTwistSign_of_odd_index (hH : Odd H.index)
    (s : (Λ →+ ZMod 2) → SignType) : twistIndex (coverTwistSign H s) = twistIndex s := by
  have hbij := AddMonoidHom.domRestrictHom_zmod_bijective_of_coprime H
    (Nat.coprime_two_right.2 hH)
  rw [twistIndex_def, twistIndex_def]
  refine (Nat.card_congr ((Equiv.ofBijective _ hbij).subtypeEquiv fun χ ↦ ?_)).symm
  rw [Equiv.ofBijective_apply, ne_eq, ne_eq, map_eq_zero_iff _ hbij.1,
    AddMonoidHom.domRestrictHom_apply, coverTwistSign_domRestrict_of_odd_index hH]

end Odd

/-! ### Double covers -/

section Double

variable {ι : Λ →+ ZMod 2}

/-- On the double cover defined by a nonzero sign character `ι`, the restriction of a sign
character `χ` of `C` has the sign `s χ * s (χ + ι)`: the sign characters restricting like `χ` are
`χ` and `χ + ι`. -/
theorem coverTwistSign_ker_domRestrict (hι : ι ≠ 0) (s : (Λ →+ ZMod 2) → SignType)
    (χ : Λ →+ ZMod 2) : coverTwistSign ι.ker s (χ.domRestrict ι.ker) = s χ * s (χ + ι) := by
  have hset : {ψ : Λ →+ ZMod 2 | ψ.domRestrict ι.ker = χ.domRestrict ι.ker} = {χ, χ + ι} := by
    ext ψ
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, ← sub_eq_zero,
      ← AddMonoidHom.domRestrictHom_apply, ← AddMonoidHom.domRestrictHom_apply, ← map_sub,
      AddMonoidHom.domRestrictHom_apply, AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two hι,
      sub_eq_zero, sub_eq_iff_eq_add, add_comm ι]
  rw [coverTwistSign_def, hset, finprod_mem_pair (by simpa using hι)]

/-- The untwisted sign of the double cover defined by a nonzero sign character `ι` is
`s 0 * s ι`. -/
@[simp]
theorem coverTwistSign_ker_zero (hι : ι ≠ 0) (s : (Λ →+ ZMod 2) → SignType) :
    coverTwistSign ι.ker s 0 = s 0 * s ι := by
  simpa [show (0 : Λ →+ ZMod 2).domRestrict ι.ker = 0 by ext; simp] using
    coverTwistSign_ker_domRestrict hι s 0

variable [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **The twist index of a double cover of a torus.** On a lattice of rank two, let `ι` be a
nonzero sign character and `χ` one other than `0` and `ι`. The double cover defined by `ι` has
twist index `1` if `s χ * s (χ + ι) = -1` and `0` otherwise: its only nonzero sign character that
is a restriction is `χ|ker ι`, and the others have sign `+`. -/
theorem twistIndex_coverTwistSign_ker (h : finrank ℤ Λ = 2) (hι : ι ≠ 0) {χ : Λ →+ ZMod 2}
    (hχ₀ : χ ≠ 0) (hχι : χ ≠ ι) (s : (Λ →+ ZMod 2) → SignType) :
    twistIndex (coverTwistSign ι.ker s) = if s χ * s (χ + ι) = -1 then 1 else 0 := by
  have hχ : χ.domRestrict ι.ker ≠ 0 := by
    rw [Ne, AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two hι]
    tauto
  have key (φ : ι.ker →+ ZMod 2) : φ ≠ 0 ∧ coverTwistSign ι.ker s φ = -1 ↔
      φ = χ.domRestrict ι.ker ∧ s χ * s (χ + ι) = -1 := by
    by_cases hφ : ∃ ψ : Λ →+ ZMod 2, ψ.domRestrict ι.ker = φ
    · obtain ⟨ψ, rfl⟩ := hφ
      by_cases hψ : ψ.domRestrict ι.ker = 0
      · rw [hψ]
        simp [hχ.symm]
      -- The sign characters not vanishing on `ker ι` are `χ` and `χ + ι`.
      have hmem : ψ ∈ ({χ, χ + ι} : Set (Λ →+ ZMod 2)) := by
        rw [← setOf_domRestrict_ker_ne_zero_eq_of_finrank_eq_two h hι hχ]
        exact hψ
      rcases hmem with rfl | rfl
      · simp [hψ, coverTwistSign_ker_domRestrict hι]
      · rw [AddMonoidHom.domRestrict_ker_add_self] at hψ ⊢
        simp [hψ, coverTwistSign_ker_domRestrict hι]
    · rw [not_exists] at hφ
      have hφχ : φ ≠ χ.domRestrict ι.ker := fun h' ↦ hφ χ h'.symm
      simp [coverTwistSign_eq_one_of_forall_domRestrict_ne hφ, hφχ]
  rw [twistIndex_def, Nat.card_congr (Equiv.subtypeEquivRight key)]
  split_ifs with hs
  · simp [hs]
  · simp [hs]

/-- **The twist index of a double cover, from the label of the torus.** On a lattice of rank two
whose nonzero sign characters have nonvanishing signs, the double cover defined by a nonzero sign
character `ι` has twist index `(i + [s ι = -1]) % 2`, where `i` is the twist index of `C`. -/
theorem twistIndex_coverTwistSign_ker_of_ne_zero (h : finrank ℤ Λ = 2) (hι : ι ≠ 0)
    {s : (Λ →+ ZMod 2) → SignType} (hs : ∀ χ ≠ 0, s χ ≠ 0) :
    twistIndex (coverTwistSign ι.ker s) = (twistIndex s + if s ι = -1 then 1 else 0) % 2 := by
  obtain ⟨χ, hχ₀, hχι⟩ := exists_ne_zero_ne_of_finrank_eq_two h ι
  rw [twistIndex_coverTwistSign_ker h hι hχ₀ hχι, twistIndex_eq_of_finrank_eq_two h hι hχ₀ hχι]
  -- A case check over the three nonzero signs `s ι`, `s χ` and `s (χ + ι)`.
  have hχι' : χ + ι ≠ 0 := by
    rwa [Ne, add_eq_zero_iff_eq_of_charTwo (ZMod 2)]
  exact (by decide : ∀ a b c : SignType, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    (if b * c = -1 then 1 else 0) = ((if a = -1 then 1 else 0) + (if b = -1 then 1 else 0) +
      (if c = -1 then 1 else 0) + if a = -1 then 1 else 0) % 2)
    _ _ _ (hs ι hι) (hs χ hχ₀) (hs (χ + ι) hχι')

end Double

/-! ### Period doubling -/

section PeriodDoubling

variable [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ι : Λ →+ ZMod 2}

/-- **Period doubling in terms of the signs.** Let `C` be a torus with nonvanishing signs `s` on
its sign characters, and let `s'` be obtained from `s` by changing the sign of a nonzero sign
character `ι`. Then the local series of `C` before and after the change are related by

`f_(s 0, i(s)) = f_(s 0, i(s')) · f_(σ', i')(t ^ 2)`,

where `(σ', i')` is the label of the double cover of `C` defined by `ι`, computed from the signs
`s` before the change (`TauCeti.coverTwistSign`). This is `TauCeti.torusWeightSeries_castSucc` when
`s ι = +` and `TauCeti.torusWeightSeries_succ` when `s ι = -`. The identity is consistent with the
torus born in twice the class of `C` when `s ι` changes carrying the label of this double cover;
it would carry that label once the cover signs are identified with determinant signs. -/
theorem torusWeightSeries_eq_mul_expand_coverTwistSign [DecidableEq (Λ →+ ZMod 2)]
    (h : finrank ℤ Λ = 2)
    {s : (Λ →+ ZMod 2) → SignType} (hs : ∀ χ, s χ ≠ 0) (hι : ι ≠ 0) :
    torusWeightSeries (decide (s 0 = 1)) (twistLabel h s) =
      torusWeightSeries (decide (s 0 = 1)) (twistLabel h (Function.update s ι (-s ι))) *
        expand 2 two_ne_zero (torusWeightSeries (decide (coverTwistSign ι.ker s 0 = 1))
          (twistLabel ((AddSubgroup.finrank_eq_of_finiteIndex ι.ker).trans h)
            (coverTwistSign ι.ker s))) := by
  obtain ⟨χ, hχ₀, hχι⟩ := exists_ne_zero_ne_of_finrank_eq_two h ι
  have hχι' : χ + ι ≠ ι := by simpa using hχ₀
  -- The number of negative signs among `s χ` and `s (χ + ι)`, which `s ι` does not change.
  let j : Fin 3 := ⟨(if s χ = -1 then 1 else 0) + (if s (χ + ι) = -1 then 1 else 0), by
    split_ifs <;> simp⟩
  have hj : (j : ℕ) = (if s χ = -1 then 1 else 0) + (if s (χ + ι) = -1 then 1 else 0) := (rfl)
  have hlabel (t : (Λ →+ ZMod 2) → SignType) (ht : t χ = s χ) (ht' : t (χ + ι) = s (χ + ι)) :
      (twistLabel h t : ℕ) = (if t ι = -1 then 1 else 0) + j := by
    rw [val_twistLabel, twistIndex_eq_of_finrank_eq_two h hι hχ₀ hχι, ht, ht', hj, add_assoc]
  have hcover : twistLabel ((AddSubgroup.finrank_eq_of_finiteIndex ι.ker).trans h)
      (coverTwistSign ι.ker s) = (j % 2).castSucc := by
    refine Fin.ext ?_
    rw [val_twistLabel, twistIndex_coverTwistSign_ker h hι hχ₀ hχι, Fin.val_castSucc,
      Fin.val_mod, hj]
    -- A case check over the two nonzero signs `s χ` and `s (χ + ι)`.
    exact (by decide : ∀ b c : SignType, b ≠ 0 → c ≠ 0 → (if b * c = -1 then 1 else 0) =
      ((if b = -1 then 1 else 0) + (if c = -1 then 1 else 0)) % 2) _ _ (hs χ) (hs (χ + ι))
  have hs₀ := hs 0
  rw [hcover, coverTwistSign_ker_zero hι]
  rcases (by decide : ∀ a : SignType, a ≠ 0 → a = 1 ∨ a = -1) _ (hs ι) with hsι | hsι
  · -- `s ι = +`: the labels are `j` and `j + 1`.
    have h₁ : twistLabel h s = j.castSucc := Fin.ext <| by rw [hlabel s rfl rfl, hsι]; simp
    have h₂ : twistLabel h (Function.update s ι (-s ι)) = j.succ := Fin.ext <| by
      rw [hlabel _ (Function.update_of_ne hχι _ _) (Function.update_of_ne hχι' _ _)]
      simp [hsι, add_comm]
    rw [h₁, h₂, hsι, mul_one]
    exact torusWeightSeries_castSucc _ j
  · -- `s ι = -`: the labels are `j + 1` and `j`, and the double cover has the opposite sign.
    have h₁ : twistLabel h s = j.succ := Fin.ext <| by
      rw [hlabel s rfl rfl, hsι]
      simp [add_comm]
    have h₂ : twistLabel h (Function.update s ι (-s ι)) = j.castSucc := Fin.ext <| by
      rw [hlabel _ (Function.update_of_ne hχι _ _) (Function.update_of_ne hχι' _ _)]
      simp [hsι]
    have hσ : decide (s 0 * s ι = 1) = !decide (s 0 = 1) := by
      rw [hsι]
      generalize s 0 = a at hs₀
      revert a
      decide
    rw [h₁, h₂, hσ]
    exact torusWeightSeries_succ _ j

end PeriodDoubling

end TauCeti
