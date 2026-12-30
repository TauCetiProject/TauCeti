/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.PartialFrobenius.Basic
public import TauCeti.AlgebraicGeometry.Shtuka.Global.PoleBound

/-!
# The partial Frobenius keeps bounds on the modifications

Let `X` be a separated smooth curve over a finite field `k`. The partial Frobenius sends a global
shtuka `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_{m + 1} ≅ E₀^τ` with legs `(x_i)` to `E₁ ⤳ ⋯ ⤳ E_{m + 1} ⤳ E₁^τ`. The legs
in the first block become `Frob_S ≫ x_i` and move to the last block. If the poles of `E₀ ⤳ E₁` are
bounded by `∑ b_i Γ_{x_i}`, then those of its Frobenius twist `E₀^τ ⤳ E₁^τ` are bounded by the
inverse image of this divisor under `Frob_S × id_X`, which is `∑ b_i Γ_{Frob_S ≫ x_i}`. So the
partial Frobenius keeps the multiplicities of the bounds at every leg.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.legsIdeal_rotateLegs_castSucc`,
  `TauCeti.AlgebraicGeometry.GlobalShtuka.legsIdeal_rotateLegs_last`: the ideals of the legs
  after the partial Frobenius;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.isPoleBounded.partialFrobenius`: the partial Frobenius
  keeps the bounds on the poles.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 3.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf
  (hasPolesBoundedBy_hom_inv_iff_of_iso restrictOpenHom restrictOpenHom_inv)

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {I : Type*} [Fintype I] {m n : ℕ} {ha : Nat.card k = p ^ a}

/-- After the partial Frobenius, the ideal of the legs in a block other than the last one is that of
the legs in the next block of the given shtuka. -/
@[simp]
theorem legsIdeal_rotateLegs_castSucc (l : (I → Fin (m + 1)) × (I → (S ⟶ Over.mk f)))
    (b : I → ℕ) (j : Fin m) :
    legsIdeal (rotateLegs ha l).1 (rotateLegs ha l).2 b j.castSucc =
      legsIdeal l.1 l.2 b j.succ := by
  simp only [legsIdeal_def]
  refine Finset.prod_congr ?_ fun i hi ↦ ?_
  · ext i
    simp [sub_eq_iff_eq_add, Fin.coeSucc_eq_succ]
  · have hi' : l.1 i ≠ 0 := by simp [(Finset.mem_filter.mp hi).2]
    simp [hi']

/-- After the partial Frobenius, the ideal of the legs in the last block is the inverse image under
`Frob_S × id_X` of the ideal of the legs in the first block of the given shtuka. -/
@[simp]
theorem legsIdeal_rotateLegs_last [IsSeparated f]
    (l : (I → Fin (m + 1)) × (I → (S ⟶ Over.mk f))) (b : I → ℕ) :
    legsIdeal (rotateLegs ha l).1 (rotateLegs ha l).2 b (Fin.last m) =
      (legsIdeal l.1 l.2 b 0).comap
        (Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha) := by
  rw [partialFrobenius_eq_baseChangeMap, ← legsIdeal_comp]
  simp only [legsIdeal_def]
  refine Finset.prod_congr ?_ fun i hi ↦ ?_
  · ext i
    simp [sub_eq_iff_eq_add, Fin.last_add_one]
  · simp [(Finset.mem_filter.mp hi).2]

/-- **The partial Frobenius keeps bounds on the poles**, with the same multiplicities at every leg:
if the poles of a global shtuka are bounded by `b` and `b'` at the legs `x_i`, those of its partial
Frobenius are bounded by `b` and `b'` at the legs `rotateLegs`, which are `Frob_S ≫ x_i` for `i` in
the first block and `x_i` for the others. -/
theorem isPoleBounded.partialFrobenius [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    {l : (I → Fin (m + 1)) × (I → (S ⟶ Over.mk f))} {b b' : I → ℕ}
    {E : GlobalShtuka ha l.1 n l.2} (hE : isPoleBounded b b' E) : isPoleBounded b b'
      ((GlobalShtuka.partialFrobenius (isPartialFrobeniusAdmissible_rotateLegs l)).obj E) := by
  have h : IsPartialFrobeniusAdmissible ha l.1 l.2 _ _ := isPartialFrobeniusAdmissible_rotateLegs l
  have hE' := ModificationChain.isPoleBounded_iff.mp (isPoleBounded_iff.mp hE)
  refine isPoleBounded_iff.mpr (ModificationChain.isPoleBounded_iff.mpr fun j ↦ ?_)
  -- In both cases the bundles match by unfolding the indices: `j.succ.castSucc` is
  -- `j.castSucc.succ`, and `Fin.castSucc 0` and `Fin.succ 0` are `0` and `1`.
  induction j using Fin.lastCases with
  | cast j =>
    rw [legsIdeal_rotateLegs_castSucc, legsIdeal_rotateLegs_castSucc]
    refine (hasPolesBoundedBy_hom_inv_iff_of_iso
      (ψ := asIso (restrictOpenHom (h.castSucc_le j) (E.chain.modification j.succ).hom)) _ _
      (partialFrobenius_obj_modification_castSucc h E j)).mpr ⟨(hE' j.succ).1.restrictOpenHom _, ?_⟩
    rw [asIso_inv, ← restrictOpenHom_inv, IsIso.Iso.inv_hom]
    exact (hE' j.succ).2.restrictOpenHom _
  | last =>
    have (b : I → ℕ) : IsIso ((legsIdeal l.1 l.2 b 0).pullbackSheafHom
        (Scheme.partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)) := by
      rw [partialFrobenius_eq_baseChangeMap]
      exact isIso_pullbackSheafHom_legsIdeal l.1 (qPowerFrobeniusOver k a ha S) l.2 b 0
    rw [legsIdeal_rotateLegs_last, legsIdeal_rotateLegs_last]
    -- Up to isomorphisms of bundles on `S × X`, the last modification is the Frobenius twist of the
    -- first modification of `E`.
    refine (hasPolesBoundedBy_hom_inv_iff_of_iso
      (ψ := asIso (Scheme.Hom.pullbackOpenHom _ h.last_le (E.chain.modification 0).hom))
      (partialFrobeniusCastSuccIso h E (Fin.last m) ≪≫ E.frobeniusIso.symm)
      (partialFrobeniusLastIso h E) ((partialFrobenius_obj_modification_last h E).trans
        ((congrArg (_ ≫ ·) (closingIso_hom E h.last_le)).trans
          (Functor.map_comp_assoc _ _ _ _).symm))).mpr ⟨(hE' 0).1.pullbackOpenHom _ _, ?_⟩
    rw [asIso_inv, ← Scheme.Hom.pullbackOpenHom_inv, IsIso.Iso.inv_hom]
    exact (hE' 0).2.pullbackOpenHom _ _

end TauCeti.AlgebraicGeometry.GlobalShtuka
