/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.FaithfulHilbert90
import Mathlib.GroupTheory.NoncommCoprod
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.GroupTheory.GroupAction.Involution

/-!
# Equivariant families of units that change sign: a-data

Let a finite group `G` act faithfully on a field `E` by ring automorphisms, and act on a set `R`
with a free involution `α ↦ -α` that commutes with the action, such as the roots of a maximal
torus with the action of a finite Galois group. There is then a family of units `a : R → Eˣ` with
`a (σ • α) = σ • a α` and `a (-α) = -a α`. For `σ` that sends `α` to `-α` the second rule asks
`σ • a α = -a α`; Hilbert 90 for the stabilizer of the pair `{α, -α}` gives such an `a α`, and the
existence of equivariant maps (`MulAction.nonempty_mulActionHom_iff`) extends the choices along
the orbits.

## Main results

* `Function.Involutive.exists_apply_smul_eq_and_apply_neg_eq`: an equivariant family of units on
  a set with a free involution that changes sign under the involution.

## References

* R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278
  (1987), §2.2 (a-data).
-/

public section

namespace TauCeti

/- A group acting on a field acts on its units through Mathlib's
`Units.mulDistribMulActionRight`, which is not a global instance. -/
attribute [local instance] Units.mulDistribMulActionRight

variable {G E : Type*} [Group G] [Field E] [MulSemiringAction G E] [FaithfulSMul G E]

open _root_.MulAction MulSemiringAction in
/-- **Equivariant odd families of units.** Let a finite group `G` act faithfully on a field `E`
by ring automorphisms, and act on a set `R`. Let `neg` be an involution of `R` without fixed
points that commutes with the action. Then there is `a : R → Eˣ` with `a (σ • α) = σ • a α` and
`a (neg α) = -a α`. For the roots of a maximal torus this is the existence of a-data. -/
theorem _root_.Function.Involutive.exists_apply_smul_eq_and_apply_neg_eq [Finite G] {R : Type*}
    [MulAction G R] {neg : R → R} (hneg : Function.Involutive neg)
    (hcomm : ∀ (σ : G) α, neg (σ • α) = σ • neg α)
    (hfix : ∀ α, neg α ≠ α) :
    ∃ a : R → Eˣ, (∀ (σ : G) α, a (σ • α) = σ • a α) ∧ ∀ α, a (neg α) = -a α := by
  let ψ : ℤˣ →* Eˣ := Units.map (Int.castRingHom E).toMonoidHom
  have hψ (σ : G) (u : ℤˣ) : σ • ψ u = ψ u := Units.ext (map_intCast (toRingHom G E σ) u)
  have hψneg : ψ (-1) = -1 := Units.ext (by simp [ψ]) -- so that later steps do not unfold `ψ`
  let _ : MulAction (G × ℤˣ) R := compHom R <| (toPermHom G R).noncommCoprod hneg.toPermHom
    fun σ ↦ hneg.commute_toPermHom _ (hcomm σ)
  let _ : MulAction (G × ℤˣ) Eˣ := compHom Eˣ <| (toPermHom G Eˣ).noncommCoprod
    ((toPermHom Eˣ Eˣ).comp ψ) fun σ u ↦
      Equiv.Perm.commute_iff_functionCommute.2 fun y ↦ by simp [smul_mul', hψ]
  have hR (g : G × ℤˣ) (β : R) : g • β = g.1 • hneg.toPermHom g.2 β := by simp [compHom_smul_def]
  have hE (g : G × ℤˣ) (y : Eˣ) : g • y = g.1 • (ψ g.2 * y) := by simp [compHom_smul_def]
  obtain ⟨f⟩ := (MulAction.nonempty_mulActionHom_iff (G := G × ℤˣ) (Y := Eˣ)).2 fun (α : R) ↦ by
    have hinj : Function.Injective ((MonoidHom.fst G ℤˣ).comp (stabilizer (G × ℤˣ) α).subtype) :=
      fun h k h1 ↦ by
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_fst] at h1
        have h2 := (mem_stabilizer_iff.1 h.property).trans (mem_stabilizer_iff.1 k.property).symm
        rw [hR, hR, h1, smul_left_cancel_iff] at h2
        exact Subtype.ext (Prod.ext h1 (hneg.toPermHom_apply_left_injective α (hfix α) h2))
    obtain ⟨x, hx⟩ := MonoidHom.exists_smul_eq_mul_of_injective _ hinj
      ((ψ.comp (MonoidHom.snd G ℤˣ)).comp (stabilizer (G × ℤˣ) α).subtype) fun _ _ ↦ hψ _ _
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.coe_fst, MonoidHom.coe_snd,
      Subtype.forall] at hx
    exact ⟨x, fun g hg ↦ by simp [hE, smul_mul', hψ, hx g hg, ← mul_assoc, ← map_mul]⟩
  exact ⟨f, fun σ α ↦ by simpa [hR, hE] using map_smul f ((σ, 1) : G × ℤˣ) α,
    fun α ↦ by simpa [hR, hE, hψneg] using map_smul f ((1, -1) : G × ℤˣ) α⟩

end TauCeti
