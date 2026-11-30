/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.Outer

/-!
# Non-descent of the based action of automorphisms on homomorphisms

Source automorphisms act on homomorphisms `ρ : G →* K` on the left by precomposition with the
inverse, `φ • ρ = ρ ∘ φ⁻¹` (`MonoidHom.instMulActionMulAut`). An inner automorphism `MulAut.conj g`
fixes `ρ` exactly when `ρ g` commutes with every value of `ρ`
(`MonoidHom.conj_smul_eq_self_iff`).

This gives the **non-descent theorem**: the action of `MulAut G` on `G →* K` factors through the
outer automorphism group `TauCeti.OuterAut G` exactly when the values of every homomorphism
`G → K` commute pairwise, that is, when every such homomorphism has commutative image
(`MonoidHom.forall_commute_iff_isMulCommutative_range`). In particular, for commutative `K` the
outer automorphism group acts on `G →* K` (the action on `H¹` with constant coefficients,
`MonoidHom.outerAutMulActionOfCommMonoid` in `TauCeti.GroupTheory.Automorphism.Outer`). The
check that the based action of `MulAut F₂` on `F₂ →* S₃` does not descend is in
`TauCeti.GroupTheory.Automorphism.NonDescent.Examples`.

## Main results

* `TauCeti.exists_outerAut_hom_perm_iff_commute`: **non-descent**; the action descends to
  `TauCeti.OuterAut G` exactly when the values of every homomorphism `G → K` commute pairwise.
* `TauCeti.not_exists_outerAut_hom_perm_of_not_commute`: a single homomorphism with
  noncommuting values obstructs descent.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), §1.1, Definition 1.1.1 and the paragraph after it.
-/

public section

namespace TauCeti

variable {G K : Type*} [Group G] [Monoid K]

/-- **Non-descent.** The based action `φ • ρ = ρ ∘ φ⁻¹` of `MulAut G` on `G →* K` factors
through the outer automorphism group exactly when the values of every homomorphism `G → K`
commute pairwise. -/
theorem exists_outerAut_hom_perm_iff_commute :
    (∃ a : OuterAut G →* Equiv.Perm (G →* K), ∀ (φ : MulAut G) (ρ : G →* K),
        a (OuterAut.mk φ) ρ = ρ.comp φ⁻¹.toMonoidHom) ↔
      ∀ (ρ : G →* K) (a b : G), Commute (ρ a) (ρ b) := by
  constructor
  · rintro ⟨a, ha⟩ ρ
    rw [← MonoidHom.forall_conj_smul_eq_self_iff]
    intro g
    simpa [OuterAut.mk_conj, MonoidHom.mulAut_smul_eq_comp_inv] using (ha (MulAut.conj g) ρ).symm
  · intro h
    refine ⟨QuotientGroup.lift _ (MulAction.toPermHom (MulAut G) (G →* K)) ?_, fun φ ρ ↦ ?_⟩
    · rintro _ ⟨g, rfl⟩
      ext ρ : 1
      exact (MonoidHom.forall_conj_smul_eq_self_iff ρ).mpr (h ρ) g
    · rw [OuterAut.mk, QuotientGroup.mk'_apply, QuotientGroup.lift_mk,
        MulAction.toPermHom_apply, MulAction.toPerm_apply, MonoidHom.mulAut_smul_eq_comp_inv]

/-- If some homomorphism `G → K` has noncommuting values, the based action of `MulAut G` on
`G →* K` does not factor through the outer automorphism group. -/
theorem not_exists_outerAut_hom_perm_of_not_commute {ρ : G →* K} {a b : G}
    (hab : ¬Commute (ρ a) (ρ b)) :
    ¬∃ f : OuterAut G →* Equiv.Perm (G →* K), ∀ (φ : MulAut G) (σ : G →* K),
        f (OuterAut.mk φ) σ = σ.comp φ⁻¹.toMonoidHom :=
  fun h ↦ hab (exists_outerAut_hom_perm_iff_commute.mp h ρ a b)

end TauCeti
