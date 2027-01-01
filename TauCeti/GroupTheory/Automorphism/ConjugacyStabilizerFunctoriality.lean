/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic.Group
public import TauCeti.GroupTheory.Automorphism.ConjugacyStabilizer

/-!
# Functoriality of the conjugacy-class stabilizer

For a homomorphism `φ : G →* H`, `φ.conjClassStabilizer` is the subgroup of `MulAut G` consisting
of automorphisms `γ` with `φ ∘ γ = c_h ∘ φ` for some `h : H`. This file records its functoriality:

* if `φ = f ∘ ψ` for a homomorphism `f : H' →* H`, then
  `ψ.conjClassStabilizer ≤ φ.conjClassStabilizer`;
* `conjClassStabilizer` is invariant under postcomposition with an isomorphism `H ≃* H'`, hence
  under postcomposition with an inner automorphism of `H`;
* it depends only on the conjugacy class of the homomorphism.

These results are the general group-theoretic support for the finite-orbit and Prym-stabilizer
statements of `MappingClassGroupsAndCanonicalRepresentations` §6.1; they are independent of the
Prym isotypic subspaces and of Putman–Wieland.

## Main results

* `MonoidHom.conjClassStabilizer_le_of_comp`: monotonicity under factoring the quotient.
* `MonoidHom.conjClassStabilizer_comp_mulEquiv`: invariance under target isomorphism.
* `MonoidHom.conjClassStabilizer_comp_inner`: invariance under target conjugation.
* `MonoidHom.conjClassStabilizer_congr`: dependence only on the conjugacy class.
-/

public section

noncomputable section

namespace MonoidHom

variable {G H H' : Type*} [Group G] [Group H] [Group H']

/-- **Monotonicity of the conjugacy-class stabilizer under factoring the quotient.** If
`φ = f ∘ ψ : G →* H`, then every automorphism preserving `ψ` up to target conjugacy also preserves
`φ` up to target conjugacy. -/
theorem conjClassStabilizer_le_of_comp (φ : G →* H) (ψ : G →* H') (f : H' →* H)
    (hφ : φ = f.comp ψ) : ψ.conjClassStabilizer ≤ φ.conjClassStabilizer := by
  intro γ hγ
  rw [mem_conjClassStabilizer_iff] at hγ ⊢
  obtain ⟨k, hk⟩ := hγ
  refine ⟨f k, ?_⟩
  have hconj : (f.comp (MulAut.conj k).toMonoidHom) =
      (MulAut.conj (f k)).toMonoidHom.comp f := by
    ext x
    simp [map_mul, map_inv]
  rw [hφ]
  calc
    (f.comp ψ).comp γ.toMonoidHom = f.comp (ψ.comp γ.toMonoidHom) := by
      rw [MonoidHom.comp_assoc]
    _ = f.comp ((MulAut.conj k).toMonoidHom.comp ψ) := by rw [hk]
    _ = (f.comp (MulAut.conj k).toMonoidHom).comp ψ := by rw [MonoidHom.comp_assoc]
    _ = ((MulAut.conj (f k)).toMonoidHom.comp f).comp ψ := by rw [hconj]
    _ = (MulAut.conj (f k)).toMonoidHom.comp (f.comp ψ) := by rw [MonoidHom.comp_assoc]

/-- **Invariance under postcomposition with a target isomorphism.** Postcomposing a homomorphism
`φ : G →* H` with an isomorphism `e : H ≃* H'` does not change its conjugacy-class stabilizer. -/
theorem conjClassStabilizer_comp_mulEquiv (e : H ≃* H') (φ : G →* H) :
    (e.toMonoidHom.comp φ).conjClassStabilizer = φ.conjClassStabilizer := by
  apply le_antisymm
  · have hφ : φ = e.symm.toMonoidHom.comp (e.toMonoidHom.comp φ) := by
      refine MonoidHom.ext (fun x => ?_)
      simp
    exact conjClassStabilizer_le_of_comp φ (e.toMonoidHom.comp φ) e.symm.toMonoidHom hφ
  · exact conjClassStabilizer_le_of_comp (e.toMonoidHom.comp φ) φ e.toMonoidHom rfl

/-- **Invariance under target conjugation.** Conjugating a homomorphism `φ : G →* H` by an element
`h : H` does not change its conjugacy-class stabilizer. -/
theorem conjClassStabilizer_comp_inner (h : H) (φ : G →* H) :
    ((MulAut.conj h).toMonoidHom.comp φ).conjClassStabilizer = φ.conjClassStabilizer :=
  conjClassStabilizer_comp_mulEquiv (MulAut.conj h) φ

/-- **Dependence only on the conjugacy class.** Homomorphisms with the same conjugacy class have
the same conjugacy-class stabilizer. -/
private theorem conjClassStabilizer_le_of_congr {φ ψ : G →* H}
    (h : φ.conjugacyClass = ψ.conjugacyClass) :
    φ.conjClassStabilizer ≤ ψ.conjClassStabilizer := by
  obtain ⟨t, ht⟩ := conjugacyClass_eq_iff.mp h
  intro γ hγ
  rw [mem_conjClassStabilizer_iff] at hγ ⊢
  obtain ⟨k, hk⟩ := hγ
  refine ⟨t⁻¹ * k * t, ?_⟩
  ext x
  have hx := DFunLike.congr_fun hk x
  have htγ := DFunLike.congr_fun ht (γ x)
  have htx := DFunLike.congr_fun ht x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx htγ htx ⊢
  have hEq : t * ψ (γ x) * t⁻¹ = k * (t * ψ x * t⁻¹) * k⁻¹ := by
    rw [← htγ, hx, htx]
  calc
    ψ (γ x) = t⁻¹ * (t * ψ (γ x) * t⁻¹) * t := by group
    _ = t⁻¹ * (k * (t * ψ x * t⁻¹) * k⁻¹) * t := by rw [hEq]
    _ = t⁻¹ * k * t * ψ x * (t⁻¹ * k * t)⁻¹ := by group

/-- **Dependence only on the conjugacy class.** Homomorphisms with the same conjugacy class have
the same conjugacy-class stabilizer. -/
theorem conjClassStabilizer_congr {φ ψ : G →* H}
    (h : φ.conjugacyClass = ψ.conjugacyClass) :
    φ.conjClassStabilizer = ψ.conjClassStabilizer :=
  le_antisymm (conjClassStabilizer_le_of_congr h) (conjClassStabilizer_le_of_congr h.symm)

end MonoidHom
