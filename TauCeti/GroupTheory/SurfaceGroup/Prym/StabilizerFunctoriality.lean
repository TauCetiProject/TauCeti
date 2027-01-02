/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SurfaceGroup.Prym.Basic

/-!
# Functoriality of the Prym stabilizer

For a homomorphism `φ : Orientable g n →* H`, the Prym stabilizer `prymStabilizer φ` consists of
pure automorphisms `γ` of the surface group for which `φ ∘ γ = c_h ∘ φ` for some `h : H`. This
file records two basic functorial properties:

* if `φ = f ∘ ψ` for a homomorphism `f : H' →* H`, then `prymStabilizer ψ ≤ prymStabilizer φ`;
* `prymStabilizer` is invariant under postcomposition with an isomorphism `H ≃* H'`, and in
  particular under postcomposition with an inner automorphism of `H`.

These results are independent of the isotypic subspaces and of Putman–Wieland; they only use the
definition of `prymStabilizer` in `Prym.Basic`.

## Main results

* `TauCeti.SurfaceGroup.Orientable.prymStabilizer_le_of_comp`: monotonicity under factoring the
  quotient.
* `TauCeti.SurfaceGroup.Orientable.prymStabilizer_comp_mulEquiv`: invariance under target
  isomorphism.
* `TauCeti.SurfaceGroup.Orientable.prymStabilizer_comp_inner`: invariance under target conjugation.
-/

public section

noncomputable section

namespace TauCeti.SurfaceGroup.Orientable

variable {g n : ℕ}

/-- **Monotonicity of the Prym stabilizer under factoring the quotient.** If
`φ = f ∘ ψ : Orientable g n →* H`, then every pure automorphism preserving `ψ` up to target
conjugacy also preserves `φ` up to target conjugacy. -/
theorem prymStabilizer_le_of_comp {H H' : Type*} [Group H] [Group H']
    (φ : Orientable g n →* H) (ψ : Orientable g n →* H') (f : H' →* H)
    (hφ : φ = f.comp ψ) : prymStabilizer ψ ≤ prymStabilizer φ := by
  intro γ hγ
  rw [mem_prymStabilizer_iff] at hγ ⊢
  refine ⟨hγ.1, ?_⟩
  obtain ⟨k, hk⟩ := hγ.2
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

/-- **Invariance under postcomposition with a target isomorphism.** Postcomposing a quotient
`φ : Orientable g n →* H` with an isomorphism `e : H ≃* H'` does not change the Prym stabilizer. -/
theorem prymStabilizer_comp_mulEquiv {H H' : Type*} [Group H] [Group H']
    (e : H ≃* H') (φ : Orientable g n →* H) :
    prymStabilizer (e.toMonoidHom.comp φ) = prymStabilizer φ := by
  apply le_antisymm
  · have hφ : φ = e.symm.toMonoidHom.comp (e.toMonoidHom.comp φ) := by
      refine MonoidHom.ext (fun x => ?_)
      simp
    exact prymStabilizer_le_of_comp φ (e.toMonoidHom.comp φ) e.symm.toMonoidHom hφ
  · exact prymStabilizer_le_of_comp (e.toMonoidHom.comp φ) φ e.toMonoidHom rfl

/-- **Invariance under target conjugation.** Conjugating the quotient `φ` by an element `h` of the
target group does not change the Prym stabilizer. -/
theorem prymStabilizer_comp_inner {H : Type*} [Group H] (h : H)
    (φ : Orientable g n →* H) :
    prymStabilizer ((MulAut.conj h).toMonoidHom.comp φ) = prymStabilizer φ :=
  prymStabilizer_comp_mulEquiv (MulAut.conj h) φ

end TauCeti.SurfaceGroup.Orientable
