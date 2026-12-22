/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality

/-!
# Congruence tangent vectors

Let `H` be a commutative bialgebra over `k`, the coordinate ring of an affine monoid `G`, and let
`I` be an ideal of a commutative `k`-algebra `B`. The **congruence tangent vectors** of level `I`
are the tangent vectors at the identity with values in `I`
(`TauCeti.Bialgebra.congruenceTangent k H I`), the kernel of `Lie(G)(B) → Lie(G)(B ⧸ I)`. They form
a `B`-submodule, increase with the level, and are carried along changes of coefficients that
carry one level into the other.

For `B = R⟦t⟧` and `I = (t ^ N)` they are the tangent vectors `t ^ N 𝔤_R⟦t⟧` of the congruence
subgroup `K_N` of the positive loop group.

## Main definitions

* `TauCeti.Bialgebra.congruenceTangent k H I`: the tangent vectors with values in the ideal `I`.
-/

public section

namespace TauCeti

namespace Bialgebra

variable (k H : Type*) {B : Type*} [CommRing k] [CommRing H] [_root_.Bialgebra k H] [CommRing B]
  [Algebra k B]

/-- **The congruence tangent vectors of level `I`**: the tangent vectors at the identity with values
in the ideal `I` of `B`, the kernel of `Lie(G)(B) → Lie(G)(B ⧸ I)`. -/
def congruenceTangent (I : Ideal B) : Submodule B (Derivation k H (CounitAlgebra k H B)) where
  carrier := {d | ∀ h, CounitAlgebra.algEquivSelf k H B (d h) ∈ I}
  add_mem' {d d'} hd hd' h := by
    rw [add_apply, map_add]
    exact I.add_mem (hd h) (hd' h)
  zero_mem' h := by rw [zero_apply, map_zero]; exact I.zero_mem
  smul_mem' b d hd h := by
    rw [algEquivSelf_derivation_smul_apply]
    exact I.mul_mem_left b (hd h)

variable {k H}

@[simp]
theorem mem_congruenceTangent_iff {I : Ideal B} {d : Derivation k H (CounitAlgebra k H B)} :
    d ∈ congruenceTangent k H I ↔ ∀ h, CounitAlgebra.algEquivSelf k H B (d h) ∈ I :=
  Iff.rfl

/-- A tangent vector is a congruence tangent vector of level `I` exactly when its convolution
element `algEquivSelf ∘ d : H → B` has values in `I`. -/
theorem mem_congruenceTangent_iff_toConv {I : Ideal B}
    {d : Derivation k H (CounitAlgebra k H B)} :
    d ∈ congruenceTangent k H I ↔
      ∀ h, (WithConv.toConv ((CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
        (d : H →ₗ[k] CounitAlgebra k H B))).ofConv h ∈ I := by
  simp only [mem_congruenceTangent_iff, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    Derivation.coeFn_coe]

/-- The congruence tangent vectors increase with the level. -/
theorem congruenceTangent_mono {I J : Ideal B} (hIJ : I ≤ J) :
    congruenceTangent k H I ≤ congruenceTangent k H J :=
  fun _ hd h => hIJ (hd h)

/-- A change of coefficients `φ : B → C` carrying `I` into `J` carries the congruence tangent
vectors of level `I` to those of level `J`. -/
theorem mapValue_mem_congruenceTangent {C : Type*} [CommRing C] [Algebra k C] {I : Ideal B}
    {J : Ideal C} (φ : B →ₐ[k] C) (hIJ : I ≤ J.comap φ) {d : Derivation k H (CounitAlgebra k H B)}
    (hd : d ∈ congruenceTangent k H I) :
    Derivation.mapValue φ d ∈ congruenceTangent k H J := fun h => by
  rw [Derivation.mapValue_apply, CounitAlgebra.algEquivSelf_map]
  exact hIJ (hd h)

end Bialgebra

end TauCeti
