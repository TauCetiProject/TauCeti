/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.RootGroups
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints

/-!
# Density of rational points: `GL_n` and the Frobenius of `𝔾ₘ`

Over an infinite field `k`, the diagonal matrices and the matrices `1 + a e_ij` in `GL_n(k)`
generate a Zariski dense subgroup of `GL_n`, by the density theorem for groups with root groups.

The field has to be infinite. Over a field `k` with `q` elements, the endomorphisms `t ↦ t ^ q` and
`t ↦ t` of `𝔾ₘ` agree on `𝔾ₘ(k)`, but they are different.
-/

public section

open TauCeti.HopfIdeal WithConv

namespace TauCeti

universe u

/-- The rational points of `GL_n` over an infinite field are Zariski dense. -/
theorem GeneralLinear.vanishingIdeal_top (k : Type u) [Field k] [Infinite k] (n : ℕ) :
    vanishingIdeal (⊤ : Subgroup (WithConv (coordinateHopfAlgebra k n →ₐ[k] k))) = ⊥ :=
  (rootGroups k n).vanishingIdeal_top

/-- **Over a finite field, rational points do not determine a homomorphism.** Over a field with `q`
elements, the `q`-th power map of `𝔾ₘ` and the identity agree on rational points, but they are
different homomorphisms. -/
theorem SplitTorus.exists_ne_and_forall_mapDomain_eq (k : Type*) [Field k] [Finite k] :
    ∃ φ ψ : MonoidAlgebra k (Multiplicative ℤ) →ₐc[k] MonoidAlgebra k (Multiplicative ℤ),
      φ ≠ ψ ∧ ∀ t : WithConv (MonoidAlgebra k (Multiplicative ℤ) →ₐ[k] k),
        φ.mapDomain t = ψ.mapDomain t := by
  have := Fintype.ofFinite k
  refine ⟨MonoidAlgebra.mapDomainBialgHom k (powMonoidHom (Fintype.card k)), .id k _, fun h ↦ ?_,
    fun t ↦ ?_⟩
  · have h1 := DFunLike.congr_fun h (MonoidAlgebra.single (.ofAdd 1) 1)
    rw [MonoidAlgebra.mapDomainBialgHom_single, BialgHom.id_apply] at h1
    have h2 := MonoidAlgebra.single_left_injective one_ne_zero h1
    have h3 : (Fintype.card k : ℤ) = 1 := by simpa using congrArg Multiplicative.toAdd h2
    exact Fintype.one_lt_card.ne' (Nat.cast_eq_one.mp h3)
  · apply ofConv_injective
    apply MonoidAlgebra.algHom_ext
    · intro x
      rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply,
        MonoidAlgebra.mapDomainBialgHom_single, BialgHom.id_apply, powMonoidHom_apply,
        ← one_pow (Fintype.card k), ← MonoidAlgebra.single_pow, map_pow, FiniteField.pow_card,
        one_pow]
    · ext

end TauCeti
