/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import Mathlib.FieldTheory.Finite.Basic

/-!
# The Frobenius of `𝔾ₘ` over a finite field

Over a field `k` with `q` elements, the endomorphisms `t ↦ t ^ q` and `t ↦ t` of `𝔾ₘ` agree on
`𝔾ₘ(k)`, but they are different. So the field has to be infinite in the results that a homomorphism
is determined by its values on rational points, such as
`TauCeti.SplitMaximalTorus.RootGroups.bialgHom_ext`.
-/

public section

open WithConv

namespace TauCeti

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
  · refine ofConv_injective (MonoidAlgebra.algHom_ext (fun x ↦ ?_) (by ext))
    have ht : t.ofConv (MonoidAlgebra.single (x ^ Fintype.card k) 1) =
        t.ofConv (MonoidAlgebra.single x 1) := by
      rw [← FiniteField.pow_card (t.ofConv (MonoidAlgebra.single x 1)), ← map_pow,
        MonoidAlgebra.single_pow, one_pow]
    simpa [BialgHom.mapDomain_apply_apply] using ht

end TauCeti
