/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FixedSubgroup.Lang
public import TauCeti.FieldTheory.IsAlgClosed.Units

/-!
# Lang maps on Frobenius-twisted tori

On a split torus `(ι → Kˣ)` over an algebraically closed field, an endomorphism with an
iterate equal to a power map of exponent greater than one has surjective Lang map.
This includes a power map composed with any finite-order torus automorphism, not just
an automorphism permuting coordinates; the case of a permutation of the coordinates is
`MonoidHom.surjective_commutatorMap_powMonoidHom_comp_arrowCongr`. No characteristic assumption
is needed for this statement about points.

Consequently, if an equivariant surjection has this torus as its kernel, every fixed
point in the target has a fixed lift. For a torus normalizer mapping to its Weyl group,
this is the torus-correction step: one must still identify the torus, prove its
Frobenius/twist formula, and check that the desired Weyl element is fixed.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11, Theorem 33.
-/

public section

/-- Iterating the relabelling of a family by a permutation relabels it by a power of the
permutation. -/
theorem MulEquiv.iterate_arrowCongr_refl {ι M : Type*} [Mul M] (σ : Equiv.Perm ι) (n : ℕ)
    (s : ι → M) :
    (⇑(MulEquiv.arrowCongr σ (MulEquiv.refl M)))^[n] s = fun j => s ((σ ^ n)⁻¹ j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext j
    rw [pow_succ', mul_inv_rev, Equiv.Perm.mul_apply, MulEquiv.arrowCongr_apply,
      MulEquiv.refl_apply, Equiv.Perm.inv_def σ]

namespace MonoidHom

variable {K ι : Type*} [Field K] [IsAlgClosed K]

/-- A power-map iterate of exponent greater than one makes the Lang map surjective
on the points of a split torus over an algebraically closed field. -/
theorem surjective_commutatorMap_of_torus_iterate_eq_pow
    (f : (ι → Kˣ) →* (ι → Kˣ)) {m Q : ℕ} (hQ : 1 < Q)
    (hf : ∀ t, (⇑f)^[m] t = t ^ Q) :
    Function.Surjective (commutatorMap f) := by
  apply f.surjective_commutatorMap_of_iterate_eq_pow hf
  exact RootableBy.surjective_pow (ι → Kˣ) ℕ (by omega)

/-- The Lang map is surjective for a power map of exponent greater than one twisted
by a finite-order endomorphism of a split torus. -/
theorem surjective_commutatorMap_of_torus_twist (f : (ι → Kˣ) →* (ι → Kˣ))
    (θ : (ι → Kˣ) →* (ι → Kˣ)) {q m : ℕ} (hq : 1 < q) (hm : 0 < m)
    (hθ : ∀ t, (⇑θ)^[m] t = t) (hf : ∀ t, f t = θ t ^ q) :
    Function.Surjective (commutatorMap f) := by
  apply f.surjective_commutatorMap_of_torus_iterate_eq_pow (m := m)
    (Nat.one_lt_pow hm.ne' hq)
  intro t
  have hcomp : ⇑f = (fun t ↦ t ^ q) ∘ ⇑θ := funext hf
  have hcomm : Function.Commute (fun t ↦ t ^ q) ⇑θ := fun t ↦ (map_pow θ t q).symm
  rw [hcomp, hcomm.comp_iterate, pow_iterate, Function.comp_apply, hθ]

/-- The Lang map of a split torus is surjective for a power map of exponent greater than one
twisted by a permutation of the coordinates. -/
theorem surjective_commutatorMap_powMonoidHom_comp_arrowCongr [Finite ι] (σ : Equiv.Perm ι)
    {q : ℕ} (hq : 1 < q) :
    Function.Surjective (commutatorMap ((powMonoidHom q).comp
      (MulEquiv.arrowCongr σ (MulEquiv.refl Kˣ)).toMonoidHom)) :=
  surjective_commutatorMap_of_torus_twist _
    (MulEquiv.arrowCongr σ (MulEquiv.refl Kˣ)).toMonoidHom hq (orderOf_pos σ)
    (fun s => by
      rw [MulEquiv.coe_toMonoidHom, MulEquiv.iterate_arrowCongr_refl, pow_orderOf_eq_one, inv_one]
      simp only [Equiv.Perm.coe_one, id_eq])
    (fun s => by rw [coe_comp, Function.comp_apply, powMonoidHom_apply])

variable {G H : Type*} [Group G] [Group H]

/-- Fixed points in the image of an equivariant map with split torus kernel lift when the
endomorphism on that torus is a finite-order twist of a power map of exponent greater
than one. In particular, a fixed Weyl element has a fixed normalizer representative
once these hypotheses have been verified for its torus and normalizer. -/
theorem exists_fixed_lift_of_torus_twist (ψ : G →* H)
    (j : (ι → Kˣ) →* G) (hker : j.range = ψ.ker)
    (f : (ι → Kˣ) →* (ι → Kˣ)) (F : G →* G) (F' : H →* H)
    (hψ : ∀ x, ψ (F x) = F' (ψ x)) (hj : ∀ t, F (j t) = j (f t))
    (θ : (ι → Kˣ) →* (ι → Kˣ))
    {q m : ℕ} (hq : 1 < q) (hm : 0 < m) (hθ : ∀ t, (⇑θ)^[m] t = t)
    (hf : ∀ t, f t = θ t ^ q) {y : H} (hy_range : y ∈ Set.range ψ) (hy : F' y = y) :
    ∃ x : G, F x = x ∧ ψ x = y := by
  exact ψ.exists_fixed_lift_of_surjective_commutatorMap j (mulExact_iff.mpr hker.symm) f F F' hψ hj
    (f.surjective_commutatorMap_of_torus_twist θ hq hm hθ hf) hy_range hy

end MonoidHom
