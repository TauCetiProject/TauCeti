/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Primitive
import TauCeti.Algebra.AlgebraicGroup.Unipotent.CentralSeries
import TauCeti.Algebra.AlgebraicGroup.Unipotent.CoordinateRing

/-!
# Additive characters of unipotent groups

Let `G` be a unipotent affine group over a field `k`. A homomorphism `G → 𝔾ₐ` is a primitive element
of the coordinate algebra of `G`.

* If `G` is nontrivial and of finite type, it has a nonzero homomorphism to `𝔾ₐ`.
* If `k` has characteristic zero, the rational points of `G` realize every linear functional on the
  space of homomorphisms `G → 𝔾ₐ`: for every such functional `ℓ` there is a point `y` of `G(k)` with
  `x(y) = ℓ(x)` for all `x`. Nonzero homomorphisms have nonzero differential, so `ℓ` is the
  restriction of a tangent vector `d` of `G`, and `x(exp d) = d(x)`, so `y = exp d` will do.

## Main declarations

* `TauCeti.Bialgebra.expPoint_apply_of_isPrimitiveElem`: `x(exp d) = d(x)`.
* `TauCeti.unipotentCommHopfAlgProperty.isDomain`: a unipotent group in characteristic zero is
  integral.
* `TauCeti.unipotentCommHopfAlgProperty.exists_isPrimitiveElem_ne_zero`: a nontrivial unipotent
  group has a nonzero additive character.
* `TauCeti.unipotentCommHopfAlgProperty.exists_forall_isPrimitiveElem_ofConv_eq`: rational points
  realize every linear functional on the additive characters.

## References

* J. S. Milne, *Algebraic Groups* (2017), Propositions 14.21 and 14.32.
-/

public section

open WithConv

namespace TauCeti

universe u v

/-- A homomorphism `x` from an affine group to `𝔾ₐ` takes the value `d(x)` at the exponential of a
tangent vector `d` with locally nilpotent invariant vector field. -/
theorem Bialgebra.expPoint_apply_of_isPrimitiveElem {R : Type u} {H : Type v} [CommRing R]
    [CommRing H] [_root_.Bialgebra R H] [Algebra ℚ H]
    (d : Derivation R H (Bialgebra.CounitAlgebra R H R))
    (hd : ∀ h, ∃ n, (leftInvariantDerivation d)^[n] h = 0) {x : H}
    (hx : _root_.Bialgebra.IsPrimitiveElem R x) :
    expPoint d hd x = CounitAlgebra.algEquivSelf R H R (d x) := by
  have hD : leftInvariantDerivation d x =
      algebraMap R H (CounitAlgebra.algEquivSelf R H R (d x)) := by
    rw [leftInvariantDerivation_apply, hx.comul_eq_tmul_add_tmul, map_add,
      LinearMap.tensorComponent_tmul, LinearMap.tensorComponent_tmul, LinearMap.comp_apply,
      LinearMap.comp_apply, Derivation.coeFn_coe, d.map_one_eq_zero, map_zero, zero_smul, add_zero,
      AlgEquiv.toLinearMap_apply, Algebra.algebraMap_eq_smul_one]
  have h2 : (leftInvariantDerivation d)^[2] x = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hD, Derivation.map_algebraMap]
  rw [expPoint_apply, Derivation.taylorExp_apply_eq_sum _ hd h2]
  -- The simp set is explicit: the general simp set would erase the coefficient synonyms.
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    Function.iterate_zero, id_eq, Function.iterate_one, map_add, hD, hx.counit_eq_zero,
    _root_.Bialgebra.counit_algebraMap]

namespace unipotentCommHopfAlgProperty

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

/-- **A nontrivial unipotent algebraic group has a nonzero additive character.** -/
theorem exists_isPrimitiveElem_ne_zero [Algebra.FiniteType k H]
    (hne : HopfIdeal.augmentation k H ≠ ⊥) :
    ∃ x : H, _root_.Bialgebra.IsPrimitiveElem k x ∧ x ≠ 0 := by
  obtain ⟨N, I, hI, -, hN, hprim⟩ := hH.exists_isDescendingCentralSeries
  by_contra! h
  -- Without a nonzero additive character the central series never leaves the whole group.
  have hbot (m : ℕ) : I m = ⊥ := by
    induction m with
    | zero => exact hI.zero_eq_bot
    | succ m ih =>
      obtain ⟨x, hx, hsup⟩ := hprim m
      let e : H ≃ₐc[k] H ⧸ (I m).toIdeal :=
        BialgEquiv.ofBijective (Bialgebra.Quotient.mkBialgHom (I m).toIdeal)
          ⟨(injective_iff_map_eq_zero _).mpr fun a ha ↦ by
            have ha' : a ∈ I m := HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
            rwa [ih, HopfIdeal.mem_bot] at ha', Ideal.Quotient.mk_surjective⟩
      have hx0 : x = 0 := h x ((Coalgebra.isSkewPrimitiveElem_map_equiv e).mp (by
        rw [map_one]; exact hx))
      ext a
      rw [← HopfIdeal.mem_toIdeal, hsup, hx0, ih, Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq,
        HopfIdeal.mem_toIdeal]
  exact hne (hN.symm.trans (hbot N))

variable [CharZero k]

/-- The coordinate ring of a unipotent group over a field of characteristic zero is a domain. -/
theorem isDomain : IsDomain H :=
  (expCoordinateAlgEquiv hH).toMulEquiv.isDomain _

/-- **Rational points of a unipotent group in characteristic zero realize every linear functional on
its additive characters.** For every linear functional `ℓ` on the primitive elements of the
coordinate algebra there is a rational point `y` with `x(y) = ℓ(x)` for every primitive `x`. -/
theorem exists_forall_isPrimitiveElem_ofConv_eq
    (ℓ : Coalgebra.skewPrimitive k (1 : H) 1 →ₗ[k] k) :
    ∃ y : WithConv (H →ₐ[k] k),
      ∀ (x : H) (hx : _root_.Bialgebra.IsPrimitiveElem k x), y.ofConv x = ℓ ⟨x, hx⟩ := by
  have := hH.isDomain
  let : Algebra ℚ H := Algebra.compHom H (algebraMap ℚ k)
  -- An additive character is determined by its differential at the identity.
  let δ := (Bialgebra.cotangentMap k H).domRestrict (Coalgebra.skewPrimitive k (1 : H) 1)
  have hδ : LinearMap.ker δ = ⊥ := LinearMap.ker_eq_bot'.mpr fun x hx ↦ by
    by_contra h0
    exact _root_.Bialgebra.IsPrimitiveElem.cotangentMap_ne_zero (k := k) x.property
      (fun h ↦ h0 (Subtype.ext h)) hx
  obtain ⟨r, hr⟩ := δ.exists_leftInverse_of_injective hδ
  refine ⟨expPointEquiv hH (Derivation.cotangentLinearEquiv (ℓ ∘ₗ r)), fun x hx ↦ ?_⟩
  rw [expPointEquiv_apply, ofConv_toConv, Bialgebra.expPoint_apply_of_isPrimitiveElem _ _ hx,
    Derivation.algEquivSelf_cotangentLinearEquiv_apply]
  exact congr(ℓ ($hr ⟨x, hx⟩))

end unipotentCommHopfAlgProperty

end TauCeti
