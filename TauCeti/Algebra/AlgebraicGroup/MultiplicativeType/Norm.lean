/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.TwistedConj
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# Norms and vanishing averages of cocharacters

For a cocharacter `λ` over a splitting ring and a unit `u` fixed by `σ`, the twisted norm of
`λ(u)` is the evaluation at `u` of the sum of the translates of `λ`. At a positive period
this sum vanishes precisely when the rational average does. This gives representatives of
norm one for the classes of Newton point zero of an unramified torus.

See R. Kottwitz, *Isocrystals with additional structure* (1985), §2.
-/

public section

open Function Representation TensorProduct
open scoped TensorProduct

namespace TauCeti.MultiplicativeType

section Average

variable {k L H : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H] {σ : L ≃ₐ[k] L}

/-- At a positive period of a cocharacter, vanishing of its rational average is equivalent to
vanishing of its integral orbit sum, with repetitions if the period is nonminimal. -/
theorem cocharacterAverage_eq_zero_iff_sum_eq_zero {n : ℕ} (hn : n ≠ 0)
    {l : CocharacterGroup k L H} (hl : IsPeriodicPt (cocharacterAut H σ) n l) :
    cocharacterAverage σ l = 0 ↔
      ∑ i ∈ Finset.range n, (cocharacterAut H σ)^[i] l = 0 := by
  have := HasUniqueDiv.of_isTorsionFree ℤ (CocharacterGroup k L H)
  have h : (n : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn)
  rw [cocharacterAverage_eq hn hl, ← (TensorProduct.comm ℤ _ ℚ).map_eq_zero_iff,
    TensorProduct.comm_tmul]
  -- Rationalization kills precisely the torsion, and the cocharacter group is torsion-free.
  rw [← mul_one (n : ℚ)⁻¹, ← smul_eq_mul, ← smul_tmul',
    smul_eq_zero_iff_right h, one_tmul_eq_zero_iff_isOfFinAddOrder, isOfFinAddOrder_iff_eq_zero]

end Average

variable {k L H : Type*} [CommRing k] [CommRing L] [IsDomain L] [Algebra k L] [CommRing H]
  [HopfAlgebra k H] [Module.IsTorsionFree L (L ⊗[k] H)] {σ : L ≃ₐ[k] L}

/-- The twisted norm of a cocharacter evaluated at a fixed unit is the orbit sum evaluated
at that unit. The formula holds for arbitrary lengths, including zero. -/
theorem twistedNorm_pointOfCocharacter (hsplit : SplitsOver k L H) {u : Lˣ}
    (hu : Units.map (σ : L →* L) u = u) (n : ℕ) (l : CocharacterGroup k L H) :
    (AlgHom.mapValue (σ : L →ₐ[k] L)).twistedNorm n (pointOfCocharacter hsplit u (.ofAdd l)) =
      pointOfCocharacter hsplit u
        (.ofAdd (∑ i ∈ Finset.range n, (cocharacterAut H σ)^[i] l)) := by
  have h : Semiconj (fun m ↦ pointOfCocharacter hsplit u (.ofAdd m)) (cocharacterAut H σ)
      (AlgHom.mapValue (σ : L →ₐ[k] L)) := fun m ↦ by
    rw [mapValue_pointOfCocharacter, hu]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [MonoidHom.twistedNorm_succ', ih, ← (h.iterate_right n).eq, Finset.sum_range_succ,
      ofAdd_add, map_mul]

variable [Group.FG (CharacterGroup k L H)]

/-- A cocharacter has zero average exactly when its class in the integral
coinvariants of `σ` is torsion. -/
theorem cocharacterAverage_eq_zero_iff_isOfFinAddOrder (σ : L ≃ₐ[k] L)
    (l : CocharacterGroup k L H) :
    cocharacterAverage σ l = 0 ↔
      IsOfFinAddOrder (Coinvariants.mk (cocharacterAut H σ).zpowersRepresentation l) := by
  have hp := mem_periodicPts_cocharacterAut (H := H) σ
  let q := Coinvariants.mk (cocharacterAut H σ).zpowersRepresentation
  constructor
  · intro h
    obtain ⟨n, hn, hl⟩ := hp l
    have hq : q ∘ cocharacterAut H σ = q :=
      funext (AddEquiv.zpowersRepresentation_mk_self_apply _)
    have he (i : ℕ) : q ((cocharacterAut H σ)^[i] l) = q l :=
      congrFun (iterate_invariant hq i) l
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ?_⟩
    have hs := congrArg q ((cocharacterAverage_eq_zero_iff_sum_eq_zero hn.ne' hl).mp h)
    simpa only [map_sum, he, Finset.sum_const, Finset.card_range, map_zero] using hs
  · intro h
    obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
    rw [← map_nsmul, ← map_zero q, AddEquiv.zpowersRepresentation_mk_eq_mk_iff] at he
    obtain ⟨m, hm⟩ := he
    let avg : CocharacterGroup k L H →+ RationalCocharacterGroup k L H :=
      AddMonoidHom.mk' (cocharacterAverage σ) fun a b ↦ cocharacterAverage_add (hp a) (hp b)
    have ha : avg (n • l) = avg 0 := by
      rw [← hm]
      exact (cocharacterAverage_add_sub (hp m) _).symm
    rw [map_zero, map_nsmul] at ha
    apply (TensorProduct.comm ℤ _ ℚ).injective
    rw [map_zero]
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    apply (smul_eq_zero_iff_right hnQ).mp
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, LinearEquiv.map_eq_zero_iff]
    exact ha

end TauCeti.MultiplicativeType
