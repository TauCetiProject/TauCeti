/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Analysis.Complex.Circle
import TauCeti.Topology.Algebra.Group.Quotient.Periodic

/-!
# Self-dual lattices of a Heisenberg datum

Let `β` be a Heisenberg datum on an abelian topological group `W`. A homomorphism `φ : I →+ W` is a
*self-dual lattice* of `β` (`TauCeti.HeisenbergDatum.IsSelfDualLattice`) when `Λ = φ(I)` is
isotropic for `β`, the characters `x ↦ β (φ γ) x ²` of `W / Λ` separate points and are pairwise
distinct, and `φ` has finite preimages of compact sets. This file proves that `Λ` is closed and
packages the characters `x ↦ β (φ γ) x ²` as a family of characters of `W / Λ` indexed by `I`,
continuous, separating points and pairwise distinct. These are the hypotheses of Fourier inversion
on `W / Λ` used for theta functionals in `TauCeti.Analysis.HeisenbergModel.ThetaFunctional`.

## Main definitions

* `TauCeti.HeisenbergDatum.IsSelfDualLattice`: self-dual lattices of a Heisenberg datum.
* `TauCeti.HeisenbergDatum.IsSelfDualLattice.characterFamily`: the characters `x ↦ β (φ γ) x²` of
  `W / φ(I)`.

## Main results

* `TauCeti.HeisenbergDatum.IsSelfDualLattice.isClosed_range`: a self-dual lattice is closed.
* `TauCeti.HeisenbergDatum.IsSelfDualLattice.continuous_characterFamily_apply`,
  `TauCeti.HeisenbergDatum.IsSelfDualLattice.eq_zero_of_forall_characterFamily_eq_one`,
  `TauCeti.HeisenbergDatum.IsSelfDualLattice.injective_characterFamily`: the characters are
  continuous, separate points and are pairwise distinct.

## Attribution

Adapted from `New.Space.isDualFamily_beta_sq` in
`src/Lib/Weil/Construction/AdelicRepresentation.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There it is stated for the lattice `x⁻¹ E^n` of a
hermitian space over a CM field; here it is stated for a self-dual lattice of any Heisenberg datum.
-/

public section
noncomputable section

namespace TauCeti

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {I : Type*} [AddCommGroup I]

namespace HeisenbergDatum

/-- A **self-dual lattice** of a Heisenberg datum `β`, parametrised by `φ : I →+ W`: the image
`Λ = φ(I)` is isotropic for `β`, the characters `x ↦ β (φ γ) x ²` of `W` (trivial on `Λ`) have
common kernel `Λ` and are pairwise distinct, and `φ` has finite preimages of compact sets. -/
structure IsSelfDualLattice (β : HeisenbergDatum W) (φ : I →+ W) : Prop where
  /-- `Λ` is isotropic: `β (φ a) (φ b) = 1`. -/
  apply_eq_one (a b : I) : β (φ a) (φ b) = 1
  /-- A point on which all the characters `x ↦ β (φ γ) x ²` are trivial lies in `Λ`. -/
  mem_range_of_forall (x : W) : (∀ γ, β (φ γ) x ^ 2 = 1) → x ∈ φ.range
  /-- Only the character of `γ = 0` is trivial. -/
  eq_zero_of_forall (γ : I) : (∀ x, β (φ γ) x ^ 2 = 1) → γ = 0
  /-- `φ` has finite preimages of compact sets. -/
  finite_preimage (K : Set W) : IsCompact K → (φ ⁻¹' K).Finite

namespace IsSelfDualLattice

variable {β : HeisenbergDatum W} {φ : I →+ W} (hφ : β.IsSelfDualLattice φ)
include hφ

/-- The characters `x ↦ β (φ γ) x ²` are trivial on `Λ`. -/
theorem sq_apply_add (γ : I) (x v : W) (hv : v ∈ φ.range) :
    β (φ γ) (x + v) ^ 2 = β (φ γ) x ^ 2 := by
  obtain ⟨a, rfl⟩ := hv
  rw [map_add_right, hφ.apply_eq_one, mul_one]

/-- The lattice `Λ = φ(I)` is closed: it is the common kernel of the continuous characters
`x ↦ β (φ γ) x ²`. -/
theorem isClosed_range : IsClosed (φ.range : Set W) := by
  have h : (φ.range : Set W) = ⋂ γ, {x | β (φ γ) x ^ 2 = 1} := by
    ext x
    refine ⟨?_, fun hx ↦ hφ.mem_range_of_forall x (Set.mem_iInter.1 hx)⟩
    rintro ⟨a, rfl⟩
    exact Set.mem_iInter.2 fun γ ↦ by simp [hφ.apply_eq_one]
  rw [h]
  exact isClosed_iInter fun γ ↦ isClosed_eq ((β.continuous_apply_apply continuous_const
    continuous_id).pow 2) continuous_const

/-! ### The characters of `W / φ(I)` -/

/-- The character `x ↦ β (φ γ) x²`, read at a representative of the class of `x`. -/
@[simp]
theorem sq_apply_out_mk (γ : I) (x : W) :
    β (φ γ) (Quotient.out (x : W ⧸ φ.range)) ^ 2 = β (φ γ) x ^ 2 :=
  QuotientAddGroup.apply_out_mk (f := fun y ↦ β (φ γ) y ^ 2) (hφ.sq_apply_add γ) x

/-- The character `q ↦ β (φ γ) x²` of `W / φ(I)`, `x` a representative of `q`; a helper for
`characterFamily`. -/
private def character (γ : I) : AddChar (W ⧸ φ.range) Circle where
  toFun q := ⟨β (φ γ) (Quotient.out q) ^ 2, by simp [Submonoid.unitSphere]⟩
  map_zero_eq_one' := Circle.ext <| by
    simpa [← QuotientAddGroup.mk_zero] using hφ.sq_apply_out_mk γ 0
  map_add_eq_mul' q r := by
    have h : q + r = ((Quotient.out q + Quotient.out r : W) : W ⧸ φ.range) := by
      rw [← QuotientAddGroup.add_mk_eq_mk_out_add, QuotientAddGroup.out_eq']
    have key : β (φ γ) (Quotient.out (q + r)) ^ 2 =
        β (φ γ) (Quotient.out q) ^ 2 * β (φ γ) (Quotient.out r) ^ 2 := by
      rw [h, hφ.sq_apply_out_mk, β.map_add_right, mul_pow]
    exact Circle.ext key

/-- The value of the character of `γ` at `q` is `β (φ γ) x²`, `x` the representative of `q`. -/
@[simp]
private theorem coe_character_apply (γ : I) (q : W ⧸ φ.range) :
    (hφ.character γ q : ℂ) = β (φ γ) (Quotient.out q) ^ 2 :=
  (rfl)

/-- The characters `q ↦ β (φ γ) x²` of `W / φ(I)`, `x` a representative of `q`, as a family
indexed by the group `I`. -/
def characterFamily : AddChar I (AddChar (W ⧸ φ.range) Circle) where
  toFun := hφ.character
  map_zero_eq_one' := DFunLike.ext _ _ fun q ↦ Circle.ext <| by simp
  map_add_eq_mul' a b := DFunLike.ext _ _ fun q ↦ Circle.ext <| by
    simp [β.map_add_left, mul_pow]

/-- The value of the character of `γ` at `q` is `β (φ γ) x²`, `x` the representative of `q`. -/
@[simp]
theorem coe_characterFamily_apply (γ : I) (q : W ⧸ φ.range) :
    (hφ.characterFamily γ q : ℂ) = β (φ γ) (Quotient.out q) ^ 2 :=
  (rfl)

/-- The value of the character of `γ` at the class of `x` is `β (φ γ) x²`. It takes priority over
`coe_characterFamily_apply`, which would leave the representative `Quotient.out ↑x`. -/
@[simp high]
theorem coe_characterFamily_apply_mk (γ : I) (x : W) :
    (hφ.characterFamily γ (x : W ⧸ φ.range) : ℂ) = β (φ γ) x ^ 2 := by
  rw [coe_characterFamily_apply, hφ.sq_apply_out_mk]

/-- The characters of `W / φ(I)` are continuous. -/
theorem continuous_characterFamily_apply (γ : I) :
    Continuous (hφ.characterFamily γ) :=
  (QuotientAddGroup.continuous_apply_out
    ((β.continuous_apply_apply continuous_const continuous_id).pow 2)
    (hφ.sq_apply_add γ)).subtype_mk _

/-- The characters of `W / φ(I)` separate points. -/
theorem eq_zero_of_forall_characterFamily_eq_one (q : W ⧸ φ.range)
    (hq : ∀ γ, hφ.characterFamily γ q = 1) : q = 0 := by
  rw [← QuotientAddGroup.out_eq' q, QuotientAddGroup.eq_zero_iff]
  exact hφ.mem_range_of_forall _ fun γ ↦ by simpa [Circle.ext_iff] using hq γ

/-- The characters of `W / φ(I)` are pairwise distinct. -/
theorem injective_characterFamily : Function.Injective hφ.characterFamily := by
  intro a b hab
  refine sub_eq_zero.1 (hφ.eq_zero_of_forall _ fun x ↦ ?_)
  have h : β (φ a) x ^ 2 = β (φ b) x ^ 2 := by
    simpa [Circle.ext_iff, hφ.coe_characterFamily_apply_mk] using
      DFunLike.congr_fun hab (x : W ⧸ φ.range)
  rw [map_sub, β.map_sub_left, mul_pow, h, ← mul_pow, β.apply_mul_apply_swap, one_pow]

end IsSelfDualLattice

end HeisenbergDatum

end TauCeti
