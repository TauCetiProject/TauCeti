/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Basic
public import TauCeti.RingTheory.Norm.Units
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
import TauCeti.FieldTheory.Galois.Cyclic.Basic
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Localization.NormTrace
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.RingTheory.Invariant.Units
import TauCeti.RingTheory.Trace.Localization

/-!
# Sums and products of Galois automorphisms: the trace and the norm

Mathlib's `trace_eq_sum_automorphisms` writes the trace of a finite Galois extension as the sum of
its automorphisms, and `Algebra.norm_eq_prod_automorphisms` writes the norm as their product. This
file states both for an abstract finite Galois group of a free extension of domains, such as the
rings of integers of an extension of complete discretely valued fields, and records consequences for
a tower `K ⊆ L ⊆ M`.

## Main results

* `IsGaloisGroup.algebraMap_trace_eq_sum`, `IsGaloisGroup.algebraMap_norm_eq_prod`: for a finite
  Galois group `G` of a free extension `B/A` of domains, the trace of `x` is the sum, and the norm
  of `x` is the product, of the `g • x` over `g : G`.
* `IsGaloisGroup.trace_ne_zero`: the trace of such an extension is not identically zero.
* `IsGaloisGroup.exists_prod_smul_units_eq_of_normUnits_surjective`: if moreover the norm
  `Bˣ → Aˣ` is surjective, every unit of `B` fixed by `G` is a product `∏ g • y`.
  `Subgroup.exists_prod_smul_units_eq_of_norm_surjective` is the case of a finite subgroup of
  `Gal(L/K)` and its fixed field.
* `AlgEquiv.algebraMap_trace_eq_sum_pow_of_orderOf_eq_finrank`: the trace of an element in a finite
  cyclic Galois extension is the sum of the powers of a generator;
  `AlgEquiv.algebraMap_norm_eq_prod_pow_of_orderOf_eq_finrank` is the product formula for the norm.
* `AlgEquiv.pow_finrank_apply_of_apply_eq_add`, `AlgEquiv.pow_finrank_apply_of_apply_eq_mul`: if an
  automorphism `τ` of an `L`-algebra extends a generator of the Galois group of a cyclic extension
  `L / K` and translates (or multiplies) `y` by `b ∈ L`, then `τ ^ [L : K]` translates `y` by the
  trace of `b` (or multiplies it by the norm).
* `Algebra.trace_eq_zero_of_apply_eq_neg`: an element negated by an automorphism of order two has
  trace zero.
* `MonoidHom.prod_fiber_eq_prod_mul_restrictScalars` (and
  `MonoidHom.sum_fiber_eq_sum_mul_restrictScalars`): for a tower `M / L / K` of commutative
  semirings and `f : Gal(M/K) → Gal(L/K)` compatible with the inclusion `L ⊆ M`, the fibre of `f`
  over `f g₀` is the coset `g₀ · Gal(M/L)`, so a product over it is a product over `Gal(M/L)`.
* `MonoidHom.prod_fiber_eq_prod_liftNormal_mul` (and `MonoidHom.sum_fiber_eq_sum_liftNormal_mul`):
  for `f : Gal(M/K) → Gal(L/K)` compatible with the inclusion `L ⊆ M`, the fibre of `f` over `σ`
  is the coset `σ.liftNormal M · Gal(M/L)`, so a product over it is a product over `Gal(M/L)`.
* `MonoidHom.sum_fiber_apply_eq_algebraMap_trace`: for `f : Gal(M/K) → Gal(L/K)` compatible with the
  inclusion `L ⊆ M`, the automorphisms in the fibre of `f` over `σ` sum to `σ ∘ Tr_{M/L}`, because
  that fibre is a coset of `Gal(M/L)`.
* `MonoidHom.prod_fiber_apply_eq_algebraMap_norm`: in the same situation, the product of the
  conjugates `g z` over that fibre is `σ ∘ N_{M/L}`.
  `MonoidHom.prod_fiber_smul_eq_unitsMap_smul_normUnits` is the same formula in the group `Mˣ`.
* `Module.Basis.sum_traceDual_mul_apply`: for an `L`-basis `m` of a finite Galois extension `M/L`
  with trace-dual basis `m*`, `∑ᵢ m*ᵢ · g(mᵢ)` is `1` if `g = 1` and `0` for every other
  `g ∈ Gal(M/L)`, by Dedekind's independence of characters.
-/

public section

open Module

namespace IsGaloisGroup

variable (G A : Type*) {B : Type*} [Group G] [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]
  [Module.Free A B] [MulSemiringAction G B] [IsGaloisGroup G A B] [Fintype G]

attribute [local instance] FractionRing.liftAlgebra

omit [Fintype G] in
/-- The passage to fraction fields in the theorems below: `B` is finite over `A`, the extension
of fraction fields is Galois, and `G` is its Galois group, compatibly with the action on `B`. -/
private theorem fractionRing_aux [Finite G] [IsDomain A] :
    Module.Finite A B ∧ IsGalois (FractionRing A) (FractionRing B) ∧
      ∃ e : G ≃ Gal(FractionRing B/FractionRing A), ∀ (g : G) (x : B),
        e g (algebraMap B (FractionRing B) x) = algebraMap B (FractionRing B) (g • x) :=
  let := IsFractionRing.mulSemiringAction G B (FractionRing B)
  ⟨finite_of_finrank_pos (card_eq_finrank' G A B ▸ Nat.card_pos),
    isGalois G (FractionRing A) (FractionRing B),
    (mulEquivAlgEquiv G (FractionRing A) (FractionRing B)).toEquiv,
    fun g x ↦ by simp [algebraMap.coe_smul']⟩

/-- For a finite Galois group `G` of a free extension `B/A` of domains, the trace of `x` is the sum
of the `g • x` over `g : G`. This is `trace_eq_sum_automorphisms` for an abstract Galois group, and
for rings instead of fields. -/
theorem algebraMap_trace_eq_sum (x : B) :
    algebraMap A B (Algebra.trace A B x) = ∑ g : G, g • x := by
  have := IsDomain.of_faithfulSMul A B
  obtain ⟨_, _, e, he⟩ := fractionRing_aux G A (B := B)
  apply IsFractionRing.injective B (FractionRing B)
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A (FractionRing A),
    ← Algebra.trace_localization A (nonZeroDivisors A) (Sₘ := FractionRing B),
    trace_eq_sum_automorphisms, map_sum]
  exact (Fintype.sum_equiv e _ _ fun g ↦ (he g x).symm).symm

/-- For a finite Galois group `G` of a free extension `B/A` of domains, the norm of `x` is the
product of the `g • x` over `g : G`. This is `Algebra.norm_eq_prod_automorphisms` for an abstract
Galois group, and for rings instead of fields. -/
theorem algebraMap_norm_eq_prod (x : B) :
    algebraMap A B (Algebra.norm A x) = ∏ g : G, g • x := by
  have := IsDomain.of_faithfulSMul A B
  obtain ⟨_, _, e, he⟩ := fractionRing_aux G A (B := B)
  apply IsFractionRing.injective B (FractionRing B)
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A (FractionRing A),
    ← Algebra.norm_localization A (nonZeroDivisors A) (Sₘ := FractionRing B),
    Algebra.norm_eq_prod_automorphisms, map_prod]
  exact (Fintype.prod_equiv e _ _ fun g ↦ (he g x).symm).symm

/-- Let `G` be a finite Galois group of a free extension `B/A` of domains such that the norm from
`Bˣ` to `Aˣ` is surjective. Then the units of `B` that are fixed by `G` are products `∏ g • y`. -/
theorem exists_prod_smul_units_eq_of_normUnits_surjective
    (hN : Function.Surjective (TauCeti.Algebra.normUnits A : Bˣ →* Aˣ)) (x : Bˣ)
    (hx : ∀ g : G, g • (x : B) = x) :
    ∃ y : Bˣ, ∏ g : G, g • (y : B) = x := by
  obtain ⟨a, rfl⟩ := TauCeti.Algebra.IsInvariant.exists_unitsMap_eq (A := A) hx
  obtain ⟨y, rfl⟩ := hN a
  exact ⟨y, by simp [← algebraMap_norm_eq_prod G A]⟩

omit [Fintype G] in
variable (B) in
include G in
/-- The trace of a free extension `B/A` of domains with a finite Galois group is not identically
zero. This is `Algebra.trace_ne_zero_of_isSeparable_fractionRing` for an abstract Galois group: the
extension of fraction fields is Galois, hence separable. -/
theorem trace_ne_zero [Finite G] : Algebra.trace A B ≠ 0 := by
  have := IsDomain.of_faithfulSMul A B
  obtain ⟨_, _, -⟩ := fractionRing_aux G A (B := B)
  exact Algebra.trace_ne_zero_of_isSeparable_fractionRing A B (FractionRing A) (FractionRing B)

end IsGaloisGroup

/-- If the norm from `L` to the field fixed by a subgroup `S` of `Gal(L/K)` is surjective, then the
units of `L` that are fixed by `S` are products `∏ s • y`. -/
theorem Subgroup.exists_prod_smul_units_eq_of_norm_surjective {K L : Type*}
    [Field K] [Field L] [Algebra K L] (S : Subgroup Gal(L/K)) [Fintype S] (hN : Function.Surjective
      (Algebra.norm (IntermediateField.fixedField S) : L → IntermediateField.fixedField S))
    (x : Lˣ) (hx : ∀ s : S, s • x = x) :
    ∃ y : Lˣ, ∏ s : S, s • y = x := by
  obtain ⟨y, hy⟩ := IsGaloisGroup.exists_prod_smul_units_eq_of_normUnits_surjective S
    (IntermediateField.fixedField S) hN.normUnits x fun s ↦ by
      simpa [smul_def, AlgEquiv.smul_units_def] using congrArg Units.val (hx s)
  exact ⟨y, Units.ext (by simpa [smul_def, AlgEquiv.smul_units_def] using hy)⟩

namespace Algebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- In a Galois extension `L/K`, the trace of an `x` negated by an automorphism `τ` of
order two vanishes: the automorphisms `g` and `g τ` pair off and `g x + (g τ) x = 0`. In
characteristic two this says that `τ`-fixed elements have trace zero. Both hypotheses on `τ` are
needed in characteristic two, for `τ = 1` on `L = K = 𝔽₂` and for the Frobenius of `𝔽₈/𝔽₂`, of
order three, each with `x = 1`. -/
theorem trace_eq_zero_of_apply_eq_neg [IsGalois K L] {τ : Gal(L/K)} (hτ : τ ≠ 1)
    (hττ : τ * τ = 1) {x : L} (hx : τ x = -x) : trace K L x = 0 := by
  by_cases hfin : FiniteDimensional K L
  swap
  · rw [trace_eq_zero_of_not_exists_basis K fun ⟨_, ⟨b⟩⟩ ↦ hfin (Module.Finite.of_basis b),
      LinearMap.zero_apply]
  refine FaithfulSMul.algebraMap_injective K L ?_
  rw [trace_eq_sum_automorphisms, map_zero]
  refine Finset.sum_involution (fun g _ ↦ g * τ) (fun g _ ↦ ?_) (fun g _ _ ↦ ?_)
    (fun _ _ ↦ Finset.mem_univ _) (fun g _ ↦ by rw [mul_assoc, hττ, mul_one])
  · rw [AlgEquiv.mul_apply, hx, map_neg, add_neg_cancel]
  · simpa using hτ

end Algebra

namespace AlgEquiv

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The trace in a cyclic Galois extension is the sum of the powers of a generator. For an
extension of infinite degree both sides are zero. -/
theorem algebraMap_trace_eq_sum_pow_of_orderOf_eq_finrank (σ : L ≃ₐ[K] L)
    (hσ : orderOf σ = Module.finrank K L) (x : L) :
    algebraMap K L (Algebra.trace K L x) = ∑ i ∈ Finset.range (Module.finrank K L), (σ ^ i) x := by
  classical
  by_cases hfin : FiniteDimensional K L
  · have := IsGalois.of_finrank_le_orderOf hσ.ge
    rw [trace_eq_sum_automorphisms, ← hσ]
    exact (TauCeti.sum_range_orderOf_eq_sum σ (mem_zpowers_of_finrank_le_orderOf hσ.ge)
      (fun τ ↦ τ x)).symm
  · have hbasis : ¬∃ s : Finset L, Nonempty (Module.Basis s K L) := fun ⟨_, ⟨b⟩⟩ ↦
      hfin (.of_basis b)
    simp [Module.finrank_of_not_finite hfin, Algebra.trace_eq_zero_of_not_exists_basis K hbasis]

/-- The norm in a cyclic Galois extension is the product of the powers of a generator. For an
extension of infinite degree both sides are one. -/
theorem algebraMap_norm_eq_prod_pow_of_orderOf_eq_finrank (σ : L ≃ₐ[K] L)
    (hσ : orderOf σ = Module.finrank K L) (x : L) :
    algebraMap K L (Algebra.norm K x) = ∏ i ∈ Finset.range (Module.finrank K L), (σ ^ i) x := by
  classical
  by_cases hfin : FiniteDimensional K L
  · have := IsGalois.of_finrank_le_orderOf hσ.ge
    rw [Algebra.norm_eq_prod_automorphisms, ← hσ]
    exact (TauCeti.prod_range_orderOf_eq_prod σ (mem_zpowers_of_finrank_le_orderOf hσ.ge)
      (fun τ ↦ τ x)).symm
  · simp [Module.finrank_of_not_finite hfin, Algebra.norm_eq_one_of_not_module_finite hfin]

section Tower

variable {E : Type*} [Semiring E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
  {σ : L ≃ₐ[K] L} {τ : E ≃ₐ[K] E}

/-- Let `σ` generate the Galois group of a cyclic extension `L / K`, and let `τ` be an automorphism
of an `L`-algebra `E` that extends `σ`. If `τ` translates `y` by an element `b` of `L`, then
`τ ^ [L : K]` translates `y` by the trace of `b`. -/
theorem pow_finrank_apply_of_apply_eq_add (hσ : orderOf σ = Module.finrank K L)
    (hτ : Function.Semiconj (algebraMap L E) σ τ) {y : E} {b : L}
    (hy : τ y = y + algebraMap L E b) :
    (τ ^ Module.finrank K L) y = y + algebraMap K E (Algebra.trace K L b) := by
  have key (n : ℕ) : (τ ^ n) y = y + algebraMap L E (∑ i ∈ Finset.range n, (σ ^ i) b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply, ih, map_add, hy, ← hτ, add_assoc, ← map_add, map_sum,
        Finset.sum_range_succ']
      simp only [pow_succ', mul_apply, pow_zero, one_apply, add_comm b]
  rw [key, ← algebraMap_trace_eq_sum_pow_of_orderOf_eq_finrank σ hσ,
    ← IsScalarTower.algebraMap_apply]

/-- Let `σ` generate the Galois group of a cyclic extension `L / K`, and let `τ` be an automorphism
of an `L`-algebra `E` that extends `σ`. If `τ` multiplies `y` by an element `b` of `L`, then
`τ ^ [L : K]` multiplies `y` by the norm of `b`. -/
theorem pow_finrank_apply_of_apply_eq_mul (hσ : orderOf σ = Module.finrank K L)
    (hτ : Function.Semiconj (algebraMap L E) σ τ) {y : E} {b : L}
    (hy : τ y = algebraMap L E b * y) :
    (τ ^ Module.finrank K L) y = algebraMap K E (Algebra.norm K b) * y := by
  rw [coe_pow, MonoidHom.iterate_apply_eq_twistedNorm_smul ((σ : L →+* L) : L →* L) (φ := τ)
      (fun a v ↦ by simp [Algebra.smul_def, hτ a]) (hy.trans (Algebra.smul_def b y).symm),
    MonoidHom.twistedNorm_eq_prod_iterate, Algebra.smul_def, IsScalarTower.algebraMap_apply K L E,
    algebraMap_norm_eq_prod_pow_of_orderOf_eq_finrank σ hσ]
  simp [coe_pow]

end Tower

end AlgEquiv

namespace MonoidHom

/-- **The fibre of restriction is a coset of `Gal(M/L)`**: let `K`, `L`, `M` be a tower of
commutative semirings with `L ⊆ M`, and let `f : Gal(M/K) → Gal(L/K)` be compatible with the
inclusion. If `f g₀ = σ`, the product of `φ` over the fibre of `f` above `σ` is the product of
`φ (g₀ * τ)` over `τ ∈ Gal(M/L)`. -/
theorem prod_fiber_eq_prod_mul_restrictScalars {K L M R : Type*} [CommSemiring K]
    [CommSemiring L] [Semiring M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [FaithfulSMul L M] [CommMonoid R] [Fintype Gal(M/K)] [Fintype Gal(M/L)]
    [DecidableEq Gal(L/K)] (f : Gal(M/K) →* Gal(L/K))
    (hf : ∀ g x, algebraMap L M (f g x) = g (algebraMap L M x)) {g₀ : Gal(M/K)} {σ : Gal(L/K)}
    (hg₀ : f g₀ = σ) (φ : Gal(M/K) → R) :
    ∏ g ∈ Finset.univ.filter (fun g ↦ f g = σ), φ g =
      ∏ τ : Gal(M/L), φ (g₀ * τ.restrictScalars K) := by
  classical
  -- `f` is trivial exactly on the automorphisms fixing `L`
  have hker (g : Gal(M/K)) : f g = 1 ↔ ∀ x, g (algebraMap L M x) = algebraMap L M x := by
    simp_rw [← hf, (FaithfulSMul.algebraMap_injective L M).eq_iff, AlgEquiv.ext_iff,
      AlgEquiv.one_apply]
  -- the kernel of `f` is `Gal(M/L)`, viewed inside `Gal(M/K)`
  let e : f.ker ≃ Gal(M/L) :=
    { toFun t := AlgEquiv.ofCommutes (t : Gal(M/K)).toRingEquiv ((hker _).1 t.property)
      invFun τ := ⟨τ.restrictScalars K, (hker _).2 τ.commutes⟩
      left_inv _ := Subtype.ext <| AlgEquiv.ext fun _ ↦ rfl
      right_inv _ := AlgEquiv.ext fun _ ↦ rfl }
  rw [Finset.prod_subtype (p := fun g ↦ f g = σ) _ (fun _ ↦ by simp),
    f.prod_fiber_eq_prod_ker_mul_left hg₀]
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-- **The fibre of restriction is a coset of `Gal(M/L)`**, in sum form: let `K`, `L`, `M` be a tower
of commutative semirings with `L ⊆ M`, and let `f : Gal(M/K) → Gal(L/K)` be compatible with the
inclusion. If `f g₀ = σ`, the sum of `φ` over the fibre of `f` above `σ` is the sum of `φ (g₀ * τ)`
over `τ ∈ Gal(M/L)`. -/
theorem sum_fiber_eq_sum_mul_restrictScalars {K L M R : Type*} [CommSemiring K]
    [CommSemiring L] [Semiring M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [FaithfulSMul L M] [AddCommMonoid R] [Fintype Gal(M/K)] [Fintype Gal(M/L)]
    [DecidableEq Gal(L/K)] (f : Gal(M/K) →* Gal(L/K))
    (hf : ∀ g x, algebraMap L M (f g x) = g (algebraMap L M x)) {g₀ : Gal(M/K)} {σ : Gal(L/K)}
    (hg₀ : f g₀ = σ) (φ : Gal(M/K) → R) :
    ∑ g ∈ Finset.univ.filter (fun g ↦ f g = σ), φ g =
      ∑ τ : Gal(M/L), φ (g₀ * τ.restrictScalars K) := by
  simpa only [toAdd_prod, Function.comp_apply, toAdd_ofAdd] using
    congrArg Multiplicative.toAdd
      (prod_fiber_eq_prod_mul_restrictScalars f hf hg₀ (Multiplicative.ofAdd ∘ φ))

section Field

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M]

/-- A homomorphism `f : Gal(M/K) → Gal(L/K)` compatible with the inclusion `L ⊆ M` sends the lift
`σ.liftNormal M` to `σ`. -/
private theorem apply_liftNormal [Normal K M] (f : Gal(M/K) →* Gal(L/K))
    (hf : ∀ g x, algebraMap L M (f g x) = g (algebraMap L M x)) (σ : Gal(L/K)) :
    f (σ.liftNormal M) = σ :=
  AlgEquiv.ext fun x ↦ (algebraMap L M).injective ((hf _ x).trans (σ.liftNormal_commutes M x))

/-- **The fibre of restriction is a coset of `Gal(M/L)`**, in product form for fields: for
`f : Gal(M/K) → Gal(L/K)` compatible with the inclusion `L ⊆ M`, the product of `φ` over the
fibre of `f` above `σ` is the product of `φ (σ.liftNormal M * τ)` over `τ ∈ Gal(M/L)`. -/
theorem prod_fiber_eq_prod_liftNormal_mul {R : Type*} [CommMonoid R] [FiniteDimensional K M]
    [FiniteDimensional L M] [Normal K M] [DecidableEq Gal(L/K)] (f : Gal(M/K) →* Gal(L/K))
    (hf : ∀ g x, algebraMap L M (f g x) = g (algebraMap L M x)) (σ : Gal(L/K))
    (φ : Gal(M/K) → R) :
    ∏ g ∈ Finset.univ.filter (fun g ↦ f g = σ), φ g =
      ∏ τ : Gal(M/L), φ (σ.liftNormal M * τ.restrictScalars K) :=
  prod_fiber_eq_prod_mul_restrictScalars f hf (apply_liftNormal f hf σ) φ

/-- **The fibre of restriction is a coset of `Gal(M/L)`**, in sum form for fields: for
`f : Gal(M/K) → Gal(L/K)` compatible with the inclusion `L ⊆ M`, the sum of `φ` over the fibre
of `f` above `σ` is the sum of `φ (σ.liftNormal M * τ)` over `τ ∈ Gal(M/L)`. -/
theorem sum_fiber_eq_sum_liftNormal_mul {R : Type*} [AddCommMonoid R] [FiniteDimensional K M]
    [FiniteDimensional L M] [Normal K M] [DecidableEq Gal(L/K)] (f : Gal(M/K) →* Gal(L/K))
    (hf : ∀ g x, algebraMap L M (f g x) = g (algebraMap L M x)) (σ : Gal(L/K))
    (φ : Gal(M/K) → R) :
    ∑ g ∈ Finset.univ.filter (fun g ↦ f g = σ), φ g =
      ∑ τ : Gal(M/L), φ (σ.liftNormal M * τ.restrictScalars K) :=
  sum_fiber_eq_sum_mul_restrictScalars f hf (apply_liftNormal f hf σ) φ

/-- For a finite normal extension `M/K`, an intermediate field `L` over which `M` is separable and a
homomorphism `f : Gal(M/K) → Gal(L/K)` compatible with the inclusion `L ⊆ M`, the automorphisms in
the fibre of `f` over `σ` sum to `σ` composed with the trace of `M/L`. -/
theorem sum_fiber_apply_eq_algebraMap_trace [FiniteDimensional K M] [Normal K M]
    [Algebra.IsSeparable L M] [DecidableEq Gal(L/K)] (f : Gal(M/K) →* Gal(L/K))
    (hf : ∀ g x, algebraMap L M (f g x) = g (algebraMap L M x)) (σ : Gal(L/K)) (z : M) :
    ∑ g ∈ Finset.univ.filter (fun g ↦ f g = σ), g z =
      algebraMap L M (σ (Algebra.trace L M z)) := by
  have : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite K L M
  have : Normal L M := .tower_top_of_normal K L M
  have : IsGalois L M := {}
  rw [sum_fiber_eq_sum_liftNormal_mul f hf σ, ← σ.liftNormal_commutes M,
    trace_eq_sum_automorphisms, map_sum]
  simp

/-- For a finite normal extension `M/K`, an intermediate field `L` over which `M` is separable and a
homomorphism `f : Gal(M/K) → Gal(L/K)` compatible with the inclusion `L ⊆ M`, the product of the
conjugates `g z` over the automorphisms `g` in the fibre of `f` over `σ` is `σ` applied to the norm
of `M/L`. For `σ = 1` this is `Algebra.norm_eq_prod_automorphisms`. -/
theorem prod_fiber_apply_eq_algebraMap_norm [FiniteDimensional K M] [Normal K M]
    [Algebra.IsSeparable L M] [DecidableEq Gal(L/K)] (f : Gal(M/K) →* Gal(L/K))
    (hf : ∀ g x, algebraMap L M (f g x) = g (algebraMap L M x)) (σ : Gal(L/K)) (z : M) :
    ∏ g ∈ Finset.univ.filter (fun g ↦ f g = σ), g z =
      algebraMap L M (σ (Algebra.norm L z)) := by
  have : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite K L M
  have : Normal L M := .tower_top_of_normal K L M
  have : IsGalois L M := {}
  rw [prod_fiber_eq_prod_liftNormal_mul f hf σ, ← σ.liftNormal_commutes M,
    Algebra.norm_eq_prod_automorphisms, map_prod]
  simp

/-- `MonoidHom.prod_fiber_apply_eq_algebraMap_norm` for units: the product of the conjugates `g • x`
of `x ∈ Mˣ` over the automorphisms `g` in the fibre of `f` over `σ` is the image in `Mˣ` of `σ`
applied to the norm of `x` in `Lˣ`. -/
theorem prod_fiber_smul_eq_unitsMap_smul_normUnits [FiniteDimensional K M] [Normal K M]
    [Algebra.IsSeparable L M] [DecidableEq Gal(L/K)] (f : Gal(M/K) →* Gal(L/K))
    (hf : ∀ g x, algebraMap L M (f g x) = g (algebraMap L M x)) (σ : Gal(L/K)) (x : Mˣ) :
    ∏ g ∈ Finset.univ.filter (fun g ↦ f g = σ), g • x =
      Units.map (algebraMap L M : L →* M) (σ • TauCeti.Algebra.normUnits L x) := by
  ext
  simpa [AlgEquiv.smul_units_def] using prod_fiber_apply_eq_algebraMap_norm f hf σ (x : M)

end Field

end MonoidHom

open Classical in
/-- For an `L`-basis `m` of a finite Galois extension `M/L` and `g ∈ Gal(M/L)`, the sum
`∑ᵢ m*ᵢ · g(mᵢ)` against the trace-dual basis is `1` if `g = 1` and `0` otherwise. This is
Dedekind's independence of characters applied to
`x = ∑ᵢ m*ᵢ · Tr(mᵢ x) = ∑_g (∑ᵢ m*ᵢ · g(mᵢ)) · g(x)`. -/
theorem Module.Basis.sum_traceDual_mul_apply {L M : Type*} [Field L] [Field M] [Algebra L M]
    [FiniteDimensional L M] [IsGalois L M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Basis ι L M) (g : Gal(M/L)) :
    ∑ i, m.traceDual i * g (m i) = if g = 1 then 1 else 0 := by
  classical
  set C : Gal(M/L) → M := fun g ↦ ∑ i, m.traceDual i * g (m i)
  have hC (x : M) : ∑ g, C g * g x = x := by
    calc ∑ g, C g * g x
        = ∑ i, m.traceDual i * ∑ g : Gal(M/L), g (m i * x) := by
          simp only [C, Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ i, Algebra.trace L M (x * m i) • m.traceDual i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← trace_eq_sum_automorphisms, Algebra.smul_def, mul_comm, mul_comm x]
      _ = x := by
          conv_rhs => rw [← m.traceDual.sum_repr x]
          simp [Algebra.traceForm_apply]
  have hli := (linearIndependent_monoidHom M M).comp (fun g : Gal(M/L) ↦ (g : M →* M))
    fun g g' h ↦ AlgEquiv.ext fun x ↦ by simpa using DFunLike.congr_fun h x
  have := Fintype.linearIndependent_iffₛ.1 hli C (fun g ↦ if g = 1 then 1 else 0) (by
    funext x
    simp [Finset.sum_apply, hC, ite_apply])
  simpa [C] using this g
