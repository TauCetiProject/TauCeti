/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.MapDomain.Flat
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation
public import TauCeti.Geometry.Toric.Algebraic.Ray.Generation

/-!
# Integral homomorphisms from a free monoid into a dual semigroup

Let `σ` be a toric cone for an integral lattice `N`, and let `P` be its dual semigroup, the
monoid of integral characters nonnegative on `σ`; up to isomorphism, every fine, saturated, sharp
monoid arises this way. A homomorphism `θ : ℕ^(ι) → P` from a free commutative monoid is
determined by the characters `tⱼ = θ eⱼ`. This file proves the cone criterion for integrality of
`θ` (in Kato's sense, `AddMonoidHom.IsIntegral`): `θ` is integral exactly when the primitive
generator of every ray of `σ` is positive on at most one of the `tⱼ`.

This is the stalkwise form of integrality of a toroidal morphism over a regular base, whose
characteristic monoids are free. For instance `t = x * y` (`ℕ → ℕ²`, `1 ↦ (1, 1)`) satisfies the
criterion, whereas the blow-up chart `(x, y) ↦ (x, x * v)` does not: the ray dual to
`x` is positive on both coordinates.

Equivalently (the face form of the criterion), the real-linear map `σ → ℝ^ι≥0` dual to `θ`,
`x ↦ (tⱼ x)ⱼ`, sends every face of `σ` onto a face of the nonnegative orthant: a ray must go to
`0` or to a coordinate half-line, and a face, being spanned by its rays, then goes to the
coordinate face spanned by the images of its rays. For the log diagonal `ℕ² → ℕ`,
`(a, b) ↦ a + b`, the half-line `ℝ≥0` goes onto the diagonal of `ℝ²≥0`, which is not a face.

An integral `θ` none of whose `tⱼ` is a unit of `P` is injective. In particular, if `σ` spans the
ambient space (so `P` is sharp) and no `tⱼ` vanishes, an integral `θ` is injective. In both cases
the ray criterion also characterizes flatness of the induced map of monoid algebras over any
nonzero commutative ring.

## Main declarations

* `TauCeti.Toric.isIntegral_iff_forall_toricRay_subsingleton`: the cone criterion for integrality.
* `TauCeti.Toric.dualConeMap`: the real-linear map `V → ℝ^ι` dual to `θ`.
* `TauCeti.Toric.dualLatticeMap`: the additive map `N → ℤ^ι` dual to `θ`, the integral form of
  `dualConeMap`.
* `TauCeti.Toric.dualConeMap_apply_eq_compLeft_dualLatticeMap`: on lattice points, the real map
  dual to `θ` is the lattice map followed by the inclusion `ℤ^ι → ℝ^ι`.
* `TauCeti.Toric.dualConeMap_primitiveGenerator_eq_smul_single`: if `θ eⱼ` is the only coordinate
  character positive at a primitive ray generator `v`, the map dual to `θ` sends `v` to a multiple
  of `eⱼ`.
* `TauCeti.Toric.faceSupport`: the coordinates whose characters are positive at a primitive ray
  generator of a given face.
* `TauCeti.Toric.isIntegral_iff_forall_isFaceOf_map_dualConeMap`: the face form of the cone
  criterion for integrality.
* `TauCeti.Toric.injective_of_isIntegral`: integral homomorphisms whose coordinate characters are
  not units are injective.
* `TauCeti.Toric.injective_of_isIntegral_of_span_eq_top`: integral homomorphisms with nonzero
  coordinate characters into the dual semigroup of a spanning cone are injective.
* `TauCeti.Toric.flat_mapDomainRingHom_iff_forall_toricRay_subsingleton`: the flatness criterion
  when no coordinate character is a unit.

## References

* D. Abramovich and K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), Lemma 4.1 and Remark 4.2.
* K. Kato, *Logarithmic structures of Fontaine–Illusie*, Proposition 4.1.
-/

public section

namespace TauCeti.Toric

open Finsupp

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V} {hi : IsIntegralLattice i}

/-- The value of `θ a` at a lattice vector is the corresponding combination of the values of the
coordinate characters `θ eₖ`. -/
private theorem coe_apply_eq_sum (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ) (a : ι →₀ ℕ) (v : N) :
    (θ a : N →+ ℤ) v = a.sum fun k n ↦ (n : ℤ) * (θ (single k 1) : N →+ ℤ) v := by
  let g : (ι →₀ ℕ) →+ ℤ := (AddMonoidHom.eval v).comp ((dualSemigroup hi σ).subtype.comp θ)
  have hg (b : ι →₀ ℕ) : g b = (θ b : N →+ ℤ) v := rfl
  conv_lhs => rw [← hg, ← a.sum_single, map_finsuppSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  beta_reduce
  rw [← smul_single_one, map_nsmul, hg, nsmul_eq_mul]

/-- If every coordinate character other than `θ eⱼ` vanishes at `v`, then `θ a` takes the value
`a j * (θ eⱼ) v` there. -/
private theorem coe_apply_eq_mul {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ} {v : N} {j : ι}
    (h : ∀ k, k ≠ j → (θ (single k 1) : N →+ ℤ) v = 0) (a : ι →₀ ℕ) :
    (θ a : N →+ ℤ) v = a j * (θ (single j 1) : N →+ ℤ) v := by
  rw [coe_apply_eq_sum, Finsupp.sum_eq_single j (fun k _ hk ↦ by simp [h k hk]) (by simp)]

/-- If every coordinate character vanishes at `v`, so does every `θ a`. -/
private theorem coe_apply_eq_zero {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ} {v : N}
    (h : ∀ k, (θ (single k 1) : N →+ ℤ) v = 0) (a : ι →₀ ℕ) : (θ a : N →+ ℤ) v = 0 := by
  rw [coe_apply_eq_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [h k]

/-- If every coordinate character is nonnegative at `v`, then `θ a` is at least
`a j * (θ eⱼ) v` there. -/
private theorem mul_le_coe_apply {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ} {v : N}
    (h : ∀ k, 0 ≤ (θ (single k 1) : N →+ ℤ) v) (a : ι →₀ ℕ) (j : ι) :
    a j * (θ (single j 1) : N →+ ℤ) v ≤ (θ a : N →+ ℤ) v := by
  classical
  rw [coe_apply_eq_sum θ a]
  by_cases hj : j ∈ a.support
  · exact Finset.single_le_sum (f := fun k ↦ (a k : ℤ) * (θ (single k 1) : N →+ ℤ) v)
      (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (h k)) hj
  · rw [Finsupp.notMem_support_iff.1 hj, Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (h k)

variable (hσ : IsToricCone i σ)

/-- If at most one coordinate character is positive at the primitive generator of `ρ` and `θ eⱼ`
is, then every other coordinate character vanishes there. -/
theorem apply_primitiveGenerator_eq_zero_of_subsingleton
    {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ} {ρ : ToricRay σ} {j k : ι}
    (h : {j | 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)}.Subsingleton)
    (hj : 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)) (hk : k ≠ j) :
    (θ (single k 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) = 0 :=
  le_antisymm (not_lt.1 fun hk' ↦ hk (h hk' hj)) (apply_primitiveGenerator_nonneg hi hσ ρ _)

include hσ in
/-- The sufficiency half of the cone criterion. Given `θ a₁ + b₁ = θ a₂ + b₂`, put
`c = a₁ ⊓ a₂`; then `b = b₁ - θ (a₂ - c)` lies in the dual semigroup, because at each primitive
ray generator at most one coordinate character is positive. -/
private theorem isIntegral_of_forall_subsingleton (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ)
    (h : ∀ ρ : ToricRay σ,
      {j | 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)}.Subsingleton) :
    θ.IsIntegral := by
  classical
  refine AddMonoidHom.isIntegral_iff.2 fun a₁ a₂ b₁ b₂ hab ↦ ?_
  set c := a₁ ⊓ a₂
  have hB : (b₁ : N →+ ℤ) - θ (a₂ - c) ∈ dualSemigroup hi σ := by
    rw [mem_dualSemigroup_iff_primitiveGenerator hi hσ]
    intro ρ
    have hval := congrArg (fun x : dualSemigroup hi σ ↦ (x : N →+ ℤ) (primitiveGenerator hi hσ ρ))
      hab
    simp only [AddSubmonoid.coe_add, add_apply] at hval
    have hb₁ := apply_primitiveGenerator_nonneg hi hσ ρ b₁
    have hb₂ := apply_primitiveGenerator_nonneg hi hσ ρ b₂
    rw [sub_apply]
    by_cases hpos : ∃ j, 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)
    · obtain ⟨j, hj⟩ := hpos
      have hzero : ∀ k, k ≠ j → (θ (single k 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) = 0 :=
        fun _ hk ↦ apply_primitiveGenerator_eq_zero_of_subsingleton hσ (h ρ) hj hk
      rw [coe_apply_eq_mul hzero a₁, coe_apply_eq_mul hzero a₂] at hval
      rw [coe_apply_eq_mul hzero (a₂ - c), Finsupp.tsub_apply, Finsupp.inf_apply]
      rcases le_total (a₁ j) (a₂ j) with hle | hle
      · rw [inf_eq_left.2 hle, Nat.cast_sub hle]
        nlinarith
      · simpa [inf_eq_right.2 hle] using hb₁
    · simp only [not_exists, not_lt] at hpos
      rw [coe_apply_eq_zero fun k ↦ le_antisymm (hpos k)
        (apply_primitiveGenerator_nonneg hi hσ ρ _), sub_zero]
      exact hb₁
  refine ⟨a₂ - c, a₁ - c, ⟨_, hB⟩, Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · simp
  · have h₁ : θ a₁ = θ (a₁ - c) + θ c := by rw [← map_add, tsub_add_cancel_of_le inf_le_left]
    have h₂ : θ a₂ = θ (a₂ - c) + θ c := by rw [← map_add, tsub_add_cancel_of_le inf_le_right]
    have hab' := congrArg Subtype.val hab
    simp only [AddSubmonoid.coe_add, h₁, h₂] at hab'
    have hb₂ : (b₂ : N →+ ℤ) =
        θ (a₁ - c) + θ c + b₁ - θ (a₂ - c) - θ c := by
      rw [hab']
      abel
    simp only [AddSubmonoid.coe_add, hb₂]
    abel
  · ext k
    simp only [add_apply, Finsupp.tsub_apply, Finsupp.inf_apply, c]
    omega

include hσ in
/-- The necessity half of the cone criterion. If the primitive generator `v` of a ray `ρ` has
`α = (θ eⱼ) v > 0` and `β = (θ eₖ) v > 0` with `j ≠ k`, pick `m` in the dual semigroup cutting out
`ρ` and a large multiple `f = K • m`; then `θ (β eⱼ) + f = θ (α eₖ) + (β tⱼ - α tₖ + f)`, and
integrality would write `f = θ a₃ + b` with `a₃ k ≥ α`, so that `0 = f v ≥ α * β > 0`. -/
private theorem subsingleton_of_isIntegral {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ}
    (hθ : θ.IsIntegral) (ρ : ToricRay σ) :
    {j | 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)}.Subsingleton := by
  classical
  intro j hj k hk
  by_contra hjk
  rw [Set.mem_ofPred_eq] at hj hk
  -- A character `m` of the dual semigroup cutting out the ray `ρ`.
  obtain ⟨m, hm, hmv, hmpos⟩ :=
    exists_mem_dualSemigroup_apply_primitiveGenerator_eq_zero_and_pos hi hσ ρ
  set v := primitiveGenerator hi hσ ρ with hv
  clear_value v
  have hnonneg (x : dualSemigroup hi σ) : 0 ≤ (x : N →+ ℤ) v := by
    rw [hv]
    exact apply_primitiveGenerator_nonneg hi hσ ρ x
  -- A natural number `K` bounding `(θ eⱼ) v * θ eₖ` on all primitive ray generators.
  have := ToricRay.finite_of_fg hσ.fg
  obtain ⟨K₀, hK₀⟩ := (Set.finite_range fun ρ' : ToricRay σ ↦
    (θ (single j 1) : N →+ ℤ) v * (θ (single k 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ')).bddAbove
  have hK (ρ' : ToricRay σ) : (θ (single j 1) : N →+ ℤ) v *
      (θ (single k 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ') ≤ K₀.toNat :=
    (hK₀ ⟨ρ', rfl⟩).trans (Int.self_le_toNat K₀)
  have hf : K₀.toNat • m ∈ dualSemigroup hi σ := nsmul_mem hm _
  -- The element `β tⱼ - α tₖ + K m` lies in the dual semigroup.
  have hb : ((θ (single k 1) : N →+ ℤ) v).toNat • (θ (single j 1) : N →+ ℤ) -
      ((θ (single j 1) : N →+ ℤ) v).toNat • (θ (single k 1) : N →+ ℤ) + K₀.toNat • m ∈
      dualSemigroup hi σ := by
    rw [mem_dualSemigroup_iff_primitiveGenerator hi hσ]
    intro ρ'
    simp only [add_apply, sub_apply, AddMonoidHom.smul_apply,
      nsmul_eq_mul, Int.toNat_of_nonneg hj.le, Int.toNat_of_nonneg hk.le]
    by_cases hρ' : ρ' = ρ
    · rw [hρ', ← hv, hmv]
      nlinarith
    · nlinarith [hmpos ρ' hρ', hK ρ', apply_primitiveGenerator_nonneg hi hσ ρ' (θ (single j 1))]
  have hrel : θ (((θ (single k 1) : N →+ ℤ) v).toNat • single j 1) + ⟨_, hf⟩ =
      θ (((θ (single j 1) : N →+ ℤ) v).toNat • single k 1) + ⟨_, hb⟩ := by
    refine Subtype.ext ?_
    simp only [map_nsmul, AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul]
    abel
  obtain ⟨a₃, a₄, b, hb₁, -, ha⟩ := AddMonoidHom.isIntegral_iff.1 hθ hrel
  have hk₃ : ((θ (single j 1) : N →+ ℤ) v).toNat ≤ a₃ k := by
    have := DFunLike.congr_fun ha k
    simp only [add_apply, smul_apply, Finsupp.single_apply, Ne.symm hjk, ↓reduceIte, smul_eq_mul,
      mul_zero, mul_one, zero_add] at this
    omega
  have hfv := congrArg (fun x : dualSemigroup hi σ ↦ (x : N →+ ℤ) v) hb₁
  simp only [AddSubmonoid.coe_add, add_apply, AddMonoidHom.smul_apply, hmv,
    smul_zero] at hfv
  -- Now `0 = (θ a₃) v + b v ≥ a₃ k * β ≥ α * β > 0`.
  nlinarith [mul_le_coe_apply (fun l ↦ hnonneg (θ (single l 1))) a₃ k, hnonneg b,
    (by omega : (θ (single j 1) : N →+ ℤ) v ≤ a₃ k)]

include hσ in
/-- **The cone criterion for integrality.** A homomorphism `θ` from the free commutative monoid
on `ι` into the dual semigroup of a toric cone `σ` is integral exactly when, for every ray of `σ`,
at most one coordinate character `θ eⱼ` is positive at the primitive generator of the ray. -/
theorem isIntegral_iff_forall_toricRay_subsingleton (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ) :
    θ.IsIntegral ↔ ∀ ρ : ToricRay σ,
      {j | 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)}.Subsingleton :=
  ⟨subsingleton_of_isIntegral hσ, isIntegral_of_forall_subsingleton hσ θ⟩

include hσ in
/-- An integral homomorphism `θ` from the free commutative monoid on `ι` into the dual semigroup
of a toric cone is injective as soon as no coordinate character `θ eⱼ` is a unit: each `θ eⱼ` is
then positive at some primitive ray generator `v`, where every other coordinate character
vanishes, so `(θ a) v = a j * (θ eⱼ) v` recovers `a j`. -/
theorem injective_of_isIntegral {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ} (hθ : θ.IsIntegral)
    (h0 : ∀ j, ¬ IsAddUnit (θ (single j 1))) : Function.Injective θ := by
  intro a a' haa'
  ext j
  -- Some primitive ray generator is positive on `θ eⱼ`, as otherwise `-θ eⱼ` is nonnegative on `σ`.
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ToricRay σ,
      0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) := by
    by_contra! hle
    have hneg : -(θ (single j 1) : N →+ ℤ) ∈ dualSemigroup hi σ :=
      (mem_dualSemigroup_iff_primitiveGenerator hi hσ _).2 fun ρ ↦ by simpa using hle ρ
    exact h0 j ((AddSubmonoid.isAddUnit_iff_neg_mem _).2 hneg)
  have hzero (k : ι) (hk : k ≠ j) :
      (θ (single k 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) = 0 :=
    apply_primitiveGenerator_eq_zero_of_subsingleton hσ
      ((isIntegral_iff_forall_toricRay_subsingleton hσ θ).1 hθ ρ) hρ hk
  have h := congrArg (fun x : dualSemigroup hi σ ↦ (x : N →+ ℤ) (primitiveGenerator hi hσ ρ)) haa'
  rw [coe_apply_eq_mul hzero a, coe_apply_eq_mul hzero a'] at h
  exact_mod_cast mul_right_cancel₀ hρ.ne' h

include hσ in
/-- An integral homomorphism `θ` from the free commutative monoid on `ι` into the dual semigroup
of a toric cone spanning the ambient space is injective as soon as no coordinate character `θ eⱼ`
is zero: the dual semigroup is then sharp, so a nonzero `θ eⱼ` is not a unit. -/
theorem injective_of_isIntegral_of_span_eq_top {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ}
    (hθ : θ.IsIntegral) (hspan : Submodule.span ℝ (σ : Set V) = ⊤)
    (h0 : ∀ j, θ (single j 1) ≠ 0) : Function.Injective θ :=
  injective_of_isIntegral hσ hθ fun j ↦ (isAddUnit_iff_eq_zero_of_span_eq_top hspan).not.2 (h0 j)

include hσ in
/-- **The cone criterion for flatness.** Suppose no coordinate character is a unit. Over any
nonzero commutative ring the map of monoid algebras is flat exactly when each primitive ray
generator is positive on at most one coordinate character. For a spanning cone the nonunit
hypothesis just says that each coordinate character is nonzero
(`isAddUnit_iff_eq_zero_of_span_eq_top`). -/
theorem flat_mapDomainRingHom_iff_forall_toricRay_subsingleton (R : Type*) [CommRing R]
    [Nontrivial R] (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ)
    (h0 : ∀ j, ¬ IsAddUnit (θ (single j 1))) :
    (AddMonoidAlgebra.mapDomainRingHom R θ).Flat ↔ ∀ ρ : ToricRay σ,
      {j | 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)}.Subsingleton := by
  rw [← isIntegral_iff_forall_toricRay_subsingleton hσ θ]
  exact ⟨θ.isIntegral_of_flat_mapDomainRingHom,
    fun hθ ↦ hθ.flat_mapDomainRingHom (injective_of_isIntegral hσ hθ h0) R⟩

/-! ### The face form of the cone criterion -/

/-- The real-linear map `V → ℝ^ι` whose coordinates are the real extensions of the coordinate
characters `θ eⱼ`. Identifying `σ` with the cone `Hom(P, ℝ≥0)` of the dual semigroup `P`, its
restriction to `σ` is the map `σ → ℝ^ι≥0` dual to `θ`. -/
noncomputable def dualConeMap (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ) : V →ₗ[ℝ] ι → ℝ :=
  LinearMap.pi fun j ↦ hi.realCharacter (θ (single j 1))

@[simp]
theorem dualConeMap_apply (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ) (x : V) (j : ι) :
    dualConeMap θ x j = hi.realCharacter (θ (single j 1)) x :=
  (rfl)

/-- The map dual to `θ` sends the cone `σ` into the nonnegative orthant. -/
theorem dualConeMap_nonneg (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ) {x : V} (hx : x ∈ σ) :
    0 ≤ dualConeMap θ x :=
  fun j ↦ (mem_dualSemigroup hi _).1 (θ (single j 1)).property hx

/-- The additive map `N → ℤ^ι` whose coordinates are the coordinate characters `θ eⱼ`. It is the
integral form of the map `dualConeMap θ` dual to `θ`, sending the lattice `N` of `σ` to the lattice
`ℤ^ι` of the nonnegative orthant. -/
noncomputable def dualLatticeMap (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ) : N →+ ι → ℤ :=
  AddMonoidHom.pi fun j ↦ (θ (single j 1) : N →+ ℤ)

@[simp]
theorem dualLatticeMap_apply (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ) (n : N) (j : ι) :
    dualLatticeMap θ n j = (θ (single j 1) : N →+ ℤ) n :=
  (rfl)

/-- On lattice points, the real map dual to `θ` is the lattice map dual to `θ` followed by the
inclusion `ℤ^ι → ℝ^ι`. -/
theorem dualConeMap_apply_eq_compLeft_dualLatticeMap (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ)
    (n : N) :
    dualConeMap θ (i n) = (Int.castAddHom ℝ).compLeft ι (dualLatticeMap θ n) := by
  ext j
  simp

/-- If `θ eⱼ` is the only coordinate character positive at the primitive generator `v` of a ray,
then the lattice map dual to `θ` sends `v` to `(θ eⱼ) v • eⱼ`. -/
theorem dualLatticeMap_primitiveGenerator_eq_smul_single [DecidableEq ι]
    {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ} {ρ : ToricRay σ} {j : ι}
    (h : {j | 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)}.Subsingleton)
    (hj : 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)) :
    dualLatticeMap θ (primitiveGenerator hi hσ ρ) =
      (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) • Pi.single j 1 := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk, apply_primitiveGenerator_eq_zero_of_subsingleton hσ h hj hk]

/-- If `θ eⱼ` is the only coordinate character positive at the primitive generator `v` of a ray,
then the real map dual to `θ` sends `v` to `(θ eⱼ) v • eⱼ`. -/
theorem dualConeMap_primitiveGenerator_eq_smul_single [DecidableEq ι]
    {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ} {ρ : ToricRay σ} {j : ι}
    (h : {j | 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)}.Subsingleton)
    (hj : 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)) :
    dualConeMap θ (i (primitiveGenerator hi hσ ρ)) =
      ((θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) : ℝ) • Pi.single j 1 := by
  rw [dualConeMap_apply_eq_compLeft_dualLatticeMap,
    dualLatticeMap_primitiveGenerator_eq_smul_single hσ h hj]
  ext k
  simp [Pi.single_apply]

/-- The coordinates `j` whose character `θ eⱼ` is positive at the primitive generator of some ray
of `σ` lying in the face `F`. -/
def faceSupport (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ) (F : σ.Face) : Set ι :=
  {j | ∃ ρ : ToricRay σ, i (primitiveGenerator hi hσ ρ) ∈ F ∧
    0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)}

@[simp]
theorem mem_faceSupport {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ} {F : σ.Face} {j : ι} :
    j ∈ faceSupport hσ θ F ↔ ∃ ρ : ToricRay σ, i (primitiveGenerator hi hσ ρ) ∈ F ∧
      0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) :=
  Iff.rfl

/-- If at most one coordinate character is positive at each primitive ray generator, the face
support of every face is finite. -/
theorem finite_faceSupport {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ}
    (h : ∀ ρ : ToricRay σ,
      {j | 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)}.Subsingleton)
    (F : σ.Face) : (faceSupport hσ θ F).Finite := by
  have := ToricRay.finite_of_fg hσ.fg
  exact (Set.finite_iUnion fun ρ ↦ (h ρ).finite).subset
    fun j ⟨ρ, _, hj⟩ ↦ Set.mem_iUnion.2 ⟨ρ, hj⟩

/-- Outside the face support of `F`, every coordinate of the map dual to `θ` vanishes on `F`. -/
theorem dualConeMap_apply_eq_zero_of_notMem_faceSupport {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ}
    {F : σ.Face} {j : ι} (hj : j ∉ faceSupport hσ θ F) {z : V} (hz : z ∈ F) :
    dualConeMap θ z j = 0 := by
  rw [dualConeMap_apply]
  exact (hσ.realCharacter_eq_zero_on_face_iff hi F _).2 (fun ρ hρF ↦ le_antisymm
    (not_lt.1 fun hpos ↦ hj (mem_faceSupport hσ |>.2 ⟨ρ, hρF, hpos⟩))
    (apply_primitiveGenerator_nonneg hi hσ ρ _)) z hz

include hσ in
/-- If the image of a ray of `σ` under the map dual to `θ` is a face of the nonnegative orthant,
then at most one coordinate character is positive at the primitive generator `v` of the ray:
were `w = θ^* v` positive in two coordinates `j ≠ k`, the face property applied to
`w = wⱼ eⱼ + (w - wⱼ eⱼ)` would put `wⱼ eⱼ` on the half-line through `w`. -/
private theorem subsingleton_of_isFaceOf_map {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ}
    {ρ : ToricRay σ}
    (h : (ρ.toPointedCone.map (dualConeMap θ)).IsFaceOf (PointedCone.nonneg ℝ (ι → ℝ))) :
    {j | 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)}.Subsingleton := by
  classical
  intro j hj k hk
  by_contra hjk
  rw [Set.mem_ofPred_eq] at hj hk
  set v := primitiveGenerator hi hσ ρ
  have hvρ : i v ∈ ρ := primitiveGenerator_mem hi hσ ρ
  set w := dualConeMap θ (i v) with hw
  have hw0 : 0 ≤ w := dualConeMap_nonneg θ (ρ.val.isFaceOf.le hvρ)
  have hwj : 0 < w j := by simpa [hw] using hj
  have hwk : 0 < w k := by simpa [hw] using hk
  -- The face property puts `wⱼ eⱼ` in the image of the ray.
  have hmem : Pi.single j (w j) ∈ ρ.toPointedCone.map (dualConeMap θ) := by
    refine h.mem_of_add_mem_left (y := w - Pi.single j (w j)) ?_ ?_ ?_
    · exact (PointedCone.mem_nonneg ℝ (ι → ℝ)).2 (Pi.single_nonneg.2 hwj.le)
    · refine (PointedCone.mem_nonneg ℝ (ι → ℝ)).2 fun l ↦ ?_
      by_cases hl : l = j
      · subst hl
        simp
      · simpa [hl] using hw0 l
    · rw [add_sub_cancel]
      exact ⟨i v, hvρ, rfl⟩
  -- The image of the ray is the half-line through `w`.
  obtain ⟨x, hxρ, hxw⟩ := PointedCone.mem_map.1 hmem
  rw [ρ.eq_hull_singleton (hσ.salient.anti ρ.val.isFaceOf.le) hvρ
    (by simpa using hi.injective.ne (primitiveGenerator_ne_zero hi hσ ρ))] at hxρ
  obtain ⟨r, -, rfl⟩ := PointedCone.mem_hull_singleton.1 hxρ
  have hk' := congrFun hxw k
  have hj' := congrFun hxw j
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne' hjk] at hk' hj'
  rw [← hw] at hk' hj'
  have hr : r = 0 := (mul_eq_zero.1 hk').resolve_right hwk.ne'
  rw [hr, zero_mul] at hj'
  exact hwj.ne hj'

include hσ in
/-- If at most one coordinate character is positive at each primitive ray generator, the map dual
to `θ` sends every face `F` of `σ` onto the face of the nonnegative orthant spanned by the
coordinates `j` with `θ eⱼ` positive at a primitive ray generator in `F`. -/
private theorem isFaceOf_map_of_forall_subsingleton {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ}
    (h : ∀ ρ : ToricRay σ,
      {j | 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)}.Subsingleton)
    (F : σ.Face) :
    (F.toPointedCone.map (dualConeMap θ)).IsFaceOf (PointedCone.nonneg ℝ (ι → ℝ)) := by
  classical
  set S := faceSupport hσ θ F
  have hSfin : S.Finite := finite_faceSupport hσ h F
  -- Every coordinate vector `eⱼ` with `j ∈ S` lies in the image.
  have hsingle (j : ι) (hj : j ∈ S) :
      Pi.single j 1 ∈ F.toPointedCone.map (dualConeMap θ) := by
    obtain ⟨ρ, hρF, hpos⟩ := (mem_faceSupport hσ).1 hj
    set c := (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)
    have hc : (0 : ℝ) < c := by exact_mod_cast hpos
    refine PointedCone.mem_map.2 ⟨(c : ℝ)⁻¹ • i (primitiveGenerator hi hσ ρ),
      F.toPointedCone.smul_mem (inv_nonneg.2 hc.le) hρF, ?_⟩
    rw [map_smul, dualConeMap_primitiveGenerator_eq_smul_single hσ (h ρ) hpos, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  refine PointedCone.IsFaceOf.of_mem_of_add_mem_left ?_ fun {x y} hx hy hxy ↦ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact dualConeMap_nonneg θ (F.isFaceOf.le hz)
  · -- `x` is nonnegative and vanishes outside `S`, so it is a nonnegative combination of the
    -- coordinate vectors `eⱼ` with `j ∈ S`.
    obtain ⟨z, hz, hzxy⟩ := PointedCone.mem_map.1 hxy
    have hx' := (PointedCone.mem_nonneg ℝ (ι → ℝ)).1 hx
    have hy' := (PointedCone.mem_nonneg ℝ (ι → ℝ)).1 hy
    have hxS (j : ι) (hj : j ∉ S) : x j = 0 := by
      have := congrFun hzxy j
      rw [dualConeMap_apply_eq_zero_of_notMem_faceSupport hσ hj hz, Pi.add_apply] at this
      linarith [show 0 ≤ x j from hx' j, show 0 ≤ y j from hy' j]
    have hsum : x = ∑ j ∈ hSfin.toFinset, x j • Pi.single j (1 : ℝ) := by
      ext k
      by_cases hk : k ∈ S <;> simp [Finset.sum_apply, Pi.single_apply, hk, hxS]
    rw [hsum]
    exact Submodule.sum_mem _ fun j hj ↦
      PointedCone.smul_mem _ (hx' j) (hsingle j (hSfin.mem_toFinset.1 hj))

include hσ in
/-- **The face form of the cone criterion.** At most one coordinate character `θ eⱼ` is positive at
the primitive generator of each ray of a toric cone `σ` exactly when the map `σ → ℝ^ι≥0` dual to
`θ` sends every face of `σ` onto a face of the nonnegative orthant. -/
theorem forall_toricRay_subsingleton_iff_forall_isFaceOf_map_dualConeMap
    (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ) :
    (∀ ρ : ToricRay σ,
      {j | 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)}.Subsingleton) ↔
      ∀ F : σ.Face,
        (F.toPointedCone.map (dualConeMap θ)).IsFaceOf (PointedCone.nonneg ℝ (ι → ℝ)) :=
  ⟨fun h ↦ isFaceOf_map_of_forall_subsingleton hσ h,
    fun h ρ ↦ subsingleton_of_isFaceOf_map hσ (h ρ.val)⟩

include hσ in
/-- **The cone criterion for integrality, face form.** A homomorphism `θ` from the free commutative
monoid on `ι` into the dual semigroup of a toric cone `σ` is integral exactly when the map
`σ → ℝ^ι≥0` dual to `θ` sends every face of `σ` onto a face of the nonnegative orthant. -/
theorem isIntegral_iff_forall_isFaceOf_map_dualConeMap (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ) :
    θ.IsIntegral ↔ ∀ F : σ.Face,
      (F.toPointedCone.map (dualConeMap θ)).IsFaceOf (PointedCone.nonneg ℝ (ι → ℝ)) :=
  (isIntegral_iff_forall_toricRay_subsingleton hσ θ).trans
    (forall_toricRay_subsingleton_iff_forall_isFaceOf_map_dualConeMap hσ θ)

end TauCeti.Toric
