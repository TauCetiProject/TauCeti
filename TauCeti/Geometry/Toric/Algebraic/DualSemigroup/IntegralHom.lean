/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.Integral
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

If moreover `σ` spans the ambient space (so `P` is sharp) and no `tⱼ` vanishes, an integral `θ`
is injective.

## Main declarations

* `TauCeti.Toric.exists_mem_dualSemigroup_apply_primitiveGenerator_eq_zero_and_pos`: each ray of a
  toric cone is cut out by a character vanishing at its primitive generator and positive at the
  primitive generators of all other rays.
* `TauCeti.Toric.isIntegral_iff_forall_toricRay_subsingleton`: the cone criterion for integrality.
* `TauCeti.Toric.injective_of_isIntegral`: integral homomorphisms with nonzero coordinate
  characters into the dual semigroup of a spanning cone are injective.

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

/-- Every ray `ρ` of a toric cone `σ` is cut out by a character `m` of the dual semigroup: `m`
vanishes at the primitive generator of `ρ` and is strictly positive at the primitive generator of
every other ray of `σ`. -/
theorem exists_mem_dualSemigroup_apply_primitiveGenerator_eq_zero_and_pos
    (hi : IsIntegralLattice i) (hσ : IsToricCone i σ) (ρ : ToricRay σ) :
    ∃ m ∈ dualSemigroup hi σ, m (primitiveGenerator hi hσ ρ) = 0 ∧
      ∀ ρ' : ToricRay σ, ρ' ≠ ρ → 0 < m (primitiveGenerator hi hσ ρ') := by
  obtain ⟨m, hm, hmρ⟩ : ∃ m ∈ dualSemigroup hi σ,
      σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m)) = ρ.toPointedCone :=
    hσ.rational.exists_mem_dualSemigroup_inf_ker_eq hi ρ.val.isFaceOf
  -- A primitive generator lies on `ρ` exactly when `m` vanishes there.
  have hmem (ρ' : ToricRay σ) (h0 : m (primitiveGenerator hi hσ ρ') = 0) :
      i (primitiveGenerator hi hσ ρ') ∈ ρ.toPointedCone := by
    rw [← hmρ]
    refine ⟨ρ'.val.isFaceOf.le (primitiveGenerator_mem hi hσ ρ'), ?_⟩
    rw [SetLike.mem_coe, PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker,
      hi.realCharacter_apply, h0, Int.cast_zero]
  refine ⟨m, hm, ?_, fun ρ' hρ' ↦ ?_⟩
  · have hv : i (primitiveGenerator hi hσ ρ) ∈
        σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter m)) := by
      rw [hmρ]
      exact primitiveGenerator_mem hi hσ ρ
    exact_mod_cast (hi.realCharacter_apply m _).symm.trans hv.2
  · refine lt_of_le_of_ne ((mem_dualSemigroup_iff_primitiveGenerator hi hσ m).1 hm ρ') fun h0 ↦
      hρ' (ToricRay.eq_of_toPointedCone_le hσ.salient ?_)
    exact ρ'.toPointedCone_le_of_mem (hσ.salient.anti ρ'.val.isFaceOf.le)
      (primitiveGenerator_mem hi hσ ρ')
      (by simpa using hi.injective.ne (primitiveGenerator_ne_zero hi hσ ρ')) (hmem ρ' h0.symm)

/-- The value of `θ a` at a lattice vector is the corresponding combination of the values of the
coordinate characters `θ eₖ`. -/
private theorem coe_apply_eq_sum (θ : (ι →₀ ℕ) →+ dualSemigroup hi σ) (a : ι →₀ ℕ) (v : N) :
    (θ a : N →+ ℤ) v = a.sum fun k n ↦ (n : ℤ) * (θ (single k 1) : N →+ ℤ) v := by
  let g : (ι →₀ ℕ) →+ ℤ := (AddMonoidHom.eval v).comp ((dualSemigroup hi σ).subtype.comp θ)
  have hg (b : ι →₀ ℕ) : g b = (θ b : N →+ ℤ) v := rfl
  rw [← hg, ← a.sum_single, map_finsuppSum, a.sum_single]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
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
    simp only [AddSubmonoid.coe_add, AddMonoidHom.add_apply] at hval
    have hb₁ := apply_primitiveGenerator_nonneg hi hσ ρ b₁
    have hb₂ := apply_primitiveGenerator_nonneg hi hσ ρ b₂
    rw [AddMonoidHom.sub_apply]
    by_cases hpos : ∃ j, 0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ)
    · obtain ⟨j, hj⟩ := hpos
      have hzero : ∀ k, k ≠ j → (θ (single k 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) = 0 :=
        fun k hk ↦ le_antisymm (not_lt.1 fun hk' ↦ hk (h ρ hk' hj))
          (apply_primitiveGenerator_nonneg hi hσ ρ _)
      rw [coe_apply_eq_mul hzero a₁, coe_apply_eq_mul hzero a₂] at hval
      rw [coe_apply_eq_mul hzero (a₂ - c), Finsupp.tsub_apply, Finsupp.inf_apply]
      rcases le_total (a₁ j) (a₂ j) with hle | hle
      · rw [inf_eq_left.2 hle, Nat.cast_sub hle]
        nlinarith
      · rw [inf_eq_right.2 hle, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]
        exact hb₁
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
    simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply,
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
  simp only [AddSubmonoid.coe_add, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, hmv,
    smul_zero] at hfv
  -- Now `0 = (θ a₃) v + b v ≥ a₃ k * β ≥ α * β > 0`.
  nlinarith [mul_le_coe_apply
      (fun l ↦ hv ▸ apply_primitiveGenerator_nonneg hi hσ ρ (θ (single l 1))) a₃ k,
    hv ▸ apply_primitiveGenerator_nonneg hi hσ ρ b, (by omega : (θ (single j 1) : N →+ ℤ) v ≤ a₃ k)]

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
of a toric cone spanning the ambient space (so that the dual semigroup is sharp) is injective as
soon as no coordinate character `θ eⱼ` is zero: each `θ eⱼ` is positive at some primitive ray
generator `v`, where every other coordinate character vanishes, so `(θ a) v = a j * (θ eⱼ) v`
recovers `a j`. -/
theorem injective_of_isIntegral {θ : (ι →₀ ℕ) →+ dualSemigroup hi σ} (hθ : θ.IsIntegral)
    (hspan : Submodule.span ℝ (σ : Set V) = ⊤) (h0 : ∀ j, θ (single j 1) ≠ 0) :
    Function.Injective θ := by
  intro a a' haa'
  ext j
  -- Some primitive ray generator is positive on `θ eⱼ`.
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ToricRay σ,
      0 < (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) := by
    by_contra! hle
    refine h0 j (Subtype.ext (hi.realCharacter_injective ?_))
    have hzero (ρ : ToricRay σ) : (θ (single j 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) = 0 :=
      le_antisymm (hle ρ) (apply_primitiveGenerator_nonneg hi hσ ρ _)
    have hneg : -(θ (single j 1) : N →+ ℤ) ∈ dualSemigroup hi σ :=
      (mem_dualSemigroup_iff_primitiveGenerator hi hσ _).2 fun ρ ↦ by simp [hzero ρ]
    rw [AddSubmonoid.coe_zero, map_zero]
    refine LinearMap.ext_on hspan fun x hx ↦ le_antisymm ?_ ((mem_dualSemigroup hi _).1
      (θ (single j 1)).property hx)
    simpa using (mem_dualSemigroup hi _).1 hneg hx
  have hzero (k : ι) (hk : k ≠ j) :
      (θ (single k 1) : N →+ ℤ) (primitiveGenerator hi hσ ρ) = 0 :=
    le_antisymm (not_lt.1 fun hk' ↦ hk
      ((isIntegral_iff_forall_toricRay_subsingleton hσ θ).1 hθ ρ hk' hρ))
      (apply_primitiveGenerator_nonneg hi hσ ρ _)
  have h := congrArg (fun x : dualSemigroup hi σ ↦ (x : N →+ ℤ) (primitiveGenerator hi hσ ρ)) haa'
  rw [coe_apply_eq_mul hzero a, coe_apply_eq_mul hzero a'] at h
  exact_mod_cast mul_right_cancel₀ hρ.ne' h

end TauCeti.Toric
