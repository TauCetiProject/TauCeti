/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeakApproximation
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Weak approximation into the levels at finitely many places

Let `E` be a CM field, `V` a hermitian space with an adelic frame, `G_f` the finite adelic
unitary group and `Γ_{V,f} ⊆ G_f` the finite rational points of `V`. For a finite set `A` of
finite places, the level `K_A` (`TauCeti.finiteAdelicUnitaryGroup.integralOn E ι A`) is open, so
for `g, h ∈ G_f` the `x ∈ G_f` with `x g ∈ K_A` and `h x g h⁻¹ ∈ K_A` form a nonempty open set.
By weak approximation (`TauCeti.FramedHermitianSpace.denseRange_mul_ofFinite`) it contains an
element `γ_f k` with `γ_f ∈ Γ_{V,f}` and `k` trivial at the places of `A`; since membership in
`K_A` only depends on the components at the places of `A`
(`TauCeti.finiteAdelicUnitaryGroup.mul_mul_mem_integralOn_iff`), `γ_f` itself lies in it. No
definiteness of `V` is needed. With `A` the places above a prime `p`, this moves any `g ∈ G_f`
by a rational point into `G_f^{(p)} = K_A`, compatibly with conjugation by `h`.

## Main results

* `TauCeti.FramedHermitianSpace.exists_mem_finiteRationalPoints_mul_mem_integralOn`: for a finite
  set `A` of places and `g, h ∈ G_f` there is `γ ∈ Γ_{V,f}` with `γ g ∈ K_A` and
  `h (γ g) h⁻¹ ∈ K_A`.
* `TauCeti.FramedHermitianSpace.exists_mem_finiteRationalPoints_mul_mem_integralOn_natCast`: the
  same for `A` the places above a nonzero natural number `p`.
* `TauCeti.FramedHermitianSpace.exists_rep_mem_integralOn`: the classes `Γ_{V,f} \ G_f / J` have
  representatives in `K_A`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean`, declarations `New.exists_mul_mem_integralAbove`
and `New.exists_reps_integralAbove` (the counterpart of `exists_rep_mem_integralOn`), which are
stated for definite spaces and the places above a prime; here they hold for any framed space and
any finite set of places.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace FramedHermitianSpace

open finiteAdelicUnitaryGroup

variable {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- **Weak approximation into the level at finitely many places.** For a finite set `A` of finite
places and `g, h ∈ G_f`, there is a finite rational point `γ ∈ Γ_{V,f}` with `γ g ∈ K_A` and
`h (γ g) h⁻¹ ∈ K_A`. -/
theorem exists_mem_finiteRationalPoints_mul_mem_integralOn {A : Set (HeightOneSpectrum (𝓞 E))}
    (hA : A.Finite) (g h : finiteAdelicUnitaryGroup E ι) :
    ∃ γ ∈ V.finiteRationalPoints,
      γ * g ∈ integralOn E ι A ∧ h * (γ * g) * h⁻¹ ∈ integralOn E ι A := by
  -- The `y ∈ G(s)` with `y_f g ∈ K_A` and `h y_f g h⁻¹ ∈ K_A` form an open set containing
  -- `(1, g⁻¹)`.
  let f := adelicUnitaryGroup.finitePart E s
  have hf : Continuous fun y ↦ f y * g :=
    (adelicUnitaryGroup.continuous_finitePart s).mul continuous_const
  have hU : IsOpen {y : adelicUnitaryGroup E s |
      f y * g ∈ integralOn E ι A ∧ h * (f y * g) * h⁻¹ ∈ integralOn E ι A} :=
    ((isOpen_integralOn A).preimage hf).inter <| (isOpen_integralOn A).preimage <|
      (continuous_const.mul hf).mul continuous_const
  have h₀ : f (adelicUnitaryGroup.ofFinite E s g⁻¹) * g = 1 := by
    rw [adelicUnitaryGroup.finitePart_ofFinite, inv_mul_cancel]
  obtain ⟨⟨γ, k⟩, h₁, h₂⟩ := (V.denseRange_mul_ofFinite hA.toFinset).exists_mem_open hU
    ⟨adelicUnitaryGroup.ofFinite E s g⁻¹, by
      rw [Set.mem_ofPred_eq, h₀, mul_one, mul_inv_cancel]; exact ⟨one_mem _, one_mem _⟩⟩
  -- The correction `k` is trivial at the places of `A`.
  have hk : ∀ w ∈ A, proj E ι w k = 1 := fun w hw ↦
    mem_supportedOn_iff.1 k.property w fun hw' ↦ hw' (Or.inl (hA.mem_toFinset.2 hw))
  have hfγ : f γ ∈ V.finiteRationalPoints := by
    rw [finiteRationalPoints_eq_map]
    exact Subgroup.mem_map_of_mem _ γ.property
  have hγk : f ((γ : adelicUnitaryGroup E s) * adelicUnitaryGroup.ofFinite E s k) =
      f γ * k := by
    rw [map_mul, adelicUnitaryGroup.finitePart_ofFinite]
  rw [hγk] at h₁ h₂
  refine ⟨f γ, hfγ, (mul_mul_mem_integralOn_iff hk).1 h₁, ?_⟩
  simpa only [mul_assoc] using (mul_mul_mem_integralOn_iff (a := h * f γ) (b := g * h⁻¹) hk).1
    (by simpa only [mul_assoc] using h₂)

/-- **Weak approximation above `p`.** For a nonzero natural number `p` and `g, h ∈ G_f`, there is
a finite rational point `γ ∈ Γ_{V,f}` such that `γ g` and `h (γ g) h⁻¹` lie in the level at the
places above `p`. -/
theorem exists_mem_finiteRationalPoints_mul_mem_integralOn_natCast {p : ℕ} (hp : p ≠ 0)
    (g h : finiteAdelicUnitaryGroup E ι) :
    ∃ γ ∈ V.finiteRationalPoints,
      γ * g ∈ integralOn E ι {w | (p : 𝓞 E) ∈ w.asIdeal} ∧
        h * (γ * g) * h⁻¹ ∈ integralOn E ι {w | (p : 𝓞 E) ∈ w.asIdeal} :=
  V.exists_mem_finiteRationalPoints_mul_mem_integralOn
    (finite_setOf_mem_asIdeal (Nat.cast_ne_zero.2 hp)) g h

/-- **Representatives integral at finitely many places.** For a finite set `A` of finite places
and a subgroup `J` of `G_f`, the classes `Γ_{V,f} \ G_f / J` have a family of representatives in
`K_A`. -/
theorem exists_rep_mem_integralOn (J : Subgroup (finiteAdelicUnitaryGroup E ι))
    {A : Set (HeightOneSpectrum (𝓞 E))} (hA : A.Finite) :
    ∃ c : DoubleCoset.Quotient (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
        (J : Set (finiteAdelicUnitaryGroup E ι)) → finiteAdelicUnitaryGroup E ι,
      (∀ q, DoubleCoset.mk V.finiteRationalPoints J (c q) = q) ∧
        ∀ q, c q ∈ integralOn E ι A := by
  choose γ hγ hint _ using fun q : DoubleCoset.Quotient (V.finiteRationalPoints :
    Set (finiteAdelicUnitaryGroup E ι)) (J : Set (finiteAdelicUnitaryGroup E ι)) ↦
      V.exists_mem_finiteRationalPoints_mul_mem_integralOn hA q.out 1
  refine ⟨fun q ↦ γ q * q.out, fun q ↦ ?_, hint⟩
  conv_rhs => rw [← DoubleCoset.out_eq' q]
  exact DoubleCoset.eq.mpr ⟨(γ q)⁻¹, inv_mem (hγ q), 1, one_mem _,
    by rw [inv_mul_cancel_left, mul_one]⟩

end FramedHermitianSpace

end TauCeti
