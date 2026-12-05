/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.FiniteBiproducts
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Annihilator
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.WeakKernels

/-!
# Tests: finitely generated projective modules without weak kernels

For a field `k`, let `A = k[x, y₀, y₁, …]/(x yᵢ)ᵢ`. The annihilator of `x` contains every `yᵢ`
but is not finitely generated: finitely many of its elements involve only finitely many `yᵢ`, and
sending those `yᵢ` and `x` to `0` and every other `yᵢ` to `1` kills them but not the remaining
`yᵢ`. Here it is used that an element killed by `x` has constant term `0`, as one sees in `k[x]`
after sending every `yᵢ` to `0`. So multiplication by `x` has no weak kernel among finitely
generated projective `A`-modules, and by the Freyd-Auslander criterion the finitely presented
functors on them are not closed under kernels.
-/

public section

namespace TauCeti

open CategoryTheory Limits MvPolynomial

universe u

variable (k : Type u) [Field k]

/-- The relations `x yᵢ` of `k[x, y₀, y₁, …]`, with `x = X none` and `yᵢ = X (some i)`. -/
noncomputable abbrev nonNoetherianIdeal : Ideal (MvPolynomial (Option ℕ) k) :=
  Ideal.span (Set.range fun i : ℕ ↦ X none * X (some i))

/-- The ring `k[x, y₀, y₁, …]/(x yᵢ)ᵢ`. -/
abbrev NonNoetherianRing : Type u := MvPolynomial (Option ℕ) k ⧸ nonNoetherianIdeal k

/-- A ring hom from `k[x, y₀, y₁, …]` with `x yᵢ ↦ 0` descends to the quotient by the `x yᵢ`. -/
noncomputable def NonNoetherianRing.lift {S : Type*} [CommRing S] [Algebra k S] (f : Option ℕ → S)
    (hf : ∀ i, f none * f (some i) = 0) : NonNoetherianRing k →+* S :=
  Ideal.Quotient.lift _ (eval₂Hom (algebraMap k S) f) fun _ hg ↦ RingHom.mem_ker.1 <|
    (Ideal.span_le (I := RingHom.ker _)).2 (by rintro _ ⟨i, rfl⟩; simp [hf]) hg

/-- The constant term, sending `x` and every `yᵢ` to `0`. -/
noncomputable abbrev NonNoetherianRing.constantCoeff : NonNoetherianRing k →+* k :=
  NonNoetherianRing.lift k (fun _ ↦ 0) fun _ ↦ zero_mul 0

/-- An element killed by `x` has constant term `0`. -/
theorem NonNoetherianRing.constantCoeff_eq_zero_of_mul_eq_zero (g : NonNoetherianRing k)
    (hg : Ideal.Quotient.mk (nonNoetherianIdeal k) (X none) * g = 0) :
    NonNoetherianRing.constantCoeff k g = 0 := by
  -- Send `x` to `X` and every `yᵢ` to `0` in `k[X]`.
  let ρ := NonNoetherianRing.lift k (S := Polynomial k) (fun v ↦ if v = none then .X else 0)
    fun _ ↦ by simp
  have hρ : ρ g = 0 := by
    have := congr(ρ $hg)
    rwa [map_mul, map_zero, mul_eq_zero, or_iff_right] at this
    simp [ρ, NonNoetherianRing.lift, Polynomial.X_ne_zero]
  have h : (Polynomial.evalRingHom 0).comp ρ = NonNoetherianRing.constantCoeff k :=
    Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun _ ↦ by simp [ρ,
      NonNoetherianRing.lift]) fun v ↦ by cases v <;> simp [ρ, NonNoetherianRing.lift])
  rw [← h, RingHom.comp_apply, hρ, map_zero]

/-- **The annihilator of `x` in `k[x, y₀, y₁, …]/(x yᵢ)ᵢ` is not finitely generated.** -/
theorem NonNoetherianRing.not_fg_ker_mulLeft :
    ¬ (LinearMap.ker (LinearMap.mulLeft (NonNoetherianRing k)
      (Ideal.Quotient.mk (nonNoetherianIdeal k) (X none)))).FG := by
  classical
  set K := LinearMap.ker (LinearMap.mulLeft (NonNoetherianRing k)
    (Ideal.Quotient.mk (nonNoetherianIdeal k) (X none)))
  have hK (g : NonNoetherianRing k) :
      g ∈ K ↔ Ideal.Quotient.mk (nonNoetherianIdeal k) (X none) * g = 0 := Iff.rfl
  rintro ⟨s, hs⟩
  choose G hG using fun g : NonNoetherianRing k ↦ Ideal.Quotient.mk_surjective g
  -- The variables occurring in lifts of the generators, together with `x`.
  let V : Finset (Option ℕ) := insert none (s.biUnion fun g ↦ (G g).vars)
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (V.preimage some (Option.some_injective _).injOn)
  let ψ := NonNoetherianRing.lift k (S := k) (fun v ↦ if v ∈ V then (0 : k) else 1)
    fun _ ↦ by simp [V]
  -- `ψ` agrees with the constant term on each generator, so it kills the annihilator of `x`.
  have hle : K ≤ RingHom.ker ψ := by
    rw [← hs, Submodule.span_le]
    intro g hg
    have hg' := (hK g).1 (hs ▸ Submodule.subset_span hg)
    rw [SetLike.mem_coe, RingHom.mem_ker, ← constantCoeff_eq_zero_of_mul_eq_zero k g hg', ← hG g]
    -- Both sides evaluate `G g`, at points that agree on its variables.
    refine hom_congr_vars (f₁ := eval₂Hom (algebraMap k k) _) (f₂ := eval₂Hom (algebraMap k k) _)
      (RingHom.ext fun _ ↦ by simp) (fun v hv _ ↦ ?_) rfl
    simp only [V, Finset.mem_insert, Finset.mem_biUnion]
    simp [show ∃ a ∈ s, v ∈ (G a).vars from ⟨g, hg, hv⟩]
  -- But `yₙ` is killed by `x`, and `ψ yₙ = 1`.
  have hy : Ideal.Quotient.mk (nonNoetherianIdeal k) (X (some n)) ∈ K := by
    rw [hK, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨n, rfl⟩
  have := RingHom.mem_ker.1 (hle hy)
  exact hn (Finset.mem_preimage.2 (by simpa [ψ, NonNoetherianRing.lift] using this))

/-- Multiplication by `x` has no weak kernel among finitely generated projective modules. -/
example : ¬ HasWeakKernel (FiniteProjectiveModules.mulLeftHom
    (Ideal.Quotient.mk (nonNoetherianIdeal k) (X none))) :=
  fun _ ↦ NonNoetherianRing.not_fg_ker_mulLeft k
    (FiniteProjectiveModules.fg_ker_mulLeft_of_hasWeakKernel _)

/-- By the Freyd-Auslander criterion, the finitely presented functors on finitely generated
projective modules over `k[x, y₀, y₁, …]/(x yᵢ)ᵢ` are not closed under kernels. -/
example : ¬ (isFinitelyPresentedFunctor
    (finiteProjectiveModules (NonNoetherianRing k)).FullSubcategory).IsClosedUnderKernels := by
  rw [← hasWeakKernels_iff_isClosedUnderKernels]
  exact fun _ ↦ NonNoetherianRing.not_fg_ker_mulLeft k
    (FiniteProjectiveModules.fg_ker_mulLeft_of_hasWeakKernel _)

end TauCeti
