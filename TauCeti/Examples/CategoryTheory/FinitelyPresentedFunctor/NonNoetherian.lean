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

For a nontrivial commutative ring `k`, let `A = k[x, y₀, y₁, …]/(x yᵢ)ᵢ`. The annihilator of `x`
contains every `yᵢ` but is not finitely generated: finitely many of its elements involve only
finitely many `yᵢ`, and sending those `yᵢ` and `x` to `0` and every other `yᵢ` to `1` kills them
but not the remaining `yᵢ`. Here it is used that an element killed by `x` has constant term `0`, as
one sees in `k[x]` after sending every `yᵢ` to `0`. So multiplication by `x` has no weak kernel
among finitely generated projective `A`-modules. By the Freyd-Auslander criterion the finitely
presented functors on them are not closed under kernels; and since kernels in `mod (proj A)`,
however computed, would give weak kernels in `proj A`, the category `mod (proj A)` has no kernels
and is not abelian.
-/

public section

namespace TauCeti.Examples.NonNoetherianFreyd

open CategoryTheory Limits MvPolynomial

universe u

variable (k : Type u) [CommRing k]

/-- The relations `x yᵢ` of `k[x, y₀, y₁, …]`, with `x = X none` and `yᵢ = X (some i)`. -/
noncomputable abbrev xyRelations : Ideal (MvPolynomial (Option ℕ) k) :=
  Ideal.span (Set.range fun i : ℕ ↦ X none * X (some i))

/-- The ring `k[x, y₀, y₁, …]/(x yᵢ)ᵢ`. -/
abbrev XYQuotient : Type u := MvPolynomial (Option ℕ) k ⧸ xyRelations k

/-- A ring hom from `k[x, y₀, y₁, …]` with `x yᵢ ↦ 0` descends to the quotient by the `x yᵢ`. -/
private noncomputable def lift {S : Type*} [CommRing S] [Algebra k S] (f : Option ℕ → S)
    (hf : ∀ i, f none * f (some i) = 0) : XYQuotient k →+* S :=
  Ideal.Quotient.lift _ (eval₂Hom (algebraMap k S) f) fun _ hg ↦ RingHom.mem_ker.1 <|
    (Ideal.span_le (I := RingHom.ker _)).2 (by rintro _ ⟨i, rfl⟩; simp [hf]) hg

@[simp]
private theorem lift_mk {S : Type*} [CommRing S] [Algebra k S] (f : Option ℕ → S)
    (hf : ∀ i, f none * f (some i) = 0) (p : MvPolynomial (Option ℕ) k) :
    lift k f hf (Ideal.Quotient.mk _ p) = eval₂Hom (algebraMap k S) f p :=
  Ideal.Quotient.lift_mk _ _ _

/-- The constant term, sending `x` and every `yᵢ` to `0`. -/
private noncomputable abbrev constantCoeff : XYQuotient k →+* k :=
  lift k (fun _ ↦ 0) fun _ ↦ zero_mul 0

/-- An element killed by `x` has constant term `0`. -/
private theorem constantCoeff_eq_zero_of_mul_eq_zero (g : XYQuotient k)
    (hg : Ideal.Quotient.mk (xyRelations k) (X none) * g = 0) : constantCoeff k g = 0 := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
  -- Send `x` to `X` and every `yᵢ` to `0` in `k[X]`; `X` is monic, so it kills only `0`.
  let f : Option ℕ → Polynomial k := fun v ↦ if v = none then .X else 0
  have hρ : eval₂Hom (algebraMap k (Polynomial k)) f g = 0 := by
    have := congr(lift k f (fun _ ↦ by simp [f]) $hg)
    rwa [map_mul, map_zero, lift_mk, lift_mk, eval₂Hom_X', show f none = .X by simp [f],
      Polynomial.monic_X.mul_right_eq_zero_iff] at this
  have h : (Polynomial.evalRingHom 0).comp (eval₂Hom (algebraMap k (Polynomial k)) f) =
      eval₂Hom (algebraMap k k) fun _ ↦ 0 :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun v ↦ by cases v <;> simp [f]
  rw [constantCoeff, lift_mk, ← h, RingHom.comp_apply, hρ, map_zero]

variable [Nontrivial k]

/-- **The annihilator of `x` in `k[x, y₀, y₁, …]/(x yᵢ)ᵢ` is not finitely generated.** -/
theorem not_fg_ker_mulLeft :
    ¬ (LinearMap.ker (LinearMap.mulLeft (XYQuotient k)
      (Ideal.Quotient.mk (xyRelations k) (X none)))).FG := by
  classical
  set K := LinearMap.ker (LinearMap.mulLeft (XYQuotient k)
    (Ideal.Quotient.mk (xyRelations k) (X none)))
  have hK (g : XYQuotient k) :
      g ∈ K ↔ Ideal.Quotient.mk (xyRelations k) (X none) * g = 0 := Iff.rfl
  rintro ⟨s, hs⟩
  choose G hG using fun g : XYQuotient k ↦ Ideal.Quotient.mk_surjective g
  -- The variables occurring in lifts of the generators, together with `x`.
  let V : Finset (Option ℕ) := insert none (s.biUnion fun g ↦ (G g).vars)
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (V.preimage some (Option.some_injective _).injOn)
  let ψ := lift k (S := k) (fun v ↦ if v ∈ V then (0 : k) else 1) fun _ ↦ by simp [V]
  -- `ψ` agrees with the constant term on each generator, so it kills the annihilator of `x`.
  have hle : K ≤ RingHom.ker ψ := by
    rw [← hs, Submodule.span_le]
    intro g hg
    have hg' := (hK g).1 (hs ▸ Submodule.subset_span hg)
    rw [SetLike.mem_coe, RingHom.mem_ker, ← constantCoeff_eq_zero_of_mul_eq_zero k g hg', ← hG g]
    simp only [ψ, constantCoeff, lift_mk]
    -- Both sides evaluate `G g`, at points that agree on its variables.
    refine hom_congr_vars (RingHom.ext fun _ ↦ by simp) (fun v hv _ ↦ ?_) rfl
    simp only [V, Finset.mem_insert, Finset.mem_biUnion]
    simp [show ∃ a ∈ s, v ∈ (G a).vars from ⟨g, hg, hv⟩]
  -- But `yₙ` is killed by `x`, and `ψ yₙ = 1`.
  have hy : Ideal.Quotient.mk (xyRelations k) (X (some n)) ∈ K := by
    rw [hK, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨n, rfl⟩
  have := RingHom.mem_ker.1 (hle hy)
  exact hn (Finset.mem_preimage.2 (by simpa [ψ] using this))

/-- Multiplication by `x` has no weak kernel among finitely generated projective modules. -/
example : ¬ HasWeakKernel (FiniteProjectiveModules.mulLeftHom
    (Ideal.Quotient.mk (xyRelations k) (X none))) :=
  fun _ ↦ not_fg_ker_mulLeft k (FiniteProjectiveModules.fg_ker_mulLeft_of_hasWeakKernel _)

/-- By the Freyd-Auslander criterion, the finitely presented functors on finitely generated
projective modules over `k[x, y₀, y₁, …]/(x yᵢ)ᵢ` are not closed under kernels. -/
example : ¬ (isFinitelyPresentedFunctor
    (finiteProjectiveModules (XYQuotient k)).FullSubcategory).IsClosedUnderKernels := by
  rw [← hasWeakKernels_iff_isClosedUnderKernels]
  exact fun _ ↦ not_fg_ker_mulLeft k (FiniteProjectiveModules.fg_ker_mulLeft_of_hasWeakKernel _)

/-- **`mod (proj A)` has no kernels** for `A = k[x, y₀, y₁, …]/(x yᵢ)ᵢ`, however they are
computed, since they would give weak kernels in `proj A`. -/
example : ¬ HasKernels (isFinitelyPresentedFunctor
    (finiteProjectiveModules (XYQuotient k)).FullSubcategory).FullSubcategory :=
  fun _ ↦ not_fg_ker_mulLeft k (@FiniteProjectiveModules.fg_ker_mulLeft_of_hasWeakKernel _ _ _
    (hasWeakKernels_of_hasKernels.hasWeakLimit _))

/-- **`mod (proj A)` is not abelian** for `A = k[x, y₀, y₁, …]/(x yᵢ)ᵢ`: an abelian structure,
with any preadditive structure, has kernels for the unique zero morphisms. -/
example : IsEmpty (Abelian (isFinitelyPresentedFunctor
    (finiteProjectiveModules (XYQuotient k)).FullSubcategory).FullSubcategory) := by
  refine ⟨fun hA ↦ ?_⟩
  have : HasKernels (isFinitelyPresentedFunctor
      (finiteProjectiveModules (XYQuotient k)).FullSubcategory).FullSubcategory := by
    convert hA.has_kernels
    exact Subsingleton.elim _ _
  exact not_fg_ker_mulLeft k (@FiniteProjectiveModules.fg_ker_mulLeft_of_hasWeakKernel _ _ _
    (hasWeakKernels_of_hasKernels.hasWeakLimit _))

end TauCeti.Examples.NonNoetherianFreyd
