/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
public import TauCeti.LinearAlgebra.BilinearMap.BaseChange
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.LinearAlgebra.Trace.Submodule
import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness

/-!
# The Killing form on adjoint weight spaces, and base change

Let `G` be an affine group over a commutative ring `R` whose cotangent space at the identity is
finite and free, and let `D(M) → G` be a homomorphism from a diagonalizable group. The characters
`α` of `D(M)` decompose the Lie algebra of `G` into weight spaces `𝔤_α`, and the Killing form pairs
`𝔤_α` with `𝔤_β`. This pairing is zero unless `α` and `β` are inverse to each other, because
`ad x ∘ ad y` shifts the weights by `αβ` for `x` in `𝔤_α` and `y` in `𝔤_β`. This file also shows
that the formation of these pairings commutes with base change.

The pairing of `𝔤_α` with `𝔤_{-α}` is perfect for a semisimple group over a field of characteristic
zero, but it can degenerate in small positive characteristic. Over a domain `R`, if no nonzero
vector of `𝔤_α` is orthogonal to `𝔤_{-α}`, then the same holds on all fibres over a nonempty open
subset of `Spec R`. So information about root spaces in characteristic zero passes to almost all
positive characteristics.

## Main results

* `Derivation.killingForm_eq_zero_of_mem_adjointWeightSpace`: weight spaces of characters that are
  not inverse to each other are orthogonal for the Killing form.
* `Derivation.killingForm_cotangentDualBaseChangeEquiv_tmul`: the Killing form of `G_S` is the base
  change of the Killing form of `G`.
* `Derivation.separatingLeft_domRestrict₁₂_killingForm_baseChange_iff`: the same for the pairing of two weight
  spaces, stated for left separation.
* `Derivation.separatingLeft_domRestrict₁₂_killingForm_of_baseChange`: left separation descends along an injective
  base change.
* `Derivation.exists_ne_zero_forall_separatingLeft_domRestrict₁₂_killingForm`: left separation of the pairings
  `𝔤_α × 𝔤_{-α}` spreads out from the generic fibre.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 1--3*, Ch. I, §6, no. 1, for the behaviour of
  the Killing form under extension of scalars.
-/

public section

open TauCeti TensorProduct Module

namespace Derivation

universe u v

variable {R S : Type u} {H : Type v} {M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing H] [HopfAlgebra R H] [CommGroup M] [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Free R (Bialgebra.CotangentSpace R H)]

omit [Module.Free R (Bialgebra.CotangentSpace R H)] in
/-- **Weight spaces of characters that are not inverse to each other are orthogonal** for the
Killing form, over any commutative ring. -/
theorem killingForm_eq_zero_of_mem_adjointWeightSpace
    [Module.Projective R (Bialgebra.CotangentSpace R H)] {π : H →ₐc[R] MonoidAlgebra R M}
    {α β : M} (hαβ : α * β ≠ 1) {x y : Dual R (Bialgebra.CotangentSpace R H)}
    (hx : x ∈ adjointWeightSpace π α) (hy : y ∈ adjointWeightSpace π β) :
    killingForm R (Dual R (Bialgebra.CotangentSpace R H)) x y = 0 := by
  -- `isInternal_adjointWeightSpace` is stated with classical decidable equality of characters.
  let _ : DecidableEq M := Classical.decEq _
  rw [killingForm_apply_apply]
  refine LinearMap.trace_eq_zero_of_isInternal_of_mapsTo_ne (isInternal_adjointWeightSpace π)
    (σ := fun χ ↦ α * (β * χ)) (fun χ h ↦ hαβ ?_) fun χ z hz ↦
      lie_mem_adjointWeightSpace_mul hx (lie_mem_adjointWeightSpace_mul hy hz)
  rwa [← mul_assoc, mul_eq_right] at h

/-- **The Killing form commutes with base change.** On the scalar extensions `s ⊗ x` and `t ⊗ y` of
two tangent vectors, the Killing form of the Lie algebra of `S ⊗[R] H` takes the value
`s * t * κ(x, y)`, where `κ` is the Killing form of the Lie algebra of `H`. -/
@[simp]
theorem killingForm_cotangentDualBaseChangeEquiv_tmul (s t : S)
    (x y : Dual R (Bialgebra.CotangentSpace R H)) :
    killingForm S (Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H)))
        (cotangentDualBaseChangeEquiv R S H (s ⊗ₜ x))
        (cotangentDualBaseChangeEquiv R S H (t ⊗ₜ y)) =
      s * t * algebraMap R S
        (killingForm R (Dual R (Bialgebra.CotangentSpace R H)) x y) := by
  let e : S ⊗[R] Dual R (Bialgebra.CotangentSpace R H) ≃ₗ⁅S⁆
      Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H)) :=
    { cotangentDualBaseChangeEquiv R S H with
      map_lie' := cotangentDualBaseChangeEquiv_bracket _ _ }
  -- `e` is `cotangentDualBaseChangeEquiv` together with its compatibility with the brackets.
  have he (z) : cotangentDualBaseChangeEquiv R S H z = e z := rfl
  rw [he, he, LieAlgebra.killingForm_of_equiv_apply, killingForm_baseChange,
    LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, mul_comm]

section BaseChange

variable (π : H →ₐc[R] MonoidAlgebra R M) (πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S M)
  (hπ : ∀ h, πS (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h))
include hπ

/-- The Killing pairing of two weight spaces of `G_S` is the base change of the Killing pairing of
the corresponding weight spaces of `G`. -/
theorem killingForm_adjointWeightSpaceBaseChangeEquiv (α β : M) (x : S ⊗[R] adjointWeightSpace π α)
    (y : S ⊗[R] adjointWeightSpace π β) :
    killingForm S (Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H)))
        (adjointWeightSpaceBaseChangeEquiv π πS hπ α x)
        (adjointWeightSpaceBaseChangeEquiv π πS hπ β y) =
      TensorProduct.AlgebraTensorModule.rid R S S
        (((killingForm R (Dual R (Bialgebra.CotangentSpace R H))).domRestrict₁₂
          (adjointWeightSpace π α) (adjointWeightSpace π β)).baseChange₂ S x y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, Submodule.coe_add, LinearMap.add_apply, hx, hx']
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, Submodule.coe_add, hy, hy']
    | tmul t y =>
      rw [coe_adjointWeightSpaceBaseChangeEquiv_tmul, coe_adjointWeightSpaceBaseChangeEquiv_tmul,
        killingForm_cotangentDualBaseChangeEquiv_tmul, LinearMap.baseChange₂_tmul_tmul,
        TensorProduct.AlgebraTensorModule.rid_tmul, LinearMap.domRestrict₁₂_apply,
        Algebra.smul_def, mul_comm]

/-- No nonzero vector of `𝔤_{S,α}` is orthogonal to `𝔤_{S,β}` exactly when the base change of the
Killing pairing of `𝔤_α` and `𝔤_β` to `S` separates points on the left. -/
theorem separatingLeft_domRestrict₁₂_killingForm_baseChange_iff (α β : M) :
    ((killingForm S (Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H)))).domRestrict₁₂
      (adjointWeightSpace πS α) (adjointWeightSpace πS β)).SeparatingLeft ↔
    (((killingForm R (Dual R (Bialgebra.CotangentSpace R H))).domRestrict₁₂
      (adjointWeightSpace π α) (adjointWeightSpace π β)).baseChange₂ S).SeparatingLeft := by
  let e (γ : M) := adjointWeightSpaceBaseChangeEquiv π πS hπ γ
  have h (x) (y) := killingForm_adjointWeightSpaceBaseChangeEquiv π πS hπ α β x y
  refine ⟨fun H x hx ↦ (e α).map_eq_zero_iff.mp (H _ fun y ↦ ?_), fun H x hx ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (e β).surjective y
    rw [LinearMap.domRestrict₁₂_apply, h, hx, map_zero]
  · obtain ⟨x, rfl⟩ := (e α).surjective x
    refine (e α).map_eq_zero_iff.mpr (H x fun y ↦ ?_)
    rw [← (TensorProduct.AlgebraTensorModule.rid R S S).map_eq_zero_iff, ← h]
    exact hx (e β y)

/-- **Separation by the Killing form descends** along an injective map `R → S`: if no nonzero vector
of `𝔤_{S,α}` is orthogonal to `𝔤_{S,β}`, then no nonzero vector of `𝔤_α` is orthogonal to
`𝔤_β`. -/
theorem separatingLeft_domRestrict₁₂_killingForm_of_baseChange [FaithfulSMul R S] {α β : M}
    (h : ((killingForm S (Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H)))).domRestrict₁₂
      (adjointWeightSpace πS α) (adjointWeightSpace πS β)).SeparatingLeft) :
    ((killingForm R (Dual R (Bialgebra.CotangentSpace R H))).domRestrict₁₂
      (adjointWeightSpace π α) (adjointWeightSpace π β)).SeparatingLeft := by
  rw [separatingLeft_domRestrict₁₂_killingForm_baseChange_iff π πS hπ] at h
  refine fun x hx ↦ (map_eq_zero_iff _ (Module.Flat.tensorProduct_mk_injective R
    (adjointWeightSpace π α) S)).mp (h _ fun y ↦ ?_)
  have hx0 : (killingForm R (Dual R (Bialgebra.CotangentSpace R H))).domRestrict₁₂
      (adjointWeightSpace π α) (adjointWeightSpace π β) x = 0 := LinearMap.ext hx
  rw [TensorProduct.mk_apply, LinearMap.baseChange₂_one_tmul, hx0, LinearMap.baseChange_zero,
    LinearMap.zero_apply]

end BaseChange

/-- **Separation by the Killing form spreads out.** Let `R` be a domain and let `T` be a set of
characters such that, for `α` in `T`, no nonzero vector of `𝔤_α` is orthogonal to `𝔤_{-α}`. There is
a nonzero `a` in `R` such that this remains true over every `R`-algebra `S` in which `a` is
invertible. Here `πS` is any homomorphism over `S` that extends `π`. -/
theorem exists_ne_zero_forall_separatingLeft_domRestrict₁₂_killingForm [IsDomain R]
    (π : H →ₐc[R] MonoidAlgebra R M) (T : Set M)
    (h : ∀ α ∈ T, ((killingForm R (Dual R (Bialgebra.CotangentSpace R H))).domRestrict₁₂
      (adjointWeightSpace π α) (adjointWeightSpace π α⁻¹)).SeparatingLeft) :
    ∃ a : R, a ≠ 0 ∧ ∀ (S : Type u) [CommRing S] [Algebra R S], IsUnit (algebraMap R S a) →
      ∀ πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S M,
        (∀ h, πS (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h)) →
        ∀ α ∈ T, ((killingForm S (Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H)))).domRestrict₁₂
          (adjointWeightSpace πS α) (adjointWeightSpace πS α⁻¹)).SeparatingLeft := by
  classical
  choose! a ha hS using fun α hα ↦ (h α hα).exists_ne_zero_forall_baseChange₂
  -- Only finitely many weight spaces are nonzero.
  let s := ((finite_nontrivialAdjointWeights π).insert 1).toFinset.filter (· ∈ T)
  refine ⟨∏ α ∈ s, a α, Finset.prod_ne_zero_iff.mpr fun α hα ↦
    ha α (Finset.mem_filter.mp hα).2, fun S _ _ hu πS hπ α hα ↦ ?_⟩
  by_cases hW : adjointWeightSpace π α = ⊥
  · rintro ⟨x, hx⟩ -
    rw [adjointWeightSpace_baseChange π πS hπ, hW] at hx
    exact Subtype.ext (by simpa using hx)
  · refine (separatingLeft_domRestrict₁₂_killingForm_baseChange_iff π πS hπ α α⁻¹).mpr (hS α hα S ?_)
    rw [map_prod, IsUnit.prod_iff] at hu
    refine hu α (Finset.mem_filter.mpr ⟨?_, hα⟩)
    rw [Set.Finite.mem_toFinset, Set.mem_insert_iff, mem_nontrivialAdjointWeights]
    exact or_iff_not_imp_left.mpr fun h1 ↦ ⟨h1, hW⟩

end Derivation
