/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.FittingIdeal
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
import TauCeti.Algebra.HopfAlgebra.Cointegral.Trace
import TauCeti.Algebra.HopfAlgebra.FiniteDual.BaseChange.Basic
import TauCeti.Algebra.HopfAlgebra.Frobenius
import TauCeti.RingTheory.FittingIdeal.Cotangent

/-!
# Fitting ideals of invariant differentials and Cartier duality

Let `H` be a commutative and cocommutative Hopf algebra, finite and free of rank `n` over a
commutative ring `R`. It is the coordinate ring of a finite commutative group scheme `G` of order
`n` over `Spec R`, whose module of invariant differentials `ω_G` is the cotangent space
`I ⧸ I²` of `H`, for `I` the augmentation ideal. The Cartier dual `G^D` has coordinate ring the
convolution dual `H^∨`. We prove

`Fitt₀(ω_G) · Fitt₀(ω_{G^D}) = (n)`.

Over the ring of integers of a valued field, taking valuations gives Fargues's formula
`deg G + deg G^D = v(n)`. Here `R` is arbitrary.

The ideal `Fitt₀(ω_G)` is the image under the counit of the ideal `Fitt₀(I)` of `H`, which consists
of integrals of `H`. Likewise `Fitt₀(ω_{G^D})` is the image under evaluation at `1` of an ideal of
`H^∨` consisting of invariant functionals. For `t` in the first ideal and `φ` in the second, the
rank formula for integrals is `ε(t) φ(1) = φ(t) n`, so it remains to see that the values `φ(t)`
generate the unit ideal of `R`. If they all lay in a maximal ideal `𝔪`, choose `t` and `φ` with
nonzero images over the residue field of `𝔪`, which exist because the zeroth Fitting ideal of the
augmentation ideal commutes with base change and is nonzero over a field. A nonzero invariant
functional on a finite Hopf algebra over a field is a Frobenius functional, so it does not vanish on
a nonzero integral.

## Main results

* `TauCeti.Bialgebra.span_apply_fittingIdeal_augmentationIdeal_eq_top`: the values `φ(t)`, for `t`
  and `φ` in the zeroth Fitting ideals of the augmentation ideals of `H` and `H^∨`, generate `R`.
* `TauCeti.Bialgebra.fittingIdeal_cotangentSpace_mul_convolutionDual`:
  `Fitt₀(ω_G) · Fitt₀(ω_{G^D}) = (rank H)`.

## References

* L. Fargues, *La filtration de Harder–Narasimhan des schémas en groupes finis et plats*,
  J. reine angew. Math. 645 (2010), 1–39, §2 and §3.
* R. G. Larson and M. E. Sweedler, *An associative orthogonal bilinear form for Hopf algebras*,
  Amer. J. Math. 91 (1969), 75–94.
-/

public section

open scoped TensorProduct

namespace TauCeti.Bialgebra

/-- The zeroth Fitting ideal of the augmentation ideal contains an element which stays nonzero after
extension of scalars to a given field. -/
private theorem exists_mem_fittingIdeal_tmul_ne_zero {R : Type*} (K A : Type*) [CommRing R]
    [Field K] [Algebra R K] [CommRing A] [_root_.HopfAlgebra R A] [Module.Finite R A] :
    ∃ t ∈ fittingIdeal A (AugmentationIdeal R A) 0, (1 : K) ⊗ₜ[R] t ≠ 0 := by
  by_contra! h
  refine fittingIdeal_augmentationIdeal_zero_ne_bot K (K ⊗[R] A) ?_
  rw [fittingIdeal_augmentationIdeal_baseChange, Ideal.map_eq_bot_iff_le_ker]
  exact fun t ht ↦ h t ht

/-- Elements of the zeroth Fitting ideal of the augmentation ideal are integrals after any extension
of scalars. -/
private theorem tmul_mem_leftIntegral {R : Type*} (S : Type*) {A : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [CommRing A] [_root_.Bialgebra R A] [Module.Finite R A] {a : A}
    (ha : a ∈ fittingIdeal A (AugmentationIdeal R A) 0) :
    (1 : S) ⊗ₜ[R] a ∈ leftIntegral S (S ⊗[R] A) := by
  refine mem_leftIntegral_of_mem_fittingIdeal_augmentationIdeal ?_
  rw [fittingIdeal_augmentationIdeal_baseChange]
  exact Ideal.mem_map_of_mem _ ha

variable (R H : Type*) [CommRing R] [CommRing H] [_root_.HopfAlgebra R H] [Coalgebra.IsCocomm R H]
  [Module.Finite R H]

/-- The values `φ(t)`, for `t` and `φ` in the zeroth Fitting ideals of the augmentation ideals of a
finite projective bicommutative Hopf algebra and of its convolution dual, generate the unit
ideal. -/
theorem span_apply_fittingIdeal_augmentationIdeal_eq_top [Module.Projective R H] :
    Ideal.span {r : R | ∃ φ ∈ fittingIdeal (ConvolutionDual R H)
        (AugmentationIdeal R (ConvolutionDual R H)) 0,
      ∃ t ∈ fittingIdeal H (AugmentationIdeal R H) 0, φ.ofConv t = r} = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨φ, hφ, hφ0⟩ :=
    exists_mem_fittingIdeal_tmul_ne_zero (R := R) m.ResidueField (ConvolutionDual R H)
  obtain ⟨t, ht, ht0⟩ := exists_mem_fittingIdeal_tmul_ne_zero (R := R) m.ResidueField H
  have hint : (1 : m.ResidueField) ⊗ₜ[R] φ ∈
      rightIntegral m.ResidueField (m.ResidueField ⊗[R] ConvolutionDual R H) :=
    ((isUnimodular_iff _ _).1 (isUnimodular_of_commSemiring _ _)).le
      (tmul_mem_leftIntegral m.ResidueField hφ)
  let e := ConvolutionDual.baseChangeBialgEquiv R m.ResidueField H
  have hcoint : IsRightCointegral (e (1 ⊗ₜ[R] φ)).ofConv :=
    (toConv_mem_rightIntegral_iff _).1 (e.apply_mem_rightIntegral_iff.2 hint)
  have hne : (e (1 ⊗ₜ[R] φ)).ofConv ≠ 0 := by
    intro h
    have h' : e (1 ⊗ₜ[R] φ) = 0 := congrArg WithConv.toConv h
    exact hφ0 ((map_eq_zero_iff e (EquivLike.injective e)).1 h')
  refine (hcoint.isFrobeniusFunctional hne).apply_ne_zero_of_mem_leftIntegral
    (tmul_mem_leftIntegral m.ResidueField ht) ht0 ?_
  rw [ConvolutionDual.baseChangeBialgEquiv_tmul_apply_tmul, one_mul, one_mul, ← RingHom.mem_ker,
    Ideal.ker_algebraMap_residueField]
  exact hle (Ideal.subset_span ⟨φ, hφ, t, ht, rfl⟩)

/-- **Duality for the Fitting ideals of invariant differentials.** For a commutative and
cocommutative Hopf algebra `H`, finite and free over a commutative ring `R`, the product of the
zeroth Fitting ideals of the cotangent spaces of `H` and of its convolution dual is generated by the
rank of `H`. -/
theorem fittingIdeal_cotangentSpace_mul_convolutionDual [Module.Free R H] :
    fittingIdeal R (CotangentSpace R H) 0 *
        fittingIdeal R (CotangentSpace R (ConvolutionDual R H)) 0 =
      Ideal.span {(Module.finrank R H : R)} := by
  have key {φ : ConvolutionDual R H}
      (hφ : φ ∈ fittingIdeal _ (AugmentationIdeal R (ConvolutionDual R H)) 0)
      {t : H} (ht : t ∈ fittingIdeal H (AugmentationIdeal R H) 0) :
      Coalgebra.counit (R := R) t * Coalgebra.counit (R := R) φ =
        φ.ofConv t * Module.finrank R H := by
    rw [ConvolutionDual.counit_apply]
    refine IsRightCointegral.counit_mul_apply_one ?_
      (mem_leftIntegral_of_mem_fittingIdeal_augmentationIdeal ht)
    rw [← toConv_mem_rightIntegral_iff]
    exact ((isUnimodular_iff _ _).1 (isUnimodular_of_commSemiring _ _)).le
      (mem_leftIntegral_of_mem_fittingIdeal_augmentationIdeal hφ)
  rw [(_root_.Bialgebra.counitAlgHom R H).fittingIdeal_cotangent_ker_eq_map_fittingIdeal_ker,
    (_root_.Bialgebra.counitAlgHom R
      (ConvolutionDual R H)).fittingIdeal_cotangent_ker_eq_map_fittingIdeal_ker]
  refine le_antisymm (Ideal.mul_le.2 fun r hr s hs ↦ ?_) ?_
  · obtain ⟨t, ht, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ fun r ↦ ⟨algebraMap R _ r, by simp⟩).1 hr
    obtain ⟨φ, hφ, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ fun r ↦ ⟨algebraMap R _ r, by simp⟩).1 hs
    exact Ideal.mem_span_singleton'.2 ⟨φ.ofConv t, (key hφ ht).symm⟩
  · rw [Ideal.span_singleton_le_iff_mem, ← one_mul (Module.finrank R H : R)]
    have h1 : (1 : R) ∈ Ideal.span _ :=
      (span_apply_fittingIdeal_augmentationIdeal_eq_top R H).ge trivial
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ ?_) (fun a x _ hx ↦ ?_) h1
    · rintro _ ⟨φ, hφ, t, ht, rfl⟩
      rw [← key hφ ht]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ht) (Ideal.mem_map_of_mem _ hφ)
    · rw [add_mul]
      exact add_mem hx hy
    · rw [smul_mul_assoc]
      exact Submodule.smul_mem _ a hx

end TauCeti.Bialgebra
