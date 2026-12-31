/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Braiding
import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Left

/-!
# The Künneth theorem for a second factor with flat homology

Let `K` be a chain complex of flat modules over a commutative ring `R`, indexed by `ℕ`, whose
homology modules are flat, and let `L` be any chain complex of `R`-modules indexed by `ℕ`.  Then
the Künneth map

`⨁_{p + q = n} Hₚ(L) ⊗ H_q(K) ⟶ Hₙ(L ⊗ K)`

is an isomorphism (`ChainComplex.isIso_homologyKunneth_of_flat_homology_right`).  No condition is
imposed on `L` or on `R`.  By the symmetry of the Künneth map
(`ChainComplex.isIso_homologyKunneth_comm`), this follows from the theorem with the factors
interchanged, `ChainComplex.isIso_homologyKunneth_of_flat_homology_left`.

When moreover the homology of `K` is a single copy of `R`, in one degree `r` and with basis `o`,
only one summand of the Künneth map survives, so the cross product `x ↦ o × x` is a bijection
`H_q(L) ≅ H_{r+q}(K ⊗ L)` (`HomologicalComplex.bijective_homologyCross_tmul`), and so is
`x ↦ x × o` (`HomologicalComplex.bijective_homologyCross_tmul_right`). For the relative
chains of `(ℝʳ, ℝʳ ∖ 0)` this is the suspension isomorphism by a local orientation.

A typical `K` is the relative chain complex of a topological pair with free relative homology, such
as a cube modulo its boundary; the theorem then computes the relative homology of the product of
the pair with an arbitrary space, on either side.

## References

* C. Weibel, *An Introduction to Homological Algebra*, Section 3.6, the Künneth formula.
-/

public section

noncomputable section

open CategoryTheory

universe u

variable {R : Type u} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ)

/-- **The Künneth theorem when the second factor is flat with flat homology.**  If `K` is a complex
of flat modules indexed by `ℕ` whose homology modules are flat, then for every complex `L` the
Künneth map `⨁_{p + q = n} Hₚ(L) ⊗ H_q(K) ⟶ Hₙ(L ⊗ K)` is an isomorphism in every degree `n`.
This is `ChainComplex.isIso_homologyKunneth_of_flat_homology_left` with the factors
interchanged. -/
theorem ChainComplex.isIso_homologyKunneth_of_flat_homology_right [∀ p, Module.Flat R (K.X p)]
    [∀ p, Module.Flat R (K.homology p)] (n : ℕ) :
    IsIso (HomologicalComplex.homologyKunneth L K n) :=
  (isIso_homologyKunneth_comm L K n).2 (isIso_homologyKunneth_of_flat_homology_left K L n)

namespace HomologicalComplex

open Limits in
/-- A complex whose homology vanishes outside degree `r` and is free of rank one in degree `r` has
projective homology. -/
theorem projective_homology_of_bijective_toSpanSingleton {r : ℕ}
    (hK : ∀ p ≠ r, IsZero (K.homology p)) {o : K.homology r}
    (ho : Function.Bijective (LinearMap.toSpanSingleton R _ o)) (p : ℕ) :
    Module.Projective R (K.homology p) := by
  by_cases hp : p = r
  · subst hp
    exact .of_equiv (LinearEquiv.ofBijective _ ho)
  · have := ModuleCat.subsingleton_of_isZero (hK p hp)
    infer_instance

open Limits in
/-- **The cross product with a basis of homology concentrated in one degree is bijective.** Let `K`
be a complex of flat modules indexed by `ℕ` whose homology vanishes outside degree `r` and
is free of rank one in degree `r`, with basis `o`. Then for every complex `L` the cross product
`x ↦ o × x` is a bijection `H_q(L) → H_n(K ⊗ L)` for `r + q = n`. -/
theorem bijective_homologyCross_tmul [∀ p, Module.Flat R (K.X p)] {r : ℕ}
    (hK : ∀ p ≠ r, IsZero (K.homology p))
    {o : K.homology r} (ho : Function.Bijective (LinearMap.toSpanSingleton R _ o)) (q n : ℕ)
    (h : r + q = n) :
    Function.Bijective fun x : L.homology q ↦ homologyCross K L r q n h (o ⊗ₜ x) := by
  let e : R ≃ₗ[R] K.homology r := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ o) ho
  have := projective_homology_of_bijective_toSpanSingleton K hK ho
  -- Only the summand `H_r(K) ⊗ H_q(L)` of the Künneth sum in degree `n` is nonzero.
  have := GradedObject.Monoidal.isIso_ιTensorObj_of_isZero_left (fun p ↦ K.homology p)
    (fun q ↦ L.homology q) hK q n h
  have := ChainComplex.isIso_homologyKunneth_of_flat_homology_left K L n
  have hc : IsIso (homologyCross K L r q n h) := by
    rw [← ι_homologyKunneth]
    infer_instance
  refine ((ConcreteCategory.isIso_iff_bijective _).1 hc).comp ?_
  -- `x ↦ o ⊗ x` is `x ↦ 1 ⊗ x ↦ e 1 ⊗ x`, a composite of linear equivalences.
  convert ((TensorProduct.lid R (L.homology q)).symm.trans
    (TensorProduct.congr e (LinearEquiv.refl R _))).bijective using 1
  ext x
  -- `e 1 = 1 • o` by definition of `e`.
  exact congrArg (· ⊗ₜ[R] x) (one_smul R o).symm

open Limits in
/-- **The cross product with a basis of homology concentrated in one degree is bijective**, with
that basis as the second factor: under the hypotheses of
`HomologicalComplex.bijective_homologyCross_tmul`, the cross product `x ↦ x × o` is a bijection
`H_q(L) → H_n(L ⊗ K)` for `q + r = n`. -/
theorem bijective_homologyCross_tmul_right [∀ p, Module.Flat R (K.X p)] {r : ℕ}
    (hK : ∀ p ≠ r, IsZero (K.homology p))
    {o : K.homology r} (ho : Function.Bijective (LinearMap.toSpanSingleton R _ o)) (q n : ℕ)
    (h : q + r = n) :
    Function.Bijective fun x : L.homology q ↦ homologyCross L K q r n h (x ⊗ₜ o) := by
  let e : R ≃ₗ[R] K.homology r := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ o) ho
  have := projective_homology_of_bijective_toSpanSingleton K hK ho
  have := GradedObject.Monoidal.isIso_ιTensorObj_of_isZero_right (fun p ↦ L.homology p)
    (fun p ↦ K.homology p) hK q n h
  have := ChainComplex.isIso_homologyKunneth_of_flat_homology_right K L n
  have hc : IsIso (homologyCross L K q r n h) := by
    rw [← ι_homologyKunneth]
    infer_instance
  refine ((ConcreteCategory.isIso_iff_bijective _).1 hc).comp ?_
  -- `x ↦ x ⊗ o` is `x ↦ x ⊗ 1 ↦ x ⊗ e 1`, a composite of linear equivalences.
  convert ((TensorProduct.rid R (L.homology q)).symm.trans
    (TensorProduct.congr (LinearEquiv.refl R _) e)).bijective using 1
  ext x
  -- `e 1 = 1 • o` by definition of `e`.
  exact congrArg (x ⊗ₜ[R] ·) (one_smul R o).symm

end HomologicalComplex
