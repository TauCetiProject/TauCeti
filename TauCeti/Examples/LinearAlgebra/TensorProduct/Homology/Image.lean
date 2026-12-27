/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.TensorProduct.Homology.Image

/-!
# Tests for the base change of images of maps on homology

Over a domain `R` with a nonzero nonunit `t`, the base change map
`LinearMap.homologyImageBaseChange` to `R ⧸ t R` can fail to be injective or surjective, even when
all the modules are `R` itself.

* For the map of complexes `0 → R → 0` to `0 → R → 0` given by multiplication by `t`, the image
  on homology is `t R`. Its base change to `R ⧸ t R` is nonzero, but the specialized map is zero,
  so its image is zero. The base change map is not injective, although `N₃ ⧸ range d = R` is free.
* For the identity map of `0 → R --t--> R`, the image on homology is the kernel of multiplication
  by `t`, which is zero. After base change to `R ⧸ t R` multiplication by `t` is zero, so the image
  on homology is `R ⧸ t R`. The base change map is not surjective: the cokernel `R ⧸ t R` of `d`
  is not flat.
-/

namespace TauCeti.Examples.HomologyImage

open LinearMap TensorProduct

variable {R : Type*} [CommRing R] [IsDomain R] {t : R}

/-- Base change to `R ⧸ t R` of the image of multiplication by `t` on homology is not injective. -/
example (ht : t ≠ 0) (hu : ¬ IsUnit t) :
    ¬ Function.Injective (homologyImageBaseChange (R ⧸ Ideal.span {t}) (0 : R →ₗ[R] R)
      (lsmul R R t) (0 : R →ₗ[R] R)) := by
  intro hinj
  -- The class of `t` is not a multiple of `t` in the image, but it becomes zero modulo `t`.
  let x : (ker (0 : R →ₗ[R] R)).map ((range (0 : R →ₗ[R] R)).mkQ ∘ₗ lsmul R R t) :=
    ⟨_, 1, by simp, rfl⟩
  have hx : homologyImageBaseChange (R ⧸ Ideal.span {t}) (0 : R →ₗ[R] R) (lsmul R R t)
      (0 : R →ₗ[R] R) (1 ⊗ₜ x) = 0 :=
    Subtype.ext (by simpa [x] using ⟨1, by simp [Algebra.smul_def]⟩)
  obtain ⟨⟨_, r, hr₀, rfl⟩, hr⟩ := (TensorProduct.one_tmul_eq_zero_iff_exists_smul_eq t x).mp
    (hinj (hx.trans (map_zero _).symm))
  have hr' : t * (t * r) = t := by
    simpa [x, Algebra.smul_def, ← map_mul, Ideal.Quotient.eq, sub_eq_zero] using
      congrArg Subtype.val hr
  exact hu (.of_mul_eq_one r (mul_left_cancel₀ ht (by rw [hr', mul_one])))

/-- Base change to `R ⧸ t R` of the image of homology of `0 → R --t--> R` is not surjective. -/
example (ht : t ≠ 0) (hu : ¬ IsUnit t) :
    ¬ Function.Surjective (homologyImageBaseChange (R ⧸ Ideal.span {t}) (0 : R →ₗ[R] R) .id
      (lsmul R R t)) := by
  intro hsurj
  -- Multiplication by `t` is injective, so its kernel and the image are zero, but it is zero
  -- modulo `t`.
  have hker : ker (lsmul R R t) = ⊥ :=
    ker_eq_bot.mpr fun a b h ↦ mul_left_cancel₀ ht (by simpa using h)
  have : Subsingleton ((ker (lsmul R R t)).map ((range (0 : R →ₗ[R] R)).mkQ ∘ₗ .id)) := by
    rw [hker, Submodule.map_bot]
    infer_instance
  have hmem : (1 : R ⧸ Ideal.span {t}) ⊗ₜ[R] (1 : R) ∈
      ker ((lsmul R R t).baseChange (R ⧸ Ideal.span {t})) := by
    simpa using ⟨1, by simp⟩
  obtain ⟨x, hx⟩ := hsurj ⟨_, _, hmem, rfl⟩
  rw [Subsingleton.elim x 0, map_zero, Subtype.ext_iff, eq_comm] at hx
  obtain ⟨r, hr⟩ : ∃ r, t * r = 1 := by
    simpa [Submodule.Quotient.mk_eq_zero] using hx
  exact hu (.of_mul_eq_one r hr)

end TauCeti.Examples.HomologyImage
