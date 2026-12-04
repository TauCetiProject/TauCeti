/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal

/-!
# Relative `K₁` of a split surjection

Let `f : R →+* S` be a ring homomorphism with a section `s : S →+* R`, so `f ∘ s = id`, and let
`I = ker f`; for example the evaluation `R[X] → R` at zero, split by the constants. Two ring
homomorphisms which agree modulo an ideal `J` agree on `E_∞` modulo `E_∞(·, J)`
(`TauCeti.StableGeneralLinearGroup.inv_map_mul_map_mem_relativeElementarySubgroup`). Applied to the
identity of `R` and to `s ∘ f`, which agree modulo `I`, this shows that `x ≡ s(f(x))` modulo
`E_∞(R, I)` for every `x ∈ E_∞(R)`; when moreover `x ∈ GL_∞(R, I)`, then `f(x) = 1`, so

  `E_∞(R) ∩ GL_∞(R, I) = E_∞(R, I)`,

that is, the forgetful map `K₁(R, I) → K₁(R)` is injective. Together with the exactness of
`K₁(R, I) → K₁(R) → K₁(S)` and the section `K₁(S) → K₁(R)` induced by `s`, this splits `K₁(R)`:

  `K₁(R) ≃* K₁(S) × K₁(R, I)`, with inverse `(y, z) ↦ s(y) · z`.

This applies to the reduction `R → R ⧸ I` modulo a two-sided ideal `I` when it has a ring
section; its kernel is `I` (`TwoSidedIdeal.ker_ringCon_mk'`).

## Main definitions

* `TauCeti.AlgebraicK1.equivProdIdealAlgebraicK1`: for a ring homomorphism `f` with a section `s`,
  the splitting `K₁(R) ≃* K₁(S) × K₁(R, ker f)`.

## Main results

* `TauCeti.StableGeneralLinearGroup.elementarySubgroup_inf_congruenceSubgroup_ker`:
  `E_∞(R) ∩ GL_∞(R, ker f) = E_∞(R, ker f)` for a ring homomorphism `f` with a section.
* `TauCeti.idealAlgebraicK1.toAlgebraicK1_injective_of_comp_eq_id`: then the forgetful map
  `K₁(R, ker f) → K₁(R)` is injective.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Exercise 2.7.
-/

public section

noncomputable section

open TwoSidedIdeal

namespace TauCeti

open StableGeneralLinearGroup

variable {R S : Type*} [Ring R] [Ring S]

namespace StableGeneralLinearGroup

variable {f : R →+* S} {s : S →+* R}

/-- For a ring homomorphism `f` with a section `s`, a stably elementary matrix congruent to the
identity modulo `ker f` is relative elementary: `E_∞(R) ∩ GL_∞(R, ker f) = E_∞(R, ker f)`. -/
theorem elementarySubgroup_inf_congruenceSubgroup_ker (hs : f.comp s = RingHom.id S) :
    elementarySubgroup R ⊓ congruenceSubgroup (ker f) = relativeElementarySubgroup (ker f) := by
  refine le_antisymm (fun x hx ↦ ?_) (le_inf relativeElementarySubgroup_le_elementarySubgroup
    relativeElementarySubgroup_le_congruenceSubgroup)
  -- The identity and `s ∘ f` agree modulo `ker f`, and `s ∘ f` kills `GL_∞(R, ker f)`.
  have hsf (a : R) : RingHom.id R a - s.comp f a ∈ ker f := by
    simpa [mem_ker, sub_eq_zero] using (DFunLike.congr_fun hs (f a)).symm
  have hfx : map f x = 1 := by
    rw [← MonoidHom.mem_ker, ker_map]
    exact hx.2
  simpa [← map_map, hfx] using inv_map_mul_map_mem_relativeElementarySubgroup hsf hx.1

end StableGeneralLinearGroup

namespace idealAlgebraicK1

variable {f : R →+* S} {s : S →+* R}

/-- For a ring homomorphism `f` with a section `s`, the forgetful map `K₁(R, ker f) → K₁(R)` is
injective. -/
theorem toAlgebraicK1_injective_of_comp_eq_id (hs : f.comp s = RingHom.id S) :
    Function.Injective (toAlgebraicK1 (ker f)) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦ ?_
  obtain ⟨g, rfl⟩ := mk_surjective x
  rw [toAlgebraicK1_mk_eq_one_iff] at hx
  rw [mk_eq_one_iff, ← elementarySubgroup_inf_congruenceSubgroup_ker hs]
  exact ⟨hx, g.property⟩

end idealAlgebraicK1

namespace AlgebraicK1

variable {f : R →+* S} {s : S →+* R} (hs : f.comp s = RingHom.id S)

include hs in
/-- If `s` is a section of `f`, the map `K₁(S) → K₁(R)` induced by `s` is a section of the map
`K₁(R) → K₁(S)` induced by `f`. -/
theorem map_map_of_comp_eq_id (y : AlgebraicK1 S) : map f (map s y) = y := by
  rw [map_map, hs, map_id, MonoidHom.id_apply]

include hs in
/-- The homomorphism `K₁(S) × K₁(R, ker f) →* K₁(R)`, `(y, z) ↦ s(y) · z`, is bijective when `s` is
a section of `f`. -/
private theorem bijective_coprod_map_toAlgebraicK1 :
    Function.Bijective ((map s).coprod (idealAlgebraicK1.toAlgebraicK1 (ker f))) := by
  have hexact := idealAlgebraicK1.mulExact_toAlgebraicK1_map
    (Function.LeftInverse.surjective (f := f) (RingHom.congr_fun hs))
  refine ⟨(injective_iff_map_eq_one _).2 fun ⟨y, z⟩ h ↦ ?_, fun x ↦ ?_⟩
  · simp only [MonoidHom.coprod_apply] at h
    -- Applying `f` kills `z` and recovers `y`.
    have hy : y = 1 := by
      simpa [map_map_of_comp_eq_id hs, hexact.apply_apply_eq_one] using congrArg (map f) h
    subst hy
    rw [map_one, one_mul] at h
    rw [idealAlgebraicK1.toAlgebraicK1_injective_of_comp_eq_id hs (h.trans (map_one _).symm),
      Prod.mk_one_one]
  · -- `x · s(f(x))⁻¹` dies in `K₁(S)`, so it comes from `K₁(R, ker f)`.
    obtain ⟨z, hz⟩ := (hexact (x * (map s (map f x))⁻¹)).1 (by
      rw [map_mul, map_inv, map_map_of_comp_eq_id hs, mul_inv_cancel])
    refine ⟨(map f x, z), ?_⟩
    simp only [MonoidHom.coprod_apply, hz]
    exact mul_inv_cancel_comm_assoc _ _

/-- **The split exact sequence of relative `K₁`.** For a ring homomorphism `f : R →+* S` with a
section `s`, `K₁(R)` is the product of `K₁(S)` and `K₁(R, ker f)`: the inverse sends `(y, z)` to
`s(y) · z`. -/
def equivProdIdealAlgebraicK1 : AlgebraicK1 R ≃* AlgebraicK1 S × idealAlgebraicK1 (ker f) :=
  (MulEquiv.ofBijective _ (bijective_coprod_map_toAlgebraicK1 hs)).symm

/-- The inverse of the splitting sends `(y, z)` to `s(y) · z`. -/
@[simp]
theorem equivProdIdealAlgebraicK1_symm_apply (p : AlgebraicK1 S × idealAlgebraicK1 (ker f)) :
    (equivProdIdealAlgebraicK1 hs).symm p =
      map s p.1 * idealAlgebraicK1.toAlgebraicK1 (ker f) p.2 :=
  (rfl)

/-- The first component of the splitting is the map `K₁(R) → K₁(S)` induced by `f`. -/
@[simp]
theorem equivProdIdealAlgebraicK1_apply_fst (x : AlgebraicK1 R) :
    (equivProdIdealAlgebraicK1 hs x).1 = map f x := by
  conv_rhs => rw [← (equivProdIdealAlgebraicK1 hs).symm_apply_apply x]
  rw [equivProdIdealAlgebraicK1_symm_apply, map_mul, map_map_of_comp_eq_id hs,
    (idealAlgebraicK1.mulExact_toAlgebraicK1_map
      (Function.LeftInverse.surjective (f := f) (RingHom.congr_fun hs))).apply_apply_eq_one,
    mul_one]

/-- The second component of the splitting of `x` maps to `x · s(f(x))⁻¹` in `K₁(R)`. -/
@[simp]
theorem toAlgebraicK1_equivProdIdealAlgebraicK1_apply_snd (x : AlgebraicK1 R) :
    idealAlgebraicK1.toAlgebraicK1 (ker f) (equivProdIdealAlgebraicK1 hs x).2 =
      x * (map s (map f x))⁻¹ := by
  have h := (equivProdIdealAlgebraicK1 hs).symm_apply_apply x
  rw [equivProdIdealAlgebraicK1_symm_apply, equivProdIdealAlgebraicK1_apply_fst] at h
  exact eq_mul_inv_of_mul_eq ((mul_comm _ _).trans h)

end AlgebraicK1

end TauCeti
