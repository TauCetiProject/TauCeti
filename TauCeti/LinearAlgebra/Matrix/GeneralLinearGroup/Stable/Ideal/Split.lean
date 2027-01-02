/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal
import TauCeti.Algebra.Group.Subgroup.SplitKernel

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

* `TauCeti.idealAlgebraicK1.equivKer`: for a ring homomorphism `f : R →+* S` with a section, the
  isomorphism of `K₁(R, ker f)` with the kernel of `K₁(R) → K₁(S)`.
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

/-- For a ring homomorphism `f` with a section `s`, the forgetful map identifies `K₁(R, ker f)` with
the kernel of `K₁(R) → K₁(S)`. -/
def equivKer (hs : f.comp s = RingHom.id S) :
    idealAlgebraicK1 (ker f) ≃* (AlgebraicK1.map f).ker :=
  (MonoidHom.ofInjective (toAlgebraicK1_injective_of_comp_eq_id hs)).trans
    (MulEquiv.subgroupCongr (mulExact_toAlgebraicK1_map
      (Function.LeftInverse.surjective (f := f) (RingHom.congr_fun hs))).monoidHom_ker_eq).symm

/-- The isomorphism from `K₁(R, ker f)` to the kernel of `K₁(R) → K₁(S)` is the forgetful map. -/
@[simp]
theorem coe_equivKer_apply (hs : f.comp s = RingHom.id S) (x : idealAlgebraicK1 (ker f)) :
    (equivKer hs x : AlgebraicK1 R) = toAlgebraicK1 (ker f) x :=
  (rfl)

/-- The forgetful map recovers an element of the kernel of `K₁(R) → K₁(S)` from the corresponding
class of `K₁(R, ker f)`. -/
@[simp]
theorem toAlgebraicK1_equivKer_symm_apply (hs : f.comp s = RingHom.id S)
    (x : (AlgebraicK1.map f).ker) : toAlgebraicK1 (ker f) ((equivKer hs).symm x) = x := by
  rw [← coe_equivKer_apply hs, MulEquiv.apply_symm_apply]

end idealAlgebraicK1

namespace AlgebraicK1

variable {f : R →+* S} {s : S →+* R} (hs : f.comp s = RingHom.id S)

/-- **The split exact sequence of relative `K₁`.** For a ring homomorphism `f : R →+* S` with a
section `s`, `K₁(R)` is the product of `K₁(S)` and `K₁(R, ker f)`: the inverse sends `(y, z)` to
`s(y) · z`. -/
def equivProdIdealAlgebraicK1 : AlgebraicK1 R ≃* AlgebraicK1 S × idealAlgebraicK1 (ker f) :=
  -- Split along the section `map s` of `map f`, then identify the kernel of `map f` with
  -- `K₁(R, ker f)`.
  ((map f).mulEquivKerProdOfRightInverse (map s) (map_map_of_comp_eq_id hs)
    fun _ _ ↦ Commute.all _ _).trans <| MulEquiv.prodComm.trans <|
      .prodCongr (.refl _) (idealAlgebraicK1.equivKer hs).symm

/-- The inverse of the splitting sends `(y, z)` to `s(y) · z`. -/
@[simp]
theorem equivProdIdealAlgebraicK1_symm_apply (p : AlgebraicK1 S × idealAlgebraicK1 (ker f)) :
    (equivProdIdealAlgebraicK1 hs).symm p =
      map s p.1 * idealAlgebraicK1.toAlgebraicK1 (ker f) p.2 := by
  rw [mul_comm]
  simp [equivProdIdealAlgebraicK1, MulEquiv.prodCongr]

/-- The first component of the splitting is the map `K₁(R) → K₁(S)` induced by `f`. -/
@[simp]
theorem equivProdIdealAlgebraicK1_apply_fst (x : AlgebraicK1 R) :
    (equivProdIdealAlgebraicK1 hs x).1 = map f x := by
  simp [equivProdIdealAlgebraicK1, MulEquiv.prodCongr]

/-- The second component of the splitting of `x` maps to `x · s(f(x))⁻¹` in `K₁(R)`. -/
@[simp]
theorem toAlgebraicK1_equivProdIdealAlgebraicK1_apply_snd (x : AlgebraicK1 R) :
    idealAlgebraicK1.toAlgebraicK1 (ker f) (equivProdIdealAlgebraicK1 hs x).2 =
      x * (map s (map f x))⁻¹ := by
  simp [equivProdIdealAlgebraicK1, MulEquiv.prodCongr]

end AlgebraicK1

end TauCeti
