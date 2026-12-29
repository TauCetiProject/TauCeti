/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Defs
public import TauCeti.Combinatorics.Enumerative.SignReversingInvolution.Basic
public import TauCeti.Dynamics.FirstExit
import TauCeti.Logic.Equiv.Set

/-!
# The involution principle

Let `τ` and `τ'` be sign-reversing involutions of finite signed sets `X` and `X'`, and let `f` be a
sign-preserving bijection from `X` onto `X'`. Both numbers of fixed points are the sum of the signs,
so they are equal. The involution principle of Garsia and Milne constructs a bijection between the
fixed points out of `τ`, `τ'` and `f`: send a fixed point `x` of `τ` to `f x`, and as long as the
result is not fixed by `τ'`, apply `f ∘ τ ∘ f⁻¹ ∘ τ'` to it. This turns a proof of an identity by
cancellation into a bijective proof.

Here `X` and `X'` are finite sets in types `ι` and `κ`, and `f : ι ≃ κ` carries `X` onto `X'`. A
sign-reversing involution of `X` is the identity outside `X`, so its fixed points in `ι` are its
fixed points in `X` and the points outside `X`. The bijection is between the fixed points in `ι` and
in `κ`. It sends points of `X` to points of `X'`, and is `f` outside `X`. Finiteness of `X` is
needed: an infinite signed set can have two sign-reversing involutions with different numbers of
fixed points.

## Main definitions

* `TauCeti.SignReversingInvolution.fixedPointsEquiv`: the bijection of the involution principle.

## Main results

* `TauCeti.SignReversingInvolution.exists_iterate_mem_fixedPoints`: the iteration started at a fixed
  point of `τ` reaches a fixed point of `τ'`.
* `TauCeti.SignReversingInvolution.bijOn_firstExit_fixedPoints`: the involution principle.
* `TauCeti.SignReversingInvolution.bijOn_firstExit_fixedPoints_inter`: the same for the fixed points
  in `X` and in `X'`.
* `TauCeti.SignReversingInvolution.fixedPointsEquiv_symm`: the inverse of the bijection given by
  `τ`, `τ'` and `f` is the bijection given by `τ'`, `τ` and `f⁻¹`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.6, equation (2.32) and the discussion before it.
* A. M. Garsia and S. C. Milne, *Method for constructing bijections for classical partition
  identities*, Proc. Nat. Acad. Sci. USA 78 (1981), 2026–2028.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `EnumerativeCombinatorics.involutionPrincipleMap` in
  `EnumerativeCombinatorics/Definitions.lean`, and
  `EnumerativeCombinatorics.exists_iterate_mem_fixedPoints` and
  `EnumerativeCombinatorics.bijOn_involutionPrincipleMap` in
  `EnumerativeCombinatorics/InclusionExclusion/InvolutionPrinciple.lean`. The iteration there runs
  on `X`, and here on `X'`.
-/

public section

open Function Set

namespace TauCeti.SignReversingInvolution

variable {ι κ : Type*} {X : Finset ι} {X' : Finset κ} {ε : ι → ℤˣ} {ε' : κ → ℤˣ}
  (τ : SignReversingInvolution X ε) (τ' : SignReversingInvolution X' ε') (f : ι ≃ κ)

/-- The hypotheses under which the general results on first exits apply to the involution
principle. -/
private theorem exists_bijOn_comp (hX : ∀ x, f x ∈ X' ↔ x ∈ X) (hε : ∀ x ∈ X, ε' (f x) = ε x) :
    ∃ S : Set κ, BijOn (f ∘ τ ∘ f.symm ∘ τ') (S \ fixedPoints τ') (S \ f '' fixedPoints τ) ∧
      f '' fixedPoints τ ⊆ S ∧ fixedPoints τ' ⊆ S ∧ (S \ fixedPoints τ').Finite := by
  -- `S` consists of the points that are positive or outside `X'`.
  have hS : {y | y ∈ X' → ε' y = 1} \ fixedPoints τ' = {y | y ∈ X' ∧ ε' y = 1 ∧ τ' y ≠ y} := by
    ext y
    by_cases hy : y ∈ X' <;> simp [hy, IsFixedPt]
  have hS' : {y | y ∈ X' → ε' y = 1} \ f '' fixedPoints τ =
      f '' {x | x ∈ X ∧ ε x = 1 ∧ τ x ≠ x} := by
    ext y
    obtain ⟨x, rfl⟩ := f.surjective y
    by_cases hx : x ∈ X <;> simp [hx, hX, hε, IsFixedPt]
  have hneg : BijOn f.symm {y | y ∈ X' ∧ ε' y = -1} {x | x ∈ X ∧ ε x = -1} :=
    (f.bijOn fun x ↦ by simp +contextual [hX, hε]).equiv_symm
  refine ⟨{y | y ∈ X' → ε' y = 1}, ?_, ?_,
    fun y hy hyX ↦ τ'.sign_eq_one hyX (mem_fixedPoints_iff.1 hy), ?_⟩
  · rw [hS, hS']
    exact f.bijOn_image.comp <| τ.bijOn_neg.comp <| hneg.comp <|
      τ'.bijOn_neg.symm ⟨fun y _ ↦ τ'.map_map y, fun y _ ↦ τ'.map_map y⟩
  · rintro _ ⟨x, hx, rfl⟩ hxX
    rw [hX] at hxX
    rw [hε x hxX, τ.sign_eq_one hxX (mem_fixedPoints_iff.1 hx)]
  · exact hS ▸ X'.finite_toSet.subset fun y hy ↦ hy.1

variable (hX : ∀ x, f x ∈ X' ↔ x ∈ X) (hε : ∀ x ∈ X, ε' (f x) = ε x)

section FirstExit

include hX hε

/-- Let `τ` and `τ'` be sign-reversing involutions of `X` and `X'`, and let the equivalence
`f : ι ≃ κ` carry `X` onto `X'` and preserve the signs on `X`. Then for every fixed point `x` of `τ`
the orbit of `f x` under `f ∘ τ ∘ f⁻¹ ∘ τ'` meets the fixed points of `τ'`. -/
theorem exists_iterate_mem_fixedPoints {x : ι} (hx : x ∈ fixedPoints τ) :
    ∃ n, (f ∘ τ ∘ f.symm ∘ τ')^[n] (f x) ∈ fixedPoints τ' :=
  have ⟨_, h, hA, _, hfin⟩ := τ.exists_bijOn_comp τ' f hX hε
  h.mapsTo.exists_iterate_mem h.injOn hA hfin (mem_image_of_mem f hx)

/-- **The involution principle** (Garsia–Milne; Stanley, (2.32)). Let `τ` and `τ'` be sign-reversing
involutions of `X` and `X'`, and let the equivalence `f : ι ≃ κ` carry `X` onto `X'` and preserve
the signs on `X`. Then sending `x` to the first fixed point of `τ'` in the orbit of `f x` under
`f ∘ τ ∘ f⁻¹ ∘ τ'` is a bijection from the fixed points of `τ` onto the fixed points of `τ'`. -/
theorem bijOn_firstExit_fixedPoints :
    BijOn (fun x ↦ firstExit (f ∘ τ ∘ f.symm ∘ τ') (· ∈ fixedPoints τ') (f x))
      (fixedPoints τ) (fixedPoints τ') :=
  have ⟨_, h, hA, hE, hfin⟩ := τ.exists_bijOn_comp τ' f hX hε
  (h.firstExit hA hE hfin).comp f.bijOn_image

omit hε in
/-- First exits of `f x` under the map `f ∘ τ ∘ f⁻¹ ∘ τ'` of the involution principle lie in `X'` if
and only if `x` lies in `X`. -/
@[simp] theorem firstExit_mem_iff (p : κ → Prop) {x : ι} :
    firstExit (f ∘ τ ∘ f.symm ∘ τ') p (f x) ∈ X' ↔ x ∈ X := by
  have h (y : κ) : (f ∘ τ ∘ f.symm ∘ τ') y ∈ (X' : Set κ) ↔ y ∈ (X' : Set κ) := by
    simp [hX, ← hX (f.symm _)]
  exact (Function.firstExit_mem_iff h).trans (hX x)

/-- The map of the involution principle restricts to a bijection from the fixed points of `τ` in `X`
onto the fixed points of `τ'` in `X'`. -/
theorem bijOn_firstExit_fixedPoints_inter :
    BijOn (fun x ↦ firstExit (f ∘ τ ∘ f.symm ∘ τ') (· ∈ fixedPoints τ') (f x))
      (fixedPoints τ ∩ X) (fixedPoints τ' ∩ X') :=
  (τ.bijOn_firstExit_fixedPoints τ' f hX hε).inter_mapsTo
    (fun _ ↦ (τ.firstExit_mem_iff τ' f hX _).2) fun _ hx ↦ (τ.firstExit_mem_iff τ' f hX _).1 hx.2

end FirstExit

/-- The bijection of the **involution principle** from the fixed points of `τ` onto the fixed points
of `τ'`, for sign-reversing involutions `τ` of `X` and `τ'` of `X'` and an equivalence `f : ι ≃ κ`
that carries `X` onto `X'` and preserves the signs on `X`. It sends `x` to the first fixed point of
`τ'` in the orbit of `f x` under `f ∘ τ ∘ f⁻¹ ∘ τ'`. -/
noncomputable def fixedPointsEquiv : fixedPoints τ ≃ fixedPoints τ' :=
  BijOn.equiv _ (τ.bijOn_firstExit_fixedPoints τ' f hX hε)

@[simp] theorem coe_fixedPointsEquiv_apply (x : fixedPoints τ) :
    (τ.fixedPointsEquiv τ' f hX hε x : κ) =
      firstExit (f ∘ τ ∘ f.symm ∘ τ') (· ∈ fixedPoints τ') (f x) := by
  rw [fixedPointsEquiv, BijOn.equiv_apply]

-- High priority: `coe_fixedPointsEquiv_apply` has the same left-hand side and no hypothesis.
/-- Outside `X`, the bijection of the involution principle is `f`. -/
@[simp high] theorem coe_fixedPointsEquiv_of_notMem {x : fixedPoints τ} (hx : (x : ι) ∉ X) :
    (τ.fixedPointsEquiv τ' f hX hε x : κ) = f x := by
  rw [coe_fixedPointsEquiv_apply, firstExit_of_apply]
  exact mem_fixedPoints_iff.2 (τ'.map_of_notMem ((hX x).not.2 hx))

/-- For two equal involutions and the identity map, the bijection of the involution principle is the
identity. -/
@[simp] theorem fixedPointsEquiv_refl (hX : ∀ x, Equiv.refl ι x ∈ X ↔ x ∈ X)
    (hε : ∀ x ∈ X, ε (Equiv.refl ι x) = ε x) :
    τ.fixedPointsEquiv τ (.refl ι) hX hε = .refl _ :=
  Equiv.ext fun x ↦ Subtype.ext <| by simp [-mem_fixedPoints, x.property]

/-- The inverse of the bijection of the involution principle given by `τ`, `τ'` and `f` is the one
given by `τ'`, `τ` and `f.symm`. -/
@[simp] theorem fixedPointsEquiv_symm :
    (τ.fixedPointsEquiv τ' f hX hε).symm =
      τ'.fixedPointsEquiv τ f.symm (fun y ↦ by rw [← hX, f.apply_symm_apply])
        (fun y hy ↦ by rw [← hε _ (by rwa [← hX, f.apply_symm_apply]), f.apply_symm_apply]) := by
  refine Equiv.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (τ.fixedPointsEquiv τ' f hX hε).surjective y
  rw [Equiv.symm_apply_apply]
  refine Subtype.ext (f.injective ?_)
  obtain ⟨S, h, hA, -, -⟩ := τ.exists_bijOn_comp τ' f hX hε
  -- Transported to `κ`, the map iterated for `τ'`, `τ` and `f.symm` inverts the one for `τ`, `τ'`
  -- and `f`.
  have hsemi : Semiconj f (f.symm ∘ τ' ∘ f ∘ τ) (τ' ∘ f ∘ τ ∘ f.symm) := fun x ↦ by simp
  have hinv := LeftInvOn.firstExit (ψ := τ' ∘ f ∘ τ ∘ f.symm) (fun z _ ↦ by simp) h.mapsTo hA
    (mem_image_of_mem f x.property)
  have hexit := hsemi.firstExit (· ∈ f '' fixedPoints τ)
    (f.symm (τ.fixedPointsEquiv τ' f hX hε x))
  simp only [f.apply_symm_apply, f.injective.mem_set_image, coe_fixedPointsEquiv_apply,
    hinv] at hexit
  simp only [coe_fixedPointsEquiv_apply, f.symm_symm, hexit]

end TauCeti.SignReversingInvolution
