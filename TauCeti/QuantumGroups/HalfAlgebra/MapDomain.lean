/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeAlgebra.Project
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
import TauCeti.Algebra.FreeAlgebra

/-!
# Half algebras and injections of index types

Let `χ` be a symmetric matrix of scalars indexed by `L`, and `f : I → L` an injection. The embedding
of the free algebra on `I` in the free algebra on `L` is adjoint, for Lusztig's forms of the
restriction of `χ` and of `χ`, to the projection that kills the generators outside the image of
`f`. So it preserves the forms and the radicals, and gives an embedding of half algebras.

## Main definitions

* `TauCeti.halfMapDomain`: the algebra map of half algebras induced by an injection of index types.

## Main results

* `TauCeti.freePairing_lift_ι_comp`: the projection is adjoint to the embedding.
* `TauCeti.lift_ι_comp_mem_halfRadical_iff`: an element of the free algebra on `I` is in the radical
  exactly when its image is.
* `TauCeti.halfMapDomain_injective`, `TauCeti.halfPairing_halfMapDomain`: the map of half algebras
  is injective and preserves the forms.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, §1.2.
-/

public section

noncomputable section

open FreeAlgebra

namespace TauCeti

variable {R I L : Type*} [DecidableEq I] [DecidableEq L]

section Semiring

variable [CommSemiring R] (χ : L → L → R) {f : I → L}

omit [DecidableEq I] in
/-- The left skew derivative of a generator outside the image of `f` vanishes on the image of the
embedding along `f`. -/
theorem freeRemove_lift_ι_comp_of_ne {l : L} (hl : ∀ i, f i ≠ l) (x : FreeAlgebra R I) :
    freeRemove χ l (lift R (ι R ∘ f) x) = 0 := by
  induction x using FreeAlgebra.induction_ι_mul with
  | one => simp
  | smul r x hx => simp [hx]
  | add x y hx hy => simp [hx, hy]
  | ι_mul i x hx => simp [freeRemove_ι_mul, hx, (hl i).symm]

omit [DecidableEq I] [DecidableEq L] in
/-- A diagonal scaling fixes the image of the embedding along `f` if its factors on the image of `f`
are `1`. -/
theorem diagScale_lift_ι_comp_of_eq_one {c : L → R} (hc : ∀ i, c (f i) = 1)
    (x : FreeAlgebra R I) : diagScale c (lift R (ι R ∘ f) x) = lift R (ι R ∘ f) x := by
  have h : (diagScale c).comp (lift R (ι R ∘ f)) = lift R (ι R ∘ f) := by
    ext i
    simp [hc]
  exact DFunLike.congr_fun h x

/-- The projection along `f` intertwines the left skew derivatives of the generators in the image of
`f`. -/
theorem freeRemove_project (hf : Function.Injective f) (i : I) (y : FreeAlgebra R L) :
    freeRemove (fun a b => χ (f a) (f b)) i (project f y) = project f (freeRemove χ (f i) y) := by
  induction y using FreeAlgebra.induction_ι_mul with
  | one => simp
  | smul r y hy => simp [hy]
  | add x y hx hy => simp [hx, hy]
  | ι_mul l y hy =>
    by_cases hl : ∃ k, f k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [map_mul (project f), project_ι hf, freeRemove_ι_mul, hy, freeRemove_ι_mul, map_add,
        map_smul, map_mul (project f), project_ι hf, apply_ite (project f), map_zero]
      simp only [hf.eq_iff]
    · have h0 : project f (ι R l) = 0 := project_ι_of_ne fun k hk => hl ⟨k, hk⟩
      rw [map_mul (project f), h0, zero_mul, map_zero, freeRemove_ι_mul,
        ite_eq_right fun h => hl ⟨i, h⟩, zero_add, map_smul, map_mul (project f), h0, zero_mul,
        smul_zero]

/-- The projection along `f` is adjoint to the embedding along `f`. -/
theorem freePairing_lift_ι_comp (hf : Function.Injective f) (x : FreeAlgebra R I)
    (y : FreeAlgebra R L) :
    freePairing χ (lift R (ι R ∘ f) x) y =
      freePairing (fun a b => χ (f a) (f b)) x (project f y) := by
  induction x using FreeAlgebra.induction_ι_mul generalizing y with
  | one => simp
  | smul r x hx => simp [hx]
  | add x z hx hz => simp [hx, hz]
  | ι_mul i x hx =>
    rw [map_mul, lift_ι_apply, Function.comp_apply, freePairing_ι_mul_left, hx,
      freePairing_ι_mul_left, freeRemove_project χ hf]

/-- The embedding of free algebras along an injection of index types preserves Lusztig's form. -/
theorem freePairing_lift_ι_comp_lift_ι_comp (hf : Function.Injective f) (x y : FreeAlgebra R I) :
    freePairing χ (lift R (ι R ∘ f) x) (lift R (ι R ∘ f) y) =
      freePairing (fun a b => χ (f a) (f b)) x y := by
  rw [freePairing_lift_ι_comp χ hf, project_lift_ι_comp hf]

variable {χ} in
/-- An element of the free algebra on `I` is in the radical of Lusztig's form exactly when its image
along an injection of index types is. -/
theorem lift_ι_comp_mem_halfRadical_iff (hf : Function.Injective f) {x : FreeAlgebra R I} :
    lift R (ι R ∘ f) x ∈ halfRadical χ ↔ x ∈ halfRadical fun a b => χ (f a) (f b) := by
  refine ⟨fun hx => mem_halfRadical.2 fun y => ?_, fun hx => mem_halfRadical.2 fun y => ?_⟩
  · rw [← freePairing_lift_ι_comp_lift_ι_comp χ hf]
    exact mem_halfRadical.1 hx _
  · rw [freePairing_lift_ι_comp χ hf]
    exact mem_halfRadical.1 hx _

end Semiring

variable [CommRing R] (χ : L → L → R) (hχ : ∀ a b, χ a b = χ b a) {f : I → L}

/-- The algebra map of half algebras `θᵢ ↦ θ_(f i)` induced by an injection `f` of index types. -/
def halfMapDomain (hf : Function.Injective f) :
    Half (fun a b => χ (f a) (f b)) (fun a b => hχ (f a) (f b)) →ₐ[R] Half χ hχ :=
  halfLift _ _ ((halfMk χ hχ).comp (lift R (ι R ∘ f))) fun _ hx =>
    (halfMk_eq_zero_iff χ hχ _).2 ((lift_ι_comp_mem_halfRadical_iff hf).2 hx)

@[simp]
theorem halfMapDomain_halfMk (hf : Function.Injective f) (x : FreeAlgebra R I) :
    halfMapDomain χ hχ hf (halfMk _ _ x) = halfMk χ hχ (lift R (ι R ∘ f) x) :=
  halfLift_halfMk ..

@[simp]
theorem halfMapDomain_generator (hf : Function.Injective f) (i : I) :
    halfMapDomain χ hχ hf (halfGenerator _ _ i) = halfGenerator χ hχ (f i) := by
  rw [← halfMk_ι, halfMapDomain_halfMk, lift_ι_apply, Function.comp_apply, halfMk_ι]

/-- The map of half algebras induced by an injection of index types is injective. -/
theorem halfMapDomain_injective (hf : Function.Injective f) :
    Function.Injective (halfMapDomain χ hχ hf) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨x, rfl⟩ := halfMk_surjective _ _ x
  rwa [halfMapDomain_halfMk, halfMk_eq_zero_iff, lift_ι_comp_mem_halfRadical_iff hf,
    ← halfMk_eq_zero_iff _ fun a b => hχ (f a) (f b)] at hx

/-- The map of half algebras induced by an injection of index types preserves Lusztig's forms. -/
@[simp]
theorem halfPairing_halfMapDomain (hf : Function.Injective f)
    (x y : Half (fun a b => χ (f a) (f b)) fun a b => hχ (f a) (f b)) :
    halfPairing χ hχ (halfMapDomain χ hχ hf x) (halfMapDomain χ hχ hf y) =
      halfPairing _ _ x y := by
  obtain ⟨x, rfl⟩ := halfMk_surjective _ _ x
  obtain ⟨y, rfl⟩ := halfMk_surjective _ _ y
  rw [halfMapDomain_halfMk, halfMapDomain_halfMk, halfPairing_halfMk, halfPairing_halfMk,
    freePairing_lift_ι_comp_lift_ι_comp χ hf]

end TauCeti
