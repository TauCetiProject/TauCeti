/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeAlgebra.KillCompl
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
import TauCeti.Algebra.FreeAlgebra

/-!
# Half algebras and injections of index types

Let `χ` be a symmetric matrix of scalars indexed by `L`, and `f : I → L` an injection. The embedding
of the free algebra on `I` in the free algebra on `L` is adjoint, for Lusztig's forms of the
restriction of `χ` and of `χ`, to the projection that kills the generators outside the image of
`f`. So it preserves the forms and the radicals, and gives an embedding of half algebras.

## Main definitions

* `TauCeti.halfRename`: the algebra map of half algebras induced by an injection of index types.

## Main results

* `TauCeti.freePairing_lift_ι_comp`: the projection is adjoint to the embedding.
* `TauCeti.lift_ι_comp_mem_halfRadical_iff`: an element of the free algebra on `I` is in the radical
  exactly when its image is.
* `TauCeti.halfRename_injective`, `TauCeti.halfPairing_halfRename`: the map of half algebras
  is injective and preserves the forms.
* `TauCeti.exists_injective_half`: the same map for a matrix that is propositionally equal to the
  restriction of `χ`.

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

/-- The projection along `f` intertwines the left skew derivatives of the generators in the image of
`f`. -/
theorem freeRemove_killCompl (hf : Function.Injective f) (i : I) (y : FreeAlgebra R L) :
    freeRemove (fun a b => χ (f a) (f b)) i (killCompl hf y) =
      killCompl hf (freeRemove χ (f i) y) := by
  induction y using FreeAlgebra.induction_ι_mul with
  | one => simp
  | smul r y hy => simp [hy]
  | add x y hx hy => simp [hx, hy]
  | ι_mul l y hy =>
    by_cases hl : ∃ k, f k = l
    · obtain ⟨k, rfl⟩ := hl
      simp [freeRemove_ι_mul, hy, hf.eq_iff, apply_ite]
    · have hl' (k) : f k ≠ l := fun hk => hl ⟨k, hk⟩
      simp [freeRemove_ι_mul, killCompl_ι_eq_zero hf hl', hl' i]

/-- The projection along `f` is adjoint to the embedding along `f`. -/
theorem freePairing_lift_ι_comp (hf : Function.Injective f) (x : FreeAlgebra R I)
    (y : FreeAlgebra R L) :
    freePairing χ (lift R (ι R ∘ f) x) y =
      freePairing (fun a b => χ (f a) (f b)) x (killCompl hf y) := by
  induction x using FreeAlgebra.induction_ι_mul generalizing y with
  | one => simp
  | smul r x hx => simp [hx]
  | add x z hx hz => simp [hx, hz]
  | ι_mul i x hx =>
    rw [map_mul, lift_ι_apply, Function.comp_apply, freePairing_ι_mul_left, hx,
      freePairing_ι_mul_left, freeRemove_killCompl χ hf]

/-- The embedding of free algebras along an injection of index types preserves Lusztig's form. -/
@[simp]
theorem freePairing_lift_ι_comp_lift_ι_comp (hf : Function.Injective f) (x y : FreeAlgebra R I) :
    freePairing χ (lift R (ι R ∘ f) x) (lift R (ι R ∘ f) y) =
      freePairing (fun a b => χ (f a) (f b)) x y := by
  rw [freePairing_lift_ι_comp χ hf, killCompl_lift_ι_comp hf]

variable {χ} in
/-- An element of the free algebra on `I` is in the radical of Lusztig's form exactly when its image
along an injection of index types is. -/
@[simp]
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
def halfRename (hf : Function.Injective f) :
    Half (fun a b => χ (f a) (f b)) (fun a b => hχ (f a) (f b)) →ₐ[R] Half χ hχ :=
  halfLift _ _ ((halfMk χ hχ).comp (lift R (ι R ∘ f))) fun _ hx =>
    (halfMk_eq_zero_iff χ hχ _).2 ((lift_ι_comp_mem_halfRadical_iff hf).2 hx)

@[simp]
theorem halfRename_halfMk (hf : Function.Injective f) (x : FreeAlgebra R I) :
    halfRename χ hχ hf (halfMk _ _ x) = halfMk χ hχ (lift R (ι R ∘ f) x) :=
  halfLift_halfMk ..

@[simp]
theorem halfRename_generator (hf : Function.Injective f) (i : I) :
    halfRename χ hχ hf (halfGenerator _ _ i) = halfGenerator χ hχ (f i) := by
  rw [← halfMk_ι, halfRename_halfMk, lift_ι_apply, Function.comp_apply, halfMk_ι]

/-- The map of half algebras induced by an injection of index types is injective. -/
theorem halfRename_injective (hf : Function.Injective f) :
    Function.Injective (halfRename χ hχ hf) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨x, rfl⟩ := halfMk_surjective _ _ x
  rwa [halfRename_halfMk, halfMk_eq_zero_iff, lift_ι_comp_mem_halfRadical_iff hf,
    ← halfMk_eq_zero_iff _ fun a b => hχ (f a) (f b)] at hx

/-- `TauCeti.halfRename` for a matrix `ψ` that is only propositionally equal to the restriction of
`χ` along `f`: there is an injective algebra map given on representatives by renaming the
generators. -/
theorem exists_injective_half (hf : Function.Injective f) {ψ : I → I → R}
    (hψ : ∀ a b, ψ a b = ψ b a) (h : ψ = fun a b => χ (f a) (f b)) :
    ∃ g : Half ψ hψ →ₐ[R] Half χ hχ,
      Function.Injective g ∧ ∀ x, g (halfMk ψ hψ x) = halfMk χ hχ (lift R (ι R ∘ f) x) := by
  subst h
  exact ⟨halfRename χ hχ hf, halfRename_injective χ hχ hf, halfRename_halfMk χ hχ hf⟩

/-- The map of half algebras induced by an injection of index types preserves Lusztig's forms. -/
@[simp]
theorem halfPairing_halfRename (hf : Function.Injective f)
    (x y : Half (fun a b => χ (f a) (f b)) fun a b => hχ (f a) (f b)) :
    halfPairing χ hχ (halfRename χ hχ hf x) (halfRename χ hχ hf y) =
      halfPairing _ _ x y := by
  obtain ⟨x, rfl⟩ := halfMk_surjective _ _ x
  obtain ⟨y, rfl⟩ := halfMk_surjective _ _ y
  rw [halfRename_halfMk, halfRename_halfMk, halfPairing_halfMk, halfPairing_halfMk,
    freePairing_lift_ι_comp_lift_ι_comp χ hf]

end TauCeti
