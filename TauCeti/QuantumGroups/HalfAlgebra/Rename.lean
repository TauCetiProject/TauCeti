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
# Half algebras and maps of index types

Let `χ` be a symmetric matrix of scalars indexed by `L`, and `f : I → L` a map, injective or not.
The map of free algebras `θᵢ ↦ θ_(f i)` maps the radical of Lusztig's form for the pullback of `χ`
along `f` into the radical for `χ`. So it induces a map of half algebras.

If `f` is injective, then the map of free algebras is an embedding. It is adjoint, for Lusztig's
forms of the pullback and of `χ`, to the projection that kills the generators outside the image of
`f`. So it preserves the forms, an element is in the radical exactly when its image is, and the map
of half algebras is an embedding that preserves the forms.

If `f` is not injective, then the map of half algebras need not be injective, and need not preserve
the forms: if `f i = f j` with `i ≠ j`, then `θᵢ - θⱼ` maps to `0`.

## Main definitions

* `TauCeti.halfRename`: the algebra map of half algebras induced by a map of index types,
  injective or not.

## Main results

* `TauCeti.freePairing_lift_ι_comp`: for an injection, the projection is adjoint to the embedding.
* `TauCeti.lift_ι_comp_mem_halfRadical`: every map of index types, injective or not, maps the
  radical of the pullback of `χ` into the radical of `χ`.
* `TauCeti.lift_ι_comp_mem_halfRadical_iff`: for an injection, an element of the free algebra on `I`
  is in the radical exactly when its image is.
* `TauCeti.lift_comp_eq_zero_of_mem_halfRadical`: a family that satisfies the relations of `χ`
  satisfies those of its pullback after composition with a map of index types.
* `TauCeti.halfRename_injective`, `TauCeti.halfPairing_halfRename`: for an injection, the map of
  half algebras is injective and preserves the forms.
* `TauCeti.exists_injective_half`: for an injection, the same map for a matrix that is
  propositionally equal to the pullback of `χ`.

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

/-- Let `t` be a finite set of indices, and let `G` map `θₗ` to the sum of the `θᵢ` with `i ∈ t` and
`f i = l`. For `i ∈ t`, `G` intertwines the left skew derivatives of `θ_(f i)` and `θᵢ`. -/
private theorem freeRemove_lift_sum_fiber (f : I → L) {t : Finset I} {i : I} (hi : i ∈ t)
    (y : FreeAlgebra R L) :
    freeRemove (fun a b => χ (f a) (f b)) i (lift R (fun l => ∑ j ∈ t with f j = l, ι R j) y) =
      lift R (fun l => ∑ j ∈ t with f j = l, ι R j) (freeRemove χ (f i) y) := by
  induction y using FreeAlgebra.induction_ι_mul with
  | one => simp
  | smul r y hy => simp [hy]
  | add x y hx hy => simp [hx, hy]
  | ι_mul l y hy =>
    simp only [map_mul, lift_ι_apply, Finset.sum_mul, map_sum, freeRemove_ι_mul, map_add, map_smul,
      hy, Finset.sum_add_distrib, Finset.smul_sum]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2])
    rw [Finset.sum_ite_eq, apply_ite (lift R _), map_zero]
    simp [hi]

/-- The relabelling `θᵢ ↦ θ_(f i)` has an adjoint on each element: it is the map `G` above for every
finite set that contains the letters of the element. -/
private theorem exists_forall_freePairing_lift_ι_comp (f : I → L) (x : FreeAlgebra R I) :
    ∃ s : Finset I, ∀ t, s ⊆ t → ∀ y, freePairing χ (lift R (ι R ∘ f) x) y =
      freePairing (fun a b => χ (f a) (f b)) x
        (lift R (fun l => ∑ j ∈ t with f j = l, ι R j) y) := by
  induction x using FreeAlgebra.induction_ι_mul with
  | one =>
    refine ⟨∅, fun t _ y => ?_⟩
    have h : (algebraMapInv : FreeAlgebra R I →ₐ[R] R).comp
        (lift R fun l => ∑ j ∈ t with f j = l, ι R j) = algebraMapInv := by ext; simp
    rw [map_one, freePairing_one_left, freePairing_one_left, ← h, AlgHom.comp_apply]
  | smul r x hx =>
    obtain ⟨s, hs⟩ := hx
    exact ⟨s, fun t ht y => by simp [hs t ht]⟩
  | add x z hx hz =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨s', hs'⟩ := hz
    exact ⟨s ∪ s', fun t ht y => by
      simp [hs t (Finset.union_subset_left ht), hs' t (Finset.union_subset_right ht)]⟩
  | ι_mul i x hx =>
    obtain ⟨s, hs⟩ := hx
    refine ⟨insert i s, fun t ht y => ?_⟩
    simp only [map_mul, lift_ι_apply, Function.comp_apply, freePairing_ι_mul_left,
      hs t ((Finset.subset_insert i s).trans ht),
      freeRemove_lift_sum_fiber χ f (ht (Finset.mem_insert_self i s))]

variable {χ} in
/-- A map `f` of index types, injective or not, maps the radical of Lusztig's form for the pullback
of `χ` along `f` into the radical for `χ`. -/
theorem lift_ι_comp_mem_halfRadical (f : I → L) {x : FreeAlgebra R I}
    (hx : x ∈ halfRadical fun a b => χ (f a) (f b)) : lift R (ι R ∘ f) x ∈ halfRadical χ := by
  obtain ⟨s, hs⟩ := exists_forall_freePairing_lift_ι_comp χ f x
  exact mem_halfRadical.2 fun y => (hs s subset_rfl y).trans (mem_halfRadical.1 hx _)

variable {χ} in
/-- An element of the free algebra on `I` is in the radical of Lusztig's form exactly when its image
along an injection of index types is. -/
@[simp]
theorem lift_ι_comp_mem_halfRadical_iff (hf : Function.Injective f) {x : FreeAlgebra R I} :
    lift R (ι R ∘ f) x ∈ halfRadical χ ↔ x ∈ halfRadical fun a b => χ (f a) (f b) := by
  refine ⟨fun hx => mem_halfRadical.2 fun y => ?_, lift_ι_comp_mem_halfRadical f⟩
  rw [← freePairing_lift_ι_comp_lift_ι_comp χ hf]
  exact mem_halfRadical.1 hx _

variable {χ} in
/-- If a family `a` in an algebra satisfies the relations of `χ`, then `a ∘ f` satisfies the
relations of the pullback `ψ` of `χ` along a map `f` of index types, injective or not. The matrix
`ψ` need only be equal to the pullback, since for the matrices of Cartan data this is a theorem and
not a definition. -/
theorem lift_comp_eq_zero_of_mem_halfRadical {A : Type*} [Semiring A] [Algebra R A]
    {ψ : I → I → R} (hψ : ψ = fun a b => χ (f a) (f b)) {a : L → A}
    (ha : ∀ x ∈ halfRadical χ, lift R a x = 0) {x : FreeAlgebra R I} (hx : x ∈ halfRadical ψ) :
    lift R (a ∘ f) x = 0 := by
  subst hψ
  have h := ha _ (lift_ι_comp_mem_halfRadical f hx)
  rwa [hom_map_lift, ← Function.comp_assoc, ι_comp_lift] at h

end Semiring

variable [CommRing R] (χ : L → L → R) (hχ : ∀ a b, χ a b = χ b a) {f : I → L}

/-- The algebra map of half algebras `θᵢ ↦ θ_(f i)` induced by a map `f` of index types, injective
or not. It is defined on the half algebra of the pullback of `χ` along `f`. -/
def halfRename (f : I → L) :
    Half (fun a b => χ (f a) (f b)) (fun a b => hχ (f a) (f b)) →ₐ[R] Half χ hχ :=
  halfLift _ _ ((halfMk χ hχ).comp (lift R (ι R ∘ f))) fun _ hx =>
    (halfMk_eq_zero_iff χ hχ _).2 (lift_ι_comp_mem_halfRadical f hx)

@[simp]
theorem halfRename_halfMk (f : I → L) (x : FreeAlgebra R I) :
    halfRename χ hχ f (halfMk _ _ x) = halfMk χ hχ (lift R (ι R ∘ f) x) :=
  halfLift_halfMk ..

@[simp]
theorem halfRename_generator (f : I → L) (i : I) :
    halfRename χ hχ f (halfGenerator _ _ i) = halfGenerator χ hχ (f i) := by
  rw [← halfMk_ι, halfRename_halfMk, lift_ι_apply, Function.comp_apply, halfMk_ι]

/-- The map of half algebras induced by an injection of index types is injective. -/
theorem halfRename_injective (hf : Function.Injective f) :
    Function.Injective (halfRename χ hχ f) := by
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
  exact ⟨halfRename χ hχ f, halfRename_injective χ hχ hf, halfRename_halfMk χ hχ f⟩

/-- The map of half algebras induced by an injection of index types preserves Lusztig's forms. -/
@[simp]
theorem halfPairing_halfRename (hf : Function.Injective f)
    (x y : Half (fun a b => χ (f a) (f b)) fun a b => hχ (f a) (f b)) :
    halfPairing χ hχ (halfRename χ hχ f x) (halfRename χ hχ f y) =
      halfPairing _ _ x y := by
  obtain ⟨x, rfl⟩ := halfMk_surjective _ _ x
  obtain ⟨y, rfl⟩ := halfMk_surjective _ _ y
  rw [halfRename_halfMk, halfRename_halfMk, halfPairing_halfMk, halfPairing_halfMk,
    freePairing_lift_ι_comp_lift_ι_comp χ hf]

end TauCeti
