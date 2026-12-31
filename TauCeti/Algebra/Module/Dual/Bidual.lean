/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Full faithfulness from biduality

When evaluation identifies a module `N` with its double `E`-dual (possibly over a commuting scalar
semiring `S` acting on `E`), precomposition `LinearMap.lcomp` is bijective on morphisms into `N`
(`TauCeti.bijective_lcomp_of_evalEquiv`). Specializing `S` to `R` gives the corresponding result
whenever `LinearMap.applyₗ` is bijective (`TauCeti.bijective_lcomp_of_bijective_applyₗ`). Neither
injectivity nor finiteness is required.

Biduality also detects bijectivity: a map `g` is bijective if its transpose `ℓ ↦ ℓ ∘ g` between
`E`-duals is (`TauCeti.bijective_of_bijective_comp_comp_of_bijective_applyₗ`). This is stated for a
`σ`-semilinear `g` and the twisted transpose `ℓ ↦ e ∘ ℓ ∘ g`, where `e` is a `τ`-semilinear
endomorphism of `E` and `τ ∘ σ = 1`: each `e ∘ ℓ ∘ g` is then an `R`-linear form, and the twisted
transpose is a `τ`-semilinear map between the duals.

## Main results

* `TauCeti.bijective_lcomp_of_evalEquiv`: precomposition `(M →ₗ[R] N) → ((N →ₗ[R] E) →ₗ[S]
  (M →ₗ[R] E))` is bijective whenever evaluation identifies `N` with `(N →ₗ[R] E) →ₗ[S] E`.
* `TauCeti.bijective_lcomp_of_bijective_applyₗ`: precomposition `(M →ₗ[R] N) → ((N →ₗ[R] E) →ₗ[R]
  (M →ₗ[R] E))` is bijective whenever `LinearMap.applyₗ` is bijective on `N`.
* `TauCeti.bijective_of_bijective_comp_comp_of_bijective_applyₗ`: a semilinear map `g : M → N` is
  bijective if `ℓ ↦ e ∘ ℓ ∘ g` is a bijection of the `E`-duals, for a semilinear `e : E → E`, when
  `LinearMap.applyₗ` is bijective on `M` and injective on `N`. Injectivity of `g` needs less
  (`TauCeti.injective_of_surjective_comp_comp`).
-/

public section

noncomputable section

universe u v w z

namespace TauCeti

open LinearMap

section Semiring

variable {R : Type u} [Semiring R] {E : Type v} [AddCommMonoid E] [Module R E]

/-- If evaluation identifies `N` with its double `E`-dual for a commuting scalar action `S` on `E`,
then precomposition `(M →ₗ[R] N) → ((N →ₗ[R] E) →ₗ[S] (M →ₗ[R] E))` is bijective for every
`R`-module `M`. No injectivity, finiteness, or commutativity hypothesis is needed. -/
theorem bijective_lcomp_of_evalEquiv (S : Type*) [Semiring S] [Module S E]
    [SMulCommClass R S E] [SMulCommClass S R E] {M : Type w} [AddCommMonoid M] [Module R M]
    {N : Type z} [AddCommMonoid N] [Module R N]
    (e : N ≃ₗ[R] ((N →ₗ[R] E) →ₗ[S] E)) (he : ∀ (n : N) (φ : N →ₗ[R] E), e n φ = φ n) :
    Function.Bijective (fun f : M →ₗ[R] N ↦ f.lcomp S E) := by
  constructor
  · intro f₁ f₂ hf
    refine LinearMap.ext fun m ↦ e.injective (LinearMap.ext fun φ ↦ ?_)
    rw [he, he]
    exact LinearMap.congr_fun (LinearMap.congr_fun hf φ) m
  · intro g
    refine ⟨e.symm.toLinearMap.comp g.flip, ?_⟩
    ext φ m
    have h := congrArg (fun ψ : (N →ₗ[R] E) →ₗ[S] E ↦ ψ φ) (e.apply_symm_apply (g.flip m))
    simpa only [lcomp_apply, comp_apply, LinearEquiv.coe_toLinearMap, he, flip_apply] using h

end Semiring

section CommSemiring

variable {R : Type u} [CommSemiring R] {E : Type v} [AddCommMonoid E] [Module R E]

/-- If evaluation `N → Hom_R(Hom_R(N, E), E)` is bijective, then precomposition
`(M →ₗ[R] N) → ((N →ₗ[R] E) →ₗ[R] (M →ₗ[R] E))` is bijective for every `R`-module `M`. -/
theorem bijective_lcomp_of_bijective_applyₗ {M : Type w} [AddCommMonoid M] [Module R M]
    {N : Type z} [AddCommMonoid N] [Module R N]
    (hN : Function.Bijective (applyₗ : N →ₗ[R] (N →ₗ[R] E) →ₗ[R] E)) :
    Function.Bijective (fun f : M →ₗ[R] N ↦ f.lcomp R E) :=
  bijective_lcomp_of_evalEquiv R (LinearEquiv.ofBijective applyₗ hN) fun _ _ ↦ rfl

end CommSemiring

/-! ### Bijectivity of semilinear maps from their transposes -/

section CompComp

variable {R : Type*} [CommSemiring R] {E M N : Type*} [AddCommMonoid E] [Module R E]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] {σ τ : R →+* R}
  [RingHomCompTriple σ τ (.id R)] {g : M →ₛₗ[σ] N} {e : E →ₛₗ[τ] E}

/-- Let `g : M → N` be `σ`-semilinear and `e : E → E` be `τ`-semilinear, for ring endomorphisms of
`R` with `τ ∘ σ = 1`. If the linear maps `M → E` separate the points of `M` and `ℓ ↦ e ∘ ℓ ∘ g` is a
surjection `Hom_R(N, E) → Hom_R(M, E)`, then `g` is injective. -/
theorem injective_of_surjective_comp_comp
    (hM : Function.Injective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E))
    (h : Function.Surjective fun ℓ : N →ₗ[R] E ↦ ((e ∘ₛₗ ℓ) ∘ₛₗ g : M →ₗ[R] E)) :
    Function.Injective g := by
  refine fun x y hxy ↦ hM (LinearMap.ext fun ψ ↦ ?_)
  obtain ⟨ℓ, rfl⟩ := h ψ
  simp [hxy]

/-- If `ℓ ↦ e ∘ ℓ ∘ g` is injective on `Hom_R(N, E)` and the linear maps `N → E` separate the points
of `N`, then `σ ∘ τ` acts on `N` as the identity, although only `τ ∘ σ = 1` is assumed. -/
theorem smul_eq_smul_of_injective_comp_comp
    (hN : Function.Injective (LinearMap.applyₗ : N →ₗ[R] (N →ₗ[R] E) →ₗ[R] E))
    (h : Function.Injective fun ℓ : N →ₗ[R] E ↦ ((e ∘ₛₗ ℓ) ∘ₛₗ g : M →ₗ[R] E)) (r : R) (y : N) :
    σ (τ r) • y = r • y := by
  refine hN (LinearMap.ext fun ℓ ↦ ?_)
  have h0 : σ (τ r) • ℓ = r • ℓ := h <| LinearMap.ext fun x ↦ by
    simp [map_smulₛₗ e, RingHomCompTriple.comp_apply (σ₁₂ := σ) (σ₂₃ := τ)]
  simpa using LinearMap.congr_fun h0 y

/-- **Biduality detects bijectivity of semilinear maps.** Let `σ` and `τ` be ring endomorphisms of
`R` with `τ ∘ σ = 1`, for instance inverse automorphisms, let `g : M → N` be `σ`-semilinear and let
`e : E → E` be `τ`-semilinear. If evaluation into the double `E`-dual is bijective for `M` and
injective for `N`, and `ℓ ↦ e ∘ ℓ ∘ g` is a bijection `Hom_R(N, E) → Hom_R(M, E)`, then `g` is
bijective. -/
theorem bijective_of_bijective_comp_comp_of_bijective_applyₗ
    (hM : Function.Bijective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E))
    (hN : Function.Injective (LinearMap.applyₗ : N →ₗ[R] (N →ₗ[R] E) →ₗ[R] E))
    (h : Function.Bijective fun ℓ : N →ₗ[R] E ↦ ((e ∘ₛₗ ℓ) ∘ₛₗ g : M →ₗ[R] E)) :
    Function.Bijective g := by
  have hστ (r : R) : τ (σ r) = r := RingHomCompTriple.comp_apply (σ₁₃ := .id R)
  choose S hS using h.2
  have hS' (ψ : M →ₗ[R] E) (x : M) : e (S ψ (g x)) = ψ x := LinearMap.congr_fun (hS ψ) x
  -- By biduality for `M`, the linear form `e ∘ ℓ ∘ g ↦ e (ℓ y)` on `Hom(M, E)` is evaluation at
  -- some `β y`. The resulting map `β : N → M` is the inverse of `g`.
  have hβ (y : N) : ∃ x : M, ∀ ℓ : N →ₗ[R] E, e (ℓ (g x)) = e (ℓ y) := by
    have hadd (ψ ψ' : M →ₗ[R] E) : S (ψ + ψ') = S ψ + S ψ' :=
      h.1 (LinearMap.ext fun x ↦ by simp [hS'])
    have hsmul (r : R) (ψ : M →ₗ[R] E) : S (r • ψ) = σ r • S ψ :=
      h.1 (LinearMap.ext fun x ↦ by simp [hS', map_smulₛₗ e, hστ])
    obtain ⟨x, hx⟩ := hM.2
      { toFun ψ := e (S ψ y)
        map_add' ψ ψ' := by simp [hadd]
        map_smul' r ψ := by simp [hsmul, map_smulₛₗ e, hστ] }
    refine ⟨x, fun ℓ ↦ ?_⟩
    have hℓ : S ((e ∘ₛₗ ℓ) ∘ₛₗ g) = ℓ := h.1 (hS _)
    simpa [hℓ] using LinearMap.congr_fun hx ((e ∘ₛₗ ℓ) ∘ₛₗ g)
  choose β hβ using hβ
  refine ⟨injective_of_surjective_comp_comp hM.1 h.2, fun y ↦ ⟨β y, hN (LinearMap.ext fun ℓ ↦ ?_)⟩⟩
  -- `ℓ ∘ g ∘ β` is linear and agrees with `ℓ` on the range of `g`, so it is `ℓ`.
  have hβ_eq {z : N} {x : M} (H : ∀ ℓ : N →ₗ[R] E, e (ℓ z) = e (ℓ (g x))) : β z = x :=
    hM.1 (LinearMap.ext fun ψ ↦ by simpa [hS'] using (hβ z (S ψ)).trans (H (S ψ)))
  let ℓ' : N →ₗ[R] E :=
    { toFun z := ℓ (g (β z))
      map_add' z z' := by
        rw [hβ_eq (z := z + z') (x := β z + β z') fun ℓ ↦ by simp [hβ]]
        simp
      map_smul' r z := by
        rw [hβ_eq (z := r • z) (x := τ r • β z) fun ℓ ↦ by
          simp [hβ, map_smulₛₗ e, map_smulₛₗ g, hστ]]
        simp [map_smulₛₗ g, smul_eq_smul_of_injective_comp_comp hN h.1] }
  exact LinearMap.congr_fun (h.1 (LinearMap.ext fun x ↦ by simp [ℓ', hβ_eq fun _ ↦ rfl]) : ℓ' = ℓ) y

end CompComp

end TauCeti
