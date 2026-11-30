/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.OrbitWindow

/-!
# Orbit observations: factors and products

An equivariant map `π : X → Y` (`π (g • x) = g • π x`) intertwines orbit labels, window sums,
orbit σ-algebras and orbit entourages: observing `η ∘ π` along `F` is observing `η` along `F` at
`π x`. For the diagonal action on `X × Y`, orbit labels and window sums of observables of the two
coordinates split coordinatewise, and orbit entourages of the coordinate entourages are the
intersections of the pulled-back orbit entourages.

## Main results

* `TauCeti.orbitLabel_comp`, `TauCeti.windowSum_comp`, `TauCeti.orbitSigma_comp`,
  `TauCeti.orbitEntourage_preimage`, `TauCeti.mapsTo_orbitEntourage`: factor compatibility.
* `TauCeti.orbitLabel_prod`, `TauCeti.windowSum_fst_add_snd`, `TauCeti.orbitEntourage_prod`:
  product compatibility.
-/
public section

open Finset

namespace TauCeti

variable {M X Y A B E : Type*}

section SMul

variable [SMul M X] [SMul M Y]

/-! ### Factors -/

variable {π : X → Y}

/-- **Factor compatibility.** Observing `η ∘ π` along a window is observing `η` at `π x`, for an
equivariant `π`. -/
theorem orbitLabel_comp (hπ : ∀ (g : M) (x : X), π (g • x) = g • π x) (F : Finset M)
    (η : Y → A) : orbitLabel F (η ∘ π) = orbitLabel F η ∘ π := by
  ext x g
  simp [hπ]

/-- Window sums of `f ∘ π` are window sums of `f` at `π x`, for an equivariant `π`. -/
theorem windowSum_comp [AddCommMonoid E] (hπ : ∀ (g : M) (x : X), π (g • x) = g • π x)
    (F : Finset M) (f : Y → E) : windowSum F (f ∘ π) = windowSum F f ∘ π := by
  ext x
  simp [windowSum_def, hπ]

/-- Orbit entourages of a pulled-back entourage are the pulled-back orbit entourages, for an
equivariant `π`. -/
theorem orbitEntourage_preimage (hπ : ∀ (g : M) (x : X), π (g • x) = g • π x) (F : Finset M)
    (V : SetRel Y Y) :
    orbitEntourage F (Prod.map π π ⁻¹' V) = Prod.map π π ⁻¹' orbitEntourage F V := by
  ext ⟨x, y⟩
  simp [hπ]

/-- An equivariant map sending `U`-close pairs to `V`-close pairs sends pairs whose orbits stay
`U`-close along a window to pairs whose orbits stay `V`-close along it. -/
theorem mapsTo_orbitEntourage (hπ : ∀ (g : M) (x : X), π (g • x) = g • π x) (F : Finset M)
    {U : SetRel X X} {V : SetRel Y Y} (hUV : ∀ x y, (x, y) ∈ U → (π x, π y) ∈ V) {x y : X}
    (hxy : (x, y) ∈ orbitEntourage F U) : (π x, π y) ∈ orbitEntourage F V :=
  mem_orbitEntourage.2 fun g hg ↦ by simpa [hπ] using hUV _ _ (mem_orbitEntourage.1 hxy g hg)

/-! ### Products -/

/-- **Product compatibility.** For the diagonal action, the orbit label of a pair of coordinate
labels is the pair of their orbit labels. -/
theorem orbitLabel_prod (F : Finset M) (ξ : X → A) (η : Y → B) (p : X × Y) :
    orbitLabel F (fun q : X × Y ↦ (ξ q.1, η q.2)) p =
      fun g ↦ (orbitLabel F ξ p.1 g, orbitLabel F η p.2 g) := by
  ext g <;> simp

/-- For the diagonal action, window sums of a sum of coordinate observables split. -/
theorem windowSum_fst_add_snd [AddCommMonoid E] (F : Finset M) (f : X → E) (h : Y → E)
    (p : X × Y) :
    windowSum F (fun q : X × Y ↦ f q.1 + h q.2) p = windowSum F f p.1 + windowSum F h p.2 := by
  simp [windowSum_def, sum_add_distrib]

/-- For the diagonal action, the orbit entourage of the product of two entourages is the product
of their orbit entourages. -/
theorem orbitEntourage_prod (F : Finset M) (U : SetRel X X) (V : SetRel Y Y) :
    orbitEntourage F (Prod.map Prod.fst Prod.fst ⁻¹' U ∩ Prod.map Prod.snd Prod.snd ⁻¹' V) =
      Prod.map Prod.fst Prod.fst ⁻¹' orbitEntourage F U ∩
        Prod.map Prod.snd Prod.snd ⁻¹' orbitEntourage F V := by
  rw [orbitEntourage_inter, orbitEntourage_preimage (fun _ _ ↦ rfl),
    orbitEntourage_preimage (fun _ _ ↦ rfl)]

/-! ### The σ-algebra of an orbit label -/

variable [MeasurableSpace A]

/-- The orbit σ-algebra of `η ∘ π` is the pullback along an equivariant `π` of the orbit
σ-algebra of `η`. -/
theorem orbitSigma_comp (hπ : ∀ (g : M) (x : X), π (g • x) = g • π x) (F : Finset M)
    (η : Y → A) : orbitSigma F (η ∘ π) = (orbitSigma F η).comap π := by
  rw [orbitSigma_def, orbitSigma_def, orbitLabel_comp hπ, MeasurableSpace.comap_comp]

end SMul

end TauCeti
