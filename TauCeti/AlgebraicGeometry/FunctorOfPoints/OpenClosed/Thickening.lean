/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor

/-!
# Open subfunctors and nilpotent thickenings

A point of a functor on `R`-algebras lies in an open subfunctor as soon as its image along a
surjection with nilpotent kernel does
(`TauCeti.FunctorOfPoints.IsOpenSubfunctor.mem_of_surjective`): an ideal whose image generates the
unit ideal modulo a nilpotent ideal generates the unit ideal.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/HodgeTate/Map.lean`: the use of `IsOpenSubfunctor.mem_of_isSquareZero`
  in `New.Variety.IsChartCovered.pairRestrictBijective`.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- If `π : A ⟶ B` is onto with nilpotent kernel, an ideal of `A` whose image generates `B` is the
unit ideal: otherwise it lies in a maximal ideal, which contains the kernel of `π`, and whose image
is a proper ideal. -/
theorem _root_.Ideal.eq_top_of_map_eq_top_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    {π : A →+* B} (hπ : Function.Surjective π) (hnil : ∀ x, π x = 0 → IsNilpotent x)
    {I : Ideal A} (hI : I.map π = ⊤) : I = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
  have hker : RingHom.ker π ≤ m := fun x hx ↦
    hm.isPrime.mem_of_pow_mem _ ((hnil x hx).choose_spec ▸ m.zero_mem)
  have h := Ideal.comap_map_of_surjective _ hπ m
  rw [eq_top_iff.2 (hI.symm.trans_le (Ideal.map_mono hIm)).ge, Ideal.comap_top,
    ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hker] at h
  exact hm.ne_top h.symm

/-- **Open subfunctors and nilpotent thickenings.** Let `G` be an open subfunctor of `F` and let
`π : A ⟶ B` be onto with nilpotent kernel. A point `x ∈ F(A)` whose image in `F(B)` lies in `G`
lies in `G`. -/
theorem IsOpenSubfunctor.mem_of_surjective {G : Subfunctor F} (hG : IsOpenSubfunctor G)
    {A B : CommAlgCat.{u} R} (π : A ⟶ B) (hπ : Function.Surjective π.hom)
    (hnil : ∀ x, π.hom x = 0 → IsNilpotent x) {x : F.obj (op (op A))}
    (hx : F.map π.op.op x ∈ G.obj (op (op B))) : x ∈ G.obj (op (op A)) := by
  obtain ⟨I, hI⟩ := (isOpenSubfunctor_iff G).1 hG A x
  have hid := hI A (𝟙 A)
  rw [op_id, op_id, F.map_id, types_id_apply] at hid
  refine hid.2 ?_
  rw [Ideal.eq_top_of_map_eq_top_of_surjective (π := π.hom.toRingHom) hπ hnil ((hI B π).1 hx)]
  exact Ideal.map_top _

end TauCeti.FunctorOfPoints
