/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling
import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.EssImage
import TauCeti.CategoryTheory.FiberedCategory.HomLift

/-!
# CoCartesian edges in homotopy categories over a strict Segal base

Let `q : Y ⟶ T` be a map from a quasicategory to a strict Segal simplicial set, such as the nerve
of a category or a simplicial set of functors into a nerve. The base then has no nontrivial
homotopies of edges, so that coCartesian edges of `q` are visible in the functor `h Y ⥤ h T` of
homotopy categories.

## Main results

* `SSet.Edge.IsCoCartesian.isStronglyCocartesian_homMk`: the class of a `q`-coCartesian edge is
  strongly coCartesian for `h Y ⥤ h T`.

Over a general base this fails, since the homotopy category of `Y` forgets the homotopies of `T`
over which its homotopies lie. The fibres of `q` are described in the same way in
`TauCeti/AlgebraicTopology/Quasicategory/HomotopyCategory/Fiber.lean`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.1.10.
-/

public section

universe u

open CategoryTheory Functor Limits Simplicial

namespace SSet

variable {Y T : SSet.{u}} [T.IsStrictSegal]

open HomotopyCategory in
/-- **CoCartesian edges are coCartesian in the homotopy category.** Let `q : Y ⟶ T` be a map from a
quasicategory to a strict Segal simplicial set. The class of a `q`-coCartesian edge over `g` is
strongly coCartesian over the class of `g` for the functor `h Y ⥤ h T`. -/
theorem Edge.IsCoCartesian.isStronglyCocartesian_homMk [Quasicategory Y] {q : Y ⟶ T}
    {x y : Y _⦋0⦌} {f : Edge x y} (hf : f.IsCoCartesian q) {v w : T _⦋0⦌} {g : Edge v w}
    (hg : (f.map q).edge = g.edge) :
    (mapHomotopyCategory q).IsStronglyCocartesian (homMk g) (homMk f) := by
  cases Edge.sigma_ext hg
  -- The functor `h q` sends the class of `f` to the class of its image, by definition.
  have : (mapHomotopyCategory q).IsHomLift (homMk (f.map q)) (homMk f) := IsHomLift.map (homMk f)
  refine { universal_property' := fun {z} g φ' _ ↦ ?_ }
  induction z with | mk z =>
  obtain ⟨f', rfl⟩ := homMk_surjective φ'
  -- The functor `h q` sends the class of a vertex or edge to the class of its image, by
  -- definition.
  obtain ⟨g, rfl⟩ : ∃ g₀ : Edge (q.app _ y) (q.app _ z), homMk g₀ = g := homMk_surjective g
  have hg : (mapHomotopyCategory q).map (homMk f') =
    (mapHomotopyCategory q).map (homMk f) ≫ homMk g := isHomLift_iff_map_eq.1 ‹_›
  obtain ⟨c⟩ : Nonempty (Edge.CompStruct (f.map q) g (f'.map q)) :=
    (homMk_comp_homMk_eq_iff _ _ _).1 hg.symm
  -- The factorization fills a horn `Λ[2, 0]` over `c`.
  obtain ⟨χ, d, hd⟩ := Edge.exists_compStruct_of_exists_lift_horn_zero q c.simplex f f'
    c.d₂ c.d₁ fun σ₀ hσ₀ hτ ↦ hf.exists_lift_horn_zero σ₀ hσ₀ _ hτ
  have hχ : (χ.map q).edge = g.edge :=
    (d.map q).d₀.symm.trans ((congrArg (T.δ 0) hd).trans c.d₀)
  have hχ' : (mapHomotopyCategory q).map (homMk χ) = homMk g := congrArg homMk (Edge.ext hχ)
  refine ⟨homMk χ, ⟨isHomLift_iff_map_eq.2 hχ', homMk_comp_homMk d⟩, ?_⟩
  rintro ψ ⟨hψ, hψ'⟩
  obtain ⟨ψ, rfl⟩ := homMk_surjective ψ
  have hψ : (mapHomotopyCategory q).map (homMk ψ) = homMk g := isHomLift_iff_map_eq.1 hψ
  have hψg : ψ.map q = g := homMk_injective hψ
  obtain ⟨e⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hψ'
  -- Uniqueness fills a horn `Λ[3, 0]` over a degenerate `3`-simplex.
  have he : (d.map q).simplex = (e.map q).simplex :=
    IsStrictSegal.ext_of_δ_zero_of_δ_last (n := 0)
      ((d.map q).d₀.trans (hχ.trans ((congrArg Edge.edge hψg).symm.trans (e.map q).d₀.symm)))
      ((d.map q).d₂.trans (e.map q).d₂.symm)
  obtain ⟨k, -⟩ := Edge.exists_compStruct_of_exists_lift_horn_three_zero q
    (T.σ 2 (d.map q).simplex) d (.compId f') e
    (((δ_comp_σ_of_le_apply (i := 1) (j := 1) (by decide) _).trans
      (congrArg (T.σ 1) (d.map q).d₁)).trans (σ_naturality_apply q 1 f'.edge).symm)
    ((δ_comp_σ_self_apply (2 : Fin 3) _).trans he)
    (δ_comp_σ_succ_apply (2 : Fin 3) _)
    fun σ₀ hσ₀ hτ ↦ hf.exists_lift_horn_zero σ₀ hσ₀ _ hτ
  have := homMk_comp_homMk k
  rw [homMk_id, Category.comp_id] at this
  exact this.symm

end SSet
