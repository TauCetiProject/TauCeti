/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Subscheme
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.IdealSheaf.FaithfullyFlat
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Frame
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.RingTheory.IntegralOrder.Conductor
import TauCeti.Topology.Sets.OpenCover

/-!
# Descent of the conductor of a double cover

Let `g : X' ⟶ X` be a finite scheme-theoretically dominant map between two finite flat
double covers of `Y`. The conductor on `X'` is the inverse image of a unique effective
Cartier divisor on `Y`. This is the descent used to define the conductrix when `g` is
the normalization of the canonical cover of an Enriques surface.

The ideal on `Y` is the contraction of the source conductor. The pullback equality
only needs the double cover hypothesis on `X'`. The second rank hypothesis and
schematic dominance ensure that the contracted ideal has regular local equations.

## References

* T. Ekedahl and N. I. Shepherd-Barron, *On exceptional Enriques surfaces*, Lemma 2.3.
-/

public section

open CategoryTheory
open TauCeti.AlgebraicGeometry (exists_isAffineOpen_free_finrank_preimage)

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X' X Y : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y)

private lemma exists_algHom_ideal_comap_conductor [IsFinite g] [IsAffineHom f] (U : Y.affineOpens) :
    let := (f.app U).hom.toAlgebra
    let := ((g ≫ f).app U).hom.toAlgebra
    ∃ φ : Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y, U)] Γ(X', (g ≫ f) ⁻¹ᵁ U),
      ⇑φ = (g.app (f ⁻¹ᵁ U)).hom ∧
      (g.conductor.comap g).ideal ⟨_, U.property.preimage (g ≫ f)⟩ =
        φ.range.toSubring.conductor := by
  intro _ _
  -- Preimages and section maps of a composite are definitionally the iterated ones.
  exact ⟨{ (g.app (f ⁻¹ᵁ U)).hom with commutes' := fun _ ↦ rfl }, rfl,
    g.ideal_comap_conductor ⟨_, U.property.preimage f⟩⟩

/-- If the source of a morphism is a finite flat double cover of the base
and its target is affine over the base, the source conductor is pulled back from
its contraction to the base. -/
theorem comap_map_comap_conductor_of_finrank_eq_two [IsAffineHom f] [IsFinite (g ≫ f)]
    [Flat (g ≫ f)] (h : ∀ y, (g ≫ f).finrank y = 2) :
    let := IsFinite.of_comp g f
    ((g.conductor.comap g).map (g ≫ f)).comap (g ≫ f) = g.conductor.comap g := by
  intro _
  have := (g ≫ f).locallyOfFinitePresentation_of_finrank_eq h
  choose U hyU _ hb using fun y ↦ exists_isAffineOpen_free_finrank_preimage
    (fun _ : Unit ↦ Over.mk (g ≫ f)) (by
      simp only [Over.mk_left, Over.mk_hom, forall_const]
      exact ⟨inferInstance, inferInstance, inferInstance⟩)
    (W := ⊤) (y := y) trivial
  let V (y : Y) : X'.affineOpens := ⟨_, (U y).property.preimage (g ≫ f)⟩
  refine IdealSheafData.ext_of_iSup_eq_top V ?_ fun y ↦ ?_
  · exact (TopologicalSpace.Opens.iSup_eq_top_iff_forall_exists_mem _).mpr
      fun x ↦ ⟨(g ≫ f) x, hyU _⟩
  · let := (f.app (U y)).hom.toAlgebra
    let := ((g ≫ f).app (U y)).hom.toAlgebra
    obtain ⟨φ, -, hc⟩ := g.exists_algHom_ideal_comap_conductor f (U y)
    rw [IdealSheafData.ideal_comap_of_le _ (g ≫ f) (U y) (V y) le_rfl, appLE_eq_app,
      IdealSheafData.ideal_map_of_isAffineHom, hc]
    have hb' := hb y ()
    simp only [Over.mk_left, Over.mk_hom] at hb'
    obtain ⟨hfree, hrank⟩ := hb'
    exact φ.range.map_comap_conductor_of_finrank_eq_two (hrank.trans (h y))

variable [IsFinite g] [IsFinite f] [Flat f] [Flat (g ≫ f)] [IsSchemeTheoreticallyDominant g]

/-- For a schematically dominant map between finite flat double covers, the
contraction to the base of the source conductor defines an effective Cartier divisor. -/
theorem isEffectiveCartier_map_comap_conductor_of_finrank_eq_two (hf : ∀ y, f.finrank y = 2)
    (h : ∀ y, (g ≫ f).finrank y = 2) :
    ((g.conductor.comap g).map (g ≫ f)).IsEffectiveCartier := by
  have := f.locallyOfFinitePresentation_of_finrank_eq hf
  have := (g ≫ f).locallyOfFinitePresentation_of_finrank_eq h
  -- Both covers need bases over the same affine neighbourhood.
  let F : Bool → Over Y
    | true => Over.mk f
    | false => Over.mk (g ≫ f)
  have hF : ∀ i, IsFinite (F i).hom ∧ Flat (F i).hom ∧ LocallyOfFinitePresentation (F i).hom := by
    intro i
    cases i <;> dsimp [F] <;> exact ⟨inferInstance, inferInstance, inferInstance⟩
  rw [IdealSheafData.isEffectiveCartier_iff]
  intro y
  obtain ⟨U, hyU, -, hb⟩ :=
    exists_isAffineOpen_free_finrank_preimage F hF (W := ⊤) (y := y) trivial
  refine ⟨U, hyU, ?_⟩
  let := (f.app U).hom.toAlgebra
  let := ((g ≫ f).app U).hom.toAlgebra
  obtain ⟨φ, hφ, hc⟩ := g.exists_algHom_ideal_comap_conductor f U
  rw [IdealSheafData.ideal_map_of_isAffineHom, hc]
  have hb₁ := hb true
  have hb₂ := hb false
  simp only [F, Over.mk_left, Over.mk_hom] at hb₁ hb₂
  obtain ⟨hf₁, hf₂⟩ := hb₁
  obtain ⟨hg₁, hg₂⟩ := hb₂
  exact φ.exists_isSMulRegular_comap_conductor_range_eq_span
    (by rw [hφ]; exact g.app_injective _)
    (hf₂.trans (hf y)) (hg₂.trans (h y))

/-- **Conductor descent for double covers.** There is a unique effective Cartier
divisor on the base whose inverse image is the conductor on the source. -/
theorem existsUnique_isEffectiveCartier_comap_eq_comap_conductor_of_finrank_eq_two
    (hf : ∀ y, f.finrank y = 2) (h : ∀ y, (g ≫ f).finrank y = 2) :
    ∃! I : Y.IdealSheafData, I.IsEffectiveCartier ∧ I.comap (g ≫ f) = g.conductor.comap g := by
  have he := g.comap_map_comap_conductor_of_finrank_eq_two f h
  refine ⟨_, ⟨g.isEffectiveCartier_map_comap_conductor_of_finrank_eq_two f hf h, he⟩, ?_⟩
  have : Surjective (g ≫ f) := (g ≫ f).one_le_finrank_iff_surjective.mp fun y ↦ by
    rw [h]
    exact one_le_two
  exact fun _ hI ↦ (IdealSheafData.comap_inj_of_flat_of_surjective (g ≫ f)).mp
    (hI.2.trans he.symm)

end AlgebraicGeometry.Scheme.Hom
