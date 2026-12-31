/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.Anodyne
public import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Generators for monomorphisms of marked simplicial sets

The cofibrations in the Cartesian and coCartesian marked models are the underlying
monomorphisms. Here we construct their weak factorization system before choosing a
class of weak equivalences.

* `markedCofibrationGenerators` consists of minimally marked boundary inclusions and
  the map marking the edge of `Δ[1]`.
* `rlp_markedCofibrationGenerators_iff` identifies the right class as the underlying
  trivial fibrations that reflect marked edges. In particular any underlying lift
  against a monomorphism automatically preserves markings.
* `markedFactorization` lifts a simplicial functorial factorization by pulling back
  markings along the second map. This gives a functorial weak factorization system.
* `markedAnodyneExtensions_le_monomorphisms` shows all marked anodyne maps are
  cofibrations.

## References

* J. Lurie, *Higher Topos Theory*, §3.1.3.

-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u

namespace TauCeti.MarkedSSet

variable {X Y : MarkedSSet.{u}}

/-- The generating cofibrations of marked simplicial sets are flat boundary
inclusions together with the morphism marking the nondegenerate edge of `Δ[1]`. -/
inductive markedCofibrationGenerators : MorphismProperty MarkedSSet.{u} where
  | boundary (n : ℕ) : markedCofibrationGenerators (flat.map ∂Δ[n].ι)
  | marking : markedCofibrationGenerators (flatToSharp.app Δ[1])

/-- The generating cofibrations form a small family indexed by `Option ℕ`. -/
instance : MorphismProperty.IsSmall.{u} markedCofibrationGenerators.{u} := by
  let G : Option ℕ → Arrow MarkedSSet.{u}
    | none => Arrow.mk (flatToSharp.app Δ[1])
    | some n => Arrow.mk (flat.map ∂Δ[n].ι)
  have h : markedCofibrationGenerators = ofHoms (fun n ↦ (G n).hom) := by
    apply le_antisymm
    · intro _ _ i hi
      cases hi with
      | boundary n => exact ⟨some n⟩
      | marking => exact ⟨none⟩
    · rintro _ _ _ ⟨_ | n⟩
      · exact .marking
      · exact .boundary n
  rw [h]
  exact isSmall_ofHoms _

/-- A marked map is monic exactly when its underlying simplicial map is monic. -/
lemma monomorphisms_iff_hom (i : X ⟶ Y) :
    monomorphisms _ i ↔ monomorphisms SSet i.hom := by
  exact (forget.mono_map_iff_mono i).symm

/-- The generating cofibrations are monomorphisms. -/
lemma markedCofibrationGenerators_le_monomorphisms :
    markedCofibrationGenerators.{u} ≤ monomorphisms _ := by
  intro _ _ i hi
  rw [monomorphisms_iff_hom]
  cases hi with
  | boundary n => rw [flat_map_hom]; exact inferInstanceAs (Mono ∂Δ[n].ι)
  | marking => rw [flatToSharp_app_hom]; exact inferInstanceAs (Mono (𝟙 Δ[1]))

/-- Lifting against `Δ[1]♭ ⟶ Δ[1]♯` is equivalent to reflecting marked edges. -/
theorem hasLiftingProperty_marking_iff (p : X ⟶ Y) :
    HasLiftingProperty (flatToSharp.app Δ[1]) p ↔
      ∀ e : X.toSSet _⦋1⦌, p.hom.app _ e ∈ Y.marked → e ∈ X.marked := by
  refine (hasLiftingProperty_iff_of_hom_eq_id _ (flatToSharp_app_hom _) p).trans ?_
  refine ⟨fun H e he ↦ ?_, fun H a ha z ↦ H _ (ha z)⟩
  let a := fromFlat (Y := X) (SSet.yonedaEquiv.symm e)
  -- Identify the domain of the underlying map out of the flat simplex with Δ[1].
  have ha_app (z : Δ[1] _⦋1⦌) : a.hom.app _ z = (SSet.yonedaEquiv.symm e).app _ z :=
    congrArg (fun f ↦ f.app _ z) (fromFlat_hom (Y := X) (SSet.yonedaEquiv.symm e))
  have ha (z : Δ[1] _⦋1⦌) : p.hom.app _ (a.hom.app _ z) ∈ Y.marked := by
    rw [ha_app, ← NatTrans.comp_app_apply, SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_app]
    obtain ⟨k, hk⟩ | hk := SimplexCategory.eq_of_one_to_one (SSet.stdSimplex.objEquiv z)
    · have hconst : ⦋1⦌.const ⦋1⦌ k = SimplexCategory.σ 0 ≫ ⦋0⦌.const ⦋1⦌ k := by
        ext i
        rfl
      rw [hk, hconst, op_comp, Functor.map_comp]
      exact Y.σ_mem_marked _
    · rw [hk, op_id, CategoryTheory.Functor.map_id]
      exact he
  have h := ha_app (SSet.yonedaEquiv (𝟙 Δ[1]))
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply] at h
  exact h ▸ H a ha (SSet.yonedaEquiv (𝟙 Δ[1]))

/-- The generating right lifting conditions detect the underlying trivial fibrations
whose markings are pulled back from the target. -/
theorem rlp_markedCofibrationGenerators_iff (p : X ⟶ Y) :
    markedCofibrationGenerators.rlp p ↔ (monomorphisms SSet.{u}).rlp p.hom ∧
      ∀ e : X.toSSet _⦋1⦌, p.hom.app _ e ∈ Y.marked → e ∈ X.marked := by
  rw [SSet.rlp_monomorphisms, ← hasLiftingProperty_marking_iff]
  constructor
  · intro hp
    refine ⟨?_, hp _ .marking⟩
    rintro _ _ _ ⟨n⟩
    exact (flatForgetAdj.hasLiftingProperty_iff _ _).1 (hp _ (.boundary n))
  · rintro ⟨hp, hm⟩ _ _ i hi
    cases hi with
    | boundary n =>
      exact (flatForgetAdj.hasLiftingProperty_iff _ _).2
        (hp _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n))
    | marking => exact hm

/-- The generators and all monomorphisms have the same right lifting class. -/
theorem rlp_monomorphisms :
    (monomorphisms MarkedSSet.{u}).rlp = markedCofibrationGenerators.rlp := by
  refine le_antisymm (antitone_rlp markedCofibrationGenerators_le_monomorphisms) ?_
  intro _ _ p hp _ _ i hi
  obtain ⟨hf, hm⟩ := (rlp_markedCofibrationGenerators_iff p).1 hp
  have : HasLiftingProperty i.hom p.hom := hf _ ((forget.mono_map_iff_mono i).2 hi)
  refine ⟨fun {a b} sq ↦ ?_⟩
  have s : CommSq a.hom i.hom p.hom b.hom := ⟨congrArg Hom.hom sq.w⟩
  refine ⟨⟨⟨⟨s.lift, ?_⟩, hom_ext s.fac_left, hom_ext s.fac_right⟩⟩⟩
  intro e he
  apply hm
  rw [← NatTrans.comp_app_apply, s.fac_right]
  exact map_mem_marked b he

/-- The left lifting class determined by the marked generators is precisely the
monomorphisms. -/
theorem llp_rlp_markedCofibrationGenerators :
    markedCofibrationGenerators.{u}.rlp.llp = monomorphisms _ := by
  refine le_antisymm ?_ (by rw [← rlp_monomorphisms]; exact le_llp_rlp _)
  intro _ _ i hi
  rw [monomorphisms_iff_hom, ← SSet.modelCategoryQuillen.llp_rlp_I,
    ← SSet.rlp_monomorphisms]
  intro A B p hp
  refine (forgetSharpAdj.hasLiftingProperty_iff i p).2 (hi _ ?_)
  rw [rlp_markedCofibrationGenerators_iff]
  exact ⟨by rw [sharp_map_hom]; exact hp, fun _ _ ↦ mem_sharp_marked _⟩

/-- Lift the simplicial factorization functorially by marking exactly the inverse
image of the markings of the target on its middle object. -/
-- The types of the projection lemmas below require the middle object's underlying
-- simplicial set to agree definitionally with that of the given factorization.
@[expose]
def markedFactorization
    (d : FunctorialFactorizationData (monomorphisms SSet.{u}) SSet.modelCategoryQuillen.I.rlp) :
    FunctorialFactorizationData (monomorphisms MarkedSSet.{u}) markedCofibrationGenerators.rlp where
  Z :=
    { obj f :=
        { toSSet := d.Z.obj (forget.mapArrow.obj f)
          marked := (d.p.app (forget.mapArrow.obj f)).app _ ⁻¹' f.right.marked
          σ_mem_marked x := map_σ_mem_marked (d.p.app (forget.mapArrow.obj f)) x }
      map {f g} u :=
        ⟨d.Z.map (forget.mapArrow.map u), by
          intro e he
          -- Unpack the preimage marking on the middle object, whose target is
          -- written as `Arrow.rightFunc.obj (forget.mapArrow.obj g)` in `d.p`.
          change (d.p.app (forget.mapArrow.obj g)).app _
            ((d.Z.map (forget.mapArrow.map u)).app _ e) ∈ g.right.marked
          rw [← NatTrans.comp_app_apply, d.p.naturality, NatTrans.comp_app_apply]
          exact map_mem_marked u.right he⟩
      map_id f := hom_ext ((forget.mapArrow ⋙ d.Z).map_id f)
      map_comp u v := hom_ext ((forget.mapArrow ⋙ d.Z).map_comp u v) }
  i :=
    { app f := ⟨d.i.app (forget.mapArrow.obj f), by
        intro e he
        -- Specialize the factorization to the underlying arrow before pulling
        -- the target marking back along the second factor.
        have fac : d.i.app (forget.mapArrow.obj f) ≫ d.p.app (forget.mapArrow.obj f) =
            f.hom.hom := d.fac_app (f := forget.mapArrow.obj f)
        have h := map_mem_marked f.hom he
        rw [← fac] at h
        exact h⟩
      naturality f g u := hom_ext (d.i.naturality (forget.mapArrow.map u)) }
  p :=
    { app f := ⟨d.p.app (forget.mapArrow.obj f), fun _ he ↦ he⟩
      naturality f g u := hom_ext (d.p.naturality (forget.mapArrow.map u)) }
  fac := NatTrans.ext (funext fun f ↦ hom_ext (d.fac_app (f := forget.mapArrow.obj f)))
  hi f := (forget.mono_map_iff_mono _).1 (d.hi (forget.mapArrow.obj f))
  hp f := by
    refine (rlp_markedCofibrationGenerators_iff _).2 ⟨?_, fun _ he ↦ he⟩
    rw [SSet.rlp_monomorphisms]
    exact d.hp (forget.mapArrow.obj f)

section

variable (d : FunctorialFactorizationData (monomorphisms SSet.{u}) SSet.modelCategoryQuillen.I.rlp)
  (f : Arrow MarkedSSet.{u})

@[simp]
lemma markedFactorization_Z_obj_toSSet :
    ((markedFactorization d).Z.obj f).toSSet = d.Z.obj (forget.mapArrow.obj f) :=
  (rfl)

@[simp]
lemma mem_markedFactorization_Z_obj_marked_iff (e : d.Z.obj (forget.mapArrow.obj f) _⦋1⦌) :
    e ∈ ((markedFactorization d).Z.obj f).marked ↔
      (d.p.app (forget.mapArrow.obj f)).app _ e ∈ f.right.marked :=
  Iff.rfl

@[simp]
lemma markedFactorization_Z_map_hom {f g : Arrow MarkedSSet.{u}} (u : f ⟶ g) :
    ((markedFactorization d).Z.map u).hom = d.Z.map (forget.mapArrow.map u) :=
  (rfl)

@[simp]
lemma markedFactorization_i_app_hom :
    ((markedFactorization d).i.app f).hom = d.i.app (forget.mapArrow.obj f) :=
  (rfl)

@[simp]
lemma markedFactorization_p_app_hom :
    ((markedFactorization d).p.app f).hom = d.p.app (forget.mapArrow.obj f) :=
  (rfl)

end

/-- Every marked map factors functorially into a monomorphism followed by a map
lifting against the flat boundaries and the marking map. -/
instance hasFunctorialFactorization_monomorphisms :
    HasFunctorialFactorization (monomorphisms MarkedSSet.{u}) markedCofibrationGenerators.rlp :=
  ⟨⟨markedFactorization (functorialFactorizationData _ _)⟩⟩

/-- The weak factorization system generated by the marked cofibrations. -/
instance isWeakFactorizationSystem_monomorphisms :
    IsWeakFactorizationSystem (monomorphisms MarkedSSet.{u}) markedCofibrationGenerators.rlp where
  rlp := rlp_monomorphisms
  llp := llp_rlp_markedCofibrationGenerators

/-- Every marked anodyne extension is a monomorphism. -/
theorem markedAnodyneExtensions_le_monomorphisms :
    markedAnodyneExtensions.{u} ≤ monomorphisms _ := by
  rw [markedAnodyneExtensions_eq_llp_rlp, ← llp_rlp_markedCofibrationGenerators,
    llp_rlp_le_llp_iff, llp_rlp_markedCofibrationGenerators]
  intro _ _ i hi
  rw [monomorphisms_iff_hom]
  cases hi with
  | innerHorn i h₀ hn => rw [flat_map_hom]; exact inferInstanceAs (Mono Λ[_, i].ι)
  | lastEdgeHorn n =>
    rw [lastEdgeHornι_hom]
    exact inferInstanceAs (Mono Λ[n + 1, Fin.last (n + 1)].ι)
  | spine => rw [spineMarkedToSharp_hom]; exact inferInstanceAs (Mono (𝟙 Δ[2]))
  | kanComplex K => rw [flatToSharp_app_hom]; exact inferInstanceAs (Mono (𝟙 K))

end TauCeti.MarkedSSet
