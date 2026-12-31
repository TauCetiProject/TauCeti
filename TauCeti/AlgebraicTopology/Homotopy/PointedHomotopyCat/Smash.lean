/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.CWComplex
public import TauCeti.Topology.Category.BasedTopologicalSpace.Smash
import TauCeti.Topology.Category.CompactlyGenerated.CWComplex.KelleyProd

/-!
# Smash products of pointed CW complexes

The smash product `X ∧ Y` of two pointed CW complexes, formed in the compactly generated topology
(`TauCeti.BasedTopologicalSpace.smash`), is a pointed CW complex
(`TauCeti.BasedTopologicalSpace.isPointedCW_smash`). Neither complex has to be finite, locally
finite or countable. The smash product of maps preserves pointed homotopy in both variables
(`TauCeti.BasedTopologicalSpace.homotopicRel_smash_map`). External products of reduced cohomology
theories take their values on these complexes.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (smash
  products of CW complexes) and Appendix, Theorem A.6 (products of CW complexes in the compactly
  generated topology).
-/

public section

noncomputable section

universe u v

open CategoryTheory Set Topology Topology.RelCWComplex
open scoped unitInterval

namespace TauCeti.BasedTopologicalSpace

variable {X Y X' Y' : BasedTopologicalSpace.{u}}

/-! ### Homotopy invariance -/

private lemma apply_basepoint_of_homotopyRel {f f' : Hom X X'}
    (F : f.toContinuousMap.HomotopyRel f'.toContinuousMap {X.basepoint}) (t : I) :
    F (t, X.basepoint) = X'.basepoint :=
  (F.eq_fst t (mem_singleton _)).trans f.map_basepoint

/-- **The smash product of maps preserves pointed homotopy** in both variables. -/
theorem homotopicRel_smash_map {f f' : Hom X X'} {g g' : Hom Y Y'}
    (hf : homotopicRel f f') (hg : homotopicRel g g') :
    homotopicRel (smash.map f g) (smash.map f' g') := by
  obtain ⟨F⟩ := homotopicRel_iff.1 hf
  obtain ⟨G⟩ := homotopicRel_iff.1 hg
  -- The homotopy is `F t ∧ G t` at time `t`.
  let h (t : I) := smash.lift (X := X) (Y := Y) (Z := smash X' Y')
    (fun x y ↦ smash.mk (F (t, x)) (G (t, y)))
    (smash.continuous_mk
      (F.continuous.comp (continuous_const.prodMk KelleyProd.continuous_fst))
      (G.continuous.comp (continuous_const.prodMk KelleyProd.continuous_snd)))
    (fun _ ↦ by rw [apply_basepoint_of_homotopyRel, smash.mk_basepoint_left])
    (fun _ ↦ by rw [apply_basepoint_of_homotopyRel, smash.mk_basepoint_right])
  -- It is continuous since `k(I × k(X × Y)) → k(I × (X ∧ Y))` is a quotient map.
  have hc : Continuous fun p : I × (smash X Y).carrier ↦ h p.1 p.2 := by
    have h₁ : Continuous fun p : KelleyProd (ULift.{u} I) (smash X Y).carrier ↦
        h p.1.down p.2 := by
      refine smash.continuous_iff_comp_mk_right.2 ?_
      simp only [h, KelleyProd.mk_fst, KelleyProd.mk_snd, smash.lift_mk]
      have h₀ := continuous_uliftDown.comp (KelleyProd.continuous_fst (X := ULift.{u} I)
        (Y := KelleyProd X.carrier Y.carrier))
      exact smash.continuous_mk
        (F.continuous.comp (h₀.prodMk (KelleyProd.continuous_fst.comp KelleyProd.continuous_snd)))
        (G.continuous.comp (h₀.prodMk (KelleyProd.continuous_snd.comp KelleyProd.continuous_snd)))
    exact h₁.comp (KelleyProd.continuous_mk (continuous_uliftUp.comp continuous_fst)
      continuous_snd)
  refine homotopicRel_iff.2 ⟨⟨⟨⟨_, hc⟩, fun z ↦ ?_, fun z ↦ ?_⟩, ?_⟩⟩
  · induction z using smash.ind with | h x y
    refine (smash.lift_mk _ _ _ _ x y).trans (.trans ?_ (smash.map_mk f g x y).symm)
    rw [F.apply_zero, G.apply_zero, Hom.coe_toContinuousMap, Hom.coe_toContinuousMap]
  · induction z using smash.ind with | h x y
    refine (smash.lift_mk _ _ _ _ x y).trans (.trans ?_ (smash.map_mk f' g' x y).symm)
    rw [F.apply_one, G.apply_one, Hom.coe_toContinuousMap, Hom.coe_toContinuousMap]
  · rintro t _ rfl
    exact (h t).map_basepoint_apply.trans (smash.map f g).map_basepoint_apply.symm

/-! ### The CW structure -/

/-- A pointed CW complex is compactly generated, for test spaces in every universe. -/
lemma isPointedCW.uCompactlyGeneratedSpace (hX : isPointedCW X) :
    UCompactlyGeneratedSpace.{v} X.carrier := by
  obtain ⟨_, _, -⟩ := (isPointedCW_iff X).1 hX
  infer_instance

private lemma exists_subcomplex_univ {K : Type u} [TopologicalSpace K] {C : Set K}
    (hC : C = univ) [CWComplex C] (A : CWComplex.Subcomplex C) :
    ∃ (_ : CWComplex (univ : Set K)) (B : CWComplex.Subcomplex (univ : Set K)),
      (B : Set K) = A := by
  subst hC
  exact ⟨‹_›, A, rfl⟩

/-- **The smash product of pointed CW complexes is a pointed CW complex**, for the compactly
generated topology and with no finiteness hypothesis. -/
theorem isPointedCW_smash (hX : isPointedCW X) (hY : isPointedCW Y) :
    isPointedCW (smash X Y) := by
  obtain ⟨_, _, hx⟩ := (isPointedCW_iff X).1 hX
  obtain ⟨_, _, hy⟩ := (isPointedCW_iff Y).1 hY
  have : T2Space (kelleyProd X Y).carrier :=
    TopologicalSpace.t2Space_compactlyGenerated.{u} (X.carrier × Y.carrier)
  -- The wedge is the subcomplex `{x₀} × Y ∪ X × {y₀}` of the product CW complex on `k(X × Y)`.
  let C : Set (kelleyProd X Y).carrier :=
    TauCeti.kelleyProd.{u} (univ : Set X.carrier) (univ : Set Y.carrier)
  let _ : CWComplex C := cwComplexKelleyProd.{u}
  let B : CWComplex.Subcomplex C := (singletonSubcomplex hx).kelleyProd.{u} ⊤ ⊔
    Subcomplex.kelleyProd.{u} ⊤ (singletonSubcomplex hy)
  obtain ⟨_, A, hA⟩ := exists_subcomplex_univ
    (eq_univ_of_forall fun _ ↦ mem_kelleyProd.2 ⟨mem_univ _, mem_univ _⟩ : C = univ) B
  have h : SetLike.coe A = wedgeLocus X Y := by
    refine hA.trans (Set.ext fun p ↦ ?_)
    refine (iff_of_eq (congrArg (p ∈ ·) (Subcomplex.coe_sup (C := TauCeti.kelleyProd.{u}
      (univ : Set X.carrier) (univ : Set Y.carrier)) (D := ∅) _ _))).trans ?_
    refine (or_congr (Subcomplex.mem_kelleyProd _ _) (Subcomplex.mem_kelleyProd _ _)).trans ?_
    simp only [← SetLike.mem_coe, coe_singletonSubcomplex, mem_singleton_iff, Subcomplex.coe_top,
      mem_univ, and_true, true_and, mem_wedgeLocus]
  have h' := isPointedCW_pairQuotient (kelleyProd X Y) A
  rwa [h] at h'

end TauCeti.BasedTopologicalSpace
