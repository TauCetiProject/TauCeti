/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.AlgebraicTopology.SimplicialObject.MatchingLifts
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# The simplicial space of diagrams in a quasicategory

The space of diagrams of shape `Δ[n]` in `Q` is the core of the functor quasicategory
`Fun(Δ[n], Q)`. Restriction to the boundary of a simplex is a Kan fibration on cores.
We identify its target with compatible families of faces to obtain
`SSet.diagramCore.hasMatchingLifts`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Proposition 2.14.
-/

public section

open CategoryTheory Opposite Simplicial MonoidalClosed

universe u

namespace SSet

/-- The simplicial space whose `n`-th space is the core of `Fun(Δ[n], Q)`. -/
@[expose]
def diagramCore (Q : SSet.{u}) : SimplicialObject SSet.{u} :=
  stdSimplex.op ⋙ (internalHom (C := SSet.{u})).flip.obj Q ⋙ SSet.coreFunctor

namespace diagramCore

variable {Q X Y : SSet.{u}} {n : ℕ}

lemma obj (Q : SSet.{u}) (m : SimplexCategoryᵒᵖ) :
    (diagramCore Q).obj m = ((ihom (stdSimplex.obj m.unop)).obj Q).core := rfl

lemma map (Q : SSet.{u}) {m k : SimplexCategoryᵒᵖ} (f : m ⟶ k) :
    (diagramCore Q).map f = core.map ((pre (stdSimplex.map f.unop)).app Q) := rfl

lemma δ (Q : SSet.{u}) (j : Fin (n + 2)) :
    (diagramCore Q).δ j = core.map ((pre (stdSimplex.δ j)).app Q) := rfl

private lemma comp_ihomSwapEquiv_core_ι {K L : SSet.{u}} (f : L ⟶ K)
    (v : X ⟶ ((ihom K).obj Q).core) :
    f ≫ ihomSwapEquiv K X Q (v ≫ ((ihom K).obj Q).core.ι) =
      ihomSwapEquiv L X Q ((v ≫ core.map ((pre f).app Q)) ≫ ((ihom L).obj Q).core.ι) := by
  rw [← ihomSwapEquiv_comp_pre_app, Category.assoc, Category.assoc, core.map_ι]

/-- A family of diagrams on the boundary is determined by its restrictions to the faces. -/
private lemma boundary_ext {v w : X ⟶ ((ihom (∂Δ[n + 1] : SSet)).obj Q).core}
    (h : ∀ j : Fin (n + 2), v ≫ core.map ((pre (boundary.ι j)).app Q) =
      w ≫ core.map ((pre (boundary.ι j)).app Q)) : v = w := by
  rw [← cancel_mono ((ihom (∂Δ[n + 1] : SSet)).obj Q).core.ι]
  apply (ihomSwapEquiv _ _ Q).injective
  apply boundary.hom_ext
  intro j
  rw [comp_ihomSwapEquiv_core_ι, comp_ihomSwapEquiv_core_ι, h]

private lemma restriction_comp_face (Q : SSet.{u}) (j : Fin (n + 2)) :
    core.map ((pre ∂Δ[n + 1].ι).app Q) ≫ core.map ((pre (boundary.ι j)).app Q) =
      core.map ((pre (stdSimplex.δ j)).app Q) := by
  rw [← core.map_comp, ← NatTrans.comp_app, ← pre_map, boundary.ι_ι]

instance kanComplex (Q : SSet.{u}) [Q.Quasicategory] (m : SimplexCategoryᵒᵖ) :
    KanComplex ((diagramCore Q).obj m) := by
  rw [obj]
  infer_instance

/-- Glue compatible faces by adjunction. Each vertex lies in a face, so equivalences are
detected by the restrictions to the faces. -/
private lemma exists_boundary_of_isCompatible [Q.Quasicategory]
    (b : Fin (n + 2) → (Y ⟶ ((ihom Δ[n]).obj Q).core))
    (hb : boundary.IsCompatible (fun j ↦
      ihomSwapEquiv Δ[n] Y Q (b j ≫ ((ihom Δ[n]).obj Q).core.ι))) :
    ∃ v : Y ⟶ ((ihom (∂Δ[n + 1] : SSet)).obj Q).core,
      ∀ j : Fin (n + 2), v ≫ core.map ((pre (boundary.ι j)).app Q) = b j := by
  obtain ⟨φ, hφ⟩ := hb.exists_desc
  obtain ⟨ψ, rfl⟩ := (ihomSwapEquiv _ _ _).surjective φ
  have hψ (j : Fin (n + 2)) :
      ψ ≫ (pre (boundary.ι j)).app Q = b j ≫ ((ihom Δ[n]).obj Q).core.ι := by
    apply (ihomSwapEquiv _ _ Q).injective
    rw [ihomSwapEquiv_comp_pre_app]
    exact hφ j
  have hr : Subcomplex.range ψ ≤ ((ihom (∂Δ[n + 1] : SSet)).obj Q).core := by
    rw [range_le_core_iff]
    intro y
    apply Edge.isEquivalence_of_forall_exists_map_pre
    intro x
    obtain ⟨j, z, hz⟩ := exists_map_stdSimplex_boundary_ι_eq ((evaluation _ _).obj (op ⦋0⦌)) x
    refine ⟨_, boundary.ι j, z, hz, (Edge.edge_mem_core_iff _).mp ?_⟩
    rw [Edge.map_edge, Edge.mk'_edge, ← NatTrans.comp_app_apply, hψ]
    exact ((b j).app _ y).property
  refine ⟨Subcomplex.lift ψ hr, fun j ↦ ?_⟩
  rw [← cancel_mono ((ihom Δ[n]).obj Q).core.ι, Category.assoc,
    core.map_ι, Subcomplex.lift_ι_assoc, hψ]

/-- Restriction to a prescribed boundary is equivalent to agreement on every face. -/
lemma restriction_eq_iff {u : X ⟶ ((ihom Δ[n + 1]).obj Q).core}
    {v : X ⟶ ((ihom (∂Δ[n + 1] : SSet)).obj Q).core} :
    u ≫ core.map ((pre ∂Δ[n + 1].ι).app Q) = v ↔ ∀ j : Fin (n + 2),
      u ≫ core.map ((pre (stdSimplex.δ j)).app Q) = v ≫ core.map ((pre (boundary.ι j)).app Q) := by
  constructor
  · rintro rfl j
    rw [Category.assoc, restriction_comp_face]
  · intro h
    apply boundary_ext
    intro j
    rw [Category.assoc, restriction_comp_face, h]

/-- Compatible face diagrams glue to a boundary diagram. If the faces agree with a given
simplex after precomposition with `i`, the glued diagram agrees with its boundary. -/
lemma exists_boundary [Q.Quasicategory] (i : X ⟶ Y) (u : X ⟶ (diagramCore Q) _⦋n + 1⦌)
    (b : Fin (n + 2) → (Y ⟶ (diagramCore Q) _⦋n⦌))
    (h : ∀ k : ℕ, k ≤ n → ∀ (s t : ⦋k⦌ ⟶ ⦋n⦌) (j l : Fin (n + 2)),
      s ≫ SimplexCategory.δ j = t ≫ SimplexCategory.δ l →
      b j ≫ (diagramCore Q).map s.op = b l ≫ (diagramCore Q).map t.op)
    (e : ∀ j, i ≫ b j = u ≫ (diagramCore Q).δ j) :
    ∃ v : Y ⟶ ((ihom (∂Δ[n + 1] : SSet)).obj Q).core,
      u ≫ core.map ((pre ∂Δ[n + 1].ι).app Q) = i ≫ v ∧
      ∀ j : Fin (n + 2), v ≫ core.map ((pre (boundary.ι j)).app Q) = b j := by
  change Fin (n + 2) → (Y ⟶ ((ihom Δ[n]).obj Q).core) at b
  change X ⟶ ((ihom Δ[n + 1]).obj Q).core at u
  have hb : boundary.IsCompatible (fun j ↦
      ihomSwapEquiv Δ[n] Y Q (b j ≫ ((ihom Δ[n]).obj Q).core.ι)) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [boundary.isCompatible_iff]
      intro j k hjk
      obtain ⟨j, rfl⟩ := j.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
      have hh := h n (Nat.le_succ _) _ _ _ _ (SimplexCategory.δ_comp_δ' hjk).symm
      change b j.castSucc ≫ core.map ((pre (stdSimplex.δ (k.pred _))).app Q) =
        b k ≫ core.map ((pre (stdSimplex.δ j)).app Q) at hh
      rw [Fin.castPred_castSucc, comp_ihomSwapEquiv_core_ι, comp_ihomSwapEquiv_core_ι, hh]
  obtain ⟨v, hv⟩ := exists_boundary_of_isCompatible b hb
  refine ⟨v, restriction_eq_iff.mpr ?_, hv⟩
  intro j
  rw [Category.assoc, hv]
  exact (e j).symm

open modelCategoryQuillen

/-- The simplicial space of diagrams in a quasicategory has matching lifts. -/
theorem hasMatchingLifts (Q : SSet.{u}) [Q.Quasicategory] :
    (diagramCore Q).HasMatchingLifts where
  kan := inferInstance
  lift {X Y} i _ _ n u b h e := by
    obtain ⟨v, huv, hv⟩ := exists_boundary i u b h e
    change X ⟶ ((ihom Δ[n + 1]).obj Q).core at u
    have sq : CommSq u i (core.map ((pre ∂Δ[n + 1].ι).app Q)) v := ⟨huv⟩
    have := SimplicialObject.hasLiftingProperty_of_weakHomotopyEquivalence i
      (core.map ((pre ∂Δ[n + 1].ι).app Q))
    refine ⟨sq.lift, sq.fac_left, fun j ↦ ?_⟩
    exact (restriction_eq_iff.mp sq.fac_right j).trans (hv j)

end diagramCore

end SSet
