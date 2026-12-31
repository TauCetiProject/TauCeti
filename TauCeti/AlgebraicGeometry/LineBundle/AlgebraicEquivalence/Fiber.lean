/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.AlgebraicEquivalence.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map

/-!
# Algebraically trivial line bundles on geometric fibres

The fibrewise subgroup lives in the Picard group of the total scheme and retains all classes
pulled back from the base. Pullback along a square preserves fibrewise algebraic triviality,
even when the square is not cartesian.

The fibre criterion follows Xinyi Yuan, proof of Proposition 2.6
(https://arxiv.org/abs/2108.05625v4).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Y T : Scheme.{u}}

/-- Actual line-bundle classes whose restrictions to all geometric fibres are algebraically
equivalent to the trivial class. -/
def fiberwiseAlgebraicallyTrivial (f : X ⟶ S) : Subgroup (LineBundleClass X) :=
  ⨅ (K : Type u) (F : Field K), letI := F
    ⨅ (_ : IsAlgClosed K) (ξ : Spec (.of K) ⟶ S),
      (algebraicallyTrivial (Limits.pullback.snd f ξ)).comap (pullbackHom (Limits.pullback.fst f ξ))

/-- Membership can be checked by restricting to each geometric fibre. -/
@[simp]
theorem mem_fiberwiseAlgebraicallyTrivial (f : X ⟶ S) (a : LineBundleClass X) :
    a ∈ fiberwiseAlgebraicallyTrivial f ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (ξ : Spec (.of K) ⟶ S),
        pullback (Limits.pullback.fst f ξ) a ∈ algebraicallyTrivial (Limits.pullback.snd f ξ) := by
  simp only [fiberwiseAlgebraicallyTrivial, Subgroup.mem_iInf, Subgroup.mem_comap,
    pullbackHom_apply]

/-- A pullback from the base is already trivial on each geometric fibre. -/
theorem pullback_mem_fiberwiseAlgebraicallyTrivial (f : X ⟶ S) (a : LineBundleClass S) :
    pullback f a ∈ fiberwiseAlgebraicallyTrivial f := by
  rw [mem_fiberwiseAlgebraicallyTrivial]
  intro K _ _ ξ
  rw [pullback_fst_pullback_eq_one f ξ a]
  exact Subgroup.one_mem _

/-- For the identity family, the whole Picard group belongs to the fibrewise subgroup. -/
@[simp]
theorem fiberwiseAlgebraicallyTrivial_id : fiberwiseAlgebraicallyTrivial (𝟙 S) = ⊤ := by
  apply top_unique
  intro a _
  simpa only [pullback_id] using pullback_mem_fiberwiseAlgebraicallyTrivial (𝟙 S) a

/-- Pulling back along a commutative square preserves algebraic triviality on geometric
fibres. The square may be a change of base or a map between two schemes over one base. -/
theorem pullback_mem_fiberwiseAlgebraicallyTrivial_of_mem (v : Y ⟶ X) (w : T ⟶ S)
    {f : X ⟶ S} {g : Y ⟶ T} (h : v ≫ f = g ≫ w) {a : LineBundleClass X}
    (ha : a ∈ fiberwiseAlgebraicallyTrivial f) :
    pullback v a ∈ fiberwiseAlgebraicallyTrivial g := by
  rw [mem_fiberwiseAlgebraicallyTrivial] at ha ⊢
  intro K _ _ ξ
  let e : Limits.pullback g ξ ⟶ Limits.pullback f (ξ ≫ w) :=
    Limits.pullback.map g ξ f (ξ ≫ w) v (𝟙 _) w h.symm (by simp)
  have hs : e ≫ Limits.pullback.snd f (ξ ≫ w) = Limits.pullback.snd g ξ := by simp [e]
  have he : e ≫ Limits.pullback.fst f (ξ ≫ w) = Limits.pullback.fst g ξ ≫ v := by simp [e]
  simpa only [pullback_comp, he] using
    e.pullback_mem_algebraicallyTrivial_of_mem (hs.trans (Category.comp_id _).symm)
      (ha K (ξ ≫ w))

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The fibrewise condition can be tested on the base change of `X` along the composite
geometric point, using the fibre map into the original family. -/
theorem mem_fiberwiseAlgebraicallyTrivial_baseChange_iff {T : Over S}
    (a : LineBundleClass (pullback T.hom f)) :
    a ∈ (pullback.fst T.hom f).fiberwiseAlgebraicallyTrivial ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T.left),
        LineBundleClass.pullback (fiberToBaseChange f t) a ∈
          (pullback.fst (t ≫ T.hom) f).algebraicallyTrivial := by
  rw [Scheme.Hom.mem_fiberwiseAlgebraicallyTrivial]
  refine forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun t ↦ ?_
  have H : IsPullback (fiberToBaseChange f t) (pullback.fst (t ≫ T.hom) f)
      (pullback.fst T.hom f) t :=
    IsPullback.pullback_map_fst (Category.comp_id (t ≫ T.hom)) (IsPullback.id_vert f)
  constructor
  · intro h
    have h' := H.isoPullback.hom.pullback_mem_algebraicallyTrivial_of_mem
      (H.isoPullback_hom_snd.trans (Category.comp_id _).symm) h
    rwa [LineBundleClass.pullback_comp, H.isoPullback_hom_fst] at h'
  · intro h
    have h' := H.isoPullback.inv.pullback_mem_algebraicallyTrivial_of_mem
      (H.isoPullback_inv_snd.trans (Category.comp_id _).symm) h
    rwa [LineBundleClass.pullback_comp, H.isoPullback_inv_fst] at h'

end TauCeti.AlgebraicGeometry
