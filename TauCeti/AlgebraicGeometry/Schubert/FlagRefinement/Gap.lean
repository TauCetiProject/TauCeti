/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.Blocks
public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.Family
public import TauCeti.Order.Shuffle
import TauCeti.Logic.Equiv.Pi

/-!
# Filling a gap in an affine flag

Let `F` be a family of flags over an `R`-algebra `A`. A `Gap` specifies which steps to
retain and which to insert, and two kernels `U ≤ V` bounding the inserted steps over
every test algebra. If `V` has corank `d`, a kernel of corank `r i` in `V / U` corresponds
to an inserted kernel of corank `r i + d` in the ambient module.

`Gap.fillEquiv` interleaves these intermediate kernels with the retained steps.
`Gap.equiv` thus classifies refinements by flags in the interval quotient, naturally
in the test algebra. The resulting `Gap.familyEquiv` exhibits the flag scheme of
the interval quotient as the pullback of the forgetful morphism along the point
classifying `F`. These statements allow empty lists and repeated quotient ranks.

Compare Qingyuan Jiang,
*Derived Grassmannians and derived Schur functors*, Corollary 4.34(3)
(arXiv:2212.10488v3), in the classical case. Our kernels grow along the list,
reversing Jiang's order of quotient ranks.
-/

public section

open CategoryTheory AlgebraicGeometry Module.Grassmannian
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.FlagRefinement

noncomputable section

universe u v w

variable {n m k a d : ℕ} {q : Fin n → ℕ} {e : Fin m → Fin n}

section Points

variable {R : Type v} {A : Type u} {M : Type w} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- `Gap F t U V r` specifies how to refine the flag `F` by inserting steps between
the nested kernels `U ≤ V`. The retained positions `e` and inserted positions `t`
form a shuffle of `Fin n`. The quotient rank at `t i` is `r i + d`, where `d` is the corank of `V`.

After every change of test algebra, the inequalities against the retained kernels are
precisely the bounds `U ≤ W ≤ V` on each inserted kernel `W`. The zero and ambient
submodules may serve as bounds at the ends of a flag. -/
structure Gap (F : GrassmannianFlag A (A ⊗[R] M) (q ∘ e)) (t : Fin k → Fin n)
    (U : G(a + d, A ⊗[R] M; A)) (V : G(d, A ⊗[R] M; A)) (r : Fin k → ℕ) : Prop
    extends IsShuffle e t where
  /-- The ambient quotient ranks include the corank of `V`. -/
  rank_eq : q ∘ t = fun i ↦ r i + d
  /-- The two bounding kernels are nested. -/
  le : U.toSubmodule ≤ V.toSubmodule
  /-- Containing `U` is equivalent to containing every earlier retained kernel. -/
  lower : ∀ (B : Type u) [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (i : Fin k) (W : Submodule B (B ⊗[R] M)),
    (map f U).toSubmodule ≤ W ↔ ∀ j, e j < t i → (map f (F.val j)).toSubmodule ≤ W
  /-- Lying in `V` is equivalent to lying in every later retained kernel. -/
  upper : ∀ (B : Type u) [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (i : Fin k) (W : Submodule B (B ⊗[R] M)),
    W ≤ (map f V).toSubmodule ↔ ∀ j, t i < e j → W ≤ (map f (F.val j)).toSubmodule

namespace Gap

variable {F : GrassmannianFlag A (A ⊗[R] M) (q ∘ e)} {t : Fin k → Fin n}
  {U : G(a + d, A ⊗[R] M; A)} {V : G(d, A ⊗[R] M; A)} {r : Fin k → ℕ}
  (g : Gap F t U V r) (B : Type u) [CommRing B] [Algebra A B] [Algebra R B]
  [IsScalarTower R A B]

local notation "f" => IsScalarTower.toAlgHom R A B
local notation "I" B => FlagBetween (map (IsScalarTower.toAlgHom R A B) U)
  (map (IsScalarTower.toAlgHom R A B) V) r

/-- Interleave the retained and inserted kernels after transporting the inserted ranks. -/
private def fill (W : I B) : Refinements F B := by
  let D : GrassmannianFlag B (B ⊗[R] M) (q ∘ t) := g.rank_eq.symm ▸ W.val
  let L := fun j ↦ map f (F.val j)
  let P := fun i ↦ G(q i, B ⊗[R] M; B)
  refine ⟨⟨g.sumElim_bijective.sumElimCases P L D.val, ?_⟩,
    g.sumElim_bijective.sumElimCases_left P L D.val⟩
  intro i j hij
  rcases g.mem_range_or_mem_range i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases g.mem_range_or_mem_range j with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [Function.Bijective.sumElimCases_left, Function.Bijective.sumElimCases_right,
      D, GrassmannianFlag.toSubmodule_eqRec]
  · exact map_toSubmodule_mono f (F.property (g.left_strictMono.lt_iff_lt.mp hij))
  · exact (g.lower B f j _).mp (W.property j).2 i hij
  · exact (g.upper B f i _).mp (W.property i).1 j hij
  · exact W.val.property (g.right_strictMono.lt_iff_lt.mp hij)

private theorem toSubmodule_fill (W : I B) (i : Fin k) :
    ((g.fill B W).val.val (t i)).toSubmodule = (W.val.val i).toSubmodule := by
  simp only [fill, Function.Bijective.sumElimCases_right, GrassmannianFlag.toSubmodule_eqRec]

/-- Read the intermediate flag of a refinement, shifting the ranks back by `d`. -/
private def inserted (Z : Refinements F B) : I B := by
  refine ⟨g.rank_eq ▸ Z.val.restrict g.right_strictMono.monotone, ?_⟩
  intro i
  simp only [GrassmannianFlag.toSubmodule_eqRec, GrassmannianFlag.restrict_val]
  refine ⟨(g.upper B f i _).mpr ?_, (g.lower B f i _).mpr ?_⟩ <;>
    intro j hij <;> rw [← Z.property] <;> exact Z.val.property hij

private theorem toSubmodule_inserted (Z : Refinements F B) (i : Fin k) :
    ((g.inserted B Z).val.val i).toSubmodule = (Z.val.val (t i)).toSubmodule := by
  simp only [inserted, GrassmannianFlag.toSubmodule_eqRec, GrassmannianFlag.restrict_val]

/-- Completing a bounded flag by the retained kernels is inverse to reading the
inserted steps of a refinement. -/
def fillEquiv : (I B) ≃ Refinements F B where
  toFun := g.fill B
  invFun := g.inserted B
  left_inv W := by
    refine Subtype.ext (GrassmannianFlag.ext fun i ↦ ?_)
    rw [toSubmodule_inserted, toSubmodule_fill]
  right_inv Z := by
    refine Subtype.ext (GrassmannianFlag.ext fun i ↦ ?_)
    rcases g.mem_range_or_mem_range i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [(g.fill B _).property, Z.property]
    · rw [toSubmodule_fill, toSubmodule_inserted]

/-- Filling keeps each retained point after extension to `B`. -/
@[simp]
theorem fillEquiv_apply_val_retained (W : I B) (j : Fin m) :
    (g.fillEquiv B W).val.val (e j) = map f (F.val j) :=
  (g.fillEquiv B W).property j

/-- The inserted kernel is unchanged by the transport of its quotient rank. -/
@[simp]
theorem toSubmodule_fillEquiv_apply_val_inserted (W : I B) (i : Fin k) :
    ((g.fillEquiv B W).val.val (t i)).toSubmodule = (W.val.val i).toSubmodule :=
  g.toSubmodule_fill B W i

/-- Extracting a bounded flag selects exactly the kernels at the inserted indices. -/
@[simp]
theorem toSubmodule_fillEquiv_symm_apply_val (Z : Refinements F B) (i : Fin k) :
    (((g.fillEquiv B).symm Z).val.val i).toSubmodule = (Z.val.val (t i)).toSubmodule :=
  g.toSubmodule_inserted B Z i

/-- If two bounded flags agree after a change of test algebra, their completions
agree at every position, including the retained positions. -/
theorem fillEquiv_apply_val_eq_map {C : Type u} [CommRing C] [Algebra A C] [Algebra R C]
    [IsScalarTower R A C] (φ : B →ₐ[A] C) (W : I B) (W' : I C)
    (hW : ∀ i, W'.val.val i = map (φ.restrictScalars R) (W.val.val i)) (i : Fin n) :
    (g.fillEquiv C W').val.val i = map (φ.restrictScalars R) ((g.fillEquiv B W).val.val i) := by
  rcases g.mem_range_or_mem_range i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · -- Restricting scalars leaves φ unchanged on elements, so this is exactly
    -- φ (algebraMap A B x) = algebraMap A C x for each x in A.
    have h : (φ.restrictScalars R).comp f = IsScalarTower.toAlgHom R A C :=
      AlgHom.ext φ.commutes
    simp only [fillEquiv_apply_val_retained, ← Module.Grassmannian.map_comp, h]
  · -- Taking kernels before applying map_toSubmodule_eq_span removes the rank transport.
    apply Module.Grassmannian.ext
    simp only [toSubmodule_fillEquiv_apply_val_inserted, hW, map_toSubmodule_eq_span]

/-- A flag in the interval quotient over a test algebra classifies a refinement
of the retained family. -/
def equiv :
    GrassmannianFlag B (B ⊗[A] flagIntervalModule U V g.le) r ≃ Refinements F B :=
  (flagIntervalMapFlagEquiv B U V g.le r).trans (g.fillEquiv B)

/-- The retained points of a refinement are the images of those of `F`. -/
@[simp]
theorem equiv_apply_val_retained (S : GrassmannianFlag B (B ⊗[A] flagIntervalModule U V g.le) r)
    (j : Fin m) : (g.equiv B S).val.val (e j) = map f (F.val j) :=
  (g.equiv B S).property j

/-- The inserted kernel is obtained from the corresponding quotient step by
the interval correspondence in the tower. -/
@[simp]
theorem toSubmodule_equiv_apply_val_inserted
    (S : GrassmannianFlag B (B ⊗[A] flagIntervalModule U V g.le) r) (i : Fin k) :
    ((g.equiv B S).val.val (t i)).toSubmodule =
      (flagIntervalMapEquiv B U V g.le (r i) (S.val i)).val.toSubmodule := by
  simp only [equiv, Equiv.trans_apply, toSubmodule_fillEquiv_apply_val_inserted,
    flagIntervalMapFlagEquiv_apply_val]

/-- The inverse sends the extracted intermediate kernel to its quotient by `U`. -/
@[simp]
theorem equiv_symm_apply_val (Z : Refinements F B) (i : Fin k) :
    ((g.equiv B).symm Z).val i = (flagIntervalMapEquiv B U V g.le (r i)).symm
      ⟨((g.fillEquiv B).symm Z).val.val i, ((g.fillEquiv B).symm Z).property i⟩ := by
  rw [equiv, Equiv.symm_trans_apply, flagIntervalMapFlagEquiv_symm_apply_val]

/-- Filling the gap commutes with every map of test algebras over `A`. -/
theorem equiv_apply_val_eq_map {C : Type u} [CommRing C] [Algebra A C] [Algebra R C]
    [IsScalarTower R A C] (φ : B →ₐ[A] C)
    (S : GrassmannianFlag B (B ⊗[A] flagIntervalModule U V g.le) r)
    (S' : GrassmannianFlag C (C ⊗[A] flagIntervalModule U V g.le) r)
    (hS : ∀ i, S'.val i = map φ (S.val i)) (i : Fin n) :
    (g.equiv C S').val.val i = map (φ.restrictScalars R) ((g.equiv B S).val.val i) := by
  simp only [equiv, Equiv.trans_apply]
  exact g.fillEquiv_apply_val_eq_map B φ _ _
    (fun j ↦ (flagIntervalMapFlagEquiv_apply_val_eq_map_iff U V g.le r φ S S' j).mpr (hS j)) i

end Gap
end Points

namespace Gap

variable {R A M : Type u} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  {F : GrassmannianFlag A (A ⊗[R] M) (q ∘ e)} {t : Fin k → Fin n}
  {U : G(a + d, A ⊗[R] M; A)} {V : G(d, A ⊗[R] M; A)} {r : Fin k → ℕ}
  (g : Gap F t U V r)

/-- The flag scheme of the interval quotient classifies lifts through the forgetful
morphism. Its universal lift gives the pullback square by `AffineLiftEquiv.isPullback_lift`. -/
def familyEquiv : AffineLiftEquiv (flagScheme A (flagIntervalModule U V g.le) r)
    (flagSchemeForget R M q g.left_strictMono.monotone).left (flagSchemeHomEquiv.symm F).left :=
  flagFamilyEquiv g.left_strictMono.monotone F r g.equiv
    (fun B C _ _ _ _ _ _ _ _ ↦ g.equiv_apply_val_eq_map B (C := C))

/-- Over a test algebra with any compatible scalar tower, the classification of lifts
takes a flag point to the lift classified by its refinement. -/
@[simp]
theorem familyEquiv_equiv (B : Type u) [CommRing B] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] :
    g.familyEquiv.equiv B = flagSchemeHomEquiv.trans
      ((g.equiv B).trans (refinementsEquiv g.left_strictMono.monotone F B).symm) := by
  rw [familyEquiv, flagFamilyEquiv_equiv]

end Gap
end
end TauCeti.AlgebraicGeometry.FlagRefinement
