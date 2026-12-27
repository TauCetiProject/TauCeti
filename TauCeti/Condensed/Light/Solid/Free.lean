/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Solid.Measures

import TauCeti.Algebra.Category.ModuleCat.OfHom
import TauCeti.CategoryTheory.Yoneda
import TauCeti.Condensed.Light.Basic
import TauCeti.Condensed.Light.Solid.Discrete
import TauCeti.Topology.Category.LightProfinite.Approximation
import TauCeti.Topology.Category.LightProfinite.AsLimit
import TauCeti.Topology.Category.LightProfinite.Cell

/-!
# The free light solid module on a light profinite set

For a quotient `R` of `ℤ` and a light profinite set `S = lim_n S_n`, the Dirac measures
`TauCeti.lightMeasuresUnit R S : R[S] ⟶ lim_n R[S_n]` are universal among maps from the free light
condensed module `R[S]` to light solid modules (`TauCeti.lightMeasuresUnit_comp_bijective`). So
`lim_n R[S_n]` corepresents maps out of `R[S]` among light solid modules
(`TauCeti.lightSolidMeasuresCorepresentableBy`): it is the light solidification of `R[S]`
(`TauCeti.lightSolidificationFreeIso`), with unit the Dirac measures
(`TauCeti.unit_comp_lightSolidificationFreeIso_hom`). This is the identification
`ℤ■[S] ≅ lim_n ℤ[S_n]` of Rodríguez Camargo, *Notes on Solid Geometry*,
[Theorem 3.2.4](https://arxiv.org/abs/2603.03012v1).

Both directions go through `∏_ℕ R`, the solidification of the null-sequence module, and
`TauCeti.nullSeqToPi_comp_bijective`. Index the fibres of the projections `S ⟶ S_m` by
injective codes `cell m s ∈ ℕ` (`LightProfinite.cellIndex`). Let `rₙ : S ⟶ S` be maps through
`S_n` converging to the identity (`LightProfinite.sequenceApprox`). Glued from three pieces, there
is a null sequence in `R[S]` whose term at `cell 0 s` is `δ_{r₀ s}`, whose term at
`cell (n + 1) s` is `δ_{rₙ₊₁ s} - δ_{rₙ s}`, and which vanishes at the other indices; it
corresponds to a map `nullSeq R ⟶ R[S]`.

* Reading off the coefficients of a measure at the cells is a map `lim_n R[S_n] ⟶ ∏_ℕ R`. Every
  extension `∏_ℕ R ⟶ lim_n R[S_n]` of the Dirac null sequence is a left inverse of it, as the
  differences telescope at each level. So maps out of `lim_n R[S_n]` are determined by their
  restriction to `R[S]`.
* Conversely, let `g : R[S] ⟶ M` with `M` solid, and let `ĝ : ∏_ℕ R ⟶ M` extend `g` composed
  with the null sequence. The Dirac measures, read in `∏_ℕ R`, are the cell at level `0` plus the
  value at `0` of the null family of tails over `ℕ∪{∞} × S`. Consecutive tails differ by the
  shifted null sequence. Since `M` is solid, the null family of tails is determined by these
  differences, so its image under `ĝ` is `s - rₙ s` read through `g`. Hence the composite of `ĝ`
  with the coefficients extends `g`.

The gluing uses the cell map `LightProfinite.levelCell` and the collapse
`TauCeti.collapseToInfty` of its range, like the descent argument of
`TauCeti.isSeparator_lightSolidPi`. The hypothesis that `R` is
a quotient of `ℤ` enters through `TauCeti.nullSeqToPi_comp_bijective`; for `R = ℤ[T]` and
infinite `S` the solidification of `R[S]` is `ℤ[T] ⊗ ∏_ℕ ℤ` rather than `∏_ℕ ℤ[T]`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory LightCondensed Opposite
  LightProfinite

namespace TauCeti

section Cells

variable {S : LightProfinite.{u}}

/-- An index is a *cell index* if it is the index of a cell at some level. -/
private def IsCellIndex (S : LightProfinite.{u}) (j : ℕ) : Prop := ∃ m s, S.cellIndex m s = j

private lemma sequencePoint_mem_range_levelCell_iff {j : ℕ} :
    sequencePoint j ∈ Set.range (levelCell S) ↔ IsCellIndex S j := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨m, s, hj⟩ ↦
    ⟨prodMk (sequencePoint m) s, by rw [levelCell_prodMk_sequencePoint, hj]⟩⟩
  induction p using prodMk_induction with | h c s
  induction c using liftedSequence_cases with
  | hpoint m =>
    rw [levelCell_prodMk_sequencePoint, sequencePoint_inj] at hp
    exact ⟨m, s, hp⟩
  | hinfty => simp at hp

/-- Points in the image of `levelCell S` that are also in the image of the collapse of its range
lie over infinity. -/
private lemma fst_eq_sequenceInfty_of_collapseToInfty_eq {c : liftedSequence.{u}}
    {p : (liftedSequence ⊗ S : LightProfinite.{u})}
    (h : collapseToInfty (Set.range (levelCell S)) c = levelCell S p) :
    fst liftedSequence.{u} S p = sequenceInfty :=
  (levelCell_eq_sequenceInfty_iff p).mp (eq_sequenceInfty_of_collapseToInfty_eq h ⟨p, rfl⟩)

end Cells

section Glue

variable (R : Type u) [CommRing R] (S : LightProfinite.{u})

/-- The section of `R[S]` over `S` given by the identity, the universal point of `S`. -/
private noncomputable def diracSection : ((free R).obj S.toCondensed).obj.obj (op S) :=
  S.freeModuleHomEquiv (𝟙 _)

/-- The family over `ℕ∪{∞} × S` of differences `δ_{approx (n + 1) s} - δ_{approx n s}`. -/
private noncomputable def stepSection :
    ((free R).obj S.toCondensed).obj.obj (op (liftedSequence.{u} ⊗ S)) :=
  ((free R).obj S.toCondensed).obj.map (natShift ▷ S ≫ S.sequenceApprox).op (diracSection R S) -
    ((free R).obj S.toCondensed).obj.map S.sequenceApprox.op (diracSection R S)

private lemma map_inftyPoint_stepSection :
    ((free R).obj S.toCondensed).obj.map (inftyPoint ▷ S).op (stepSection R S) = 0 := by
  rw [stepSection, map_sub, ← LightCondMod.map_map _ S.sequenceApprox (natShift ▷ S),
    map_inftyPoint_map_natShift, sub_self]

/-- The spaces of the three pieces of the gluing defining `nullSection`. -/
private noncomputable abbrev pieceSpace : Option Bool → LightProfinite.{u}
  | some true => liftedSequence.{u} ⊗ S
  | some false => S
  | none => liftedSequence.{u}

/-- The maps of the three pieces of the gluing defining `nullSection`. -/
private noncomputable def pieceMap : (a : Option Bool) → pieceSpace S a ⟶ liftedSequence.{u}
  | some true => natShift ▷ S ≫ levelCell S
  | some false => sequenceHead S ≫ levelCell S
  | none => collapseToInfty (Set.range (levelCell S))

/-- The sections of the three pieces of the gluing defining `nullSection`. -/
private noncomputable def pieceSection :
    (a : Option Bool) → ((free R).obj S.toCondensed).obj.obj (op (pieceSpace S a))
  | some true => stepSection R S
  | some false => ((free R).obj S.toCondensed).obj.map (S.approx 0).op (diracSection R S)
  | none => 0

/-- Two maps meeting in the step piece pull `stepSection` back to the same section. -/
private lemma stepSection_compat ⦃W : LightProfinite.{u}⦄ (f g : W ⟶ liftedSequence.{u} ⊗ S)
    (hw : ∀ w, levelCell S ((natShift ▷ S) (f w)) = levelCell S ((natShift ▷ S) (g w))) :
    ((free R).obj S.toCondensed).obj.map f.op (stepSection R S) =
      ((free R).obj S.toCondensed).obj.map g.op (stepSection R S) := by
  -- The two maps agree with the approximations, or lie at infinity.
  have hz := map_inftyPoint_stepSection R S
  let A := S.sequenceApprox
  let A' := natShift ▷ S ≫ S.sequenceApprox
  refine LightCondMod.ext_of_isClosed_cover _
    (K₁ := {w | A (f w) = A (g w) ∧ A' (f w) = A' (g w)})
    (K₂ := {w | fst liftedSequence.{u} S (f w) = sequenceInfty ∧
      fst liftedSequence.{u} S (g w) = sequenceInfty})
    ((isClosed_eq (f ≫ A).hom.hom.continuous (g ≫ A).hom.hom.continuous).inter
      (isClosed_eq (f ≫ A').hom.hom.continuous (g ≫ A').hom.hom.continuous))
    ((isClosed_singleton.preimage (f ≫ fst _ _).hom.hom.continuous).inter
      (isClosed_singleton.preimage (g ≫ fst _ _).hom.hom.continuous))
    (fun w ↦ (levelCell_natShift_eq_imp (hw w)).symm) (fun T π hπ ↦ ?_) fun T π hπ ↦ ?_
  · simp only [stepSection, map_sub, LightCondMod.map_map]
    rw [show π ≫ f ≫ A = π ≫ g ≫ A from ConcreteCategory.hom_ext _ _ fun t ↦ (hπ t).1,
      show π ≫ f ≫ A' = π ≫ g ≫ A' from ConcreteCategory.hom_ext _ _ fun t ↦ (hπ t).2]
  · rw [LightCondMod.map_map, LightCondMod.map_map,
      map_eq_zero_of_fst_eq_sequenceInfty hz (π ≫ f) fun t ↦ (hπ t).1,
      map_eq_zero_of_fst_eq_sequenceInfty hz (π ≫ g) fun t ↦ (hπ t).2]

/-- The sections of the pieces vanish where they meet the collapsed piece. -/
private lemma map_pieceSection_eq_zero_of_comp_pieceMap_none_eq ⦃W : LightProfinite.{u}⦄
    (b : Option Bool) (f : W ⟶ liftedSequence.{u}) (g : W ⟶ pieceSpace S b)
    (hfg : f ≫ pieceMap S none = g ≫ pieceMap S b) :
    ((free R).obj S.toCondensed).obj.map g.op (pieceSection R S b) = 0 := by
  have hw (w : W) := ConcreteCategory.congr_hom hfg w
  rcases b with _ | _ | _ <;>
    simp only [pieceMap, pieceSection, ConcreteCategory.comp_apply] at hw ⊢
  · exact map_zero _
  · refine LightCondMod.ext_of_isEmpty _ ⟨fun w ↦ ?_⟩
    simpa using fst_eq_sequenceInfty_of_collapseToInfty_eq (hw w)
  · exact map_eq_zero_of_fst_eq_sequenceInfty (map_inftyPoint_stepSection R S) g fun w ↦
      (levelCell_natShift_eq_sequenceInfty_iff _).mp
        (eq_sequenceInfty_of_collapseToInfty_eq (hw w) ⟨_, rfl⟩)

variable {S} in
/-- The head piece and the step piece do not meet. -/
private lemma isEmpty_of_comp_head_eq_comp_step ⦃W : LightProfinite.{u}⦄ (f : W ⟶ S)
    (g : W ⟶ liftedSequence.{u} ⊗ S)
    (hfg : f ≫ sequenceHead S ≫ levelCell S = g ≫ natShift ▷ S ≫ levelCell S) : IsEmpty W := by
  refine ⟨fun w ↦ ?_⟩
  have hw := ConcreteCategory.congr_hom hfg w
  simp only [ConcreteCategory.comp_apply, sequenceHead_apply] at hw
  generalize g w = p at hw
  induction p using prodMk_induction with | h c s
  rcases levelCell_eq_imp hw with ⟨h₁, -⟩ | ⟨m, h₁, h₂, -⟩
  · simp at h₁
  · rw [fst_prodMk] at h₁
    rw [whiskerRight_prodMk, fst_prodMk] at h₂
    exact natShift_ne_sequencePoint_zero c (h₂.trans h₁.symm)

/-- The sections of the pieces agree where two pieces meet. -/
private lemma pieceSection_compat ⦃W : LightProfinite.{u}⦄ (a b : Option Bool)
    (f : W ⟶ pieceSpace S a) (g : W ⟶ pieceSpace S b)
    (hfg : f ≫ pieceMap S a = g ≫ pieceMap S b) :
    ((free R).obj S.toCondensed).obj.map f.op (pieceSection R S a) =
      ((free R).obj S.toCondensed).obj.map g.op (pieceSection R S b) := by
  match a, b with
  | none, b =>
    rw [pieceSection.eq_3, map_zero,
      map_pieceSection_eq_zero_of_comp_pieceMap_none_eq R S b f g hfg]
  | some a, none =>
    rw [pieceSection.eq_3, map_zero,
      map_pieceSection_eq_zero_of_comp_pieceMap_none_eq R S (some a) g f hfg.symm]
  | some false, some false =>
    have hfg' : f ≫ S.approx 0 = g ≫ S.approx 0 := by
      refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
      have hw := ConcreteCategory.congr_hom hfg w
      simp only [pieceMap, ConcreteCategory.comp_apply, sequenceHead_apply] at hw
      rcases levelCell_eq_imp hw with ⟨h₁, -⟩ | ⟨m, h₁, -, h₃⟩
      · simp at h₁
      · simp only [fst_prodMk, snd_prodMk, sequencePoint_inj] at h₁ h₃
        subst h₁
        exact S.approx_eq_of_proj_eq h₃
    rw [pieceSection, LightCondMod.map_map, LightCondMod.map_map, hfg']
  | some false, some true =>
    exact LightCondMod.ext_of_isEmpty _
      (isEmpty_of_comp_head_eq_comp_step f g (by simpa only [pieceMap] using hfg))
  | some true, some false =>
    exact LightCondMod.ext_of_isEmpty _
      (isEmpty_of_comp_head_eq_comp_step g f (by simpa only [pieceMap] using hfg.symm))
  | some true, some true =>
    exact stepSection_compat R S f g fun w ↦ by
      simpa only [pieceMap, ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hfg w

/-- The pieces cover the convergent sequence. -/
private lemma pieceMap_jointly_surjective (c : liftedSequence.{u}) :
    ∃ a t, pieceMap S a t = c := by
  rcases mem_or_collapseToInfty_eq (Set.range (levelCell S)) c with ⟨p, rfl⟩ | hc
  · induction p using prodMk_induction with | h c s
    induction c using liftedSequence_cases with
    | hpoint m =>
      cases m with
      | zero => exact ⟨some false, s, by simp [pieceMap]⟩
      | succ n => exact ⟨some true, prodMk (sequencePoint n) s, by simp [pieceMap]⟩
    | hinfty => exact ⟨none, sequenceInfty, by simp [pieceMap]⟩
  · exact ⟨none, c, hc⟩

private lemma exists_nullSection :
    ∃ y : ((free R).obj S.toCondensed).obj.obj (op liftedSequence), ∀ a,
      ((free R).obj S.toCondensed).obj.map (pieceMap S a).op y = pieceSection R S a :=
  LightCondMod.exists_map_eq_of_jointly_surjective _ (pieceMap S)
    (pieceMap_jointly_surjective S) (pieceSection R S) (pieceSection_compat R S)

/-- The null sequence in `R[S]` whose term at the index of the cell of `s` at level `0` is
`δ_{approx 0 s}`, whose term at the index of the cell of `s` at level `n + 1` is
`δ_{approx (n + 1) s} - δ_{approx n s}`, and which vanishes at the other indices. -/
private noncomputable def nullSection :
    ((free R).obj S.toCondensed).obj.obj (op liftedSequence) :=
  (exists_nullSection R S).choose

private lemma map_pieceMap_nullSection (a : Option Bool) :
    ((free R).obj S.toCondensed).obj.map (pieceMap S a).op (nullSection R S) =
      pieceSection R S a :=
  (exists_nullSection R S).choose_spec a

private lemma map_inftyPoint_nullSection :
    ((free R).obj S.toCondensed).obj.map inftyPoint.op (nullSection R S) = 0 := by
  rw [← inftyPoint_comp_collapseToInfty (Set.range (levelCell S)), ← LightCondMod.map_map,
    ← pieceMap.eq_3, map_pieceMap_nullSection, pieceSection, map_zero]

/-- The null sequence `nullSection` as a map from the null-sequence module. -/
private noncomputable def diracNullSeq : nullSeq R ⟶ (free R).obj S.toCondensed :=
  (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) _).symm
    ⟨nullSection R S, AddMonoidHom.mem_ker.mpr (map_inftyPoint_nullSection R S)⟩

private lemma reducedLightFreeHomEquiv_diracNullSeq_comp {M : LightCondMod.{u} R}
    (g : (free R).obj S.toCondensed ⟶ M) :
    (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) M (diracNullSeq R S ≫ g)).val =
      g.hom.app (op liftedSequence) (nullSection R S) := by
  rw [reducedLightFreeHomEquiv_postcomp_val, diracNullSeq, AddEquiv.apply_symm_apply]
  -- The object `(Under.mk inftyPoint).right` is `liftedSequence` by definition, and it occurs in
  -- the type of the section, so `Under.mk_right` cannot rewrite it.
  rfl

end Glue

section Coordinates

attribute [local instance] FintypeCat.fintype

variable (R : Type u) [CommRing R] (S : LightProfinite.{u})

/-- The coefficient of a measure at the point of a finite quotient of `S` coded by the cell
index `j`, and zero if `j` is not a cell index. -/
private noncomputable def cellCoeff (j : ℕ) :
    lightMeasures R S ⟶ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R) :=
  ∑ m ∈ Finset.range (j + 1), ∑ t : S.fintypeDiagram.obj (op m),
    if Nat.pair m (cellCode S m t) = j then
      limit.π (lightMeasuresDiagram R S) (op m) ≫
        (LightCondMod.LocallyConstant.functor R).map
          (ModuleCat.ofHom (FunLike.evalLinearMap R (S.fintypeDiagram.obj (op m) →₀ R) t))
    else 0

private lemma cellCoeff_pair (m : ℕ) (t : S.fintypeDiagram.obj (op m)) :
    cellCoeff R S (Nat.pair m (cellCode S m t)) = limit.π (lightMeasuresDiagram R S) (op m) ≫
      (LightCondMod.LocallyConstant.functor R).map
        (ModuleCat.ofHom (FunLike.evalLinearMap R (S.fintypeDiagram.obj (op m) →₀ R) t)) := by
  rw [cellCoeff, Finset.sum_eq_single m, Finset.sum_eq_single t, ite_eq_left rfl]
  · intro t' _ ht'
    rw [ite_eq_right fun h ↦ ht' (cellCode_injective S m (Nat.pair_eq_pair.mp h).2)]
  · simp
  · intro m' _ hm'
    refine Finset.sum_eq_zero fun t' _ ↦ ite_eq_right fun h ↦ hm' (Nat.pair_eq_pair.mp h).1
  · simp only [Finset.mem_range, not_lt]
    intro h
    have := Nat.left_le_pair m (cellCode S m t)
    omega

private lemma cellCoeff_eq_zero {j : ℕ} (hj : ∀ m (t : S.fintypeDiagram.obj (op m)),
    Nat.pair m (cellCode S m t) ≠ j) : cellCoeff R S j = 0 :=
  Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun t _ ↦ ite_eq_right (hj m t)

/-- The coefficients of a measure at all cells, as a map to `∏_ℕ R`. -/
private noncomputable def measuresToPi : lightMeasures R S ⟶
    ∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R) :=
  Pi.lift (cellCoeff R S)

/-- The image of a point of `S` in its `k`th finite quotient. -/
private noncomputable def pr (k : ℕ) (s : S) : S.fintypeDiagram.obj (op k) := S.proj k s

/-- The value at level `k` of `δ_{approx m s} - δ_{approx (m - 1) s}`, and of `δ_{approx 0 s}`
for `m = 0`. -/
private noncomputable def diffVec (k : ℕ) : ℕ → S → (S.fintypeDiagram.obj (op k) →₀ R)
  | 0, s => Finsupp.single (pr S k (S.approx 0 s)) 1
  | n + 1, s => Finsupp.single (pr S k (S.approx (n + 1) s)) 1 -
      Finsupp.single (pr S k (S.approx n s)) 1

private lemma diffVec_eq_of_proj_eq {k m : ℕ} {s s' : S} (h : S.proj m s = S.proj m s') :
    diffVec R S k m s = diffVec R S k m s' := by
  cases m with
  | zero => simp only [diffVec, S.approx_eq_of_proj_eq h]
  | succ n =>
    simp only [diffVec, S.approx_eq_of_proj_eq h,
      S.approx_eq_of_proj_eq (proj_eq_of_le n.le_succ h)]

private lemma diffVec_eq_zero {k m : ℕ} (hkm : k < m) (s : S) : diffVec R S k m s = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [diffVec, pr, pr, S.proj_approx (by omega), S.proj_approx (by omega), sub_self]

private lemma sum_diffVec (k n : ℕ) (s : S) :
    ∑ m ∈ Finset.range (n + 1), diffVec R S k m s =
      Finsupp.single (pr S k (S.approx n s)) 1 := by
  induction n with
  | zero => simp [diffVec]
  | succ n ih => rw [Finset.sum_range_succ, ih, diffVec, add_sub_cancel]

/-- A chosen point of `S` over each point of its `m`th finite quotient. -/
private noncomputable def lift (m : ℕ) (t : S.fintypeDiagram.obj (op m)) : S :=
  Function.surjInv (S.proj_surjective m) t

private lemma pr_lift (m : ℕ) (t : S.fintypeDiagram.obj (op m)) : pr S m (lift S m t) = t :=
  Function.surjInv_eq (S.proj_surjective m) t

private lemma map_pr {k m : ℕ} (h : m ≤ k) (s : S) :
    S.fintypeDiagram.map (homOfLE h).op (pr S k s) = pr S m s :=
  congrFun (S.proj_comp_transitionMapLE' h) s

private lemma cell_eq_pair (m : ℕ) (s : S) :
    cellIndex S m s = Nat.pair m (cellCode S m (pr S m s)) :=
  cellIndex_def S m s

/-- At level `k`, the Dirac measures of a family of points `f` of `S`. -/
private lemma unit_π_app_map_diracSection (k : ℕ) {T : LightProfinite.{u}} (f : T ⟶ S) (x : T) :
    (ModuleCat.of R (S.fintypeDiagram.obj (op k) →₀ R)).lightLocallyConstantSectionsEquiv T
      ((lightMeasuresUnit R S ≫ limit.π (lightMeasuresDiagram R S) (op k)).hom.app (op T)
        (((free R).obj S.toCondensed).obj.map f.op (diracSection R S))) x =
      Finsupp.single (pr S k (f x)) 1 := by
  rw [NatTrans.naturality_apply, ModuleCat.lightLocallyConstantSectionsEquiv_map_apply,
    diracSection, ← LightProfinite.freeModuleHomEquiv_postcomp, Category.id_comp,
    LightProfinite.freeModuleHomEquiv_postcomp, lightMeasuresUnit_π_apply, pr]
  -- Both sides are the same basis vector, typed once as a finitely supported function on the
  -- points of `S.component k` and once on `S.fintypeDiagram.obj (op k)`; these agree by
  -- definition, which `rw` cannot close.
  rfl

/-- The coefficients at level `k` of the null sequence `nullSection` are the values of
the corresponding section of locally constant functions. -/
private lemma nullSeqHomEquivFinsupp_diracNullSeq_comp_apply (k j : ℕ) :
    (ModuleCat.of R (S.fintypeDiagram.obj (op k) →₀ R)).nullSeqHomEquivFinsupp
      (diracNullSeq R S ≫ lightMeasuresUnit R S ≫ limit.π (lightMeasuresDiagram R S) (op k)) j =
      (ModuleCat.of R (S.fintypeDiagram.obj (op k) →₀ R)).lightLocallyConstantSectionsEquiv _
        ((lightMeasuresUnit R S ≫ limit.π (lightMeasuresDiagram R S) (op k)).hom.app
          (op liftedSequence) (nullSection R S)) (sequencePoint j) := by
  rw [ModuleCat.nullSeqHomEquivFinsupp_apply, reducedLightFreeHomEquiv_diracNullSeq_comp]

private lemma app_nullSection_pieceMap (k : ℕ) (a : Option Bool) (p : pieceSpace S a) :
    (ModuleCat.of R (S.fintypeDiagram.obj (op k) →₀ R)).lightLocallyConstantSectionsEquiv _
      ((lightMeasuresUnit R S ≫ limit.π (lightMeasuresDiagram R S) (op k)).hom.app
        (op liftedSequence) (nullSection R S)) (pieceMap S a p) =
      (ModuleCat.of R (S.fintypeDiagram.obj (op k) →₀ R)).lightLocallyConstantSectionsEquiv _
        ((lightMeasuresUnit R S ≫ limit.π (lightMeasuresDiagram R S) (op k)).hom.app
          (op (pieceSpace S a)) (pieceSection R S a)) p := by
  rw [← ModuleCat.lightLocallyConstantSectionsEquiv_map_apply, ← NatTrans.naturality_apply,
    map_pieceMap_nullSection]

/-- At level `k`, the term of `nullSection` at the index of the cell of `s` at level `m`. -/
private lemma nullSeqHomEquivFinsupp_diracNullSeq_comp_cell (k m : ℕ) (s : S) :
    (ModuleCat.of R (S.fintypeDiagram.obj (op k) →₀ R)).nullSeqHomEquivFinsupp
      (diracNullSeq R S ≫ lightMeasuresUnit R S ≫ limit.π (lightMeasuresDiagram R S) (op k))
        (cellIndex S m s) = diffVec R S k m s := by
  rw [nullSeqHomEquivFinsupp_diracNullSeq_comp_apply]
  cases m with
  | zero =>
    have h : sequencePoint (cellIndex S 0 s) = pieceMap S (some false) s := by
      simp [pieceMap, sequenceHead_apply, levelCell_prodMk_sequencePoint]
    rw [h, app_nullSection_pieceMap, pieceSection, unit_π_app_map_diracSection, diffVec]
  | succ n =>
    have h : sequencePoint (cellIndex S (n + 1) s) =
        pieceMap S (some true) (prodMk (sequencePoint n) s) := by
      simp [pieceMap, levelCell_prodMk_sequencePoint]
    rw [h, app_nullSection_pieceMap, pieceSection, stepSection, map_sub, map_sub,
      sub_apply, unit_π_app_map_diracSection, unit_π_app_map_diracSection,
      diffVec]
    simp

/-- At level `k`, the terms of `nullSection` at indices that are not cell indices vanish. -/
private lemma nullSeqHomEquivFinsupp_diracNullSeq_comp_of_not_isCellIndex (k : ℕ) {j : ℕ}
    (hj : ¬ IsCellIndex S j) :
    (ModuleCat.of R (S.fintypeDiagram.obj (op k) →₀ R)).nullSeqHomEquivFinsupp
      (diracNullSeq R S ≫ lightMeasuresUnit R S ≫ limit.π (lightMeasuresDiagram R S) (op k))
        j = 0 := by
  have h : sequencePoint j = pieceMap S none (sequencePoint j) :=
    (collapseToInfty_apply_of_notMem (mt sequencePoint_mem_range_levelCell_iff.mp hj)).symm
  rw [nullSeqHomEquivFinsupp_diracNullSeq_comp_apply, h, app_nullSection_pieceMap, pieceSection,
    map_zero, map_zero, zero_apply]

/-- The level `k` part of the inverse of `measuresToPi`: a sequence of cell coefficients goes to
the sum over the cells of level at most `k` of the coefficient times `diffVec`. -/
private noncomputable def piToLevel (k : ℕ) :
    (∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) ⟶
      (lightMeasuresDiagram R S).obj (op k) :=
  ∑ m ∈ Finset.range (k + 1), ∑ t : S.fintypeDiagram.obj (op m),
    Pi.π _ (Nat.pair m (cellCode S m t)) ≫ (LightCondMod.LocallyConstant.functor R).map
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (diffVec R S k m (lift S m t))))

private lemma nullSeqHomEquivFinsupp_nullSeqToPi_comp_piToLevel (k : ℕ) :
    (ModuleCat.of R (S.fintypeDiagram.obj (op k) →₀ R)).nullSeqHomEquivFinsupp
      (nullSeqToPi R ≫ piToLevel R S k) =
      ∑ m ∈ Finset.range (k + 1), ∑ t : S.fintypeDiagram.obj (op m),
        Finsupp.single (Nat.pair m (cellCode S m t)) (diffVec R S k m (lift S m t)) := by
  simp only [piToLevel, Preadditive.comp_sum, map_sum, ← Category.assoc, nullSeqToPi_comp_π]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [ModuleCat.nullSeqHomEquivFinsupp_postcomp, AddEquiv.apply_symm_apply, Finsupp.mapRange_single,
    ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul]

private lemma nullSeqHomEquivFinsupp_nullSeqToPi_comp_piToLevel_apply (k j : ℕ) :
    (ModuleCat.of R (S.fintypeDiagram.obj (op k) →₀ R)).nullSeqHomEquivFinsupp
      (nullSeqToPi R ≫ piToLevel R S k) j =
    (ModuleCat.of R (S.fintypeDiagram.obj (op k) →₀ R)).nullSeqHomEquivFinsupp
      (diracNullSeq R S ≫ lightMeasuresUnit R S ≫ limit.π (lightMeasuresDiagram R S) (op k)) j := by
  classical
  rw [nullSeqHomEquivFinsupp_nullSeqToPi_comp_piToLevel]
  simp only [sum_apply, Finsupp.single_apply]
  by_cases hj : IsCellIndex S j
  · obtain ⟨m, s, rfl⟩ := hj
    rw [nullSeqHomEquivFinsupp_diracNullSeq_comp_cell]
    rw [cell_eq_pair]
    by_cases hm : m ≤ k
    · rw [Finset.sum_eq_single m, Finset.sum_eq_single (pr S m s), ite_eq_left rfl]
      · exact diffVec_eq_of_proj_eq R S (pr_lift S m (pr S m s))
      · exact fun t _ ht ↦
          ite_eq_right fun h ↦ ht (cellCode_injective S m (Nat.pair_eq_pair.mp h.symm).2)
      · simp
      · exact fun m' _ hm' ↦ Finset.sum_eq_zero fun t _ ↦
          ite_eq_right fun h ↦ hm' (Nat.pair_eq_pair.mp h.symm).1
      · simp only [Finset.mem_range]
        omega
    · rw [diffVec_eq_zero R S (by omega)]
      refine Finset.sum_eq_zero fun m' hm' ↦ Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun h ↦ ?_
      rw [Finset.mem_range] at hm'
      have := (Nat.pair_eq_pair.mp h).1
      omega
  · rw [nullSeqHomEquivFinsupp_diracNullSeq_comp_of_not_isCellIndex R S k hj]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun h ↦
      (hj ⟨m, lift S m t, ?_⟩).elim
    rw [cell_eq_pair, pr_lift, h]

/-- The linear map of `R[S_k]` underlying the level `m` part of `measuresToPi ≫ piToLevel k`. -/
private noncomputable def levelLinear (k m : ℕ) :
    (S.fintypeDiagram.obj (op k) →₀ R) →ₗ[R] (S.fintypeDiagram.obj (op k) →₀ R) :=
  ∑ t : S.fintypeDiagram.obj (op m),
    LinearMap.toSpanSingleton R _ (diffVec R S k m (lift S m t)) ∘ₗ
      FunLike.evalLinearMap R (S.fintypeDiagram.obj (op m) →₀ R) t ∘ₗ
        Finsupp.lmapDomain R R (fun u ↦ pr S m (lift S k u))

private lemma sum_levelLinear (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), levelLinear R S k m = LinearMap.id := by
  classical
  refine Finsupp.lhom_ext' fun u ↦ LinearMap.ext_ring ?_
  simp only [levelLinear, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.coe_sum,
    Finset.sum_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    FunLike.evalLinearMap_apply, LinearMap.toSpanSingleton_apply, Finsupp.single_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, LinearMap.id_apply]
  rw [Finset.sum_congr rfl fun m _ ↦
      diffVec_eq_of_proj_eq R S (pr_lift S m (pr S m (lift S k u))),
    sum_diffVec, pr, S.proj_approx le_rfl]
  exact congrArg (Finsupp.single · 1) (pr_lift S k u)

private lemma lightMeasuresDiagram_map_homOfLE {m k : ℕ} (h : m ≤ k) :
    (lightMeasuresDiagram R S).map (homOfLE h).op =
      (LightCondMod.LocallyConstant.functor R).map
        (ModuleCat.ofHom (Finsupp.lmapDomain R R (fun u ↦ pr S m (lift S k u)))) := by
  -- `lightMeasuresDiagram` is an `abbrev`: its map is `Finsupp.lmapDomain` of the transition map.
  refine congrArg (fun φ ↦ (LightCondMod.LocallyConstant.functor R).map
    (ModuleCat.ofHom (Finsupp.lmapDomain R R φ))) (funext fun u ↦ ?_)
  conv_lhs => rw [← pr_lift S k u]
  exact map_pr S h _

private lemma measuresToPi_comp_piToLevel (k : ℕ) :
    measuresToPi R S ≫ piToLevel R S k = limit.π (lightMeasuresDiagram R S) (op k) := by
  calc measuresToPi R S ≫ piToLevel R S k
      = ∑ m ∈ Finset.range (k + 1), limit.π (lightMeasuresDiagram R S) (op k) ≫
          (LightCondMod.LocallyConstant.functor R).map (ModuleCat.ofHom (levelLinear R S k m)) := by
        simp only [piToLevel, measuresToPi, Preadditive.comp_sum, Pi.lift_comp_π_assoc,
          cellCoeff_pair, Category.assoc]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [levelLinear, ModuleCat.ofHom_sum, Functor.map_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← limit.w (lightMeasuresDiagram R S) (homOfLE (Finset.mem_range_succ_iff.mp hm)).op,
          lightMeasuresDiagram_map_homOfLE, Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, LinearMap.comp_assoc]
    _ = limit.π (lightMeasuresDiagram R S) (op k) := by
        rw [← Preadditive.comp_sum, ← Functor.map_sum, ← ModuleCat.ofHom_sum, sum_levelLinear,
          ModuleCat.ofHom_id, CategoryTheory.Functor.map_id, Category.comp_id]

variable {R S}

private lemma comp_π_eq_piToLevel (hR : Function.Surjective (Int.cast : ℤ → R))
    {ν : (∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) ⟶
      lightMeasures R S}
    (hν : nullSeqToPi R ≫ ν = diracNullSeq R S ≫ lightMeasuresUnit R S) (k : ℕ) :
    ν ≫ limit.π (lightMeasuresDiagram R S) (op k) = piToLevel R S k :=
  nullSeqToPi_hom_ext hR (ModuleCat.isLightSolid_locallyConstant _) <|
    (ModuleCat.nullSeqHomEquivFinsupp _).injective <| Finsupp.ext fun j ↦ by
      rw [reassoc_of% hν, nullSeqHomEquivFinsupp_nullSeqToPi_comp_piToLevel_apply]

/-- A map `ν` from `∏_ℕ R` to the measures extending the null sequence `diracNullSeq` is a left
inverse of `measuresToPi`. -/
private lemma measuresToPi_comp_eq_id (hR : Function.Surjective (Int.cast : ℤ → R))
    {ν : (∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) ⟶
      lightMeasures R S}
    (hν : nullSeqToPi R ≫ ν = diracNullSeq R S ≫ lightMeasuresUnit R S) :
    measuresToPi R S ≫ ν = 𝟙 _ :=
  limit.hom_ext fun ⟨k⟩ ↦ by
    rw [Category.assoc, comp_π_eq_piToLevel hR hν, measuresToPi_comp_piToLevel, Category.id_comp]

end Coordinates

section Values

variable {R : Type u} [CommRing R]

open Classical in
/-- The coordinates of the composite of a map to the null sequence with `nullSeqToPi` are the
indicator functions of the points of the null sequence. -/
private lemma locallyConstant_free_map_comp_nullSeqToPi_π {T : LightProfinite.{u}}
    (h : T ⟶ liftedSequence.{u}) (j : ℕ) (x : T) :
    T.freeModuleHomLocallyConstantEquiv _ ((free R).map (lightProfiniteToLightCondSet.map h) ≫
      (toReducedLightFree R).app (Under.mk inftyPoint.{u}) ≫ nullSeqToPi R ≫ Pi.π _ j) x =
      if h x = sequencePoint j then 1 else 0 := by
  rw [freeModuleHomLocallyConstantEquiv_comp, nullSeqToPi_comp_π,
    ← (reducedLightFreeHomEquiv R _ _).symm_apply_apply
      ((ModuleCat.nullSeqHomEquivFinsupp _).symm _),
    toReducedLightFree_comp_reducedLightFreeHomEquiv_symm, freeModuleHomLocallyConstantEquiv_apply]
  simp only [Under.mk_right, AddEquiv.apply_symm_apply]
  generalize h x = c
  induction c using liftedSequence_cases with
  | hpoint n =>
    refine (ModuleCat.reducedLightFreeHomEquiv_nullSeqHomEquivFinsupp_symm_apply _ _ n).trans ?_
    simp only [Finsupp.single_apply, sequencePoint_inj, eq_comm]
  | hinfty =>
    exact (ModuleCat.lightLocallyConstantSectionsEquiv_reducedLightFreeHomEquiv_sequenceInfty _
      _).trans (ite_eq_right (sequenceInfty_ne_sequencePoint j)).symm

end Values

section Tail

variable (R : Type u) [CommRing R] (S : LightProfinite.{u})

open Classical in
/-- The coordinates of the Dirac measures under `measuresToPi`: the coefficient at `j` of the
Dirac measure of `s` is `1` if `j` is the index of a cell of `s`, and `0` otherwise. -/
private lemma locallyConstant_lightMeasuresUnit_cellCoeff (j : ℕ) (s : S) :
    S.freeModuleHomLocallyConstantEquiv _ (lightMeasuresUnit R S ≫ cellCoeff R S j) s =
      if cellIndex S (Nat.unpair j).1 s = j then 1 else 0 := by
  by_cases h : ∃ m t, Nat.pair m (cellCode S m t) = j
  · obtain ⟨m, t, rfl⟩ := h
    rw [cellCoeff_pair, ← Category.assoc, freeModuleHomLocallyConstantEquiv_postcomp,
      Nat.unpair_pair, freeModuleHomLocallyConstantEquiv_apply,
      LightProfinite.freeModuleHomEquiv_postcomp, lightMeasuresUnit_π_apply]
    simp only [ModuleCat.hom_ofHom, cellIndex_def, Nat.pair_eq_pair, true_and]
    exact (Finsupp.single_apply ..).trans
      (if_congr (eq_comm.trans (cellCode_injective S m).eq_iff.symm) rfl rfl)
  · rw [cellCoeff_eq_zero R S fun m t hmt ↦ h ⟨m, t, hmt⟩, comp_zero, map_zero, zero_apply]
    exact (ite_eq_right fun hc ↦ h ⟨_, _, by rwa [cellIndex_def] at hc⟩).symm

variable {S} in
/-- The index of the cell of `s` at level `m` is `j` exactly when `m` is the level coded by `j`
and `j` is the index of the cell of `s` at that level. -/
private lemma cellIndex_eq_iff {m j : ℕ} {s : S} :
    cellIndex S m s = j ↔ m = (Nat.unpair j).1 ∧ cellIndex S (Nat.unpair j).1 s = j := by
  constructor
  · rintro rfl
    exact ⟨(unpair_cellIndex_fst m s).symm, by rw [unpair_cellIndex_fst]⟩
  · rintro ⟨rfl, h⟩
    exact h

variable {S} in
/-- The points `(n, s)` such that `j` is the index of a cell of `s` at a level greater
than `n`. -/
private def tailSet (j : ℕ) : Set (liftedSequence.{u} ⊗ S : LightProfinite.{u}) :=
  {p | (∃ n < (Nat.unpair j).1, fst liftedSequence.{u} S p = sequencePoint n) ∧
    cellIndex S (Nat.unpair j).1 (snd liftedSequence.{u} S p) = j}

variable {S} in
private lemma prodMk_mem_tailSet_iff (j : ℕ) (c : liftedSequence.{u}) (s : S) :
    prodMk c s ∈ tailSet j ↔
      (∃ n < (Nat.unpair j).1, c = sequencePoint n) ∧ cellIndex S (Nat.unpair j).1 s = j := by
  simp only [tailSet, Set.mem_ofPred_eq, fst_prodMk, snd_prodMk]

attribute [local instance] FintypeCat.botTopology FintypeCat.discreteTopology in
variable {S} in
private lemma isClopen_tailSet (j : ℕ) : IsClopen (tailSet (S := S) j) := by
  have h₁ : IsClopen {c : liftedSequence.{u} | ∃ n < (Nat.unpair j).1, c = sequencePoint n} := by
    convert Set.Finite.isClopen_biUnion (Set.finite_lt_nat (Nat.unpair j).1)
      fun n _ ↦ isClopen_singleton_sequencePoint n using 1
    ext c
    simp
  have h₂ : IsClopen {s : S | cellIndex S (Nat.unpair j).1 s = j} := by
    simp only [cellIndex_def]
    exact (isClopen_discrete {t | Nat.pair (Nat.unpair j).1 (cellCode S _ t) = j}).preimage
      (S.proj _).hom.hom.continuous
  exact (h₁.preimage (fst liftedSequence.{u} S).hom.hom.continuous).inter
    (h₂.preimage (snd liftedSequence.{u} S).hom.hom.continuous)

/-- The family of tails `(n, s) ↦ ∑_{m > n} e_{cell s m}`, which vanishes at `n = ∞`. -/
private noncomputable def tailMap : (free R).obj (liftedSequence.{u} ⊗ S).toCondensed ⟶
    ∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R) :=
  Pi.lift fun j ↦ ((liftedSequence.{u} ⊗ S).freeModuleHomLocallyConstantEquiv _).symm
    (LocallyConstant.charFn R (isClopen_tailSet j))

open Classical in
private lemma locallyConstant_tailMap_π_prodMk (j : ℕ) (c : liftedSequence.{u}) (s : S) :
    (liftedSequence.{u} ⊗ S).freeModuleHomLocallyConstantEquiv _ (tailMap R S ≫ Pi.π _ j)
        (prodMk c s) =
      if (∃ n < (Nat.unpair j).1, c = sequencePoint n) ∧ cellIndex S (Nat.unpair j).1 s = j
        then 1 else 0 := by
  rw [tailMap, Pi.lift_comp_π, AddEquiv.apply_symm_apply, LocallyConstant.coe_charFn,
    Set.indicator_apply, Pi.one_apply]
  exact if_congr (prodMk_mem_tailSet_iff j c s) rfl rfl

/-- The tails vanish at `n = ∞`. -/
private lemma free_map_inftyPoint_comp_tailMap :
    (free R).map (lightProfiniteToLightCondSet.map (inftyPoint ▷ S)) ≫ tailMap R S = 0 :=
  freeModuleHom_pi_ext fun j x ↦ by
    induction x using prodMk_induction with | h c s
    rw [Category.assoc, freeModuleHomLocallyConstantEquiv_comp, whiskerRight_prodMk,
      locallyConstant_tailMap_π_prodMk, zero_comp,
      map_zero ((LightProfinite.of PUnit.{u + 1} ⊗ S).freeModuleHomLocallyConstantEquiv
        (ModuleCat.of R R)), zero_apply, inftyPoint_apply]
    exact ite_eq_right fun ⟨⟨n, _, hn⟩, _⟩ ↦ (sequenceInfty_ne_sequencePoint n hn).elim

/-- Consecutive tails differ by the null sequence of cells. -/
private lemma tailMap_sub_free_map_natShift_comp_tailMap :
    tailMap R S - (free R).map (lightProfiniteToLightCondSet.map (natShift ▷ S)) ≫ tailMap R S =
      (free R).map (lightProfiniteToLightCondSet.map (natShift ▷ S ≫ levelCell S)) ≫
        (toReducedLightFree R).app (Under.mk inftyPoint.{u}) ≫ nullSeqToPi R :=
  freeModuleHom_pi_ext fun j x ↦ by
    induction x using prodMk_induction with | h c s
    rw [Preadditive.sub_comp, map_sub, sub_apply, Category.assoc,
      freeModuleHomLocallyConstantEquiv_comp, whiskerRight_prodMk,
      locallyConstant_tailMap_π_prodMk, locallyConstant_tailMap_π_prodMk, Category.assoc,
      Category.assoc, locallyConstant_free_map_comp_nullSeqToPi_π, ConcreteCategory.comp_apply,
      whiskerRight_prodMk]
    induction c using liftedSequence_cases with
    | hpoint n =>
      simp only [natShift_apply_sequencePoint, levelCell_prodMk_sequencePoint, sequencePoint_inj,
        exists_eq_right', cellIndex_eq_iff (m := n + 1)]
      split_ifs <;> first | omega | simp_all
    | hinfty =>
      simp [natShift_apply_infty, levelCell_prodMk_sequenceInfty, sequenceInfty_ne_sequencePoint]

/-- The Dirac measures, read in `∏_ℕ R`, are the cell at level `0` plus the tail at `n = 0`. -/
private lemma lightMeasuresUnit_comp_measuresToPi :
    lightMeasuresUnit R S ≫ measuresToPi R S =
      (free R).map (lightProfiniteToLightCondSet.map (sequenceHead S ≫ levelCell S)) ≫
          (toReducedLightFree R).app (Under.mk inftyPoint.{u}) ≫ nullSeqToPi R +
        (free R).map (lightProfiniteToLightCondSet.map (sequenceHead S)) ≫ tailMap R S :=
  freeModuleHom_pi_ext fun j s ↦ by
    rw [Category.assoc, measuresToPi, Pi.lift_comp_π, locallyConstant_lightMeasuresUnit_cellCoeff,
      Preadditive.add_comp, map_add, add_apply, Category.assoc, Category.assoc,
      Category.assoc, locallyConstant_free_map_comp_nullSeqToPi_π,
      freeModuleHomLocallyConstantEquiv_comp, sequenceHead_apply,
      locallyConstant_tailMap_π_prodMk, ConcreteCategory.comp_apply, sequenceHead_apply,
      levelCell_prodMk_sequencePoint]
    simp only [sequencePoint_inj, exists_eq_right', cellIndex_eq_iff (m := 0)]
    split_ifs <;> first | omega | simp_all

end Tail

section Extension

variable {R : Type u} [CommRing R] {S : LightProfinite.{u}}

private lemma freeModuleHomEquiv_symm_map_diracSection {T : LightProfinite.{u}} (f : T ⟶ S) :
    T.freeModuleHomEquiv.symm (((free R).obj S.toCondensed).obj.map f.op (diracSection R S)) =
      (free R).map (lightProfiniteToLightCondSet.map f) := by
  rw [AddEquiv.symm_apply_eq, diracSection, ← LightProfinite.freeModuleHomEquiv_comp,
    Category.comp_id]

private lemma free_map_comp_diracNullSeq {T : LightProfinite.{u}} (h : T ⟶ liftedSequence.{u}) :
    (free R).map (lightProfiniteToLightCondSet.map h) ≫
        (toReducedLightFree R).app (Under.mk inftyPoint.{u}) ≫ diracNullSeq R S =
      T.freeModuleHomEquiv.symm (((free R).obj S.toCondensed).obj.map h.op (nullSection R S)) := by
  rw [diracNullSeq, toReducedLightFree_comp_reducedLightFreeHomEquiv_symm, AddEquiv.eq_symm_apply,
    LightProfinite.freeModuleHomEquiv_comp]
  exact congrArg _ ((Under.mk inftyPoint.{u}).right.freeModuleHomEquiv.apply_symm_apply _)

variable {M : LightCondMod.{u} R}

/-- In a solid module, the tails of the extension `ĝ` of `g` are the differences
`s - approx n s` read through `g`. -/
private lemma tailMap_comp_eq (hM : IsLightSolid M) (g : (free R).obj S.toCondensed ⟶ M)
    {ĝ : (∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) ⟶ M}
    (hĝ : nullSeqToPi R ≫ ĝ = diracNullSeq R S ≫ g) :
    tailMap R S ≫ ĝ = (free R).map (lightProfiniteToLightCondSet.map (snd _ _)) ≫ g -
      (free R).map (lightProfiniteToLightCondSet.map S.sequenceApprox) ≫ g := by
  have hstep : (free R).map (lightProfiniteToLightCondSet.map (natShift ▷ S ≫ levelCell S)) ≫
      (toReducedLightFree R).app (Under.mk inftyPoint.{u}) ≫ diracNullSeq R S =
      (free R).map (lightProfiniteToLightCondSet.map (natShift ▷ S ≫ S.sequenceApprox)) -
        (free R).map (lightProfiniteToLightCondSet.map S.sequenceApprox) := by
    rw [free_map_comp_diracNullSeq, ← pieceMap.eq_1, map_pieceMap_nullSection, pieceSection,
      stepSection, map_sub, freeModuleHomEquiv_symm_map_diracSection,
      freeModuleHomEquiv_symm_map_diracSection]
  apply (liftedSequence.{u} ⊗ S).freeModuleHomEquiv.injective
  refine hM.eq_of_sub_map_natShift_eq ?_ ?_ ?_
  · rw [← LightProfinite.freeModuleHomEquiv_comp, ← Category.assoc,
      free_map_inftyPoint_comp_tailMap, zero_comp, map_zero]
  · rw [← LightProfinite.freeModuleHomEquiv_comp, Preadditive.comp_sub, ← Category.assoc,
      ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, whiskerRight_snd, inftyPoint_whiskerRight_comp_sequenceApprox, sub_self,
      map_zero]
  · rw [← LightProfinite.freeModuleHomEquiv_comp, ← LightProfinite.freeModuleHomEquiv_comp,
      ← map_sub, ← map_sub]
    congr 1
    rw [← Category.assoc, ← Preadditive.sub_comp, tailMap_sub_free_map_natShift_comp_tailMap,
      Category.assoc, Category.assoc, hĝ, ← Category.assoc ((toReducedLightFree R).app _),
      ← Category.assoc, hstep]
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, ← Category.assoc, ← Functor.map_comp,
      whiskerRight_snd]
    abel

/-- The composite of the Dirac measures with `measuresToPi` and an extension `ĝ` of `g` is
`g`. -/
private lemma lightMeasuresUnit_comp_measuresToPi_comp (hM : IsLightSolid M)
    (g : (free R).obj S.toCondensed ⟶ M)
    {ĝ : (∏ᶜ fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) ⟶ M}
    (hĝ : nullSeqToPi R ≫ ĝ = diracNullSeq R S ≫ g) :
    lightMeasuresUnit R S ≫ measuresToPi R S ≫ ĝ = g := by
  have hhead : (free R).map (lightProfiniteToLightCondSet.map (sequenceHead S ≫ levelCell S)) ≫
      (toReducedLightFree R).app (Under.mk inftyPoint.{u}) ≫ diracNullSeq R S =
      (free R).map (lightProfiniteToLightCondSet.map (S.approx 0)) := by
    rw [free_map_comp_diracNullSeq, ← pieceMap.eq_2, map_pieceMap_nullSection, pieceSection,
      freeModuleHomEquiv_symm_map_diracSection]
  rw [← Category.assoc, lightMeasuresUnit_comp_measuresToPi, Preadditive.add_comp,
    Category.assoc, Category.assoc, hĝ, ← Category.assoc ((toReducedLightFree R).app _),
    ← Category.assoc, hhead, Category.assoc, tailMap_comp_eq hM g hĝ, Preadditive.comp_sub,
    ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, sequenceHead_comp_snd,
    sequenceHead_comp_sequenceApprox, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  abel

end Extension

variable {R : Type u} [CommRing R] (S : LightProfinite.{u})

/-- For a quotient `R` of `ℤ`, the Dirac measures `R[S] ⟶ lim_n R[S_n]` are universal among maps
from `R[S]` to light solid modules: every such map extends uniquely along
`TauCeti.lightMeasuresUnit`. -/
theorem lightMeasuresUnit_comp_bijective (hR : Function.Surjective (Int.cast : ℤ → R))
    {M : LightCondMod.{u} R} (hM : IsLightSolid M) :
    Function.Bijective fun f : lightMeasures R S ⟶ M ↦ lightMeasuresUnit R S ≫ f := by
  obtain ⟨ν, hν⟩ := exists_nullSeqToPi_comp_eq hR (isLightSolid_lightMeasures R S)
    (diracNullSeq R S ≫ lightMeasuresUnit R S)
  refine ⟨fun f f' h ↦ ?_, fun g ↦ ?_⟩
  · have h' : ν ≫ f = ν ≫ f' := nullSeqToPi_hom_ext hR hM <| by
      rw [reassoc_of% hν, reassoc_of% hν]
      exact congrArg (diracNullSeq R S ≫ ·) h
    rw [← Category.id_comp f, ← Category.id_comp f', ← measuresToPi_comp_eq_id hR hν,
      Category.assoc, Category.assoc, h']
  · obtain ⟨ĝ, hĝ⟩ := exists_nullSeqToPi_comp_eq hR hM (diracNullSeq R S ≫ g)
    exact ⟨measuresToPi R S ≫ ĝ, lightMeasuresUnit_comp_measuresToPi_comp hM g hĝ⟩

/-- For a quotient `R` of `ℤ`, the light solid module `lim_n R[S_n]` corepresents maps out of
the free light condensed module `R[S]`: maps `lim_n R[S_n] ⟶ M` correspond to maps `R[S] ⟶ M` by
restriction along the Dirac measures. -/
noncomputable def lightSolidMeasuresCorepresentableBy
    (hR : Function.Surjective (Int.cast : ℤ → R)) :
    ((IsLightSolid (R := R)).ι ⋙ coyoneda.obj (op ((free R).obj S.toCondensed))).CorepresentableBy
      (lightSolidMeasures R S) where
  homEquiv {M} := Equiv.ofBijective
    (fun f : lightSolidMeasures R S ⟶ M ↦ lightMeasuresUnit R S ≫ f.hom)
    ((lightMeasuresUnit_comp_bijective S hR M.property).comp
      ((IsLightSolid (R := R)).fullyFaithfulι.map_bijective (lightSolidMeasures R S) M))
  homEquiv_comp _ _ := by simp

/-- The correspondence `lightSolidMeasuresCorepresentableBy` is restriction along the Dirac
measures. -/
-- The codomain is stated in `simp`-normal form, so that `simp` still matches after it has
-- normalized the codomain `(ι ⋙ coyoneda.obj _).obj M` of the coercion.
@[simp]
lemma lightSolidMeasuresCorepresentableBy_homEquiv_apply
    (hR : Function.Surjective (Int.cast : ℤ → R)) {M : (IsLightSolid (R := R)).FullSubcategory}
    (f : lightSolidMeasures R S ⟶ M) :
    DFunLike.coe (F := (lightSolidMeasures R S ⟶ M) ≃ ((free R).obj S.toCondensed ⟶ M.obj))
      (lightSolidMeasuresCorepresentableBy S hR).homEquiv f = lightMeasuresUnit R S ≫ f.hom :=
  (rfl)

/-- For a quotient `R` of `ℤ`, the light solidification of the free light condensed module
`R[S]` on a light profinite set `S` is the module `lim_n R[S_n]` of measures on `S`. -/
noncomputable def lightSolidificationFreeIso (hR : Function.Surjective (Int.cast : ℤ → R)) :
    (IsLightSolid (R := R)).ι.leftAdjoint.obj ((free R).obj S.toCondensed) ≅
      lightSolidMeasures R S :=
  ((Adjunction.ofIsRightAdjoint _).corepresentableBy _).uniqueUpToIso
    (lightSolidMeasuresCorepresentableBy S hR)

/-- The solidification unit of `R[S]`, followed by `lightSolidificationFreeIso`, is the Dirac
measures map. -/
@[reassoc (attr := simp)]
lemma unit_comp_lightSolidificationFreeIso_hom (hR : Function.Surjective (Int.cast : ℤ → R)) :
    (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).unit.app ((free R).obj S.toCondensed) ≫
      (lightSolidificationFreeIso S hR).hom.hom = lightMeasuresUnit R S := by
  -- `lightSolidificationFreeIso` is the adjoint transpose of the Dirac measures map.
  refine ((Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).homEquiv_unit _
    (lightSolidMeasures R S) (lightSolidificationFreeIso S hR).hom).symm.trans ?_
  rw [← Adjunction.corepresentableBy_homEquiv, lightSolidificationFreeIso,
    Functor.CorepresentableBy.homEquiv_uniqueUpToIso_hom,
    lightSolidMeasuresCorepresentableBy_homEquiv_apply]
  simp

end TauCeti
