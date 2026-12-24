/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Solid.Projective

import Mathlib.CategoryTheory.Generator.Preadditive
import Mathlib.Data.Nat.Pairing
import TauCeti.Condensed.Light.Basic
import TauCeti.Condensed.Light.NullSequence.Projective
import TauCeti.Condensed.Light.NullSequence.Sections
import TauCeti.Topology.Category.LightProfinite.Approximation

/-!
# The solidified null sequence is a separator of light solid modules

A light solid module `M` admitting no nonzero map from the null-sequence module is zero
(`TauCeti.IsLightSolid.isZero_of_forall_nullSeq_hom_eq_zero`). Since the solidification of the
null-sequence module is projective and corepresents maps out of the null-sequence module, it is a
separator of the category of light solid modules (`TauCeti.isSeparator_leftAdjoint_obj_nullSeq`).
For a quotient `R` of `ℤ` this solidification is the countable product `∏_ℕ R` of discrete copies
of `R`, so `∏_ℕ R` is a separator of light solid modules (`TauCeti.isSeparator_lightSolidPi`),
besides being projective and finitely presentable. This is the generator property of the countable
product of discrete integers in Rodríguez Camargo, *Notes on Solid Geometry*,
[Theorem 3.2.4](https://arxiv.org/abs/2603.03012v1).

The vanishing is proved section by section. Suppose that every null section of `M` over the
convergent sequence `ℕ∪{∞}` vanishes.

* A section `m` over the point is the value at `0` of the section over `ℕ∪{∞}` that is `m` at `0`
  and `0` elsewhere, which is null, so `m = 0`; hence sections over finite sets vanish.
* Let `x` be a section over a light profinite set `S`, and let `rₙ : S ⟶ S` be maps through the
  finite quotients of `S` that converge to the identity (`LightProfinite.sequenceApprox`). The
  family `y n = rₙ* x - x` is a null family over `S`, and at each finite index `n` its difference
  `y n - y (n + 1) = rₙ* x - rₙ₊₁* x` factors through a finite quotient of `S`. So the
  differences descend to a null section over `ℕ∪{∞}`, and vanish. Since `M` is solid, the null
  family `y` is determined by its differences, so `y = 0`. At `n = 0` this says that
  `x = r₀* x`, which factors through a finite set, so `x = 0`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory LightCondensed Opposite
  LightProfinite

namespace TauCeti

variable {R : Type u} [CommRing R] {M : LightCondMod R}

section Vanishing

/-- If every map out of the null-sequence module vanishes, so does every section over the
convergent sequence that vanishes at infinity. -/
private lemma eq_zero_of_map_inftyPoint_eq_zero (h : ∀ f : nullSeq R ⟶ M, f = 0)
    {v : M.obj.obj (op liftedSequence.{u})} (hv : M.obj.map inftyPoint.op v = 0) : v = 0 := by
  let e := reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) M
  have hv' : v ∈ (M.obj.map (Under.mk inftyPoint.{u}).hom.op).hom.toAddMonoidHom.ker :=
    AddMonoidHom.mem_ker.mpr hv
  have := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv'⟩)
  rwa [h (e.symm ⟨v, hv'⟩), map_zero, eq_comm] at this

/-- If every null section over the convergent sequence vanishes, so does every section over the
point: it is the value at `0` of the section that vanishes at every other point. -/
private lemma eq_zero_of_point
    (h : ∀ v : M.obj.obj (op liftedSequence.{u}), M.obj.map inftyPoint.op v = 0 → v = 0)
    (m : M.obj.obj (op (LightProfinite.of PUnit.{u + 1}))) : m = 0 := by
  -- Glue `m` at `0` with `0` on the image of the shift.
  let T : Bool → LightProfinite.{u} := fun b ↦ bif b then LightProfinite.of PUnit.{u + 1}
    else liftedSequence.{u}
  let π : (b : Bool) → T b ⟶ liftedSequence.{u}
    | true => CompHausLike.const _ (sequencePoint 0)
    | false => natShift
  let x : (b : Bool) → M.obj.obj (op (T b))
    | true => m
    | false => 0
  have hπ (c : liftedSequence.{u}) : ∃ b t, π b t = c := by
    induction c using liftedSequence_cases with
    | hpoint n =>
      cases n with
      | zero => exact ⟨true, PUnit.unit, rfl⟩
      | succ n => exact ⟨false, sequencePoint n, natShift_apply_sequencePoint n⟩
    | hinfty => exact ⟨false, sequenceInfty, natShift_apply_infty⟩
  -- The image of the shift does not meet `0`, and the shift is injective.
  have hne (W : LightProfinite.{u}) (f : W ⟶ T true) (g : W ⟶ T false)
      (hfg : f ≫ π true = g ≫ π false) : IsEmpty W :=
    ⟨fun w ↦ by
      have hw : sequencePoint 0 = natShift (g w) := ConcreteCategory.congr_hom hfg w
      generalize g w = c at hw
      induction c using liftedSequence_cases <;> simp at hw⟩
  have hx ⦃W : LightProfinite.{u}⦄ (a b : Bool) (f : W ⟶ T a) (g : W ⟶ T b)
      (hfg : f ≫ π a = g ≫ π b) : M.obj.map f.op (x a) = M.obj.map g.op (x b) := by
    cases a <;> cases b
    · obtain rfl : f = g := ConcreteCategory.hom_ext _ _ fun w ↦ natShift_injective
        (ConcreteCategory.congr_hom hfg w)
      rfl
    · exact LightCondMod.ext_of_isEmpty M (hne W g f hfg.symm)
    · exact LightCondMod.ext_of_isEmpty M (hne W f g hfg)
    · obtain rfl : f = g := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      rfl
  obtain ⟨v, hv⟩ := LightCondMod.exists_map_eq_of_jointly_surjective M π hπ x hx
  have hvσ : M.obj.map natShift.op v = 0 := hv false
  have hv0 : v = 0 := h v (by
    rw [← inftyPoint_comp_natShift, ← LightCondMod.map_map, hvσ, map_zero])
  have hm : M.obj.map (CompHausLike.const _ (sequencePoint 0)).op v = m := hv true
  rw [← hm, hv0, map_zero]

/-- If every section over the point vanishes, so does every section over a finite light
profinite set. -/
private lemma eq_zero_of_finite
    (h : ∀ m : M.obj.obj (op (LightProfinite.of PUnit.{u + 1})), m = 0)
    {F : LightProfinite.{u}} [Finite F] (x : M.obj.obj (op F)) : x = 0 := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin F
  refine LightCondMod.ext_of_jointly_surjective M
    (T := fun _ : Fin k ↦ LightProfinite.of PUnit.{u + 1})
    (fun i ↦ CompHausLike.const _ (e.symm i))
    (fun f ↦ ⟨e f, PUnit.unit, by simp only [Equiv.symm_apply_apply]; rfl⟩) fun i ↦ ?_
  rw [h (M.obj.map _ x), map_zero]

end Vanishing

section Descent

variable (S : LightProfinite.{u})

/-- An injective coding of the points of the `n + 1`st finite quotient of `S`. -/
private noncomputable def code (n : ℕ) : S.component (n + 1) → ℕ :=
  (Countable.exists_injective_nat (S.component (n + 1))).choose

private lemma code_injective (n : ℕ) : Function.Injective (code S n) :=
  (Countable.exists_injective_nat (S.component (n + 1))).choose_spec

/-- The function underlying `levelMap`. -/
private noncomputable def levelMapFun (p : (liftedSequence ⊗ S : LightProfinite.{u})) :
    liftedSequence.{u} :=
  (liftedSequenceEquiv (fst liftedSequence.{u} S p)).elim sequenceInfty fun n ↦
    sequencePoint (Nat.pair n (code S n (S.proj (n + 1) (snd liftedSequence.{u} S p))))

private lemma levelMapFun_prodMk_sequencePoint (n : ℕ) (s : S) :
    levelMapFun S (prodMk (sequencePoint n) s) =
      sequencePoint (Nat.pair n (code S n (S.proj (n + 1) s))) := by
  simp [levelMapFun]

private lemma levelMapFun_prodMk_sequenceInfty (s : S) :
    levelMapFun S (prodMk sequenceInfty s) = sequenceInfty := by
  simp [levelMapFun]

private lemma continuous_levelMapFun : Continuous (levelMapFun S) := by
  refine continuous_of_isClopen_preimage_sequencePoint fun k ↦ ?_
  have hset : levelMapFun S ⁻¹' {sequencePoint k} =
      fst liftedSequence.{u} S ⁻¹' {sequencePoint k.unpair.1} ∩
        (S.proj (k.unpair.1 + 1) ∘ snd liftedSequence.{u} S) ⁻¹'
          {c | code S k.unpair.1 c = k.unpair.2} := by
    ext p
    induction p using prodMk_induction with | h c s
    induction c using liftedSequence_cases with
    | hpoint n =>
      simp only [Set.mem_preimage, levelMapFun_prodMk_sequencePoint, Set.mem_singleton_iff,
        sequencePoint_inj, Set.mem_inter_iff, fst_prodMk, Function.comp_apply, snd_prodMk,
        Set.mem_ofPred_eq]
      constructor
      · rintro rfl
        rw [Nat.unpair_pair]
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, h⟩
        rw [h, Nat.pair_unpair]
    | hinfty => simp [levelMapFun_prodMk_sequenceInfty]
  rw [hset]
  exact ((isClopen_singleton_sequencePoint _).preimage
    (fst liftedSequence.{u} S).hom.hom.continuous).inter
      ((isClopen_discrete _).preimage
        ((S.proj _).hom.hom.continuous.comp (snd liftedSequence.{u} S).hom.hom.continuous))

/-- A map from `ℕ∪{∞} × S` to `ℕ∪{∞}` that keeps the limit point and records, at a finite index
`n`, the index and the image of a point in the `n + 1`st finite quotient of `S`. -/
private noncomputable def levelMap : liftedSequence.{u} ⊗ S ⟶ liftedSequence.{u} :=
  CompHausLike.ofHom _ ⟨levelMapFun S, continuous_levelMapFun S⟩

private lemma levelMap_apply (p : (liftedSequence ⊗ S : LightProfinite.{u})) :
    levelMap S p = levelMapFun S p := (rfl)

private lemma levelMap_eq_sequenceInfty_iff (p : (liftedSequence ⊗ S : LightProfinite.{u})) :
    levelMap S p = sequenceInfty ↔ fst liftedSequence.{u} S p = sequenceInfty := by
  induction p using prodMk_induction with | h c s
  induction c using liftedSequence_cases with
  | hpoint n => simp [levelMap_apply, levelMapFun_prodMk_sequencePoint]
  | hinfty => simp [levelMap_apply, levelMapFun_prodMk_sequenceInfty]

/-- Two points with the same image under `levelMap` lie both at infinity, or have the same
images under the approximation family and under its shift. -/
private lemma levelMap_eq_imp (p q : (liftedSequence ⊗ S : LightProfinite.{u}))
    (h : levelMap S p = levelMap S q) :
    (fst liftedSequence.{u} S p = sequenceInfty ∧ fst liftedSequence.{u} S q = sequenceInfty) ∨
      (S.sequenceApprox p = S.sequenceApprox q ∧
        (natShift ▷ S ≫ S.sequenceApprox) p = (natShift ▷ S ≫ S.sequenceApprox) q) := by
  induction p using prodMk_induction with | h c s
  induction q using prodMk_induction with | h c' s'
  have hp := levelMap_eq_sequenceInfty_iff S (prodMk c s)
  have hq := levelMap_eq_sequenceInfty_iff S (prodMk c' s')
  induction c using liftedSequence_cases with
  | hinfty => exact Or.inl ⟨rfl, by simp_all⟩
  | hpoint n =>
    induction c' using liftedSequence_cases with
    | hinfty => simp_all
    | hpoint n' =>
      right
      have h' := h
      rw [levelMap_apply, levelMap_apply, levelMapFun_prodMk_sequencePoint,
        levelMapFun_prodMk_sequencePoint, sequencePoint_inj, Nat.pair_eq_pair] at h'
      obtain ⟨rfl, h'⟩ := h'
      have hs := code_injective S n h'
      have hs' : S.proj n s = S.proj n s' := by
        rw [← S.proj_comp_transitionMap' n, Function.comp_apply, Function.comp_apply, hs]
      simp only [ConcreteCategory.comp_apply, whiskerRight_prodMk, natShift_apply_sequencePoint,
        sequenceApprox_prodMk_sequencePoint]
      exact ⟨S.approx_eq_of_proj_eq hs', S.approx_eq_of_proj_eq hs⟩

open Classical in
/-- The function underlying `offLevelMap`. -/
private noncomputable def offLevelMapFun (c : liftedSequence.{u}) : liftedSequence.{u} :=
  if c ∈ Set.range (levelMap S) ∧ c ≠ sequenceInfty then sequenceInfty else c

private lemma continuous_offLevelMapFun : Continuous (offLevelMapFun S) := by
  refine continuous_of_isClopen_preimage_sequencePoint fun k ↦ ?_
  by_cases hk : sequencePoint k ∈ Set.range (levelMap S)
  · convert isClopen_empty
    ext c
    simp only [offLevelMapFun, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false]
    split_ifs with hc
    · exact sequenceInfty_ne_sequencePoint k
    · rintro rfl
      exact hc ⟨hk, sequencePoint_ne_sequenceInfty k⟩
  · convert isClopen_singleton_sequencePoint k
    ext c
    simp only [offLevelMapFun, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with hc
    · exact ⟨fun h ↦ absurd h (sequenceInfty_ne_sequencePoint k), fun h ↦ absurd (h ▸ hc.1) hk⟩
    · rfl

/-- The map from `ℕ∪{∞}` to itself that sends the finite points in the image of `levelMap S` to
infinity and fixes the other points. -/
private noncomputable def offLevelMap : liftedSequence.{u} ⟶ liftedSequence.{u} :=
  CompHausLike.ofHom _ ⟨offLevelMapFun S, continuous_offLevelMapFun S⟩

private lemma offLevelMap_apply (c : liftedSequence.{u}) : offLevelMap S c = offLevelMapFun S c :=
  (rfl)

private lemma inftyPoint_comp_offLevelMap : inftyPoint ≫ offLevelMap S = inftyPoint :=
  ConcreteCategory.hom_ext _ _ fun _ ↦ by simp [offLevelMap_apply, offLevelMapFun]

/-- Every point of `ℕ∪{∞}` is in the image of `levelMap S` or fixed by `offLevelMap S`. -/
private lemma mem_range_levelMap_or (c : liftedSequence.{u}) :
    c ∈ Set.range (levelMap S) ∨ offLevelMap S c = c := by
  by_cases hc : c ∈ Set.range (levelMap S)
  · exact Or.inl hc
  · exact Or.inr (by simp [offLevelMap_apply, offLevelMapFun, hc])

/-- The images of `levelMap S` and `offLevelMap S` only meet at infinity. -/
private lemma fst_eq_sequenceInfty_of_offLevelMap_eq {c : liftedSequence.{u}}
    {p : (liftedSequence ⊗ S : LightProfinite.{u})} (h : offLevelMap S c = levelMap S p) :
    fst liftedSequence.{u} S p = sequenceInfty := by
  rw [← levelMap_eq_sequenceInfty_iff, ← h, offLevelMap_apply, offLevelMapFun]
  split_ifs with hc
  · rfl
  · have hc' : offLevelMap S c = c := by
      rw [offLevelMap_apply, offLevelMapFun]
      split_ifs
      rfl
    rw [hc'] at h
    by_contra hne
    exact hc ⟨⟨p, h.symm⟩, h ▸ hne⟩

end Descent

/-- If every null section over the convergent sequence vanishes, so does every null family `z`
over `S` that has the same restrictions along any two maps with the same composites with
`levelMap S`: such a family descends to a null section over the convergent sequence. -/
private lemma eq_zero_of_levelMap {S : LightProfinite.{u}}
    (h : ∀ v : M.obj.obj (op liftedSequence.{u}), M.obj.map inftyPoint.op v = 0 → v = 0)
    {z : M.obj.obj (op (liftedSequence.{u} ⊗ S))} (hz : M.obj.map (inftyPoint ▷ S).op z = 0)
    (hzΦ : ∀ ⦃W : LightProfinite.{u}⦄ (f g : W ⟶ liftedSequence.{u} ⊗ S),
      f ≫ levelMap S = g ≫ levelMap S → M.obj.map f.op z = M.obj.map g.op z) :
    z = 0 := by
  -- Glue `z` along `levelMap S` with `0` along `offLevelMap S`.
  let T : Bool → LightProfinite.{u} := fun b ↦ bif b then liftedSequence.{u} ⊗ S
    else liftedSequence.{u}
  let π : (b : Bool) → T b ⟶ liftedSequence.{u}
    | true => levelMap S
    | false => offLevelMap S
  let x : (b : Bool) → M.obj.obj (op (T b))
    | true => z
    | false => 0
  have hπ (c : liftedSequence.{u}) : ∃ b t, π b t = c := by
    rcases mem_range_levelMap_or S c with ⟨p, hp⟩ | hc
    · exact ⟨true, p, hp⟩
    · exact ⟨false, c, hc⟩
  -- The images of the two maps only meet at infinity, where `z` vanishes.
  have hinf (W : LightProfinite.{u}) (f : W ⟶ T true) (g : W ⟶ T false)
      (hfg : f ≫ π true = g ≫ π false) : M.obj.map f.op z = 0 :=
    map_eq_zero_of_fst_eq_sequenceInfty hz f fun w ↦
      fst_eq_sequenceInfty_of_offLevelMap_eq S (ConcreteCategory.congr_hom hfg w).symm
  have hx ⦃W : LightProfinite.{u}⦄ (a b : Bool) (f : W ⟶ T a) (g : W ⟶ T b)
      (hfg : f ≫ π a = g ≫ π b) : M.obj.map f.op (x a) = M.obj.map g.op (x b) := by
    cases a <;> cases b
    · exact (map_zero _).trans (map_zero _).symm
    · exact (map_zero _).trans (hinf W g f hfg.symm).symm
    · exact (hinf W f g hfg).trans (map_zero _).symm
    · exact hzΦ f g hfg
  obtain ⟨v, hv⟩ := LightCondMod.exists_map_eq_of_jointly_surjective M π hπ x hx
  have hvκ : M.obj.map (offLevelMap S).op v = 0 := hv false
  have hzv : M.obj.map (levelMap S).op v = z := hv true
  have hv0 : v = 0 := h v (by
    rw [← inftyPoint_comp_offLevelMap S, ← LightCondMod.map_map, hvκ, map_zero])
  rw [← hzv, hv0, map_zero]

/-- If every null section over the convergent sequence vanishes, then the differences
`rₙ* x - rₙ₊₁* x` of the approximations of a section `x` through the finite quotients vanish. -/
private lemma map_sequenceApprox_eq
    (h : ∀ v : M.obj.obj (op liftedSequence.{u}), M.obj.map inftyPoint.op v = 0 → v = 0)
    {S : LightProfinite.{u}} (x : M.obj.obj (op S)) :
    M.obj.map S.sequenceApprox.op x = M.obj.map (natShift ▷ S ≫ S.sequenceApprox).op x := by
  let A := S.sequenceApprox
  let A' := natShift ▷ S ≫ S.sequenceApprox
  -- The differences form a null family.
  let z := M.obj.map A.op x - M.obj.map A'.op x
  have hz : M.obj.map (inftyPoint ▷ S).op z = 0 := by
    have : inftyPoint ▷ S ≫ A = inftyPoint ▷ S ≫ A' :=
      ConcreteCategory.hom_ext _ _ fun p ↦ by
        induction p using prodMk_induction with | h a s
        simp [A, A']
    rw [map_sub, LightCondMod.map_map, LightCondMod.map_map, this, sub_self]
  -- It descends along `levelMap S` to a null section over the convergent sequence.
  refine sub_eq_zero.mp (eq_zero_of_levelMap h hz fun W f g hfg ↦ ?_)
  refine LightCondMod.ext_of_isClosed_cover M
    (K₁ := {w | A (f w) = A (g w) ∧ A' (f w) = A' (g w)})
    (K₂ := {w | fst liftedSequence.{u} S (f w) = sequenceInfty ∧
      fst liftedSequence.{u} S (g w) = sequenceInfty})
    ((isClosed_eq (f ≫ A).hom.hom.continuous (g ≫ A).hom.hom.continuous).inter
      (isClosed_eq (f ≫ A').hom.hom.continuous (g ≫ A').hom.hom.continuous))
    ((isClosed_singleton.preimage (f ≫ fst _ _).hom.hom.continuous).inter
      (isClosed_singleton.preimage (g ≫ fst _ _).hom.hom.continuous))
    (fun w ↦ (levelMap_eq_imp S _ _ (ConcreteCategory.congr_hom hfg w)).symm)
    (fun T π hπ ↦ ?_) fun T π hπ ↦ ?_
  · simp only [map_sub, LightCondMod.map_map]
    rw [show π ≫ f ≫ A = π ≫ g ≫ A from ConcreteCategory.hom_ext _ _ fun t ↦ (hπ t).1,
      show π ≫ f ≫ A' = π ≫ g ≫ A' from ConcreteCategory.hom_ext _ _ fun t ↦ (hπ t).2]
  · rw [LightCondMod.map_map, LightCondMod.map_map,
      map_eq_zero_of_fst_eq_sequenceInfty hz (π ≫ f) fun t ↦ (hπ t).1,
      map_eq_zero_of_fst_eq_sequenceInfty hz (π ≫ g) fun t ↦ (hπ t).2]

/-- In a light solid module, if every null section over the convergent sequence vanishes, then
every section vanishes. -/
private lemma eq_zero_of_isLightSolid (hM : IsLightSolid M)
    (h : ∀ v : M.obj.obj (op liftedSequence.{u}), M.obj.map inftyPoint.op v = 0 → v = 0)
    {S : LightProfinite.{u}} (x : M.obj.obj (op S)) : x = 0 := by
  let A := S.sequenceApprox
  -- The null family `rₙ* x - x` of approximations of `x` has vanishing differences.
  let y := M.obj.map A.op x - M.obj.map (snd liftedSequence.{u} S).op x
  have hy : M.obj.map (inftyPoint ▷ S).op y = 0 := by
    have : inftyPoint ▷ S ≫ A = inftyPoint ▷ S ≫ snd liftedSequence.{u} S :=
      ConcreteCategory.hom_ext _ _ fun p ↦ by
        induction p using prodMk_induction with | h a s
        simp [A]
    rw [map_sub, LightCondMod.map_map, LightCondMod.map_map, this, sub_self]
  have hy0 : y = 0 := by
    refine hM.eq_of_sub_map_natShift_eq hy (map_zero _) ?_
    rw [map_zero, sub_zero, ← sub_eq_zero.mpr (map_sequenceApprox_eq h x)]
    simp only [y, A, map_sub, LightCondMod.map_map]
    rw [show natShift ▷ S ≫ snd liftedSequence.{u} S = snd liftedSequence.{u} S from
      ConcreteCategory.hom_ext _ _ fun _ ↦ rfl]
    abel
  -- At the first index, `x` agrees with its approximation through a finite quotient.
  have hx : x = M.obj.map (S.approx 0).op x := by
    have := congrArg (M.obj.map (sequenceHead S).op) hy0
    rw [map_zero, map_sub, LightCondMod.map_map, LightCondMod.map_map, sub_eq_zero] at this
    rw [show sequenceHead S ≫ snd liftedSequence.{u} S = 𝟙 S from
        ConcreteCategory.hom_ext _ _ fun s ↦ by simp [sequenceHead_apply],
      show sequenceHead S ≫ A = S.approx 0 from
        ConcreteCategory.hom_ext _ _ fun s ↦ by simp [A, sequenceHead_apply]] at this
    simpa using this.symm
  obtain ⟨g, hg⟩ := S.exists_approx_eq_proj_comp 0
  rw [hx, hg, op_comp, Functor.map_comp, ModuleCat.comp_apply,
    eq_zero_of_finite (eq_zero_of_point h) (M.obj.map g.op x), map_zero]

/-- A light solid module admitting no nonzero map from the null-sequence module is zero. -/
theorem IsLightSolid.isZero_of_forall_nullSeq_hom_eq_zero (hM : IsLightSolid M)
    (h : ∀ f : nullSeq R ⟶ M, f = 0) : IsZero M := by
  have hx (S : LightProfinite.{u}) (x : M.obj.obj (op S)) : x = 0 :=
    eq_zero_of_isLightSolid hM (fun _ ↦ eq_zero_of_map_inftyPoint_eq_zero h) x
  refine IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ _) M
    (Functor.isZero _ fun S ↦ ?_)
  exact ModuleCat.isZero_iff_subsingleton.mpr
    ⟨fun x y ↦ (hx S.unop x).trans (hx S.unop y).symm⟩

/-- A projective light solid module that corepresents maps out of the null-sequence module is a
separator of light solid modules. -/
private lemma isSeparator_of_corepresentableBy {G : (IsLightSolid (R := R)).FullSubcategory}
    [Projective G]
    (e : ((IsLightSolid (R := R)).ι ⋙ coyoneda.obj (op (nullSeq R))).CorepresentableBy G) :
    IsSeparator G := by
  refine (Preadditive.isSeparator_iff G).mpr fun X Y f hf ↦ ?_
  -- Every map from `G` to the image of `f` lifts to `X`, so it vanishes after the inclusion of
  -- the image. Hence every map from the null-sequence module to the image vanishes.
  have hI : IsZero (Abelian.image f) := by
    refine IsZero.of_full_of_faithful_of_isZero (IsLightSolid (R := R)).ι _
      ((Abelian.image f).property.isZero_of_forall_nullSeq_hom_eq_zero fun g ↦ ?_)
    have hg : e.homEquiv.symm g = 0 := by
      rw [← cancel_mono (Abelian.image.ι f), zero_comp,
        ← Projective.factorThru_comp (e.homEquiv.symm g) (Abelian.factorThruImage f),
        Category.assoc, Abelian.image.fac, hf]
    rw [← e.homEquiv.apply_symm_apply g, hg, ← comp_zero (f := 𝟙 G) (Z := Abelian.image f),
      e.homEquiv_comp]
    simp
  rw [← Abelian.image.fac f, hI.eq_of_src (Abelian.image.ι f) 0, comp_zero]

/-- The light solidification of the null-sequence module is a separator of light solid modules,
for every commutative ring `R`. -/
theorem isSeparator_leftAdjoint_obj_nullSeq :
    IsSeparator ((IsLightSolid (R := R)).ι.leftAdjoint.obj (nullSeq R)) :=
  have : Projective ((IsLightSolid (R := R)).ι.leftAdjoint.obj (nullSeq R)) :=
    (Adjunction.ofIsRightAdjoint _).map_projective _ inferInstance
  isSeparator_of_corepresentableBy ((Adjunction.ofIsRightAdjoint _).corepresentableBy (nullSeq R))

/-- For a quotient `R` of `ℤ`, the countable product `∏_ℕ R` of discrete copies of `R` is a
separator of light solid modules. -/
theorem isSeparator_lightSolidPi (hR : Function.Surjective (Int.cast : ℤ → R)) :
    IsSeparator (lightSolidPi R) :=
  have := projective_lightSolidPi hR
  isSeparator_of_corepresentableBy (lightSolidPiCorepresentableBy hR)

end TauCeti
