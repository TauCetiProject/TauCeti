/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import TauCeti.Condensed.Light.Free
public import TauCeti.Condensed.Light.LocallyConstant
public import TauCeti.Topology.Category.LightProfinite.AsLimit

/-!
# Measures on a light profinite set

Let `S` be a light profinite set, written as the sequential limit of its finite quotients
`S_n` (Mathlib's `LightProfinite.fintypeDiagram`). The light condensed module of `R`-valued
measures on `S` is the limit `lim_n R[S_n]` of the discrete free modules on the finite quotients
(`TauCeti.lightMeasures R S`). Every point of `S` is a measure, its Dirac measure: this is the
natural map `TauCeti.lightMeasuresUnit R S : R[S] ⟶ lim_n R[S_n]` from the free light condensed
module.

The measures form a countable product of discrete copies of `R`
(`TauCeti.exists_lightMeasures_iso_pi`). To see this, choose finite sets of points
`P_0 ⊆ P_1 ⊆ ⋯` of `S` such that `P_n` maps bijectively onto `S_n`: enlarge `P_n` by one lift
of each point of `S_{n+1}` not yet hit. A point `x` which enters at level `n + 1` has a parent
`x'` in `P_n` with the same image in `S_n`, and contributes the measure `δ_x - δ_{x'}`; a point
of `P_0` contributes `δ_x`. At level `n` these measures form a basis of `R[S_n]`, triangular
with respect to the coefficients at the points `x` of `P_n`. Taking these coefficients
identifies `lim_n R[S_n]` with `∏_J R`, where `J = ⋃_n P_n` is countable, and infinite when `S`
is infinite.

For `R = ℤ` this is the module `lim_n ℤ[S_n] ≅ ∏_J ℤ` which Rodríguez Camargo, *Notes on Solid
Geometry*, [Theorem 3.2.4](https://arxiv.org/abs/2603.03012v1), identifies with the free light
solid module `ℤ■[S]` on `S`; Clausen–Scholze, *Lectures on Condensed Mathematics*, Lecture V,
treat the analogous limit for profinite sets. That non-light analogue, where the limit runs over
all finite quotients and the product decomposition uses Nöbeling's theorem, is
`TauCeti.exists_profiniteSolid_iso_pi` in `TauCeti.Condensed.Solid.Free`; in the light setting
the sequential presentation supplies the basis directly.
-/

public section

universe u

open CategoryTheory Limits LightCondensed Opposite

namespace TauCeti

section Lifts

/-! ### Nested lifts of the finite quotients -/

variable {S : LightProfinite.{u}}

private lemma pr_eq_of_le {x y : S} {n m : ℕ} (h : n ≤ m)
    (hxy : S.fintypeProj m x = S.fintypeProj m y) : S.fintypeProj n x = S.fintypeProj n y :=
  LightProfinite.proj_eq_of_le h hxy

/-- The finite quotients of `S` jointly separate its points. -/
private lemma eq_of_forall_pr_eq {x y : S} (h : ∀ n, S.fintypeProj n x = S.fintypeProj n y) :
    x = y :=
  LightProfinite.eq_of_forall_proj_eq h

/-- A set of points on which the projection to `S_n` is injective extends to one mapping
bijectively onto `S_{n+1}`. -/
private lemma exists_bijOn_pr_succ {n : ℕ} {s : Set S} (hs : Set.InjOn (S.fintypeProj n) s) :
    ∃ s', s ⊆ s' ∧ Set.BijOn (S.fintypeProj (n + 1)) s' Set.univ :=
  have hinj : Set.InjOn (S.fintypeProj (n + 1)) s := fun _ hx _ hy h ↦
    hs hx hy (pr_eq_of_le n.le_succ h)
  hinj.bijOn_image.exists_extend (Set.subset_univ _) (S.fintypeProj_surjective (n + 1)).range_eq.ge

variable (S) in
/-- Nested sets of points of `S`, the `n`th mapping bijectively onto `S_n`. -/
private noncomputable def bijOnSet : (n : ℕ) → {s : Set S // Set.BijOn (S.fintypeProj n) s Set.univ}
  | 0 =>
    have h := (Set.surjOn_univ.mpr (S.fintypeProj_surjective 0)).exists_bijOn_subset
    ⟨h.choose, h.choose_spec.2⟩
  | n + 1 =>
    have h := exists_bijOn_pr_succ (bijOnSet n).property.injOn
    ⟨h.choose, h.choose_spec.2⟩

variable (S) in
/-- Nested finite sets of points of `S`, the `n`th mapping bijectively onto `S_n`. -/
private noncomputable def liftSet (n : ℕ) : Finset S :=
  ((bijOnSet S n).property.finite_iff_finite.mpr Set.finite_univ).toFinset

private lemma bijOn_pr_liftSet (n : ℕ) :
    Set.BijOn (S.fintypeProj n) (liftSet S n : Set S) Set.univ := by
  simpa only [liftSet, Set.Finite.coe_toFinset] using (bijOnSet S n).property

private lemma liftSet_subset_succ (n : ℕ) : liftSet S n ⊆ liftSet S (n + 1) :=
  -- `bijOnSet S (n + 1)` is by definition the extension chosen from `exists_bijOn_pr_succ`.
  Set.Finite.toFinset_subset_toFinset.mpr
    (exists_bijOn_pr_succ (bijOnSet S n).property.injOn).choose_spec.1

private lemma liftSet_mono : Monotone (liftSet S) :=
  monotone_nat_of_le_succ liftSet_subset_succ

private lemma exists_mem_liftSet_pr_eq (n : ℕ) (t : S.fintypeDiagram.obj (op n)) :
    ∃ x ∈ liftSet S n, S.fintypeProj n x = t :=
  (bijOn_pr_liftSet n).surjOn (Set.mem_univ t)

private lemma injOn_pr_liftSet (n : ℕ) : Set.InjOn (S.fintypeProj n) (liftSet S n : Set S) :=
  (bijOn_pr_liftSet n).injOn

/-- The first index at which a point enters the nested lift sets. -/
private noncomputable def liftLevel (x : S) : ℕ := sInf {n | x ∈ liftSet S n}

private lemma liftLevel_le {x : S} {n : ℕ} (hx : x ∈ liftSet S n) : liftLevel x ≤ n :=
  Nat.sInf_le hx

private lemma mem_liftSet_liftLevel {x : S} {n : ℕ} (hx : x ∈ liftSet S n) :
    x ∈ liftSet S (liftLevel x) :=
  Nat.sInf_mem (s := {n | x ∈ liftSet S n}) ⟨n, hx⟩

private lemma mem_liftSet_iff {x : S} {m : ℕ} (hx : x ∈ liftSet S m) (n : ℕ) :
    x ∈ liftSet S n ↔ liftLevel x ≤ n :=
  ⟨liftLevel_le, fun h ↦ liftSet_mono h (mem_liftSet_liftLevel hx)⟩

open Classical in
private lemma liftLevel_of_mem_sdiff {x : S} {n : ℕ}
    (hx : x ∈ liftSet S (n + 1) \ liftSet S n) : liftLevel x = n + 1 := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hx
  have := liftLevel_le h₁
  rw [mem_liftSet_iff h₁] at h₂
  omega

/-- The point of the previous lift set with the same image one level below. -/
private noncomputable def liftParent (x : S) : S :=
  (exists_mem_liftSet_pr_eq (liftLevel x - 1) (S.fintypeProj (liftLevel x - 1) x)).choose

private lemma liftParent_mem (x : S) : liftParent x ∈ liftSet S (liftLevel x - 1) :=
  (exists_mem_liftSet_pr_eq _ _).choose_spec.1

private lemma pr_liftParent (x : S) :
    S.fintypeProj (liftLevel x - 1) (liftParent x) = S.fintypeProj (liftLevel x - 1) x :=
  (exists_mem_liftSet_pr_eq _ _).choose_spec.2

/-- Transition maps carry the image of a finitely supported function on `S` at one level to its
image at a lower level. -/
private lemma mapDomain_map_mapDomain_pr {M : Type*} [AddCommMonoid M] {n m : ℕᵒᵖ} (f : n ⟶ m)
    (v : S →₀ M) :
    Finsupp.mapDomain (S.fintypeDiagram.map f) (Finsupp.mapDomain (S.fintypeProj n.unop) v) =
      Finsupp.mapDomain (S.fintypeProj m.unop) v := by
  rw [← Finsupp.mapDomain_comp]
  exact congrArg (Finsupp.mapDomain · v) (funext (LightProfinite.fintypeDiagram_map_fintypeProj f))

variable (R : Type*) [Ring R]

/-- The measure `δ_x - δ_{parent x}` contributed by a point `x`, or `δ_x` at level zero. -/
private noncomputable def liftVec (x : S) : S →₀ R :=
  Finsupp.single x 1 - if liftLevel x = 0 then 0 else Finsupp.single (liftParent x) 1

/-- Below its level, the measure contributed by a point vanishes. -/
private lemma mapDomain_pr_liftVec_of_lt {x : S} {n : ℕ} (hn : n < liftLevel x) :
    Finsupp.mapDomain (S.fintypeProj n) (liftVec R x) = 0 := by
  rw [liftVec, ite_eq_right (by omega), Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, pr_eq_of_le (by omega) (pr_liftParent x).symm, sub_self]

open Classical in
/-- The measures contributed by the points of a lift set are triangular with respect to the
coefficients at these points. -/
private lemma mapDomain_pr_liftVec_apply {x y : S} {m : ℕ} (hx : x ∈ liftSet S m)
    (hy : y ∈ liftSet S m) (hxy : liftLevel x ≤ liftLevel y) :
    Finsupp.mapDomain (S.fintypeProj (liftLevel y)) (liftVec R x) (S.fintypeProj (liftLevel y) y) =
      if x = y then 1 else 0 := by
  have hy' := mem_liftSet_liftLevel hy
  have hx' : x ∈ liftSet S (liftLevel y) := liftSet_mono hxy (mem_liftSet_liftLevel hx)
  have hinj := injOn_pr_liftSet (S := S) (liftLevel y)
  have h₁ : (S.fintypeProj (liftLevel y) y = S.fintypeProj (liftLevel y) x) ↔ x = y :=
    ⟨fun h ↦ hinj hx' hy' h.symm, fun h ↦ h ▸ rfl⟩
  rw [liftVec, Finsupp.mapDomain_sub, Finsupp.mapDomain_single, sub_apply,
    Finsupp.single_apply, if_congr h₁ rfl rfl]
  by_cases h₀ : liftLevel x = 0
  · simp [h₀]
  have hp : liftParent x ∈ liftSet S (liftLevel y) :=
    liftSet_mono (by omega) (liftParent_mem x)
  have hpar : S.fintypeProj (liftLevel y) y ≠ S.fintypeProj (liftLevel y) (liftParent x) :=
    fun h ↦ by
      have := liftLevel_le (hinj hp hy' h.symm ▸ liftParent_mem x)
      omega
  simp [h₀, hpar]

open Classical in
/-- The measures contributed by the points of `P_n` lying over a point `w ∈ P_n`, at their own
levels, telescope to `δ_w`. -/
private lemma sum_liftVec_filter (n : ℕ) {w : S} (hw : w ∈ liftSet S n) :
    ∑ x ∈ (liftSet S n).filter
        (fun x ↦ S.fintypeProj (liftLevel x) x = S.fintypeProj (liftLevel x) w),
      liftVec R x = Finsupp.single w 1 := by
  induction n generalizing w with
  | zero =>
    have h : (liftSet S 0).filter
        (fun x ↦ S.fintypeProj (liftLevel x) x = S.fintypeProj (liftLevel x) w) = {w} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hx, h⟩ ↦ ?_, by rintro rfl; exact ⟨hw, rfl⟩⟩
      rw [Nat.le_zero.mp (liftLevel_le hx)] at h
      exact injOn_pr_liftSet 0 hx hw h
    simp [h, liftVec, Nat.le_zero.mp (liftLevel_le hw)]
  | succ n ih =>
    rw [Finset.sum_filter, ← Finset.sum_sdiff (liftSet_subset_succ n)]
    by_cases hwn : w ∈ liftSet S n
    · -- No point entering at level `n + 1` lies over `w`.
      rw [← Finset.sum_filter (s := liftSet S n), ih hwn, Finset.sum_eq_zero, zero_add]
      intro x hx
      refine ite_eq_right_iff.mpr fun h ↦ ?_
      rw [liftLevel_of_mem_sdiff hx] at h
      exact absurd (injOn_pr_liftSet (n + 1) (Finset.mem_sdiff.mp hx).1
        (liftSet_subset_succ n hwn) h ▸ hwn) (Finset.mem_sdiff.mp hx).2
    · -- `w` enters at level `n + 1`, and the older points over it are those over its parent.
      have hw' : w ∈ liftSet S (n + 1) \ liftSet S n := Finset.mem_sdiff.mpr ⟨hw, hwn⟩
      have hlw := liftLevel_of_mem_sdiff hw'
      have hp : liftParent w ∈ liftSet S n := by
        simpa [hlw] using liftParent_mem w
      have hpw : S.fintypeProj n (liftParent w) = S.fintypeProj n w := by
        have := pr_liftParent w
        rwa [hlw, Nat.add_sub_cancel] at this
      have hold : ∑ x ∈ liftSet S n,
          (if S.fintypeProj (liftLevel x) x = S.fintypeProj (liftLevel x) w then liftVec R x
            else 0) =
          ∑ x ∈ liftSet S n,
            (if S.fintypeProj (liftLevel x) x = S.fintypeProj (liftLevel x) (liftParent w)
              then liftVec R x else 0) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [pr_eq_of_le (liftLevel_le hx) hpw]
      rw [hold, ← Finset.sum_filter (s := liftSet S n), ih hp, Finset.sum_eq_single w]
      · simp only [↓reduceIte, liftVec, show liftLevel w ≠ 0 by omega]
        abel
      · intro x hx hxw
        refine ite_eq_right_iff.mpr fun h ↦ ?_
        rw [liftLevel_of_mem_sdiff hx] at h
        exact absurd (injOn_pr_liftSet (n + 1) (Finset.mem_sdiff.mp hx).1 hw h) hxw
      · exact fun h ↦ absurd hw' h

end Lifts

variable (R : Type u) [Ring R] (S : LightProfinite.{u})

/-- The tower `n ↦ R[S_n]` of discrete free modules on the finite quotients of `S`. It is the
composite `S.fintypeDiagram ⋙ FintypeCat.incl ⋙ ModuleCat.free R ⋙
LightCondMod.LocallyConstant.functor R`, whose functoriality it reuses; its objects and maps are
spelled out so that they unfold reducibly to `R[S_n]` and `Finsupp.lmapDomain`. -/
noncomputable abbrev lightMeasuresDiagram : ℕᵒᵖ ⥤ LightCondMod.{u} R where
  obj n := (LightCondMod.LocallyConstant.functor R).obj
    (ModuleCat.of R (S.fintypeDiagram.obj n →₀ R))
  map f := (LightCondMod.LocallyConstant.functor R).map
    (ModuleCat.ofHom (Finsupp.lmapDomain R R (S.fintypeDiagram.map f)))
  map_id :=
    (S.fintypeDiagram ⋙ FintypeCat.incl ⋙ ModuleCat.free R ⋙
      LightCondMod.LocallyConstant.functor R).map_id
  map_comp :=
    (S.fintypeDiagram ⋙ FintypeCat.incl ⋙ ModuleCat.free R ⋙
      LightCondMod.LocallyConstant.functor R).map_comp

/-- The light condensed module `lim_n R[S_n]` of `R`-valued measures on a light profinite set
`S`, the limit of the discrete free modules on its finite quotients. -/
noncomputable abbrev lightMeasures : LightCondMod.{u} R :=
  limit (lightMeasuresDiagram R S)

section Unit

attribute [local instance] FintypeCat.botTopology FintypeCat.discreteTopology in
/-- The locally constant function `x ↦ δ_{x_n}` on `S`, valued in `R[S_n]`. -/
private noncomputable def diracLevel (n : ℕ) :
    LocallyConstant S (S.fintypeDiagram.obj (op n) →₀ R) where
  toFun x := Finsupp.single (S.fintypeProj n x) 1
  isLocallyConstant :=
    ((IsLocallyConstant.iff_continuous (S.fintypeProj n)).mpr
      (S.proj n).hom.hom.continuous).comp fun t ↦ Finsupp.single t 1

/-- The Dirac measures: the map `R[S] ⟶ lim_n R[S_n]` sending a point to its Dirac measure. -/
noncomputable def lightMeasuresUnit : (free R).obj S.toCondensed ⟶ lightMeasures R S :=
  limit.lift (lightMeasuresDiagram R S)
    { pt := (free R).obj S.toCondensed
      π :=
        { app n := S.freeModuleHomEquiv.symm
            (((ModuleCat.of R _).lightLocallyConstantSectionsEquiv S).symm
              (diracLevel R S n.unop))
          naturality {n m} f := by
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.id_comp, ← LightProfinite.freeModuleHomEquiv_symm_postcomp]
            congr 1
            apply ((ModuleCat.of R _).lightLocallyConstantSectionsEquiv S).injective
            ext x : 1
            rw [ModuleCat.lightLocallyConstantSectionsEquiv_map_app_apply]
            simp [diracLevel, LightProfinite.fintypeDiagram_map_fintypeProj f x] } }

/-- At level `n`, the Dirac measure of a point `x` of `S` is the basis vector of `R[S_n]` at
the image of `x` in `S_n`. -/
@[simp]
lemma lightMeasuresUnit_π_apply (n : ℕ) (x : S) :
    (ModuleCat.of R _).lightLocallyConstantSectionsEquiv S
      ((limit.π (lightMeasuresDiagram R S) (op n)).hom.app (op S)
        (S.freeModuleHomEquiv (lightMeasuresUnit R S))) x =
        Finsupp.single (S.fintypeProj n x) 1 := by
  rw [← LightProfinite.freeModuleHomEquiv_postcomp, lightMeasuresUnit, limit.lift_π]
  dsimp only
  rw [AddEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  -- `diracLevel` is the basis vector at `S.fintypeProj n x` by definition.
  rfl

end Unit

section Product

local notation "D" => LightCondMod.LocallyConstant.functor R

/-- The chosen points of `S`, those lying in some lift set. -/
private abbrev Pts : Type u := ↥(⋃ n, (liftSet S n : Set S))

private lemma countable_pts : Countable (Pts S) :=
  (Set.countable_iUnion fun n ↦ (liftSet S n).countable_toSet).to_subtype

/-- If `S` is infinite, so is the set of chosen points: were it finite, it would lie in a single
lift set `P_N`, and every point of `S` would agree at all levels with a point of `P_N`. -/
private lemma infinite_pts [Infinite S] : Infinite (Pts S) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  obtain ⟨N, hN⟩ := (Set.finite_range fun x : Pts S ↦ liftLevel x.val).bddAbove
  have hsub {n : ℕ} {x : S} (hx : x ∈ liftSet S n) : x ∈ liftSet S N :=
    (mem_liftSet_iff hx N).mpr (hN ⟨⟨x, Set.mem_iUnion.mpr ⟨n, hx⟩⟩, rfl⟩)
  refine (liftSet S N).finite_toSet.not_infinite (Set.infinite_univ_iff.mpr ‹_› |>.mono ?_)
  intro x _
  obtain ⟨q, hq, hqx⟩ := exists_mem_liftSet_pr_eq N (S.fintypeProj N x)
  suffices x = q from this ▸ hq
  refine eq_of_forall_pr_eq fun n ↦ ?_
  rcases le_total n N with h | h
  · exact pr_eq_of_le h hqx.symm
  · obtain ⟨q', hq', hq'x⟩ := exists_mem_liftSet_pr_eq n (S.fintypeProj n x)
    rw [← hq'x, injOn_pr_liftSet N (hsub hq') hq (pr_eq_of_le h hq'x |>.trans hqx.symm)]

open Classical in
/-- The finite set of chosen points of level at most `n`. -/
private noncomputable def ptsUpTo (n : ℕ) : Finset (Pts S) :=
  (liftSet S n).subtype _

private lemma mem_ptsUpTo {n : ℕ} {x : Pts S} : x ∈ ptsUpTo S n ↔ x.val ∈ liftSet S n := by
  classical
  exact Finset.mem_subtype

private lemma mem_liftSet_of_pts (x : Pts S) : x.val ∈ liftSet S (liftLevel x.val) := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp x.property
  exact mem_liftSet_liftLevel hn

/-- The summand of `ofPi` at a chosen point, at level `n`. -/
private noncomputable def ofPiTerm (n : ℕ) (x : Pts S) :
    (∏ᶜ fun _ : Pts S ↦ (D).obj (ModuleCat.of R R)) ⟶ (lightMeasuresDiagram R S).obj (op n) :=
  Pi.π _ x ≫ (D).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R _
    (Finsupp.mapDomain (S.fintypeProj n) (liftVec R x.val))))

private lemma ofPiTerm_eq_zero {n : ℕ} {x : Pts S} (hx : n < liftLevel x.val) :
    ofPiTerm R S n x = 0 := by
  simp [ofPiTerm, mapDomain_pr_liftVec_of_lt R hx]

/-- The level-`n` component of `ofPi`: the sum of the chosen measures of level at most `n`. -/
private noncomputable def ofPiπ (n : ℕ) :
    (∏ᶜ fun _ : Pts S ↦ (D).obj (ModuleCat.of R R)) ⟶ (lightMeasuresDiagram R S).obj (op n) :=
  ∑ x ∈ ptsUpTo S n, ofPiTerm R S n x

private lemma ofPiπ_eq {n m : ℕ} (h : n ≤ m) :
    ofPiπ R S n = ∑ x ∈ ptsUpTo S m, ofPiTerm R S n x := by
  refine Finset.sum_subset (fun x hx ↦ (mem_ptsUpTo S).mpr
    (liftSet_mono h ((mem_ptsUpTo S).mp hx))) fun x hxm hxn ↦ ofPiTerm_eq_zero R S ?_
  rw [mem_ptsUpTo, mem_liftSet_iff ((mem_ptsUpTo S).mp hxm)] at hxn
  omega

private lemma ofPiTerm_comp_map {n m : ℕᵒᵖ} (f : n ⟶ m) (x : Pts S) :
    ofPiTerm R S n.unop x ≫ (lightMeasuresDiagram R S).map f = ofPiTerm R S m.unop x := by
  rw [ofPiTerm, ofPiTerm, Category.assoc, ← Functor.map_comp, ← ModuleCat.ofHom_comp,
    LinearMap.comp_toSpanSingleton, Finsupp.lmapDomain_apply, mapDomain_map_mapDomain_pr]

/-- The map from `∏_J R` to the measures, sending the unit vector at a chosen point to the
measure it contributes. -/
private noncomputable def ofPi : (∏ᶜ fun _ : Pts S ↦ (D).obj (ModuleCat.of R R)) ⟶
    lightMeasures R S :=
  limit.lift (lightMeasuresDiagram R S)
    { pt := ∏ᶜ fun _ : Pts S ↦ (D).obj (ModuleCat.of R R)
      π :=
        { app n := ofPiπ R S n.unop
          naturality {n m} f := by
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
            conv_rhs => rw [ofPiπ]
            rw [Category.id_comp, Preadditive.sum_comp,
              Finset.sum_congr rfl fun x _ ↦ ofPiTerm_comp_map R S f x,
              ← ofPiπ_eq R S (leOfHom f.unop)] } }

/-- The map from the measures to `∏_J R`, taking the coefficient of each chosen point at its
level. -/
private noncomputable def toPi : lightMeasures R S ⟶
    ∏ᶜ fun _ : Pts S ↦ (D).obj (ModuleCat.of R R) :=
  Pi.lift fun x ↦ limit.π (lightMeasuresDiagram R S) (op (liftLevel x.val)) ≫
    (D).map (ModuleCat.ofHom (FunLike.evalLinearMap R
      (S.fintypeDiagram.obj (op (liftLevel x.val)) →₀ R) (S.fintypeProj (liftLevel x.val) x.val)))

private lemma liftLevel_le_of_mem_ptsUpTo {n : ℕ} {x : Pts S} (hx : x ∈ ptsUpTo S n) :
    liftLevel x.val ≤ n :=
  liftLevel_le ((mem_ptsUpTo S).mp hx)

/-- The coefficient of a chosen point of level at most `n` in an element of `R[S_n]`: the
coefficient at the image of the point in its own level. -/
private noncomputable def coeff (n : ℕ) (x : ptsUpTo S n) :
    (S.fintypeDiagram.obj (op n) →₀ R) →ₗ[R] R :=
  FunLike.evalLinearMap R (S.fintypeDiagram.obj (op (liftLevel x.val.val)) →₀ R)
    (S.fintypeProj (liftLevel x.val.val) x.val.val) ∘ₗ
    Finsupp.lmapDomain R R
      (S.fintypeDiagram.map (homOfLE (liftLevel_le_of_mem_ptsUpTo S x.property)).op)

/-- Summing over the chosen points of level at most `n` is summing over the lift set `P_n`. -/
private lemma sum_attach_ptsUpTo {M : Type*} [AddCommMonoid M] (n : ℕ) (f : S → M) :
    ∑ x ∈ (ptsUpTo S n).attach, f x.val.val = ∑ x ∈ liftSet S n, f x := by
  classical
  rw [Finset.sum_attach (ptsUpTo S n) fun x ↦ f x.val, ptsUpTo,
    Finset.sum_subtype_of_mem f fun x hx ↦ Set.mem_iUnion.mpr ⟨n, hx⟩]

/-- Every element of `R[S_n]` is the sum of the measures contributed by the chosen points of
level at most `n`, weighted by its coefficients at these points. -/
private lemma sum_toSpanSingleton_comp_coeff (n : ℕ) :
    ∑ x ∈ (ptsUpTo S n).attach, LinearMap.toSpanSingleton R _
      (Finsupp.mapDomain (S.fintypeProj n) (liftVec R x.val.val)) ∘ₗ coeff R S n x =
        LinearMap.id := by
  classical
  refine Finsupp.lhom_ext fun u b ↦ ?_
  obtain ⟨w, hw, rfl⟩ := exists_mem_liftSet_pr_eq n u
  have hcoeff (x : ptsUpTo S n) : coeff R S n x (Finsupp.single (S.fintypeProj n w) b) =
      if S.fintypeProj (liftLevel x.val.val) x.val.val = S.fintypeProj (liftLevel x.val.val) w
        then b else 0 := by
    simp only [coeff, LinearMap.coe_comp, Function.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, FunLike.evalLinearMap_apply, Finsupp.single_apply]
    rw [LightProfinite.fintypeDiagram_map_fintypeProj
      (homOfLE (liftLevel_le_of_mem_ptsUpTo S x.property)).op w]
  simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.toSpanSingleton_apply, hcoeff, ite_smul, zero_smul, LinearMap.id_apply]
  have h := sum_liftVec_filter R n hw
  rw [Finset.sum_filter, ← sum_attach_ptsUpTo] at h
  rw [← Finsupp.smul_single_one, ← Finsupp.mapDomain_single (f := S.fintypeProj n), ← h,
    Finsupp.mapDomain_finsetSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

private lemma toPi_ofPi : toPi R S ≫ ofPi R S = 𝟙 _ := by
  refine limit.hom_ext fun n ↦ ?_
  induction n with | op n
  rw [Category.assoc, ofPi, limit.lift_π, Category.id_comp]
  dsimp only
  rw [ofPiπ, Preadditive.comp_sum, ← Finset.sum_attach]
  -- Each coefficient of a chosen point factors through the level-`n` projection.
  have hterm (x : ptsUpTo S n) : toPi R S ≫ ofPiTerm R S n x.val =
      limit.π (lightMeasuresDiagram R S) (op n) ≫ (D).map (ModuleCat.ofHom
        (LinearMap.toSpanSingleton R _
            (Finsupp.mapDomain (S.fintypeProj n) (liftVec R x.val.val)) ∘ₗ coeff R S n x)) := by
    rw [ofPiTerm, toPi, Pi.lift_comp_π_assoc, ← limit.w (lightMeasuresDiagram R S)
      (homOfLE (liftLevel_le_of_mem_ptsUpTo S x.property)).op, Category.assoc, Category.assoc]
    dsimp only [lightMeasuresDiagram]
    rw [← Functor.map_comp, ← Functor.map_comp, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
      coeff, LinearMap.comp_assoc]
  have hsum : (∑ x ∈ (ptsUpTo S n).attach, ModuleCat.ofHom
      (LinearMap.toSpanSingleton R _ (Finsupp.mapDomain (S.fintypeProj n) (liftVec R x.val.val)) ∘ₗ
        coeff R S n x)) = 𝟙 _ := by
    ext1
    rw [ModuleCat.hom_sum, ModuleCat.hom_id]
    simp only [ModuleCat.hom_ofHom]
    exact sum_toSpanSingleton_comp_coeff R S n
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Preadditive.comp_sum, ← Functor.map_sum, hsum,
    CategoryTheory.Functor.map_id, Category.comp_id]

open Classical in
/-- At the level of a chosen point `y`, the coefficient at `y` of the measure contributed by a
chosen point `x` is `1` if `x = y` and `0` otherwise. -/
private lemma ofPiTerm_comp_eval (x y : Pts S) :
    ofPiTerm R S (liftLevel y.val) x ≫ (D).map (ModuleCat.ofHom (FunLike.evalLinearMap R
      (S.fintypeDiagram.obj (op (liftLevel y.val)) →₀ R) (S.fintypeProj (liftLevel y.val) y.val))) =
      Pi.π _ x ≫ (D).map (ModuleCat.ofHom
        (LinearMap.toSpanSingleton R R (if x = y then 1 else 0))) := by
  rcases le_or_gt (liftLevel x.val) (liftLevel y.val) with hxy | hxy
  · rw [ofPiTerm, Category.assoc, ← Functor.map_comp, ← ModuleCat.ofHom_comp,
      LinearMap.comp_toSpanSingleton, FunLike.evalLinearMap_apply,
      mapDomain_pr_liftVec_apply R (liftSet_mono hxy (mem_liftSet_of_pts S x))
        (mem_liftSet_of_pts S y) hxy]
    simp only [Subtype.ext_iff]
  · -- Below its level, the measure contributed by `x` vanishes, and `x ≠ y`.
    have hne : x ≠ y := fun h ↦ (h ▸ hxy).false
    simp [ofPiTerm_eq_zero R S hxy, hne]

private lemma ofPi_toPi : ofPi R S ≫ toPi R S = 𝟙 _ := by
  refine Pi.hom_ext _ _ fun y ↦ ?_
  rw [Category.assoc, toPi, Pi.lift_comp_π, Category.id_comp, ← Category.assoc, ofPi,
    limit.lift_π]
  dsimp only
  rw [ofPiπ, Preadditive.sum_comp, Finset.sum_eq_single y]
  · rw [ofPiTerm_comp_eval, ite_eq_left rfl,
      show LinearMap.toSpanSingleton R R 1 = LinearMap.id from LinearMap.ext_ring (one_smul R 1),
      ModuleCat.ofHom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  · intro x _ hxy
    simp [ofPiTerm_comp_eval, hxy]
  · exact fun h ↦ absurd ((mem_ptsUpTo S).mpr (mem_liftSet_of_pts S y)) h

/-- The light condensed module of measures on a light profinite set `S` is a countable product
`∏_J R` of discrete copies of `R`, with `J` infinite when `S` is. -/
theorem exists_lightMeasures_iso_pi :
    ∃ J : Type u, Countable J ∧ (Infinite S → Infinite J) ∧ Nonempty (lightMeasures R S ≅
      ∏ᶜ fun _ : J ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) :=
  ⟨Pts S, countable_pts S, fun _ ↦ infinite_pts S,
    ⟨⟨toPi R S, ofPi R S, toPi_ofPi R S, ofPi_toPi R S⟩⟩⟩

end Product

end TauCeti
