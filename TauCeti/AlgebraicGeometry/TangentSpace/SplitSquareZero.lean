/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.CategoryTheory.Comma.Over

/-!
# Spectra of split square-zero extensions

Linear maps act contravariantly on the spectra of split square-zero extensions. Maps out of the
spectrum associated to a direct sum are determined by their restrictions to the two summands.
This lets one compute the effect of group operations on first-order points.

Over a base scheme `S` and `s : Spec B ⟶ S`, the map of `c • id` moved along `s` is the
substitution `ε ↦ c ε` of `B[ε]` (`TauCeti.AlgebraicGeometry.dualNumberScale`), an endomorphism
of `Spec B[ε]` over `S`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (K : Type u) [CommRing K]

/-- The spectrum of the split square-zero extension of `K` by `M`, over `Spec K`. -/
abbrev tangentTest (M : Type u) [AddCommGroup M] [Module K M]
    [Module Kᵐᵒᵖ M] [IsCentralScalar K M] : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (TrivSqZeroExt K M))))

/-- The closed immersion given by projection onto the base of a split square-zero extension. -/
def tangentTestReduction (M : Type u) [AddCommGroup M] [Module K M]
    [Module Kᵐᵒᵖ M] [IsCentralScalar K M] :
    Over.mk (𝟙 (Spec (.of K))) ⟶ tangentTest K M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K M).toRingHom)) (by
    simp only [tangentTest, Over.mk_hom, ← Spec.map_comp, ← Spec.map_id]
    congr 1)

/-- The underlying scheme map is induced by the projection to the base ring. -/
@[simp]
lemma tangentTestReduction_left (M : Type u) [AddCommGroup M] [Module K M]
    [Module Kᵐᵒᵖ M] [IsCentralScalar K M] :
    (tangentTestReduction K M).left =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K M).toRingHom) :=
  (rfl)

/-- The base inclusion in a split square-zero test scheme is a first-order thickening. -/
instance isFirstOrderThickening_tangentTestReduction (M : Type u)
    [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M] :
    IsFirstOrderThickening (tangentTestReduction K M).left := by
  rw [tangentTestReduction_left]
  exact IsFirstOrderThickening.SpecMap_fstHom

variable {K} {M N P : Type u}
  [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
  [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N] [IsCentralScalar K N]
  [AddCommGroup P] [Module K P] [Module Kᵐᵒᵖ P] [IsCentralScalar K P]

/-- The pullback of a split square-zero test scheme along `f` is the corresponding
split square-zero base change of `X`. -/
theorem isPullback_tangentTest {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) :
    IsPullback (pullback.snd (tangentTest K M).hom f) (pullback.fst (tangentTest K M).hom f)
      f (Spec.map (CommRingCat.ofHom (algebraMap K (TrivSqZeroExt K M)))) :=
  (IsPullback.of_hasPullback (tangentTest K M).hom f).flip

/-- Composing a map to the base with the reduction and structural maps recovers that map. -/
theorem comp_tangentTestReduction_left_comp_hom {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) :
    (f ≫ (tangentTestReduction K M).left) ≫ (tangentTest K M).hom = f := by
  rw [Category.assoc, Over.w]
  exact (congrArg (f ≫ ·) (Over.mk_hom (𝟙 (Spec (.of K))))).trans (Category.comp_id f)

/-- The base change of the reduction map is the zero section after identifying the base
change of the identity test with `X`. -/
theorem pullback_map_tangentTestReduction_left {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) :
    ((Over.pullback f).map (tangentTestReduction K M)).left =
      pullback.snd (Over.mk (𝟙 (Spec (.of K)))).hom f ≫
        pullbackSection (tangentTest K M).hom f _ (comp_tangentTestReduction_left_comp_hom f) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackSection_fst, ← Category.assoc]
    have h := (Over.isPullback_pullback_map_left f (tangentTestReduction K M)).w
    let d := (Over.mk (𝟙 (Spec (.of K)))).hom
    have hd : pullback.fst d f ≫ d = pullback.fst d f :=
      (congrArg (pullback.fst d f ≫ ·) (Over.mk_hom (𝟙 (Spec (.of K))))).trans
        (Category.comp_id _)
    exact h.trans (congrArg (· ≫ (tangentTestReduction K M).left)
      (hd.symm.trans pullback.condition))
  · rw [Category.assoc, pullbackSection_snd, Category.comp_id]
    simpa only [Over.pullback_obj_hom, Over.mk_hom] using
      Over.w ((Over.pullback f).map (tangentTestReduction K M))

/-- The projection of the zero section to the test scheme factors through the base. -/
theorem pullbackSection_tangentTestReduction_fst {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) :
    pullbackSection (tangentTest K M).hom f _ (comp_tangentTestReduction_left_comp_hom f) ≫
        pullback.fst (tangentTest K M).hom f =
      f ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K M).toRingHom) :=
  (pullbackSection_fst _ _ _ _).trans (congrArg (f ≫ ·) (tangentTestReduction_left K M))

/-- Contravariant map of split square-zero test schemes induced by a linear map. -/
def tangentTestMap (f : M →ₗ[K] N) : tangentTest K N ⟶ tangentTest K M :=
  (algSpec (.of K)).map (CommAlgCat.ofHom (TrivSqZeroExt.map f)).op

/-- The underlying scheme map is the spectrum of the induced algebra homomorphism. -/
@[simp]
lemma tangentTestMap_left (f : M →ₗ[K] N) :
    (tangentTestMap f).left = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom) :=
  (rfl)

/-- The identity linear map induces the identity of the test scheme. -/
@[simp]
lemma tangentTestMap_id : tangentTestMap (LinearMap.id : M →ₗ[K] M) = 𝟙 _ := by
  ext : 1
  simp [TrivSqZeroExt.map_id]

/-- Composition of linear maps induces composition in the opposite order. -/
@[reassoc (attr := simp)]
lemma tangentTestMap_comp (g : N →ₗ[K] P) (f : M →ₗ[K] N) :
    tangentTestMap g ≫ tangentTestMap f = tangentTestMap (g.comp f) := by
  ext : 1
  simp only [Over.comp_left, tangentTestMap_left, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun a ↦
    DFunLike.congr_fun (TrivSqZeroExt.map_comp_map f g).symm a)

/-- Maps induced by linear maps commute with the inclusions of the base. -/
@[reassoc (attr := simp)]
lemma tangentTestReduction_comp (f : M →ₗ[K] N) :
    tangentTestReduction K N ≫ tangentTestMap f = tangentTestReduction K M := by
  ext : 1
  simp only [Over.comp_left, tangentTestReduction_left, tangentTestMap_left, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun a ↦
    DFunLike.congr_fun (TrivSqZeroExt.fstHom_comp_map f) a)

/-- The reduction `Spec K ⟶ Spec K[M]` is a section of the projection `Spec K[M] ⟶ Spec K`. -/
@[reassoc (attr := simp)]
lemma specMap_fstHom_comp_specMap_inlHom :
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K M : TrivSqZeroExt K M →+* K)) ≫
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K M)) = 𝟙 _ := by
  simpa only [tangentTestReduction_left, AlgHom.toRingHom_eq_coe, Over.mk_hom,
    TrivSqZeroExt.algebraMap_eq_inlHom] using Over.w (tangentTestReduction K M)

/-- The reductions `Spec K ⟶ Spec K[N]` commute with the maps induced by a linear map, on
underlying schemes: the form of `tangentTestReduction_comp` that `simp` reaches through
`Spec.map_comp`. -/
@[reassoc (attr := simp)]
lemma specMap_fstHom_comp_specMap_map (f : M →ₗ[K] N) :
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K N : TrivSqZeroExt K N →+* K)) ≫
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f : TrivSqZeroExt K M →+* TrivSqZeroExt K N)) =
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K M : TrivSqZeroExt K M →+* K)) := by
  simpa only [Over.comp_left, tangentTestReduction_left, tangentTestMap_left,
    AlgHom.toRingHom_eq_coe] using congrArg Over.Hom.left (tangentTestReduction_comp f)

/-- The zero linear map factors through the base of the split thickening. -/
@[simp, reassoc]
lemma tangentTestMap_zero :
    tangentTestMap (0 : M →ₗ[K] N) = toUnit (tangentTest K N) ≫ tangentTestReduction K M := by
  ext : 1
  simp only [Over.comp_left, tangentTestReduction_left, tangentTestMap_left, Over.toUnit_left,
    tangentTest, Over.mk_hom, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl'])
    (by simp [TrivSqZeroExt.algebraMap_eq_inl'])

section DualNumberScale

/-! ### The substitution `ε ↦ c ε` over a base scheme -/

variable {S : Scheme.{u}} {B : CommRingCat.{u}}

/-- The substitution `ε ↦ c ε` of `B[ε]`, as an endomorphism of `Spec B[ε]` over `S` through
`s : Spec B ⟶ S`: the map `tangentTestMap` of `c • id` over `Spec B`, moved along `s`. -/
-- `(Over.map s).obj (tangentTest B B)` is `Over.mk (Spec.map (ofHom (inlHom B B)) ≫ s)` by the
-- definition of `Over.map`, since `algebraMap B B[ε]` is `TrivSqZeroExt.inlHom B B` by definition
-- (`TrivSqZeroExt.algebraMap_eq_inlHom`).
noncomputable def dualNumberScale (s : Spec B ⟶ S) (c : B) :
    Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom B B)) ≫ s) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom B B)) ≫ s) :=
  (Over.map s).map (tangentTestMap (c • LinearMap.id : B →ₗ[B] B))

/-- The underlying morphism of `dualNumberScale s c` is the spectrum of `ε ↦ c ε`. -/
@[simp]
theorem dualNumberScale_left (s : Spec B ⟶ S) (c : B) :
    (dualNumberScale s c).left = Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.map (c • LinearMap.id : B →ₗ[B] B) :
        TrivSqZeroExt B B →+* TrivSqZeroExt B B)) := by
  rw [dualNumberScale, Over.map_map_left, tangentTestMap_left, AlgHom.toRingHom_eq_coe]

/-- The substitution `ε ↦ ε` is the identity. -/
@[simp]
theorem dualNumberScale_one (s : Spec B ⟶ S) : dualNumberScale s 1 = 𝟙 _ := by
  rw [dualNumberScale, one_smul, tangentTestMap_id, CategoryTheory.Functor.map_id]
  -- `(Over.map s).obj (tangentTest B B)` is the source of `dualNumberScale`, as noted above
  rfl

/-- The substitution `ε ↦ 0` factors through the reduction `Spec B ⟶ Spec B[ε]`. -/
@[simp, reassoc]
theorem dualNumberScale_zero (s : Spec B ⟶ S) :
    dualNumberScale s 0 =
      (Over.homMk (V := Over.mk s) (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom B B))) :
        Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom B B)) ≫ s) ⟶ Over.mk s) ≫
      Over.homMk (V := Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom B B)) ≫ s))
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom B B B : TrivSqZeroExt B B →+* B))) (by
          simp) := by
  ext : 1
  simpa only [Over.comp_left, Over.toUnit_left, tangentTestReduction_left, tangentTestMap_left,
    AlgHom.toRingHom_eq_coe, Over.mk_hom, TrivSqZeroExt.algebraMap_eq_inlHom, zero_smul,
    dualNumberScale_left,
    Over.homMk_left] using congrArg Over.Hom.left (tangentTestMap_zero (K := B) (M := B) (N := B))

/-- Substituting `ε ↦ c ε` and then `ε ↦ d ε` is substituting `ε ↦ (c * d) ε`. -/
@[reassoc (attr := simp)]
theorem dualNumberScale_comp_dualNumberScale (s : Spec B ⟶ S) (c d : B) :
    dualNumberScale s c ≫ dualNumberScale s d = dualNumberScale s (c * d) := by
  rw [dualNumberScale, dualNumberScale, dualNumberScale, ← CategoryTheory.Functor.map_comp,
    tangentTestMap_comp, LinearMap.smul_comp, LinearMap.id_comp, smul_smul]

/-- The substitution `ε ↦ c ε` lies over `Spec B`: it commutes with the projection
`Spec B[ε] ⟶ Spec B`. -/
@[reassoc (attr := simp)]
theorem dualNumberScale_comp_homMk_specMap_inlHom (s : Spec B ⟶ S) (c : B) :
    dualNumberScale s c ≫ (Over.homMk (V := Over.mk s)
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom B B))) :
      Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom B B)) ≫ s) ⟶ Over.mk s) =
        Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom B B))) := by
  -- `tangentTestMap (c • id)` lies over `Spec B`
  ext : 1
  simpa only [Over.comp_left, dualNumberScale_left, Over.homMk_left, tangentTestMap_left,
    AlgHom.toRingHom_eq_coe, Over.mk_hom, TrivSqZeroExt.algebraMap_eq_inlHom] using
    Over.w (tangentTestMap (c • LinearMap.id : B →ₗ[B] B))

end DualNumberScale

section Summands

variable {k : Type u} [CommRing k] {L N : Type u}
  [AddCommGroup L] [Module k L] [Module kᵐᵒᵖ L] [IsCentralScalar k L]
  [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]

/-- Two maps out of the split thickening of `Spec k` by `L × N` agree if their
restrictions to both summands agree. -/
lemma tangentTest_hom_ext {X : Over (Spec (.of k))}
    {f g : tangentTest k (L × N) ⟶ X}
    (hfst : tangentTestMap (LinearMap.fst k L N) ≫ f =
      tangentTestMap (LinearMap.fst k L N) ≫ g)
    (hsnd : tangentTestMap (LinearMap.snd k L N) ≫ f =
      tangentTestMap (LinearMap.snd k L N) ≫ g) :
    f = g := by
  -- The disjoint union of the two summands maps epimorphically to the split thickening.
  let p := (TrivSqZeroExt.map (LinearMap.fst k L N)).toRingHom
  let q := (TrivSqZeroExt.map (LinearMap.snd k L N)).toRingHom
  let π := Spec.map (CommRingCat.ofHom (p.prod q))
  have hpq : Function.Injective (p.prod q) := by
    intro a b h
    apply TrivSqZeroExt.ext
    · simpa [p] using congrArg (fun z : TrivSqZeroExt k L × TrivSqZeroExt k N ↦ z.1.fst) h
    · exact Prod.ext
        (by simpa [p] using congrArg (fun z : TrivSqZeroExt k L × TrivSqZeroExt k N ↦ z.1.snd) h)
        (by simpa [q] using congrArg (fun z : TrivSqZeroExt k L × TrivSqZeroExt k N ↦ z.2.snd) h)
  have hleft : Spec.map (CommRingCat.ofHom (RingHom.fst _ _)) ≫ π =
      (tangentTestMap (LinearMap.fst k L N)).left := by
    rw [← Spec.map_comp, tangentTestMap_left]
    rfl
  have hright : Spec.map (CommRingCat.ofHom (RingHom.snd _ _)) ≫ π =
      (tangentTestMap (LinearMap.snd k L N)).left := by
    rw [← Spec.map_comp, tangentTestMap_left]
    rfl
  let i := (tangentTestReduction k L).left ≫
    Spec.map (CommRingCat.ofHom (RingHom.fst (TrivSqZeroExt k L) (TrivSqZeroExt k N)))
  have : Surjective (i ≫ π) := by
    dsimp only [i]
    rw [Category.assoc, hleft, ← Over.comp_left, tangentTestReduction_comp]
    infer_instance
  have : Surjective π := Surjective.of_comp i π
  have : IsSchemeTheoreticallyDominant π := (isSchemeTheoreticallyDominant_SpecMap_iff _).2 hpq
  have : Epi π := π.epi_of_surjective_of_app_injective π.app_injective
  apply Over.OverMorphism.ext
  rw [← cancel_epi π, ← cancel_epi (coprodSpec (TrivSqZeroExt k L) (TrivSqZeroExt k N))]
  apply coprod.hom_ext
  · simpa only [← Category.assoc, coprodSpec_inl, hleft, Over.comp_left] using
      congrArg Over.Hom.left hfst
  · simpa only [← Category.assoc, coprodSpec_inr, hright, Over.comp_left] using
      congrArg Over.Hom.left hsnd

end Summands

end

end TauCeti.AlgebraicGeometry
