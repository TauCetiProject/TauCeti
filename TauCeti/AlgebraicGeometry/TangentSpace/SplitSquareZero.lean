/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Spectra of split square-zero extensions

Linear maps act contravariantly on the spectra of split square-zero extensions. Over a field,
maps out of the spectrum associated to a direct sum are determined by their restrictions to the
two summands. This lets one compute the effect of group operations on first-order points.
-/

public section

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory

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

/-- The zero linear map factors through the base of the split thickening. -/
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

section Field

variable {k : Type u} [Field k] {L N : Type u}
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
  let i : Spec (.of k) ⟶ (tangentTest k (L × N)).left :=
    (tangentTestReduction k (L × N)).left
  have hi : Function.Surjective i := (tangentTestReduction k (L × N)).left.surjective
  have h₀ : i ≫ f.left = i ≫ g.left := by
    have h := congrArg (fun h ↦ tangentTestReduction k L ≫ h) hfst
    simp only [tangentTestReduction_comp_assoc] at h
    exact congrArg Over.Hom.left h
  let x := f.left (i (IsLocalRing.closedPoint k))
  have hrange (a : (tangentTest k (L × N)).left) : f.left a = x ∧ g.left a = x := by
    obtain ⟨b, rfl⟩ := hi a
    rw [Subsingleton.elim b (IsLocalRing.closedPoint k)]
    exact ⟨rfl, (congrArg (fun h : Spec (.of k) ⟶ X.left ↦ h (IsLocalRing.closedPoint k)) h₀).symm⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let fU := IsOpenImmersion.lift hU.fromSpec f.left (by
    rintro _ ⟨a, rfl⟩
    simpa only [(hrange a).1, hU.range_fromSpec] using hxU)
  let gU := IsOpenImmersion.lift hU.fromSpec g.left (by
    rintro _ ⟨a, rfl⟩
    simpa only [(hrange a).2, hU.range_fromSpec] using hxU)
  have hf : fU ≫ hU.fromSpec = f.left := IsOpenImmersion.lift_fac ..
  have hg : gU ≫ hU.fromSpec = g.left := IsOpenImmersion.lift_fac ..
  obtain ⟨φ, hφ⟩ := Spec.map_surjective fU
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective gU
  have compare {Q : Type u} [AddCommGroup Q] [Module k Q] [Module kᵐᵒᵖ Q]
      [IsCentralScalar k Q] (p : L × N →ₗ[k] Q)
      (hp : tangentTestMap p ≫ f = tangentTestMap p ≫ g) :
      φ ≫ CommRingCat.ofHom (TrivSqZeroExt.map p).toRingHom =
        ψ ≫ CommRingCat.ofHom (TrivSqZeroExt.map p).toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hφ, hψ, ← cancel_mono hU.fromSpec, Category.assoc,
      Category.assoc, hf, hg]
    exact congrArg Over.Hom.left hp
  have h₁ := compare _ hfst
  have h₂ := compare _ hsnd
  have he : φ = ψ := by
    refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
    have h₁a := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₁) a
    have h₂a := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h₂) a
    apply TrivSqZeroExt.ext
    · simpa using congrArg TrivSqZeroExt.fst h₁a
    · apply Prod.ext
      · simpa using congrArg TrivSqZeroExt.snd h₁a
      · simpa using congrArg TrivSqZeroExt.snd h₂a
  exact Over.OverMorphism.ext (by rw [← hf, ← hg, ← hφ, ← hψ, he])

end Field

end

end TauCeti.AlgebraicGeometry
