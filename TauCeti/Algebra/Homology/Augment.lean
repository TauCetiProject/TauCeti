/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Truncation and augmentation of chain complexes

Mathlib's `ChainComplex.truncate` drops the term in degree `0` of an `ℕ`-indexed chain complex.
Iterating it `m` times drops the first `m` terms: the term in degree `k` of the result is the
term of the original complex in degree `k + m` (`ChainComplex.truncate_iterate_obj_X`).
Isomorphic complexes have isomorphic iterated truncations
(`ChainComplex.truncateIterateMapIso`), with the components of the original isomorphism
(`ChainComplex.truncateIterateMapIso_hom_f`).

Mathlib's `ChainComplex.augment` puts a map `f : K.X 0 ⟶ X` with `K.d 1 0 ≫ f = 0` below a
complex `K`, shifting `K` up by one degree. The augmented complex is exact in degree `0` exactly
when `f` is an epimorphism (`ChainComplex.augment_exactAt_zero_iff`), in degree `1` exactly when
`K.X 1 ⟶ K.X 0 ⟶ X` is exact (`ChainComplex.augment_exactAt_one_iff`), and in degree `n + 2`
exactly when `K` is exact in degree `n + 1` (`ChainComplex.augment_exactAt_add_two_iff`).

More precisely, the homology of `K` in degree `n + 1` maps to the homology of its truncation in
degree `n` by a monomorphism (`ChainComplex.truncateHomologyι`). It is an isomorphism for `n ≠ 0`,
and for `n = 0` it is the kernel of the map from the homology of the truncation in degree `0` to
`K.X 0` induced by the differential (`ChainComplex.truncateHomologyιIsKernel`). For an augmented
complex this compares its homology with that of the original complex
(`ChainComplex.augmentHomologyι`, `ChainComplex.augmentHomologyιIsKernel`), naturally in the
augmented complex (`ChainComplex.augmentMap`, `ChainComplex.augmentHomologyι_naturality`).
-/

public section

open CategoryTheory Limits

universe v u

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}

/-- A component of a morphism of homological complexes, conjugated by `eqToHom`s, can be moved
along an equality of degrees `a = b`. -/
theorem eqToHom_comp_f_comp_eqToHom {K L : HomologicalComplex C c} (g : K ⟶ L) {a b : ι}
    (h : a = b) {A B : C} (p : A = K.X a) (q : L.X a = B) :
    eqToHom p ≫ g.f a ≫ eqToHom q =
      eqToHom (p.trans (congrArg K.X h)) ≫ g.f b ≫ eqToHom ((congrArg L.X h).symm.trans q) := by
  subst h; rfl

end HomologicalComplex

namespace ChainComplex

open HomologicalComplex

variable {C : Type u} [Category.{v} C]

section Truncate

variable [HasZeroMorphisms C]

/-- Dropping the first `m` terms of a chain complex puts its term in degree `k + m` in
degree `k`. -/
theorem truncate_iterate_obj_X (K : ChainComplex C ℕ) (m k : ℕ) :
    (truncate.obj^[m] K).X k = K.X (k + m) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => exact (ih (k + 1)).trans (congrArg K.X (by omega))

/-- Dropping the first `m` terms of isomorphic complexes gives isomorphic complexes. -/
def truncateIterateMapIso {K L : ChainComplex C ℕ} (e : K ≅ L) :
    ∀ m : ℕ, truncate.obj^[m] K ≅ truncate.obj^[m] L
  | 0 => e
  | m + 1 => truncate.mapIso (truncateIterateMapIso e m)

variable {K L : ChainComplex C ℕ} (e : K ≅ L)

/-- Dropping no terms of isomorphic complexes gives back the isomorphism. -/
@[simp]
theorem truncateIterateMapIso_zero : truncateIterateMapIso e 0 = e := by
  rw [truncateIterateMapIso]

/-- Dropping `m + 1` terms of isomorphic complexes truncates the isomorphism obtained by dropping
`m` terms. -/
theorem truncateIterateMapIso_succ (m : ℕ) :
    truncateIterateMapIso e (m + 1) = truncate.mapIso (truncateIterateMapIso e m) := by
  rw [truncateIterateMapIso]

/-- The component in degree `k` of `ChainComplex.truncateIterateMapIso e m` is the component of
`e` in degree `k + m`. -/
theorem truncateIterateMapIso_hom_f (m k : ℕ) :
    (truncateIterateMapIso e m).hom.f k =
      eqToHom (truncate_iterate_obj_X K m k) ≫ e.hom.f (k + m) ≫
        eqToHom (truncate_iterate_obj_X L m k).symm := by
  induction m generalizing k with
  | zero =>
    rw [truncateIterateMapIso_zero]
    -- `truncate.obj^[0] K` is `K` and `k + 0` is `k` by definition, so both `eqToHom`s are
    -- identities.
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | succ m ih =>
    -- both sides are the component of `e.hom` in degree `k + 1 + m = k + (m + 1)`, conjugated by
    -- `eqToHom`s
    rw [truncateIterateMapIso_succ]
    exact (ih (k + 1)).trans (HomologicalComplex.eqToHom_comp_f_comp_eqToHom e.hom (by omega) _ _)

/-- The component in degree `k` of the inverse of `ChainComplex.truncateIterateMapIso e m` is
the component of the inverse of `e` in degree `k + m`. -/
theorem truncateIterateMapIso_inv_f (m k : ℕ) :
    (truncateIterateMapIso e m).inv.f k =
      eqToHom (truncate_iterate_obj_X L m k) ≫ e.inv.f (k + m) ≫
        eqToHom (truncate_iterate_obj_X K m k).symm := by
  induction m generalizing k with
  | zero =>
    rw [truncateIterateMapIso_zero]
    -- `truncate.obj^[0] K` is `K` and `k + 0` is `k` by definition, so both `eqToHom`s are
    -- identities.
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | succ m ih =>
    -- both sides are the component of `e.inv` in degree `k + 1 + m = k + (m + 1)`, conjugated by
    -- `eqToHom`s
    rw [truncateIterateMapIso_succ]
    exact (ih (k + 1)).trans (HomologicalComplex.eqToHom_comp_f_comp_eqToHom e.inv (by omega) _ _)

end Truncate

/-! ### Homology of a truncated complex -/

section TruncateHomology

variable [HasZeroMorphisms C] [CategoryWithHomology C] (K : ChainComplex C ℕ)

/-- Dropping the term in degree `0` shifts the opcycles down by one degree. -/
noncomputable def truncateOpcyclesIso (n : ℕ) :
    (truncate.obj K).opcycles n ≅ K.opcycles (n + 1) where
  hom := (truncate.obj K).descOpcycles (K.pOpcycles (n + 1)) (n + 1) (by simp)
    (K.d_pOpcycles (n + 2) (n + 1))
  inv := K.descOpcycles ((truncate.obj K).pOpcycles n) (n + 2) (by simp)
    ((truncate.obj K).d_pOpcycles (n + 1) n)
  hom_inv_id := by
    rw [← cancel_epi ((truncate.obj K).pOpcycles n), p_descOpcycles_assoc, p_descOpcycles,
      Category.comp_id]
  inv_hom_id := by
    rw [← cancel_epi (K.pOpcycles (n + 1)), p_descOpcycles_assoc, p_descOpcycles,
      Category.comp_id]

@[reassoc (attr := simp)]
theorem pOpcycles_truncateOpcyclesIso_hom (n : ℕ) :
    (truncate.obj K).pOpcycles n ≫ (truncateOpcyclesIso K n).hom = K.pOpcycles (n + 1) :=
  (truncate.obj K).p_descOpcycles _ (n + 1) (by simp) (K.d_pOpcycles (n + 2) (n + 1))

@[reassoc (attr := simp)]
theorem pOpcycles_truncateOpcyclesIso_inv (n : ℕ) :
    K.pOpcycles (n + 1) ≫ (truncateOpcyclesIso K n).inv = (truncate.obj K).pOpcycles n :=
  K.p_descOpcycles _ (n + 2) (by simp) ((truncate.obj K).d_pOpcycles (n + 1) n)

@[reassoc (attr := simp)]
theorem truncateOpcyclesIso_inv_fromOpcycles (n m : ℕ) :
    (truncateOpcyclesIso K n).inv ≫ (truncate.obj K).fromOpcycles n m =
      K.fromOpcycles (n + 1) (m + 1) := by
  rw [← cancel_epi (K.pOpcycles (n + 1)), pOpcycles_truncateOpcyclesIso_inv_assoc,
    p_fromOpcycles, p_fromOpcycles, truncate_obj_d]

@[reassoc (attr := simp)]
theorem truncateOpcyclesIso_hom_fromOpcycles (n m : ℕ) :
    (truncateOpcyclesIso K n).hom ≫ K.fromOpcycles (n + 1) (m + 1) =
      (truncate.obj K).fromOpcycles n m := by
  rw [← Iso.eq_inv_comp, truncateOpcyclesIso_inv_fromOpcycles]

/-- The canonical map from the homology of `K` in degree `n + 1` to the homology of its truncation
in degree `n`. The two have the same cycles modulo boundaries for `n ≠ 0`, where the map is an
isomorphism; in degree `0` every chain of the truncation is a cycle, and the map is the kernel
`ChainComplex.truncateHomologyιIsKernel`. -/
noncomputable def truncateHomologyι (n : ℕ) :
    K.homology (n + 1) ⟶ (truncate.obj K).homology n :=
  ((truncate.obj K).homologyIsKernel n _ rfl).lift
    (KernelFork.ofι (K.homologyι (n + 1) ≫ (truncateOpcyclesIso K n).inv) (by simp))

@[reassoc (attr := simp)]
theorem truncateHomologyι_homologyι (n : ℕ) :
    truncateHomologyι K n ≫ (truncate.obj K).homologyι n =
      K.homologyι (n + 1) ≫ (truncateOpcyclesIso K n).inv :=
  ((truncate.obj K).homologyIsKernel n _ rfl).fac _ WalkingParallelPair.zero

instance (n : ℕ) : Mono (truncateHomologyι K n) :=
  mono_of_mono_fac (truncateHomologyι_homologyι K n)

@[reassoc (attr := simp)]
theorem truncateHomologyι_naturality {K L : ChainComplex C ℕ} (φ : K ⟶ L) (n : ℕ) :
    homologyMap φ (n + 1) ≫ truncateHomologyι L n =
      truncateHomologyι K n ≫ homologyMap (truncate.map φ) n := by
  have h : opcyclesMap φ (n + 1) ≫ (truncateOpcyclesIso L n).inv =
      (truncateOpcyclesIso K n).inv ≫ opcyclesMap (truncate.map φ) n := by
    rw [← cancel_epi (K.pOpcycles (n + 1))]
    simp
  rw [← cancel_mono ((truncate.obj L).homologyι n)]
  simp [h]

instance (n : ℕ) : IsIso (truncateHomologyι K (n + 1)) := by
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (K.homologyIsKernel (n + 2) (n + 1) (by simp))
    ((truncate.obj K).homologyι (n + 1) ≫ (truncateOpcyclesIso K (n + 1)).hom) (by simp)
  have hl : l ≫ K.homologyι (n + 2) = _ := hl
  have h : l ≫ truncateHomologyι K (n + 1) = 𝟙 _ := by
    simp [← cancel_mono ((truncate.obj K).homologyι (n + 1)), reassoc_of% hl]
  exact ⟨l, by simp [← cancel_mono (truncateHomologyι K (n + 1)), h], h⟩

/-- The map from the homology of the truncation of `K` in degree `0` to `K.X 0` induced by the
differential of `K` from degree `1` to degree `0`. -/
noncomputable def truncateHomologyZeroDesc : (truncate.obj K).homology 0 ⟶ K.X 0 :=
  (truncate.obj K).homologyι 0 ≫ (truncateOpcyclesIso K 0).hom ≫ K.fromOpcycles 1 0

@[reassoc (attr := simp)]
theorem homologyπ_truncateHomologyZeroDesc :
    (truncate.obj K).homologyπ 0 ≫ truncateHomologyZeroDesc K =
      (truncate.obj K).iCycles 0 ≫ K.d 1 0 := by
  simp [truncateHomologyZeroDesc]

@[reassoc (attr := simp)]
theorem truncateHomologyι_zero_comp_desc :
    truncateHomologyι K 0 ≫ truncateHomologyZeroDesc K = 0 := by
  simp [truncateHomologyZeroDesc]

/-- The homology of `K` in degree `1` is the kernel of the map from the homology of the truncation
in degree `0` to `K.X 0` induced by the differential. -/
noncomputable def truncateHomologyιIsKernel :
    IsLimit (KernelFork.ofι (truncateHomologyι K 0) (truncateHomologyι_zero_comp_desc K)) :=
  KernelFork.IsLimit.ofι' _ _ fun k hk ↦
    have l := KernelFork.IsLimit.lift' (K.homologyIsKernel 1 0 (by simp))
      (k ≫ (truncate.obj K).homologyι 0 ≫ (truncateOpcyclesIso K 0).hom)
      (by simpa [truncateHomologyZeroDesc] using hk)
    ⟨l.val, by
      have hl : l.val ≫ K.homologyι 1 = _ := l.property
      simp [← cancel_mono ((truncate.obj K).homologyι 0), reassoc_of% hl]⟩

end TruncateHomology

/-! ### Maps of augmented complexes -/

section AugmentMap

variable [HasZeroMorphisms C] {K L M : ChainComplex C ℕ} {X Y Z : C} {f : K.X 0 ⟶ X}
  {g : L.X 0 ⟶ Y} {h : M.X 0 ⟶ Z} (wf : K.d 1 0 ≫ f = 0) (wg : L.d 1 0 ≫ g = 0)
  (wh : M.d 1 0 ≫ h = 0)

/-- A chain map `φ : K ⟶ L` and a morphism `ψ : X ⟶ Y` compatible with augmentations `f` and `g`
give a chain map of the augmented complexes: it is `ψ` in degree `0` and `φ` in the degrees
above. -/
def augmentMap (φ : K ⟶ L) (ψ : X ⟶ Y) (hφ : φ.f 0 ≫ g = f ≫ ψ) :
    K.augment f wf ⟶ L.augment g wg where
  f
    | 0 => ψ
    | n + 1 => φ.f n
  comm'
    | _, 0, rfl => hφ
    | _, n + 1, rfl => φ.comm (n + 1) n

@[simp]
theorem augmentMap_f_zero (φ : K ⟶ L) (ψ : X ⟶ Y) (hφ : φ.f 0 ≫ g = f ≫ ψ) :
    (augmentMap wf wg φ ψ hφ).f 0 = ψ := (rfl)

@[simp]
theorem augmentMap_f_succ (φ : K ⟶ L) (ψ : X ⟶ Y) (hφ : φ.f 0 ≫ g = f ≫ ψ) (n : ℕ) :
    (augmentMap wf wg φ ψ hφ).f (n + 1) = φ.f n := (rfl)

@[simp]
theorem augmentMap_id : augmentMap wf wf (𝟙 K) (𝟙 X) (by simp) = 𝟙 _ := by
  ext (_ | n)
  · exact augmentMap_f_zero ..
  · exact augmentMap_f_succ ..

@[reassoc (attr := simp)]
theorem augmentMap_comp (φ : K ⟶ L) (ψ : X ⟶ Y) (hφ : φ.f 0 ≫ g = f ≫ ψ) (φ' : L ⟶ M)
    (ψ' : Y ⟶ Z) (hφ' : φ'.f 0 ≫ h = g ≫ ψ') :
    augmentMap wf wg φ ψ hφ ≫ augmentMap wg wh φ' ψ' hφ' =
      augmentMap wf wh (φ ≫ φ') (ψ ≫ ψ') (by simp [hφ', reassoc_of% hφ]) := by
  ext (_ | n)
  · exact (augmentMap_f_zero wf wh (φ ≫ φ') (ψ ≫ ψ') _).symm
  · exact (augmentMap_f_succ wf wh (φ ≫ φ') (ψ ≫ ψ') _ n).symm

/-- Truncating a map of augmented complexes gives back the map of the original complexes. -/
@[reassoc (attr := simp)]
theorem truncate_map_augmentMap_truncateAugment_hom (φ : K ⟶ L) (ψ : X ⟶ Y)
    (hφ : φ.f 0 ≫ g = f ≫ ψ) :
    truncate.map (augmentMap wf wg φ ψ hφ) ≫ (truncateAugment L g wg).hom =
      (truncateAugment K f wf).hom ≫ φ := by
  ext n
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end AugmentMap

/-! ### Homology of an augmented complex -/

section AugmentHomology

variable [HasZeroMorphisms C] [CategoryWithHomology C] (K : ChainComplex C ℕ) {X : C}
  (f : K.X 0 ⟶ X) (w : K.d 1 0 ≫ f = 0)

omit [CategoryWithHomology C] in
/-- The term of an augmented complex in degree `0` is the object `X` it is augmented by. -/
def augmentXZeroIso : (K.augment f w).X 0 ≅ X := .refl _

/-- The canonical map from the homology of an augmented complex in degree `n + 1` to the homology
of the original complex in degree `n`. It is a monomorphism, and an isomorphism for `n ≠ 0`. For
`n = 0` it is the kernel of the map `H₀(K) ⟶ X` induced by the augmentation
(`ChainComplex.augmentHomologyιIsKernel`). -/
noncomputable def augmentHomologyι (n : ℕ) : (K.augment f w).homology (n + 1) ⟶ K.homology n :=
  truncateHomologyι (K.augment f w) n ≫ homologyMap (truncateAugment K f w).hom n

instance (n : ℕ) : Mono (augmentHomologyι K f w n) := by
  rw [augmentHomologyι]
  infer_instance

instance (n : ℕ) : IsIso (augmentHomologyι K f w (n + 1)) := by
  rw [augmentHomologyι]
  infer_instance

@[reassoc (attr := simp)]
theorem augmentHomologyι_naturality {L : ChainComplex C ℕ} {Y : C} {g : L.X 0 ⟶ Y}
    (wg : L.d 1 0 ≫ g = 0) (φ : K ⟶ L) (ψ : X ⟶ Y) (hφ : φ.f 0 ≫ g = f ≫ ψ) (n : ℕ) :
    homologyMap (augmentMap w wg φ ψ hφ) (n + 1) ≫ augmentHomologyι L g wg n =
      augmentHomologyι K f w n ≫ homologyMap φ n := by
  rw [augmentHomologyι, augmentHomologyι, truncateHomologyι_naturality_assoc, Category.assoc,
    ← homologyMap_comp, ← homologyMap_comp, truncate_map_augmentMap_truncateAugment_hom]

variable {K f} {g : K.homology 0 ⟶ X} (hg : K.homologyπ 0 ≫ g = K.iCycles 0 ≫ f)
include hg

private theorem truncateHomologyZeroDesc_augment :
    truncateHomologyZeroDesc (K.augment f w) ≫ (augmentXZeroIso K f w).hom =
      homologyMap (truncateAugment K f w).hom 0 ≫ g := by
  rw [← cancel_epi ((truncate.obj (K.augment f w)).homologyπ 0),
    homologyπ_truncateHomologyZeroDesc_assoc, homologyπ_naturality_assoc, hg, cyclesMap_i_assoc,
    truncateAugment_hom_f]
  -- the differential of `K.augment f w` out of degree `1` is `f` by definition
  exact congrArg (_ ≫ ·) ((Category.comp_id f).trans (Category.id_comp f).symm)

/-- The map from the first homology of an augmented complex to the homology of the original complex
in degree `0` is killed by the map `g : H₀(K) ⟶ X` induced by the augmentation `f`. -/
theorem augmentHomologyι_zero_comp : augmentHomologyι K f w 0 ≫ g = 0 := by
  rw [augmentHomologyι, Category.assoc, ← truncateHomologyZeroDesc_augment w hg,
    truncateHomologyι_zero_comp_desc_assoc, zero_comp]

/-- The first homology of an augmented complex is the kernel of the map `g : H₀(K) ⟶ X` induced by
the augmentation `f`. -/
noncomputable def augmentHomologyιIsKernel :
    IsLimit (KernelFork.ofι (augmentHomologyι K f w 0) (augmentHomologyι_zero_comp w hg)) :=
  KernelFork.IsLimit.ofι' _ _ fun k hk ↦
    have l := KernelFork.IsLimit.lift' (truncateHomologyιIsKernel (K.augment f w))
      (k ≫ inv (homologyMap (truncateAugment K f w).hom 0)) (by
        rw [← cancel_mono (augmentXZeroIso K f w).hom, Category.assoc,
          truncateHomologyZeroDesc_augment w hg, Category.assoc, IsIso.inv_hom_id_assoc, hk,
          zero_comp])
    ⟨l.val, by
      have hl : l.val ≫ truncateHomologyι (K.augment f w) 0 = _ := l.property
      rw [augmentHomologyι, reassoc_of% hl, IsIso.inv_hom_id, Category.comp_id]⟩

end AugmentHomology

/-! ### Exactness of an augmented complex -/

section Augment

section Preadditive

variable [Preadditive C] [HasZeroObject C] (K : ChainComplex C ℕ) {X : C} (f : K.X 0 ⟶ X)
  (w : K.d 1 0 ≫ f = 0)

/-- An augmented complex is exact in degree `0` exactly when the augmentation is an
epimorphism. -/
theorem augment_exactAt_zero_iff : (K.augment f w).ExactAt 0 ↔ Epi f :=
  -- the differential of `K.augment f w` out of degree `1` is `f` by definition
  (HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp)).trans
    (ShortComplex.exact_iff_epi _ ((K.augment f w).shape 0 0 (by simp)))

end Preadditive

variable [HasZeroMorphisms C] (K : ChainComplex C ℕ) {X : C} (f : K.X 0 ⟶ X)
  (w : K.d 1 0 ≫ f = 0)

/-- An augmented complex is exact in degree `1` exactly when the complex and the augmentation are
exact at the term of the complex in degree `0`. -/
theorem augment_exactAt_one_iff :
    (K.augment f w).ExactAt 1 ↔ (ShortComplex.mk (K.d 1 0) f w).Exact :=
  -- the terms and differentials of `K.augment f w` in degrees `2`, `1` and `0` are those of the
  -- right-hand side by definition
  HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)

/-- An augmented complex is exact in degree `n + 2` exactly when the complex is exact in degree
`n + 1`. -/
theorem augment_exactAt_add_two_iff (n : ℕ) :
    (K.augment f w).ExactAt (n + 2) ↔ K.ExactAt (n + 1) :=
  -- above degree `1`, the terms and differentials of `K.augment f w` are those of `K`, shifted
  -- up by one degree, by definition
  (HomologicalComplex.exactAt_iff' _ (n + 3) (n + 2) (n + 1) (by simp) (by simp)).trans
    (HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)).symm

end Augment

end ChainComplex
