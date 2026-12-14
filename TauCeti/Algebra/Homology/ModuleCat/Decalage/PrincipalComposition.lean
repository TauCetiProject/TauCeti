/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.RingTheory.Regular.IsSMulRegular

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic

/-!
# Composition of principal décalage

For scalars `f` and `g` acting injectively on each term of a cochain complex `C`,
`CochainComplex.principalDecalageMulIso` identifies the successive principal décalage
`E_g(E_f(C))` with `E_{f * g}(C)`. Both have the same underlying elements and divide
the differential by `f * g`. The comparison commutes with cochain maps by
`CochainComplex.principalDecalageMulIso_hom_naturality`.

This comparison is the local calculation for composing décalage along invertible ideals
(Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge theory*, Lemma 6.11).
In degree `n`, `mem_decalageSubmodule_principalDecalage_iff` says that the divided differential
is divisible by `g` in `E_f(C)` exactly when the original differential is divisible by
`f * g` in `C`. For this test, `g` need only act injectively on the image of the differential
out of degree `n + 1`.
-/

public section

open CategoryTheory

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] (C : CochainComplex (ModuleCat.{v} R) ℤ) (f g : R)

variable (hf : ∀ n, IsSMulRegular (C.X n) f) (hg : ∀ n, IsSMulRegular (C.X n) g)

variable {C f g} in
/-- The divided differential of `x` is divisible by `g` in `E_f(C)` exactly when the
differential of `x.val` is divisible by `f * g` in `C`. In degree `n` this only requires `g`
to act injectively on the image of the differential out of degree `n + 1`. -/
@[simp]
lemma mem_decalageSubmodule_principalDecalage_iff {n : ℤ} {x : C.decalageSubmodule f n}
    (hg₂ : IsSMulRegular (LinearMap.range (C.d (n + 1) (n + 1 + 1)).hom) g) :
    x ∈ (C.principalDecalage f hf).decalageSubmodule g n ↔
      x.val ∈ C.decalageSubmodule (f * g) n := by
  rw [(C.principalDecalage f hf).mem_decalageSubmodule_iff g, principalDecalage_d_apply,
    C.mem_decalageSubmodule_iff (f * g)]
  constructor
  · rintro ⟨y, hy⟩
    have hyVal : g • y.val = (principalDecalageD hf n x : C.X (n + 1)) :=
      congrArg Subtype.val hy
    refine ⟨y.val, ?_⟩
    rw [mul_smul, hyVal, smul_principalDecalageD]
  · rintro ⟨y, hy⟩
    have hδ : (principalDecalageD hf n x : C.X (n + 1)) = g • y :=
      (principalDecalageD_eq_iff hf).2 (by simpa only [mul_smul] using hy)
    have hyCycle : C.d (n + 1) (n + 1 + 1) y = 0 := by
      refine (isSMulRegular_submodule_iff_right_eq_zero_of_smul _ g).mp hg₂ _ ⟨y, rfl⟩ ?_
      rw [← map_smul, ← hδ, d_principalDecalageD]
    exact ⟨⟨y, C.mem_decalageSubmodule_of_d_eq_zero f hyCycle⟩, Subtype.ext hδ.symm⟩

/-- The isomorphism from the nested divisibility submodule of `E_f(C)` for `g` to the
divisibility submodule of `C` for `f * g` in degree `n`, preserving the underlying
element of `C.X n`. -/
private noncomputable def principalDecalageMulComponent (n : ℤ)
    (hg₂ : IsSMulRegular (LinearMap.range (C.d (n + 1) (n + 1 + 1)).hom) g) :
    ModuleCat.of R ((C.principalDecalage f hf).decalageSubmodule g n) ≅
      ModuleCat.of R (C.decalageSubmodule (f * g) n) := by
  have hle : C.decalageSubmodule (f * g) n ≤ C.decalageSubmodule f n := by
    have hrange : LinearMap.range (LinearMap.lsmul R (C.X (n + 1)) (f * g)) ≤
        LinearMap.range (LinearMap.lsmul R (C.X (n + 1)) f) := by
      rw [mul_comm f g, ← smul_eq_mul, (LinearMap.lsmul R (C.X (n + 1))).map_smul]
      exact LinearMap.range_smul_le_range (LinearMap.lsmul R (C.X (n + 1)) f) g
    intro x hx
    simp only [mem_decalageSubmodule_iff, ← LinearMap.lsmul_apply, ← LinearMap.mem_range] at hx ⊢
    exact hrange hx
  have hcomap : (C.principalDecalage f hf).decalageSubmodule g n =
      (C.decalageSubmodule (f * g) n).comap (C.decalageSubmodule f n).subtype := by
    ext x
    exact mem_decalageSubmodule_principalDecalage_iff hf hg₂
  exact ((LinearEquiv.ofEq _ _ hcomap).trans (Submodule.comapSubtypeEquivOfLe hle)).toModuleIso

/-- The degreewise comparison retains the underlying element of `C.X n`. -/
private lemma principalDecalageMulComponent_hom_apply (n : ℤ)
    (hg₂ : IsSMulRegular (LinearMap.range (C.d (n + 1) (n + 1 + 1)).hom) g)
    (x : (C.principalDecalage f hf).decalageSubmodule g n) :
    ((C.principalDecalageMulComponent f g hf n hg₂).hom x).val = x.val.val := by
  unfold principalDecalageMulComponent
  rw [LinearEquiv.toModuleIso_hom, ModuleCat.ofHom_apply, LinearEquiv.coe_toLinearMap]
  simp (config := { index := false }) only [LinearEquiv.trans_apply,
    Submodule.comapSubtypeEquivOfLe_apply_coe, LinearEquiv.coe_ofEq_apply]

/-- Successive principal décalage agrees with principal décalage by the product of the two
scalars when both act injectively in each degree. The isomorphism preserves the underlying
element in each integer degree (Bhatt–Morrow–Scholze, Lemma 6.11). -/
noncomputable def principalDecalageMulIso :
    (C.principalDecalage f hf).principalDecalage g
        (fun n ↦ IsSMulRegular.submodule (C.decalageSubmodule f n) g (hg n)) ≅
      C.principalDecalage (f * g) (fun n ↦ (hf n).mul (hg n)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ C.principalDecalageMulComponent f g hf n
      (IsSMulRegular.submodule _ g (hg (n + 1 + 1)))) fun n j hnj ↦ by
    obtain rfl : n + 1 = j := hnj
    refine ConcreteCategory.ext_apply fun x ↦ Subtype.ext (((hf (n + 1)).mul (hg (n + 1))) ?_)
    have h := congrArg (fun y : C.decalageSubmodule f (n + 1) ↦ f • y.val)
      (smul_principalDecalage_d
        (fun i ↦ IsSMulRegular.submodule (C.decalageSubmodule f i) g (hg i)) n (n + 1) x)
    simp (config := { index := false }) only [Submodule.coe_smul, smul_principalDecalage_d] at h
    simp (config := { index := false }) only [ConcreteCategory.comp_apply,
      smul_principalDecalage_d, principalDecalageMulComponent_hom_apply]
    simpa only [mul_smul] using h.symm

-- Avoid indexing the application lemmas on the coercions from the bundled degree terms.
/-- The forward comparison preserves the underlying element of `C.X n`. -/
@[simp]
lemma principalDecalageMulIso_hom_f_apply (n : ℤ)
    (x : (C.principalDecalage f hf).decalageSubmodule g n) :
    (DFunLike.coe (F := no_index _) (α := no_index _)
      ((C.principalDecalageMulIso f g hf hg).hom.f n).hom x).val = x.val.val := by
  simp (config := { index := false }) only [principalDecalageMulIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f, principalDecalageMulComponent_hom_apply]

/-- The inverse comparison preserves the underlying element of `C.X n`. -/
@[simp]
lemma principalDecalageMulIso_inv_f_apply (n : ℤ) (x : C.decalageSubmodule (f * g) n) :
    (DFunLike.coe (F := no_index _) (α := no_index _)
      ((C.principalDecalageMulIso f g hf hg).inv.f n).hom x).val.val = x.val := by
  let e := C.principalDecalageMulIso f g hf hg
  have h : e.hom.f n (e.inv.f n x) = x := by
    simpa only [HomologicalComplex.Hom.isoApp_hom, HomologicalComplex.Hom.isoApp_inv] using
      ModuleCat.hom_inv_apply (HomologicalComplex.Hom.isoApp e n) x
  simpa only [e, principalDecalageMulIso_hom_f_apply] using congrArg Subtype.val h

variable {C} {D : CochainComplex (ModuleCat.{v} R) ℤ}
  (hfD : ∀ n, IsSMulRegular (D.X n) f) (hgD : ∀ n, IsSMulRegular (D.X n) g)

/-- The comparison of successive décalage with décalage by the product commutes with cochain
maps. -/
@[reassoc (attr := simp)]
lemma principalDecalageMulIso_hom_naturality (φ : C ⟶ D) :
    principalDecalageMap
        (fun n ↦ IsSMulRegular.submodule (C.decalageSubmodule f n) g (hg n))
        (fun n ↦ IsSMulRegular.submodule (D.decalageSubmodule f n) g (hgD n))
        (principalDecalageMap hf hfD φ) ≫
        (D.principalDecalageMulIso f g hfD hgD).hom =
      (C.principalDecalageMulIso f g hf hg).hom ≫
        principalDecalageMap (fun n ↦ (hf n).mul (hg n)) (fun n ↦ (hfD n).mul (hgD n)) φ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ConcreteCategory.ext_apply fun x ↦ Subtype.ext ?_
  -- Match the component formulas through the bundled module coercions.
  simp (config := { index := false }) only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    principalDecalageMulIso_hom_f_apply,
    principalDecalageMap_f_apply]

end CochainComplex
