/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import TauCeti.Algebra.Homology.ModuleCat.QuotSMulTop

/-!
# Principal décalage and reduction modulo a second element

Let `R` be a commutative ring, `f g ∈ R`, and `C` a `ℤ`-graded cochain complex of `R`-modules such
that `f` acts injectively on the terms of `C` and of `C / g`. The reduction `C ⟶ C / g` induces a
cochain map `E_f(C) / g ⟶ E_f(C / g)` between principal décalages. It is an isomorphism when `g`
acts injectively on the terms of `C` and on the cohomology of `C / f`. So principal décalage
commutes with this base change along `R → R ⧸ (g)`, which is not flat in general.

## Main definitions

* `CochainComplex.principalDecalageQuotSMulTopComparison`: the map `E_f(C) / g ⟶ E_f(C / g)`.

## Main results

* `CochainComplex.isIso_principalDecalageQuotSMulTopComparison`: it is an isomorphism if `g` acts
  injectively on the terms of `C` and on the cohomology of `C / f`.

## References

* K. Česnavičius, T. Koshikawa, *The `A_inf`-cohomology in the semistable case*, Compositio Math.
  155 (2019), arXiv:1710.06145, Lemma 3.24.
-/

public section

open CategoryTheory HomologicalComplex

namespace CochainComplex

universe v u

variable {R : Type u} [CommRing R] {C : CochainComplex (ModuleCat.{v} R) ℤ} {f g : R}
  (hC : ∀ n, IsSMulRegular (C.X n) f) (hCg : ∀ n, IsSMulRegular ((C.moduleCatQuotSMulTop g).X n) f)

/-- The cochain map `E_f(C) / g ⟶ E_f(C / g)` induced by the reduction `C ⟶ C / g`. -/
noncomputable def principalDecalageQuotSMulTopComparison :
    (C.principalDecalage f hC).moduleCatQuotSMulTop g ⟶
      CochainComplex.principalDecalage (C.moduleCatQuotSMulTop g) f hCg :=
  moduleCatQuotSMulTopDesc (principalDecalageMap hC hCg (C.moduleCatToQuotSMulTop g))
    fun i x ↦ Subtype.ext <| by
      rw [map_smul]
      exact (congrArg (g • ·) (principalDecalageMap_f_apply hC hCg _ i x)).trans
        (smul_moduleCatToQuotSMulTop_f_apply x.val)

/-- The reduction `E_f(C) ⟶ E_f(C) / g` followed by the comparison is `E_f` of the reduction
`C ⟶ C / g`. -/
@[reassoc (attr := simp)]
lemma moduleCatToQuotSMulTop_comp_principalDecalageQuotSMulTopComparison :
    (C.principalDecalage f hC).moduleCatToQuotSMulTop g ≫
        principalDecalageQuotSMulTopComparison hC hCg =
      principalDecalageMap hC hCg (C.moduleCatToQuotSMulTop g) :=
  moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopDesc _ _

/-- The comparison `E_f(C) / g ⟶ E_f(C / g)` sends the class of `x` to the class of `x`. -/
@[simp]
lemma principalDecalageQuotSMulTopComparison_f_apply {n : ℤ} (x : C.decalageSubmodule f n) :
    Subtype.val ((principalDecalageQuotSMulTopComparison hC hCg).f n
        (((C.principalDecalage f hC).moduleCatToQuotSMulTop g).f n x)) =
      (C.moduleCatToQuotSMulTop g).f n x.val := by
  have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (moduleCatToQuotSMulTop_comp_principalDecalageQuotSMulTopComparison hC hCg) n) x
  exact (congrArg Subtype.val h).trans (principalDecalageMap_f_apply hC hCg _ n x)

/-- The comparison `E_f(C) / g ⟶ E_f(C / g)` is natural in `C`. -/
@[reassoc]
lemma principalDecalageQuotSMulTopComparison_naturality
    {D : CochainComplex (ModuleCat.{v} R) ℤ} (hD : ∀ n, IsSMulRegular (D.X n) f)
    (hDg : ∀ n, IsSMulRegular ((D.moduleCatQuotSMulTop g).X n) f) (φ : C ⟶ D) :
    moduleCatQuotSMulTopMap g (principalDecalageMap hC hD φ) ≫
        principalDecalageQuotSMulTopComparison hD hDg =
      principalDecalageQuotSMulTopComparison hC hCg ≫
        principalDecalageMap hCg hDg (moduleCatQuotSMulTopMap g φ) :=
  moduleCatQuotSMulTop_hom_ext <| by
    rw [moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopMap_assoc,
      moduleCatToQuotSMulTop_comp_principalDecalageQuotSMulTopComparison,
      moduleCatToQuotSMulTop_comp_principalDecalageQuotSMulTopComparison_assoc,
      ← principalDecalageMap_comp, ← principalDecalageMap_comp,
      moduleCatToQuotSMulTop_comp_moduleCatQuotSMulTopMap]

include hCg in
/-- An element of `C` that `f` carries into `g C` lies in `g C`. -/
private lemma exists_smul_eq_of_smul_eq_smul {n : ℤ} {x y : C.X n} (h : f • x = g • y) :
    ∃ z, g • z = x := by
  rw [← moduleCatToQuotSMulTop_f_apply_eq_zero_iff]
  refine hCg n ?_
  simp only [← map_smul, h, smul_zero]
  rw [map_smul, smul_moduleCatToQuotSMulTop_f_apply]

/-- If `g` acts injectively on the terms of `C`, then the comparison `E_f(C) / g ⟶ E_f(C / g)` is
injective. -/
lemma principalDecalageQuotSMulTopComparison_f_injective {n : ℤ}
    (hg : IsSMulRegular (C.X (n + 1)) g) :
    Function.Injective ((principalDecalageQuotSMulTopComparison hC hCg).f n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := (C.principalDecalage f hC).moduleCatToQuotSMulTop_f_surjective g n x
  have hx' := (principalDecalageQuotSMulTopComparison_f_apply hC hCg x).symm.trans
    (congrArg Subtype.val hx)
  obtain ⟨w, hw⟩ := moduleCatToQuotSMulTop_f_apply_eq_zero_iff.1 hx'
  obtain ⟨y, hy⟩ := C.mem_decalageSubmodule_iff f |>.1 x.property
  have hy' : f • y = g • C.d n (n + 1) w := by rw [hy, ← map_smul, hw]
  obtain ⟨t, rfl⟩ := exists_smul_eq_of_smul_eq_smul hCg hy'
  refine moduleCatToQuotSMulTop_f_apply_eq_zero_iff.2
    ⟨⟨w, mem_decalageSubmodule_of_smul_eq (y := t) (hg ?_)⟩, Subtype.ext hw⟩
  exact (smul_comm g f t).trans hy'

/-- If `g` acts injectively on `Cⁿ⁺²` and on `Hⁿ⁺¹(C / f)`, then the comparison
`E_f(C) / g ⟶ E_f(C / g)` is surjective in degree `n`. -/
lemma principalDecalageQuotSMulTopComparison_f_surjective {n : ℤ}
    (hg : IsSMulRegular (C.X (n + 1 + 1)) g)
    (hH : IsSMulRegular ((C.moduleCatQuotSMulTop f).homology (n + 1)) g) :
    Function.Surjective ((principalDecalageQuotSMulTopComparison hC hCg).f n) := by
  rintro ⟨x, hx⟩
  obtain ⟨x, rfl⟩ := C.moduleCatToQuotSMulTop_f_surjective g n x
  obtain ⟨y, hy⟩ := (mem_decalageSubmodule_iff _ f).1 hx
  obtain ⟨y, rfl⟩ := C.moduleCatToQuotSMulTop_f_surjective g _ y
  rw [← map_smul, moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply, eq_comm,
    moduleCatToQuotSMulTop_f_apply_eq_iff] at hy
  obtain ⟨z, hz⟩ := hy
  -- `d x = f y + g z`, and `z` is a cocycle modulo `f`
  have hdz : g • C.d _ (n + 1 + 1) z = -(f • C.d _ _ y) := by
    rw [← map_smul, hz, map_sub, d_comp_d_apply, zero_sub, map_smul]
  obtain ⟨s, hs⟩ := exists_smul_eq_of_smul_eq_smul hCg
    (x := C.d _ (n + 1 + 1) y) (y := -C.d _ _ z) (by rw [smul_neg, hdz, neg_neg])
  have hdz' : C.d _ (n + 1 + 1) z = f • -s := hg (by
    simp only [hdz, ← hs, smul_neg, smul_comm f g])
  let c := (C.moduleCatQuotSMulTop f).moduleCatCyclesMk ((C.moduleCatToQuotSMulTop f).f _ z)
    (n + 1 + 1) (CochainComplex.next ℤ _) (by
      rw [moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply, hdz', map_smul,
        smul_moduleCatToQuotSMulTop_f_apply])
  have hn : (ComplexShape.up ℤ).prev (n + 1) = n := by simp
  have hc : (C.moduleCatQuotSMulTop f).homologyπ _ c = 0 := hH (by
    simp only [← map_smul, smul_zero]
    rw [moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ hn]
    refine ⟨(C.moduleCatToQuotSMulTop f).f n x, ?_⟩
    rw [map_smul, iCycles_moduleCatCyclesMk, ← map_smul, hz,
      moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply, map_sub, map_smul,
      smul_moduleCatToQuotSMulTop_f_apply, sub_zero])
  obtain ⟨a, ha⟩ := (moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ hn c).1 hc
  obtain ⟨a, rfl⟩ := C.moduleCatToQuotSMulTop_f_surjective f n a
  rw [iCycles_moduleCatCyclesMk, moduleCatQuotSMulTop_d_moduleCatToQuotSMulTop_f_apply, eq_comm,
    moduleCatToQuotSMulTop_f_apply_eq_iff] at ha
  obtain ⟨b, hb⟩ := ha
  -- `z = d a + f b`, so `x - g a` lies in `E_f(C)` and has the same reduction modulo `g`
  refine ⟨((C.principalDecalage f hC).moduleCatToQuotSMulTop g).f n
    ⟨x - g • a, mem_decalageSubmodule_of_smul_eq (y := y + g • b) ?_⟩, Subtype.ext ?_⟩
  · rw [smul_add, smul_comm f g, hb, smul_sub, hz, map_sub, map_smul]
    abel
  · refine (principalDecalageQuotSMulTopComparison_f_apply hC hCg _).trans ?_
    rw [map_sub, map_smul, smul_moduleCatToQuotSMulTop_f_apply, sub_zero]

/-- If `g` acts injectively on the terms of `C` and on the cohomology of `C / f`, then the
comparison `E_f(C) / g ⟶ E_f(C / g)` is an isomorphism of complexes. -/
theorem isIso_principalDecalageQuotSMulTopComparison (hg : ∀ n, IsSMulRegular (C.X n) g)
    (hH : ∀ n, IsSMulRegular ((C.moduleCatQuotSMulTop f).homology n) g) :
    IsIso (principalDecalageQuotSMulTopComparison hC hCg) := by
  have (n : ℤ) : IsIso ((principalDecalageQuotSMulTopComparison hC hCg).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨principalDecalageQuotSMulTopComparison_f_injective hC hCg (hg _),
        principalDecalageQuotSMulTopComparison_f_surjective hC hCg (hg _) (hH _)⟩
  exact HomologicalComplex.Hom.isIso_of_components _

end CochainComplex
