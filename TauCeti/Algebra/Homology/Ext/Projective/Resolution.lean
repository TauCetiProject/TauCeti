/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.LinearYonedaObj
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import TauCeti.Algebra.Homology.LinearYoneda

/-!
# Computing `Ext` from projective resolutions

Mathlib computes `Extⁿ(X, Y)` from a projective resolution `R` of `X` as the `n`-th cohomology of
the complex `Hom(R, Y)`: `CategoryTheory.ProjectiveResolution.extMk` builds a class from a cocycle,
`extMk_surjective` says every class arises that way, and `extMk_eq_zero_iff` identifies the
coboundaries. Mathlib also packages the computation as an isomorphism of modules
`CategoryTheory.ProjectiveResolution.extIsoHomologyLinearYonedaObj` from `Extⁿ(X, Y)` to the
cohomology `Hⁿ(Hom(R, Y))`.

This file relates the two descriptions: `extIsoHomologyLinearYonedaObj` sends the class
`extMk f` of a cocycle `f` to `(-1) ^ (n (n + 1) / 2)` times the cohomology class of `f`. The sign
comes from the sign conventions of the complex of morphisms used to define `Ext`, and it does not
depend on the resolution. Hence the isomorphism is natural: for a morphism `f : X ⟶ X'` lifted to a
chain map `φ` between projective resolutions, precomposition with `f` on `Ext` corresponds to the
map on cohomology induced by `φ`. In particular computing `Ext` from two resolutions of the same
object related by a chain map gives the same answer.

The file also characterises the vanishing of `Extⁿ(X, Y)` through the exactness of `Hom(R, Y)` in
degree `n`: in degree `n + 1`, every cocycle `f : Rₙ₊₁ ⟶ Y` is a coboundary; in degree `0`,
every morphism `R₀ ⟶ Y` killed by `R₁ ⟶ R₀` is zero.

It then records the degenerate case of the computation. If the two differentials of `R`
adjacent to a degree `n + 1` die against `Y` -- that is, if `d (n + 2) (n + 1) ≫ f = 0` for every
`f : Rₙ₊₁ ⟶ Y` and `d (n + 1) n ≫ g = 0` for every `g : Rₙ ⟶ Y` -- then in that degree no cocycle
condition and no coboundary survives, and `Extⁿ⁺¹(X, Y)` *is* the term `Hom(Rₙ₊₁, Y)`, linearly
over the coefficient ring.

In degree `0` only the differential `d 1 0` matters: if it dies against `Y`, then precomposition
with the augmentation identifies `Ext⁰(X, Y) = Hom(X, Y)` with `Hom(R₀, Y)`.

At the other extreme, a resolution whose terms vanish from degree `n` on bounds the projective
dimension of `X` by `n`.

## Main definitions

* `CategoryTheory.ProjectiveResolution.extLinearEquiv`: the linear equivalence
  `Hom(Rₙ₊₁, Y) ≃ₗ Extⁿ⁺¹(X, Y)`, sending `f` to its class.
* `CategoryTheory.ProjectiveResolution.homLinearEquiv`: the linear equivalence
  `Hom(X, Y) ≃ₗ Hom(R₀, Y)`, precomposition with the augmentation.

## Main results

* `CategoryTheory.ProjectiveResolution.Q_map_π'_comp_extMk_hom`: in the derived category, the class
  `extMk f` is given by the morphism of complexes `R ⟶ Y[n]` that the cocycle `f` defines.
* `CategoryTheory.ProjectiveResolution.extIsoHomologyLinearYonedaObj_hom_extMk`: the comparison
  `Extⁿ(X, Y) ≅ Hⁿ(Hom(R, Y))` sends `extMk f` to the class of `f`, up to a sign depending only on
  `n`.
* `CategoryTheory.ProjectiveResolution.exists_extMk_iCycles_eq`: every class in `Extⁿ(X, Y)` is the
  class `extMk` of an element of the module of cycles of `Hom(R, Y)`.
* `CategoryTheory.ProjectiveResolution.extIsoHomologyLinearYonedaObj_hom_mk₀_comp`: the comparison
  is natural with respect to chain maps between resolutions lifting a morphism, and
  `CategoryTheory.ProjectiveResolution.extIsoHomologyLinearYonedaObj_hom_comp_homologyMap` is the
  case of two resolutions of the same object.
* `CategoryTheory.ProjectiveResolution.subsingleton_ext_iff_exactAt`: `Extⁿ(X, Y)` vanishes if and
  only if `Hom(R, Y)` is exact in degree `n`.
* `CategoryTheory.ProjectiveResolution.hasProjectiveDimensionLT`: a projective resolution whose
  terms vanish from degree `n` on gives `HasProjectiveDimensionLT X n`.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Sections 2.2 and 2.4, for independence of
  `Ext` from the resolution, and Section 2.5, for `Ext` computed from a projective resolution.
-/

public section

namespace CategoryTheory.ProjectiveResolution

open CategoryTheory.Abelian

universe w w' v u t

open Limits HomologicalComplex CochainComplex.HomComplex

section DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- After precomposition with the resolution, the class of a cocycle is the image in the derived
category of the morphism of complexes that the cocycle defines. -/
@[reassoc]
theorem Q_map_π'_comp_extMk_hom [HasExt.{w} C] [HasDerivedCategory.{w'} C] {X Y : C}
    (R : ProjectiveResolution X) {n : ℕ} (f : R.complex.X n ⟶ Y) (m : ℕ) (hm : n + 1 = m)
    (hf : R.complex.d m n ≫ f = 0) :
    (DerivedCategory.Q.map R.π' ≫ (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app X) ≫
        (R.extMk f m hm hf).hom =
      ShiftedHom.map (Cocycle.equivHomShift.symm
          (Cocycle.toSingleMk ((R.cochainComplexXIso (-n) n rfl).hom ≫ f) (by simp) (-m)
            (by lia) (by simpa [cochainComplex_d _ _ _ _ _ rfl rfl]))) DerivedCategory.Q ≫
        ((DerivedCategory.singleFunctorIsoCompQ C 0).inv.app Y)⟦(n : ℤ)⟧' := by
  rw [extMk_hom]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, Category.assoc, Iso.inv_hom_id_app_assoc]
  exact IsIso.hom_inv_id_assoc _ _

end DerivedCategory

section Comparison

variable {C : Type u} [Category.{v} C] [Abelian C] {k : Type t} [Ring k] [Linear k C]

/-- The cohomology class of a cocycle of `Hom(K, Y)`, read through Mathlib's
`ChainComplex.linearYonedaObjHomologyIso`, is the class of the corresponding cocycle of the
complex of morphisms; this is the composite of the three isomorphisms defining it. -/
private theorem homologyπ_comp_linearYonedaObjHomologyIso_hom (K : ChainComplex C ℕ) (Y : C)
    (n : ℕ) :
    (K.linearYonedaObj k Y).homologyπ n ≫ (K.linearYonedaObjHomologyIso k Y n n rfl).hom =
      ((K.linearYonedaObj k Y).extendCyclesIso ComplexShape.embeddingUpNat rfl).inv ≫
        cyclesMap (K.extendLinearYonedaObjIso k Y).hom n ≫
        (linearLeftHomologyData' k _ _ _ _ _ (by simp) (by simp)).cyclesIso.hom ≫
        (linearLeftHomologyData' k _ _ _ _ _ (by simp) (by simp)).π := by
  simp only [ChainComplex.linearYonedaObjHomologyIso, Iso.trans_hom, Iso.symm_hom,
    homologyπ_extendHomologyIso_inv_assoc, homologyMapIso_hom, homologyπ_naturality_assoc]
  congr 2
  exact (linearLeftHomologyData' k _ _ _ _ _ (by simp) (by simp)).homologyπ_comp_homologyIso_hom

/-- In degree `n`, Mathlib's `ChainComplex.extendLinearYonedaObjIso` sends a morphism
`f : Kₙ ⟶ Y` to `(-1) ^ (n (n + 1) / 2)` times the cochain of the complex of morphisms given by
`f`. -/
private theorem extendLinearYonedaObjIso_hom_f_extendXIso_inv (K : ChainComplex C ℕ) (Y : C)
    (n : ℕ) (f : K.X n ⟶ Y) :
    (K.extendLinearYonedaObjIso k Y).hom.f n
      (((K.linearYonedaObj k Y).extendXIso ComplexShape.embeddingUpNat rfl).inv f) =
      ((n : ℤ) * (n + 1) / 2).negOnePow • Cochain.toSingleMk
        ((K.extendXIso ComplexShape.embeddingDownNat (by simp)).hom ≫ f) (p := -n) (by simp) := by
  simp only [ChainComplex.extendLinearYonedaObjIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    comp_f, ComplexShape.Embedding.extendFunctor_map]
  rw [extendMap_f _ _ (i := n) (i' := (n : ℤ)) rfl, ιStupidTrunc_f,
    ιStupidTruncf'_eq _ _ (i := n) (i' := (n : ℤ)) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ModuleCat.comp_apply, Iso.inv_hom_id_apply,
    restrictionXIso, eqToIso_refl, Iso.refl_hom, ModuleCat.id_apply,
    ChainComplex.linearYonedaObjIso, Hom.isoOfComponents_hom_f]
  rw [ChainComplex.linearYonedaObjXIso_hom_apply K k Y (-n) n n f rfl (by simp)]

variable [HasExt.{v} C] {X Y : C}

/-- **`Ext` from a projective resolution, on cocycles.** For a projective resolution `P` of `X`
and a cocycle `z` of `Hom(P, Y)` in degree `n`, Mathlib's comparison
`Extⁿ(X, Y) ≅ Hⁿ(Hom(P, Y))` sends the class `extMk` of `z` to `(-1) ^ (n (n + 1) / 2)` times the
cohomology class of `z`. -/
theorem extIsoHomologyLinearYonedaObj_hom_extMk (P : ProjectiveResolution X) (n : ℕ)
    (z : (P.complex.linearYonedaObj k Y).cycles n) :
    (P.extIsoHomologyLinearYonedaObj (R := k) Y n).hom
        (P.extMk ((P.complex.linearYonedaObj k Y).iCycles n z) (n + 1) rfl
          (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) z)) =
      ((n : ℤ) * (n + 1) / 2).negOnePow • (P.complex.linearYonedaObj k Y).homologyπ n z := by
  set ε := ((n : ℤ) * (n + 1) / 2).negOnePow
  have hf := TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) z
  let K := P.complex.linearYonedaObj k Y
  let h := linearLeftHomologyData' k (P.complex.extend ComplexShape.embeddingDownNat)
    ((CochainComplex.singleFunctor C 0).obj Y) ((ComplexShape.up ℤ).prev n) n
    ((ComplexShape.up ℤ).next n) (by simp) (by simp)
  let w := cyclesMap (P.complex.extendLinearYonedaObjIso k Y).hom n
    ((K.extendCyclesIso ComplexShape.embeddingUpNat rfl).inv z)
  -- The cocycle of the complex of morphisms corresponding to `z` is `ε` times the cocycle
  -- `toSingleMk` that defines `extMk`.
  have h₁ : (h.cyclesIso.hom w).val = ε • Cochain.toSingleMk
      ((P.complex.extendXIso ComplexShape.embeddingDownNat (by simp)).hom ≫ K.iCycles n z)
        (p := -n) (by simp) := by
    have e₁ := ConcreteCategory.congr_hom h.cyclesIso_hom_comp_i w
    have e₂ := ConcreteCategory.congr_hom
      (cyclesMap_i (P.complex.extendLinearYonedaObjIso k Y).hom n)
      ((K.extendCyclesIso ComplexShape.embeddingUpNat rfl).inv z)
    have e₃ := ConcreteCategory.congr_hom
      (K.extendCyclesIso_inv_iCycles ComplexShape.embeddingUpNat (j := n) rfl) z
    exact e₁.trans (e₂.trans ((congrArg _ e₃).trans
      (extendLinearYonedaObjIso_hom_f_extendXIso_inv P.complex Y n (K.iCycles n z))))
  have h₂ : (P.complex.linearYonedaObjHomologyIso k Y n n rfl).hom (K.homologyπ n z) =
      CohomologyClass.mk (h.cyclesIso.hom w) :=
    ConcreteCategory.congr_hom (homologyπ_comp_linearYonedaObjHomologyIso_hom P.complex Y n) z
  have h₃ : (P.complex.linearYonedaObjHomologyIso k Y n n rfl).hom (K.homologyπ n z) =
      ε • P.extEquivCohomologyClass (P.extMk (K.iCycles n z) (n + 1) rfl hf) := by
    rw [h₂, extEquivCohomologyClass_extMk, Units.smul_def]
    exact (congrArg CohomologyClass.mk (Cocycle.ext (h₁.trans (Units.smul_def _ _)))).trans
      (map_zsmul (CohomologyClass.mkAddMonoidHom _ _ _) (ε : ℤ) _)
  -- As `ε * ε = 1`, the class of `extMk` is `ε` times the image of the cohomology class of `z`.
  have h₄ : P.extEquivCohomologyClass (P.extMk (K.iCycles n z) (n + 1) rfl hf) =
      ε • (P.complex.linearYonedaObjHomologyIso k Y n n rfl).hom (K.homologyπ n z) := by
    refine Eq.trans ?_ (congrArg (ε • ·) h₃.symm)
    exact (one_smul ℤˣ _).symm.trans
      ((congrArg (· • _) (Int.units_mul_self ε).symm).trans (smul_smul ε ε _).symm)
  change (P.complex.linearYonedaObjHomologyIso k Y n n rfl).inv
    (P.extEquivCohomologyClass (P.extMk (K.iCycles n z) (n + 1) rfl hf)) = _
  rw [h₄, Units.smul_def, map_zsmul, Iso.hom_inv_id_apply, Units.smul_def]

variable (k) in
/-- Every class in `Extⁿ(X, Y)` is the class `extMk` of a cocycle `z` of the complex of `k`-modules
`Hom(P, Y)`. This is Mathlib's `CategoryTheory.ProjectiveResolution.extMk_surjective` with the
cocycle as an element of the module of cycles, to which `extIsoHomologyLinearYonedaObj_hom_extMk`
applies. -/
theorem exists_extMk_iCycles_eq (P : ProjectiveResolution X) (n : ℕ) (x : Ext X Y n) :
    ∃ z : (P.complex.linearYonedaObj k Y).cycles n,
      P.extMk ((P.complex.linearYonedaObj k Y).iCycles n z) (n + 1) rfl
        (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) z) = x := by
  set ε := ((n : ℤ) * (n + 1) / 2).negOnePow
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective
    ((P.complex.linearYonedaObj k Y).homologyπ n)).1 inferInstance
    (ε • (P.extIsoHomologyLinearYonedaObj (R := k) Y n).hom x)
  refine ⟨z, (ModuleCat.mono_iff_injective (P.extIsoHomologyLinearYonedaObj (R := k) Y n).hom).1
    inferInstance ?_⟩
  rw [extIsoHomologyLinearYonedaObj_hom_extMk, hz, smul_smul, Int.units_mul_self, one_smul]

/-- **`Ext` from projective resolutions is natural.** Let `φ : P ⟶ Q` be a chain map between
projective resolutions of `X` and `X'` lifting `f : X ⟶ X'`. Under Mathlib's comparisons
`Extⁿ(-, Y) ≅ Hⁿ(Hom(-, Y))`, precomposition with `f` on `Ext` is the map on cohomology induced by
`φ`. -/
theorem extIsoHomologyLinearYonedaObj_hom_mk₀_comp {X' : C} (f : X ⟶ X')
    (P : ProjectiveResolution X) (Q : ProjectiveResolution X') (φ : P.complex ⟶ Q.complex)
    (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f) (n : ℕ) (x : Ext X' Y n) :
    (P.extIsoHomologyLinearYonedaObj (R := k) Y n).hom ((Ext.mk₀ f).comp x (zero_add n)) =
      homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Y).map φ.op) n
        ((Q.extIsoHomologyLinearYonedaObj (R := k) Y n).hom x) := by
  set ε := ((n : ℤ) * (n + 1) / 2).negOnePow
  obtain ⟨z, rfl⟩ := Q.exists_extMk_iCycles_eq k n x
  let ψ : Hom P Q f := ⟨φ, by simpa using comm⟩
  rw [mk₀_comp_extMk _ _ _ _ ψ]
  -- Precomposing `z` with `φ` is the image of `z` under the map of cocycles induced by `φ`.
  have e₁ := TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply (Y := Y) φ n z
  have e₂ : P.extMk (ψ.hom.f n ≫ (Q.complex.linearYonedaObj k Y).iCycles n z) (n + 1) rfl
      (by
        change P.complex.d (n + 1) n ≫ φ.f n ≫ _ = 0
        rw [← e₁]
        exact TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) _) = P.extMk
        ((P.complex.linearYonedaObj k Y).iCycles n
          (cyclesMap ((TauCeti.ChainComplex.linearYonedaFunctor k Y).map φ.op) n z)) (n + 1) rfl
        (TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1) _) := by
    congr 1
    exact e₁.symm
  rw [e₂, extIsoHomologyLinearYonedaObj_hom_extMk, extIsoHomologyLinearYonedaObj_hom_extMk P n
    (cyclesMap ((TauCeti.ChainComplex.linearYonedaFunctor k Y).map φ.op) n z)]
  exact (congrArg (ε • ·)
    (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply φ n z).symm).trans
    (map_zsmul (homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Y).map φ.op) n).hom
      (ε : ℤ) _).symm

/-- **`Ext` computed from two resolutions related by a chain map.** If `φ : P ⟶ Q` is a chain map
between projective resolutions of `X` lying over the identity of `X`, then computing `Extⁿ(X, Y)`
from `Q` and precomposing with `φ` gives the computation from `P`. -/
theorem extIsoHomologyLinearYonedaObj_hom_comp_homologyMap (P Q : ProjectiveResolution X)
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0) (n : ℕ) :
    (Q.extIsoHomologyLinearYonedaObj (R := k) Y n).hom ≫
        homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Y).map φ.op) n =
      (P.extIsoHomologyLinearYonedaObj (R := k) Y n).hom := by
  ext x
  refine (extIsoHomologyLinearYonedaObj_hom_mk₀_comp (𝟙 X) P Q φ
    (comm.trans (Category.comp_id _).symm) n x).symm.trans ?_
  rw [Ext.mk₀_id_comp]
  rfl

end Comparison

variable {C : Type u} [Category.{v} C] [Abelian C]

section SubsingletonHom

variable [HasExt.{w} C] {X Y : C}

/-- If the degree-`n` term of a projective resolution has no nonzero morphism to `Y`, then
`Extⁿ(X,Y)` vanishes. No condition on the neighboring terms is needed. -/
theorem subsingleton_ext_of_subsingleton_hom (R : ProjectiveResolution X) (n : ℕ)
    [Subsingleton (R.complex.X n ⟶ Y)] : Subsingleton (Ext.{w} X Y n) := by
  apply subsingleton_of_forall_eq 0
  intro α
  obtain ⟨f, hf, rfl⟩ := R.extMk_surjective α (n + 1) rfl
  obtain rfl : f = 0 := Subsingleton.elim _ _
  simp

end SubsingletonHom

section Vanishing

variable [HasExt.{w} C] {X Y : C} (P : ProjectiveResolution X)

/-- `Ext⁰(X, Y) = Hom(X, Y)` vanishes exactly when every morphism `P₀ ⟶ Y` killed by the
differential `P₁ ⟶ P₀` of a projective resolution `P` of `X` is zero. -/
theorem subsingleton_ext_zero_iff :
    Subsingleton (Ext.{w} X Y 0) ↔ ∀ f : P.complex.X 0 ⟶ Y, P.complex.d 1 0 ≫ f = 0 → f = 0 := by
  rw [Ext.homEquiv₀.subsingleton_congr]
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 X
  refine ⟨fun _ f hf ↦ ?_, fun h ↦ ⟨fun g g' ↦ ?_⟩⟩
  · -- `X` is the cokernel of `P₁ ⟶ P₀`, so `f` factors through `X`.
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' P.isColimitCokernelCofork f hf
    rw [← hl, ← e.hom_inv_id_assoc l, Subsingleton.elim (e.inv ≫ l) 0]
    simp
  · refine sub_eq_zero.1 ((cancel_epi (P.π.f 0 ≫ e.hom)).1 ?_)
    rw [comp_zero]
    exact h _ (by simp only [Category.assoc, P.complex_d_comp_π_f_zero_assoc, zero_comp])

/-- `Extⁿ⁺¹(X, Y)` vanishes exactly when, for a projective resolution `P` of `X`, every cocycle
`Pₙ₊₁ ⟶ Y` of the complex `Hom(P, Y)` is a coboundary. -/
theorem subsingleton_ext_succ_iff (n : ℕ) :
    Subsingleton (Ext.{w} X Y (n + 1)) ↔
      ∀ f : P.complex.X (n + 1) ⟶ Y, P.complex.d (n + 2) (n + 1) ≫ f = 0 →
        ∃ g : P.complex.X n ⟶ Y, P.complex.d (n + 1) n ≫ g = f := by
  refine ⟨fun _ f hf ↦ ?_, fun h ↦ subsingleton_of_forall_eq 0 fun α ↦ ?_⟩
  · exact (P.extMk_eq_zero_iff f (n + 2) rfl hf n rfl).1 (Subsingleton.elim _ _)
  · obtain ⟨f, hf, rfl⟩ := P.extMk_surjective α (n + 2) rfl
    exact (P.extMk_eq_zero_iff f (n + 2) rfl hf n rfl).2 (h f hf)

variable (k : Type t) [Ring k] [Linear k C]

/-- `Ext X Y n` vanishes exactly when the complex `Hom(P, Y)` is exact in degree `n`, for any
projective resolution `P` of `X`. -/
theorem subsingleton_ext_iff_exactAt (n : ℕ) :
    Subsingleton (Ext.{w} X Y n) ↔ (P.complex.linearYonedaObj k Y).ExactAt n := by
  cases n with
  | zero => rw [subsingleton_ext_zero_iff P, ChainComplex.exactAt_linearYonedaObj_zero_iff]
  | succ n => rw [subsingleton_ext_succ_iff P, ChainComplex.exactAt_linearYonedaObj_succ_iff]

end Vanishing

/-- A projective resolution of `X` whose terms vanish from degree `n` on shows that `X` has
projective dimension less than `n`. -/
theorem hasProjectiveDimensionLT {X : C} (R : ProjectiveResolution X) (n : ℕ)
    (h : ∀ i, n ≤ i → Limits.IsZero (R.complex.X i)) : HasProjectiveDimensionLT X n := by
  let := HasExt.standard C
  refine HasProjectiveDimensionLT.mk fun i hi Y e ↦ ?_
  have : Subsingleton (R.complex.X i ⟶ Y) := ⟨fun f g ↦ (h i hi).eq_of_src f g⟩
  have := R.subsingleton_ext_of_subsingleton_hom (Y := Y) i
  exact Subsingleton.elim _ _

section LinearEquiv

variable {k : Type t} [Ring k] [Linear k C] [HasExt.{w} C] {X Y : C}

/-- If the two differentials of a projective resolution `R` of `X` adjacent to degree `n + 1`
become zero after applying `Hom(-, Y)`, then `Extⁿ⁺¹(X, Y)` is the degree `n + 1` term of that
`Hom`-complex, `k`-linearly. The class of `f` is `CategoryTheory.ProjectiveResolution.extMk f`. -/
noncomputable def extLinearEquiv (R : ProjectiveResolution X) (n : ℕ)
    (h₁ : ∀ f : R.complex.X (n + 1) ⟶ Y, R.complex.d (n + 2) (n + 1) ≫ f = 0)
    (h₂ : ∀ g : R.complex.X n ⟶ Y, R.complex.d (n + 1) n ≫ g = 0) :
    (R.complex.X (n + 1) ⟶ Y) ≃ₗ[k] Ext.{w} X Y (n + 1) := by
  refine LinearEquiv.ofBijective
    { toFun := fun f => R.extMk f (n + 2) rfl (h₁ f)
      map_add' := fun f g => (R.add_extMk f g (n + 2) rfl (h₁ f) (h₁ g)).symm
      map_smul' := fun c f => ?_ } ⟨?_, ?_⟩
  · dsimp
    rw [Ext.smul_eq_comp_mk₀, R.extMk_comp_mk₀]
    congr 1
    rw [Linear.comp_smul, Category.comp_id]
  · rw [← LinearMap.ker_eq_bot]
    ext f
    simp only [LinearMap.mem_ker, Submodule.mem_bot, LinearMap.coe_mk, AddHom.coe_mk]
    rw [R.extMk_eq_zero_iff f (n + 2) rfl (h₁ f) n rfl]
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ h₂ g, fun hf ↦ ⟨0, by simp [hf]⟩⟩
  · intro α
    obtain ⟨f, hf, rfl⟩ := R.extMk_surjective α (n + 2) rfl
    exact ⟨f, rfl⟩

@[simp]
theorem extLinearEquiv_apply (R : ProjectiveResolution X) (n : ℕ)
    (h₁ : ∀ f : R.complex.X (n + 1) ⟶ Y, R.complex.d (n + 2) (n + 1) ≫ f = 0)
    (h₂ : ∀ g : R.complex.X n ⟶ Y, R.complex.d (n + 1) n ≫ g = 0)
    (f : R.complex.X (n + 1) ⟶ Y) :
    extLinearEquiv (k := k) R n h₁ h₂ f = R.extMk f (n + 2) rfl (h₁ f) :=
  (rfl)

omit [HasExt.{w} C] in
/-- If the differential `R₁ ⟶ R₀` of a projective resolution `R` of `X` becomes zero after applying
`Hom(-, Y)`, then precomposition with the augmentation is a `k`-linear equivalence from
`Hom(X, Y)` to `Hom(R₀, Y)`. -/
noncomputable def homLinearEquiv (R : ProjectiveResolution X)
    (h : ∀ f : R.complex.X 0 ⟶ Y, R.complex.d 1 0 ≫ f = 0) :
    (X ⟶ Y) ≃ₗ[k] (R.complex.X 0 ⟶ Y) :=
  LinearEquiv.ofBijective (Linear.leftComp k Y (R.π.f 0)) ⟨fun _ _ hfg ↦ (cancel_epi _).1 hfg,
    fun f ↦ ⟨_, (CokernelCofork.IsColimit.desc' R.isColimitCokernelCofork f (h f)).property⟩⟩

omit [HasExt.{w} C] in
@[simp]
theorem homLinearEquiv_apply (R : ProjectiveResolution X)
    (h : ∀ f : R.complex.X 0 ⟶ Y, R.complex.d 1 0 ≫ f = 0) (f : X ⟶ Y) :
    homLinearEquiv (k := k) R h f = R.π.f 0 ≫ f :=
  (rfl)

omit [HasExt.{w} C] in
/-- The inverse of `homLinearEquiv` factors a map `R₀ ⟶ Y` through the augmentation. -/
@[reassoc (attr := simp)]
theorem π_f_zero_comp_homLinearEquiv_symm_apply (R : ProjectiveResolution X)
    (h : ∀ f : R.complex.X 0 ⟶ Y, R.complex.d 1 0 ≫ f = 0) (g : R.complex.X 0 ⟶ Y) :
    R.π.f 0 ≫ (homLinearEquiv (k := k) R h).symm g = g :=
  (homLinearEquiv (k := k) R h).apply_symm_apply g

end LinearEquiv

end CategoryTheory.ProjectiveResolution
