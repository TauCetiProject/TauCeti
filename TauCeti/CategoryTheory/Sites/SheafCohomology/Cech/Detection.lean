/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.DegreeZero

import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Leray.Basic

/-!
# Detecting cohomology classes by a Čech cover

A morphism of abelian sheaves inducing zero on first Čech cohomology for a cover of
the terminal object kills each degree-one derived class that restricts to zero on that
cover. Taking the identity recovers detection when first Čech cohomology vanishes. The argument
corrects the local primitives of a resolution cocycle by a Čech `0`-cochain of the sheaf whose
differential represents the discrepancies between them on the intersections.
In higher degrees, vanishing of the lower cohomology groups on the intersections
allows dimension shifting in both Čech and sheaf cohomology.

See Stacks Project, Theorem 59.22.4 (tag 03P2), for the affine acyclicity argument
that uses this detection criterion.
-/

public noncomputable section

open CategoryTheory Limits Opposite HomologicalComplex

namespace TauCeti.CategoryTheory

universe u v w

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{v}] {ι : Type v} (U : ι → C) {T : C} (hT : IsTerminal T)

private abbrev cech (F : Sheaf J AddCommGrpCat.{v}) := (cechComplexFunctor U).obj F.obj

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- Local primitives of a resolution cocycle give a primitive in degree-zero Čech cochains. -/
private theorem exists_local_cech_primitive
    {F : Sheaf J AddCommGrpCat.{v}} (R : InjectiveResolution F)
    (s : (R.cocomplex.X 1).obj.obj (op T))
    (hs : (R.cocomplex.d 1 2).hom.app (op T) s = 0)
    (hx : ∀ i, (F.cohomologyPresheaf 1).map (hT.from (U i)).op
      (Sheaf.H'.resolutionClass (R.ι.f 0) R.ι_f_zero_comp_complex_d
        R.exact₀ R.cocomplex_exactAt_succ T s hs) = 0) :
    ∃ c : (cech U (R.cocomplex.X 0)).X 0,
      ((cechComplexFunctor U).map (R.cocomplex.d 0 1).hom).f 0 c =
        cechAugmentation₀ U hT (R.cocomplex.X 1).obj s := by
  let I₀ := R.cocomplex.X 0
  let I₁ := R.cocomplex.X 1
  let d := R.cocomplex.d 0 1
  have hA (W : C) (j k : ℕ) : Subsingleton ((R.cocomplex.X j).H' (k + 1) W) :=
    Abelian.Ext.subsingleton_of_injective _ (R.cocomplex.X j) k
  have hlocal (a : Fin 1 → ι) : ∃ b : I₀.obj.obj (op (∏ᶜ fun j ↦ U (a j))),
      d.hom.app (op (∏ᶜ fun j ↦ U (a j))) b =
        I₁.obj.map (hT.from (∏ᶜ fun j ↦ U (a j))).op s := by
    let V := ∏ᶜ fun j ↦ U (a j)
    let p : V ⟶ U (a 0) := Pi.π _ 0
    have hp : p ≫ hT.from (U (a 0)) = hT.from V := hT.hom_ext _ _
    have ex := congrArg ((F.cohomologyPresheaf 1).map p.op) (hx (a 0))
    rw [map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hp] at ex
    rw [Sheaf.H'.cohomologyPresheaf_map_resolutionClass] at ex
    exact (Sheaf.H'.resolutionClass_succ_eq_zero_iff (R.ι.f 0)
      R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ V (hA V) _ _).mp ex
  exact exists_cechComplexFunctor_map_f_eq U I₀.obj d.hom 0 (cechAugmentation₀ U hT I₁.obj s)
    fun a ↦ (hlocal a).imp fun b hb ↦
      hb.trans (cechAugmentation₀_comp_cechXIso_hom_π_apply U hT I₁.obj a s).symm

/-- A coefficient morphism inducing zero on first Čech cohomology for a cover of the
terminal object kills degree-one classes that vanish on the members of that cover. -/
theorem cohomologyPresheafFunctor_map_app_one_eq_zero_of_homologyMap_eq_zero
    (hU : J.CoversTop U) {F F' : Sheaf J AddCommGrpCat.{v}} (φ : F ⟶ F')
    (R : InjectiveResolution F) (R' : InjectiveResolution F')
    (h : homologyMap ((cechComplexFunctor U).map φ.hom) 1 = 0)
    (x : (F.cohomologyPresheaf 1).obj (op T))
    (hx : ∀ i, (F.cohomologyPresheaf 1).map (hT.from (U i)).op x = 0) :
    ((Sheaf.cohomologyPresheafFunctor J 1).map φ).app (op T) x = 0 := by
  let I₁ := R.cocomplex.X 1
  let a := R.ι.f 0
  let d := R.cocomplex.d 0 1
  have hA (W : C) (j k : ℕ) : Subsingleton ((R.cocomplex.X j).H' (k + 1) W) :=
    Abelian.Ext.subsingleton_of_injective _ (R.cocomplex.X j) k
  obtain ⟨s, hs, rfl⟩ := Sheaf.H'.resolutionClass_surjective (R.ι.f 0)
    R.ι_f_zero_comp_complex_d R.exact₀ R.cocomplex_exactAt_succ T (hA T) x
  obtain ⟨c, hc⟩ := exists_local_cech_primitive U hT R s hs hx
  have hzero : (cech U I₁).d 0 1 (((cechComplexFunctor U).map d.hom).f 0 c) = 0 := by
    rw [hc]
    exact ConcreteCategory.congr_hom (cechAugmentation₀_comp_d U hT I₁.obj) s
  let G := sheafToPresheaf J AddCommGrpCat.{v} ⋙ cechComplexFunctor U
  let E (n : ℕ) := G ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (ComplexShape.up ℕ) n
  let S := ShortComplex.mk a d R.ι_f_zero_comp_complex_d
  have hS : (S.map (E 1)).Exact :=
    R.exact₀.map_of_mono_of_preservesKernel (E 1) inferInstance inferInstance
  have : Mono ((S.map G).f.f 2) := (E 2).map_mono a
  let ψ := InjectiveResolution.desc φ R' R
  let S' := ShortComplex.mk (R'.ι.f 0) (R'.cocomplex.d 0 1) R'.ι_f_zero_comp_complex_d
  let τ : S ⟶ S' := ShortComplex.Hom.mk φ (ψ.f 0) (ψ.f 1)
    (InjectiveResolution.desc_commutes_zero φ R' R).symm (ψ.comm 0 1)
  -- Correct the transported local primitives using the vanishing on Čech cohomology.
  obtain ⟨w, hdw, hw⟩ := ShortComplex.Hom.addCommGrpCat_exists_d_eq_zero_and_f_eq
    (S := S.map G) (T := S'.map G) (G.mapShortComplex.map τ) (l := 2) hS
    ((addCommGrpCat_homologyMap_eq_zero_iff (cech U F) 1
      ((cechComplexFunctor U).map φ.hom) (k := 0) (m := 2) (ComplexShape.prev_eq' _ (by simp))
      (ComplexShape.next_eq' _ (by simp))).mp h) c hzero
  obtain ⟨t, ht⟩ := exists_global_of_cech_zero U hT hU (R'.cocomplex.X 0) w hdw
  have hMono : Mono (cechAugmentation₀ U hT (R'.cocomplex.X 1).obj) :=
    mono_cechAugmentation₀_of_quasiIsoAt U hT _
      (quasiIsoAt_cechAugmentation_zero_of_coversTop U hT hU (R'.cocomplex.X 1))
  rw [Sheaf.H'.cohomologyPresheafFunctor_map_app_resolutionClass _ _ _ _ _ (R'.ι.f 0)
    R'.ι_f_zero_comp_complex_d R'.exact₀ R'.cocomplex_exactAt_succ
    (InjectiveResolution.desc_commutes_zero φ R' R)]
  refine (Sheaf.H'.resolutionClass_succ_eq_zero_iff (R'.ι.f 0) R'.ι_f_zero_comp_complex_d
    R'.exact₀ R'.cocomplex_exactAt_succ T
    (fun j n ↦ Abelian.Ext.subsingleton_of_injective _ (R'.cocomplex.X j) n) _ _).mpr ⟨t, ?_⟩
  apply (AddCommGrpCat.mono_iff_injective _).mp hMono
  exact (augmentation₀_naturality_apply U hT _ (R'.cocomplex.d 0 1).hom t).symm.trans
    ((congrArg _ ht).trans (hw.trans ((congrArg (((cechComplexFunctor U).map
      (ψ.f 1).hom).f 0) hc).trans (augmentation₀_naturality_apply U hT _ (ψ.f 1).hom s))))

/-- If the first Čech cohomology vanishes, restrictions to a covering family
detect zero in degree-one sheaf cohomology. -/
theorem cohomologyPresheaf_one_eq_zero_of_cechExactAt
    (hU : J.CoversTop U) {F : Sheaf J AddCommGrpCat.{v}} (R : InjectiveResolution F)
    (h : ((cechComplexFunctor U).obj F.obj).ExactAt 1)
    (x : (F.cohomologyPresheaf 1).obj (op T))
    (hx : ∀ i, (F.cohomologyPresheaf 1).map (hT.from (U i)).op x = 0) :
    x = 0 := by
  have hz := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp h
  have hmap := cohomologyPresheafFunctor_map_app_one_eq_zero_of_homologyMap_eq_zero
    U hT hU (𝟙 F) R R (hz.eq_of_src _ _) x hx
  simpa using hmap

section Higher

open Abelian

variable [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]

omit [HasFiniteProducts C] in
private theorem injectiveCokernel_restrict_eq_zero
    {F : Sheaf J AddCommGrpCat.{v}} {W : C} (f : W ⟶ T) (n : ℕ)
    (y : (cokernel (Injective.ι F)).H' (n + 1) T)
    (hy : (F.cohomologyPresheaf (n + 2)).map f.op
      (y.comp (injectiveCokernelSequence_shortExact F).extClass rfl) = 0) :
    ((cokernel (Injective.ι F)).cohomologyPresheaf (n + 1)).map f.op y = 0 := by
  let Q := cokernel (Injective.ι F)
  let hS := injectiveCokernelSequence_shortExact F
  let Z := (freeYonedaSheafFunctor J).obj W
  let a := Ext.mk₀ ((freeYonedaSheafFunctor J).map f)
  have heq := F.cohomologyPresheaf_map_apply f (n + 2) (y.comp hS.extClass rfl)
  have hcomp : (a.comp y (zero_add (n + 1))).comp hS.extClass rfl = 0 :=
    (Ext.comp_assoc a y hS.extClass (zero_add (n + 1)) rfl (by omega)).trans (heq.symm.trans hy)
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃ Z hS _ rfl hcomp
  have : Subsingleton (Ext Z (Injective.under F) (n + 1)) :=
    Ext.subsingleton_of_injective _ _ _
  exact (Q.cohomologyPresheaf_map_apply f (n + 1) y).trans <| hz.symm.trans <| by
    rw [Subsingleton.elim z 0, Ext.zero_comp]
    rfl

private theorem cechCokernel_exactAt
    {F : Sheaf J AddCommGrpCat.{v}} (n : ℕ)
    (hF : ∀ (m : ℕ) (a : Fin (m + 1) → ι),
      Subsingleton (F.H' 1 (∏ᶜ fun j ↦ U (a j))))
    (h : (cech U F).ExactAt (n + 2)) :
    (cech U (cokernel (Injective.ι F))).ExactAt (n + 1) := by
  let hS := cechInjectiveCokernelSequence_shortExact U hF
  have hI : IsZero ((cech U (Injective.under F)).homology (n + 1)) :=
    (exactAt_cechComplexFunctor_obj_obj_of_injective U (Injective.under F) n).isZero_homology
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
    ((hS.homology_exact₃ (n + 1) (n + 2) rfl).isZero_X₂
      (hI.eq_of_src _ _) (h.isZero_homology.eq_of_tgt _ _))

/-- If lower positive cohomology vanishes on the intersections of a cover and the
degree-`n + 1` Čech cohomology vanishes, a degree-`n + 1` derived cohomology class
that restricts to zero on the cover is zero. -/
theorem cohomologyPresheaf_eq_zero_of_cechExactAt
    (hU : J.CoversTop U) (n : ℕ) {F : Sheaf J AddCommGrpCat.{v}}
    (hF : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ), k < n →
      Subsingleton (F.H' (k + 1) (∏ᶜ fun j ↦ U (a j))))
    (h : ((cechComplexFunctor U).obj F.obj).ExactAt (n + 1))
    (x : (F.cohomologyPresheaf (n + 1)).obj (op T))
    (hx : ∀ i, (F.cohomologyPresheaf (n + 1)).map (hT.from (U i)).op x = 0) :
    x = 0 := by
  induction n generalizing F with
  | zero =>
    exact cohomologyPresheaf_one_eq_zero_of_cechExactAt U hT hU
      (injectiveResolution F) h x hx
  | succ n ih =>
    let hS := injectiveCokernelSequence_shortExact F
    let Q := cokernel (Injective.ι F)
    let Z := (freeYonedaSheafFunctor J).obj T
    have : Subsingleton (Ext Z (Injective.under F) (n + 2)) :=
      Ext.subsingleton_of_injective _ _ _
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ Z hS x (Subsingleton.elim _ 0) rfl
    have hQ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ) (hk : k < n) :
        Subsingleton (Q.H' (k + 1) (∏ᶜ fun j ↦ U (a j))) :=
      Sheaf.H'.subsingleton_X₃ hS _ (k + 1)
        (Ext.subsingleton_of_injective _ _ _) (hF m a (k + 1) (by omega))
    have hyzero : y = 0 := ih hQ
      (cechCokernel_exactAt U n (fun m a ↦ hF m a 0 (by omega)) h) y
      (fun i ↦ injectiveCokernel_restrict_eq_zero (hT.from (U i)) n y
        ((congrArg (fun t : F.H' (n + 2) T ↦
          (F.cohomologyPresheaf (n + 2)).map (hT.from (U i)).op t) hy).trans (hx i)))
    exact hy.symm.trans (by rw [hyzero, Ext.zero_comp]; rfl)

end Higher

end TauCeti.CategoryTheory
