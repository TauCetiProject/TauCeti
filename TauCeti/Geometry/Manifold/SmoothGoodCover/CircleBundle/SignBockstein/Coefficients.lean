/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Bockstein
public import TauCeti.Algebra.Category.ModuleCat.ZModCoefficientSequence
public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Coefficient connecting maps under chain maps and homology identifications

The same lifted cycles compute the coefficient connecting maps before and after a
homology-preserving functor. This supplies the forgetful homology comparison in the
sign-character line computation.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti

section MapCoefficientDelta

open CategoryTheory.Limits HomologicalComplex

attribute [local instance] Functor.PreservesHomology.preservesKernel
  Functor.PreservesHomology.preservesCokernel
  NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels
  NormalEpiCategory.preservesMonomorphisms_of_preservesKernels

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
  {S : ShortComplex (CochainComplex C ℕ)} (hS : S.ShortExact)
  (hT : (S.map (F.mapHomologicalComplex (ComplexShape.up ℕ))).ShortExact)

/-- Mapping an actual lifted cycle agrees with the native comparison of cycle objects. -/
private theorem map_liftCycles_comp_mapCyclesIso_hom (K : CochainComplex C ℕ)
    {P : C} (i j : ℕ) (hj : (ComplexShape.up ℕ).next i = j)
    (a : P ⟶ K.X i) (ha : a ≫ K.d i j = 0) :
    let L := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
    L.liftCycles (F.map a) j hj (by
        change F.map a ≫ F.map (K.d i j) = 0
        rw [← F.map_comp, ha, F.map_zero]) ≫ ((K.sc i).mapCyclesIso F).hom =
      F.map (K.liftCycles a j hj ha) := by
  let L := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  apply (cancel_mono (F.map (K.iCycles i))).1
  have hi : ((K.sc i).mapCyclesIso F).hom ≫ F.map (K.iCycles i) = L.iCycles i :=
    (K.sc i).mapCyclesIso_hom_iCycles F
  rw [Category.assoc, hi, L.liftCycles_i, ← F.map_comp, K.liftCycles_i]

/-- The actual mapped coefficient diagram computes its connecting map on the same lifted cycle. -/
private theorem coefficient_δ_mapped_liftedCycle (n : ℕ) {P : C}
    (a₃ : P ⟶ S.X₃.cycles n) (a₂ : P ⟶ S.X₂.X n) (a₁ : P ⟶ S.X₁.X (n + 1))
    (h₂ : a₂ ≫ S.g.f n = a₃ ≫ S.X₃.iCycles n)
    (h₁ : a₁ ≫ S.f.f (n + 1) = a₂ ≫ S.X₂.d n (n + 1))
    (ha₁ : a₁ ≫ S.X₁.d (n + 1) (n + 2) = 0) :
    let K₃ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj S.X₃
    F.map a₃ ≫ ((S.X₃.sc n).mapCyclesIso F).inv ≫ K₃.homologyπ n ≫
        hT.δ n (n + 1) rfl ≫ ((S.X₁.sc (n + 1)).mapHomologyIso F).hom =
      F.map (S.X₁.liftCycles a₁ (n + 2)
        ((ComplexShape.up ℕ).next_eq' (Nat.add_assoc n 1 1)) ha₁ ≫ S.X₁.homologyπ (n + 1)) := by
  let K₁ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj S.X₁
  let K₃ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj S.X₃
  let c₁ := (S.X₁.sc (n + 1)).mapCyclesIso F
  let c₃ := (S.X₃.sc n).mapCyclesIso F
  have hn : (ComplexShape.up ℕ).next n = n + 1 := (ComplexShape.up ℕ).next_eq' rfl
  have hn' : (ComplexShape.up ℕ).next (n + 1) = n + 2 :=
    (ComplexShape.up ℕ).next_eq' (Nat.add_assoc n 1 1)
  have hx₃ : F.map (a₃ ≫ S.X₃.iCycles n) ≫ K₃.d n (n + 1) = 0 := by
    change F.map (a₃ ≫ S.X₃.iCycles n) ≫ F.map (S.X₃.d n (n + 1)) = 0
    rw [← F.map_comp]; simp
  have hx₁ : F.map a₁ ≫ K₁.d (n + 1) (n + 2) = 0 := by
    change F.map a₁ ≫ F.map (S.X₁.d (n + 1) (n + 2)) = 0
    rw [← F.map_comp, ha₁, F.map_zero]
  have hc₃ : K₃.liftCycles (F.map (a₃ ≫ S.X₃.iCycles n)) (n + 1) hn hx₃ =
      F.map a₃ ≫ c₃.inv := by
    apply (cancel_mono (K₃.iCycles n)).1
    rw [K₃.liftCycles_i, Category.assoc]
    have hi := (S.X₃.sc n).mapCyclesIso_inv_comp_iCycles F
    exact (F.map_comp _ _).trans (congrArg (F.map a₃ ≫ ·) hi.symm)
  have hc₁ : K₁.liftCycles (F.map a₁) (n + 2) hn' hx₁ ≫ c₁.hom =
      F.map (S.X₁.liftCycles a₁ (n + 2) hn' ha₁) :=
    map_liftCycles_comp_mapCyclesIso_hom F S.X₁ (n + 1) (n + 2) hn' a₁ ha₁
  have hδ := hT.δ_eq n (n + 1) rfl (F.map (a₃ ≫ S.X₃.iCycles n)) hx₃
    (F.map a₂) (by change F.map a₂ ≫ F.map (S.g.f n) = _; rw [← F.map_comp, h₂]) (F.map a₁)
    (by
      change F.map a₁ ≫ F.map (S.f.f (n + 1)) = F.map a₂ ≫ F.map (S.X₂.d n (n + 1))
      rw [← F.map_comp, h₁, F.map_comp]) (n + 2) hn'
  change K₃.liftCycles (F.map (a₃ ≫ S.X₃.iCycles n)) (n + 1) hn hx₃ ≫
      K₃.homologyπ n ≫ hT.δ n (n + 1) rfl =
    K₁.liftCycles (F.map a₁) (n + 2) hn' hx₁ ≫ K₁.homologyπ (n + 1) at hδ
  rw [hc₃] at hδ
  have hp : K₁.homologyπ (n + 1) ≫ ((S.X₁.sc (n + 1)).mapHomologyIso F).hom =
      c₁.hom ≫ F.map (S.X₁.homologyπ (n + 1)) :=
    (S.X₁.sc (n + 1)).homologyπ_comp_mapHomologyIso_hom F
  calc
    _ = (K₁.liftCycles (F.map a₁) (n + 2) hn' hx₁ ≫ K₁.homologyπ (n + 1)) ≫
        ((S.X₁.sc (n + 1)).mapHomologyIso F).hom := by
      simpa only [Category.assoc] using
        congrArg (· ≫ ((S.X₁.sc (n + 1)).mapHomologyIso F).hom) hδ
    _ = _ := by rw [Category.assoc, hp, ← Category.assoc, hc₁, F.map_comp]

/-- A homology-preserving functor transports the connecting map of the actual coefficient
sequence through the native homology identifications. The same lifted cycles compute both maps. -/
theorem coefficient_δ_map_homologyPreservingFunctor (n : ℕ) :
    hT.δ n (n + 1) rfl ≫ ((S.X₁.sc (n + 1)).mapHomologyIso F).hom =
      ((S.X₃.sc n).mapHomologyIso F).hom ≫ F.map (hS.δ n (n + 1) rfl) := by
  let K₃ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj S.X₃
  let c₃ := (S.X₃.sc n).mapCyclesIso F
  obtain ⟨P, a₃, a₂, a₁, h₂, h₁, ha₁, ha₃, hd⟩ := hS.exists_cycles_lift_δ (i := n) rfl
  have : Epi a₃ := ha₃
  have hn' : (ComplexShape.up ℕ).next (n + 1) = n + 2 :=
    (ComplexShape.up ℕ).next_eq' (Nat.add_assoc n 1 1)
  have ha₁' : a₁ ≫ S.X₁.d (n + 1) (n + 2) = 0 := by
    have h := ha₁
    erw [hn'] at h
    exact h
  let q := F.map a₃ ≫ c₃.inv ≫ K₃.homologyπ n
  have : Epi q := inferInstance
  apply (cancel_epi q).1
  have hq : q ≫ ((S.X₃.sc n).mapHomologyIso F).hom =
      F.map (a₃ ≫ S.X₃.homologyπ n) := by
    dsimp only [q]
    have hp : K₃.homologyπ n ≫ ((S.X₃.sc n).mapHomologyIso F).hom =
        c₃.hom ≫ F.map (S.X₃.homologyπ n) :=
      (S.X₃.sc n).homologyπ_comp_mapHomologyIso_hom F
    simp only [Category.assoc]
    rw [hp, Iso.inv_hom_id_assoc, F.map_comp]
  calc
    q ≫ hT.δ n (n + 1) rfl ≫ ((S.X₁.sc (n + 1)).mapHomologyIso F).hom =
        F.map (S.X₁.liftCycles a₁ (n + 2) hn' ha₁' ≫ S.X₁.homologyπ (n + 1)) :=
      by simpa only [q, Category.assoc] using
        coefficient_δ_mapped_liftedCycle F hT n a₃ a₂ a₁ h₂ h₁ ha₁'
    _ = F.map (a₃ ≫ S.X₃.homologyπ n ≫ hS.δ n (n + 1) rfl) :=
      congrArg F.map (by simpa only [hn'] using hd.symm)
    _ = q ≫ (((S.X₃.sc n).mapHomologyIso F).hom) ≫ F.map (hS.δ n (n + 1) rfl) := by
      exact ((congrArg F.map (Category.assoc _ _ _).symm).trans (F.map_comp _ _)).trans
        ((congrArg (· ≫ F.map (hS.δ n (n + 1) rfl)) hq.symm).trans (Category.assoc _ _ _))

end MapCoefficientDelta

section ChainCoefficientDelta

variable {C : Type*} [Category C] [Abelian C] (k : Type*) [Ring k] [Linear k C]
  {A B : ChainComplex C ℕ} [∀ n, Projective (A.X n)] [∀ n, Projective (B.X n)]
  {S : ShortComplex C}

/-- Precomposition with the same projective chain map commutes with coefficient connecting maps
for the native linear structure defining its cochains. -/
theorem linearYoneda_coefficient_δ_naturality (f : A ⟶ B) (hS : S.ShortExact) (n : ℕ) :
    (B.shortExact_map_linearYonedaObjFunctor k hS).δ n (n + 1) rfl ≫
        HomologicalComplex.homologyMap
          ((ChainComplex.linearYonedaFunctor k S.X₁).map f.op) (n + 1) =
      HomologicalComplex.homologyMap
          ((ChainComplex.linearYonedaFunctor k S.X₃).map f.op) n ≫
        (A.shortExact_map_linearYonedaObjFunctor k hS).δ n (n + 1) rfl := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (S.mapNatTrans (_root_.ChainComplex.linearYonedaObjFunctorMap k f))
    (B.shortExact_map_linearYonedaObjFunctor k hS)
    (A.shortExact_map_linearYonedaObjFunctor k hS) n (n + 1) rfl
  simp only [ShortComplex.mapNatTrans_τ₁, ShortComplex.mapNatTrans_τ₃,
    _root_.ChainComplex.linearYonedaObjFunctorMap_app] at h
  dsimp only [_root_.ChainComplex.linearYonedaObjFunctor,
    ChainComplex.linearYonedaFunctor, _root_.ChainComplex.linearYonedaObj,
    Functor.comp_obj, Functor.comp_map, Functor.op_obj, Functor.op_map,
    HomologicalComplex.unopFunctor_obj] at h ⊢
  exact h


end ChainCoefficientDelta

namespace TopCat

/-- The actual native mod-two singular Bockstein image is killed by two, with the same
linear structure as the good-cover comparison and the native first Chern class. -/
theorem two_smul_singularBockstein (X : _root_.TopCat.{0})
    (R : ModuleCat.{0} ℤ) [Projective R] (n : ℕ)
    (a : X.singularCohomology R ℤ (ModuleCat.of ℤ (ULift.{0} (ZMod 2))) n) :
    (2 : ℤ) • X.singularCohomologyBockstein R ℤ
      (zmodCoefficientSequence_shortExact 2) n (n + 1) rfl a = 0 := by
  have h := X.singularCohomologyBockstein_comp R ℤ
    (zmodCoefficientSequence_shortExact 2) n (n + 1) rfl
  have hf : (zmodCoefficientSequence 2).f =
      𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ)) + 𝟙 (ModuleCat.of ℤ (ULift.{0} ℤ)) := by
    rw [zmodCoefficientSequence_f]
    ext z
    simp [two_smul]
  rw [hf, _root_.ChainComplex.linearYonedaObjMap_add,
    _root_.ChainComplex.linearYonedaObjMap_id, HomologicalComplex.homologyMap_add,
    HomologicalComplex.homologyMap_id] at h
  have h' := ConcreteCategory.congr_hom h a
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_add, ModuleCat.hom_id,
    LinearMap.add_apply, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h'
  simpa only [two_zsmul] using h'


end TopCat

end TauCeti
