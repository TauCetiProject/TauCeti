/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Interval
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Preorder.PairwiseChain
import TauCeti.Algebra.Category.ModuleCat.CofilteredLimits
import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
import TauCeti.Algebra.Category.ModuleCat.FunctorCategory
import TauCeti.Algebra.Category.ModuleCat.Projective.Basic
import TauCeti.CategoryTheory.Preadditive.IdempotentKernel

/-!
# Interval decomposition of pointwise finite-dimensional persistence modules

We prove Crawley-Boevey's theorem (*Decomposition of pointwise finite-dimensional persistence
modules*, 2015) by splitting off one interval at a time. At a nonzero fiber `V t`, go back as
far as the structure maps into `V t` are nonzero. On this final segment, duality gives a
compatible family of vectors nonzero at `t`. Its support is an interval. A functional on the
colimit over the support splits off this interval: parameters before its birth cannot interfere
because their maps to `V t` vanish.

A maximal family of pairwise orthogonal interval retracts then exhausts the module. Pointwise
finite dimension matters again here: the projections assemble to a map to the coproduct, so a
nonzero complement would supply another orthogonal retract.
-/

noncomputable section

open CategoryTheory Limits

namespace TauCeti

variable {K : Type} [Field K] {V : PersistenceModule K} {t : ℝ}

namespace PersistenceModule

/-- Start a coherent family as early as possible relative to `t`, using zero before that cut. -/
private theorem exists_family (hV : IsPFD V) (ht : ¬ IsZero (V.obj t)) :
    ∃ x : ∀ s, V.obj s, x t ≠ 0 ∧
      (∀ {a b} (f : a ⟶ b), x a ≠ 0 → V.map f (x a) = x b) ∧
      ∀ {a} (f : a ⟶ t), x a = 0 → V.map f = 0 := by
  classical
  let S : Set ℝ := {s | ∀ f : s ⟶ t, V.map f ≠ 0}
  have htS : t ∈ S := by
    intro f
    rw [Subsingleton.elim f (𝟙 t), V.map_id]
    exact (IsZero.iff_id_eq_zero _).not.mp ht
  have up {a b} (f : a ⟶ b) (ha : a ∈ S) : b ∈ S := by
    intro g hg
    exact ha (f ≫ g) (by rw [V.map_comp, hg, comp_zero])
  let F := (Subtype.val_monotone (· ∈ S)).functor ⋙ V
  have : Nonempty S := ⟨⟨t, htS⟩⟩
  obtain ⟨y, hy, hn⟩ := (F.exists_section_ne_zero_iff_of_finite
    (fun s ↦ isPFD_iff.mp hV s.val) ⟨t, htS⟩).mpr (fun s f ↦ s.property _)
  have compat {a b} (f : a ⟶ b) (ha : a ∈ S) (hb : b ∈ S) :
      V.map f (y ⟨a, ha⟩) = y ⟨b, hb⟩ :=
    hy (homOfLE (leOfHom f : (⟨a, ha⟩ : S) ≤ ⟨b, hb⟩))
  refine ⟨fun s ↦ if hs : s ∈ S then y ⟨s, hs⟩ else 0, by simpa [htS], ?_, ?_⟩
  · intro a b f ha
    have h : a ∈ S := by by_contra he; simp [he] at ha
    simpa only [dite_eq_left h, dite_eq_left (up f h)] using compat f h (up f h)
  · intro a f ha
    by_contra he
    have h : a ∈ S := fun g ↦ Subsingleton.elim f g ▸ he
    simp only [dite_eq_left h] at ha
    exact hn (by rw [← compat f h htS, ha, map_zero])

variable {I : Set ℝ} (hI : I.OrdConnected) (x : ∀ s, V.obj s)

/-- A family supported on `I` that propagates forward from each point of `I` gives a
morphism from its interval module. -/
private def inclusion (hx : ∀ {a b} (f : a ⟶ b), a ∈ I → V.map f (x a) = x b)
    (hz : ∀ b, b ∉ I → x b = 0) : intervalModule K I hI ⟶ V := by
  classical
  refine { app := fun a ↦ if ha : a ∈ I then ModuleCat.ofHom
              (LinearMap.toSpanSingleton K _ (x a) ∘ₗ (intervalModuleObjEquiv ha).toLinearMap)
            else 0
           naturality := ?_ }
  intro a b f
  by_cases ha : a ∈ I
  · rw [dite_eq_left ha]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    by_cases hb : b ∈ I
    · simp [hb, intervalModuleObjEquiv_map_hom_apply f ha hb, hx f ha]
    · simp [hb, hx f ha, hz b hb]
  · rw [dite_eq_right ha, intervalModule_map_of_notMem_left f ha, zero_comp, zero_comp]

/-- On the interval, choose compatible functionals taking value one on `x t`. -/
private theorem exists_forms (ht : t ∈ I) (hn : ∀ a ∈ I, x a ≠ 0)
    (hx : ∀ {a b} (f : a ⟶ b), a ∈ I → b ∈ I → V.map f (x a) = x b) :
    ∃ p : ∀ a, a ∈ I → Module.Dual K (V.obj a), p t ht (x t) = 1 ∧
      ∀ {a b} (f : a ⟶ b) (ha : a ∈ I) (hb : b ∈ I), p b hb ∘ₗ (V.map f).hom = p a ha := by
  let F := (Subtype.val_monotone (· ∈ I)).functor ⋙ V
  have : Nonempty I := ⟨⟨t, ht⟩⟩
  have h : (colimit.ι F ⟨t, ht⟩).hom (x t) ≠ 0 := by
    intro he
    obtain ⟨b, f, hf⟩ := ModuleCat.colimit_rep_eq_zero _ he
    exact hn b b.property ((hx _ ht b.property).symm.trans hf)
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one K h
  refine ⟨fun a ha ↦ p ∘ₗ (colimit.ι F ⟨a, ha⟩).hom, hp, ?_⟩
  intro a b f ha hb
  have hw := colimit.w F (homOfLE (leOfHom f : (⟨a, ha⟩ : I) ≤ ⟨b, hb⟩))
  exact LinearMap.ext fun z ↦ congrArg p (ConcreteCategory.congr_hom hw z)

/-- Extend compatible forms by zero. Naturality at the left boundary uses vanishing into `t`. -/
private def projection (ht : t ∈ I) (early : ∀ {a} (f : a ⟶ t), a ∉ I → V.map f = 0)
    (p : ∀ a, a ∈ I → Module.Dual K (V.obj a))
    (hp : ∀ {a b} (f : a ⟶ b) (ha : a ∈ I) (hb : b ∈ I), p b hb ∘ₗ (V.map f).hom = p a ha) :
    V ⟶ intervalModule K I hI := by
  classical
  refine { app := fun b ↦ if hb : b ∈ I then ModuleCat.ofHom
              ((intervalModuleObjEquiv hb).symm.toLinearMap ∘ₗ p b hb) else 0
           naturality := ?_ }
  intro a b f
  by_cases hb : b ∈ I
  · rw [dite_eq_left hb]
    by_cases ha : a ∈ I
    · rw [dite_eq_left ha]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      apply (intervalModuleObjEquiv hb).injective
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        LinearEquiv.coe_toLinearMap, intervalModuleObjEquiv_map_hom_apply f ha hb,
        LinearEquiv.apply_symm_apply]
      exact DFunLike.congr_fun (hp f ha hb) z
    · have hzero : p b hb ∘ₗ (V.map f).hom = 0 := by
        rcases le_total b t with h | h
        · rw [← hp (homOfLE h) hb ht, LinearMap.comp_assoc, ← ModuleCat.hom_comp,
            ← V.map_comp, early _ ha, ModuleCat.hom_zero, LinearMap.comp_zero]
        · have hat : a ≤ t := le_of_not_gt fun hta ↦ ha (hI.out ht hb ⟨hta.le, leOfHom f⟩)
          rw [Subsingleton.elim f (homOfLE hat ≫ homOfLE h), V.map_comp, early _ ha]
          simp
      rw [dite_eq_right ha, zero_comp]
      apply ModuleCat.hom_ext
      simp [LinearMap.comp_assoc, hzero]
  · rw [dite_eq_right hb, intervalModule_map_of_notMem_right f hb, comp_zero, comp_zero]

end PersistenceModule

open PersistenceModule

/-- Through each nonzero fiber of a pointwise finite-dimensional persistence module there is
an interval summand, with no restriction on the endpoints or their inclusion. -/
public theorem IsPFD.exists_retract_intervalModule (hV : IsPFD V) (ht : ¬ IsZero (V.obj t)) :
    ∃ I : Set ℝ, t ∈ I ∧ ∃ hI : I.OrdConnected, Nonempty (Retract (intervalModule K I hI) V) := by
  obtain ⟨x, hn, hx, he⟩ := exists_family hV ht
  let I := {a | x a ≠ 0}
  have hI : I.OrdConnected := by
    constructor
    intro a ha b hb c hc
    have h := hx (homOfLE hc.1) ha
    intro hz
    apply hb
    rw [← hx (homOfLE hc.1 ≫ homOfLE hc.2) ha, V.map_comp, ModuleCat.comp_apply, h, hz,
      map_zero]
  have hz (a) (ha : a ∉ I) : x a = 0 := not_not.mp ha
  have early {a} (f : a ⟶ t) (ha : a ∉ I) := he f (hz a ha)
  obtain ⟨p, hp, hc⟩ := exists_forms (I := I) x hn (fun _ h ↦ h) (fun f ha _ ↦ hx f ha)
  let i := inclusion hI x hx hz
  let r := projection hI hn early p hc
  refine ⟨I, hn, hI, ⟨⟨i, r, ?_⟩⟩⟩
  have hmem : t ∈ I := hn
  suffices h : (i ≫ r).app t = NatTrans.app (𝟙 (intervalModule K I hI)) t from
    congrArg End.asHom (intervalModule_end_app_injective (hI := hI) hmem
      (a₁ := End.of (i ≫ r)) (a₂ := End.of (𝟙 _)) h)
  dsimp only [NatTrans.comp_app, NatTrans.id_app, i, r, inclusion, projection]
  rw [dite_eq_left hmem, dite_eq_left hmem]
  apply ModuleCat.hom_ext
  ext z
  simp [hp]

namespace PersistenceModule

/-- A candidate summand, including its chosen inclusion and projection. -/
private structure Bar (V : PersistenceModule K) where
  I : Set ℝ
  nonempty : I.Nonempty
  connected : I.OrdConnected
  split : Retract (intervalModule K I connected) V

private def orthogonal (b c : Bar V) : Prop := b.split.i ≫ c.split.r = 0

/-- No nonzero retract is orthogonal to every member of a maximal orthogonal family. -/
private theorem isZero_of_maximal (hV : IsPFD V) {S : Set (Bar V)}
    (hS : Maximal (fun T : Set (Bar V) ↦ T.Pairwise orthogonal) S)
    {W : PersistenceModule K} (w : Retract W V)
    (hw : ∀ b ∈ S, w.i ≫ b.split.r = 0 ∧ b.split.i ≫ w.r = 0) : IsZero W := by
  apply Functor.isZero
  intro t
  by_contra ht
  have hW : IsPFD W := isPFD_iff.mpr fun s ↦
    have := isPFD_iff.mp hV s
    (w.app s).moduleFinite
  obtain ⟨I, htI, hI, ⟨r⟩⟩ := hW.exists_retract_intervalModule ht
  let b : Bar V := ⟨I, ⟨t, htI⟩, hI, r.trans w⟩
  have hb (c) (hc : c ∈ S) : orthogonal b c ∧ orthogonal c b := by
    obtain ⟨h, h'⟩ := hw c hc
    simp [orthogonal, b, h, reassoc_of% h']
  have hbs : b ∈ S := hS.2 (hS.1.insert fun c hc _ ↦ hb c hc)
    (Set.subset_insert b S) (Set.mem_insert _ _)
  have hz : IsZero (intervalModule K I hI) :=
    (IsZero.iff_id_eq_zero _).mpr (b.split.retract.symm.trans (hb b hbs).1)
  exact intervalModule_map_ne_zero (R := K) (hI := hI) (𝟙 t) htI htI
    ((hz.obj t).eq_of_src _ _)

end PersistenceModule

/-- **Crawley-Boevey's theorem.** Every pointwise finite-dimensional persistence module over
a field is a coproduct of interval modules on nonempty intervals. -/
public theorem exists_intervalDecomposition_of_isPFD (V : PersistenceModule K) (hV : IsPFD V) :
    Nonempty (IntervalDecomposition K V) := by
  classical
  obtain ⟨S, hS⟩ := zorn_subset {T : Set (Bar V) | T.Pairwise orthogonal} fun c hc h ↦
    ⟨⋃₀ c, h.pairwise_sUnion.mpr fun _ hs ↦ hc hs, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
  let F (i : S) := intervalModule K i.val.I i.val.connected
  let r (i : S) : Retract (F i) V := i.val.split
  let a := Sigma.desc fun i ↦ (r i).i
  have hnoeth (t : ℝ) : IsNoetherian K (V.obj t) := by
    have := isPFD_iff.mp hV t
    infer_instance
  obtain ⟨q, ha, hq⟩ := Sigma.exists_retraction_of_orthogonal F hnoeth r
    (fun i j h ↦ hS.1 i.property j.property (Subtype.val_injective.ne h))
  have haq : a ≫ q = 𝟙 _ := ha
  have he : (q ≫ a) ≫ q ≫ a = q ≫ a := by simp [reassoc_of% haq]
  -- Its kernel is the simultaneous complement of the chosen summands.
  have hz : IsZero (kernel (q ≫ a)) := by
    refine isZero_of_maximal hV hS (kernelRetract he) fun b hb ↦ ?_
    let i : S := ⟨b, hb⟩
    have hker : kernel.ι (q ≫ a) ≫ q = 0 := by
      simpa only [Category.assoc, haq, Category.comp_id, zero_comp] using
        (kernel.condition (q ≫ a) =≫ q)
    have hi : Sigma.ι F i ≫ a = b.split.i := Sigma.ι_comp_desc _ _
    have hp : q ≫ Sigma.π F i = b.split.r := hq i
    constructor
    · rw [kernelRetract_i, ← hp, ← Category.assoc, hker, zero_comp]
    · rw [← cancel_mono (kernel.ι (q ≫ a)), Category.assoc, kernelRetract_r_ι, ← hi]
      simp [Preadditive.comp_sub, reassoc_of% haq]
  have hqa : q ≫ a = 𝟙 _ := by
    have h := kernelRetract_r_ι he
    rw [hz.eq_of_src (kernel.ι _) 0, comp_zero, eq_comm, sub_eq_zero] at h
    exact h.symm
  exact ⟨⟨S, fun i ↦ i.val.I, fun i ↦ i.val.nonempty, fun i ↦ i.val.connected,
    ⟨q, a, hqa, haq⟩⟩⟩

end TauCeti
