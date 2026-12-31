/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.Algebra.Category.FGModuleCat.Ext.FiniteLength
public import TauCeti.CategoryTheory.Exact.ExtOrthogonal
public import TauCeti.CategoryTheory.Exact.YonedaExt.UniversalExtension
public import TauCeti.CategoryTheory.ObjectProperty.Approximation
import Mathlib.Algebra.Homology.ShortComplex.Pullback
import Mathlib.Algebra.Homology.ShortComplex.Pushout
import TauCeti.Algebra.Category.FGModuleCat.Exact
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian.Derived
import TauCeti.CategoryTheory.ObjectProperty.Approximation.Special
import TauCeti.CategoryTheory.ObjectProperty.Biproducts
import TauCeti.CategoryTheory.ObjectProperty.Extensions

/-!
# Ringel's approximation theorem for filtered subcategories

Let `A` be an Artin `R`-algebra and `Θ : I → FGModuleCat A` a finite family indexed by a preorder
such that `Ext¹(Θ i, Θ j) = 0` whenever `¬ i < j`. We prove Ringel's approximation theorem:

* The subcategory `𝓕(Θ)` of modules admitting a finite `Θ`-flag is **functorially finite** in
  `FGModuleCat A` (`isFunctoriallyFinite_hasFiniteFlag_of_directed`).
* The degree-one right perpendicular `Θ^⊥₁` is covariantly finite
  (`isCovariantlyFinite_extRightOrthogonal_of_directed`), and the degree-one left perpendicular
  `^⊥₁Θ` is contravariantly finite (`isContravariantlyFinite_extLeftOrthogonal_of_directed`).

The proof follows Ringel (1991), Lemmas 1–4 and Theorem 1, using universal extensions from above
and below directly rather than invoking Artin duality: Noetherianity yields a finite generating
family of maps from `𝓕(Θ)` into any module `M` for the right approximation, and Artinianity
yields a finite intersection of kernels of maps from `M` into `𝓕(Θ)` for the left approximation.

## References

* C. M. Ringel, *The category of modules with good filtrations over a quasi-hereditary algebra has
  almost split sequences*, Mathematische Zeitschrift **208** (1991), 209–223, Lemmas 1–4,
  Theorem 1, Propositions 1 and 1*.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.ObjectProperty
  ZeroObject TauCeti TauCeti.ExactStructure
open scoped ModuleCat.Algebra

universe r u v w t

section Helpers

variable {A : Type u} [Ring A] [IsArtinianRing A]

private theorem hasFiniteFlag_biprod {P : ObjectProperty (FGModuleCat.{v} A)}
    {X Y : FGModuleCat.{v} A}
    (hX : (ExactStructure.abelian _).hasFiniteFlag P X)
    (hY : (ExactStructure.abelian _).hasFiniteFlag P Y) :
    (ExactStructure.abelian _).hasFiniteFlag P (X ⊞ Y) :=
  ((ExactStructure.abelian _).isExtensionClosed_hasFiniteFlag P).prop_X₂
    (Extension.trivial _ Y X).conflation hX hY

omit [IsArtinianRing A] in
private theorem ker_biprod_lift {M X Z : FGModuleCat.{v} A} (f : M ⟶ X) (g : M ⟶ Z) :
    LinearMap.ker (biprod.lift f g).hom.hom =
      LinearMap.ker f.hom.hom ⊓ LinearMap.ker g.hom.hom := by
  ext m
  simp only [LinearMap.mem_ker, Submodule.mem_inf]
  constructor
  · intro hm
    have h1 : (biprod.lift f g ≫ biprod.fst).hom.hom m = 0 := by
      change (biprod.fst : X ⊞ Z ⟶ X).hom.hom ((biprod.lift f g).hom.hom m) = 0
      rw [hm, map_zero]
    have h2 : (biprod.lift f g ≫ biprod.snd).hom.hom m = 0 := by
      change (biprod.snd : X ⊞ Z ⟶ Z).hom.hom ((biprod.lift f g).hom.hom m) = 0
      rw [hm, map_zero]
    rw [biprod.lift_fst] at h1
    rw [biprod.lift_snd] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hsum : (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : X ⊞ Z ⟶ X ⊞ Z) = 𝟙 _ :=
      biprod.total
    have hsplit : (biprod.lift f g).hom.hom m =
        (biprod.lift f g ≫ biprod.fst ≫ biprod.inl).hom.hom m +
        (biprod.lift f g ≫ biprod.snd ≫ biprod.inr).hom.hom m := by
      have := congrArg (fun φ : X ⊞ Z ⟶ X ⊞ Z ↦ φ.hom.hom ((biprod.lift f g).hom.hom m))
        hsum.symm
      exact this
    rw [hsplit, ← Category.assoc, ← Category.assoc, biprod.lift_fst, biprod.lift_snd]
    change (biprod.inl : X ⟶ X ⊞ Z).hom.hom (f.hom.hom m) +
      (biprod.inr : Z ⟶ X ⊞ Z).hom.hom (g.hom.hom m) = 0
    rw [h1, h2, map_zero, map_zero, add_zero]

private theorem directed_range_hasFiniteFlag
    {P : ObjectProperty (FGModuleCat.{v} A)} (M : FGModuleCat.{v} A) :
    let F := (ExactStructure.abelian (FGModuleCat.{v} A)).hasFiniteFlag P
    Directed (· ≤ ·)
      (fun q : Σ Z : {Z : FGModuleCat.{v} A // F Z}, (Z.val ⟶ M) ↦
        LinearMap.range q.2.hom.hom) := by
  intro F
  rintro ⟨⟨Z₁, hZ₁⟩, f₁⟩ ⟨⟨Z₂, hZ₂⟩, f₂⟩
  refine ⟨⟨⟨Z₁ ⊞ Z₂, hasFiniteFlag_biprod hZ₁ hZ₂⟩, biprod.desc f₁ f₂⟩, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨(biprod.inl : Z₁ ⟶ Z₁ ⊞ Z₂).hom.hom z, by
      change (biprod.inl ≫ biprod.desc f₁ f₂).hom.hom z = f₁.hom.hom z; simp⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨(biprod.inr : Z₂ ⟶ Z₁ ⊞ Z₂).hom.hom z, by
      change (biprod.inr ≫ biprod.desc f₁ f₂).hom.hom z = f₂.hom.hom z; simp⟩

private theorem exists_epi_mono_trace_of_hasFiniteFlag
    {P : ObjectProperty (FGModuleCat.{v} A)} (M : FGModuleCat.{v} A) :
    let F := (ExactStructure.abelian (FGModuleCat.{v} A)).hasFiniteFlag P
    ∃ (M' X : FGModuleCat.{v} A) (p : X ⟶ M') (μ : M' ⟶ M),
      F X ∧ Epi p ∧ Mono μ ∧ ∀ (Z : FGModuleCat.{v} A), F Z → ∀ g : Z ⟶ M,
        ∃ g' : Z ⟶ M', g' ≫ μ = g := by
  intro F
  let idx := Σ Z : {Z : FGModuleCat.{v} A // F Z}, (Z.val ⟶ M)
  let S : Submodule A M.obj := ⨆ q : idx, LinearMap.range q.2.hom.hom
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian S
  have : Nonempty idx := ⟨⟨⟨0, F.prop_of_isZero (isZero_zero _)⟩, 0⟩⟩
  have hmem : ∀ x : s, ∃ q : idx, (x : M.obj) ∈ LinearMap.range q.2.hom.hom := fun ⟨x, hx⟩ ↦ by
    have hxS : x ∈ S := hs ▸ Submodule.subset_span hx
    exact (Submodule.mem_iSup_of_directed _ (directed_range_hasFiniteFlag M)).mp hxS
  choose q hq using hmem
  have : Module.Finite A S := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian S)
  let M' : FGModuleCat.{v} A := FGModuleCat.of A S
  let μ : M' ⟶ M := InducedCategory.homMk (ModuleCat.ofHom S.subtype)
  have hμ : Mono μ := by
    rw [← (ModuleCat.isFG A).ι.mono_map_iff_mono]
    exact (ModuleCat.mono_iff_injective _).mpr S.injective_subtype
  let X : FGModuleCat.{v} A := ⨁ fun x : s ↦ (q x).1.val
  have hX : F X := by
    have : F.IsClosedUnderExtensions :=
      (ExactStructure.isExtensionClosed_abelian_iff _).mp
        ((ExactStructure.abelian _).isExtensionClosed_hasFiniteFlag P)
    have : F.ContainsZero := ⟨0, isZero_zero _, F.prop_of_isZero (isZero_zero _)⟩
    exact F.prop_of_iso (biproduct.isoProduct _).symm
      (F.prop_pi (fun x : s ↦ (q x).1.val) (fun x ↦ (q x).1.property))
  let pM : X ⟶ M := biproduct.desc (fun x : s ↦ (q x).2)
  have hpM_le : LinearMap.range pM.hom.hom ≤ S := fun _ ⟨y, hy⟩ ↦
    hy ▸ le_iSup (fun r : idx ↦ LinearMap.range r.2.hom.hom) ⟨⟨X, hX⟩, pM⟩ ⟨y, rfl⟩
  let p : X ⟶ M' :=
    InducedCategory.homMk (ModuleCat.ofHom (pM.hom.hom.codRestrict S fun y ↦ hpM_le ⟨y, rfl⟩))
  have hp : Epi p := by
    rw [← (ModuleCat.isFG A).ι.epi_map_iff_epi, ModuleCat.epi_iff_surjective]
    intro ⟨y, hy⟩
    have hrange : S ≤ LinearMap.range pM.hom.hom := by
      rw [← hs, Submodule.span_le]
      intro a ha
      obtain ⟨z, hz⟩ := hq ⟨a, ha⟩
      refine ⟨(biproduct.ι (fun x : s ↦ (q x).1.val) ⟨a, ha⟩).hom.hom z, ?_⟩
      change (biproduct.ι (fun x : s ↦ (q x).1.val) ⟨a, ha⟩ ≫ pM).hom.hom z = a
      simpa [pM] using hz
    obtain ⟨w, hw⟩ := hrange hy
    exact ⟨w, Subtype.ext hw⟩
  refine ⟨M', X, p, μ, hX, hp, hμ, fun W hW g ↦ ?_⟩
  have hg_le : ∀ w, g.hom.hom w ∈ S := fun w ↦
    le_iSup (fun r : idx ↦ LinearMap.range r.2.hom.hom) ⟨⟨W, hW⟩, g⟩ ⟨w, rfl⟩
  exact ⟨InducedCategory.homMk (ModuleCat.ofHom (g.hom.hom.codRestrict S hg_le)), by ext; rfl⟩

private theorem exists_epi_mono_cotrace_of_hasFiniteFlag
    {P : ObjectProperty (FGModuleCat.{v} A)} (M : FGModuleCat.{v} A) :
    let F := (ExactStructure.abelian (FGModuleCat.{v} A)).hasFiniteFlag P
    ∃ (M'' X : FGModuleCat.{v} A) (π : M ⟶ M'') (i : M'' ⟶ X),
      F X ∧ Epi π ∧ Mono i ∧ ∀ (Z : FGModuleCat.{v} A), F Z → ∀ g : M ⟶ Z,
        ∃ g' : M'' ⟶ Z, π ≫ g' = g := by
  intro F
  let S : Set (Submodule A M.obj) :=
    {K | ∃ (X : FGModuleCat.{v} A) (_ : F X) (f : M ⟶ X), LinearMap.ker f.hom.hom = K}
  have hSne : S.Nonempty := ⟨⊤, 0, F.prop_of_isZero (isZero_zero _), 0, by ext; simp⟩
  obtain ⟨K, ⟨X, hX, f, rfl⟩, hmin⟩ := WellFounded.has_min wellFounded_lt S hSne
  have hle : ∀ (Z : FGModuleCat.{v} A), F Z → ∀ g : M ⟶ Z,
      LinearMap.ker f.hom.hom ≤ LinearMap.ker g.hom.hom := by
    intro Z hZ g
    have heq : LinearMap.ker f.hom.hom ⊓ LinearMap.ker g.hom.hom = LinearMap.ker f.hom.hom := by
      by_contra hne
      exact hmin _ ⟨X ⊞ Z, hasFiniteFlag_biprod hX hZ, biprod.lift f g, ker_biprod_lift f g⟩
        (lt_of_le_of_ne inf_le_left hne)
    exact heq ▸ inf_le_right
  let Q := M.obj ⧸ LinearMap.ker f.hom.hom
  have : Module.Finite A Q :=
    Module.Finite.of_surjective _ (LinearMap.ker f.hom.hom).mkQ_surjective
  let M'' : FGModuleCat.{v} A := FGModuleCat.of A Q
  let π : M ⟶ M'' := InducedCategory.homMk (ModuleCat.ofHom (LinearMap.ker f.hom.hom).mkQ)
  let i : M'' ⟶ X :=
    InducedCategory.homMk (ModuleCat.ofHom ((LinearMap.ker f.hom.hom).liftQ f.hom.hom le_rfl))
  have hπ : Epi π := by
    rw [← (ModuleCat.isFG A).ι.epi_map_iff_epi, ModuleCat.epi_iff_surjective]
    exact Submodule.mkQ_surjective _
  have hi : Mono i := by
    rw [← (ModuleCat.isFG A).ι.mono_map_iff_mono, ModuleCat.mono_iff_injective]
    exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ rfl)
  refine ⟨M'', X, π, i, hX, hπ, hi, fun Z hZ g ↦ ?_⟩
  exact ⟨InducedCategory.homMk (ModuleCat.ofHom
    ((LinearMap.ker f.hom.hom).liftQ g.hom.hom (hle Z hZ g))), by ext; rfl⟩

end Helpers

section Directed

variable (R : Type r) [CommRing R] [IsArtinianRing R]
  {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A] [Small.{v} A]
  {I : Type w} [Finite I] [Preorder I] (Θ : I → FGModuleCat.{v} A)

/-- **Ringel's Lemma 4'** in `FGModuleCat A`: for a finite directed family `Θ`, every module embeds
in a module right-orthogonal to `Θ` with `Θ`-filtered cokernel. -/
theorem exists_shortExact_ext1_right_eq_zero_of_directed
    (hdir : letI := IsArtinianRing.of_finite R A
      ∀ i j, ¬ i < j → ∀ ξ : (ExactStructure.abelian _).Ext1 (Θ i) (Θ j), ξ = 0)
    (N : FGModuleCat.{v} A) :
    letI := IsArtinianRing.of_finite R A
    ∃ (X Y : FGModuleCat.{v} A) (f : N ⟶ Y) (g : Y ⟶ X) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧
      (ExactStructure.abelian _).hasFiniteFlag (ofObjOn Θ Set.univ) X ∧
      ∀ j : I, ∀ ξ : (ExactStructure.abelian _).Ext1 (Θ j) Y, ξ = 0 := by
  have := IsArtinianRing.of_finite R A
  let := Fintype.ofFinite I
  obtain ⟨X, e, hX, hY⟩ := exists_extension_ext1_right_eq_zero_of_directed R Θ hdir Finset.univ
    (fun _ _ _ hb ↦ (hb (Finset.mem_univ _)).elim)
    (fun i _ M ↦ by
      have := (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_ext1 R (Θ i) M)).1
      exact ⟨IsNoetherian.noetherian (R := R) (M := (ExactStructure.abelian _).Ext1 (Θ i) M) ⊤⟩)
    N (fun j hj ↦ (hj (Finset.mem_univ _)).elim)
  refine ⟨X, e.obj, e.f, e.g, e.zero, (ExactStructure.abelian_conflation _).mp e.conflation, ?_, hY⟩
  simpa only [Finset.coe_univ] using hX

/-- **Dual of Ringel's Lemma 4'** in `FGModuleCat A`: for a finite directed family `Θ`, every
module is a quotient of a module left-orthogonal to `Θ` with `Θ`-filtered kernel. -/
theorem exists_shortExact_ext1_left_eq_zero_of_directed
    (hdir : letI := IsArtinianRing.of_finite R A
      ∀ i j, ¬ i < j → ∀ ξ : (ExactStructure.abelian _).Ext1 (Θ i) (Θ j), ξ = 0)
    (N : FGModuleCat.{v} A) :
    letI := IsArtinianRing.of_finite R A
    ∃ (X Y : FGModuleCat.{v} A) (f : X ⟶ Y) (g : Y ⟶ N) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧
      (ExactStructure.abelian _).hasFiniteFlag (ofObjOn Θ Set.univ) X ∧
      ∀ j : I, ∀ ξ : (ExactStructure.abelian _).Ext1 Y (Θ j), ξ = 0 := by
  have := IsArtinianRing.of_finite R A
  let := Fintype.ofFinite I
  obtain ⟨X, e, hX, hY⟩ := exists_extension_ext1_left_eq_zero_of_directed R Θ hdir Finset.univ
    (fun _ _ _ hb ↦ (hb (Finset.mem_univ _)).elim)
    (fun i _ M ↦ by
      have := (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_ext1 R M (Θ i))).1
      exact ⟨IsNoetherian.noetherian (R := R) (M := (ExactStructure.abelian _).Ext1 M (Θ i)) ⊤⟩)
    N (fun j hj ↦ (hj (Finset.mem_univ _)).elim)
  refine ⟨X, e.obj, e.f, e.g, e.zero, (ExactStructure.abelian_conflation _).mp e.conflation, ?_, hY⟩
  simpa only [Finset.coe_univ] using hX

/-- **Ringel's Theorem 1 (contravariant finiteness).** Over an Artin algebra, the subcategory of
modules admitting a finite flag by a finite directed family `Θ` is contravariantly finite. -/
theorem isContravariantlyFinite_hasFiniteFlag_of_directed
    (hdir : letI := IsArtinianRing.of_finite R A
      ∀ i j, ¬ i < j → ∀ ξ : (ExactStructure.abelian _).Ext1 (Θ i) (Θ j), ξ = 0) :
    letI := IsArtinianRing.of_finite R A
    ((ExactStructure.abelian (FGModuleCat.{v} A)).hasFiniteFlag
      (ofObjOn Θ Set.univ)).IsContravariantlyFinite := by
  have := IsArtinianRing.of_finite R A
  rw [ObjectProperty.isContravariantlyFinite_iff]
  intro M
  obtain ⟨M', X, p, μ, hX, hp, _, hfac⟩ :=
    exists_epi_mono_trace_of_hasFiniteFlag (P := ofObjOn Θ Set.univ) M
  obtain ⟨X', Y, i, q, w, hYseq, hX', hYorth⟩ :=
    exists_shortExact_ext1_right_eq_zero_of_directed R Θ hdir (kernel p)
  have := hYseq.mono_f
  let S := (ShortComplex.kernelSequence p).push i
  have hS : S.ShortExact := (kernelSequence_shortExact p).push i
  let T := (ShortComplex.cokernelSequence i).push (kernel.ι p)
  let eiso : T.X₂ ≅ S.X₂ := pushoutSymmetry i (kernel.ι p)
  let T' := ShortComplex.mk (T.f ≫ eiso.hom) (eiso.inv ≫ T.g) (by simp)
  have hT' : T'.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := T) (S₂ := T') (Iso.refl _) eiso (Iso.refl _)
      (by simp [T']) (by simp [T']))
    ((cokernelSequence_shortExact i).push (kernel.ι p))
  have hcok : cokernel i ≅ X' :=
    (cokernelIsCokernel i).coconePointUniqueUpToIso hYseq.gIsCokernel
  have hZ : (ExactStructure.abelian _).hasFiniteFlag (ofObjOn Θ Set.univ) S.X₂ :=
    ((ExactStructure.abelian _).isExtensionClosed_hasFiniteFlag _).prop_X₂ (S := T')
      ((ExactStructure.abelian_conflation T').mpr hT') hX
      (((ExactStructure.abelian _).hasFiniteFlag _).prop_of_iso hcok.symm hX')
  let eS : (ExactStructure.abelian _).Extension M' Y :=
    ⟨S.X₂, S.f, S.g, S.zero, (ExactStructure.abelian_conflation _).mpr hS⟩
  refine ⟨eS.obj, eS.g ≫ μ, IsRightApproximation.mk hZ fun W hW g ↦ ?_⟩
  obtain ⟨g', rfl⟩ := hfac W hW g
  have h0 : (Ext1.mk eS).pullback g' = 0 :=
    hW.ext1_left_eq_zero (fun U hU ξ ↦ by
      obtain ⟨j, -, ⟨eU⟩⟩ := (ofObjOn_iff Θ).mp hU
      have := hYorth j (ξ.pullback eU.inv)
      simpa [Ext1.pullback_pullback] using congrArg (·.pullback eU.hom) this) _
  obtain ⟨t, ht⟩ := (Ext1.mk_pullback_eq_zero_iff eS g').mp h0
  exact ⟨t, by rw [← Category.assoc, ht]⟩

/-- **Ringel's Theorem 1 (covariant finiteness).** Over an Artin algebra, the subcategory of
modules admitting a finite flag by a finite directed family `Θ` is covariantly finite. -/
theorem isCovariantlyFinite_hasFiniteFlag_of_directed
    (hdir : letI := IsArtinianRing.of_finite R A
      ∀ i j, ¬ i < j → ∀ ξ : (ExactStructure.abelian _).Ext1 (Θ i) (Θ j), ξ = 0) :
    letI := IsArtinianRing.of_finite R A
    ((ExactStructure.abelian (FGModuleCat.{v} A)).hasFiniteFlag
      (ofObjOn Θ Set.univ)).IsCovariantlyFinite := by
  have := IsArtinianRing.of_finite R A
  rw [ObjectProperty.isCovariantlyFinite_iff]
  intro M
  obtain ⟨M'', X, π, i, hX, _, hi, hfac⟩ :=
    exists_epi_mono_cotrace_of_hasFiniteFlag (P := ofObjOn Θ Set.univ) M
  obtain ⟨X', W, f, q, w, hWseq, hX', hWorth⟩ :=
    exists_shortExact_ext1_left_eq_zero_of_directed R Θ hdir (cokernel i)
  have := hWseq.epi_g
  let S := (ShortComplex.cokernelSequence i).pull q
  have hS : S.ShortExact := (cokernelSequence_shortExact i).pull q
  let T := (ShortComplex.kernelSequence q).pull (cokernel.π i)
  let eiso : T.X₂ ≅ S.X₂ := pullbackSymmetry (cokernel.π i) q
  let T' := ShortComplex.mk (T.f ≫ eiso.hom) (eiso.inv ≫ T.g) (by simp)
  have hT' : T'.ShortExact := ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := T) (S₂ := T') (Iso.refl _) eiso (Iso.refl _)
      (by simp [T']) (by simp [T']))
    ((kernelSequence_shortExact q).pull (cokernel.π i))
  have hker : kernel q ≅ X' := (kernelIsKernel q).conePointUniqueUpToIso hWseq.fIsKernel
  have hZ : (ExactStructure.abelian _).hasFiniteFlag (ofObjOn Θ Set.univ) S.X₂ :=
    ((ExactStructure.abelian _).isExtensionClosed_hasFiniteFlag _).prop_X₂ (S := T')
      ((ExactStructure.abelian_conflation T').mpr hT')
      (((ExactStructure.abelian _).hasFiniteFlag _).prop_of_iso hker.symm hX') hX
  let eS : (ExactStructure.abelian _).Extension W M'' :=
    ⟨S.X₂, S.f, S.g, S.zero, (ExactStructure.abelian_conflation _).mpr hS⟩
  refine ⟨eS.obj, π ≫ eS.f, IsLeftApproximation.mk hZ fun U hU g ↦ ?_⟩
  obtain ⟨g', rfl⟩ := hfac U hU g
  have h0 : (Ext1.mk eS).pushout g' = 0 :=
    hU.ext1_right_eq_zero (fun V hV ξ ↦ by
      obtain ⟨j, -, ⟨eV⟩⟩ := (ofObjOn_iff Θ).mp hV
      have := hWorth j (ξ.pushout eV.hom)
      simpa [Ext1.pushout_pushout] using congrArg (·.pushout eV.inv) this) _
  obtain ⟨t, ht⟩ := (Ext1.mk_pushout_eq_zero_iff eS g').mp h0
  exact ⟨t, by rw [Category.assoc, ht]⟩

/-- **Ringel's Theorem 1.** Over an Artin algebra, the subcategory of modules admitting a finite
flag by a finite directed family `Θ` is functorially finite. -/
theorem isFunctoriallyFinite_hasFiniteFlag_of_directed
    (hdir : letI := IsArtinianRing.of_finite R A
      ∀ i j, ¬ i < j → ∀ ξ : (ExactStructure.abelian _).Ext1 (Θ i) (Θ j), ξ = 0) :
    letI := IsArtinianRing.of_finite R A
    ((ExactStructure.abelian (FGModuleCat.{v} A)).hasFiniteFlag
      (ofObjOn Θ Set.univ)).IsFunctoriallyFinite :=
  letI := IsArtinianRing.of_finite R A
  isFunctoriallyFinite_iff.mpr
    ⟨isContravariantlyFinite_hasFiniteFlag_of_directed R Θ hdir,
     isCovariantlyFinite_hasFiniteFlag_of_directed R Θ hdir⟩

/-- **Ringel's Proposition 1.** The degree-one right Ext orthogonal of a finite directed family is
covariantly finite. -/
theorem isCovariantlyFinite_extRightOrthogonal_of_directed :
    letI := IsArtinianRing.of_finite R A
    ∀ [HasExt.{t} (FGModuleCat.{v} A)],
      (∀ i j, ¬ i < j → ∀ x : Ext.{t} (Θ i) (Θ j) 1, x = 0) →
      ((ofObj Θ).extRightOrthogonal.{t} 1).IsCovariantlyFinite := by
  have := IsArtinianRing.of_finite R A
  intro _ hdir
  have hdir1 : ∀ i j, ¬ i < j → ∀ ξ : (ExactStructure.abelian _).Ext1 (Θ i) (Θ j), ξ = 0 :=
    fun i j hij ξ ↦ Ext1.toExt_injective (by simpa using hdir i j hij ξ.toExt)
  rw [ObjectProperty.isCovariantlyFinite_iff]
  intro M
  obtain ⟨X, Y, f, g, w, hS, hX, hY⟩ :=
    exists_shortExact_ext1_right_eq_zero_of_directed R Θ hdir1 M
  have hY' : (ofObj Θ).extRightOrthogonal.{t} 1 Y := by
    rw [extRightOrthogonal_iff]
    rintro _ ⟨j⟩ x
    have := hY j ((Ext1.abelianLinearEquiv R (Θ j) Y).symm x)
    have h0 := congrArg (Ext1.abelianLinearEquiv R (Θ j) Y) this
    simpa [Ext1.abelianLinearEquiv_apply] using h0
  refine ⟨Y, f, hS.isLeftApproximation hY' ?_⟩
  rw [extLeftOrthogonal_iff]
  intro Z hZ x
  have h0 : ((Ext1.abelianLinearEquiv R X Z).symm x) = 0 :=
    hX.ext1_left_eq_zero (fun U hU ξ ↦ by
      obtain ⟨j, -, ⟨eU⟩⟩ := (ofObjOn_iff Θ).mp hU
      have h1 : ξ.pullback eU.inv = 0 :=
        Ext1.toExt_injective (by simpa using extRightOrthogonal_iff.mp hZ ⟨j⟩ _)
      simpa [Ext1.pullback_pullback] using congrArg (·.pullback eU.hom) h1) _
  simpa [Ext1.abelianLinearEquiv_apply] using congrArg (Ext1.abelianLinearEquiv R X Z) h0

/-- **Ringel's Proposition 1*.** The degree-one left Ext orthogonal of a finite directed family is
contravariantly finite. -/
theorem isContravariantlyFinite_extLeftOrthogonal_of_directed :
    letI := IsArtinianRing.of_finite R A
    ∀ [HasExt.{t} (FGModuleCat.{v} A)],
      (∀ i j, ¬ i < j → ∀ x : Ext.{t} (Θ i) (Θ j) 1, x = 0) →
      ((ofObj Θ).extLeftOrthogonal.{t} 1).IsContravariantlyFinite := by
  have := IsArtinianRing.of_finite R A
  intro _ hdir
  have hdir1 : ∀ i j, ¬ i < j → ∀ ξ : (ExactStructure.abelian _).Ext1 (Θ i) (Θ j), ξ = 0 :=
    fun i j hij ξ ↦ Ext1.toExt_injective (by simpa using hdir i j hij ξ.toExt)
  rw [ObjectProperty.isContravariantlyFinite_iff]
  intro M
  obtain ⟨X, Y, f, g, w, hS, hX, hY⟩ :=
    exists_shortExact_ext1_left_eq_zero_of_directed R Θ hdir1 M
  have hY' : (ofObj Θ).extLeftOrthogonal.{t} 1 Y := by
    rw [extLeftOrthogonal_iff]
    rintro _ ⟨j⟩ x
    have := hY j ((Ext1.abelianLinearEquiv R Y (Θ j)).symm x)
    have h0 := congrArg (Ext1.abelianLinearEquiv R Y (Θ j)) this
    simpa [Ext1.abelianLinearEquiv_apply] using h0
  refine ⟨Y, g, hS.isRightApproximation hY' ?_⟩
  rw [extRightOrthogonal_iff]
  intro Z hZ x
  have h0 : ((Ext1.abelianLinearEquiv R Z X).symm x) = 0 :=
    hX.ext1_right_eq_zero (fun U hU ξ ↦ by
      obtain ⟨j, -, ⟨eU⟩⟩ := (ofObjOn_iff Θ).mp hU
      have h1 : ξ.pushout eU.hom = 0 :=
        Ext1.toExt_injective (by simpa using extLeftOrthogonal_iff.mp hZ ⟨j⟩ _)
      simpa [Ext1.pushout_pushout] using congrArg (·.pushout eU.inv) h1) _
  simpa [Ext1.abelianLinearEquiv_apply] using congrArg (Ext1.abelianLinearEquiv R Z X) h0

end Directed

end FGModuleCat
