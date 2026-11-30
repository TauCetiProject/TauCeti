/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Henselian
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
import TauCeti.RingTheory.Henselian.Etale
import TauCeti.RingTheory.Henselian.Section

/-!
# Lifting morphisms from henselian local rings along étale morphisms

A morphism `Spec A ⟶ X` from the spectrum of a local ring `A` is a point `x` of `X` with a local
homomorphism `𝒪_{X,x} → A`. When `A` is henselian, such a morphism lifts along every étale
morphism `f : U ⟶ X` which has a point `u` over `x` with `κ(x) ≅ κ(u)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_lift_of_isIso_residueFieldMap`: morphisms from the
  spectrum of a henselian local ring lift along étale morphisms through a point with unchanged
  residue field.
* `CommRingCat.exists_comp_eq_localClosedPoint_of_isIso_residueFieldMap`: a point over the
  closed point with unchanged residue field gives a residue-field point over the closed point.
* `CommRingCat.existsUnique_lift_localClosedPoint`: unique sections through a given
  residue-field point of an étale morphism over a henselian local ring.
* `CommRingCat.existsUnique_lift_localClosedPoint_comp`: unique lifts of a morphism from a
  henselian local spectrum through an étale morphism at a given residue-field point.

## References

* [Stacks Project, Lemma 15.11.6](https://stacks.math.columbia.edu/tag/09XI)
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry

variable {X U : Scheme.{u}}

/-- Morphisms from the spectrum of a henselian local ring lift along étale morphisms through a
point with unchanged residue field: if `f : U ⟶ X` is étale, `κ(f u) ≅ κ(u)`, and `A` is a
henselian local ring with a local homomorphism `φ : 𝒪_{X, f u} → A`, then the morphism
`Spec A ⟶ X` given by `φ` factors through `f`. -/
theorem Scheme.Hom.exists_lift_of_isIso_residueFieldMap (f : U ⟶ X) [Etale f] (u : U)
    [IsIso (f.residueFieldMap u)] {A : Type u} [CommRing A] [HenselianLocalRing A]
    (φ : X.presheaf.stalk (f u) ⟶ CommRingCat.of A) [IsLocalHom φ.hom] :
    ∃ s : Spec (.of A) ⟶ U, s ≫ f = Spec.map φ ≫ X.fromSpecStalk (f u) := by
  -- Choose affine opens `W ∋ f u` and `V ∋ u` with `f(V) ⊆ W`.
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f u)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, huV, hVW⟩ := U.isBasis_affineOpens.exists_subset_of_mem_open
    (show u ∈ f ⁻¹ᵁ W from hxW) (f ⁻¹ᵁ W).isOpen
  have e : V ≤ f ⁻¹ᵁ W := hVW
  -- On sections, `f` is an étale ring map `Γ(X, W) → Γ(U, V)`.
  have ha : (f.appLE W V e).hom.Etale :=
    HasRingHomProperty.appLE (P := @Etale) f ‹_› ⟨W, hW⟩ ⟨V, hV⟩ e
  let ψ : Γ(X, W) ⟶ CommRingCat.of A := X.presheaf.germ W (f u) hxW ≫ φ
  let : Algebra Γ(X, W) Γ(U, V) := (f.appLE W V e).hom.toAlgebra
  let : Algebra Γ(X, W) A := ψ.hom.toAlgebra
  have : Algebra.Etale Γ(X, W) Γ(U, V) := ha
  -- Evaluation at `u`, followed by `κ(u) ≅ κ(f u) → κ(A)`, is a section modulo `𝔪_A`.
  let ρ : Γ(U, V) →ₐ[Γ(X, W)] A ⧸ maximalIdeal A :=
    { toRingHom := (U.evaluation V u huV ≫ inv (f.residueFieldMap u) ≫
        CommRingCat.ofHom (ResidueField.map φ.hom)).hom
      commutes' r := by
        -- Evaluation at `u` of `f^* r` is the image of the value of `r` at `f u`.
        have key : U.evaluation V u huV (f.appLE W V e r) =
            f.residueFieldMap u (X.evaluation W (f u) hxW r) := by
          rw [Scheme.evaluation_naturality_apply, Scheme.Hom.appLE]
          simp [Scheme.evaluation]
        have hinv : inv (f.residueFieldMap u) (f.residueFieldMap u (X.evaluation W (f u) hxW r)) =
            X.evaluation W (f u) hxW r := by
          rw [← CommRingCat.comp_apply, IsIso.hom_inv_id, CommRingCat.id_apply]
        -- Unfold the bundled composite defining `ρ` and the algebra map `Γ(X, W) → A ⧸ 𝔪_A`,
        -- which is `ψ` followed by the quotient map, so that `key` applies.
        change ResidueField.map φ.hom (inv (f.residueFieldMap u)
          (U.evaluation V u huV (f.appLE W V e r))) =
            Ideal.Quotient.mk _ (φ (X.presheaf.germ W (f u) hxW r))
        rw [key, hinv]
        exact ResidueField.map_residue _ _ }
  obtain ⟨χ, -⟩ := (TauCeti.HenselianRing.comp_bijective_of_algebra (maximalIdeal A)).2 ρ
  refine ⟨Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ hV.fromSpec, ?_⟩
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hW hV e, ← Category.assoc,
    ← Spec.map_comp, ← hW.fromSpecStalk_eq_fromSpecStalk hxW]
  unfold IsAffineOpen.fromSpecStalk
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext r
  exact χ.commutes r

end AlgebraicGeometry

open AlgebraicGeometry Scheme

namespace CommRingCat

section ClosedPoint

variable (R : CommRingCat.{u}) [IsLocalRing R]

/-- The residue-field point of the spectrum of a local ring. -/
noncomputable def localClosedPoint : Spec (.of (ResidueField R)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

/-- The closed-point morphism is the spectrum map induced by the residue map. -/
theorem localClosedPoint_eq_SpecMap_algebraMap :
    localClosedPoint R = Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))) := by
  rw [localClosedPoint, ResidueField.algebraMap_eq]

/-- The residue-field point sends the unique point of its source to the closed point. -/
@[simp]
theorem localClosedPoint_apply :
    localClosedPoint R default = closedPoint R :=
  PrimeSpectrum.comap_residue _ _

/-- A point over the closed point with the same residue field gives a residue-field point
lying over `localClosedPoint R`. -/
theorem exists_comp_eq_localClosedPoint_of_isIso_residueFieldMap {X : Scheme.{u}}
    (f : X ⟶ Spec R) {x : X} (hx : f x = closedPoint R) [IsIso (f.residueFieldMap x)] :
    ∃ s : Spec (.of (ResidueField R)) ⟶ X, s ≫ f = localClosedPoint R := by
  have key : Spec.map (inv (f.residueFieldMap x)) ≫ X.fromSpecResidueField x ≫ f =
      (Spec R).fromSpecResidueField (f x) := by
    rw [← f.SpecMap_residueFieldMap_fromSpecResidueField, ← Spec.map_comp_assoc,
      IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  refine ⟨(TauCeti.specLocalResidueFieldIso R).hom ≫
    Spec.map ((Spec R).residueFieldCongr hx).hom ≫ Spec.map (inv (f.residueFieldMap x)) ≫
      X.fromSpecResidueField x, ?_⟩
  simp only [Category.assoc, key]
  rw [Scheme.residueFieldCongr_fromSpecResidueField hx,
    TauCeti.specLocalResidueFieldIso_hom_fromSpecResidueField,
    localClosedPoint_eq_SpecMap_algebraMap]

end ClosedPoint

section Lifting

variable {R : CommRingCat.{u}} [HenselianLocalRing R]

private lemma existsUnique_lift_localClosedPoint_affine {B : CommRingCat.{u}} (f : R ⟶ B)
    [Etale (Spec.map f)] (s : Spec (.of (ResidueField R)) ⟶ Spec B)
    (hs : s ≫ Spec.map f = localClosedPoint R) :
    ∃! g : Spec R ⟶ Spec B, g ≫ Spec.map f = 𝟙 _ ∧ localClosedPoint R ≫ g = s := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective s
  have hψ : f ≫ ψ = CommRingCat.ofHom (IsLocalRing.residue R) :=
    Spec.map_injective (by simpa only [Spec.map_comp, localClosedPoint] using hs)
  let : Algebra R B := f.hom.toAlgebra
  have : Algebra.Etale R B := RingHom.etale_algebraMap.1
    ((HasRingHomProperty.Spec_iff (P := @Etale)).1 inferInstance)
  let a : B →ₐ[R] ResidueField R :=
    { toRingHom := ψ.hom
      commutes' := by
        intro r
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hψ) r }
  obtain ⟨g, hg, hg_unique⟩ := TauCeti.HenselianLocalRing.existsUnique_algHom_comp_eq a
  have hg₁ : f ≫ CommRingCat.ofHom g.toRingHom = 𝟙 R :=
    CommRingCat.hom_ext (RingHom.ext g.commutes)
  have hg₂ : CommRingCat.ofHom g.toRingHom ≫ CommRingCat.ofHom (IsLocalRing.residue R) = ψ :=
    CommRingCat.hom_ext (RingHom.ext (AlgHom.congr_fun hg))
  refine ⟨Spec.map (CommRingCat.ofHom g.toRingHom), ⟨?_, ?_⟩, ?_⟩
  · rw [← Spec.map_comp, hg₁, Spec.map_id]
  · rw [localClosedPoint, ← Spec.map_comp, hg₂]
  rintro t ⟨ht₁, ht₂⟩
  obtain ⟨k, rfl⟩ := Spec.map_surjective t
  have hk₁ : f ≫ k = 𝟙 R := Spec.map_injective (by simpa only [Spec.map_comp, Spec.map_id])
  have hk₂ : k ≫ CommRingCat.ofHom (IsLocalRing.residue R) = ψ :=
    Spec.map_injective (by simpa only [Spec.map_comp, localClosedPoint] using ht₂)
  let b : B →ₐ[R] R :=
    { toRingHom := k.hom
      commutes' := by
        intro r
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hk₁) r }
  have hbg := hg_unique b (AlgHom.ext fun r ↦ DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom hk₂) r)
  exact congrArg (fun h : B →ₐ[R] R ↦ Spec.map (CommRingCat.ofHom h.toRingHom)) hbg

/-- A residue-field point of an étale scheme over a henselian local ring determines a unique
section through that point. -/
theorem existsUnique_lift_localClosedPoint (R : CommRingCat.{u}) [HenselianLocalRing R]
    {U : Scheme.{u}} (f : U ⟶ Spec R) [Etale f]
    (s : Spec (.of (ResidueField R)) ⟶ U) (hs : s ≫ f = localClosedPoint R) :
    ∃! g : Spec R ⟶ U, g ≫ f = 𝟙 _ ∧ localClosedPoint R ≫ g = s := by
  obtain ⟨B, j, _, hj, _⟩ := exists_affine_mem_range_and_range_subset
    (x := s default) (U := ⊤) (by simp)
  have hsRange : Set.range s ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x default]
  let s' := IsOpenImmersion.lift j s hsRange
  have hs' : s' ≫ j = s := IsOpenImmersion.lift_fac j s hsRange
  have hEt : Etale (j ≫ f) := inferInstance
  obtain ⟨f', hf'⟩ := Spec.map_surjective (j ≫ f)
  have : Etale (Spec.map f') := hf'.symm ▸ hEt
  have hs'' : s' ≫ Spec.map f' = localClosedPoint R := by
    rw [hf', ← Category.assoc, hs', hs]
  obtain ⟨g, ⟨hg₁, hg₂⟩, hg_unique⟩ := existsUnique_lift_localClosedPoint_affine f' s' hs''
  refine ⟨g ≫ j, ⟨?_, ?_⟩, ?_⟩
  · rwa [Category.assoc, ← hf']
  · rwa [← Category.assoc, hg₂]
  rintro t ⟨ht₁, ht₂⟩
  have htClosed : t (closedPoint R) = s default := by
    simpa only [Scheme.Hom.comp_apply, localClosedPoint_apply] using
      congrArg (fun a : Spec (.of (ResidueField R)) ⟶ U ↦ a default) ht₂
  -- An open subset of a local spectrum containing the closed point is the whole spectrum.
  have htRange : Set.range t ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    apply (IsLocalRing.specializes_closedPoint x).mem_open
      (j.isOpenEmbedding.isOpen_range.preimage t.continuous)
    -- Membership in the open preimage means that the image point lies in the chart.
    change t (closedPoint R) ∈ Set.range j
    rwa [htClosed]
  let t' := IsOpenImmersion.lift j t htRange
  have ht' : t' ≫ j = t := IsOpenImmersion.lift_fac j t htRange
  have ht'₁ : t' ≫ Spec.map f' = 𝟙 _ := by rwa [hf', ← Category.assoc, ht']
  have ht'₂ : localClosedPoint R ≫ t' = s' := by
    rw [← cancel_mono j, Category.assoc, ht', hs', ht₂]
  rw [← ht', hg_unique t' ⟨ht'₁, ht'₂⟩]

/-- A morphism `j : Spec R ⟶ Y` from a henselian local spectrum lifts uniquely through an étale
`u : V ⟶ Y` along any point `t` of `V` over `localClosedPoint R ≫ j`: base change `u` along `j`
and take the section through the induced residue-field point. -/
theorem existsUnique_lift_localClosedPoint_comp (R : CommRingCat.{u}) [HenselianLocalRing R]
    {Y V : Scheme.{u}} (j : Spec R ⟶ Y) (u : V ⟶ Y) [Etale u]
    (t : Spec (.of (ResidueField R)) ⟶ V) (ht : t ≫ u = localClosedPoint R ≫ j) :
    ∃! g : Spec R ⟶ V, g ≫ u = j ∧ localClosedPoint R ≫ g = t := by
  obtain ⟨g, ⟨hg₁, hg₂⟩, hg_unique⟩ := R.existsUnique_lift_localClosedPoint
    (Limits.pullback.snd u j) (Limits.pullback.lift t (localClosedPoint R) ht)
    (Limits.pullback.lift_snd ..)
  refine ⟨g ≫ Limits.pullback.fst _ _, ⟨?_, ?_⟩, fun f ⟨hf₁, hf₂⟩ ↦ ?_⟩
  · rw [Category.assoc, Limits.pullback.condition, reassoc_of% hg₁]
  · rw [reassoc_of% hg₂, Limits.pullback.lift_fst]
  · have h := hg_unique (Limits.pullback.lift f (𝟙 _) (by rw [hf₁, Category.id_comp]))
      ⟨Limits.pullback.lift_snd _ _ _, Limits.pullback.hom_ext (by simp [hf₂]) (by simp)⟩
    rw [← h, Limits.pullback.lift_fst]

end Lifting

end CommRingCat
