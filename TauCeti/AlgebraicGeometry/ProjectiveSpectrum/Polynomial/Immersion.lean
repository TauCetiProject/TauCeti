/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.AffineModel
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.FieldExtension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Coproduct
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Polynomial
public import TauCeti.AlgebraicGeometry.Limits.Sigma
public import TauCeti.AlgebraicGeometry.Scheme.DenseAffineCover

/-!
# Immersions into polynomial projective spaces over a base scheme

For a scheme `S`, the polynomial projective space `ℙ^σ_S` on a finite set `σ` of coordinates is
the base change `Proj ℤ[σ] ×_ℤ S`, written here as the pullback of
`Proj.toSpecCoeff : Proj ℤ[σ] ⟶ Spec ℤ` along the unique morphism `S ⟶ Spec ℤ`. A morphism
`V ⟶ ℙ^σ_S` over `S` is the same as a pair of a morphism `α : V ⟶ Proj ℤ[σ]` and the structure
morphism `V ⟶ S`, and we state immersions into `ℙ^σ_S` through `pullback.lift α φ`.

Over an affine base `Spec R`, base change of the coefficients identifies `ℙ^σ_{Spec R}` with
`Proj R[σ]` (`isPullback_projectiveCoeffMap_specULiftZ`, the cartesian square
`TauCeti.MvPolynomial.isPullback_projectiveCoeffMap` over the unique morphism to `Spec ℤ`).

This file records the properties of such immersions used in Chow's lemma over a general base
(Stacks, Lemma 30.18.1 (0200)):

* an affine scheme of finite type over `S` whose image lies in an affine open of `S` immerses
  into some `ℙ^σ_S` (`exists_isImmersion_pullbackLift_of_isAffineOpen`);
* a finite coproduct of schemes immersing into projective spaces over `S` immerses into one
  projective space over `S` (`exists_isImmersion_pullbackLift_sigmaDesc`), and so does a finite
  union of pairwise disjoint opens of an `S`-scheme (`exists_isImmersion_pullbackLift_iSup`);
* every point of an `S`-scheme of locally finite type has arbitrarily small affine
  neighbourhoods immersing into some `ℙ^σ_S`
  (`exists_isAffineOpen_isImmersion_pullbackLift`), and, when the scheme has finitely many
  irreducible components, an affine neighbourhood containing all generic points that immerses
  into some `ℙ^σ_S` (`exists_genericPoints_subset_isImmersion_pullbackLift`).

The first is the affine model `TauCeti.exists_projectiveClosedModel` transported along the
cartesian square `isPullback_projectiveCoeffMap_specULiftZ` and the open immersion of
an affine open into `S`. The second embeds `∐ Proj ℤ[σ i]`, which is projective over `ℤ`
(`AlgebraicGeometry.Scheme.IsProjectiveOver.sigma`), into some `Proj ℤ[τ]`; the summands land in
pairwise disjoint closed subschemes. The finite products over `S` of closed subschemes of such
spaces, which Chow's lemma also needs, are in
`TauCeti.AlgebraicGeometry.exists_isClosedImmersion_pullback_finite_product`.

## References

* [Stacks Project, Lemma 30.18.1](https://stacks.math.columbia.edu/tag/0200), the proof.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open scoped Function

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace TauCeti.AlgebraicGeometry

variable {S : Scheme.{u}}

/-- Over an affine base `Spec R`, the polynomial projective space
`ℙ^σ_{Spec R} = Proj ℤ[σ] ×_ℤ Spec R` is `Proj R[σ]`: base change of the coefficients along
`ℤ → R` gives a cartesian square over the unique morphism `Spec R ⟶ Spec ℤ`. -/
theorem isPullback_projectiveCoeffMap_specULiftZ (σ R : Type u) [CommRing R]
    [Algebra (ULift.{u} ℤ) R] :
    IsPullback (TauCeti.MvPolynomial.projectiveCoeffMap σ (ULift.{u} ℤ) R)
      (Proj.toSpecCoeff (homogeneousSubmodule σ R))
      (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
      (specULiftZIsTerminal.from (Spec (.of R))) := by
  convert TauCeti.MvPolynomial.isPullback_projectiveCoeffMap σ (ULift.{u} ℤ) R using 1
  exact specULiftZIsTerminal.hom_ext _ _

/-- An affine scheme of finite type over `S` whose image lies in an affine open of `S` immerses,
over `S`, into a polynomial projective space `ℙ^σ_S = Proj ℤ[σ] ×_ℤ S` on finitely many
coordinates. -/
theorem exists_isImmersion_pullbackLift_of_isAffineOpen {V : Scheme.{u}} [IsAffine V]
    (φ : V ⟶ S) [LocallyOfFiniteType φ] {W : S.Opens} (hW : IsAffineOpen W)
    (hφ : Set.range φ ⊆ W) :
    ∃ (σ : Type u) (_ : Finite σ) (α : V ⟶ Proj (homogeneousSubmodule σ (ULift.{u} ℤ))),
      IsImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (g := specULiftZIsTerminal.from S) α φ (specULiftZIsTerminal.hom_ext _ _)) := by
  let ψ : V ⟶ Spec Γ(S, W) :=
    IsOpenImmersion.lift hW.fromSpec φ (by rwa [hW.range_fromSpec])
  have hψ : ψ ≫ hW.fromSpec = φ := IsOpenImmersion.lift_fac _ _ _
  have : LocallyOfFiniteType ψ := by
    have : LocallyOfFiniteType (ψ ≫ hW.fromSpec) := hψ ▸ inferInstance
    exact locallyOfFiniteType_of_comp ψ hW.fromSpec
  obtain ⟨σ, hσ, P, j, e, hj, he⟩ := TauCeti.exists_projectiveClosedModel ψ
  let R := Γ(S, W)
  -- The integers enter through `ULift ℤ`, which keeps `Spec ℤ` in the universe of `S`.
  let : Algebra (ULift.{u} ℤ) R := ULift.algebra' ℤ R
  let a : V ⟶ Proj (homogeneousSubmodule σ R) := j.left ≫ e.left
  have ha : a ≫ Proj.toSpecCoeff (homogeneousSubmodule σ R) = ψ := by
    have he' : e.left ≫ Proj.toSpecCoeff (homogeneousSubmodule σ R) = P.hom := Over.w e
    simp only [a, Category.assoc, he']
    exact Over.w j
  let c := TauCeti.MvPolynomial.projectiveCoeffMap σ (ULift.{u} ℤ) R
  let β : Proj (homogeneousSubmodule σ R) ⟶
      pullback (Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (specULiftZIsTerminal.from S) :=
    pullback.lift c (Proj.toSpecCoeff _ ≫ hW.fromSpec) (specULiftZIsTerminal.hom_ext _ _)
  have hβ : IsPullback β (Proj.toSpecCoeff (homogeneousSubmodule σ R)) (pullback.snd _ _)
      hW.fromSpec := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    simp only [β, pullback.lift_fst]
    rw [specULiftZIsTerminal.hom_ext (hW.fromSpec ≫ _) (specULiftZIsTerminal.from _)]
    exact isPullback_projectiveCoeffMap_specULiftZ σ R
  have : IsOpenImmersion β := MorphismProperty.of_isPullback hβ.flip inferInstance
  refine ⟨σ, hσ, a ≫ c, ?_⟩
  have : pullback.lift (a ≫ c) φ (specULiftZIsTerminal.hom_ext _ _) = a ≫ β := by
    apply pullback.hom_ext
    · simp [β]
    · simp [β, reassoc_of% ha, hψ]
  rw [this]
  have : IsOpenImmersion j.left := hj
  have : IsClosedImmersion e.left := he
  infer_instance

/-- If each member of a finite family of schemes over `S` immerses over `S` into a polynomial
projective space `ℙ^{σ i}_S`, then so does their coproduct, into one polynomial projective space
`ℙ^τ_S`. -/
theorem exists_isImmersion_pullbackLift_sigmaDesc {ι : Type*} [Finite ι] {V : ι → Scheme.{u}}
    (φ : ∀ i, V i ⟶ S) {σ : ι → Type u} [∀ i, Finite (σ i)]
    (α : ∀ i, V i ⟶ Proj (homogeneousSubmodule (σ i) (ULift.{u} ℤ)))
    (hα : ∀ i, IsImmersion (pullback.lift
      (f := Proj.toSpecCoeff (homogeneousSubmodule (σ i) (ULift.{u} ℤ)))
      (g := specULiftZIsTerminal.from S) (α i) (φ i) (specULiftZIsTerminal.hom_ext _ _))) :
    ∃ (τ : Type u) (_ : Finite τ) (β : ∐ V ⟶ Proj (homogeneousSubmodule τ (ULift.{u} ℤ))),
      IsImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)))
        (g := specULiftZIsTerminal.from S) β (Sigma.desc φ)
        (specULiftZIsTerminal.hom_ext _ _)) := by
  let Q : ι → Scheme.{u} := fun i ↦ Proj (homogeneousSubmodule (σ i) (ULift.{u} ℤ))
  obtain ⟨τ, hτ, c, hc, -⟩ :=
    Scheme.IsProjectiveOver.exists_isClosedImmersion_polynomial (ULift.{u} ℤ) (X := ∐ Q)
  let π := Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ))
  let t := specULiftZIsTerminal.from S
  let m : ∀ i, pullback (Proj.toSpecCoeff (homogeneousSubmodule (σ i) (ULift.{u} ℤ))) t ⟶
      pullback π t := fun i ↦
    pullback.lift (pullback.fst _ _ ≫ Sigma.ι Q i ≫ c) (pullback.snd _ _)
      (specULiftZIsTerminal.hom_ext _ _)
  have hm (i : ι) : IsClosedImmersion (m i) :=
    MorphismProperty.pullbackLift_fst_snd (P := @IsClosedImmersion) t
      (specULiftZIsTerminal.hom_ext _ _) inferInstance
  have hdisj : Pairwise (Disjoint on fun i ↦ Set.range (m i)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have h : (m j ≫ pullback.fst π t) b = (m i ≫ pullback.fst π t) a := by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hb]
    simp only [m, pullback.lift_fst, Scheme.Hom.comp_apply] at h
    exact hij ((Sigma.mk.inj_iff.mp ((sigmaι_eq_iff Q j i _ _).mp
      (c.isClosedEmbedding.injective h))).1.symm)
  have : IsClosedImmersion (Sigma.desc m) :=
    isClosedImmersion_sigmaDesc m hdisj (locallyFinite_of_finite _)
  have : IsImmersion (Limits.Sigma.map fun i ↦ pullback.lift
      (f := Proj.toSpecCoeff (homogeneousSubmodule (σ i) (ULift.{u} ℤ))) (g := t) (α i) (φ i)
      (specULiftZIsTerminal.hom_ext _ _)) :=
    (IsZariskiLocalAtTarget.sigmaMap_iff _ @IsImmersion).2 hα
  refine ⟨τ, hτ, Sigma.desc fun i ↦ α i ≫ Sigma.ι Q i ≫ c, ?_⟩
  have : pullback.lift (f := π) (g := t) (Sigma.desc fun i ↦ α i ≫ Sigma.ι Q i ≫ c)
      (Sigma.desc φ) (specULiftZIsTerminal.hom_ext _ _) =
      Limits.Sigma.map (fun i ↦ pullback.lift
        (f := Proj.toSpecCoeff (homogeneousSubmodule (σ i) (ULift.{u} ℤ))) (g := t) (α i) (φ i)
        (specULiftZIsTerminal.hom_ext _ _)) ≫ Sigma.desc m := by
    refine Sigma.hom_ext _ _ fun i ↦ pullback.hom_ext ?_ ?_ <;> simp [m]
  rw [this]
  infer_instance

/-- If each member of a finite family of pairwise disjoint opens of an `S`-scheme immerses over
`S` into a polynomial projective space `ℙ^{σ i}_S`, then so does their union, into one polynomial
projective space `ℙ^τ_S`. -/
theorem exists_isImmersion_pullbackLift_iSup {X : Scheme.{u}} (f : X ⟶ S) {ι : Type*}
    [Finite ι] {A : ι → X.Opens} (hA : Pairwise (Disjoint on A)) {σ : ι → Type u}
    [∀ i, Finite (σ i)] (α : ∀ i, (A i).toScheme ⟶ Proj (homogeneousSubmodule (σ i) (ULift.{u} ℤ)))
    (hα : ∀ i, IsImmersion (pullback.lift
      (f := Proj.toSpecCoeff (homogeneousSubmodule (σ i) (ULift.{u} ℤ)))
      (g := specULiftZIsTerminal.from S) (α i) ((A i).ι ≫ f) (specULiftZIsTerminal.hom_ext _ _))) :
    ∃ (τ : Type u) (_ : Finite τ)
      (β : (⨆ i, A i).toScheme ⟶ Proj (homogeneousSubmodule τ (ULift.{u} ℤ))),
      IsImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)))
        (g := specULiftZIsTerminal.from S) β ((⨆ i, A i).ι ≫ f)
        (specULiftZIsTerminal.hom_ext _ _)) := by
  let e : ∐ (fun i ↦ (A i).toScheme) ⟶ (⨆ i, A i).toScheme :=
    Sigma.desc fun i ↦ X.homOfLE (le_iSup A i)
  have : IsIso e :=
    (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk _ _)).mp
      (nonempty_isColimit_cofanMk_of (fun i ↦ X.homOfLE (le_iSup A i)) (by
        simp only [Scheme.opensRange_homOfLE, ← Scheme.Hom.preimage_iSup,
          Scheme.Opens.ι_preimage_self]) fun i j hij ↦ by
        rw [Function.onFun, Scheme.opensRange_homOfLE, Scheme.opensRange_homOfLE,
          ← TopologicalSpace.Opens.coe_disjoint]
        exact (TopologicalSpace.Opens.coe_disjoint.mpr (hA hij)).preimage _)
  obtain ⟨τ, hτ, β, hβ⟩ := exists_isImmersion_pullbackLift_sigmaDesc (fun i ↦ (A i).ι ≫ f) α hα
  refine ⟨τ, hτ, inv e ≫ β, ?_⟩
  have : pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule τ (ULift.{u} ℤ)))
      (g := specULiftZIsTerminal.from S) (inv e ≫ β) ((⨆ i, A i).ι ≫ f)
      (specULiftZIsTerminal.hom_ext _ _) = inv e ≫ pullback.lift β (Sigma.desc fun i ↦ (A i).ι ≫ f)
        (specULiftZIsTerminal.hom_ext _ _) := by
    rw [← cancel_epi e]
    refine pullback.hom_ext ?_ ?_
    · simp
    · simp only [IsIso.hom_inv_id_assoc, pullback.lift_snd]
      exact Sigma.hom_ext _ _ fun i ↦ by simp [e]
  rw [this]
  infer_instance

section Neighbourhoods

variable {X : Scheme.{u}} (f : X ⟶ S)

/-- Every neighbourhood of a point contains an affine neighbourhood of the point that immerses,
over `S`, into a polynomial projective space `ℙ^σ_S`. -/
theorem exists_isAffineOpen_isImmersion_pullbackLift [LocallyOfFiniteType f] {x : X} {N : X.Opens}
    (hxN : x ∈ N) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ N ∧ ∃ (σ : Type u) (_ : Finite σ)
      (α : W.toScheme ⟶ Proj (homogeneousSubmodule σ (ULift.{u} ℤ))),
      IsImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (g := specULiftZIsTerminal.from S) α (W.ι ≫ f) (specULiftZIsTerminal.hom_ext _ _)) := by
  obtain ⟨B, hB, hxB, -⟩ := exists_isAffineOpen_mem_and_subset (x := f x) (U := ⊤) trivial
  obtain ⟨W, hW, hxW, hWN⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := N ⊓ f ⁻¹ᵁ B)
    ⟨hxN, hxB⟩
  have : IsAffine W.toScheme := hW
  obtain ⟨σ, hσ, α, hα⟩ := exists_isImmersion_pullbackLift_of_isAffineOpen (W.ι ≫ f) hB (by
    rintro _ ⟨y, rfl⟩
    have hy : W.ι y ∈ (W : Set X) := by rw [← Scheme.Opens.range_ι]; exact ⟨y, rfl⟩
    exact (hWN hy).2)
  exact ⟨W, hW, hxW, fun y hy ↦ (hWN hy).1, σ, hσ, α, hα⟩

/-- On an `S`-scheme of locally finite type with finitely many irreducible components, every point
has an affine neighbourhood containing all generic points that immerses, over `S`, into a
polynomial projective space `ℙ^σ_S`. -/
theorem exists_genericPoints_subset_isImmersion_pullbackLift [LocallyOfFiniteType f]
    (hX : (irreducibleComponents X).Finite) (x : X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ genericPoints X ⊆ V ∧
      ∃ (σ : Type u) (_ : Finite σ)
        (α : V.toScheme ⟶ Proj (homogeneousSubmodule σ (ULift.{u} ℤ))),
        IsImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
          (g := specULiftZIsTerminal.from S) α (V.ι ≫ f) (specULiftZIsTerminal.hom_ext _ _)) := by
  obtain ⟨ι, _, W, hW, hdisj, hx, hη⟩ := X.exists_pairwise_disjoint_genericPoints_subset_iSup hX
    (P := fun W ↦ IsAffineOpen W ∧ ∃ (σ : Type u) (_ : Finite σ)
      (α : W.toScheme ⟶ Proj (homogeneousSubmodule σ (ULift.{u} ℤ))),
      IsImmersion (pullback.lift (f := Proj.toSpecCoeff (homogeneousSubmodule σ (ULift.{u} ℤ)))
        (g := specULiftZIsTerminal.from S) α (W.ι ≫ f) (specULiftZIsTerminal.hom_ext _ _)))
    (fun _ _ hy ↦
      let ⟨W, hW, hyW, hWN, h⟩ := exists_isAffineOpen_isImmersion_pullbackLift f hy
      ⟨W, ⟨hW, h⟩, hyW, hWN⟩) x
  choose hW σ hσ α hα using hW
  obtain ⟨τ, hτ, β, hβ⟩ := exists_isImmersion_pullbackLift_iSup f hdisj α hα
  exact ⟨⨆ i, W i, IsAffineOpen.iSup_of_disjoint hW hdisj, hx, hη, τ, hτ, β, hβ⟩

end Neighbourhoods

end TauCeti.AlgebraicGeometry
