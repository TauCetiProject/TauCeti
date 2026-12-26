/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.UnipotentInertia.DeformationRing
public import TauCeti.NumberTheory.LocalField.WildInertia.Basic
public import TauCeti.RingTheory.Deformation.Problem.Unipotent

/-!
# Lifts with unipotent inertia of the absolute Galois group

Let `K` be a nonarchimedean local field with residue field of order `q`, absolute Galois group
`G_K` and wild inertia `P_K`, and let `Λ` be a complete Noetherian local ring with residue field
`k`. An arithmetic Frobenius lift `σ` and a generator `τ` of tame inertia determine a quotient map
`G_K → G_K / P_K ≃ₜ* ⟨σ, τ | σ τ σ⁻¹ = τ ^ q⟩` onto the Iwasawa group
(`TauCeti.toIwasawaGroup`). Let `ρbar` be a two-dimensional representation of the Iwasawa group in
the normal form `TauCeti.Deformation.IsUnipotentInertiaNormalForm ρbar χ δ z`.

This file transports the framed deformation ring with unipotent inertia from the Iwasawa group to
`G_K`: the continuous lifts `ρ` of the inflation of `ρbar` to `G_K` with `(ρ(τ) - 1) ^ 2 = 0` and
determinant the inflation of `χ` are classified by `Λ⟦X₀, X₁, X₂⟧`. Every such lift is trivial on
`P_K`: the group `P_K` is pro-`p` for the residue characteristic `p` of `K`, which is nonzero in `k`,
and the values of a lift on `P_K` reduce to the identity, so none but the identity has order a power
of `p`. So the lifts are inflated from the Iwasawa group, where
`TauCeti.Deformation.unipotentInertiaCorepresentableBy` classifies them. In particular the Frobenius
trace of such a lift satisfies `q * (tr ρ(σ))² = (1 + q)² * χ(σ)`.

## Main definitions

* `TauCeti.Deformation.galoisUnipotentInertiaProblem hσ hτ χ hτ' hχ`: the deformation problem of
  lifts `ρ` of the inflation of `ρbar` to `G_K` with `(ρ(τ) - 1) ^ 2 = 0` and determinant the
  inflation of `χ`.
* `TauCeti.Deformation.galoisUnipotentInertiaHomEquiv hσ hτ h hk A`: the continuous lifts to `A`
  satisfying this problem correspond to the morphisms `Λ⟦X₀, X₁, X₂⟧ ⟶ A`, and
  `TauCeti.Deformation.galoisUnipotentInertiaCorepresentableBy hσ hτ h hk`: the corresponding
  corepresentation of the functor of these lifts by `Λ⟦X₀, X₁, X₂⟧`.

## Main results

* `TauCeti.Deformation.Lift.wildInertiaSubgroup_le_ker`: if `q` is nonzero in `k`, lifts of a
  residual representation trivial on wild inertia are trivial on wild inertia.
* `TauCeti.Deformation.comap_galoisUnipotentInertiaProblem`: inflated lifts satisfy the problem on
  `G_K` exactly when they satisfy `TauCeti.Deformation.unipotentInertiaProblem`.
* `TauCeti.Deformation.galoisUnipotentInertiaHomEquiv_comp`: the correspondence is natural in `A`.
* `TauCeti.Deformation.galoisUnipotentInertiaHomEquiv_apply`: the lift attached to a morphism
  `Λ⟦X₀, X₁, X₂⟧ ⟶ A` is the inflation of the lift of the Iwasawa group attached to it, and
  `TauCeti.Deformation.coe_galoisUnipotentInertiaHomEquiv_apply_tameGenerator` and
  `TauCeti.Deformation.coe_galoisUnipotentInertiaHomEquiv_apply_frobenius` give its values at `τ`
  and `σ`.
* `TauCeti.Deformation.galoisUnipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_zero`, `_one` and
  `_two`: the morphism classifying a lift sends the variables to its coordinates.
* `TauCeti.Deformation.natCard_mul_trace_sq_eq_of_mem_galoisUnipotentInertiaProblem` and its
  `_continuousLiftSubfunctor` variant: the Frobenius trace of a lift, or a continuous lift,
  satisfying the problem satisfies `q * (tr ρ(σ))² = (1 + q)² * χ(σ)`.

## References

* CaptainSude, *Every elliptic curve over a CM number field is modular* (v1.0.0, 2026), Lemma 3.1
  and its proof, for coefficients of residue characteristic five, `q ≡ 1 mod 5` and `ρbar(σ) = 1`.
-/

public section

open CategoryTheory IsLocalRing Matrix ValuativeRel

universe u v w

namespace TauCeti.Deformation

open ArtinLocalAlg CompleteLocalAlg

section WildInertia

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {A : ArtinLocalAlg Λ k}

/-- **Lifts stay trivial on wild inertia.** If `q` is nonzero in `k`, every lift of a residual
representation of `G_K` trivial on wild inertia is trivial on wild inertia. -/
theorem Lift.wildInertiaSubgroup_le_ker {n : Type*} [Fintype n] [DecidableEq n]
    {ρ₀ : Field.absoluteGaloisGroup K →* GL n k} (hρ₀ : wildInertiaSubgroup K ≤ ρ₀.ker)
    (hq : (Nat.card 𝓀[K] : k) ≠ 0) (ρ : Lift ρ₀ A) :
    wildInertiaSubgroup K ≤ ρ.toMonoidHom.ker := by
  have hp : ringChar 𝓀[K] ∣ Nat.card 𝓀[K] :=
    ringChar.dvd (by rw [← nsmul_one, card_nsmul_eq_zero'])
  exact Lift.le_ker_of_isProP (isProP_wildInertiaSubgroup K (ringChar 𝓀[K]))
    (ne_zero_of_dvd_ne_zero hq (Nat.cast_dvd_cast hp)) hρ₀ ρ

end WildInertia

section Problem

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {σ : Field.absoluteGaloisGroup K} {τ : inertiaSubgroup K} (hσ : IsArithFrobeniusLift K σ)
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  {A : ArtinLocalAlg Λ k}

variable {ρbar : IwasawaGroup K →* GL (Fin 2) k}

/-- For a residual representation in normal form, every lift of its inflation to `G_K` is trivial
on the kernel of the projection onto the Iwasawa group. -/
theorem IsUnipotentInertiaNormalForm.ker_toIwasawaGroup_le_ker {χ : IwasawaGroup K →* Λˣ}
    {δ z : Λ} (h : IsUnipotentInertiaNormalForm ρbar χ δ z)
    (ρ : Lift (ρbar.comp (toIwasawaGroup hσ τ hτ : Field.absoluteGaloisGroup K →* IwasawaGroup K))
      A) :
    (toIwasawaGroup hσ τ hτ : Field.absoluteGaloisGroup K →* IwasawaGroup K).ker ≤
      ρ.toMonoidHom.ker := by
  rw [ker_toIwasawaGroup]
  refine Lift.wildInertiaSubgroup_le_ker ?_ (left_ne_zero_of_mul h.natCard_mul_sq_ne_zero) ρ
  rw [← ker_toIwasawaGroup hσ hτ, ← MonoidHom.comap_ker]
  exact MonoidHom.ker_le_comap _ _

variable (χ : IwasawaGroup K →* Λˣ)

/-- The inflation of `ρbar` is unipotent at `τ` when `ρbar` is unipotent at `iwasawaTau K`. -/
private theorem apply_tameGenerator_sub_one_sq_eq_zero
    (hτ' : ((ρbar (iwasawaTau K) : Matrix (Fin 2) (Fin 2) k) - 1) ^ 2 = 0) :
    ((ρbar (toIwasawaGroup hσ τ hτ τ) : Matrix (Fin 2) (Fin 2) k) - 1) ^ 2 = 0 := by
  rwa [toIwasawaGroup_tameGenerator]

/-- The *deformation problem with unipotent inertia on `G_K`*: the lifts `ρ` of the inflation of
`ρbar` to `G_K` with `(ρ(τ) - 1) ^ 2 = 0` and determinant the inflation of `χ`. Its pullback to the
Iwasawa group is `TauCeti.Deformation.unipotentInertiaProblem χ hτ' hχ`
(`TauCeti.Deformation.comap_galoisUnipotentInertiaProblem`). -/
noncomputable def galoisUnipotentInertiaProblem
    (hτ' : ((ρbar (iwasawaTau K) : Matrix (Fin 2) (Fin 2) k) - 1) ^ 2 = 0)
    (hχ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g)) :
    DeformationProblem Λ
      (ρbar.comp (toIwasawaGroup hσ τ hτ : Field.absoluteGaloisGroup K →* IwasawaGroup K)) :=
  .unipotentAt Λ (τ : Field.absoluteGaloisGroup K) 2
      (apply_tameGenerator_sub_one_sq_eq_zero hσ hτ hτ') ⊓
    .fixedDet (χ.comp (toIwasawaGroup hσ τ hτ : Field.absoluteGaloisGroup K →* IwasawaGroup K))
      fun g ↦ hχ (toIwasawaGroup hσ τ hτ g)

variable {hτ' : ((ρbar (iwasawaTau K) : Matrix (Fin 2) (Fin 2) k) - 1) ^ 2 = 0}
  {hχ : ∀ g, GeneralLinearGroup.det (ρbar g) = Units.map (algebraMap Λ k) (χ g)}

/-- A lift satisfies the problem with unipotent inertia on `G_K` exactly when
`(ρ(τ) - 1) ^ 2 = 0` and its determinant is the inflation of `χ`. -/
@[simp]
theorem mem_galoisUnipotentInertiaProblem_obj_iff
    {ρ : Lift (ρbar.comp (toIwasawaGroup hσ τ hτ :
      Field.absoluteGaloisGroup K →* IwasawaGroup K)) A} :
    ρ ∈ (galoisUnipotentInertiaProblem hσ hτ χ hτ' hχ).obj A ↔
      ((ρ τ : Matrix (Fin 2) (Fin 2) A.obj.left) - 1) ^ 2 = 0 ∧
        ρ ∈ fixedDetLifts _ (χ.comp (toIwasawaGroup hσ τ hτ :
          Field.absoluteGaloisGroup K →* IwasawaGroup K)) A := by
  simp [galoisUnipotentInertiaProblem]

/-- **Inflation identifies the problems with unipotent inertia.** A lift of `ρbar` satisfies
`TauCeti.Deformation.unipotentInertiaProblem` exactly when its inflation to `G_K` satisfies the
problem with unipotent inertia on `G_K`. -/
@[simp]
theorem comap_galoisUnipotentInertiaProblem :
    (galoisUnipotentInertiaProblem hσ hτ χ hτ' hχ).comap (toIwasawaGroup hσ τ hτ) =
      unipotentInertiaProblem χ hτ' hχ := by
  rw [galoisUnipotentInertiaProblem, DeformationProblem.comap_inf,
    DeformationProblem.comap_fixedDet (isQuotientMap_toIwasawaGroup hσ hτ).surjective χ hχ,
    DeformationProblem.comap_unipotentAt]
  ext A ρ
  rw [mem_unipotentInertiaProblem_obj_iff, DeformationProblem.mem_inf_obj,
    DeformationProblem.mem_unipotentAt_obj_iff, DeformationProblem.mem_fixedDet_obj_iff,
    toIwasawaGroup_tameGenerator]

section Trace

variable {δ z : Λ} (h : IsUnipotentInertiaNormalForm ρbar χ δ z)

/-- The Frobenius trace of a lift of the inflation of `ρbar` to `G_K` satisfying the problem with
unipotent inertia satisfies `q * (tr ρ(σ))² = (1 + q)² * χ(σ)`. -/
theorem natCard_mul_trace_sq_eq_of_mem_galoisUnipotentInertiaProblem
    {ρ : Lift (ρbar.comp (toIwasawaGroup hσ τ hτ :
      Field.absoluteGaloisGroup K →* IwasawaGroup K)) A}
    (hρ : ρ ∈ (galoisUnipotentInertiaProblem hσ hτ χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
      h.det_residual_eq).obj A) :
    (Nat.card 𝓀[K] : A.obj.left) * (ρ σ : Matrix (Fin 2) (Fin 2) A.obj.left).trace ^ 2 =
      (1 + Nat.card 𝓀[K]) ^ 2 * algebraMap Λ A.obj.left (χ (iwasawaSigma K)) := by
  -- The lift `ρ` is inflated from a lift `ρ'` of `ρbar`, which satisfies the problem on the
  -- Iwasawa group.
  obtain ⟨ρ', rfl⟩ := (Lift.exists_restrict_eq_iff (isQuotientMap_toIwasawaGroup hσ hτ)).mpr
    (h.ker_toIwasawaGroup_le_ker hσ hτ ρ)
  rw [← DeformationProblem.mem_comap_obj_iff, comap_galoisUnipotentInertiaProblem] at hρ
  rw [Lift.restrict_apply, toIwasawaGroup_frobenius]
  exact natCard_mul_trace_sq_eq_of_mem_unipotentInertiaProblem h hρ

/-- **The trace relation on `G_K`.** The Frobenius trace of a continuous lift of the inflation of
`ρbar` to `G_K` with `(ρ(τ) - 1) ^ 2 = 0` and determinant the inflation of `χ` satisfies
`q * (tr ρ(σ))² = (1 + q)² * χ(σ)`. -/
theorem natCard_mul_trace_sq_eq_of_mem_galoisUnipotentInertiaProblem_continuousLiftSubfunctor
    {A : CompleteLocalAlg Λ k}
    {ρ : ContinuousLift (ρbar.comp (toIwasawaGroup hσ τ hτ :
      Field.absoluteGaloisGroup K →* IwasawaGroup K)) A}
    (hρ : ρ ∈ (galoisUnipotentInertiaProblem hσ hτ χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
      h.det_residual_eq).continuousLiftSubfunctor.obj A) :
    (Nat.card 𝓀[K] : A.obj.left) * (ρ σ : Matrix (Fin 2) (Fin 2) A.obj.left).trace ^ 2 =
      (1 + Nat.card 𝓀[K]) ^ 2 * algebraMap Λ A.obj.left (χ (iwasawaSigma K)) := by
  refine eq_of_forall_algHom_truncation_eq fun m f hf ↦ ?_
  have htr := natCard_mul_trace_sq_eq_of_mem_galoisUnipotentInertiaProblem hσ hτ χ h
    ((DeformationProblem.mem_continuousLiftSubfunctor_obj_iff _).mp hρ m)
  simpa [Matrix.trace_fin_two, ← hf] using htr

end Trace

end Problem

section Corepresentable

/-! The functor of continuous lifts takes values in the universe of the coefficients only when the
local field lives there too, so the corepresentation fixes a single universe. -/

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ] {k : Type u} [Field k] [Algebra Λ k]
  {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {σ : Field.absoluteGaloisGroup K} {τ : inertiaSubgroup K} (hσ : IsArithFrobeniusLift K σ)
  (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤)
  {ρbar : IwasawaGroup K →* GL (Fin 2) k} {χ : IwasawaGroup K →* Λˣ} {δ z : Λ}
  (h : IsUnipotentInertiaNormalForm ρbar χ δ z) (hk : Function.Surjective (algebraMap Λ k))
  {A : CompleteLocalAlg Λ k}

variable (A) in
/-- **The framed deformation ring with unipotent inertia on `G_K` is `Λ⟦X₀, X₁, X₂⟧`.** The
continuous lifts `ρ` of the inflation of `ρbar` to an object `A` of `\hat{C}_Λ` with
`(ρ(τ) - 1) ^ 2 = 0` and determinant the inflation of `χ` correspond to the morphisms
`Λ⟦X₀, X₁, X₂⟧ ⟶ A`. The lift attached to a morphism is the inflation of the lift of the Iwasawa
group attached to it by `TauCeti.Deformation.unipotentInertiaHomEquiv`
(`TauCeti.Deformation.galoisUnipotentInertiaHomEquiv_apply`), and the correspondence is natural in
`A` (`TauCeti.Deformation.galoisUnipotentInertiaHomEquiv_comp`). -/
noncomputable def galoisUnipotentInertiaHomEquiv :
    (mvPowerSeries Λ (Fin 3) hk ⟶ A) ≃
      {ρ : ContinuousLift (ρbar.comp (toIwasawaGroup hσ τ hτ :
          Field.absoluteGaloisGroup K →* IwasawaGroup K)) A //
        ρ ∈ (galoisUnipotentInertiaProblem hσ hτ χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
          h.det_residual_eq).continuousLiftSubfunctor.obj A} :=
  DeformationProblem.comapHomEquiv (isQuotientMap_toIwasawaGroup hσ hτ)
    (fun _ ↦ h.ker_toIwasawaGroup_le_ker hσ hτ)
    (comap_galoisUnipotentInertiaProblem hσ hτ χ) (unipotentInertiaCorepresentableBy h hk) A

/-- The correspondence `galoisUnipotentInertiaHomEquiv` is natural: composing with a morphism
`f : A ⟶ B` pushes the lift forward along `f`. -/
theorem galoisUnipotentInertiaHomEquiv_comp {B : CompleteLocalAlg Λ k}
    (φ : mvPowerSeries Λ (Fin 3) hk ⟶ A) (f : A ⟶ B) :
    (galoisUnipotentInertiaHomEquiv hσ hτ h hk B (φ ≫ f)).val =
      (galoisUnipotentInertiaHomEquiv hσ hτ h hk A φ).val.map f :=
  DeformationProblem.comapHomEquiv_comp _ _ _ _ φ f

variable (φ : mvPowerSeries Λ (Fin 3) hk ⟶ A)

/-- The lift attached by `galoisUnipotentInertiaHomEquiv` to a morphism `φ : Λ⟦X₀, X₁, X₂⟧ ⟶ A` is
the inflation to `G_K` of the lift of the Iwasawa group attached to `φ` by
`TauCeti.Deformation.unipotentInertiaHomEquiv`. -/
theorem galoisUnipotentInertiaHomEquiv_apply :
    (galoisUnipotentInertiaHomEquiv hσ hτ h hk A φ).val =
      ContinuousLift.restrict (toIwasawaGroup hσ τ hτ) (unipotentInertiaHomEquiv h hk A φ).val := by
  rw [galoisUnipotentInertiaHomEquiv, DeformationProblem.comapHomEquiv_apply,
    unipotentInertiaCorepresentableBy_homEquiv_apply]

/-- **The universal lift at `τ`.** The lift attached to `φ : Λ⟦X₀, X₁, X₂⟧ ⟶ A` sends the tame
generator `τ` to `!![1 + a, 1 + b; -a² / (1 + b), 1 - a]`, where `a` and `b` are the images of `X₀`
and `X₁`. -/
@[simp]
theorem coe_galoisUnipotentInertiaHomEquiv_apply_tameGenerator :
    letI a : A.obj.left := φ.hom.left.hom (mvPowerSeriesX hk 0)
    letI b : A.obj.left := φ.hom.left.hom (mvPowerSeriesX hk 1)
    ((galoisUnipotentInertiaHomEquiv hσ hτ h hk A φ).val τ : Matrix (Fin 2) (Fin 2) A.obj.left) =
      !![1 + a, 1 + b; -(a ^ 2 * Ring.inverse (1 + b)), 1 - a] := by
  rw [galoisUnipotentInertiaHomEquiv_apply, ContinuousLift.restrict_apply,
    toIwasawaGroup_tameGenerator, coe_unipotentInertiaHomEquiv_apply_iwasawaTau]

/-- **The universal lift at `σ`.** The lift attached to `φ : Λ⟦X₀, X₁, X₂⟧ ⟶ A` sends the Frobenius
lift `σ` to the matrix of `TauCeti.Deformation.coe_unipotentInertiaEquiv_symm_apply_iwasawaSigma`
whose coordinates are the images `a`, `b`, `c - z` of `X₀`, `X₁`, `X₂`. -/
@[simp]
theorem coe_galoisUnipotentInertiaHomEquiv_apply_frobenius :
    letI a : A.obj.left := φ.hom.left.hom (mvPowerSeriesX hk 0)
    letI b : A.obj.left := φ.hom.left.hom (mvPowerSeriesX hk 1)
    letI c : A.obj.left := φ.hom.left.hom (mvPowerSeriesX hk 2) + algebraMap Λ A.obj.left z
    letI d : A.obj.left := algebraMap Λ A.obj.left δ
    ((galoisUnipotentInertiaHomEquiv hσ hτ h hk A φ).val σ : Matrix (Fin 2) (Fin 2) A.obj.left) =
      !![Nat.card 𝓀[K] * d + a * c, (1 + b) * c;
        Ring.inverse (1 + b) * (a * (1 - Nat.card 𝓀[K]) * d - a ^ 2 * c), d - a * c] := by
  rw [galoisUnipotentInertiaHomEquiv_apply, ContinuousLift.restrict_apply,
    toIwasawaGroup_frobenius, coe_unipotentInertiaHomEquiv_apply_iwasawaSigma]

section Symm

variable (ρ : {ρ : ContinuousLift (ρbar.comp (toIwasawaGroup hσ τ hτ :
    Field.absoluteGaloisGroup K →* IwasawaGroup K)) A //
  ρ ∈ (galoisUnipotentInertiaProblem hσ hτ χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
    h.det_residual_eq).continuousLiftSubfunctor.obj A})

/-- The morphism `Λ⟦X₀, X₁, X₂⟧ ⟶ A` classifying a lift `ρ` sends `X₀` to the upper left entry of
`ρ(τ) - 1`. -/
@[simp]
theorem galoisUnipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_zero :
    ((galoisUnipotentInertiaHomEquiv hσ hτ h hk A).symm ρ).hom.left.hom (mvPowerSeriesX hk 0) =
      (ρ.val τ : Matrix (Fin 2) (Fin 2) A.obj.left) 0 0 - 1 := by
  obtain ⟨φ, rfl⟩ := (galoisUnipotentInertiaHomEquiv hσ hτ h hk A).surjective ρ
  simp

/-- The morphism `Λ⟦X₀, X₁, X₂⟧ ⟶ A` classifying a lift `ρ` sends `X₁` to the upper right entry of
`ρ(τ)`, minus one. -/
@[simp]
theorem galoisUnipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_one :
    ((galoisUnipotentInertiaHomEquiv hσ hτ h hk A).symm ρ).hom.left.hom (mvPowerSeriesX hk 1) =
      (ρ.val τ : Matrix (Fin 2) (Fin 2) A.obj.left) 0 1 - 1 := by
  obtain ⟨φ, rfl⟩ := (galoisUnipotentInertiaHomEquiv hσ hτ h hk A).surjective ρ
  simp

/-- The morphism `Λ⟦X₀, X₁, X₂⟧ ⟶ A` classifying a lift `ρ` sends `X₂` to the quotient of the upper
right entries of `ρ(σ)` and `ρ(τ)`, minus `z`. -/
@[simp]
theorem galoisUnipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_two :
    ((galoisUnipotentInertiaHomEquiv hσ hτ h hk A).symm ρ).hom.left.hom (mvPowerSeriesX hk 2) =
      Ring.inverse ((ρ.val τ : Matrix (Fin 2) (Fin 2) A.obj.left) 0 1) *
          (ρ.val σ : Matrix (Fin 2) (Fin 2) A.obj.left) 0 1 -
        algebraMap Λ A.obj.left z := by
  obtain ⟨φ, rfl⟩ := (galoisUnipotentInertiaHomEquiv hσ hτ h hk A).surjective ρ
  -- The lift is inflated from the Iwasawa group, where the image of `X₂` is known.
  rw [Equiv.symm_apply_apply, galoisUnipotentInertiaHomEquiv_apply, ContinuousLift.restrict_apply,
    ContinuousLift.restrict_apply, toIwasawaGroup_tameGenerator, toIwasawaGroup_frobenius,
    ← unipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_two h hk, Equiv.symm_apply_apply]

end Symm

/-- **The framed deformation ring with unipotent inertia on `G_K` is `Λ⟦X₀, X₁, X₂⟧`**, as a
corepresentation of the functor of continuous lifts of the inflation of `ρbar` with
`(ρ(τ) - 1) ^ 2 = 0` and determinant the inflation of `χ` on `\hat{C}_Λ`. Its bijections are
`TauCeti.Deformation.galoisUnipotentInertiaHomEquiv`. -/
noncomputable def galoisUnipotentInertiaCorepresentableBy :
    (galoisUnipotentInertiaProblem hσ hτ χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
      h.det_residual_eq).continuousLiftSubfunctor.toFunctor.CorepresentableBy
        (mvPowerSeries Λ (Fin 3) hk) :=
  DeformationProblem.corepresentableByOfComap (isQuotientMap_toIwasawaGroup hσ hτ)
    (fun _ ↦ h.ker_toIwasawaGroup_le_ker hσ hτ)
    (comap_galoisUnipotentInertiaProblem hσ hτ χ) (unipotentInertiaCorepresentableBy h hk)

/-- The bijections of `galoisUnipotentInertiaCorepresentableBy` are
`galoisUnipotentInertiaHomEquiv`. -/
theorem galoisUnipotentInertiaCorepresentableBy_homEquiv_apply :
    (galoisUnipotentInertiaCorepresentableBy hσ hτ h hk).homEquiv φ =
      galoisUnipotentInertiaHomEquiv hσ hτ h hk A φ :=
  DeformationProblem.corepresentableByOfComap_homEquiv_apply _ _ _ _ φ

/-- The inverse bijections of `galoisUnipotentInertiaCorepresentableBy` are those of
`galoisUnipotentInertiaHomEquiv`. -/
theorem galoisUnipotentInertiaCorepresentableBy_homEquiv_symm_apply
    (ρ : {ρ : ContinuousLift (ρbar.comp (toIwasawaGroup hσ τ hτ :
        Field.absoluteGaloisGroup K →* IwasawaGroup K)) A //
      ρ ∈ (galoisUnipotentInertiaProblem hσ hτ χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
        h.det_residual_eq).continuousLiftSubfunctor.obj A}) :
    (galoisUnipotentInertiaCorepresentableBy hσ hτ h hk).homEquiv.symm ρ =
      (galoisUnipotentInertiaHomEquiv hσ hτ h hk A).symm ρ :=
  DeformationProblem.corepresentableByOfComap_homEquiv_symm_apply _ _ _ _ ρ

end Corepresentable

end TauCeti.Deformation
