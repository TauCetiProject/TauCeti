/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.UnipotentInertia
public import TauCeti.RingTheory.Deformation.PowerSeries
public import TauCeti.RingTheory.Deformation.Problem.Complete

/-!
# The framed deformation ring of lifts with unipotent inertia

Let `K` be a nonarchimedean local field with residue field of order `q`, let `Λ` be a complete
Noetherian local ring with residue field `k`, and let `ρbar` be a two-dimensional representation of
the tame quotient `⟨σ, τ | σ τ σ⁻¹ = τ ^ q⟩` of the absolute Galois group of `K` over `k`, in the
normal form `TauCeti.Deformation.IsUnipotentInertiaNormalForm ρbar χ δ z`: residual inertia is
unipotent and nontrivial, and `χ` is a lift of its determinant trivial on inertia.

Over the Artinian coefficient algebras, the lifts `ρ` of `ρbar` with `(ρ(τ) - 1) ^ 2 = 0` and
determinant `χ` are parametrised, naturally, by three free elements of the maximal ideal
(`TauCeti.Deformation.unipotentInertiaEquiv`). This file passes to complete coefficients: the
continuous lifts to the objects `A` of `\hat{C}_Λ` satisfying the problem correspond to the
morphisms `Λ⟦X₀, X₁, X₂⟧ ⟶ A`, naturally in `A`. So the framed deformation ring with unipotent
inertia and determinant `χ` is the power series ring `Λ⟦X₀, X₁, X₂⟧`: it is formally smooth of
relative dimension three over `Λ`.

The universal lift is explicit. It sends `τ` and `σ` to the matrices of
`TauCeti.Deformation.coe_unipotentInertiaEquiv_symm_apply_iwasawaTau` and
`TauCeti.Deformation.coe_unipotentInertiaEquiv_symm_apply_iwasawaSigma` with coordinates the
variables `X₀`, `X₁`, `X₂`, and its Frobenius trace satisfies `q * (tr ρ(σ))² = (1 + q)² * χ(σ)`.

## Main definitions

* `TauCeti.Deformation.unipotentInertiaHomEquiv h hk A`: the continuous lifts to `A` satisfying the
  unipotent-inertia problem correspond to the morphisms `Λ⟦X₀, X₁, X₂⟧ ⟶ A`, and
  `TauCeti.Deformation.unipotentInertiaCorepresentableBy h hk`: the corresponding
  corepresentation of the functor of these lifts by `Λ⟦X₀, X₁, X₂⟧`.

## Main results

* `TauCeti.Deformation.unipotentInertiaHomEquiv_comp`: the correspondence is natural in `A`.
* `TauCeti.Deformation.unipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_zero`, `_one` and `_two`:
  the morphism classifying a lift sends the variables to its coordinates.
* `TauCeti.Deformation.coe_unipotentInertiaHomEquiv_apply_iwasawaTau` and
  `TauCeti.Deformation.coe_unipotentInertiaHomEquiv_apply_iwasawaSigma`: the
  values at `τ` and `σ` of the lift attached to a morphism out of `Λ⟦X₀, X₁, X₂⟧`.
* `TauCeti.Deformation.natCard_mul_trace_sq_eq_of_mem_continuousLiftSubfunctor`: the Frobenius
  trace of a continuous lift with unipotent inertia and determinant `χ` satisfies
  `q * (tr ρ(σ))² = (1 + q)² * χ(σ)`.

## References

* CaptainSude, *Every elliptic curve over a CM number field is modular* (v1.0.0, 2026), Lemma 3.1
  and its proof, for coefficients of residue characteristic five, `q ≡ 1 mod 5` and `ρbar(σ) = 1`.
-/

public section

open CategoryTheory IsLocalRing Matrix ValuativeRel

universe u v w

namespace TauCeti.Deformation

open ArtinLocalAlg CompleteLocalAlg

section Trace

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {ρbar : IwasawaGroup K →* GL (Fin 2) k} {χ : IwasawaGroup K →* Λˣ} {δ z : Λ}
  (h : IsUnipotentInertiaNormalForm ρbar χ δ z) {A : CompleteLocalAlg Λ k}

/-- The Frobenius trace of a continuous lift with unipotent inertia and determinant `χ` satisfies
`q * (tr ρ(σ))² = (1 + q)² * χ(σ)`. -/
theorem natCard_mul_trace_sq_eq_of_mem_continuousLiftSubfunctor {ρ : ContinuousLift ρbar A}
    (hρ : ρ ∈ (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
      h.det_residual_eq).continuousLiftSubfunctor.obj A) :
    (Nat.card 𝓀[K] : A.obj.left) *
        (ρ (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) A.obj.left).trace ^ 2 =
      (1 + Nat.card 𝓀[K]) ^ 2 * algebraMap Λ A.obj.left (χ (iwasawaSigma K)) := by
  refine eq_of_forall_toTruncation_eq fun m ↦ ?_
  have htr := natCard_mul_trace_sq_eq_of_mem_unipotentInertiaProblem h
    ((DeformationProblem.mem_continuousLiftSubfunctor_obj_iff _).mp hρ m)
  rw [toTruncation_hom_left_hom_apply, toTruncation_hom_left_hom_apply]
  simp only [Matrix.trace, Matrix.diag, ContinuousLift.truncation_apply] at htr
  simp only [map_mul, map_pow, map_add, map_one, map_natCast, map_sum, Matrix.trace, Matrix.diag,
    Ideal.Quotient.mk_algebraMap]
  -- The truncation and the quotient ring have the same carrier and algebra structure.
  exact htr

end Trace

section PowerSeries

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ] {k : Type u} [Field k] [Algebra Λ k]
  {K : Type w} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {ρbar : IwasawaGroup K →* GL (Fin 2) k} {χ : IwasawaGroup K →* Λˣ} {δ z : Λ}
  (h : IsUnipotentInertiaNormalForm ρbar χ δ z) (hk : Function.Surjective (algebraMap Λ k))
  {A : CompleteLocalAlg Λ k}

/-- Over an object `B` of `C_Λ`, the morphisms `Λ⟦X₀, X₁, X₂⟧ ⟶ B` correspond to the lifts with
unipotent inertia and determinant `χ`, by taking the images of the variables as coordinates. -/
private noncomputable def artinHomEquiv (B : ArtinLocalAlg Λ k) :
    (mvPowerSeries Λ (Fin 3) hk ⟶ (toCompleteLocalAlg Λ k).obj B) ≃
      (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
        h.det_residual_eq).obj B :=
  (mvPowerSeriesCorepresentableBy hk).homEquiv.trans (unipotentInertiaEquiv h B).symm

/-- The correspondence `artinHomEquiv` is natural in the Artinian coefficient algebra. -/
private theorem artinHomEquiv_comp ⦃B B' : ArtinLocalAlg Λ k⦄ (f : B ⟶ B')
    (φ : mvPowerSeries Λ (Fin 3) hk ⟶ (toCompleteLocalAlg Λ k).obj B) :
    (artinHomEquiv h hk B' (φ ≫ (toCompleteLocalAlg Λ k).map f)).val =
      Lift.map f (artinHomEquiv h hk B φ).val := by
  suffices (unipotentInertiaEquiv h B').symm ((mvPowerSeriesCorepresentableBy hk).homEquiv
      (φ ≫ (toCompleteLocalAlg Λ k).map f)) =
        ⟨Lift.map f (artinHomEquiv h hk B φ).val,
          DeformationProblem.map_mem _ f (artinHomEquiv h hk B φ).property⟩ from
    congrArg Subtype.val this
  refine (Equiv.symm_apply_eq _).mpr (funext fun i ↦ Subtype.ext ?_)
  refine Eq.trans ?_ (coe_unipotentInertiaEquiv_map_apply h _ f i).symm
  -- Both sides are the image of `X_i` under `φ` followed by `f`.
  exact (coe_mvPowerSeriesCorepresentableBy_homEquiv_apply hk _ i).trans <|
    (congrArg f.hom.left.hom (coe_mvPowerSeriesCorepresentableBy_homEquiv_apply hk φ i).symm).trans
      (congrArg (fun x : Fin 3 → maximalIdeal B.obj.left ↦ f.hom.left.hom (x i))
        ((unipotentInertiaEquiv h B).apply_symm_apply _).symm)

variable (A) in
/-- **The framed deformation ring with unipotent inertia is `Λ⟦X₀, X₁, X₂⟧`.** The continuous lifts
of `ρbar` to an object `A` of `\hat{C}_Λ` with `(ρ(τ) - 1) ^ 2 = 0` and determinant `χ` correspond
to the morphisms `Λ⟦X₀, X₁, X₂⟧ ⟶ A`. The coordinates of the lift attached to a morphism are the
images of the variables. The correspondence is natural in `A`
(`TauCeti.Deformation.unipotentInertiaHomEquiv_comp`). -/
noncomputable def unipotentInertiaHomEquiv :
    (mvPowerSeries Λ (Fin 3) hk ⟶ A) ≃
      {ρ : ContinuousLift ρbar A // ρ ∈ (unipotentInertiaProblem χ
        h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
          h.det_residual_eq).continuousLiftSubfunctor.obj A} :=
  DeformationProblem.continuousLiftHomEquiv _ (artinHomEquiv h hk) (artinHomEquiv_comp h hk) A

/-- The correspondence `unipotentInertiaHomEquiv` is natural: composing with a morphism `f : A ⟶ B`
pushes the lift forward along `f`. -/
theorem unipotentInertiaHomEquiv_comp {B : CompleteLocalAlg Λ k}
    (φ : mvPowerSeries Λ (Fin 3) hk ⟶ A) (f : A ⟶ B) :
    (unipotentInertiaHomEquiv h hk B (φ ≫ f)).val = (unipotentInertiaHomEquiv h hk A φ).val.map f :=
  DeformationProblem.continuousLiftHomEquiv_comp _ _ _ φ f

variable (φ : mvPowerSeries Λ (Fin 3) hk ⟶ A)

/-- The images of the variables under `φ : Λ⟦X₀, X₁, X₂⟧ ⟶ A` stay in the maximal ideal in the
truncations of `A`. -/
private theorem toTruncation_map_mvPowerSeriesX_mem (m : ℕ) (i : Fin 3) :
    (A.toTruncation m).hom.left.hom (φ.hom.left.hom (mvPowerSeriesX hk i)) ∈
      maximalIdeal (A.truncation m).obj.left :=
  map_mvPowerSeriesX_mem hk (φ ≫ A.toTruncation m) i

/-- The truncations of the lift attached to `φ : Λ⟦X₀, X₁, X₂⟧ ⟶ A` are the lifts whose coordinates
are the classes of the images of the variables. -/
private theorem truncation_unipotentInertiaHomEquiv (m : ℕ) :
    (unipotentInertiaHomEquiv h hk A φ).val.truncation m =
      ((unipotentInertiaEquiv h (A.truncation m)).symm fun i ↦
        ⟨_, toTruncation_map_mvPowerSeriesX_mem hk φ m i⟩).val :=
  (DeformationProblem.truncation_continuousLiftHomEquiv_apply _ (artinHomEquiv h hk)
    (artinHomEquiv_comp h hk) φ m).trans <|
      congrArg (fun x ↦ ((unipotentInertiaEquiv h (A.truncation m)).symm x).val) <|
        funext fun i ↦ Subtype.ext (coe_mvPowerSeriesCorepresentableBy_homEquiv_apply hk _ i)

/-- The image of `1 + X₁` under `φ` is a unit. -/
private theorem isUnit_one_add_map_mvPowerSeriesX :
    IsUnit (1 + φ.hom.left.hom (mvPowerSeriesX hk 1)) := by
  rw [CompleteLocalAlg.isUnit_iff_augmentation_ne_zero, map_add, map_one,
    augmentation_eq_zero_iff.mpr (map_mvPowerSeriesX_mem hk φ 1), add_zero]
  exact one_ne_zero

/-- **The universal lift at `τ`.** The lift attached to `φ : Λ⟦X₀, X₁, X₂⟧ ⟶ A` sends `τ` to
`!![1 + a, 1 + b; -a² / (1 + b), 1 - a]`, where `a` and `b` are the images of `X₀` and `X₁`. -/
theorem coe_unipotentInertiaHomEquiv_apply_iwasawaTau :
    letI a : A.obj.left := φ.hom.left.hom (mvPowerSeriesX hk 0)
    letI b : A.obj.left := φ.hom.left.hom (mvPowerSeriesX hk 1)
    ((unipotentInertiaHomEquiv h hk A φ).val (iwasawaTau K) :
        Matrix (Fin 2) (Fin 2) A.obj.left) =
      !![1 + a, 1 + b; -(a ^ 2 * Ring.inverse (1 + b)), 1 - a] := by
  ext i j
  refine eq_of_forall_toTruncation_eq fun m ↦ ?_
  have hτ := congrArg (fun ρ : Lift ρbar (A.truncation m) ↦
    (ρ (iwasawaTau K) : Matrix (Fin 2) (Fin 2) (A.truncation m).obj.left) i j)
    (truncation_unipotentInertiaHomEquiv h hk φ m)
  simp only [ContinuousLift.truncation_apply, coe_unipotentInertiaEquiv_symm_apply_iwasawaTau,
    toTruncation_hom_left_hom_apply] at hτ
  rw [toTruncation_hom_left_hom_apply]
  refine hτ.trans ?_
  have hu := (isUnit_one_add_map_mvPowerSeriesX hk φ).map_ringInverse
    (A.toTruncation m).hom.left.hom
  rw [map_add, map_one, toTruncation_hom_left_hom_apply, toTruncation_hom_left_hom_apply] at hu
  -- The two sides agree up to the identification of the truncation with the quotient ring.
  fin_cases i <;> fin_cases j <;> simp [hu] <;> rfl

/-- **The universal lift at `σ`.** The lift attached to `φ : Λ⟦X₀, X₁, X₂⟧ ⟶ A` sends `σ` to the
matrix of `TauCeti.Deformation.coe_unipotentInertiaEquiv_symm_apply_iwasawaSigma` whose coordinates
are the images `a`, `b`, `c - z` of `X₀`, `X₁`, `X₂`. -/
theorem coe_unipotentInertiaHomEquiv_apply_iwasawaSigma :
    letI a : A.obj.left := φ.hom.left.hom (mvPowerSeriesX hk 0)
    letI b : A.obj.left := φ.hom.left.hom (mvPowerSeriesX hk 1)
    letI c : A.obj.left := φ.hom.left.hom (mvPowerSeriesX hk 2) + algebraMap Λ A.obj.left z
    letI d : A.obj.left := algebraMap Λ A.obj.left δ
    ((unipotentInertiaHomEquiv h hk A φ).val (iwasawaSigma K) :
        Matrix (Fin 2) (Fin 2) A.obj.left) =
      !![Nat.card 𝓀[K] * d + a * c, (1 + b) * c;
        Ring.inverse (1 + b) * (a * (1 - Nat.card 𝓀[K]) * d - a ^ 2 * c), d - a * c] := by
  ext i j
  refine eq_of_forall_toTruncation_eq fun m ↦ ?_
  have hσ := congrArg (fun ρ : Lift ρbar (A.truncation m) ↦
    (ρ (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) (A.truncation m).obj.left) i j)
    (truncation_unipotentInertiaHomEquiv h hk φ m)
  simp only [ContinuousLift.truncation_apply, coe_unipotentInertiaEquiv_symm_apply_iwasawaSigma,
    toTruncation_hom_left_hom_apply] at hσ
  rw [toTruncation_hom_left_hom_apply]
  refine hσ.trans ?_
  have hu := (isUnit_one_add_map_mvPowerSeriesX hk φ).map_ringInverse
    (A.toTruncation m).hom.left.hom
  rw [map_add, map_one, toTruncation_hom_left_hom_apply, toTruncation_hom_left_hom_apply] at hu
  -- The two sides agree up to the identification of the truncation with the quotient ring.
  fin_cases i <;> fin_cases j <;> simp [hu] <;> rfl

variable (ρ : {ρ : ContinuousLift ρbar A // ρ ∈ (unipotentInertiaProblem χ
  h.coe_apply_iwasawaTau_sub_one_sq_eq_zero h.det_residual_eq).continuousLiftSubfunctor.obj A})

/-- The morphism `Λ⟦X₀, X₁, X₂⟧ ⟶ A` classifying a lift `ρ` sends `X₀` to the upper left entry of
`ρ(τ) - 1`. -/
@[simp]
theorem unipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_zero :
    ((unipotentInertiaHomEquiv h hk A).symm ρ).hom.left.hom (mvPowerSeriesX hk 0) =
      (ρ.val (iwasawaTau K) : Matrix (Fin 2) (Fin 2) A.obj.left) 0 0 - 1 := by
  obtain ⟨φ, rfl⟩ := (unipotentInertiaHomEquiv h hk A).surjective ρ
  simp [coe_unipotentInertiaHomEquiv_apply_iwasawaTau]

/-- The morphism `Λ⟦X₀, X₁, X₂⟧ ⟶ A` classifying a lift `ρ` sends `X₁` to the upper right entry of
`ρ(τ)`, minus one. -/
@[simp]
theorem unipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_one :
    ((unipotentInertiaHomEquiv h hk A).symm ρ).hom.left.hom (mvPowerSeriesX hk 1) =
      (ρ.val (iwasawaTau K) : Matrix (Fin 2) (Fin 2) A.obj.left) 0 1 - 1 := by
  obtain ⟨φ, rfl⟩ := (unipotentInertiaHomEquiv h hk A).surjective ρ
  simp [coe_unipotentInertiaHomEquiv_apply_iwasawaTau]

/-- The morphism `Λ⟦X₀, X₁, X₂⟧ ⟶ A` classifying a lift `ρ` sends `X₂` to the quotient of the upper
right entries of `ρ(σ)` and `ρ(τ)`, minus `z`. -/
@[simp]
theorem unipotentInertiaHomEquiv_symm_apply_mvPowerSeriesX_two :
    ((unipotentInertiaHomEquiv h hk A).symm ρ).hom.left.hom (mvPowerSeriesX hk 2) =
      Ring.inverse ((ρ.val (iwasawaTau K) : Matrix (Fin 2) (Fin 2) A.obj.left) 0 1) *
          (ρ.val (iwasawaSigma K) : Matrix (Fin 2) (Fin 2) A.obj.left) 0 1 -
        algebraMap Λ A.obj.left z := by
  obtain ⟨φ, rfl⟩ := (unipotentInertiaHomEquiv h hk A).surjective ρ
  simp [coe_unipotentInertiaHomEquiv_apply_iwasawaTau,
    coe_unipotentInertiaHomEquiv_apply_iwasawaSigma,
    Ring.inverse_mul_cancel_left _ _ (isUnit_one_add_map_mvPowerSeriesX hk φ)]

end PowerSeries

section Corepresentable

/-! The functor of continuous lifts takes values in the universe of the coefficients only when the
local field lives there too, so the corepresentation fixes a single universe. -/

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ] {k : Type u} [Field k] [Algebra Λ k]
  {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {ρbar : IwasawaGroup K →* GL (Fin 2) k} {χ : IwasawaGroup K →* Λˣ} {δ z : Λ}
  (h : IsUnipotentInertiaNormalForm ρbar χ δ z) (hk : Function.Surjective (algebraMap Λ k))
  {A : CompleteLocalAlg Λ k}

/-- **The framed deformation ring with unipotent inertia is `Λ⟦X₀, X₁, X₂⟧`**, as a
corepresentation of the functor of continuous lifts with `(ρ(τ) - 1) ^ 2 = 0` and determinant `χ`
on `\hat{C}_Λ`. Its bijections are `TauCeti.Deformation.unipotentInertiaHomEquiv`. -/
noncomputable def unipotentInertiaCorepresentableBy :
    (unipotentInertiaProblem χ h.coe_apply_iwasawaTau_sub_one_sq_eq_zero
      h.det_residual_eq).continuousLiftSubfunctor.toFunctor.CorepresentableBy
        (mvPowerSeries Λ (Fin 3) hk) where
  homEquiv {A} := unipotentInertiaHomEquiv h hk A
  homEquiv_comp f φ := Subtype.ext (unipotentInertiaHomEquiv_comp h hk φ f)

/-- The bijections of `unipotentInertiaCorepresentableBy` are `unipotentInertiaHomEquiv`. -/
theorem unipotentInertiaCorepresentableBy_homEquiv_apply (φ : mvPowerSeries Λ (Fin 3) hk ⟶ A) :
    (unipotentInertiaCorepresentableBy h hk).homEquiv φ = unipotentInertiaHomEquiv h hk A φ :=
  (rfl)

end Corepresentable

end TauCeti.Deformation
