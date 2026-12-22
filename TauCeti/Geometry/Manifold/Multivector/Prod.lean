/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Prod
public import TauCeti.Geometry.Manifold.Multivector.Related
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# The product of two multivector fields

Multivector fields `P` on `M` and `Q` on `N` of the same degree `k` define the multivector field
`P + Q` on `M × N`, `TauCeti.MultivectorField.prod P Q`: at `(x, y)` it is the sum of `P_x` and
`Q_y`, pushed forward along the inclusions of the slices `M × {y}` and `{x} × N`. On covectors
`αᵢ ∘ d pr₁ + βᵢ ∘ d pr₂` it takes the value `P_x(α₁, …, α_k) + Q_y(β₁, …, β_k)`
(`TauCeti.MultivectorField.prod_apply_add`). For bivector fields this is the product of Poisson
structures.

In positive degree the projections relate `P + Q` to `P` and to `Q`
(`TauCeti.MultivectorField.isRelated_fst`, `TauCeti.MultivectorField.isRelated_snd`) and to no other
field (`TauCeti.MultivectorField.isRelated_fst_iff`, `TauCeti.MultivectorField.isRelated_snd_iff`).
Products of related multivector fields are related by the product map
(`TauCeti.MultivectorField.IsRelated.prodMap`). The diagonal `M → M × M` relates `P` to `P + (-P)`
only when `P = 0` (`TauCeti.MultivectorField.isRelated_diag_prod_neg_iff`).

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), §2.3 and Problem 1.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.MultivectorField

variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {k : ℕ}

/-- The multivector field `P + Q` on `M × N` defined by multivector fields `P` on `M` and `Q` on
`N`: at `(x, y)` it is the sum of the pushforwards of `P_x` along `x' ↦ (x', y)` and of `Q_y` along
`y' ↦ (x, y')`. -/
def prod (P : MultivectorField I M k) (Q : MultivectorField J N k) :
    MultivectorField (I.prod J) (M × N) k where
  toFun z :=
    (P z.1).compContinuousLinearMap
        (ContinuousLinearMap.precomp ℝ (mfderiv I (I.prod J) (fun x ↦ (x, z.2)) z.1)) +
      (Q z.2).compContinuousLinearMap
        (ContinuousLinearMap.precomp ℝ (mfderiv J (I.prod J) (fun y ↦ (z.1, y)) z.2))
  contMDiff_toFun z := by
    refine ContMDiffAt.add_sectionAlong (b := id) ?_ ?_
    · exact P.contMDiffAt_pushforward (a := Prod.fst) (f := fun (z : M × N) x ↦ (x, z.2))
        (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)).contMDiffAt contMDiffAt_fst
    · exact Q.contMDiffAt_pushforward (a := Prod.snd) (f := fun (z : M × N) y ↦ (z.1, y))
        ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt contMDiffAt_snd

/-- `P + Q` evaluates covectors of `M × N` at `(x, y)` as the sum of the values of `P` and `Q` on
their restrictions to the slices through `(x, y)`. -/
theorem prod_apply (P : MultivectorField I M k) (Q : MultivectorField J N k) (z : M × N)
    (α : Fin k → (TangentSpace (I.prod J) z →L[ℝ] ℝ)) :
    P.prod Q z α =
      P z.1 (fun i ↦ α i ∘L mfderiv I (I.prod J) (fun x ↦ (x, z.2)) z.1) +
        Q z.2 (fun i ↦ α i ∘L mfderiv J (I.prod J) (fun y ↦ (z.1, y)) z.2) :=
  (rfl)

section Slices

omit [IsManifold I 1 M] [IsManifold J 1 N]

/-! The slice inclusions are right inverse to the projections, and the other projection is constant
on each slice. After the derivatives are rewritten, each identity is the evaluation of `inl`, `inr`,
`fst` and `snd` on the product `E × E'` of the model spaces. -/

private theorem mfderiv_fst_mfderiv_prodMkLeft (z : M × N) (v : TangentSpace I z.1) :
    mfderiv (I.prod J) I Prod.fst z (mfderiv I (I.prod J) (fun x ↦ (x, z.2)) z.1 v) = v := by
  rw [mfderiv_fst, mfderiv_prod_left]
  rfl

private theorem mfderiv_snd_mfderiv_prodMkLeft (z : M × N) (v : TangentSpace I z.1) :
    mfderiv (I.prod J) J Prod.snd z (mfderiv I (I.prod J) (fun x ↦ (x, z.2)) z.1 v) = 0 := by
  rw [mfderiv_snd, mfderiv_prod_left]
  rfl

private theorem mfderiv_fst_mfderiv_prodMkRight (z : M × N) (v : TangentSpace J z.2) :
    mfderiv (I.prod J) I Prod.fst z (mfderiv J (I.prod J) (fun y ↦ (z.1, y)) z.2 v) = 0 := by
  rw [mfderiv_fst, mfderiv_prod_right]
  rfl

private theorem mfderiv_snd_mfderiv_prodMkRight (z : M × N) (v : TangentSpace J z.2) :
    mfderiv (I.prod J) J Prod.snd z (mfderiv J (I.prod J) (fun y ↦ (z.1, y)) z.2 v) = v := by
  rw [mfderiv_snd, mfderiv_prod_right]
  rfl

end Slices

/-- `P + Q` evaluates the covectors `αᵢ ∘ d pr₁ + βᵢ ∘ d pr₂` at `(x, y)` to
`P_x(α₁, …, α_k) + Q_y(β₁, …, β_k)`. -/
theorem prod_apply_add (P : MultivectorField I M k) (Q : MultivectorField J N k) (z : M × N)
    (α : Fin k → (TangentSpace I z.1 →L[ℝ] ℝ)) (β : Fin k → (TangentSpace J z.2 →L[ℝ] ℝ)) :
    P.prod Q z (fun i ↦ α i ∘L mfderiv (I.prod J) I Prod.fst z +
        β i ∘L mfderiv (I.prod J) J Prod.snd z) = P z.1 α + Q z.2 β := by
  rw [prod_apply]
  congr 2 <;> funext i <;> ext v
  · refine (congrArg₂ (fun a b ↦ α i a + β i b) (mfderiv_fst_mfderiv_prodMkLeft z v)
      (mfderiv_snd_mfderiv_prodMkLeft z v)).trans ?_
    rw [map_zero, add_zero]
  · refine (congrArg₂ (fun a b ↦ α i a + β i b) (mfderiv_fst_mfderiv_prodMkRight z v)
      (mfderiv_snd_mfderiv_prodMkRight z v)).trans ?_
    rw [map_zero, zero_add]

variable {P P₁ P₂ : MultivectorField I M k} {Q Q₁ Q₂ : MultivectorField J N k}

@[simp]
theorem prod_zero_zero :
    (0 : MultivectorField I M k).prod (0 : MultivectorField J N k) = 0 := by
  ext z α
  simp [prod_apply]

theorem prod_add_add : (P₁ + P₂).prod (Q₁ + Q₂) = P₁.prod Q₁ + P₂.prod Q₂ := by
  ext z α
  simp only [prod_apply, ContMDiffSection.coe_add, Pi.add_apply, _root_.add_apply]
  exact add_add_add_comm _ _ _ _

/-- The opposite of a product is the product of the opposites. -/
theorem prod_neg_neg : (-P).prod (-Q) = -P.prod Q := by
  ext z α
  simp only [prod_apply, ContMDiffSection.coe_neg, Pi.neg_apply, _root_.neg_apply]
  exact (neg_add _ _).symm

/-! ### The projections -/

/-- In positive degree, the first projection relates `P + Q` to `P`. -/
theorem isRelated_fst [NeZero k] (P : MultivectorField I M k) (Q : MultivectorField J N k) :
    IsRelated ContMDiffMap.fst (P.prod Q) P := by
  refine (isRelated_iff_of_coe_eq (funext ContMDiffMap.fst_apply)).2 fun z α ↦ ?_
  have h := P.prod_apply_add Q z α 0
  rw [(Q z.2).map_zero, add_zero] at h
  simpa only [Pi.zero_apply, ContinuousLinearMap.zero_comp, add_zero] using h

/-- In positive degree, the second projection relates `P + Q` to `Q`. -/
theorem isRelated_snd [NeZero k] (P : MultivectorField I M k) (Q : MultivectorField J N k) :
    IsRelated ContMDiffMap.snd (P.prod Q) Q := by
  refine (isRelated_iff_of_coe_eq (funext ContMDiffMap.snd_apply)).2 fun z β ↦ ?_
  have h := P.prod_apply_add Q z 0 β
  rw [(P z.1).map_zero, zero_add] at h
  simpa only [Pi.zero_apply, ContinuousLinearMap.zero_comp, zero_add] using h

/-- In positive degree, the first projection relates `P + Q` to `P` and to no other multivector
field on `M`. -/
@[simp]
theorem isRelated_fst_iff [NeZero k] [Nonempty N] :
    IsRelated ContMDiffMap.fst (P₁.prod Q) P₂ ↔ P₁ = P₂ := by
  refine ⟨fun h ↦ (isRelated_fst P₁ Q).eq_of_surjective h ?_,
    by rintro rfl; exact isRelated_fst _ _⟩
  rw [show ⇑(ContMDiffMap.fst : C^∞⟮I.prod J, M × N; I, M⟯) = Prod.fst from
    funext ContMDiffMap.fst_apply]
  exact Prod.fst_surjective

/-- In positive degree, the second projection relates `P + Q` to `Q` and to no other multivector
field on `N`. -/
@[simp]
theorem isRelated_snd_iff [NeZero k] [Nonempty M] :
    IsRelated ContMDiffMap.snd (P.prod Q₁) Q₂ ↔ Q₁ = Q₂ := by
  refine ⟨fun h ↦ (isRelated_snd P Q₁).eq_of_surjective h ?_,
    by rintro rfl; exact isRelated_snd _ _⟩
  rw [show ⇑(ContMDiffMap.snd : C^∞⟮I.prod J, M × N; J, N⟯) = Prod.snd from
    funext ContMDiffMap.snd_apply]
  exact Prod.snd_surjective

/-! ### Maps into and between products -/

/-- The product of two maps relates the products of multivector fields related by each of them. -/
theorem IsRelated.prodMap {E₁ H₁ M₁ E₂ H₂ N₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {J₁ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace N₁]
    [ChartedSpace H₂ N₁] [IsManifold J₁ 1 N₁] {φ : C^∞⟮I, M; I₁, M₁⟯} {ψ : C^∞⟮J, N; J₁, N₁⟯}
    {P' : MultivectorField I₁ M₁ k} {Q' : MultivectorField J₁ N₁ k} (hφ : IsRelated φ P P')
    (hψ : IsRelated ψ Q Q') : IsRelated (φ.prodMap ψ) (P.prod Q) (P'.prod Q') := by
  rw [isRelated_iff] at *
  intro z α
  rw [prod_apply, prod_apply, ContMDiffMap.coe_prodMap]
  refine congrArg₂ (· + ·) (Eq.trans (congrArg (P z.1) (funext fun i ↦ ?_)) (hφ z.1 _))
    (Eq.trans (congrArg (Q z.2) (funext fun i ↦ ?_)) (hψ z.2 _))
  · exact congrArg ((α i).comp ·) (mfderiv_prodMap_comp_prodMkLeft (x := z.1) (y := z.2)
      (ψ.contMDiff.mdifferentiableAt (by simp)))
  · exact congrArg ((α i).comp ·) (mfderiv_prodMap_comp_prodMkRight (x := z.1) (y := z.2)
      (φ.contMDiff.mdifferentiableAt (by simp)))

/-- The diagonal `M → M × M` relates `P` to `P + (-P)` only when `P = 0`. -/
theorem isRelated_diag_prod_neg_iff :
    IsRelated (ContMDiffMap.id.prodMk ContMDiffMap.id : C^∞⟮I, M; I.prod I, M × M⟯) P
      (P.prod (-P)) ↔ P = 0 := by
  rw [isRelated_iff_of_coe_eq (f := fun x ↦ (x, x)) (funext fun x ↦ ContMDiffMap.prodMk_apply ..)]
  refine ⟨fun h ↦ ?_, by rintro rfl x α; simp [prod_apply]⟩
  ext x α
  -- Evaluate on `½ αᵢ ∘ d pr₁ + ½ αᵢ ∘ d pr₂`, whose pullback along the diagonal is `αᵢ`.
  let β (i : Fin k) : TangentSpace I x →L[ℝ] ℝ := (1 / 2 : ℝ) • α i
  have h₁ := (h x _).trans (P.prod_apply_add (-P) (x, x) β β)
  rw [ContMDiffSection.coe_neg, Pi.neg_apply, _root_.neg_apply, add_neg_cancel] at h₁
  refine Eq.trans (congrArg (P x) (funext fun i ↦ ContinuousLinearMap.ext fun v ↦ ?_)) h₁
  have hfst : mfderiv (I.prod I) I Prod.fst (x, x) (mfderiv I (I.prod I) (fun x ↦ (x, x)) x v) =
      v := (mfderiv_fst_apply _ _).trans (congrArg Prod.fst (mfderiv_diag_apply x v))
  have hsnd : mfderiv (I.prod I) I Prod.snd (x, x) (mfderiv I (I.prod I) (fun x ↦ (x, x)) x v) =
      v := (mfderiv_snd_apply _ _).trans (congrArg Prod.snd (mfderiv_diag_apply x v))
  refine Eq.trans ?_ (congrArg₂ (fun a b ↦ β i a + β i b) hfst hsnd).symm
  simp only [β, _root_.smul_apply, smul_eq_mul]
  ring

end TauCeti.MultivectorField
