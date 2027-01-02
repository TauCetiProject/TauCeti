/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
public import TauCeti.Geometry.Manifold.Multivector.Splitting.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Composing splitting charts

Let `Φ = (p, q, y)` be a splitting chart of a bivector field `π` with transverse bivector field `θ`,
and let `Ψ = (p', q', y')` be a splitting chart of `θ`, with transverse bivector field `θ'`. Then
`((p, p'(y)), (q, q'(y)), y'(y))` is a splitting chart of `π` with transverse bivector field `θ'`
(`TauCeti.MultivectorField.IsSplittingChart.transTransverse`). So the canonical pairs of `θ` can be
added to those of `π`. This is how Weinstein's splitting theorem is proved by induction.

The canonical pairs of `π` and `θ` are indexed by finite types `ι` and `κ`. Those of the composite
chart are indexed by any type `μ` with an equivalence `ι ⊕ κ ≃ μ`.

## Main definitions

* `TauCeti.canonicalPairsSumEquiv`: the linear equivalence that joins two families of canonical
  pairs of coordinates into one.
* `PartialDiffeomorph.transTransverse`: the composite chart.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Theorem 3.2.
-/

public section

noncomputable section

open Manifold Set
open scoped ContDiff

namespace TauCeti

variable {ι κ μ F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The linear equivalence `((p, q), ((p', q'), y)) ↦ (((p, p'), (q, q')), y)` that joins two
families of canonical pairs, indexed by `ι` and `κ`, into one family indexed by `μ ≃ ι ⊕ κ`. -/
def canonicalPairsSumEquiv (F' : Type*) [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (e : ι ⊕ κ ≃ μ) :
    (((ι → ℝ) × (ι → ℝ)) × ((κ → ℝ) × (κ → ℝ)) × F') ≃L[ℝ] ((μ → ℝ) × (μ → ℝ)) × F' :=
  let s : ((ι → ℝ) × (κ → ℝ)) ≃L[ℝ] (μ → ℝ) :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι κ fun _ ↦ ℝ).symm.trans
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) e)
  (ContinuousLinearEquiv.prodAssoc ℝ _ _ F').symm.trans
    (((ContinuousLinearEquiv.prodProdProdComm ℝ _ _ _ _).trans (s.prodCongr s)).prodCongr
      (.refl ℝ F'))

/-- The value of `TauCeti.canonicalPairsSumEquiv`. -/
@[simp]
theorem canonicalPairsSumEquiv_apply (e : ι ⊕ κ ≃ μ)
    (z : ((ι → ℝ) × (ι → ℝ)) × ((κ → ℝ) × (κ → ℝ)) × F') :
    canonicalPairsSumEquiv F' e z =
      ((Sum.elim z.1.1 z.2.1.1 ∘ e.symm, Sum.elim z.1.2 z.2.1.2 ∘ e.symm), z.2.2) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> funext m <;> obtain ⟨m, rfl⟩ := e.surjective m <;>
    simp only [Function.comp_apply, e.symm_apply_apply]
  · exact Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e (Sum.elim z.1.1 z.2.1.1) m
  · exact Equiv.piCongrLeft_apply_apply (fun _ ↦ ℝ) e (Sum.elim z.1.2 z.2.1.2) m

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [Fintype ι] [Fintype κ] [Fintype μ] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Chart

variable (Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞)
  (Ψ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, ((κ → ℝ) × (κ → ℝ)) × F') F (((κ → ℝ) × (κ → ℝ)) × F') ∞)
  (e : ι ⊕ κ ≃ μ)

/-- The composite of charts `Φ = (p, q, y)` of `M` and `Ψ = (p', q', y')` of the space `F` of the
coordinates `y`: the chart `((p, p'(y)), (q, q'(y)), y'(y))` of `M`, whose canonical pairs are
indexed by `μ ≃ ι ⊕ κ`. -/
def _root_.PartialDiffeomorph.transTransverse :
    PartialDiffeomorph I 𝓘(ℝ, ((μ → ℝ) × (μ → ℝ)) × F') M (((μ → ℝ) × (μ → ℝ)) × F') ∞ :=
  Φ.trans (((ContinuousLinearEquiv.refl ℝ _).toPartialDiffeomorph.prodSpace Ψ).trans
    (canonicalPairsSumEquiv F' e).toPartialDiffeomorph)

/-- The domain of the composite chart. -/
@[simp]
theorem _root_.PartialDiffeomorph.transTransverse_source :
    (Φ.transTransverse Ψ e).source = Φ.source ∩ {x | (Φ x).2 ∈ Ψ.source} := by
  ext x
  simp [PartialDiffeomorph.transTransverse]

/-- The composite chart in coordinates. -/
@[simp]
theorem _root_.PartialDiffeomorph.transTransverse_apply (x : M) :
    Φ.transTransverse Ψ e x =
      ((Sum.elim (Φ x).1.1 (Ψ (Φ x).2).1.1 ∘ e.symm, Sum.elim (Φ x).1.2 (Ψ (Φ x).2).1.2 ∘ e.symm),
        (Ψ (Φ x).2).2) := by
  simp [PartialDiffeomorph.transTransverse]

/-- The composite chart is centred where `Φ` is, if `Ψ` is centred at the origin of `F`. -/
theorem _root_.PartialDiffeomorph.transTransverse_apply_eq_zero {x : M} (hΦ : Φ x = 0)
    (hΨ : Ψ 0 = 0) : Φ.transTransverse Ψ e x = 0 := by
  simp [hΦ, hΨ]

end Chart

namespace MultivectorField.IsSplittingChart

variable [IsManifold I 1 M] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  {π : MultivectorField I M 2} {θ : MultivectorField 𝓘(ℝ, F) F 2}
  {θ' : MultivectorField 𝓘(ℝ, F') F' 2}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) M (((ι → ℝ) × (ι → ℝ)) × F) ∞}
  {Ψ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, ((κ → ℝ) × (κ → ℝ)) × F') F (((κ → ℝ) × (κ → ℝ)) × F') ∞}

omit [IsManifold I 1 M] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
/-- The differential of the composite chart, through the differentials of `Φ` and `Ψ`. -/
private theorem mvfderiv_transTransverse (e : ι ⊕ κ ≃ μ) {x : M} (hx : x ∈ Φ.source)
    (hxΨ : (Φ x).2 ∈ Ψ.source) :
    mvfderiv I (Φ.transTransverse Ψ e) x =
      ((canonicalPairsSumEquiv F' e : _ →L[ℝ] _).comp ((ContinuousLinearMap.id ℝ _).prodMap
        (fderiv ℝ Ψ (Φ x).2))).comp (mvfderiv I Φ x) := by
  have hΦ : IsLocalDiffeomorphAt I 𝓘(ℝ, ((ι → ℝ) × (ι → ℝ)) × F) ∞ Φ x :=
    isLocalDiffeomorphAt_of_eqOn hx (Set.eqOn_refl _ _)
  have hΨ : HasFDerivAt Ψ (fderiv ℝ Ψ (Φ x).2) (Φ x).2 :=
    (Ψ.mdifferentiableAt (by simp) hxΨ).differentiableAt.hasFDerivAt
  let k : ((ι → ℝ) × (ι → ℝ)) × F → ((μ → ℝ) × (μ → ℝ)) × F' :=
    fun z ↦ canonicalPairsSumEquiv F' e (z.1, Ψ z.2)
  have hk : HasFDerivAt k ((canonicalPairsSumEquiv F' e : _ →L[ℝ] _).comp
      ((ContinuousLinearMap.id ℝ _).prodMap (fderiv ℝ Ψ (Φ x).2))) (Φ x) :=
    (canonicalPairsSumEquiv F' e).hasFDerivAt.comp (Φ x)
      (HasFDerivAt.prodMap (Φ x) (hasFDerivAt_id _) hΨ)
  have hcoe : ⇑(Φ.transTransverse Ψ e) = k ∘ Φ := by
    funext z
    simp [k]
  rw [hcoe, ← hk.fderiv]
  ext1 v
  rw [hΦ.mvfderiv_comp (by simp), ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    mvfderiv_eq_fderiv_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
  -- The tangent spaces of the model space are the model space, by definition.
  rfl

/-- **Composing splitting charts.** If `Φ` is a splitting chart of `π` with transverse bivector
field `θ`, and `Ψ` is a splitting chart of `θ` with transverse bivector field `θ'`, then the
composite chart is a splitting chart of `π` with transverse bivector field `θ'`. Its canonical pairs
are those of `Φ` and those of `Ψ`. -/
theorem transTransverse (h : IsSplittingChart π Φ θ) (h' : IsSplittingChart θ Ψ θ')
    (e : ι ⊕ κ ≃ μ) : IsSplittingChart π (Φ.transTransverse Ψ e) θ' := by
  refine isSplittingChart_iff.2 fun x hx α β ↦ ?_
  rw [PartialDiffeomorph.transTransverse_source] at hx
  obtain ⟨hx, hxΨ⟩ := hx
  let C : (((ι → ℝ) × (ι → ℝ)) × ((κ → ℝ) × (κ → ℝ)) × F') →L[ℝ] ((μ → ℝ) × (μ → ℝ)) × F' :=
    canonicalPairsSumEquiv F' e
  let A := C.comp ((ContinuousLinearMap.id ℝ ((ι → ℝ) × (ι → ℝ))).prodMap (fderiv ℝ Ψ (Φ x).2))
  have hsingle (i : ι ⊕ κ) : (Pi.single i 1 : ι ⊕ κ → ℝ) ∘ e.symm = Pi.single (e i) 1 :=
    Pi.single_comp_equiv e.symm i 1
  have hinr (γ : ((μ → ℝ) × (μ → ℝ)) × F' →L[ℝ] ℝ) :
      ((γ.comp C).comp (.inr ℝ _ _)).comp (.inr ℝ _ F') = γ.comp (.inr ℝ _ F') :=
    ContinuousLinearMap.ext fun v ↦ congrArg γ (by simp [C] : C (0, (0, v)) = (0, v))
  have hA (γ : ((μ → ℝ) × (μ → ℝ)) × F' →L[ℝ] ℝ) : (γ.comp A).comp (.inr ℝ _ F) =
      ((γ.comp C).comp (.inr ℝ _ _)).comp (mvfderiv 𝓘(ℝ, F) Ψ (Φ x).2) := by
    ext v
    exact congrArg (fun w ↦ γ (C (0, w))) (mvfderiv_eq_fderiv_apply Ψ (Φ x).2 v).symm
  have hθ := (congrArg₂ (fun a b ↦ θ (Φ x).2 ![a, b]) (hA α) (hA β)).trans
    (isSplittingChart_iff.1 h' _ hxΨ ((α.comp C).comp (.inr ℝ _ _)) ((β.comp C).comp (.inr ℝ _ _)))
  have hθ' := congrArg₂ (fun a b ↦ θ' (Ψ (Φ x).2).2 ![a, b]) (hinr α) (hinr β)
  rw [mvfderiv_transTransverse e hx hxΨ, PartialDiffeomorph.transTransverse_apply, ← e.sum_comp,
    Fintype.sum_sum_type, add_assoc]
  -- The sum over `ι ⊕ κ ≃ μ` is the sum over the pairs of `Φ`, from `h`, plus the sum over the
  -- pairs of `Ψ`, which together with the term of `θ'` is the value of `θ`, from `h'`.
  refine (isSplittingChart_iff.1 h x hx (α.comp A) (β.comp A)).trans (congrArg₂ (· + ·) ?_
    (hθ.trans (congrArg₂ (· + ·) ?_ hθ')))
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [A, C, hsingle]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [C, hsingle]

end MultivectorField.IsSplittingChart

end TauCeti
