/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Thickening a Hamiltonian space by one-forms

Let `σ` be a two-form on a manifold `M` and `α₁, …, αₙ` one-forms on `M`. On `M × ℝⁿ`, with
coordinates `s` on `ℝⁿ`, the one-form `∑ᵢ sᵢ αᵢ` vanishes along the zero section `M × {0}`, and
the **thickening** of `σ` by `α` is the two-form

`Ω = σ + d(∑ᵢ sᵢ αᵢ)`

(`TauCeti.SmoothTwoForm.thickening`), with `σ` and `αᵢ` pulled back along the projection to `M`.
At `(x, s)` it is

`Ω((v, t), (w, u)) = σ(v, w) + ∑ᵢ (tᵢ αᵢ(w) - uᵢ αᵢ(v) + sᵢ dαᵢ(v, w))`

(`TauCeti.SmoothTwoForm.eval₂_thickening`). It is closed when `σ` is, and the zero section pulls it
back to `σ`. The construction can turn a degenerate form into one that is nondegenerate near the
zero section: this happens at `(x, 0)` when the `αᵢ` restrict to a basis of the dual of the kernel
of `σ` at `x`. When the `αᵢ` are the components of a connection form of a torus bundle and `σ` is
the pullback of a symplectic form of the base, it is the minimal coupling form.

Suppose a Lie algebra `𝔤` acts on `M` with moment map `μ` for `σ`, and that the one-forms `αᵢ` are
invariant, `L_{Z_M} αᵢ = 0`. By Cartan's formula `ι_{Z_M} dαᵢ = -d(αᵢ(Z_M))`, and the action of `𝔤`
on `M × ℝⁿ` through the first factor has the moment map

`(x, s) ↦ μ(x) - ∑ᵢ sᵢ αᵢ(Z_M)(x)`

for the thickening (`TauCeti.SmoothTwoForm.IsMomentMap.thickening`). It restricts to `μ` on the
zero section. So a Hamiltonian space with a degenerate form embeds, with its moment map, in one
whose form is nondegenerate near the image.

## Main definitions

* `TauCeti.SmoothTwoForm.fiberLinearForm`: the one-form `∑ᵢ sᵢ αᵢ` on `M × ℝⁿ`.
* `TauCeti.SmoothTwoForm.thickening`: the two-form `σ + d(∑ᵢ sᵢ αᵢ)` on `M × ℝⁿ`.
* `TauCeti.SmoothTwoForm.thickeningMomentMap`: the map `(x, s) ↦ μ(x) - ∑ᵢ sᵢ αᵢ(Z_M)(x)`.

## Main results

* `TauCeti.SmoothTwoForm.eval₂_thickening`: the value of the thickening on two tangent vectors.
* `TauCeti.SmoothTwoForm.isClosed_thickening`: the thickening of a closed form is closed.
* `TauCeti.SmoothTwoForm.mpullback_zeroSection_thickening`: the zero section pulls the thickening
  back to `σ`.
* `TauCeti.SmoothTwoForm.mpullback_prodMap_thickening`: a map `φ : M → M` extended by the identity
  of `ℝⁿ` pulls the thickening of `σ` by `α` back to that of `φ^* σ` by `φ^* α`.
* `TauCeti.SmoothTwoForm.IsMomentMap.thickening`: the moment map of the thickening by invariant
  one-forms.

## References

* M. J. Gotay, *On coisotropic imbeddings of presymplectic manifolds*, Proceedings of the
  American Mathematical Society 84 (1982), 111–114.
* V. Guillemin and S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Sections 39 and 40.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι]

namespace SmoothTwoForm

/-- The `i`-th coordinate of the second factor of `M × ℝⁿ`, as a smooth function. -/
private def fiberCoord (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (i : ι) : C^∞⟮I.prod 𝓘(ℝ, ι → ℝ), M × (ι → ℝ); ℝ⟯ :=
  ⟨fun p ↦ p.2 i, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contMDiff).comp
    contMDiff_snd⟩

omit [IsManifold I ∞ M] in
private theorem fiberCoord_apply (i : ι) (p : M × (ι → ℝ)) : fiberCoord I M i p = p.2 i :=
  (rfl)

/-- The pullback of a one-form to `M × ℝⁿ` reads the first component of a tangent vector. -/
private theorem mpullback_fst_apply_one (α : SmoothForm I M ℝ 1) (p : M × (ι → ℝ))
    (v : TangentSpace (I.prod 𝓘(ℝ, ι → ℝ)) p) :
    (SmoothForm.mpullback Prod.fst contMDiff_fst α).val p ![v] =
      α.val p.1 ![(Manifold.tangentSpaceProdEquiv p v).1] := by
  rw [SmoothForm.mpullback_apply_one, mfderiv_fst, Manifold.tangentSpaceProdEquiv_apply]
  -- `ContinuousLinearMap.fst` is the projection of the product.
  rfl

/-- The one-form `∑ᵢ sᵢ αᵢ` on `M × ℝⁿ` of a finite family of one-forms `αᵢ` on `M`, where `sᵢ`
are the coordinates of `ℝⁿ`. -/
def fiberLinearForm (α : ι → SmoothForm I M ℝ 1) :
    SmoothForm (I.prod 𝓘(ℝ, ι → ℝ)) (M × (ι → ℝ)) ℝ 1 :=
  ∑ i, SmoothForm.funSMulₗ (fiberCoord I M i) (SmoothForm.mpullback Prod.fst contMDiff_fst (α i))

/-- The one-form `∑ᵢ sᵢ αᵢ` on a tangent vector `v` at `(x, s)` is `∑ᵢ sᵢ αᵢ(v₁)`, for the
component `v₁` of `v` tangent to `M`. -/
theorem fiberLinearForm_apply (α : ι → SmoothForm I M ℝ 1) (p : M × (ι → ℝ))
    (v : TangentSpace (I.prod 𝓘(ℝ, ι → ℝ)) p) :
    (fiberLinearForm α).val p ![v] =
      ∑ i, p.2 i * (α i).val p.1 ![(Manifold.tangentSpaceProdEquiv p v).1] := by
  simp only [fiberLinearForm, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    SmoothForm.coe_funSMulₗ, sum_apply, smul_apply, smul_eq_mul, mpullback_fst_apply_one,
    fiberCoord_apply]

/-- **The thickening of a two-form by one-forms**: the two-form `σ + d(∑ᵢ sᵢ αᵢ)` on `M × ℝⁿ`, for
a two-form `σ` and a finite family of one-forms `αᵢ` on `M`, pulled back to the product, and the
coordinates `sᵢ` of `ℝⁿ`. -/
def thickening (σ : SmoothTwoForm I M) (α : ι → SmoothForm I M ℝ 1) :
    SmoothTwoForm (I.prod 𝓘(ℝ, ι → ℝ)) (M × (ι → ℝ)) :=
  SmoothForm.mpullback Prod.fst contMDiff_fst σ + mextDerivₗ _ 1 (fiberLinearForm α)

omit [IsManifold I ∞ M] in
/-- The differential of the `i`-th coordinate of the second factor of `M × ℝⁿ`. -/
private theorem mvfderiv_fiberCoord_apply (i : ι) (p : M × (ι → ℝ))
    (v : TangentSpace (I.prod 𝓘(ℝ, ι → ℝ)) p) :
    mvfderiv (I.prod 𝓘(ℝ, ι → ℝ)) (fiberCoord I M i) p v =
      NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2 i := by
  refine (mvfderiv_comp_snd_apply (I := I) (fun s : ι → ℝ ↦ s i) p v).trans
    ((mvfderiv_eq_fderiv_apply _ _ _).trans ?_)
  rw [Manifold.tangentSpaceProdEquiv_apply]
  exact DFunLike.congr_fun
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt.fderiv _

omit [IsManifold I ∞ M] in
/-- The differential of `(x, s) ↦ m(x) - ∑ᵢ sᵢ fᵢ(x)`. -/
private theorem mvfderiv_comp_fst_sub_sum_apply {m : M → ℝ} {f : ι → M → ℝ}
    (hm : ContMDiff I 𝓘(ℝ) ∞ m) (hf : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i)) (p : M × (ι → ℝ))
    (v : TangentSpace (I.prod 𝓘(ℝ, ι → ℝ)) p) :
    mvfderiv (I.prod 𝓘(ℝ, ι → ℝ)) (fun q : M × (ι → ℝ) ↦ m q.1 - ∑ i, q.2 i * f i q.1) p v =
      mvfderiv I m p.1 (Manifold.tangentSpaceProdEquiv p v).1 -
        ∑ i, (p.2 i * mvfderiv I (f i) p.1 (Manifold.tangentSpaceProdEquiv p v).1 +
          f i p.1 * NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2 i) := by
  let c (i : ι) : M × (ι → ℝ) → ℝ := fiberCoord I M i
  have hc (i : ι) : MDifferentiableAt (I.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ) (c i) p :=
    (fiberCoord I M i).contMDiff.mdifferentiableAt (by simp)
  have hfd (i : ι) : MDifferentiableAt (I.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ) (f i ∘ Prod.fst) p :=
    ((hf i).comp contMDiff_fst).mdifferentiableAt (by simp)
  have hsum : MDifferentiableAt (I.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ)
      (fun q ↦ ∑ i, (c i * (f i ∘ Prod.fst) : M × (ι → ℝ) → ℝ) q) p :=
    (contMDiff_finsetSum fun i _ ↦ (fiberCoord I M i).contMDiff.mul
      ((hf i).comp contMDiff_fst)).mdifferentiableAt (by simp)
  refine (congr($(mvfderiv_sub (g := m ∘ Prod.fst)
    ((hm.comp contMDiff_fst).mdifferentiableAt (by simp)) hsum) v)).trans ?_
  rw [mvfderiv_fun_sum fun i _ ↦ (hc i).mul (hfd i), sub_apply, sum_apply,
    mvfderiv_comp_fst_apply, Manifold.tangentSpaceProdEquiv_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mvfderiv_mul (hc i) (hfd i), add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    mvfderiv_comp_fst_apply, mvfderiv_fiberCoord_apply, Manifold.tangentSpaceProdEquiv_apply]
  -- `c i p` is `p.2 i` by definition.
  rfl

/-- **The thickening on two tangent vectors.** At `(x, s)`,
`Ω((v, t), (w, u)) = σ(v, w) + ∑ᵢ (tᵢ αᵢ(w) - uᵢ αᵢ(v) + sᵢ dαᵢ(v, w))`. -/
theorem eval₂_thickening (σ : SmoothTwoForm I M) (α : ι → SmoothForm I M ℝ 1) (p : M × (ι → ℝ))
    (v w : TangentSpace (I.prod 𝓘(ℝ, ι → ℝ)) p) :
    (σ.thickening α).eval₂ p v w =
      σ.eval₂ p.1 (Manifold.tangentSpaceProdEquiv p v).1 (Manifold.tangentSpaceProdEquiv p w).1 +
        ∑ i, (NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2 i *
            (α i).val p.1 ![(Manifold.tangentSpaceProdEquiv p w).1] -
          NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p w).2 i *
            (α i).val p.1 ![(Manifold.tangentSpaceProdEquiv p v).1] +
          p.2 i * (mextDerivₗ I 1 (α i)).eval₂ p.1 (Manifold.tangentSpaceProdEquiv p v).1
            (Manifold.tangentSpaceProdEquiv p w).1) := by
  rw [thickening, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_mpullback_fst, fiberLinearForm,
    map_sum, SmoothBundleForm.eval₂_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, SmoothForm.coe_funSMulₗ,
    mextDeriv_fun_smul_apply ((fiberCoord I M i).contMDiff.mdifferentiableAt (by simp))
      (SmoothForm.mdifferentiableAt _ p), mvfderiv_fiberCoord_apply, mvfderiv_fiberCoord_apply,
    ← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback, ← SmoothBundleForm.eval₂_apply,
    SmoothForm.eval₂_mpullback_fst, mpullback_fst_apply_one, mpullback_fst_apply_one,
    fiberCoord_apply]

/-- The thickening of a closed two-form is closed. -/
theorem isClosed_thickening {σ : SmoothTwoForm I M} (hσ : σ.IsClosed)
    (α : ι → SmoothForm I M ℝ 1) : (σ.thickening α).IsClosed :=
  (hσ.mpullback _ _).add (SmoothForm.isClosed_mextDerivₗ _)

/-- **Naturality of the thickening.** The map `φ × id` of `M × ℝⁿ` pulls the thickening of `σ` by
`α` back to the thickening of `φ^* σ` by `φ^* α`. In particular a map preserving `σ` and every `αᵢ`
preserves the thickening. -/
theorem mpullback_prodMap_thickening (σ : SmoothTwoForm I M) (α : ι → SmoothForm I M ℝ 1)
    {φ : M → M} (hφ : ContMDiff I I ∞ φ) :
    SmoothForm.mpullback (Prod.map φ id) (hφ.prodMap contMDiff_id) (σ.thickening α) =
      thickening (SmoothForm.mpullback φ hφ σ) fun i ↦ SmoothForm.mpullback φ hφ (α i) := by
  have h : SmoothForm.mpullback (Prod.map φ id) (hφ.prodMap contMDiff_id) (fiberLinearForm α) =
      fiberLinearForm fun i ↦ SmoothForm.mpullback φ hφ (α i) := by
    refine SmoothBundleForm.ext_eval₁ fun p v ↦ ?_
    rw [SmoothForm.mpullback_apply_one, fiberLinearForm_apply, fiberLinearForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SmoothForm.mpullback_apply_one]
    rw [show Prod.map φ id p = (φ p.1, p.2) from rfl, mfderiv_prodMap
      (hφ.mdifferentiableAt (by simp)) mdifferentiableAt_id, Manifold.tangentSpaceProdEquiv_apply,
      Manifold.tangentSpaceProdEquiv_apply]
    -- The first component of `dφ × id` is `dφ` of the first component.
    rfl
  rw [thickening, thickening, map_add, ← SmoothForm.mextDerivₗ_mpullback, h,
    SmoothForm.mpullback_mpullback_of_comp_eq _ contMDiff_fst contMDiff_fst hφ rfl]

/-- The zero section `x ↦ (x, 0)` pulls the thickening of `σ` back to `σ`. -/
theorem mpullback_zeroSection_thickening (σ : SmoothTwoForm I M) (α : ι → SmoothForm I M ℝ 1) :
    SmoothForm.mpullback (fun x : M ↦ (x, (0 : ι → ℝ))) (contMDiff_id.prodMk contMDiff_const)
      (σ.thickening α) = σ := by
  have h : SmoothForm.mpullback (fun x : M ↦ (x, (0 : ι → ℝ)))
      (contMDiff_id.prodMk contMDiff_const) (fiberLinearForm α) = 0 := by
    refine SmoothBundleForm.ext_eval₁ fun x v ↦ ?_
    rw [SmoothForm.mpullback_apply_one, fiberLinearForm_apply]
    simp
  rw [thickening, map_add, ← SmoothForm.mextDerivₗ_mpullback, h, map_zero, add_zero,
    SmoothForm.mpullback_mpullback]
  exact LinearMap.congr_fun SmoothForm.mpullback_id σ

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- The moment map `(x, s) ↦ (Z ↦ μ(x)(Z) - ∑ᵢ sᵢ αᵢ(Z_M)(x))` of the thickening by one-forms `αᵢ`,
for an infinitesimal action `Z ↦ Z_M` on `M` with moment map `μ`
(`TauCeti.SmoothTwoForm.IsMomentMap.thickening`). -/
def thickeningMomentMap (a : InfinitesimalAction 𝔤 I M) (μ : M → Module.Dual ℝ 𝔤)
    (α : ι → SmoothForm I M ℝ 1) (p : M × (ι → ℝ)) : Module.Dual ℝ 𝔤 :=
  μ p.1 - ∑ i, p.2 i •
    (SmoothForm.degreeOneEquiv (α i) p.1 : TangentSpace I p.1 →ₗ[ℝ] ℝ) ∘ₗ a.eval p.1

variable {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤}

/-- The components of the moment map of the thickening. -/
theorem thickeningMomentMap_apply (α : ι → SmoothForm I M ℝ 1) (p : M × (ι → ℝ)) (Z : 𝔤) :
    thickeningMomentMap a μ α p Z = μ p.1 Z - ∑ i, p.2 i * (α i).val p.1 ![a Z p.1] := by
  simp [thickeningMomentMap]

/-- The moment map of the thickening restricts to `μ` on the zero section. -/
@[simp]
theorem thickeningMomentMap_zero (α : ι → SmoothForm I M ℝ 1) (x : M) :
    thickeningMomentMap a μ α (x, 0) = μ x := by
  simp [thickeningMomentMap]

/-- **The moment map of the thickening.** Let `μ` be a moment map of an infinitesimal action
`Z ↦ Z_M` on `(M, σ)` and let `αᵢ` be invariant one-forms, `L_{Z_M} αᵢ = 0`. Then
`(x, s) ↦ μ(x) - ∑ᵢ sᵢ αᵢ(Z_M)(x)` is a moment map, for the thickening of `σ` by the `αᵢ`, of the
action of `Z` on `M × ℝⁿ` through the first factor. -/
theorem IsMomentMap.thickening [CompleteSpace E] {σ : SmoothTwoForm I M} (h : σ.IsMomentMap a μ)
    {α : ι → SmoothForm I M ℝ 1} (hα : ∀ i Z, mlieDerivForm (a Z) (α i).val = 0) :
    (σ.thickening α).IsMomentMap (a.prod (0 : InfinitesimalAction 𝔤 𝓘(ℝ, ι → ℝ) (ι → ℝ)))
      (thickeningMomentMap a μ α) := by
  have hf (i : ι) (Z : 𝔤) : ContMDiff I 𝓘(ℝ) ∞ fun x ↦ (α i).val x ![a Z x] :=
    (α i).contMDiff_apply_vectorField (a.contMDiff Z)
  refine ⟨fun Z ↦ ?_, fun Z ↦ isHamiltonianVectorField_iff.2 fun p v ↦ ?_⟩
  · simp only [thickeningMomentMap_apply]
    exact ((h.contMDiff Z).comp contMDiff_fst).sub
      (contMDiff_finsetSum fun i _ ↦
        (fiberCoord I M i).contMDiff.mul ((hf i Z).comp contMDiff_fst))
  · simp only [thickeningMomentMap_apply]
    -- Cartan's formula for the invariant one-form `αᵢ`: `ι_{Z_M} dαᵢ = -d(αᵢ(Z_M))`.
    have hd (i : ι) (w : TangentSpace I p.1) : (mextDerivₗ I 1 (α i)).eval₂ p.1 (a Z p.1) w =
        -mvfderiv I (fun x ↦ (α i).val x ![a Z x]) p.1 w := by
      have := mlieDerivForm_apply_eq_mextDeriv_add (fun _ ↦ rfl) ((α i).mdifferentiableAt p.1)
        ((a.contMDiff Z).mdifferentiable (by simp) p.1) w
      rw [hα i Z] at this
      rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
      exact eq_neg_of_add_eq_zero_left this.symm
    rw [mvfderiv_comp_fst_sub_sum_apply (h.contMDiff Z) (fun i ↦ hf i Z), eval₂_thickening,
      InfinitesimalAction.prod_apply, Manifold.tangentSpaceProdEquiv_prodVectorField,
      ← h.eval₂_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [InfinitesimalAction.zero_apply, Pi.zero_apply, map_zero, hd]
    ring

end SmoothTwoForm
end TauCeti
