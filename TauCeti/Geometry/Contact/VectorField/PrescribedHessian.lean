/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.ConformalSymplecticNormal
public import TauCeti.Geometry.Contact.Distribution
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Contact.Flat
import TauCeti.Geometry.Contact.Levi
import TauCeti.Geometry.Contact.Reeb
import TauCeti.Geometry.Manifold.Morse.Hessian.Mul
import TauCeti.Geometry.Manifold.TubularNeighborhood.PrescribedHessian
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Sections of the contact line with prescribed Hessians along an isotropic submanifold

Let `D` be a smooth contact structure on a Hausdorff, second countable, finite-dimensional manifold
`M` without boundary, given by its hyperplanes alone, so that its contact line `TM ⧸ D` may be
nontrivial and `D` need not be the kernel of any global one-form. Let `i : Q → M` be a closed
embedding which is isotropic, `d i (T Q) ⊆ D`. A section of the contact line is represented by a
vector field `V`, through its classes `[V x] ∈ T_x M ⧸ D x`; in a local contact form `α` with
kernel `D` it is the function `α(V)`, the contact Hamiltonian of the contact vector field of `V`
(`TauCeti.contactVectorField`). Where `α(V)` vanishes together with its differential, the
linearization of that contact vector field is determined by the critical Hessian of `α(V)`
(`fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff`, in the namespace
`TauCeti.SmoothForm.IsContactForm`): it is the map `L` into `D` with
`dα(L v, w) = -Hess α(V) (v, w)` for `w ∈ D`.

This file constructs sections with prescribed such Hessians along `i(Q)`, smoothly in a parameter
`t` of a manifold `T`
(`TauCeti.IsContactDistribution.exists_contMDiff_criticalHessian_apply_eq_neg_mextDeriv`). Let
`L t q` be endomorphisms of `T_{i q} M`, jointly smooth in tangent coordinates, with values in the
Levi orthogonal of the tangent image of `i` (`TauCeti.leviOrthogonal`) and symmetric for the Levi
form on `D (i q)`: `L_D(L a, b) = L_D(L b, a)`, that is, infinitesimally symplectic on `D (i q)`.
Then there is a jointly smooth time-dependent vector field `V` vanishing along `i(Q)` such that,
for **every** one-form `α` with kernel `D` near `i q`, the function `α(V t)` has a critical point
at `i q` with

`Hess α(V t) (i q) (v, w) = -dα(L t q v, w)` for `w ∈ D (i q)`.

No contact form, coorientation or compactness is assumed. In the isotropic neighbourhood theorem of
contact geometry, such a section, with `L` the generator of the path of conformal symplectic normal
maps to be undone, is the line-valued quadratic Hamiltonian whose contact flow realizes a
prescribed normal map; over a contact line which is nontrivial along `i(Q)` it cannot be read in a
single contact form.

**Construction.** Near each point, `D` is the kernel of a one-form `β` which is a contact form
there (`TauCeti.IsContactDistribution.exists_smoothForm_ker_eq_isContactFormAt`), with Reeb vector
field `R_β`. In the trivialization of the contact line by `β` the prescribed Hessian is
`(v, w) ↦ -dβ(L v, w)` on `T M × D`; it is extended to a symmetric form on `T M × T M` by
`(v, w) ↦ dβ(v, L w) - β(v) dβ(L R_β, w)`, using the Levi symmetry of `L`, and it vanishes on the
tangent vectors of `Q` because `L` takes values in the Levi orthogonal. Cut off by a bump function,
these forms are the critical Hessians of a jointly smooth `G : T → M → ℝ` vanishing to first order
along `i` (`TauCeti.SmoothEmbedding.exists_contMDiff_uncurry_criticalHessian_eq`). The vector
fields `G t • R_β` represent the local sections, and they are glued by a smooth partition of unity
`ρ`: `V t = ∑ₖ ρₖ Gₖ t • R_{βₖ}`. In any local defining form `α`, near `i q` this reads
`α(V t) = ∑ₖ ρₖ α(R_{βₖ}) Gₖ t`, a finite sum of products with second-order zeros, whose critical
Hessian at `i q` is `∑ₖ ρₖ(i q) α(R_{βₖ}) Hess Gₖ t`
(`TauCeti.criticalHessian_sum_mul_of_eq_zero`): the partition functions enter only through their
values. On `T M × D` each term is `ρₖ(i q) α(R_{βₖ}) (-dβₖ(L v, w)) = -ρₖ(i q) dα(L v, w)`, since
`α = α(R_{βₖ}) βₖ` on the contact line, and the weights `ρₖ(i q)` sum to one.

## Main results

* `TauCeti.IsContactDistribution.exists_contMDiff_criticalHessian_apply_eq_neg_mextDeriv`: a
  jointly smooth time-dependent section of the contact line, vanishing along a closed isotropic
  submanifold, with prescribed Hessians there in every local contact form.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Sections 2.3 (contact Hamiltonians) and 2.5 (the isotropic neighbourhood theorem).
* A. Weinstein, *Neighborhood classification of isotropic embeddings*, Journal of Differential
  Geometry 16 (1981), 125–128.
-/

public section

noncomputable section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Q] [ChartedSpace H' Q]
  {F HT T : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ F HT}
  {D : Π x : M, Submodule ℝ (TangentSpace I x)}

/-! ### The symmetric extension of `-dα(L ·, ·)` -/

section Algebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (Ω : X →L[ℝ] X →L[ℝ] ℝ)
  (θ : X →L[ℝ] ℝ) (R : X) (A : X →L[ℝ] X)

/-- The bilinear form `(v, w) ↦ Ω(v, A w) - θ(v) Ω(A R, w)`. For the exterior derivative `Ω` of a
contact form `θ` with Reeb vector `R`, and an endomorphism `A` that is symmetric for `Ω` on
`ker θ`, it is the symmetric extension of `(v, w) ↦ -Ω(A v, w)` from `X × ker θ` to `X × X`. -/
private def symmetricExtension : X →L[ℝ] X →L[ℝ] ℝ :=
  (A.precomp ℝ).comp Ω - θ.smulRight (Ω (A R))

private theorem symmetricExtension_apply (v w : X) :
    symmetricExtension Ω θ R A v w = Ω v (A w) - θ v * Ω (A R) w := by
  simp [symmetricExtension, ContinuousLinearMap.precomp]
  -- `precomp` is the composition `Ψ ↦ Ψ ∘ A`, applied here to `Ω v`.
  rfl

variable {Ω θ R A}
  (hΩ : ∀ a b, Ω a b = -Ω b a) (hR : θ R = 1) (hΩR : ∀ a, Ω a R = 0)
  (hsymm : ∀ a b, θ a = 0 → θ b = 0 → Ω (A a) b = Ω (A b) a)
include hΩ hR hΩR hsymm

/-- The extension is symmetric. -/
private theorem symmetricExtension_apply_symm (v w : X) :
    symmetricExtension Ω θ R A v w = symmetricExtension Ω θ R A w v := by
  have h := hsymm (v - θ v • R) (w - θ w • R) (by simp [hR]) (by simp [hR])
  simp [hΩR] at h
  rw [symmetricExtension_apply, symmetricExtension_apply, hΩ v, hΩ w]
  linear_combination h

/-- On `X × ker θ` the extension is `(v, w) ↦ -Ω(A v, w)`. -/
private theorem symmetricExtension_apply_of_eq_zero (v : X) {w : X} (hw : θ w = 0) :
    symmetricExtension Ω θ R A v w = -Ω (A v) w := by
  have h := hsymm (v - θ v • R) w (by simp [hR]) hw
  simp [hΩR] at h
  rw [symmetricExtension_apply, hΩ v]
  linear_combination h

end Algebra

/-! ### The local Hessians along the submanifold -/

section LocalHessian

variable (i : SmoothEmbedding J I ∞ Q M)
  (L : T → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q))

omit [FiniteDimensional ℝ E] in
/-- The exterior derivative of a one-form, as the bilinear form `dα(v, w)`. -/
private theorem flat_mextDerivₗ_apply (α : SmoothForm I M ℝ 1) (x : M) (v w : TangentSpace I x) :
    SmoothTwoForm.flat (mextDerivₗ I 1 α) x v w = mextDeriv α.val x ![v, w] := by
  simp [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]

/-- The Hessian prescribed in the trivialization of the contact line by a local contact form `α`:
the symmetric extension of `(v, w) ↦ -dα(L t q v, w)` along the Reeb vector of `α`. -/
private def localHessian (α : SmoothForm I M ℝ 1) (t : T) (q : Q) :
    TangentSpace I (i q) →L[ℝ] TangentSpace I (i q) →L[ℝ] ℝ :=
  -- The tangent space `T_{i q} M` is the model space `E`, where the algebra is stated.
  symmetricExtension (X := E) (SmoothTwoForm.flat (mextDerivₗ I 1 α) (i q))
    (SmoothForm.degreeOneEquiv α (i q)) (α.reebVectorField (i q)) (L t q)

variable {i L}

variable (hD : IsContactDistribution I ∞ D) (hiD : IsHorizontalMap J D i)
  (hLD : ∀ t q v, L t q v ∈ leviOrthogonal J D i q)
  (hLsymm : ∀ t q (a b : D (i q)),
    distributionLeviForm D (i q) ⟨L t q a, leviOrthogonal_le (hLD t q a)⟩ b =
      distributionLeviForm D (i q) ⟨L t q b, leviOrthogonal_le (hLD t q b)⟩ a)
include hD hiD hLsymm

/-- **The local Hessian is the prescribed one.** At a point `i q` where `α` is a contact form with
kernel `D` nearby, the local Hessian is symmetric, it is `(v, w) ↦ -dα(L t q v, w)` on
`T_{i q} M × D (i q)`, and it vanishes on the tangent vectors of `Q`. -/
private theorem localHessian_spec {α : SmoothForm I M ℝ 1} {q : Q}
    (hc : IsContactFormAt α.val (i q)) (hα : ∀ᶠ z in 𝓝 (i q), RoughForm.ker α.val z = D z)
    (t : T) :
    (∀ v w, localHessian i L α t q v w = localHessian i L α t q w v) ∧
      (∀ v, ∀ w ∈ D (i q), localHessian i L α t q v w = -mextDeriv α.val (i q) ![L t q v, w]) ∧
      ∀ u w, localHessian i L α t q (mfderiv J I i q u) w = 0 := by
  have hD₁ := hD.isContMDiffDistribution.of_le (m := 1) (by simp)
  have hθ (v : TangentSpace I (i q)) :
      SmoothForm.degreeOneEquiv α (i q) v = α.val (i q) ![v] :=
    SmoothForm.degreeOneEquiv_apply_apply_vec α (i q) v
  have hker (v : TangentSpace I (i q)) : v ∈ D (i q) ↔ α.val (i q) ![v] = 0 := by
    rw [← hα.self_of_nhds, RoughForm.mem_ker]
  have hΩ := SmoothTwoForm.flat_apply_swap (mextDerivₗ I 1 α) (i q)
  have hR : SmoothForm.degreeOneEquiv α (i q) (α.reebVectorField (i q)) = 1 := by
    rw [hθ]
    exact SmoothForm.apply_reebVectorField_of_isContactFormAt hc
  have hΩR (a : TangentSpace I (i q)) :
      SmoothTwoForm.flat (mextDerivₗ I 1 α) (i q) a (α.reebVectorField (i q)) = 0 := by
    rw [flat_mextDerivₗ_apply]
    exact SmoothForm.mextDeriv_reebVectorField_right_of_isContactFormAt hc a
  have hsymm (a b : TangentSpace I (i q)) (ha : SmoothForm.degreeOneEquiv α (i q) a = 0)
      (hb : SmoothForm.degreeOneEquiv α (i q) b = 0) :
      SmoothTwoForm.flat (mextDerivₗ I 1 α) (i q) (L t q a) b =
        SmoothTwoForm.flat (mextDerivₗ I 1 α) (i q) (L t q b) a := by
    rw [flat_mextDerivₗ_apply, flat_mextDerivₗ_apply]
    -- Read the Levi symmetry of `L` through `α`, comparing `D` with itself along the identity.
    have h := (distributionLeviForm_eq_iff_mextDeriv_eq hD₁ hD₁ hα hα
      (C := ContinuousLinearMap.id ℝ _) (c := LinearMap.id) (fun _ ↦ rfl) (k := 1)
      (fun v ↦ (one_mul _).symm) _ _ _ _).1
      (hLsymm t q ⟨a, (hker a).2 ((hθ a).symm.trans ha)⟩ ⟨b, (hker b).2 ((hθ b).symm.trans hb)⟩)
    rwa [one_mul] at h
  have hsym (v w : TangentSpace I (i q)) :
      localHessian i L α t q v w = localHessian i L α t q w v :=
    symmetricExtension_apply_symm (X := E) hΩ hR hΩR hsymm v w
  have hD' (v : TangentSpace I (i q)) (w : TangentSpace I (i q)) (hw : w ∈ D (i q)) :
      localHessian i L α t q v w = -mextDeriv α.val (i q) ![L t q v, w] := by
    rw [← flat_mextDerivₗ_apply]
    exact symmetricExtension_apply_of_eq_zero (X := E) hΩ hR hΩR hsymm v
      ((hθ w).trans ((hker w).1 hw))
  refine ⟨hsym, hD', fun u w ↦ ?_⟩
  rw [hsym, hD' w _ (hiD.mfderiv_mem q u), ← flat_mextDerivₗ_apply, hΩ, flat_mextDerivₗ_apply,
    ((mem_leviOrthogonal_iff_of_ker_eq hD₁ hiD hα).1 (hLD t q w)).2 u, neg_zero, neg_zero]

/-- **The local Hessians read in another local defining form.** If `β` is a contact form at `i q`
and both `α` and `β` have kernel `D` near `i q`, then on `T_{i q} M × D (i q)` the local Hessian of
`β`, weighted by `α(R_β)`, is `-dα(L t q v, w)`. -/
private theorem apply_reebVectorField_mul_localHessian {α β : SmoothForm I M ℝ 1} {q : Q}
    (hβc : IsContactFormAt β.val (i q)) (hβ : ∀ᶠ z in 𝓝 (i q), RoughForm.ker β.val z = D z)
    (hα : ∀ᶠ z in 𝓝 (i q), RoughForm.ker α.val z = D z) (t : T) (v : TangentSpace I (i q))
    {w : TangentSpace I (i q)} (hw : w ∈ D (i q)) :
    α.val (i q) ![β.reebVectorField (i q)] * localHessian i L β t q v w =
      -mextDeriv α.val (i q) ![L t q v, w] := by
  -- `α = α(R_β) β` at `i q`, since both vanish on `D (i q)`.
  have hαβ (u : TangentSpace I (i q)) :
      α.val (i q) ![u] = α.val (i q) ![β.reebVectorField (i q)] * β.val (i q) ![u] := by
    have h := SmoothForm.apply_eq_apply_reebVectorField_mul_of_isContactFormAt hβc
      (φ := SmoothForm.degreeOneEquiv α (i q)) (fun u hu ↦ by
        rw [SmoothForm.degreeOneEquiv_apply_apply_vec, ← RoughForm.mem_ker, hα.self_of_nhds,
          ← hβ.self_of_nhds, RoughForm.mem_ker]
        exact hu) u
    simpa only [SmoothForm.degreeOneEquiv_apply_apply_vec] using h
  -- So `dα = α(R_β) dβ` on `D (i q)`, both being the Levi form read through the forms.
  have hD₁ := hD.isContMDiffDistribution.of_le (m := 1) (by simp)
  have hdα := (distributionLeviForm_eq_iff_mextDeriv_eq hD₁ hD₁ hβ hα
    (C := ContinuousLinearMap.id ℝ _) (c := LinearMap.id) (fun _ ↦ rfl) hαβ
    ⟨L t q v, leviOrthogonal_le (hLD t q v)⟩ ⟨w, hw⟩ _ _).1 rfl
  rw [(localHessian_spec hD hiD hLD hLsymm hβc hβ t).2.1 v w hw]
  simp only at hdα
  rw [hdα]
  ring

/-- **Gluing local Hessians.** Let `ρ k` and `G k` be `C²` functions near `i q`, for `k` in a
finite set `s`, with `∑ₖ ρₖ(i q) = 1`, where each `G k` vanishes to first order at `i q` with
critical Hessian the local Hessian of a contact form `β k` with kernel `D` near `i q`. Then for
every one-form `α` with kernel `D` near `i q`, the function `∑ₖ ρₖ α(R_{βₖ}) Gₖ` has a critical
point at `i q`, with critical Hessian `-dα(L t q v, w)` on `T_{i q} M × D (i q)`. -/
private theorem criticalHessian_sum_apply [I.Boundaryless] {ι : Type*} (s : Finset ι)
    {β : ι → SmoothForm I M ℝ 1} {ρ G : ι → M → ℝ} {α : SmoothForm I M ℝ 1} {q : Q} {t : T}
    (hβ : ∀ k ∈ s, ∀ᶠ z in 𝓝 (i q), RoughForm.ker (β k).val z = D z ∧
      IsContactFormAt (β k).val z)
    (hρ : ∀ k ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (ρ k) (i q)) (hρ₁ : ∑ k ∈ s, ρ k (i q) = 1)
    (hG : ∀ k ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (G k) (i q)) (hG₀ : ∀ k ∈ s, G k (i q) = 0)
    (hdG : ∀ k ∈ s, mvfderiv I (G k) (i q) = 0)
    (hHG : ∀ k ∈ s, criticalHessian I (G k) (i q) = localHessian i L (β k) t q)
    (hα : ∀ᶠ z in 𝓝 (i q), RoughForm.ker α.val z = D z) :
    mvfderiv I (fun y ↦ ∑ k ∈ s, ρ k y * α.val y ![(β k).reebVectorField y] * G k y) (i q) = 0 ∧
      ∀ v, ∀ w ∈ D (i q),
        criticalHessian I (fun y ↦ ∑ k ∈ s, ρ k y * α.val y ![(β k).reebVectorField y] * G k y)
          (i q) v w = -mextDeriv α.val (i q) ![L t q v, w] := by
  -- The weights `ρₖ α(R_{βₖ})` are `C²` at `i q`, where the Reeb vector fields are smooth.
  have hφ (k : ι) (hk : k ∈ s) :
      ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ρ k y * α.val y ![(β k).reebVectorField y]) (i q) := by
    have hR := SmoothForm.contMDiffAt_sectionAlong_reebVectorField (b := id) (α := fun _ ↦ β k)
      ((hβ k hk).mono fun _ h ↦ h.2) (β k).contMDiff.contMDiffAt
      (SmoothForm.contMDiff_mextDeriv (β k)).contMDiffAt
    have h := ContMDiffAt.clm_bundle_apply_scalar
      (SmoothForm.contMDiff_degreeOneEquiv_comp α contMDiff_id (i q)) hR
    refine (hρ k hk).mul ((h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).of_le
      (by simp))
    exact (SmoothForm.degreeOneEquiv_apply_apply_vec α y _).symm
  refine ⟨mvfderiv_sum_mul_of_eq_zero s hφ hG hG₀ hdG, fun v w hw ↦ ?_⟩
  rw [criticalHessian_sum_mul_of_eq_zero s hφ hG hG₀ hdG, sum_apply, sum_apply]
  have hterm (k : ι) (hk : k ∈ s) :
      ((ρ k (i q) * α.val (i q) ![(β k).reebVectorField (i q)]) •
        criticalHessian I (G k) (i q)) v w = ρ k (i q) * -mextDeriv α.val (i q) ![L t q v, w] := by
    rw [smul_apply, smul_apply, hHG k hk, smul_eq_mul, mul_assoc,
      apply_reebVectorField_mul_localHessian hD hiD hLD hLsymm (hβ k hk).self_of_nhds.2
        ((hβ k hk).mono fun _ h ↦ h.1) hα t v hw]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hρ₁, one_mul]

end LocalHessian

/-! ### Smoothness in tangent coordinates -/

section Coordinates

variable {i : SmoothEmbedding J I ∞ Q M}
  {L : T → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q)}

omit [FiniteDimensional ℝ E] in
/-- In the tangent coordinates at `x₀`, a one-form at `x` is read through the inverse
trivialization. -/
private theorem inCoordinates_degreeOneEquiv_apply (α : SmoothForm I M ℝ 1) {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (a : E) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) ℝ (Trivial M ℝ) x₀ x x₀ x
        (SmoothForm.degreeOneEquiv α x) a =
      (SmoothForm.degreeOneEquiv α x : E →L[ℝ] ℝ)
        ((trivializationAt E (TangentSpace I) x₀).symm x a) := by
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_apply]
  rw [Trivialization.symmL_apply _ hx]

omit [FiniteDimensional ℝ E] in
/-- In the tangent coordinates at `x₀`, the flat map of a two-form at `x` is read through the
inverse trivialization. -/
private theorem inCoordinates_flat_apply (σ : SmoothTwoForm I M) {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (a b : E) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace I y →L[ℝ] Trivial M ℝ y) x₀ x x₀ x (σ.flat x) a b =
      (σ.flat x : E →L[ℝ] E →L[ℝ] ℝ) ((trivializationAt E (TangentSpace I) x₀).symm x a)
        ((trivializationAt E (TangentSpace I) x₀).symm x b) := by
  rw [inCoordinates_apply_eq₂ (E₃ := Trivial M ℝ) (ϕ := σ.flat x) hx hx (mem_univ _)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]

omit [FiniteDimensional ℝ E] in
/-- **The symmetric extension in tangent coordinates.** In the tangent coordinates at `x₀`, the
symmetric extension of `-dα(A ·, ·)` at `x` is the symmetric extension built from the coordinate
expressions of `dα`, `α`, the Reeb vector of `α` and `A`. -/
private theorem symmetricExtension_inCoordinates (α : SmoothForm I M ℝ 1) {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x) (a b : E) :
    symmetricExtension (X := E) (SmoothTwoForm.flat (mextDerivₗ I 1 α) x)
        (SmoothForm.degreeOneEquiv α x) (α.reebVectorField x) A
        ((trivializationAt E (TangentSpace I) x₀).symm x a)
        ((trivializationAt E (TangentSpace I) x₀).symm x b) =
      symmetricExtension (X := E)
        (ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
          (fun y : M ↦ TangentSpace I y →L[ℝ] Trivial M ℝ y) x₀ x x₀ x
          (SmoothTwoForm.flat (mextDerivₗ I 1 α) x))
        (ContinuousLinearMap.inCoordinates E (TangentSpace I) ℝ (Trivial M ℝ) x₀ x x₀ x
          (SmoothForm.degreeOneEquiv α x))
        (trivializationAt E (TangentSpace I) x₀ ⟨x, α.reebVectorField x⟩).2
        (ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x₀ x x₀ x A)
        a b := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hA (y : E) : (A : E →L[ℝ] E) (e.symm x y) =
      e.symm x (ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x₀ x x₀ x
        A y) := by
    rw [← e.symmL_apply (R := ℝ) hx, ← e.symmL_apply (R := ℝ) hx]
    exact (e.symmL_continuousLinearMapAt hx _).symm
  have hR : α.reebVectorField x = e.symm x (e ⟨x, α.reebVectorField x⟩).2 :=
    (e.symm_apply_apply_mk hx _).symm
  -- `symmetricExtension` reads the tangent fibre at `x` as the model space `E`, so the identities
  -- below are stated for the maps of fibres read on `E`; the final `congrArg₂` matches them with
  -- the expanded extensions up to this reading.
  refine (symmetricExtension_apply (X := E) _ _ _ _ _ _).trans
    (Eq.trans ?_ (symmetricExtension_apply (X := E) _ _ _ _ _ _).symm)
  have hAR := hA (e ⟨x, α.reebVectorField x⟩).2
  rw [← hR] at hAR
  set Ωc := ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace I y →L[ℝ] Trivial M ℝ y) x₀ x x₀ x
    (SmoothTwoForm.flat (mextDerivₗ I 1 α) x)
  set Ac := ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x₀ x x₀ x A
  have h₁ : (SmoothTwoForm.flat (mextDerivₗ I 1 α) x : E →L[ℝ] E →L[ℝ] ℝ) (e.symm x a)
      ((A : E →L[ℝ] E) (e.symm x b)) = Ωc a (Ac b) := by
    rw [hA, inCoordinates_flat_apply _ hx]
  have h₃ : (SmoothTwoForm.flat (mextDerivₗ I 1 α) x : E →L[ℝ] E →L[ℝ] ℝ)
      ((A : E →L[ℝ] E) (α.reebVectorField x)) (e.symm x b) =
        Ωc (Ac (e ⟨x, α.reebVectorField x⟩).2) b := by
    rw [hAR, inCoordinates_flat_apply _ hx]
  exact congrArg₂ (fun u v ↦ u - v) h₁
    (congrArg₂ (· * ·) (inCoordinates_degreeOneEquiv_apply α hx a).symm h₃)

variable [TopologicalSpace T] [ChartedSpace HT T]

/-- **The cut-off local Hessians are smooth in tangent coordinates.** Let `α` be a contact form at
every point of an open set `W`, and let `c` be a smooth function with `tsupport c ⊆ W`. If the
endomorphisms `L t q` are jointly smooth in tangent coordinates, so are the bilinear forms
`c (i q) • localHessian i L α t q`, in the form required by
`TauCeti.SmoothEmbedding.exists_contMDiff_uncurry_criticalHessian_eq`. -/
private theorem exists_contMDiffAt_smul_localHessian {α : SmoothForm I M ℝ 1} {W : Set M}
    (hW : IsOpen W) (hc : ∀ y ∈ W, IsContactFormAt α.val y) {c : M → ℝ}
    (hcs : ContMDiff I 𝓘(ℝ) ∞ c) (hcW : tsupport c ⊆ W)
    (hL : ∀ p₀ : T × Q, ContMDiffAt (IT.prod J) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I (fun p : T × Q ↦ i p.2) (fun p ↦ i p.2)
        (fun p ↦ L p.1 p.2) p₀) p₀) (p₀ : T × Q) :
    ∃ R : T × Q → E →L[ℝ] E →L[ℝ] ℝ,
      ContMDiffAt (IT.prod J) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ R p₀ ∧
        ∀ᶠ p in 𝓝 p₀, ∀ a b,
          (c (i p.2) • localHessian i L α p.1 p.2)
            ((trivializationAt E (TangentSpace I) (i p₀.2)).symm (i p.2) a)
            ((trivializationAt E (TangentSpace I) (i p₀.2)).symm (i p.2) b) = R p a b := by
  have hb : ContMDiffAt (IT.prod J) I ∞ (fun p : T × Q ↦ i p.2) p₀ :=
    i.contMDiff.contMDiffAt.comp p₀ contMDiffAt_snd
  by_cases hW₀ : i p₀.2 ∈ W
  swap
  · -- Away from `tsupport c` the forms vanish.
    refine ⟨0, contMDiffAt_const, ?_⟩
    filter_upwards [hb.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport c).isOpen_compl.mem_nhds fun h ↦ hW₀ (hcW h))] with p hp a b
    simp [image_eq_zero_of_notMem_tsupport hp]
  set e := trivializationAt E (TangentSpace I) (i p₀.2)
  -- The flat map of `dα`, the form `α`, and the Reeb vector, read in the coordinates at `i p₀.2`.
  have hΩ := ((contMDiffAt_hom_bundle _).1
    (SmoothTwoForm.contMDiffAt_sectionAlong_flat (b := fun p : T × Q ↦ i p.2)
      (σ := fun _ ↦ mextDerivₗ I 1 α)
      (((mextDerivₗ I 1 α).contMDiff.contMDiffAt).comp p₀ hb))).2
  have hθ := ((contMDiffAt_hom_bundle _).1
    ((SmoothForm.contMDiff_degreeOneEquiv_comp α (b := fun p : T × Q ↦ i p.2)
      (i.contMDiff.comp (contMDiff_snd (I := IT) (J := J)))) p₀)).2
  have hR := (Bundle.contMDiffAt_totalSpace_iff.1
    (SmoothForm.contMDiffAt_sectionAlong_reebVectorField (b := fun p : T × Q ↦ i p.2)
      (α := fun _ ↦ α) (Filter.mem_of_superset (hb.continuousAt.preimage_mem_nhds
        (hW.mem_nhds hW₀)) fun p hp ↦ hc _ hp) ((α.contMDiff.contMDiffAt).comp p₀ hb)
      (((SmoothForm.contMDiff_mextDeriv α).contMDiffAt).comp p₀ hb))).2
  refine ⟨fun p ↦ c (i p.2) • symmetricExtension (X := E)
      (ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x →L[ℝ] Trivial M ℝ x) (i p₀.2) (i p.2) (i p₀.2) (i p.2)
        (SmoothTwoForm.flat (mextDerivₗ I 1 α) (i p.2)))
      (ContinuousLinearMap.inCoordinates E (TangentSpace I) ℝ (Trivial M ℝ) (i p₀.2) (i p.2)
        (i p₀.2) (i p.2) (SmoothForm.degreeOneEquiv α (i p.2)))
      (e ⟨i p.2, α.reebVectorField (i p.2)⟩).2
      (inTangentCoordinates I I (fun p : T × Q ↦ i p.2) (fun p ↦ i p.2) (fun p ↦ L p.1 p.2) p₀ p),
    (hcs.contMDiffAt.comp p₀ hb).smul (((hL p₀).clm_precomp.clm_comp hΩ).sub
      (isBoundedBilinearMap_smulRight.contDiff.comp_contMDiffAt
        (hθ.prodMk_space (hΩ.clm_apply ((hL p₀).clm_apply hR))))), ?_⟩
  filter_upwards [hb.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) (i p₀.2)))] with p
    (hp : i p.2 ∈ e.baseSet) a b
  -- In coordinates, `L` is `e ∘ L ∘ e⁻¹`, the flat map is `dα (e⁻¹ ·, e⁻¹ ·)`, the form is
  -- `α ∘ e⁻¹`, and the Reeb vector is `e⁻¹` of its coordinates.
  rw [smul_apply, smul_apply, smul_apply, smul_apply]
  -- `localHessian` is the symmetric extension at `i p.2`, read in coordinates by the lemma.
  exact congrArg (c (i p.2) • ·) (symmetricExtension_inCoordinates α hp (L p.1 p.2) a b)

end Coordinates

/-! ### Local Hamiltonians and their gluing -/

section Glue

variable [TopologicalSpace T] [ChartedSpace HT T] [I.Boundaryless] [T2Space M]
  [SecondCountableTopology M] [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q]
  {i : SmoothEmbedding J I ∞ Q M}
  {L : T → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q)}
  (hD : IsContactDistribution I ∞ D) (hiD : IsHorizontalMap J D i)
  (hLD : ∀ t q v, L t q v ∈ leviOrthogonal J D i q)
  (hLsymm : ∀ t q (a b : D (i q)),
    distributionLeviForm D (i q) ⟨L t q a, leviOrthogonal_le (hLD t q a)⟩ b =
      distributionLeviForm D (i q) ⟨L t q b, leviOrthogonal_le (hLD t q b)⟩ a)
  (hi : IsClosed (range i))
  (hL : ∀ p₀ : T × Q, ContMDiffAt (IT.prod J) 𝓘(ℝ, E →L[ℝ] E) ∞
    (inTangentCoordinates I I (fun p : T × Q ↦ i p.2) (fun p ↦ i p.2) (fun p ↦ L p.1 p.2) p₀) p₀)
include hD hiD hLsymm hi hL

/-- **A local Hamiltonian near a point.** Near every point `x₀` there are an open set `W`, on which
a one-form `α` is a contact form with kernel `D`, an open set `x₀ ∈ O ⊆ W`, and a jointly smooth
`G : T → M → ℝ` vanishing to first order along `i` whose critical Hessian at the points of `i(Q)`
in `O` is the local Hessian of `α`. -/
private theorem exists_local (x₀ : M) :
    ∃ (W O : Set M) (α : SmoothForm I M ℝ 1) (G : T → M → ℝ), IsOpen W ∧ IsOpen O ∧ x₀ ∈ O ∧
      O ⊆ W ∧ (∀ y ∈ W, RoughForm.ker α.val y = D y ∧ IsContactFormAt α.val y) ∧
      ContMDiff (IT.prod I) 𝓘(ℝ) ∞ (uncurry G) ∧
      ∀ t q, G t (i q) = 0 ∧ mvfderiv I (G t) (i q) = 0 ∧
        (i q ∈ O → criticalHessian I (G t) (i q) = localHessian i L α t q) := by
  obtain ⟨W, hW, hx₀W, α, hα⟩ := hD.exists_smoothForm_ker_eq_isContactFormAt x₀
  -- A bump function `b` supported in `W`, equal to `1` on the open set `O ∋ x₀`.
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1
    (hW.mem_nhds hx₀W)
  set O := {y | ∀ᶠ z in 𝓝 y, b z = 1}
  have hOW : O ⊆ W := fun y hy ↦ hb (subset_tsupport _ (by
    rw [mem_support, hy.self_of_nhds]
    exact one_ne_zero))
  -- Where `b ≠ 0`, `α` is a contact form with kernel `D` near the point.
  have hspec (t : T) (q : Q) (hq : b (i q) ≠ 0) :=
    localHessian_spec hD hiD hLD hLsymm (hα _ (hb (subset_tsupport _ hq))).2
      (Filter.eventually_of_mem (hW.mem_nhds (hb (subset_tsupport _ hq))) fun z hz ↦ (hα z hz).1) t
  obtain ⟨G, hG, hGi⟩ := i.exists_contMDiff_uncurry_criticalHessian_eq (IT := IT) hi
    (fun t q ↦ b (i q) • localHessian i L α t q)
    (fun t₀ q₀ ↦ exists_contMDiffAt_smul_localHessian hW (fun y hy ↦ (hα y hy).2) b.contMDiff hb
      hL (t₀, q₀))
    (fun t q v w ↦ by
      by_cases hq : b (i q) = 0
      · simp [hq]
      · rw [smul_apply, smul_apply, smul_apply, smul_apply, (hspec t q hq).1 v w])
    (fun t q u w ↦ by
      by_cases hq : b (i q) = 0
      · simp [hq]
      · rw [smul_apply, smul_apply, (hspec t q hq).2.2 u w, smul_zero])
  refine ⟨W, O, α, G, hW, isOpen_setOfPred_eventually_nhds, b.eventuallyEq_one, hOW,
    hα, hG, fun t q ↦ ⟨(hGi t q).1, (hGi t q).2.1, fun hq ↦ ?_⟩⟩
  rw [(hGi t q).2.2, hq.self_of_nhds, one_smul]

end Glue

/-! ### Sections of the contact line with prescribed Hessians -/

variable [TopologicalSpace T] [ChartedSpace HT T] [I.Boundaryless] [T2Space M]
  [SecondCountableTopology M] [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ Q]

/-- **Sections of the contact line with prescribed Hessians along an isotropic submanifold.** Let
`D` be a smooth contact structure on a Hausdorff, second countable, finite-dimensional manifold
without boundary, and `i : Q → M` an isotropic embedding with closed image of a
finite-dimensional boundaryless manifold. Let `L t q` be endomorphisms of `T_{i q} M`, depending on
a parameter `t` in a manifold `T`, jointly smooth in tangent coordinates, with values in the Levi
orthogonal of the tangent image of `i` and symmetric for the Levi form on `D (i q)`. Then there is
a jointly smooth time-dependent vector field `V` vanishing along `i(Q)` such that for every one-form
`α` with kernel `D` near `i q`, the function `α(V t)` has a critical point at `i q` whose critical
Hessian is `(v, w) ↦ -dα(L t q v, w)` on `T_{i q} M × D (i q)`. No contact form, coorientation or
compactness is needed: the contact line may be nontrivial along `i(Q)`. -/
theorem IsContactDistribution.exists_contMDiff_criticalHessian_apply_eq_neg_mextDeriv
    (hD : IsContactDistribution I ∞ D) (i : SmoothEmbedding J I ∞ Q M) (hi : IsClosed (range i))
    (hiD : IsHorizontalMap J D i)
    (L : T → (q : Q) → TangentSpace I (i q) →L[ℝ] TangentSpace I (i q))
    (hL : ∀ p₀ : T × Q, ContMDiffAt (IT.prod J) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates I I (fun p : T × Q ↦ i p.2) (fun p ↦ i p.2) (fun p ↦ L p.1 p.2) p₀) p₀)
    (hLD : ∀ t q v, L t q v ∈ leviOrthogonal J D i q)
    (hLsymm : ∀ t q (a b : D (i q)),
      distributionLeviForm D (i q) ⟨L t q a, leviOrthogonal_le (hLD t q a)⟩ b =
        distributionLeviForm D (i q) ⟨L t q b, leviOrthogonal_le (hLD t q b)⟩ a) :
    ∃ V : T → Π x : M, TangentSpace I x,
      ContMDiff (IT.prod I) I.tangent ∞ (fun p : T × M ↦ (⟨p.2, V p.1 p.2⟩ : TangentBundle I M)) ∧
      (∀ t q, V t (i q) = 0) ∧
      ∀ t q (α : SmoothForm I M ℝ 1), (∀ᶠ z in 𝓝 (i q), RoughForm.ker α.val z = D z) →
        mvfderiv I (fun y ↦ α.val y ![V t y]) (i q) = 0 ∧
        ∀ v, ∀ w ∈ D (i q), criticalHessian I (fun y ↦ α.val y ![V t y]) (i q) v w =
          -mextDeriv α.val (i q) ![L t q v, w] := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  choose W O β G hW hO hxO hOW hβ hG hGi using exists_local hD hiD hLD hLsymm hi hL
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ O hO
    fun x _ ↦ mem_iUnion.2 ⟨x, hxO x⟩
  -- Near each point the Reeb vector fields of the relevant local forms are smooth.
  have hR (k y₀ : M) (hk : y₀ ∈ tsupport (ρ k)) :
      ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, (β k).reebVectorField y⟩ : TangentBundle I M)) y₀ :=
    SmoothForm.contMDiffAt_sectionAlong_reebVectorField (b := id) (α := fun _ ↦ β k)
      (Filter.eventually_of_mem ((hW k).mem_nhds (hOW k (hρ k hk))) fun y hy ↦ (hβ k y hy).2)
      (β k).contMDiff.contMDiffAt (SmoothForm.contMDiff_mextDeriv (β k)).contMDiffAt
  set V : T → Π x : M, TangentSpace I x :=
    fun t y ↦ ∑ᶠ k, (ρ k y * G k t y) • (β k).reebVectorField y
  -- Near `y₀`, the sum defining `V` runs over the finite set `ρ.fintsupport y₀`.
  have hVsum (y₀ : M) : ∀ᶠ y in 𝓝 y₀, ∀ t, V t y =
      ∑ k ∈ ρ.toPartitionOfUnity.fintsupport y₀, (ρ k y * G k t y) • (β k).reebVectorField y := by
    filter_upwards [ρ.toPartitionOfUnity.eventually_finsupport_subset y₀] with y hy t
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ hy ?_
    rw [PartitionOfUnity.mem_finsupport]
    exact fun h ↦ hk (by simp [show ρ k y = 0 from h])
  have hρs {k y₀ : M} (hk : k ∈ ρ.toPartitionOfUnity.fintsupport y₀) : y₀ ∈ O k :=
    hρ k ((ρ.toPartitionOfUnity.mem_fintsupport_iff y₀ k).1 hk)
  refine ⟨V, fun p₀ ↦ ?_, fun t q ↦ ?_, fun t q α hα ↦ ?_⟩
  · -- Near `p₀`, `V` is a finite sum of smooth multiples of smooth Reeb vector fields.
    refine (ContMDiffAt.sum_sectionAlong (b := Prod.snd) (ρ.toPartitionOfUnity.fintsupport p₀.2)
      (fun k (p : T × M) ↦ (ρ k p.2 * G k p.1 p.2) • (β k).reebVectorField p.2) contMDiffAt_snd
      fun k hk ↦ ?_).congr_of_eventuallyEq ?_
    · exact (((ρ k).contMDiff.contMDiffAt.comp p₀ contMDiffAt_snd).mul (hG k p₀)).smul_totalSpace
        ((hR k p₀.2 ((ρ.toPartitionOfUnity.mem_fintsupport_iff p₀.2 k).1 hk)).comp p₀
          contMDiffAt_snd)
    · filter_upwards [continuous_snd.continuousAt (x := p₀).preimage_mem_nhds (hVsum p₀.2)]
        with p hp
      rw [hp p.1]
  · exact finsum_eq_zero_of_forall_eq_zero fun k ↦ by simp [(hGi k t q).1]
  -- Near `i q`, `α(V t)` is the finite sum `∑ₖ ρₖ α(R_{βₖ}) Gₖ t`.
  set s := ρ.toPartitionOfUnity.fintsupport (i q)
  have heq : (fun y ↦ α.val y ![V t y]) =ᶠ[𝓝 (i q)]
      fun y ↦ ∑ k ∈ s, ρ k y * α.val y ![(β k).reebVectorField y] * G k t y := by
    filter_upwards [hVsum (i q)] with y hy
    rw [hy t, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul]
    ring
  obtain ⟨h₁, h₂⟩ := criticalHessian_sum_apply hD hiD hLD hLsymm s
    (fun k hk ↦ Filter.eventually_of_mem ((hW k).mem_nhds (hOW k (hρs hk))) fun z hz ↦ hβ k z hz)
    (fun k _ ↦ (ρ k).contMDiff.contMDiffAt.of_le (by simp))
    (ρ.sum_finsupport' (hx₀ := mem_univ (i q))
      (hI := ρ.toPartitionOfUnity.finsupport_subset_fintsupport _))
    (fun k _ ↦ ((hG k).comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt.of_le (by simp))
    (fun k _ ↦ (hGi k t q).1) (fun k _ ↦ (hGi k t q).2.1) (fun k hk ↦ (hGi k t q).2.2 (hρs hk)) hα
  exact ⟨heq.mvfderiv_eq.trans h₁, fun v w hw ↦ by
    rw [criticalHessian_congr_of_eventuallyEq heq]
    exact h₂ v w hw⟩

end TauCeti
