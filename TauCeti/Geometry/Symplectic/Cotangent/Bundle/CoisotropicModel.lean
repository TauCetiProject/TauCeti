/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Annihilator
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Isotropic
public import TauCeti.Geometry.Symplectic.Lagrangian.CoisotropicModel
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Geometry.Manifold.Distribution.Complement
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Geometry.Manifold.TwoForm.Kernel
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.VectorBundle.Hom

/-!
# The coisotropic embedding model of a presymplectic form

Let `σ` be a two-form on a finite-dimensional manifold `Q` and let `D` be a distribution on `Q`
complementary to the kernel of `σ` at every point, `T_q Q = D_q ⊕ ker σ_q`. The annihilators
`D⁰_q ⊆ T*_q Q` of a smooth distribution of rank `k` form a smooth vector subbundle of rank
`r = dim Q - k` of the cotangent bundle (`TauCeti.IsContMDiffDistribution.annihilatorFiberBundle`),
and restriction to `ker σ_q` identifies each fibre `D⁰_q` with the dual `(ker σ_q)*`. So `D⁰` is a
realization of the dual of the kernel bundle of `σ` inside `T*Q`. On its total space, Gotay's
**coisotropic model form** is

`Ω = π^* σ + ι^* ω`

(`TauCeti.CotangentBundle.coisotropicModelForm`), where `π : D⁰ → Q` is the projection,
`ι : D⁰ → T*Q` the inclusion and `ω = dλ` the canonical symplectic form of `T*Q`. This file
proves that, when `D` is complementary to `ker σ`, `Ω` is nondegenerate near the zero section, and
symplectic there when `σ` is closed, that the zero section pulls `Ω` back to `σ`, and that the
tangent spaces of the zero section are coisotropic for it: this is the model of Gotay's
coisotropic embedding theorem.

* Along the zero section, in the splitting `T_(0_q) D⁰ ≅ T_q Q × D⁰_q` of
  `TauCeti.Bundle.zeroSectionTangentEquiv`, the inclusion `ι` has differential `(v, a) ↦ (v, a)`
  in the preferred chart of `T*Q` at the zero covector
  (`TauCeti.CotangentBundle.mfderiv_annihilatorInclusion_zeroSection`), so
  `Ω((v, a), (v', a')) = σ(v, v') + a(v') - a'(v)`
  (`TauCeti.CotangentBundle.eval₂_coisotropicModelForm_zeroSection`).
* A covector `a ∈ D⁰_q` satisfies `a(v) = a(P v)` for the projection `P` onto `ker σ_q` along
  `D_q`. Sending `a` to minus its restriction to `ker σ_q` therefore carries `Ω` at the zero
  covector over `q` to the linear coisotropic model `LinearMap.BilinForm.IsAlt.coisotropicModel`
  of `σ_q` on `T_q Q × (ker σ_q)*`
  (`TauCeti.CotangentBundle.exists_linearEquiv_coisotropicModel`). Hence `Ω` is nondegenerate along
  the zero section
  (`TauCeti.CotangentBundle.nondegenerate_bilinFormAt_coisotropicModelForm_zeroSection`), and the
  zero section is coisotropic: the `Ω`-orthogonal of its tangent space is the image of
  `ker σ_q`
  (`TauCeti.CotangentBundle.forall_eval₂_coisotropicModelForm_mfderiv_zeroSection_eq_zero_iff`).
* The zero section pulls `Ω` back to `σ`
  (`TauCeti.CotangentBundle.mpullback_zeroSection_coisotropicModelForm`), and `Ω` is closed
  exactly when `σ` is (`TauCeti.CotangentBundle.isClosed_coisotropicModelForm_iff`).
* Nondegeneracy is an open condition, so `Ω` is nondegenerate on an open neighbourhood of the
  zero section
  (`TauCeti.CotangentBundle.exists_opens_isNondegenerate_mpullback_coisotropicModelForm`).
  For a closed `σ` and the canonical bundle structure on the annihilators of a smooth
  distribution, `Ω` is a symplectic form there
  (`TauCeti.CotangentBundle.exists_opens_isSymplectic_mpullback_coisotropicModelForm`).
* Whatever the complement `D`, on every open neighbourhood `U` of the zero section on which `Ω`
  is nondegenerate the zero section, read in `U`, is a coisotropic embedding
  (`TauCeti.CotangentBundle.isCoisotropicEmbedding_zeroSection_coisotropicModelForm`) pulling the
  restriction of `Ω` back to `σ`
  (`TauCeti.CotangentBundle.mpullback_zeroSection_mpullback_coisotropicModelForm`). Via the
  coisotropic embedding theorem, for a compact Hausdorff second-countable boundaryless `Q` and
  neighbourhoods on which the model forms are symplectic (so `σ` is closed), the germ of `Ω` along
  the zero section therefore does not depend on `D`
  (`TauCeti.CotangentBundle.exists_diffeomorph_opens_coisotropicModelForm`, in
  `TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Coisotropic.NormalForm`).
* **Gotay's coisotropic embedding theorem.** If `σ` is closed and its kernels have constant
  dimension, a smooth complement `D` of its kernel distribution exists
  (`TauCeti.IsContMDiffDistribution.exists_isCompl`), so on a Hausdorff σ-compact boundaryless
  manifold the model applies with no choice supplied: the zero section is a coisotropic embedding
  of `Q` into an open neighbourhood on which `Ω` is symplectic, pulling `Ω` back to `σ`
  (`TauCeti.CotangentBundle.exists_isCoisotropicEmbedding_coisotropicModelForm`). Every
  presymplectic manifold is therefore an embedded coisotropic submanifold of a symplectic
  manifold, with the induced form.
* **The zero form.** For `σ = 0` the complement of the kernel is the zero distribution, whose
  annihilator bundle is the whole cotangent bundle: the inclusion `ι` is a diffeomorphism onto
  `T*Q`, and the model form is the pullback of `ω` along it
  (`TauCeti.CotangentBundle.exists_diffeomorph_coisotropicModelForm_zero`). This is the model of a
  Lagrangian submanifold.

Apart from `TauCeti.CotangentBundle.exists_opens_isSymplectic_mpullback_coisotropicModelForm`,
`TauCeti.CotangentBundle.exists_isCoisotropicEmbedding_coisotropicModelForm` and
`TauCeti.CotangentBundle.exists_diffeomorph_coisotropicModelForm_zero`, the results hold for any
smooth vector bundle structure on the annihilators, with model fibre `F`, for which the inclusion
into `T*Q` is smooth. This keeps the local bundle instances of
`TauCeti.IsContMDiffDistribution.annihilatorFiberBundle` out of the statements; those three
declarations instantiate them.

## References

* M. J. Gotay, *On coisotropic imbeddings of presymplectic manifolds*, Proceedings of the
  American Mathematical Society 84 (1982), 111–114.
* V. Guillemin and S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Section 39 (the coisotropic embedding theorem).
-/

public section

noncomputable section

open Bundle Manifold Module Set
open scoped Manifold ContDiff

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {D : Π x : Q, Submodule ℝ (TangentSpace I x)} (σ : SmoothTwoForm I Q)

section Model

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiberBundle F fun x ↦ annihilatorSpace I D x] [VectorBundle ℝ F fun x ↦ annihilatorSpace I D x]
  [ContMDiffVectorBundle ∞ F (fun x ↦ annihilatorSpace I D x) I]

local notation "N" => TotalSpace F fun x ↦ annihilatorSpace I D x

local notation "ι" => annihilatorInclusion I D F

/-- **Gotay's coisotropic model form** `Ω = π^* σ + ι^* ω` on the total space of the annihilator
bundle `D⁰ ⊆ T*Q` of a distribution `D`, where `π : D⁰ → Q` is the projection, `ι : D⁰ → T*Q` the
inclusion, assumed smooth, and `ω` the canonical symplectic form of `T*Q`. When `D` is
complementary to the kernel of `σ`, the fibres of `D⁰` are the duals of the kernels of `σ`, and `Ω`
is nondegenerate near the zero section. It is closed when `σ` is, and the zero section pulls it
back to `σ`. -/
def coisotropicModelForm
    (hι : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (annihilatorInclusion I D F)) :
    SmoothTwoForm (I.prod 𝓘(ℝ, F)) N :=
  SmoothForm.mpullback (π F fun x ↦ annihilatorSpace I D x) (Bundle.contMDiff_proj _) σ +
    SmoothForm.mpullback ι hι (symplecticForm I Q)

variable (hι : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (annihilatorInclusion I D F))

/-- The coisotropic model form evaluates as `σ` on the projections to `Q` plus the canonical form
of `T*Q` on the images in `T*Q`. -/
theorem eval₂_coisotropicModelForm (z : N) (u u' : TangentSpace (I.prod 𝓘(ℝ, F)) z) :
    SmoothBundleForm.eval₂ (coisotropicModelForm σ hι) z u u' =
      SmoothBundleForm.eval₂ σ z.proj (mfderiv (I.prod 𝓘(ℝ, F)) I (π F _) z u)
          (mfderiv (I.prod 𝓘(ℝ, F)) I (π F _) z u') +
        SmoothBundleForm.eval₂ (symplecticForm I Q) (ι z)
          (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ι z u)
          (mfderiv (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ι z u') := by
  rw [coisotropicModelForm, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_mpullback,
    SmoothForm.eval₂_mpullback]

/-- **The coisotropic model form along the zero section.** In the splitting
`T_(0_q) D⁰ ≅ T_q Q × D⁰_q`, the model form pairs `(v, a)` with `(v', a')` to
`σ(v, v') + a(v') - a'(v)`. -/
theorem eval₂_coisotropicModelForm_zeroSection (q : Q)
    (u u' : TangentSpace (I.prod 𝓘(ℝ, F)) (zeroSection F (fun x ↦ annihilatorSpace I D x) q)) :
    SmoothBundleForm.eval₂ (coisotropicModelForm σ hι)
        (zeroSection F (fun x ↦ annihilatorSpace I D x) q) u u' =
      SmoothBundleForm.eval₂ σ q (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) q u).1
          (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) q u').1 +
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) q u).2 : TangentSpace I q →L[ℝ] ℝ)
          (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) q u').1 -
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := I) q u').2 : TangentSpace I q →L[ℝ] ℝ)
          (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) q u).1 := by
  have hπ (w : TangentSpace (I.prod 𝓘(ℝ, F)) (zeroSection F (fun x ↦ annihilatorSpace I D x) q)) :
      mfderiv (I.prod 𝓘(ℝ, F)) I (π F fun x ↦ annihilatorSpace I D x)
        (zeroSection F (fun x ↦ annihilatorSpace I D x) q) w =
      (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) q w).1 := by
    rw [Bundle.mfderiv_proj, TauCeti.Bundle.zeroSectionTangentEquiv_apply]
    -- `TangentSpace` is only definitionally the model `E × F`, so `ContinuousLinearMap.coe_fst'`
    -- does not rewrite here; the first projection is closed by unfolding instead.
    rfl
  rw [eval₂_coisotropicModelForm, eval₂_symplecticForm, hπ, hπ, add_sub_assoc]
  refine congrArg _ ((strongDualCotangentSymplecticForm_apply (V := E) _ _).trans ?_)
  have hι0 := hι.mdifferentiableAt (x := zeroSection F (fun x ↦ annihilatorSpace I D x) q)
    (by simp)
  rw [mfderiv_annihilatorInclusion_zeroSection q hι0,
    mfderiv_annihilatorInclusion_zeroSection q hι0]
  -- Both sides are the same pairings once the pair projections reduce; the cotangent tangent
  -- space is only definitionally `E × (E →L[ℝ] ℝ)`, so this needs unfolding rather than `simp`.
  rfl

/-- **The zero section pulls the coisotropic model form back to `σ`.** -/
@[simp]
theorem mpullback_zeroSection_coisotropicModelForm :
    SmoothForm.mpullback (zeroSection F fun x ↦ annihilatorSpace I D x)
      (contMDiff_zeroSection ℝ _) (coisotropicModelForm σ hι) = σ := by
  refine SmoothBundleForm.ext_eval₂ fun q v w ↦ ?_
  rw [SmoothForm.eval₂_mpullback, eval₂_coisotropicModelForm_zeroSection,
    TauCeti.Bundle.zeroSectionTangentEquiv_mfderiv_zeroSection,
    TauCeti.Bundle.zeroSectionTangentEquiv_mfderiv_zeroSection]
  simp

/-- The zero section of `D⁰`, read in an open neighbourhood `U` of it, pulls the restriction of the
coisotropic model form to `U` back to `σ`. -/
theorem mpullback_zeroSection_mpullback_coisotropicModelForm {U : TopologicalSpace.Opens N}
    (hζU : ∀ q, zeroSection F (fun x ↦ annihilatorSpace I D x) q ∈ U)
    (hz : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      fun q ↦ (⟨zeroSection F (fun x ↦ annihilatorSpace I D x) q, hζU q⟩ : U)) :
    SmoothForm.mpullback (fun q ↦ (⟨zeroSection F (fun x ↦ annihilatorSpace I D x) q, hζU q⟩ : U))
        hz (SmoothForm.mpullback (Subtype.val : U → N) contMDiff_subtypeVal
          (coisotropicModelForm σ hι)) = σ := by
  rw [SmoothForm.mpullback_mpullback]
  -- Read in `N`, the zero section of `U` is the zero section itself, by definition of the
  -- subtype; the smoothness proofs do not matter.
  exact mpullback_zeroSection_coisotropicModelForm σ hι

/-- **The coisotropic model form is closed exactly when `σ` is.** -/
theorem isClosed_coisotropicModelForm_iff : (coisotropicModelForm σ hι).IsClosed ↔ σ.IsClosed := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← mpullback_zeroSection_coisotropicModelForm σ hι]
    exact h.mpullback _ _
  · exact (h.mpullback _ _).add (isSymplectic_symplecticForm.isClosed.mpullback _ _)

variable [FiniteDimensional ℝ E]

/-- **The coisotropic model form at the zero section is the linear coisotropic model.** If `D q`
is complementary to the kernel `K` of `σ_q`, the tangent space of the annihilator bundle at the
zero covector over `q` is linearly isomorphic to `T_q Q × K*` (a covector `a` going to `-a|_K`),
carrying the model form to the linear coisotropic model
`LinearMap.BilinForm.IsAlt.coisotropicModel` of `σ_q` for the projection onto `K` along `D q`, and
the differential of the zero section to the inclusion `v ↦ (v, 0)`. -/
theorem exists_linearEquiv_coisotropicModel (q : Q)
    (hq : IsCompl (D q) (LinearMap.ker (σ.bilinFormAt q))) :
    ∃ e : TangentSpace (I.prod 𝓘(ℝ, F)) (zeroSection F (fun x ↦ annihilatorSpace I D x) q) ≃ₗ[ℝ]
        TangentSpace I q × Module.Dual ℝ (LinearMap.ker (σ.bilinFormAt q)),
      (∀ u u', SmoothBundleForm.eval₂ (coisotropicModelForm σ hι)
          (zeroSection F (fun x ↦ annihilatorSpace I D x) q) u u' =
        (SmoothForm.isAlt_bilinFormAt σ q).coisotropicModel
          ((LinearMap.ker (σ.bilinFormAt q)).projectionOnto (D q) hq.symm)
          (Submodule.projectionOnto_apply_left hq.symm) (e u) (e u')) ∧
      ∀ v, e (mfderiv I (I.prod 𝓘(ℝ, F)) (zeroSection F fun x ↦ annihilatorSpace I D x) q v) =
        (v, 0) := by
  set K := LinearMap.ker (σ.bilinFormAt q)
  set P := K.projectionOnto (D q) hq.symm
  -- A covector annihilating `D q` is determined by its restriction to `K`: it equals its
  -- composition with the projection onto `K` along `D q`.
  have hP (a : annihilatorSpace I D q) (v : TangentSpace I q) :
      (a : TangentSpace I q →L[ℝ] ℝ) (P v) = (a : TangentSpace I q →L[ℝ] ℝ) v := by
    have h0 : (a : TangentSpace I q →L[ℝ] ℝ) ((D q).projection K hq v) = 0 :=
      mem_annihilatorSpace_iff.mp a.property _ (Submodule.projection_apply_mem hq v)
    conv_rhs => rw [← Submodule.projection_add_projection_eq_self hq v]
    rw [map_add, h0, zero_add, Submodule.projection_apply]
  -- Restriction to `K` identifies the annihilator of `D q` with `K*`.
  let ρ : annihilatorSpace I D q →ₗ[ℝ] Module.Dual ℝ K :=
    K.subtype.dualMap ∘ₗ ContinuousLinearMap.coeLM ℝ ∘ₗ (annihilatorSpace I D q).subtype
  have hρ (a : annihilatorSpace I D q) (k : K) :
      ρ a k = (a : TangentSpace I q →L[ℝ] ℝ) k := rfl
  have hρbij : Function.Bijective ρ := by
    refine ⟨(injective_iff_map_eq_zero ρ).mpr fun a ha ↦ Subtype.ext <| ContinuousLinearMap.ext
      fun v ↦ ?_, fun f ↦ ⟨⟨LinearMap.toContinuousLinearMap (f ∘ₗ P),
        mem_annihilatorSpace_iff.mpr fun v hv ↦ ?_⟩, LinearMap.ext fun k ↦ ?_⟩⟩
    · rw [← hP, ← hρ, ha, LinearMap.zero_apply, ZeroMemClass.coe_zero, zero_apply]
    · simp [P, (Submodule.projectionOnto_apply_eq_zero_iff hq.symm).mpr hv]
    · simp [hρ, P]
  -- The sign matches `ω = dλ`, which pairs `(v, a)` with `(v', a')` to `a(v') - a'(v)`, with the
  -- linear model, which pairs them to `a'(P v) - a(P v')`.
  let e := (Bundle.zeroSectionTangentEquiv (I := I) (F := F) (V := fun x ↦ annihilatorSpace I D x)
    q).toLinearEquiv.trans ((LinearEquiv.refl ℝ (TangentSpace I q)).prodCongr
      ((LinearEquiv.ofBijective ρ hρbij).trans (LinearEquiv.neg ℝ)))
  refine ⟨e, fun u u' ↦ ?_, fun v ↦ ?_⟩
  · rw [eval₂_coisotropicModelForm_zeroSection, LinearMap.BilinForm.IsAlt.coisotropicModel_apply]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
      LinearEquiv.ofBijective_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      SmoothForm.bilinFormAt_apply, LinearEquiv.neg_apply, LinearMap.neg_apply]
    rw [hρ, hρ, hP, hP]
    ring
  · simp [e]

/-- **The coisotropic model form is nondegenerate along the zero section** wherever `D q` is
complementary to the kernel of `σ_q`. -/
theorem nondegenerate_bilinFormAt_coisotropicModelForm_zeroSection (q : Q)
    (hq : IsCompl (D q) (LinearMap.ker (σ.bilinFormAt q))) :
    ((coisotropicModelForm σ hι).bilinFormAt
      (zeroSection F (fun x ↦ annihilatorSpace I D x) q)).Nondegenerate := by
  obtain ⟨e, he, -⟩ := exists_linearEquiv_coisotropicModel σ hι q hq
  refine ((SmoothForm.isAlt_bilinFormAt _ _).isRefl.nondegenerate_iff_separatingLeft).mpr
    fun u hu ↦ e.injective ?_
  rw [map_zero]
  refine ((SmoothForm.isAlt_bilinFormAt σ q).coisotropicModel _
    (Submodule.projectionOnto_apply_left hq.symm)).nondegenerate.1 _ fun y ↦ ?_
  have h := hu (e.symm y)
  rwa [SmoothForm.bilinFormAt_apply, he, e.apply_symm_apply] at h

/-- **The zero section is coisotropic for the model form.** If `D q` is complementary to the kernel
of `σ_q`, a tangent vector at the zero covector over `q` is orthogonal for the model form to the
tangent space of the zero section exactly when it is tangent to the zero section in a direction of
the kernel of `σ_q`. -/
theorem forall_eval₂_coisotropicModelForm_mfderiv_zeroSection_eq_zero_iff (q : Q)
    (hq : IsCompl (D q) (LinearMap.ker (σ.bilinFormAt q)))
    (w : TangentSpace (I.prod 𝓘(ℝ, F)) (zeroSection F (fun x ↦ annihilatorSpace I D x) q)) :
    (∀ v, SmoothBundleForm.eval₂ (coisotropicModelForm σ hι)
        (zeroSection F (fun x ↦ annihilatorSpace I D x) q)
        (mfderiv I (I.prod 𝓘(ℝ, F)) (zeroSection F fun x ↦ annihilatorSpace I D x) q v) w = 0) ↔
      w ∈ (LinearMap.ker (σ.bilinFormAt q)).map
        (mfderiv I (I.prod 𝓘(ℝ, F)) (zeroSection F fun x ↦ annihilatorSpace I D x) q :
          TangentSpace I q →ₗ[ℝ] _) := by
  obtain ⟨e, he, hζ⟩ := exists_linearEquiv_coisotropicModel σ hι q hq
  set Ω₀ := (SmoothForm.isAlt_bilinFormAt σ q).coisotropicModel
    ((LinearMap.ker (σ.bilinFormAt q)).projectionOnto (D q) hq.symm)
    (Submodule.projectionOnto_apply_left hq.symm)
  have key : (∀ v, SmoothBundleForm.eval₂ (coisotropicModelForm σ hι)
      (zeroSection F (fun x ↦ annihilatorSpace I D x) q)
      (mfderiv I (I.prod 𝓘(ℝ, F)) (zeroSection F fun x ↦ annihilatorSpace I D x) q v) w = 0) ↔
      e w ∈ Ω₀.orthogonal (LinearMap.range (LinearMap.inl ℝ _ _)) := by
    simp only [SymplecticForm.mem_orthogonal_iff, LinearMap.mem_range, LinearMap.inl_apply,
      forall_exists_index, forall_apply_eq_imp_iff, he, hζ, Ω₀]
  rw [key, LinearMap.BilinForm.IsAlt.orthogonal_range_inl_coisotropicModel]
  constructor
  · rintro ⟨k, hk, hkw⟩
    refine ⟨k, hk, e.injective ?_⟩
    rw [ContinuousLinearMap.coe_coe, hζ, ← hkw, LinearMap.inl_apply]
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, by rw [ContinuousLinearMap.coe_coe, hζ, LinearMap.inl_apply]⟩

/-- **The coisotropic model form is nondegenerate near the zero section.** If `D` is complementary
to the kernel of `σ` at every point, then the model form is nondegenerate on an open neighbourhood
`U` of the zero section, so it restricts to a nondegenerate form on `U`. -/
theorem exists_opens_isNondegenerate_mpullback_coisotropicModelForm [FiniteDimensional ℝ F]
    (hσC : ∀ q, IsCompl (D q) (LinearMap.ker (σ.bilinFormAt q))) :
    ∃ U : TopologicalSpace.Opens N,
      (∀ q, zeroSection F (fun x ↦ annihilatorSpace I D x) q ∈ U) ∧
      SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (Subtype.val : U → N)
        contMDiff_subtypeVal (coisotropicModelForm σ hι)) := by
  -- The model form is nondegenerate where its flat map is invertible, an open condition.
  -- The bundles and the base map are given explicitly, as unification cannot read them off the
  -- section.
  have hU : IsOpen {z | ((coisotropicModelForm σ hι).flat z).IsInvertible} :=
    Continuous.isOpen_setOf_clm_bundle_isInvertible (𝕜 := ℝ) (F₁ := E × F)
      (F₂ := E × F →L[ℝ] ℝ) (E₁ := TangentSpace (I.prod 𝓘(ℝ, F)))
      (E₂ := fun z : N ↦ TangentSpace (I.prod 𝓘(ℝ, F)) z →L[ℝ] ℝ) (b := fun z ↦ z)
      (ϕ := (coisotropicModelForm σ hι).flat) (coisotropicModelForm σ hι).contMDiff_flat.continuous
  exact ⟨⟨_, hU⟩, fun q ↦ SmoothTwoForm.isInvertible_flat_iff.mpr
      (nondegenerate_bilinFormAt_coisotropicModelForm_zeroSection σ hι q (hσC q)),
    SmoothTwoForm.isNondegenerate_mpullback_subtype_val_of_forall fun z ↦
      SmoothTwoForm.isInvertible_flat_iff.mp z.property⟩

/-- **The zero section is a coisotropic embedding into the model.** Let `D` be complementary to the
kernel of `σ` at every point, and let `U` be an open neighbourhood of the zero section of `D⁰` on
which the coisotropic model form is nondegenerate. Then the zero section, read in `U`, is a
coisotropic embedding for the restriction of the model form to `U`. -/
theorem isCoisotropicEmbedding_zeroSection_coisotropicModelForm [FiniteDimensional ℝ F]
    [I.Boundaryless] (hσC : ∀ q, IsCompl (D q) (LinearMap.ker (σ.bilinFormAt q)))
    {U : TopologicalSpace.Opens N}
    (hζU : ∀ q, zeroSection F (fun x ↦ annihilatorSpace I D x) q ∈ U)
    (hU : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (Subtype.val : U → N)
      contMDiff_subtypeVal (coisotropicModelForm σ hι))) :
    hU.IsCoisotropicEmbedding I
      fun q ↦ (⟨zeroSection F (fun x ↦ annihilatorSpace I D x) q, hζU q⟩ : U) := by
  set ζ := zeroSection F (fun x ↦ annihilatorSpace I D x)
  set z : Q → U := fun q ↦ ⟨ζ q, hζU q⟩
  have hzζ : (Subtype.val : U → N) ∘ z = ζ := rfl
  -- The zero section is a smooth embedding, with the projection as a smooth left inverse.
  have hz : Manifold.IsSmoothEmbedding I (I.prod 𝓘(ℝ, F)) ∞ z :=
    TauCeti.isSmoothEmbedding_subtypeVal_comp_iff.1
      (hzζ ▸ Bundle.isSmoothEmbedding_zeroSection _ (by simp))
  refine (SmoothTwoForm.IsNondegenerate.isCoisotropicEmbedding_iff_of_isSmoothEmbedding hz).2 <|
    (hU.isCoisotropicMap_iff (J := I) (f := z)).2 fun q ↦
      SymplecticForm.isCoisotropic_iff.2 fun w hw ↦ ?_
  -- A vector orthogonal to the tangent space of the zero section is tangent to it along the
  -- kernel of `σ`, by the coisotropy of the model.
  have hw' : ∀ v, SmoothBundleForm.eval₂ (coisotropicModelForm σ hι) (ζ q)
      (mfderiv I (I.prod 𝓘(ℝ, F)) ζ q v) w = 0 := fun v ↦ by
    have h := (SymplecticForm.mem_orthogonal_iff.1 hw) _ ⟨v, rfl⟩
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, SmoothForm.eval₂_mpullback,
      Manifold.mfderiv_subtype_val_apply, Manifold.mfderiv_subtype_val_apply,
      ContinuousLinearMap.coe_coe, ← Manifold.mfderiv_subtype_val_comp_apply (f := z), hzζ] at h
    exact h
  obtain ⟨v, -, rfl⟩ :=
    (forall_eval₂_coisotropicModelForm_mfderiv_zeroSection_eq_zero_iff σ hι q (hσC q) w).1 hw'
  exact ⟨v, by
    rw [ContinuousLinearMap.coe_coe, ← Manifold.mfderiv_subtype_val_comp_apply, hzζ,
      ContinuousLinearMap.coe_coe]⟩

end Model

/-- **The coisotropic embedding model.** Let `σ` be a closed two-form on `Q` and `D` a smooth
distribution of rank `k` complementary to the kernel of `σ` at every point, so that the kernels
have constant rank `r`. On an open neighbourhood `U` of the zero section of the annihilator bundle
`D⁰ ≅ (ker σ)*`, of rank `r`, the coisotropic model form restricts to a symplectic form. -/
theorem exists_opens_isSymplectic_mpullback_coisotropicModelForm [FiniteDimensional ℝ E] {k r : ℕ}
    (hσ : σ.IsClosed)
    (hC : IsContMDiffDistribution I ∞ k D) (hk : k + r = finrank ℝ E)
    (hσC : ∀ q, IsCompl (D q) (LinearMap.ker (σ.bilinFormAt q))) :
    -- `∞ + 1` is definitionally `∞` in `WithTop ℕ∞`, so the smooth structure is reused as is.
    haveI : IsManifold I (∞ + 1) Q := ‹IsManifold I ∞ Q›
    letI := hC.annihilatorFiberBundle hk
    letI := hC.annihilatorVectorBundle hk
    letI := hC.annihilatorContMDiffVectorBundle hk
    ∃ U : TopologicalSpace.Opens (TotalSpace (Fin r → ℝ) fun x ↦ annihilatorSpace I D x),
      (∀ q, zeroSection (Fin r → ℝ) (fun x ↦ annihilatorSpace I D x) q ∈ U) ∧
      SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtypeVal
        (coisotropicModelForm σ (hC.contMDiff_annihilatorInclusion hk))) := by
  -- As in the statement, `∞ + 1` is definitionally `∞`.
  have : IsManifold I (∞ + 1) Q := ‹IsManifold I ∞ Q›
  let := hC.annihilatorFiberBundle hk
  let := hC.annihilatorVectorBundle hk
  let := hC.annihilatorContMDiffVectorBundle hk
  obtain ⟨U, hζU, hU⟩ := exists_opens_isNondegenerate_mpullback_coisotropicModelForm σ
    (hC.contMDiff_annihilatorInclusion hk) hσC
  exact ⟨U, hζU, ((isClosed_coisotropicModelForm_iff σ _).mpr hσ).mpullback _ _, hU⟩

section Existence

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Q] [SigmaCompactSpace Q]

/-- **Gotay's coisotropic embedding theorem.** Let `σ` be a closed two-form on a Hausdorff
σ-compact boundaryless manifold `Q`, whose kernels all have dimension `r`, and let
`k + r = dim Q`. Then there is a smooth distribution `D` of rank `k` complementary to the kernels of
`σ`, and an open neighbourhood `U` of the zero section of its annihilator bundle `D⁰ ≅ (ker σ)*`,
of rank `r`, on which the coisotropic model form is symplectic. The zero section, as a map
`z : Q → U`, is a coisotropic embedding and pulls the model form back to `σ`. So every
presymplectic manifold is an embedded coisotropic submanifold of a symplectic manifold, with the
presymplectic form induced from the ambient one. -/
theorem exists_isCoisotropicEmbedding_coisotropicModelForm {k r : ℕ} (hσ : σ.IsClosed)
    (hr : ∀ q, finrank ℝ (LinearMap.ker (σ.bilinFormAt q)) = r) (hk : k + r = finrank ℝ E) :
    ∃ (D : Π x : Q, Submodule ℝ (TangentSpace I x)) (hD : IsContMDiffDistribution I ∞ k D),
      (∀ q, IsCompl (D q) (LinearMap.ker (σ.bilinFormAt q))) ∧
      -- `∞ + 1` is definitionally `∞` in `WithTop ℕ∞`, so the smooth structure is reused as is.
      haveI : IsManifold I (∞ + 1) Q := ‹IsManifold I ∞ Q›
      letI := hD.annihilatorFiberBundle hk
      letI := hD.annihilatorVectorBundle hk
      letI := hD.annihilatorContMDiffVectorBundle hk
      ∃ (U : TopologicalSpace.Opens (TotalSpace (Fin r → ℝ) fun x ↦ annihilatorSpace I D x))
        (hU : SmoothTwoForm.IsSymplectic (SmoothForm.mpullback (Subtype.val : U → _)
          contMDiff_subtypeVal (coisotropicModelForm σ (hD.contMDiff_annihilatorInclusion hk))))
        (z : Q → U) (hz : ContMDiff I (I.prod 𝓘(ℝ, Fin r → ℝ)) ∞ z),
        (∀ q, (z q : TotalSpace (Fin r → ℝ) fun x ↦ annihilatorSpace I D x) =
          zeroSection (Fin r → ℝ) (fun x ↦ annihilatorSpace I D x) q) ∧
        hU.isNondegenerate.IsCoisotropicEmbedding I z ∧
        SmoothForm.mpullback z hz (SmoothForm.mpullback (Subtype.val : U → _)
          contMDiff_subtypeVal (coisotropicModelForm σ (hD.contMDiff_annihilatorInclusion hk))) =
          σ := by
  have : IsManifold I (∞ + 1) Q := ‹IsManifold I ∞ Q›
  -- A smooth complement `D` of the kernel distribution of `σ`.
  obtain ⟨D, hD, hDK⟩ :=
    (SmoothForm.isContMDiffDistribution_ker_bilinFormAt (n := ∞) σ hr).exists_isCompl
  obtain rfl : finrank ℝ E - r = k := by omega
  refine ⟨D, hD, fun q ↦ (hDK q).symm, ?_⟩
  let := hD.annihilatorFiberBundle hk
  let := hD.annihilatorVectorBundle hk
  let := hD.annihilatorContMDiffVectorBundle hk
  obtain ⟨U, hζU, hU⟩ :=
    exists_opens_isSymplectic_mpullback_coisotropicModelForm σ hσ hD hk fun q ↦ (hDK q).symm
  have hz := isCoisotropicEmbedding_zeroSection_coisotropicModelForm σ
    (hD.contMDiff_annihilatorInclusion hk) (fun q ↦ (hDK q).symm) hζU hU.isNondegenerate
  exact ⟨U, hU, _, hz.isImmersion.contMDiff, fun q ↦ rfl, hz,
    mpullback_zeroSection_mpullback_coisotropicModelForm σ _ hζU _⟩

end Existence

section Zero

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **The coisotropic model of the zero form is the cotangent bundle.** The kernel of the zero
two-form on `Q` is the whole tangent bundle, so its only complementary distribution is `D = 0`,
of rank `0`, and the fibres of the annihilator bundle `D⁰ = (ker 0)*` are the whole cotangent
spaces. The inclusion `ι : D⁰ → T*Q` is then a diffeomorphism, and the coisotropic model form of
`0` is the pullback along it of the canonical symplectic form `ω = dλ` of `T*Q`. So for a
Lagrangian submanifold, on which the induced form vanishes, the coisotropic model is the
cotangent model of Weinstein's neighbourhood theorem. -/
theorem exists_diffeomorph_coisotropicModelForm_zero :
    -- `∞ + 1` is definitionally `∞` in `WithTop ℕ∞`, so the smooth structure is reused as is.
    haveI : IsManifold I (∞ + 1) Q := ‹IsManifold I ∞ Q›
    letI := (isContMDiffDistribution_bot (I := I) (n := ∞) (M := Q)).annihilatorFiberBundle
      (zero_add (finrank ℝ E))
    letI := (isContMDiffDistribution_bot (I := I) (n := ∞) (M := Q)).annihilatorVectorBundle
      (zero_add (finrank ℝ E))
    letI :=
      (isContMDiffDistribution_bot (I := I) (n := ∞) (M := Q)).annihilatorContMDiffVectorBundle
        (zero_add (finrank ℝ E))
    ∃ Φ : (TotalSpace (Fin (finrank ℝ E) → ℝ) fun x : Q ↦ annihilatorSpace I (fun _ ↦ ⊥) x) ≃ₘ⟮
        I.prod 𝓘(ℝ, Fin (finrank ℝ E) → ℝ), I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ CotangentBundle I Q,
      ⇑Φ = annihilatorInclusion I (fun _ ↦ ⊥) (Fin (finrank ℝ E) → ℝ) ∧
      coisotropicModelForm (0 : SmoothTwoForm I Q)
          ((isContMDiffDistribution_bot (I := I) (n := ∞) (M := Q)).contMDiff_annihilatorInclusion
            (zero_add (finrank ℝ E))) =
        SmoothForm.mpullback Φ Φ.contMDiff (symplecticForm I Q) := by
  have : IsManifold I (∞ + 1) Q := ‹IsManifold I ∞ Q›
  set hD := isContMDiffDistribution_bot (I := I) (n := ∞) (M := Q)
  set hk := zero_add (finrank ℝ E)
  let := hD.annihilatorFiberBundle hk
  let := hD.annihilatorVectorBundle hk
  let := hD.annihilatorContMDiffVectorBundle hk
  set ι := annihilatorInclusion I (fun _ : Q ↦ ⊥) (Fin (finrank ℝ E) → ℝ)
  have hemb := hD.isSmoothEmbedding_annihilatorInclusion hk
  -- Every covector annihilates the zero subspace, so `ι` is onto.
  have hsurj : Function.Surjective ι := by
    refine Set.range_eq_univ.1 ?_
    rw [range_annihilatorInclusion]
    exact Set.eq_univ_of_forall fun w ↦ mem_annihilatorSpace_iff.2 fun v hv ↦ by
      rw [(Submodule.mem_bot ℝ).1 hv, map_zero]
  -- An injective immersion between manifolds of the same dimension is a local diffeomorphism.
  have hdim : finrank ℝ (E × (Fin (finrank ℝ E) → ℝ)) = finrank ℝ (E × (E →L[ℝ] ℝ)) := by
    simp [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq]
  have hloc : IsLocalDiffeomorph (I.prod 𝓘(ℝ, Fin (finrank ℝ E) → ℝ))
      (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ ι := hemb.isImmersion.isLocalDiffeomorph hdim (by simp)
  refine ⟨hloc.diffeomorphOfBijective ⟨annihilatorInclusion_injective I _ _, hsurj⟩,
    IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _, ?_⟩
  rw [coisotropicModelForm, map_zero, zero_add]
  exact SmoothForm.mpullback_congr _ _ (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _).symm _

end Zero

end TauCeti.CotangentBundle
