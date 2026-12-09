/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Neighborhood
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Normal.Subbundle
public import TauCeti.Geometry.Symplectic.Manifold.PrescribedDerivative
public import TauCeti.Geometry.Symplectic.MinimalCoupling.Bundle
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.Separation

/-!
# The minimal coupling model of a neighbourhood of a symplectic submanifold

Let `θ` be a closed nondegenerate two-form on a Hausdorff, second-countable manifold `M` without
boundary, and let `i : Q → M` be an embedding of a compact boundaryless manifold with symplectic
tangent images, so that `(Q, i^* θ)` is a compact symplectic submanifold. Its symplectic normal
bundle `TQ^θ`, whose fibre at `q` is the `θ`-orthogonal of the tangent image `di_q(T_q Q)`, is a
smooth vector bundle with the fibrewise symplectic form `Ω` restricted from `θ`
(`TauCeti.SmoothEmbedding.symplecticNormalContMDiffVectorBundle`,
`TauCeti.SmoothEmbedding.symplecticNormalSpaceFlat`). For any smooth connection `∇` on `TQ^θ`,
Sternberg's minimal coupling construction gives a closed two-form

`ω_∇ = π^* (i^* θ) + dλ_∇`

on the total space of `TQ^θ` (`CovariantDerivative.minimalCouplingForm`), the **minimal coupling
model** of the submanifold. This file proves that it models a neighbourhood of the submanifold
(`TauCeti.SmoothEmbedding.exists_diffeomorph_opens_minimalCouplingForm`): there are open
neighbourhoods `U₀` of `i(Q)` in `M` and `U₁` of the zero section in `TQ^θ`, and a diffeomorphism
`φ : U₀ → U₁` with `φ (i q) = 0_q` and `φ^* ω_∇ = θ`. In particular `ω_∇` is symplectic on `U₁`.
So near a compact symplectic submanifold, the symplectic form is determined up to
symplectomorphism by the submanifold with its induced form and its symplectic normal bundle, and
every connection on that bundle gives an explicit model.

The differential of `φ` at `i q` is the canonical one. The ambient tangent space splits as
`T_(i q) M = di_q(T_q Q) ⊕ (T_q Q)^θ`, a vector `v` having the tangential part
`TauCeti.SmoothEmbedding.symplecticTangentialPart` and the symplectic projection
`TauCeti.SmoothEmbedding.symplecticNormalProjection` as its components, and the tangent space of
`TQ^θ` at `0_q` splits as `T_q Q × (T_q Q)^θ` (`TauCeti.Bundle.zeroSectionTangentEquiv`). The
differential of `φ` matches the two splittings. Along the zero section, `ω_∇` is `i^* θ` on the
first summand plus `Ω` on the second, for every connection
(`CovariantDerivative.bilinFormAt_minimalCouplingForm_zeroSection`), and the two summands of
`T_(i q) M` are `θ`-orthogonal, so this linear map carries `ω_∇` to `θ`. It is smooth along `Q` in
tangent coordinates, since the tangential part, the symplectic projection, the differential of the
zero section and the vertical lift `V_q → T_(0_q) V` are smooth
(`TauCeti.SmoothEmbedding.contMDiff_symplecticTangentialPart`,
`TauCeti.SmoothEmbedding.contMDiff_symplecticNormalProjection`,
`TauCeti.Bundle.contMDiff_zeroSectionTangentEquiv_symm_inr`). The neighbourhood theorem with a
prescribed ambient derivative (`TauCeti.SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq`), whose
target form only needs to be closed, then gives `φ`.

## Main results

* `TauCeti.SmoothEmbedding.exists_diffeomorph_opens_minimalCouplingForm`: a neighbourhood of a
  compact symplectic submanifold is symplectomorphic to a neighbourhood of the zero section of its
  symplectic normal bundle with the minimal coupling form of any smooth connection, by a map
  sending each point of the submanifold to the zero vector over it, with the canonical
  differential there.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 3.4 (the symplectic neighbourhood theorem and the minimal
  coupling form).
* V. Guillemin, E. Lerman and S. Sternberg, *Symplectic fibrations and multiplicity diagrams*,
  Cambridge University Press, 1996, Section 1.4 (minimal coupling).
-/

public noncomputable section

open Bundle Manifold Module Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

open SmoothTwoForm

variable {E V H G Q M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
  {θ : SmoothTwoForm J M} {hθ : θ.IsNondegenerate} {r : ℕ}

omit [IsManifold I ∞ Q] in
/-- The tangential part and the symplectic projection split the ambient tangent space along a
symplectic submanifold: together they form an invertible map
`T_(i q) M → T_q Q × (T_q Q)^θ`. -/
theorem isInvertible_symplecticTangentialPart_prod_symplecticNormalProjection
    (i : SmoothEmbedding I J ∞ Q M) (hi : hθ.HasSymplecticTangentImages I i)
    (hn : (∞ : ℕ∞ω) ≠ 0) (q : Q) :
    ((symplecticTangentialPart θ i q).prod
      (i.symplecticNormalProjection hi q hn)).IsInvertible := by
  refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq ?_).2 <|
    (injective_iff_map_eq_zero _).2 fun v h ↦ ?_
  · rw [Module.finrank_prod, add_comm]
    exact (i.finrank_symplecticNormalSpace_add_finrank hθ q hn).symm
  -- A vector with zero symplectic projection is tangent, `di_q u`, and its tangential part is `u`.
  obtain ⟨u, rfl⟩ := (i.symplecticNormalProjection_eq_zero_iff hi q hn v).1 (congrArg Prod.snd h)
  have hu := congrArg Prod.fst h
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_coe,
    symplecticTangentialPart_mfderiv i hi q hn] at hu
  simp [hu]

section Model

variable [T2Space Q] (i : SmoothEmbedding I J ∞ Q M) (hi : hθ.HasSymplecticTangentImages I i)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hr : finrank ℝ V = finrank ℝ E + r)

omit [T2Space Q] in
/-- The splitting of `T_(i q) M` into tangential part and symplectic projection, read as a tangent
vector at the zero vector over `q` of `TQ^θ`, is smooth along `Q`: it is the differential of the
zero section on the tangential part plus the vertical lift of the symplectic projection. -/
private theorem contMDiff_zeroSectionTangentEquiv_symm_prod :
    letI := i.symplecticNormalFiberBundle hi hn (m := ∞) ENat.coe_top_add_one.le
      ENat.coe_top_add_one.le hr
    letI := i.symplecticNormalVectorBundle hi hn (m := ∞) ENat.coe_top_add_one.le
      ENat.coe_top_add_one.le hr
    haveI := i.symplecticNormalContMDiffVectorBundle hi hn (m := ∞) ENat.coe_top_add_one.le
      ENat.coe_top_add_one.le hr
    ContMDiff (I.prod 𝓘(ℝ, V)) ((I.prod 𝓘(ℝ, Fin r → ℝ)).prod 𝓘(ℝ, E × (Fin r → ℝ))) ∞
      (fun p : TotalSpace V ((i : Q → M) *ᵖ (TangentSpace J)) ↦
        TotalSpace.mk' (E × (Fin r → ℝ)) (E := TangentSpace (I.prod 𝓘(ℝ, Fin r → ℝ)))
          (zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) p.proj)
          ((Bundle.zeroSectionTangentEquiv (I := I) (F := Fin r → ℝ)
              (V := fun q ↦ i.symplecticNormalSpace hθ q hn) p.proj).symm
            (symplecticTangentialPart θ i p.proj p.snd,
              i.symplecticNormalProjection hi p.proj hn p.snd))) := by
  have hm : (∞ : ℕ∞ω) + 1 ≤ ∞ := ENat.coe_top_add_one.le
  let := i.symplecticNormalFiberBundle hi hn hm hm hr
  let := i.symplecticNormalVectorBundle hi hn hm hm hr
  have := i.symplecticNormalContMDiffVectorBundle hi hn hm hm hr
  set W : Q → Type _ := fun q ↦ i.symplecticNormalSpace hθ q hn
  have h₁ : ContMDiff (I.prod 𝓘(ℝ, V)) ((I.prod 𝓘(ℝ, Fin r → ℝ)).prod 𝓘(ℝ, E × (Fin r → ℝ))) ∞
      (fun p : TotalSpace V ((i : Q → M) *ᵖ (TangentSpace J)) ↦
        TotalSpace.mk' (E × (Fin r → ℝ)) (E := TangentSpace (I.prod 𝓘(ℝ, Fin r → ℝ)))
          (zeroSection (Fin r → ℝ) W p.proj)
          (mfderiv I (I.prod 𝓘(ℝ, Fin r → ℝ)) (zeroSection (Fin r → ℝ) W) p.proj
            (symplecticTangentialPart θ i p.proj p.snd))) :=
    ((contMDiff_zeroSection (n := ∞) ℝ W).contMDiff_tangentMap (m := ∞) (by simp)).comp
      (contMDiff_symplecticTangentialPart i hi hn)
  have h₂ : ContMDiff (I.prod 𝓘(ℝ, V)) ((I.prod 𝓘(ℝ, Fin r → ℝ)).prod 𝓘(ℝ, E × (Fin r → ℝ))) ∞
      (fun p : TotalSpace V ((i : Q → M) *ᵖ (TangentSpace J)) ↦
        TotalSpace.mk' (E × (Fin r → ℝ)) (E := TangentSpace (I.prod 𝓘(ℝ, Fin r → ℝ)))
          (zeroSection (Fin r → ℝ) W p.proj)
          ((Bundle.zeroSectionTangentEquiv (I := I) (F := Fin r → ℝ) (V := W) p.proj).symm
            (0, i.symplecticNormalProjection hi p.proj hn p.snd))) :=
    Bundle.contMDiff_zeroSectionTangentEquiv_symm_inr.comp
      (i.contMDiff_symplecticNormalProjection hi hn hm hm hr)
  exact (ContMDiff.add_sectionAlong h₁ h₂).congr fun p ↦
    congrArg (TotalSpace.mk _) (Bundle.zeroSectionTangentEquiv_symm_eq _ _ _)

/-- Read as a tangent vector at the zero vector over `q`, the splitting of `T_(i q) M` into
tangential part and symplectic projection carries every minimal coupling form `ω_∇` of `i^* θ`
to `θ`: along the zero section `ω_∇` is `i^* θ` on the base components plus the fibre form on the
fibre components, and the two summands of `T_(i q) M` are `θ`-orthogonal. -/
private theorem eval₂_minimalCouplingForm_zeroSectionTangentEquiv_symm_prod :
    letI := i.symplecticNormalFiberBundle hi hn (m := ∞) ENat.coe_top_add_one.le
      ENat.coe_top_add_one.le hr
    letI := i.symplecticNormalVectorBundle hi hn (m := ∞) ENat.coe_top_add_one.le
      ENat.coe_top_add_one.le hr
    haveI := i.symplecticNormalContMDiffVectorBundle hi hn (m := ∞) ENat.coe_top_add_one.le
      ENat.coe_top_add_one.le hr
    ∀ (cov : CovariantDerivative I (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)
      [CovariantDerivative.ContMDiffCovariantDerivative cov ∞] (q : Q)
      (v w : TangentSpace J (i q)),
      SmoothBundleForm.eval₂ (cov.minimalCouplingForm (i.symplecticNormalSpaceFlat hθ · hn)
          (i.contMDiff_symplecticNormalSpaceFlat hi hn ENat.coe_top_add_one.le
            ENat.coe_top_add_one.le hr)
          (SmoothForm.mpullback i i.contMDiff θ))
          (zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q)
          ((Bundle.zeroSectionTangentEquiv (I := I) (F := Fin r → ℝ)
              (V := fun q ↦ i.symplecticNormalSpace hθ q hn) q).symm
            (symplecticTangentialPart θ i q v, i.symplecticNormalProjection hi q hn v))
          ((Bundle.zeroSectionTangentEquiv (I := I) (F := Fin r → ℝ)
              (V := fun q ↦ i.symplecticNormalSpace hθ q hn) q).symm
            (symplecticTangentialPart θ i q w, i.symplecticNormalProjection hi q hn w)) =
        SmoothBundleForm.eval₂ θ (i q) v w := by
  intro cov _ q v w
  have hm : (∞ : ℕ∞ω) + 1 ≤ ∞ := ENat.coe_top_add_one.le
  let := i.symplecticNormalFiberBundle hi hn hm hm hr
  let := i.symplecticNormalVectorBundle hi hn hm hm hr
  have := i.symplecticNormalContMDiffVectorBundle hi hn hm hm hr
  have hsplit (v : TangentSpace J (i q)) : v =
      mfderiv I J i q (symplecticTangentialPart θ i q v) +
        (i.symplecticNormalProjection hi q hn v : TangentSpace J (i q)) := by
    rw [mfderiv_symplecticTangentialPart i hi q hn, coe_symplecticNormalProjection_apply,
      sub_add_cancel]
  have horth (u : TangentSpace I q) (w : TangentSpace J (i q)) :
      SmoothBundleForm.eval₂ θ (i q) (mfderiv I J i q u)
        (i.symplecticNormalProjection hi q hn w) = 0 :=
    mem_symplecticNormalSpace_iff.1 (i.symplecticNormalProjection hi q hn w).property u
  have horth' : SmoothBundleForm.eval₂ θ (i q) (i.symplecticNormalProjection hi q hn v)
      (mfderiv I J i q (symplecticTangentialPart θ i q w)) = 0 := by
    rw [SmoothBundleForm.eval₂_swap, horth, neg_zero]
  rw [← SmoothForm.bilinFormAt_apply, cov.bilinFormAt_minimalCouplingForm_zeroSection _ _
      fun a b ↦ by rw [symplecticNormalSpaceFlat_apply, symplecticNormalSpaceFlat_apply,
        SmoothBundleForm.eval₂_swap],
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    SmoothForm.bilinFormAt_apply, SmoothForm.eval₂_mpullback, symplecticNormalSpaceFlat_apply]
  conv_rhs => rw [hsplit v, hsplit w]
  rw [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_add_right, horth, horth', add_zero, zero_add]

/-- **The minimal coupling model of a neighbourhood of a compact symplectic submanifold.** Let
`θ` be a closed nondegenerate two-form on a Hausdorff, second-countable boundaryless manifold `M`,
let `i : Q → M` be an embedding of a compact boundaryless manifold with symplectic tangent images,
of codimension `r`, and let `∇` be a smooth connection on its symplectic normal bundle `TQ^θ`.
Then there are open neighbourhoods `U₀` of `i(Q)` and `U₁` of the zero section of `TQ^θ` and a
diffeomorphism `φ : U₀ → U₁` pulling the minimal coupling form `ω_∇` of `i^* θ` back to `θ`, with
`φ (i q) = 0_q`, whose differential at `i q` sends `v` to the tangent vector at `0_q` with base
component the tangential part of `v` and fibre component its symplectic projection. -/
theorem exists_diffeomorph_opens_minimalCouplingForm [I.Boundaryless] [J.Boundaryless]
    [CompactSpace Q] [T2Space M] [SecondCountableTopology M] (hθc : θ.IsClosed) :
    letI := i.symplecticNormalFiberBundle hi hn (m := ∞) ENat.coe_top_add_one.le
      ENat.coe_top_add_one.le hr
    letI := i.symplecticNormalVectorBundle hi hn (m := ∞) ENat.coe_top_add_one.le
      ENat.coe_top_add_one.le hr
    haveI := i.symplecticNormalContMDiffVectorBundle hi hn (m := ∞) ENat.coe_top_add_one.le
      ENat.coe_top_add_one.le hr
    ∀ (cov : CovariantDerivative I (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn)
      [CovariantDerivative.ContMDiffCovariantDerivative cov ∞],
      ∃ (U₀ : Opens M) (U₁ : Opens (TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn))
        (φ : U₀ ≃ₘ⟮J, I.prod 𝓘(ℝ, Fin r → ℝ)⟯ U₁),
        (∀ q, ∃ h : i q ∈ U₀,
          (φ ⟨i q, h⟩ : TotalSpace (Fin r → ℝ) fun q ↦ i.symplecticNormalSpace hθ q hn) =
            zeroSection (Fin r → ℝ) (fun q ↦ i.symplecticNormalSpace hθ q hn) q ∧
          ∀ v, mfderiv J (I.prod 𝓘(ℝ, Fin r → ℝ)) φ ⟨i q, h⟩ v =
            (Bundle.zeroSectionTangentEquiv (I := I) (F := Fin r → ℝ)
              (V := fun q ↦ i.symplecticNormalSpace hθ q hn) q).symm
              (symplecticTangentialPart θ i q v, i.symplecticNormalProjection hi q hn v)) ∧
        SmoothForm.mpullback φ φ.contMDiff
            (SmoothForm.mpullback (Subtype.val : U₁ → _) contMDiff_subtypeVal
              (cov.minimalCouplingForm (i.symplecticNormalSpaceFlat hθ · hn)
                (i.contMDiff_symplecticNormalSpaceFlat hi hn ENat.coe_top_add_one.le
            ENat.coe_top_add_one.le hr)
                (SmoothForm.mpullback i i.contMDiff θ))) =
          SmoothForm.mpullback (Subtype.val : U₀ → M) contMDiff_subtypeVal θ := by
  intro cov _
  have hm : (∞ : ℕ∞ω) + 1 ≤ ∞ := ENat.coe_top_add_one.le
  let := i.symplecticNormalFiberBundle hi hn hm hm hr
  let := i.symplecticNormalVectorBundle hi hn hm hm hr
  have := i.symplecticNormalContMDiffVectorBundle hi hn hm hm hr
  have : SecondCountableTopology Q := i.isEmbedding.secondCountableTopology
  set W : Q → Type _ := fun q ↦ i.symplecticNormalSpace hθ q hn
  have hg : ContMDiff I (I.prod 𝓘(ℝ, Fin r → ℝ)) ∞ (zeroSection (Fin r → ℝ) W) :=
    contMDiff_zeroSection ℝ W
  -- The prescribed differential along `i`: the splitting of `T_(i q) M` read at `0_q`.
  set e := fun q ↦ Bundle.zeroSectionTangentEquiv (I := I) (F := Fin r → ℝ) (V := W) q
  set A : ∀ q, TangentSpace J (i q) →L[ℝ]
      TangentSpace (I.prod 𝓘(ℝ, Fin r → ℝ)) (zeroSection (Fin r → ℝ) W q) := fun q ↦
    ((e q).symm : TangentSpace I q × W q →L[ℝ] _).comp
      ((symplecticTangentialPart θ i q).prod (i.symplecticNormalProjection hi q hn))
  have hA (q : Q) : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] E × (Fin r → ℝ)) ∞
      (inTangentCoordinates J (I.prod 𝓘(ℝ, Fin r → ℝ)) i (zeroSection (Fin r → ℝ) W) A q) q :=
    Bundle.Pullback.contMDiffAt_inCoordinates_of_contMDiffAt i
      (⟨zeroSection (Fin r → ℝ) W, hg.continuous⟩ : C(Q, TotalSpace (Fin r → ℝ) W)) (hg q) A
      fun _ ↦ contMDiff_zeroSectionTangentEquiv_symm_prod i hi hn hr _
  -- It extends the differential of the zero section along `i`.
  have hAi (q : Q) : (A q).comp (mfderiv I J i q) =
      mfderiv I (I.prod 𝓘(ℝ, Fin r → ℝ)) (zeroSection (Fin r → ℝ) W) q := by
    ext u : 1
    apply (e q).injective
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.prod_apply, symplecticTangentialPart_mfderiv i hi q hn,
      symplecticNormalProjection_mfderiv, Bundle.zeroSectionTangentEquiv_mfderiv_zeroSection]
  obtain ⟨U₀, U₁, φ, hφ, hpull⟩ := SmoothTwoForm.exists_diffeomorph_opens_mfderiv_eq i hg
    (Bundle.isSmoothEmbedding_zeroSection (I := I) (F := Fin r → ℝ) (n := ∞) W
      (by simp)).isEmbedding.isInducing hθc (fun q ↦ hθ.nondegenerate_bilinFormAt (i q))
    (cov.isClosed_minimalCouplingForm _ (hθc.mpullback _ _)) hA
    (fun q ↦ ContinuousLinearMap.isInvertible_equiv_comp.2
      (isInvertible_symplecticTangentialPart_prod_symplecticNormalProjection i hi hn q)) hAi
    (eval₂_minimalCouplingForm_zeroSectionTangentEquiv_symm_prod i hi hn hr cov)
  exact ⟨U₀, U₁, φ, hφ, hpull⟩

end Model

end TauCeti.SmoothEmbedding
