/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.ChernNumber
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Kernel
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.FirstChernClass
public import TauCeti.Geometry.Manifold.MFDeriv.InjectivePoint
import TauCeti.Analysis.Complex.RiemannSurface.Branch.EulerCharacteristic
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.Diffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroCount

/-!
# Super-rigid pseudoholomorphic curves

Let `u : S → N` be a closed connected curve in an almost complex manifold `(N, J)`,
pseudoholomorphic for the complex structure of `S`. It is **super-rigid**
(`TauCeti.IsSuperRigid`) when it is simple, an immersion, of virtual dimension `d₀(u) = 0`, and
for every closed connected Riemann surface `S'` and every finite holomorphic map `φ : S' → S` the
normal Cauchy–Riemann operator of the multiple cover `u ∘ φ` has trivial kernel
(`TauCeti.generalizedNormalKernel`). The normal bundle of `u ∘ φ` is its
generalized normal bundle `N_(u ∘ φ)`, which is defined also at the branch points of `φ`.

Super-rigidity is invariant under biholomorphisms of the source, since the multiple covers of
`u ∘ ψ` are multiple covers of `u`, and under diffeomorphisms of the target intertwining the almost
complex structures, since those identify the kernels of the normal operators.

In real dimension four `N_(u ∘ φ)` is a complex line bundle, and for an immersed `u` it has first
Chern number `deg φ · (c₁(u) - χ(S))`. For an immersed simple sphere with `c₁(u) = 1`, for example
an embedded sphere of self-intersection `-1`, this is `-deg φ < 0`, so by the zero count for
solutions of a real Cauchy–Riemann equation on a line bundle the kernel vanishes, and `u` is
super-rigid for every `J` for which it is pseudoholomorphic.

## Main definitions

* `TauCeti.IsSuperRigid`: super-rigid closed curves.

## Main results

* `TauCeti.isSuperRigid_comp_diffeomorph_iff`, `TauCeti.isSuperRigid_diffeomorph_comp_iff`:
  invariance under source biholomorphisms and target diffeomorphisms.
* `TauCeti.evalFundamentalClass_firstChernClass_generalizedNormal_comp`: the first Chern number of
  the generalized normal bundle of a multiple cover of an immersed curve.
* `TauCeti.generalizedNormalKernel_eq_bot_of_evalFundamentalClass_neg`: the normal kernel of a
  curve in a four-manifold vanishes in negative normal degree.
* `TauCeti.isSuperRigid_of_genus_eq_zero_of_curveChernNumber_eq_one`,
  `TauCeti.isSuperRigid_of_injective_of_evalFundamentalClass_generalizedNormal`: exceptional
  spheres in almost complex four-manifolds are super-rigid.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), Definition 2.3 (numbering of arXiv:1609.09867v7).
-/

public section

noncomputable section

open Bundle Module Function
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open RiemannSurface SmoothAlmostComplexStructure

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ∞ T]
  [T2Space T] [CompactSpace T] [ConnectedSpace T]
  {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {E' H' N' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N']
  (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E' = 2 * finrank ℂ G')]
  {J : SmoothAlmostComplexStructure I N} {J' : SmoothAlmostComplexStructure I' N'}
  {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}

/-! ### Multiple covers -/

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] [T2Space T] [CompactSpace T]
  [ConnectedSpace T] [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The composite of a pseudoholomorphic curve with a holomorphic map is pseudoholomorphic. -/
theorem IsPseudoholomorphic.comp_realContMDiffMap
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (φ : T → S)
    (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) :
    IsPseudoholomorphic (ofComplexManifold ℂ T) J (u.comp (realContMDiffMap φ hφ)) :=
  hJu.comp (isPseudoholomorphic_realContMDiffMap φ hφ)

omit [CompactSpace S] [T2Space T] [ConnectedSpace T] [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsManifold I ∞ N] in
/-- A nonconstant curve composed with a finite holomorphic map is nonconstant. -/
theorem exists_comp_finiteHolomorphicMap_ne (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (φ : FiniteHolomorphicMap T S) :
    ∃ x₁ x₂, u.comp (realContMDiffMap φ φ.holomorphic) x₁ ≠
      u.comp (realContMDiffMap φ φ.holomorphic) x₂ := by
  obtain ⟨x₁, x₂, h⟩ := hne
  obtain ⟨y₁, rfl⟩ := φ.surjective x₁
  obtain ⟨y₂, rfl⟩ := φ.surjective x₂
  exact ⟨y₁, y₂, h⟩

/-! ### Super-rigidity -/

omit [ConnectedSpace S] in
variable (J u) in
/-- A closed connected pseudoholomorphic curve `u : S → N` in an almost complex manifold `(N, J)`
is **super-rigid** when it is simple, an immersion, of virtual dimension `d₀(u) = 0`, and for
every closed connected Riemann surface `S'` and every finite holomorphic map `φ : S' → S` the
normal Cauchy–Riemann operator of `u ∘ φ` has trivial kernel on smooth sections. Simplicity is
stated as the existence of an injective point; for closed curves this is equivalent to not
factoring through a branched cover of degree greater than one
(`TauCeti.isSomewhereInjective_iff_forall_germFactorsThrough_imp_eq`). -/
structure IsSuperRigid [ConnectedSpace S] : Prop where
  /-- The curve is pseudoholomorphic. -/
  isPseudoholomorphic : IsPseudoholomorphic (ofComplexManifold ℂ S) J u
  /-- The curve is simple. -/
  isSomewhereInjective : IsSomewhereInjective 𝓘(ℝ, ℂ) I u
  /-- The curve is an immersion. -/
  injective_mfderiv : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I u x)
  /-- The curve has virtual dimension zero. -/
  curveVirtualDimension_eq_zero : curveVirtualDimension G J u = 0
  /-- The normal operator of every multiple cover of the curve is injective. -/
  generalizedNormalKernel_eq_bot : ∀ {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [IsManifold 𝓘(ℂ) ∞ S'] [T2Space S'] [CompactSpace S'] [ConnectedSpace S']
    (φ : FiniteHolomorphicMap S' S)
    (hJφ : IsPseudoholomorphic (ofComplexManifold ℂ S') J
      (u.comp (realContMDiffMap φ φ.holomorphic)))
    (hφne : ∃ x₁ x₂, u.comp (realContMDiffMap φ φ.holomorphic) x₁ ≠
      u.comp (realContMDiffMap φ φ.holomorphic) x₂),
    generalizedNormalKernel hJφ hφne = ⊥

namespace IsSuperRigid

variable {G G'}

/-- A super-rigid curve is nonconstant. -/
theorem nonconstant (h : IsSuperRigid G J u) : ∃ x₁ x₂, u x₁ ≠ u x₂ := by
  obtain ⟨x, hx⟩ := isSomewhereInjective_iff.1 h.isSomewhereInjective
  have := infinite_of_nontrivial_model (E := ℂ) (X := S)
  obtain ⟨y, hy⟩ := exists_ne x
  exact ⟨y, x, hx.apply_ne hy⟩

/-- The normal operator of a super-rigid curve itself has trivial kernel: the case `φ = id`. -/
theorem generalizedNormalKernel_self_eq_bot (h : IsSuperRigid G J u)
    (hne : ∃ x₁ x₂, u x₁ ≠ u x₂) :
    generalizedNormalKernel h.isPseudoholomorphic hne = ⊥ := by
  have := infinite_of_nontrivial_model (E := ℂ) (X := S)
  let φ : FiniteHolomorphicMap S S :=
    (Diffeomorph.refl 𝓘(ℂ) S ∞).toFiniteHolomorphicMap (by simp)
  have hφ : ⇑φ = id := Diffeomorph.coe_toFiniteHolomorphicMap _ _
  have hu : u.comp (realContMDiffMap φ φ.holomorphic) = u :=
    ContMDiffMap.ext fun x ↦ congrArg u (congrFun hφ x)
  have hJφ := h.isPseudoholomorphic.comp_realContMDiffMap φ φ.holomorphic
  have hφne := exists_comp_finiteHolomorphicMap_ne hne φ
  exact (generalizedNormalKernel_eq_bot_congr hJφ hφne hu _ _).1
    (h.generalizedNormalKernel_eq_bot φ hJφ hφne)

/-- **Super-rigidity is invariant under biholomorphisms of the source.** -/
theorem comp_diffeomorph (h : IsSuperRigid G J u) (ψ : T ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) :
    IsSuperRigid G J
      (u.comp (realContMDiffMap ψ (ψ.contMDiff.mdifferentiable (by simp)))) := by
  have := infinite_of_nontrivial_model (E := ℂ) (X := T)
  have hψ := ψ.contMDiff.mdifferentiable (by simp)
  let Ψ : T ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S := ψ.restrictScalarsSelf ℝ
  have hΨ : ⇑(u.comp (realContMDiffMap ψ hψ)) = u ∘ Ψ :=
    congrArg (u ∘ ·) (ψ.coe_restrictScalarsSelf (𝕜 := ℝ)).symm
  refine ⟨h.isPseudoholomorphic.comp_realContMDiffMap ψ hψ,
    hΨ ▸ (Ψ.isSomewhereInjective_comp_diffeomorph_iff (by simp)).2 h.isSomewhereInjective,
    fun x ↦ ?_,
    (curveVirtualDimension_comp_diffeomorph G J ψ u).trans h.curveVirtualDimension_eq_zero,
    fun φ hJφ hφne ↦ ?_⟩
  · have hc := mfderiv_comp x (u.contMDiff.mdifferentiable (by simp) (Ψ x))
      (Ψ.contMDiff.mdifferentiable (by simp) x)
    rw [hΨ]
    refine (congrArg (fun L : ℂ →L[ℝ] E ↦ Injective L) hc).mpr ?_
    exact (h.injective_mfderiv _).comp (Ψ.isInvertible_mfderiv (by simp)).injective
  · -- The multiple cover `(u ∘ ψ) ∘ φ` of `u ∘ ψ` is the multiple cover `u ∘ (ψ ∘ φ)` of `u`.
    let χ := (ψ.toFiniteHolomorphicMap (by simp)).comp φ
    have hu : (u.comp (realContMDiffMap ψ hψ)).comp (realContMDiffMap φ φ.holomorphic) =
        u.comp (realContMDiffMap χ χ.holomorphic) :=
      ContMDiffMap.ext fun x ↦ congrArg u (by simp [χ])
    exact (generalizedNormalKernel_eq_bot_congr hJφ hφne hu _ _).2
      (h.generalizedNormalKernel_eq_bot χ (hu ▸ hJφ) (hu ▸ hφne))

/-- **Super-rigidity is invariant under diffeomorphisms of the target** which intertwine the
almost complex structures. -/
theorem diffeomorph_comp (h : IsSuperRigid G J u) {Φ : N ≃ₘ⟮I, I'⟯ N'}
    (hΦ : IsPseudoholomorphic J J' Φ) :
    IsSuperRigid G' J' ((Φ : C^∞⟮I, N; I', N'⟯).comp u) := by
  refine ⟨hΦ.comp h.isPseudoholomorphic,
    (Φ.isSomewhereInjective_diffeomorph_comp_iff (by simp)).2 h.isSomewhereInjective, fun x ↦ ?_,
    (curveVirtualDimension_diffeomorph_comp G G' hΦ u).trans h.curveVirtualDimension_eq_zero,
    fun φ hJφ hφne ↦ ?_⟩
  · have hc := mfderiv_comp x (Φ.contMDiff.mdifferentiable (by simp) (u x))
      (u.contMDiff.mdifferentiable (by simp) x)
    refine (congrArg (fun L : ℂ →L[ℝ] E' ↦ Injective L) hc).mpr ?_
    exact (Φ.isInvertible_mfderiv (by simp)).injective.comp (h.injective_mfderiv x)
  · have hJu := h.isPseudoholomorphic.comp_realContMDiffMap φ φ.holomorphic
    have hne := exists_comp_finiteHolomorphicMap_ne h.nonconstant φ
    exact (generalizedNormalKernel_diffeomorph_comp_eq_bot_iff hJu hne hΦ hJφ hφne).2
      (h.generalizedNormalKernel_eq_bot φ hJu hne)

end IsSuperRigid

/-- **Super-rigidity and target diffeomorphisms.** For a diffeomorphism `Φ` intertwining the
almost complex structures, `Φ ∘ u` is super-rigid exactly when `u` is. -/
theorem isSuperRigid_diffeomorph_comp_iff {Φ : N ≃ₘ⟮I, I'⟯ N'}
    (hΦ : IsPseudoholomorphic J J' Φ) :
    IsSuperRigid G' J' ((Φ : C^∞⟮I, N; I', N'⟯).comp u) ↔ IsSuperRigid G J u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.diffeomorph_comp hΦ⟩
  have hu : (Φ.symm : C^∞⟮I', N'; I, N⟯).comp ((Φ : C^∞⟮I, N; I', N'⟯).comp u) = u :=
    ContMDiffMap.ext fun x ↦ Φ.symm_apply_apply (u x)
  exact hu ▸ h.diffeomorph_comp (G' := G) hΦ.diffeomorph_symm

/-- **Super-rigidity and source biholomorphisms.** For a biholomorphism `ψ`, `u ∘ ψ` is
super-rigid exactly when `u` is. -/
theorem isSuperRigid_comp_diffeomorph_iff (ψ : T ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) :
    IsSuperRigid G J (u.comp (realContMDiffMap ψ (ψ.contMDiff.mdifferentiable (by simp)))) ↔
      IsSuperRigid G J u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_diffeomorph ψ⟩
  have hu : (u.comp (realContMDiffMap ψ (ψ.contMDiff.mdifferentiable (by simp)))).comp
      (realContMDiffMap ψ.symm (ψ.symm.contMDiff.mdifferentiable (by simp))) = u :=
    ContMDiffMap.ext fun x ↦ congrArg u (ψ.apply_symm_apply x)
  exact hu ▸ h.comp_diffeomorph ψ.symm

/-! ### Curves of negative normal degree -/

variable [T2Space N] [SigmaCompactSpace N]

/-- **The normal degree of a multiple cover.** Let `u` be an immersed closed curve and `φ` a
finite holomorphic map onto its domain. The first Chern number of the generalized normal bundle of
`u ∘ φ` is `deg φ` times `c₁(u) - χ(S)`, the first Chern number of the normal bundle of `u`. -/
theorem evalFundamentalClass_firstChernClass_generalizedNormal_comp
    (G₂ : Type) [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
    [Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ G₂)]
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) (φ : FiniteHolomorphicMap T S)
    (hJφ : IsPseudoholomorphic (ofComplexManifold ℂ T) J
      (u.comp (realContMDiffMap φ φ.holomorphic)))
    (hφne : ∃ x₁ x₂, u.comp (realContMDiffMap φ φ.holomorphic) x₁ ≠
      u.comp (realContMDiffMap φ φ.holomorphic) x₂) :
    letI := (generalizedNormalPrebundle hJφ hφne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJφ hφne).toFiberBundle
    letI := (generalizedNormalPrebundle hJφ hφne).toVectorBundle
    ((complexHomologicalOrientation T).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id T)
        (firstChernClass G₂ (generalizedNormalComplexStructure hJφ hφne).Fiber)).down =
      RiemannSurface.degree φ * (curveChernNumber G J u - eulerChar S) := by
  have h :=
evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_generalizedNormal
      hJφ hφne G₂ G
  have hZ : totalCriticalPointOrder I (u.comp (realContMDiffMap φ φ.holomorphic)) =
      ramificationDegree φ := by
    rw [totalCriticalPointOrder_def, ramificationDegree_def]
    refine finsum_congr fun x ↦ ?_
    have hx := criticalPointOrder_comp u.contMDiff hJu hne (φ := φ) (x := x)
      (.of_forall fun y ↦ φ.holomorphic y)
    rw [(criticalPointOrder_eq_zero_iff u.contMDiff hJu hne _).2 (himm _), mul_zero, add_zero] at hx
    exact hx
  rw [hZ, ← curveChernNumber_def, curveChernNumber_comp_finiteHolomorphicMap,
    φ.eulerChar_eq_degree_mul_eulerChar_sub_ramificationDegree] at h
  linear_combination -h

omit [T2Space N] [SigmaCompactSpace N] in
/-- **The normal kernel vanishes in negative degree.** If the generalized normal bundle `N_u` is a
complex line bundle and `c₁(N_u)[S] < 0`, then `ker D_u^N = 0`. -/
theorem generalizedNormalKernel_eq_bot_of_evalFundamentalClass_neg (hE : finrank ℝ E = 4)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (hneg : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      haveI : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass ℂ (generalizedNormalComplexStructure hJu hne).Fiber)).down < 0) :
    generalizedNormalKernel hJu hne = ⊥ := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  have : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
  let K := generalizedNormalComplexStructure hJu hne
  let := VectorBundle.restrictScalars ℝ ℂ ℂ K.Fiber
  have := contMDiffVectorBundle_generalizedNormalPrebundle hJu hne
  have hJN := contMDiff_generalizedNormalComplexStructure hJu hne
  have := K.contMDiffVectorBundle_fiber ℂ hJN
  refine (Submodule.eq_bot_iff _).2 fun ν hν ↦ ?_
  obtain ⟨hs, hD⟩ := (mem_generalizedNormalKernel_iff hJu hne).1 hν
  have hν' : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun x ↦ TotalSpace.mk' ℂ (E := K.Fiber) x (ν x)) := by
    refine (K.contMDiff_section_fiberEquiv_symm ℂ hJN hs).congr fun x ↦ ?_
    exact congrArg (TotalSpace.mk' ℂ x) ((K.fiberEquiv x).symm_apply_apply (ν x)).symm
  rw [firstChernClass_eq_lineFirstChernClass (finrank_self ℂ), lineFirstChernClass_def] at hneg
  exact IsRealCauchyRiemannOperator.eq_zero_of_evalFundamentalClass_complexEulerClass_neg
    (isRealCauchyRiemannOperator_generalizedNormalCauchyRiemannOperator hJu hne ℂ)
    (contMDiffCovariantDerivativeOn_generalizedNormalCauchyRiemannOperator hJu hne ℂ) hneg
    (hν'.of_le (by simp)) hD

/-- **Exceptional spheres are super-rigid.** A simple immersed pseudoholomorphic sphere in an
almost complex four-manifold with Chern number `1`, such as an embedded sphere of self-intersection
`-1`, is super-rigid, for every almost complex structure for which it is pseudoholomorphic: the
normal bundle of a `d`-fold multiple cover has degree `-d < 0`. -/
theorem isSuperRigid_of_genus_eq_zero_of_curveChernNumber_eq_one (hE : finrank ℝ E = 4)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hinj : IsSomewhereInjective 𝓘(ℝ, ℂ) I u) (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I u x))
    (hg : genus S = 0) (hc : curveChernNumber G J u = 1) : IsSuperRigid G J u := by
  have hG : finrank ℂ G = 2 := by
    have h : finrank ℝ E = 2 * finrank ℂ G := Fact.out
    omega
  refine ⟨hJu, hinj, himm, ?_, fun {S'} _ _ _ _ _ _ φ hJφ hφne ↦ ?_⟩
  · rw [curveVirtualDimension_def, hG, hg, hc]
    norm_num
  have : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
  have hne : ∃ x₁ x₂, u x₁ ≠ u x₂ := by
    obtain ⟨x₁, x₂, h⟩ := hφne
    exact ⟨φ x₁, φ x₂, h⟩
  refine generalizedNormalKernel_eq_bot_of_evalFundamentalClass_neg hE hJφ hφne ?_
  rw [evalFundamentalClass_firstChernClass_generalizedNormal_comp G ℂ hJu hne himm φ, hc,
    eulerChar_eq_two_sub_two_mul_genus S, hg]
  have := RiemannSurface.degree_pos φ
  push_cast
  omega

/-- **Embedded spheres of normal degree `-1` are super-rigid.** An injective immersed
pseudoholomorphic sphere in an almost complex four-manifold whose normal bundle has first Chern
number `-1` is super-rigid, for every almost complex structure for which it is
pseudoholomorphic. -/
theorem isSuperRigid_of_injective_of_evalFundamentalClass_generalizedNormal (hE : finrank ℝ E = 4)
    (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)
    (hinj : Injective u) (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) (hg : genus S = 0)
    (hc : letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
      haveI : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass ℂ (generalizedNormalComplexStructure hJu hne).Fiber)).down = -1) :
    IsSuperRigid G J u := by
  have : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  refine isSuperRigid_of_genus_eq_zero_of_curveChernNumber_eq_one G hE hJu
    (hinj.isInjectivePoint_iff.2 (himm x)).isSomewhereInjective himm hg ?_
  rw [curveChernNumber_def,
evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_generalizedNormal
      hJu hne ℂ G, hc, (totalCriticalPointOrder_eq_zero_iff u.contMDiff hJu hne).2 himm,
    eulerChar_eq_two_sub_two_mul_genus S, hg]
  norm_num

end TauCeti
