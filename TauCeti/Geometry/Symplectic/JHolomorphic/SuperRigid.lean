/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.SomewhereInjective
public import TauCeti.Geometry.Symplectic.JHolomorphic.ChernNumber
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Kernel
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.FirstChernClass
public import TauCeti.Geometry.Manifold.MFDeriv.InjectivePoint
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Kernel.Vanishing
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.MultipleCover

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

In real dimension four `N_(u ∘ φ)` is a complex line bundle, with first Chern number `deg φ` times
that of `N_u`, which is `c₁(u) - χ(S)` for an immersed `u`. For an immersed simple sphere with
`c₁(u) = 1`, for example an embedded sphere of self-intersection `-1`, the first Chern number of
`N_(u ∘ φ)` is therefore `-deg φ < 0`, so by the zero count for
solutions of a real Cauchy–Riemann equation on a line bundle the kernel vanishes
(`TauCeti.evalFundamentalClass_firstChernClass_generalizedNormal_comp`,
`TauCeti.generalizedNormalKernel_eq_bot_of_evalFundamentalClass_neg`), and `u` is super-rigid for
every `J` for which it is pseudoholomorphic.

## Main definitions

* `TauCeti.IsSuperRigid`: super-rigid closed curves.

## Main results

* `TauCeti.isSuperRigid_comp_diffeomorph_iff`, `TauCeti.isSuperRigid_diffeomorph_comp_iff`:
  invariance under source biholomorphisms and target diffeomorphisms.
* `TauCeti.isSuperRigid_iff_of_model`: super-rigidity does not depend on the complex model fibre
  of the tangent bundle of the target.
* `TauCeti.isSuperRigid_of_genus_eq_zero_of_curveChernNumber_eq_one` and its variant assuming
  instead that the generalized normal bundle has first Chern number `-1`: exceptional spheres in
  almost complex four-manifolds are super-rigid.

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

/-! ### Super-rigidity -/

omit [ConnectedSpace S] in
variable (J u) in
/-- A closed connected pseudoholomorphic curve `u : S → N` in an almost complex manifold `(N, J)`
is **super-rigid** when it is simple, an immersion, of virtual dimension `d₀(u) = 0`, and for
every closed connected Riemann surface `S'` and every finite holomorphic map `φ : S' → S` the
normal Cauchy–Riemann operator of `u ∘ φ` has trivial kernel on smooth sections. Simplicity is
stated as the existence of an injective point; for nonconstant closed curves this is equivalent to
not factoring through a finite holomorphic map of degree greater than one
(`TauCeti.isSomewhereInjective_iff_forall_degree_eq_one`). -/
structure IsSuperRigid [ConnectedSpace S] : Prop where
  /-- The curve is pseudoholomorphic. -/
  isPseudoholomorphic : IsPseudoholomorphic (ofComplexManifold ℂ S) J u
  /-- The curve is simple. -/
  isSomewhereInjective : IsSomewhereInjective 𝓘(ℝ, ℂ) I u
  /-- The curve is an immersion. -/
  injective_mfderiv : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I u x)
  /-- The curve has virtual dimension zero. -/
  curveUnmarkedVirtualDimension_eq_zero : curveUnmarkedVirtualDimension G J u = 0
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
theorem exists_apply_ne (h : IsSuperRigid G J u) : ∃ x₁ x₂, u x₁ ≠ u x₂ :=
  h.isSomewhereInjective.exists_apply_ne

/-- The normal operator of a super-rigid curve itself has trivial kernel: the case `φ = id`. -/
theorem generalizedNormalKernel_self_eq_bot (h : IsSuperRigid G J u) :
    generalizedNormalKernel h.isPseudoholomorphic h.exists_apply_ne = ⊥ := by
  have := infinite_of_nontrivial_model (E := ℂ) (X := S)
  let φ : FiniteHolomorphicMap S S :=
    (Diffeomorph.refl 𝓘(ℂ) S ∞).toFiniteHolomorphicMap (by simp)
  have hφ : ⇑φ = id := Diffeomorph.coe_toFiniteHolomorphicMap _ _
  have hu : u.comp (realContMDiffMap φ φ.holomorphic) = u :=
    ContMDiffMap.ext fun x ↦ by
      simp only [hφ, realContMDiffMap_id, ContMDiffMap.comp_apply, ContMDiffMap.id_apply]
  have hJφ := h.isPseudoholomorphic.comp_realContMDiffMap φ φ.holomorphic
  have hφne := exists_comp_finiteHolomorphicMap_ne h.exists_apply_ne φ
  exact (generalizedNormalKernel_eq_bot_congr hJφ hφne hu _ _).1
    (h.generalizedNormalKernel_eq_bot φ hJφ hφne)

/-- **Super-rigidity is invariant under biholomorphisms of the source.** -/
theorem comp_diffeomorph (h : IsSuperRigid G J u) (ψ : T ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) :
    IsSuperRigid G J
      (u.comp (realContMDiffMap ψ (ψ.contMDiff.mdifferentiable (by simp)))) := by
  have := infinite_of_nontrivial_model (E := ℂ) (X := T)
  have hψ := ψ.contMDiff.mdifferentiable (by simp)
  let Ψ : T ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S := ψ.restrictScalarsSelf ℝ
  have hΨ : ⇑(u.comp (realContMDiffMap ψ hψ)) = u ∘ Ψ := funext fun x ↦ by
    simp only [ContMDiffMap.comp_apply, coe_realContMDiffMap, Function.comp_apply, Ψ,
      Diffeomorph.coe_restrictScalarsSelf]
  refine ⟨h.isPseudoholomorphic.comp_realContMDiffMap ψ hψ,
    hΨ ▸ (Ψ.isSomewhereInjective_comp_diffeomorph_iff (by simp)).2 h.isSomewhereInjective,
    fun x ↦ ?_,
    (curveUnmarkedVirtualDimension_comp_diffeomorph G J ψ u).trans
      h.curveUnmarkedVirtualDimension_eq_zero,
    fun φ hJφ hφne ↦ ?_⟩
  · rw [hΨ]
    exact injective_mfderiv_comp (h.injective_mfderiv _)
      (Ψ.isInvertible_mfderiv (by simp)).injective
  · -- The multiple cover `(u ∘ ψ) ∘ φ` of `u ∘ ψ` is the multiple cover `u ∘ (ψ ∘ φ)` of `u`.
    let χ := (ψ.toFiniteHolomorphicMap (by simp)).comp φ
    have hχ : ⇑χ = ψ ∘ φ := funext fun x ↦ by simp [χ]
    have hu : (u.comp (realContMDiffMap ψ hψ)).comp (realContMDiffMap φ φ.holomorphic) =
        u.comp (realContMDiffMap χ χ.holomorphic) :=
      ContMDiffMap.ext fun x ↦ by
        simp only [hχ, ← realContMDiffMap_comp hψ φ.holomorphic, ContMDiffMap.comp_apply]
    exact (generalizedNormalKernel_eq_bot_congr hJφ hφne hu _ _).2
      (h.generalizedNormalKernel_eq_bot χ (hu ▸ hJφ) (hu ▸ hφne))

/-- **Super-rigidity is invariant under diffeomorphisms of the target** which intertwine the
almost complex structures. -/
theorem diffeomorph_comp (h : IsSuperRigid G J u) {Φ : N ≃ₘ⟮I, I'⟯ N'}
    (hΦ : IsPseudoholomorphic J J' Φ) :
    IsSuperRigid G' J' ((Φ : C^∞⟮I, N; I', N'⟯).comp u) := by
  have hΦu : ⇑((Φ : C^∞⟮I, N; I', N'⟯).comp u) = Φ ∘ u := by
    rw [ContMDiffMap.coe_comp, Diffeomorph.coe_coe]
  refine ⟨hΦu ▸ hΦ.comp h.isPseudoholomorphic,
    hΦu ▸ (Φ.isSomewhereInjective_diffeomorph_comp_iff (by simp)).2 h.isSomewhereInjective,
    fun x ↦ ?_,
    (curveUnmarkedVirtualDimension_comp_left G G' (Φ.coe_coe ▸ hΦ)
      (Φ.coe_coe ▸ Φ.isLocalDiffeomorph) u).trans
      h.curveUnmarkedVirtualDimension_eq_zero,
    fun φ hJφ hφne ↦ ?_⟩
  · rw [hΦu]
    exact injective_mfderiv_comp (Φ.isInvertible_mfderiv (by simp)).injective
      (h.injective_mfderiv x)
  · -- The multiple cover `(Φ ∘ u) ∘ φ` of `Φ ∘ u` is the composite `Φ ∘ (u ∘ φ)`.
    have hu : ((Φ : C^∞⟮I, N; I', N'⟯).comp u).comp (realContMDiffMap φ φ.holomorphic) =
        (Φ : C^∞⟮I, N; I', N'⟯).comp (u.comp (realContMDiffMap φ φ.holomorphic)) :=
      ContMDiffMap.ext fun x ↦ by simp only [ContMDiffMap.comp_apply]
    have hJu := h.isPseudoholomorphic.comp_realContMDiffMap φ φ.holomorphic
    have hne := exists_comp_finiteHolomorphicMap_ne h.exists_apply_ne φ
    exact (generalizedNormalKernel_eq_bot_congr hJφ hφne hu _ _).2
      ((generalizedNormalKernel_diffeomorph_comp_eq_bot_iff hJu hne hΦ (hu ▸ hJφ) (hu ▸ hφne)).2
        (h.generalizedNormalKernel_eq_bot φ hJu hne))

end IsSuperRigid

/-- **Super-rigidity and target diffeomorphisms.** For a diffeomorphism `Φ` intertwining the
almost complex structures, `Φ ∘ u` is super-rigid exactly when `u` is. -/
theorem isSuperRigid_diffeomorph_comp_iff {Φ : N ≃ₘ⟮I, I'⟯ N'}
    (hΦ : IsPseudoholomorphic J J' Φ) :
    IsSuperRigid G' J' ((Φ : C^∞⟮I, N; I', N'⟯).comp u) ↔ IsSuperRigid G J u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.diffeomorph_comp hΦ⟩
  have hu : (Φ.symm : C^∞⟮I', N'; I, N⟯).comp ((Φ : C^∞⟮I, N; I', N'⟯).comp u) = u :=
    ContMDiffMap.ext fun x ↦ by
      simp only [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, Diffeomorph.symm_apply_apply]
  exact hu ▸ h.diffeomorph_comp (G' := G) (hΦ.diffeomorph_symm (by simp))

/-- **Super-rigidity and source biholomorphisms.** For a biholomorphism `ψ`, `u ∘ ψ` is
super-rigid exactly when `u` is. -/
@[simp]
theorem isSuperRigid_comp_diffeomorph_iff (ψ : T ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S) :
    IsSuperRigid G J (u.comp (realContMDiffMap ψ (ψ.contMDiff.mdifferentiable (by simp)))) ↔
      IsSuperRigid G J u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_diffeomorph ψ⟩
  have hu : (u.comp (realContMDiffMap ψ (ψ.contMDiff.mdifferentiable (by simp)))).comp
      (realContMDiffMap ψ.symm (ψ.symm.contMDiff.mdifferentiable (by simp))) = u :=
    ContMDiffMap.ext fun x ↦ by
      simp only [ContMDiffMap.comp_apply, coe_realContMDiffMap, Diffeomorph.apply_symm_apply]
  exact hu ▸ h.comp_diffeomorph ψ.symm

/-- **Super-rigidity does not depend on the complex model fibre** of the tangent bundle of the
target. -/
theorem isSuperRigid_iff_of_model (G₁ : Type) [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [FiniteDimensional ℂ G₁] [Fact (finrank ℝ E = 2 * finrank ℂ G₁)] :
    IsSuperRigid G J u ↔ IsSuperRigid G₁ J u := by
  have hd := curveUnmarkedVirtualDimension_eq_of_model G J G₁ u
  exact ⟨fun h ↦ ⟨h.isPseudoholomorphic, h.isSomewhereInjective, h.injective_mfderiv,
      hd.symm.trans h.curveUnmarkedVirtualDimension_eq_zero, h.generalizedNormalKernel_eq_bot⟩,
    fun h ↦ ⟨h.isPseudoholomorphic, h.isSomewhereInjective, h.injective_mfderiv,
      hd.trans h.curveUnmarkedVirtualDimension_eq_zero, h.generalizedNormalKernel_eq_bot⟩⟩

/-! ### Curves of negative normal degree -/

variable [T2Space N] [SigmaCompactSpace N]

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
  · rw [curveUnmarkedVirtualDimension_def, hG, hg, hc]
    norm_num
  have : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
  have hne := hinj.exists_apply_ne
  refine generalizedNormalKernel_eq_bot_of_evalFundamentalClass_neg hE hJφ hφne ?_
  -- The first Chern number of `N_u` is `c₁(u) - χ(S) = -1`.
  have h :=
evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_generalizedNormal
      hJu hne ℂ G
  rw [← curveChernNumber_def, hc, (totalCriticalPointOrder_eq_zero_iff u.contMDiff hJu hne).2 himm,
    eulerChar_eq_two_sub_two_mul_genus S, hg] at h
  rw [evalFundamentalClass_firstChernClass_generalizedNormal_comp ℂ hJu hne φ]
  exact mul_neg_of_pos_of_neg (mod_cast RiemannSurface.degree_pos φ) (by push_cast at h; linarith)

/-- **Spheres of normal degree `-1` are super-rigid.** A simple immersed pseudoholomorphic sphere
in an almost complex four-manifold whose generalized normal bundle has first Chern number `-1`,
such as an embedded sphere of self-intersection `-1`, is super-rigid, for every almost complex
structure for which it is pseudoholomorphic. -/
theorem
isSuperRigid_of_genus_eq_zero_of_evalFundamentalClass_firstChernClass_generalizedNormal_eq_neg_one
    (hE : finrank ℝ E = 4) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hinj : IsSomewhereInjective 𝓘(ℝ, ℂ) I u)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) (hg : genus S = 0)
    (hc : letI := (generalizedNormalPrebundle hJu hinj.exists_apply_ne).totalSpaceTopology
      letI := (generalizedNormalPrebundle hJu hinj.exists_apply_ne).toFiberBundle
      letI := (generalizedNormalPrebundle hJu hinj.exists_apply_ne).toVectorBundle
      haveI : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
      ((complexHomologicalOrientation S).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
        (firstChernClass ℂ
          (generalizedNormalComplexStructure hJu hinj.exists_apply_ne).Fiber)).down = -1) :
    IsSuperRigid G J u := by
  have : Fact (finrank ℝ (Fin (finrank ℝ E - 2) → ℝ) = 2 * finrank ℂ ℂ) := ⟨by simp [hE]⟩
  refine isSuperRigid_of_genus_eq_zero_of_curveChernNumber_eq_one G hE hJu hinj himm hg ?_
  rw [curveChernNumber_def,
evalFundamentalClass_firstChernClass_eq_eulerChar_add_totalCriticalPointOrder_add_generalizedNormal
      hJu hinj.exists_apply_ne ℂ G, hc,
    (totalCriticalPointOrder_eq_zero_iff u.contMDiff hJu hinj.exists_apply_ne).2 himm,
    eulerChar_eq_two_sub_two_mul_genus S, hg]
  norm_num

end TauCeti
