/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.FirstChernClass
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact

/-!
# The exponential tube of the generalized normal bundle

Let `u : S → N` be a nonconstant smooth pseudoholomorphic curve from a connected Riemann surface to
a manifold with a smooth almost complex structure and a Riemannian metric, and let
`N_u = u^*TN ⧸ T_u` be its generalized normal bundle. The metric represents every normal class
`[v]` at `x` by the orthogonal vector `v^⊥ ∈ T_u(x)ᗮ`
(`TauCeti.generalizedTangentProdNormalEquiv`), and the exponential map of the metric gives a tube

`N_u → N`, `(x, [v]) ↦ exp_{u x} (v^⊥)`

(`TauCeti.generalizedNormalTube`), which is `u` on the zero section. For a smooth metric on a closed
manifold the tube is defined and smooth on all of `N_u`
(`TauCeti.contMDiff_generalizedNormalTube`).

On the zero section, `T N_u` is the sum of `TS` and `N_u`, and the differential of the tube is
`(a, [v]) ↦ du a + v^⊥` (`TauCeti.mfderiv_generalizedNormalTube_zeroSection_apply`). Where `u` is
immersed, `du` maps the tangent plane of `S` onto `T_u`, and this differential is an isomorphism. So
the tube of an immersed curve is a local homeomorphism along the zero section
(`TauCeti.isLocalHomeomorphOn_generalizedNormalTube`), although `u` may have double points and the
tube need not be injective on any neighbourhood of the zero section. For an embedded curve,
`TauCeti.SmoothEmbedding.tube` is an open embedding.

## Main definitions

* `TauCeti.generalizedNormalTube`: the exponential tube of the generalized normal bundle.

## Main results

* `TauCeti.contMDiff_generalizedNormalTube`: the tube is smooth.
* `TauCeti.mfderiv_generalizedNormalTube_zeroSection_apply`: its differential along the zero
  section.
* `TauCeti.injective_mfderiv_generalizedNormalTube_zeroSection`: the differential is injective at
  the zero vector over a regular point of the curve.
* `TauCeti.isLocalHomeomorphOn_generalizedNormalTube`: the tube of an immersed curve is a local
  homeomorphism along the zero section.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6.
* C. Wendl, *Automatic transversality and orbifolds of punctured holomorphic curves in dimension
  four*, Comment. Math. Helv. 85 (2010), Section 3.3 (the generalized normal bundle).
-/

public section

noncomputable section

open Bundle Module Set Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure TauCeti.Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [PreconnectedSpace S]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)]
  {J : SmoothAlmostComplexStructure I N} {u : C^∞⟮𝓘(ℝ, ℂ), S; I, N⟯}
  (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u) (hne : ∃ x₁ x₂, u x₁ ≠ u x₂)

/-- **The exponential tube of the generalized normal bundle.** A normal class `[v]` at `x` is sent
to `exp_{u x} (v^⊥)`, the exponential of its representative orthogonal to `T_u(x)`. -/
def generalizedNormalTube (q : TotalSpace (Fin (finrank ℝ E - 2) → ℝ)
    (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)) : N :=
  riemannianExp I N (u q.proj) (generalizedTangentProdNormalEquiv hJu hne q.proj (0, q.snd))

/-- The tube sends the class `ν` at `x` to the exponential of its orthogonal representative. -/
theorem generalizedNormalTube_mk (x : S)
    (ν : ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) :
    generalizedNormalTube hJu hne ⟨x, ν⟩ =
      riemannianExp I N (u x) (generalizedTangentProdNormalEquiv hJu hne x (0, ν)) :=
  (rfl)

/-- The tube restricts to the curve on the zero section. -/
@[simp]
theorem generalizedNormalTube_zeroSection (x : S) :
    generalizedNormalTube hJu hne (zeroSection (Fin (finrank ℝ E - 2) → ℝ)
      (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) x) = u x := by
  refine (generalizedNormalTube_mk hJu hne x 0).trans ?_
  rw [Prod.mk_zero_zero, map_zero, riemannianExp_zero]

omit [IsContMDiffRiemannianBundle I ∞ E (fun y : N ↦ TangentSpace I y)] in
/-- **Tangent and normal vectors are independent at a regular point**: the sum of the image of a
tangent vector `a` under the differential of the curve and of the orthogonal representative of a
normal class `ν` vanishes only for `a = 0` and `ν = 0`. -/
theorem mfderiv_apply_add_generalizedTangentProdNormalEquiv_eq_zero_iff {x : S}
    (hx : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) {a : TangentSpace 𝓘(ℝ, ℂ) x}
    {ν : ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x} :
    (mfderiv 𝓘(ℝ, ℂ) I u x a + generalizedTangentProdNormalEquiv hJu hne x (0, ν) :
      TangentSpace I (u x)) = 0 ↔ a = 0 ∧ ν = 0 := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  constructor
  swap
  · rintro ⟨rfl, rfl⟩
    rw [Prod.mk_zero_zero, map_zero, map_zero, add_zero]
  intro h
  have hx0 : mfderiv 𝓘(ℝ, ℂ) I u x ≠ 0 := fun h0 ↦ one_ne_zero (α := ℂ)
    (hx ((congr($h0 (1 : ℂ))).trans (congr($h0 (0 : ℂ))).symm))
  -- `du a` lies in `T_u(x)`, so the sum is the image of `(du a, ν)` by the splitting.
  let b : generalizedTangentSubbundle I u x := ⟨mfderiv 𝓘(ℝ, ℂ) I u x a,
    (generalizedTangentSpace_eq_range_mfderiv ((u.contMDiff x).of_le (by simp)) hx0).ge ⟨a, rfl⟩⟩
  have hb := generalizedTangentProdNormalEquiv_apply_mk hJu hne x b 0
  rw [Submodule.Quotient.mk_zero, map_zero, add_zero] at hb
  have hs := map_add (generalizedTangentProdNormalEquiv hJu hne x) (b, 0) (0, ν)
  rw [Prod.mk_add_mk, add_zero, zero_add, hb] at hs
  obtain ⟨hb0, hν⟩ := Prod.mk.inj
    ((map_eq_zero_iff _ (generalizedTangentProdNormalEquiv hJu hne x).injective).1 (hs.trans h))
  exact ⟨(map_eq_zero_iff _ hx).1 (congrArg Subtype.val hb0), hν⟩

variable [T2Space N] [CompactSpace N]

/-- **The tube is smooth**, for a smooth metric on a closed manifold. -/
theorem contMDiff_generalizedNormalTube :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ)) I ∞
      (generalizedNormalTube hJu hne) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  have h : ContMDiff I.tangent I ∞
      (fun z : TangentBundle I N ↦ riemannianExp I N z.proj z.snd) :=
    contMDiffOn_univ.1 (contMDiffOn_riemannianExp_tangentBundle.mono fun z _ ↦ by simp)
  exact h.comp (contMDiff_generalizedTangentProdNormalEquiv_zero hJu hne le_rfl)

/-- **The differential of the tube along the zero section** is the sum of the differential of the
curve and of the orthogonal representatives of normal classes. -/
theorem mfderiv_generalizedNormalTube_zeroSection_apply (x : S) (a : TangentSpace 𝓘(ℝ, ℂ) x)
    (ν : ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ)) I (generalizedNormalTube hJu hne)
        (zeroSection (Fin (finrank ℝ E - 2) → ℝ)
          (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) x)
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ)) x).symm (a, ν)) : E) =
      (mfderiv 𝓘(ℝ, ℂ) I u x a + generalizedTangentProdNormalEquiv hJu hne x (0, ν) : E) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let F := Fin (finrank ℝ E - 2) → ℝ
  let V : S → Type _ := fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x
  have hd : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) I (generalizedNormalTube hJu hne)
      (zeroSection F V x) := (contMDiff_generalizedNormalTube hJu hne).mdifferentiable (by simp) _
  rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_eq, map_add]
  refine congrArg₂ (· + · : E → E → E) ?_ ?_
  · have h := mfderiv_comp_apply x hd (mdifferentiableAt_zeroSection ℝ _) a
    rw [show generalizedNormalTube hJu hne ∘ zeroSection F V = u from
      funext (generalizedNormalTube_zeroSection hJu hne)] at h
    exact h.symm
  · rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_inr]
    let line : ℝ → TotalSpace F V := fun t ↦ ⟨x, t • ν⟩
    have hl : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, F)) 1 line :=
      contMDiff_id.smul_totalSpace (contMDiff_const (c := (⟨x, ν⟩ : TotalSpace F V)))
    have h := mfderiv_comp_apply_of_eq (0 : ℝ) hd (hl.mdifferentiableAt one_ne_zero)
      (by simp [line, zeroSection]) (1 : ℝ)
    set w := generalizedTangentProdNormalEquiv hJu hne x (0, ν)
    have hfun : generalizedNormalTube hJu hne ∘ line = fun t ↦ riemannianExp I N (u x) (t • w) :=
      funext fun t ↦ by
        rw [Function.comp_apply, generalizedNormalTube_mk, ← map_smul, Prod.smul_mk, smul_zero]
    rw [hfun] at h
    have hv := curveVelocity_riemannianExp_smul_zero (u x) w
    rw [← curveVelocityWithin_univ, curveVelocityWithin_apply, mfderivWithin_univ] at hv
    exact h.symm.trans hv

/-- **The tube of a curve is an immersion along the zero section at the regular points of the
curve.** -/
theorem injective_mfderiv_generalizedNormalTube_zeroSection {x : S}
    (hx : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    letI := (generalizedNormalPrebundle hJu hne).toVectorBundle
    Function.Injective
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (finrank ℝ E - 2) → ℝ)) I (generalizedNormalTube hJu hne)
        (zeroSection (Fin (finrank ℝ E - 2) → ℝ)
          (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x) x)) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  obtain ⟨⟨a, ν⟩, rfl⟩ := (TauCeti.Bundle.zeroSectionTangentEquiv (I := 𝓘(ℝ, ℂ))
    (F := Fin (finrank ℝ E - 2) → ℝ)
    (V := fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x)
    x).symm.surjective w
  have h := (mfderiv_generalizedNormalTube_zeroSection_apply hJu hne x a ν).symm.trans hw
  obtain ⟨rfl, rfl⟩ :=
    (mfderiv_apply_add_generalizedTangentProdNormalEquiv_eq_zero_iff hJu hne hx).1 h
  exact map_zero _

/-- **The tube of an immersed curve is a local homeomorphism along the zero section.** -/
theorem isLocalHomeomorphOn_generalizedNormalTube
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I u x)) :
    letI := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
    letI := (generalizedNormalPrebundle hJu hne).toFiberBundle
    IsLocalHomeomorphOn (generalizedNormalTube hJu hne)
      (range (zeroSection (Fin (finrank ℝ E - 2) → ℝ)
        (fun x ↦ ((u : S → N) *ᵖ (TangentSpace I)) x ⧸ generalizedTangentSpace I u x))) := by
  let := (generalizedNormalPrebundle hJu hne).totalSpaceTopology
  let := (generalizedNormalPrebundle hJu hne).toFiberBundle
  let := (generalizedNormalPrebundle hJu hne).toVectorBundle
  let := contMDiffVectorBundle_generalizedNormalPrebundle hJu hne
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := .restrictScalars ℝ (𝕜' := ℂ) inferInstance
  rintro _ ⟨x, rfl⟩
  have h := isLocalDiffeomorphAt_of_injective_mfderiv
    (contMDiff_generalizedNormalTube hJu hne).contMDiffOn isOpen_univ (mem_univ _)
    BoundarylessManifold.isInteriorPoint (by simp)
    (injective_mfderiv_generalizedNormalTube_zeroSection hJu hne (himm x)) (by
      have := card_add_card_generalizedNormal hJu hne
      simp only [Fintype.card_fin] at this
      rw [finrank_prod, Complex.finrank_real_complex, finrank_fin_fun, this])
  exact IsLocalDiffeomorphOn.isLocalHomeomorphOn (s := {_}) (by rintro ⟨_, rfl⟩; exact h) _ rfl

end TauCeti
