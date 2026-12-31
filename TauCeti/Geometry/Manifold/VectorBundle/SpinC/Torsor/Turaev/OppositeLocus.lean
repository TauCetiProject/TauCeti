/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.IntCohomology
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Torsor.Turaev
public import TauCeti.Geometry.Symplectic.Manifold.KroneckerCharge.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.TwistSection
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Orientation

/-!
# The difference of two classes of vector fields is dual to the locus where they are opposite

Let `E` be an oriented rank-three vector bundle with fibre metrics over a closed oriented
three-manifold `M`, such as its tangent bundle, and let `V` and `W` be nowhere vanishing continuous
sections of `E`. Their classes differ by a class `[W] - [V] ∈ H²(M; ℤ)`
(`TauCeti.VectorFieldClass.addTorsor`). This file computes its Poincaré dual in `H₁(M; ℤ)`, when the
set of points where `W` is a negative multiple of `V` lies on finitely many closed curves `f i`: it
is the cycle of these curves, weighted by the local degrees of `W` at the direction `-V`,

`PD([W] - [V]) = ε ∑ i, dᵢ • (f i)_* i^![M]_ℤ`

(`TauCeti.VectorFieldClass.intCohomologyPoincareDualEquiv_vsub_eq_sum`). Here
`ε = TauCeti.circleBundleTransitionSign` is the universal sign relating the transition classes of
circle bundles, through which `H²(M; ℤ)` acts, to first Chern classes. The class
`i^![M]_ℤ ∈ H₁(S i; ℤ)` is the image of the fundamental class of `M` under the shriek map of a tube
around the curve, on an oriented plane bundle. When the curve is a closed oriented one-manifold, it
is the fundamental class up to a sign, so that `PD([W] - [V])` is a signed sum of the classes of the
curves with multiplicities `dᵢ`
(`TauCeti.VectorFieldClass.exists_intCohomologyPoincareDualEquiv_vsub_eq_sum`).

**The local degree.** Along a normal disc of the curve `f i`, on which `W` is nowhere a positive
multiple of `V`, take a positively oriented orthonormal frame `(b₀, b₁, b₂)` of `E` with
`b₀ = V / ‖V‖`, and write `W = w₀ b₀ + w₁ b₁ + w₂ b₂`. The complex function `w₁ - i w₂` vanishes on
the disc only where `W` is opposite to `V`, so at most at the centre, and `dᵢ` is its number of
zeros counted with multiplicity (`ContinuousMap.zeroCharge`). When `W` is opposite to `V` along the
curve and transverse to it, this is `1` or `-1`.

**Method.** Let `𝔰(V)` be the `Spinᶜ` structure of `V`, and `Q` a principal circle bundle with
`𝔰(V) ⊗ Q ≅ 𝔰(W)`. Then `W` is the vector field of a spinor field of `𝔰(V) ⊗ Q`, which gives a
section of the line `Q ×_{U(1)} ℂ` with zeros where `W` is opposite to `V`
(`TauCeti.SpinCStructure.planeFieldTwistSection`). The formula is the Poincaré duality between the
first Chern class of the line and the zeros of a section
(`TauCeti.poincareDualEquiv_uliftIntegralCohomologyEquiv_lineFirstChernClass`).

## Main results

* `TauCeti.VectorFieldClass.exists_section_uliftIntCohomologyIso_inv_vsub_eq`: the difference class
  is, up to the universal sign, the first Chern class of a line with a section vanishing exactly on
  the opposite locus.
* `TauCeti.SpinCStructure.sectionZeroCharge_planeFieldTwistSection`: the number of zeros of the
  section of the twisting line on a disc is that of `w₁ - i w₂`.
* `TauCeti.VectorFieldClass.intCohomologyPoincareDualEquiv_vsub_eq_sum`: the Poincaré dual of the
  difference class is the weighted cycle of the opposite locus.
* `TauCeti.VectorFieldClass.exists_intCohomologyPoincareDualEquiv_vsub_eq_sum`: the same in terms of
  fundamental classes of the curves, up to a sign for each curve.

## References

* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6 and Lemma 2.19.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Module MonoidalCategory Set Topology
open scoped Complex.UnitDisc ContDiff Manifold

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The direction of a vector lies on the same rays as the vector. -/
private theorem sameRay_normalize_left_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {v w : G} : SameRay ℝ (NormedSpace.normalize v) w ↔ SameRay ℝ v w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.nonneg_smul_left (inv_nonneg.2 (norm_nonneg v))⟩
  have := h.nonneg_smul_left (norm_nonneg v)
  rwa [NormedSpace.norm_smul_normalize] at this

/-! ### Zeros of the section of the twisting line on discs -/

namespace SpinCStructure

open OrthonormalFrameBundle

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {R : ∀ x, E x}
  (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
  (hF : finrank ℝ F = 3)
  {Q : X → Type} [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
  {φ : ∀ x, ((planeFieldSpinCStructure s o hR hR₁ hF).twist Q).ThreeSpinorBundle x}

/-- **The zeros of the section of the twisting line on a disc.** Let `f` be a continuous family of
positively oriented orthonormal frames of `E` along a disc `σ`, with `f(e₀) = R`, and suppose that
the vector field `W = w₀ f(e₀) + w₁ f(e₁) + w₂ f(e₂)` of the spinor field `φ` is nowhere on the disc
a nonnegative multiple of `R`. Then the section of the twisting line given by `φ` has as many zeros
on the disc, counted with multiplicity, as the function `w₁ - i w₂`. -/
theorem sectionZeroCharge_planeFieldTwistSection
    (hφ : Continuous fun x ↦ (⟨x, φ x⟩ : TotalSpace ThreeSpinor
      ((planeFieldSpinCStructure s o hR hR₁ hF).twist Q).ThreeSpinorBundle))
    {σ : C(𝔻, X)} {f : ∀ z, ℝ³ ≃ₗᵢ[ℝ] E (σ z)}
    (hf : Continuous fun z ↦ (⟨σ z, f z⟩ : OrthonormalFrameBundle ℝ F E ℝ³))
    (hfR : ∀ z, f z (EuclideanSpace.single 0 1) = R (σ z))
    (hfo : ∀ z, Orientation.map (Fin 3) (f z).toLinearEquiv o = s (σ z))
    (hW : ∀ z, ¬SameRay ℝ (R (σ z)) (vectorField φ (σ z))) {c : C(𝔻, ℂ)}
    (hc : ∀ z, c z = starRingEnd ℂ ⟨(f z).symm (vectorField φ (σ z)) 1,
      (f z).symm (vectorField φ (σ z)) 2⟩) :
    (⟨_, continuous_planeFieldTwistSection s o hR hR₁ hF hφ⟩ :
      C(X, TotalSpace ℂ (AssociatedBundle Circle Q ℂ))).sectionZeroCharge σ =
        (ContinuousMap.id ℂ).zeroCharge c := by
  obtain ⟨τ, hτ, hτσ⟩ := exists_planeFieldTwistSection_eq_smul s o hR hR₁ hF hφ hf hfR hfo hW
  refine ContinuousMap.sectionZeroCharge_eq_zeroCharge _ (g := σ)
    (φ := fun z ↦ (VectorBundle.lineCoord (finrank_self ℂ) (hτσ z).1).symm) ?_ fun z ↦ ?_
  · simp only [VectorBundle.lineCoord_symm_apply]
    exact continuous_snd.smul_totalSpace (hτ.comp continuous_fst)
  · rw [VectorBundle.lineCoord_symm_apply, hc, ← (hτσ z).2]
    rfl

/-- The section of the twisting line of a spinor field, for the `Spinᶜ` structure of a nowhere
vanishing section `V` that need not have unit length. -/
private theorem exists_section_of_vectorField_eq {V W : ∀ x, E x}
    (hV : Continuous fun x ↦ (⟨x, NormedSpace.normalize (V x)⟩ : TotalSpace F E))
    (hV₁ : ∀ x, ‖NormedSpace.normalize (V x)‖ = 1)
    {φ : ∀ x, ((planeFieldSpinCStructure s o hV hV₁ hF).twist Q).ThreeSpinorBundle x}
    (hφ : Continuous fun x ↦ (⟨x, φ x⟩ : TotalSpace ThreeSpinor
      ((planeFieldSpinCStructure s o hV hV₁ hF).twist Q).ThreeSpinorBundle))
    (hφW : vectorField φ = W) :
    ∃ (σ : ∀ x, AssociatedBundle Circle Q ℂ x) (hσ : Continuous fun x ↦ TotalSpace.mk' ℂ x (σ x)),
      (∀ x, σ x = 0 ↔ SameRay ℝ (V x) (-W x)) ∧
      ∀ (δ : C(𝔻, X)) (b : ∀ z, ℝ³ ≃ₗᵢ[ℝ] E (δ z)) (c : C(𝔻, ℂ)),
        Continuous (fun z ↦ (⟨δ z, b z⟩ : OrthonormalFrameBundle ℝ F E ℝ³)) →
        (∀ z, b z (EuclideanSpace.single 0 1) = NormedSpace.normalize (V (δ z))) →
        (∀ z, Orientation.map (Fin 3) (b z).toLinearEquiv o = s (δ z)) →
        (∀ z, ¬SameRay ℝ (V (δ z)) (W (δ z))) →
        (∀ z, c z = starRingEnd ℂ ⟨(b z).symm (W (δ z)) 1, (b z).symm (W (δ z)) 2⟩) →
        (⟨_, hσ⟩ : C(X, TotalSpace ℂ (AssociatedBundle Circle Q ℂ))).sectionZeroCharge δ =
          (ContinuousMap.id ℂ).zeroCharge c := by
  subst hφW
  refine ⟨planeFieldTwistSection s o hV hV₁ hF φ,
    continuous_planeFieldTwistSection s o hV hV₁ hF hφ, fun x ↦ ?_,
    fun δ b c hb hbV hbo hVW hc ↦ ?_⟩
  · rw [planeFieldTwistSection_eq_zero_iff, sameRay_normalize_left_iff]
  · exact sectionZeroCharge_planeFieldTwistSection s o hV hV₁ hF hφ hb hbV hbo
      (fun z h ↦ hVW z (sameRay_normalize_left_iff.1 h)) hc

end SpinCStructure

/-! ### The Poincaré dual of the difference class -/

namespace VectorFieldClass

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) [T2Space M] [CompactSpace M] {V W : ∀ x, E x}
  {hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)} {hV₀ : ∀ x, V x ≠ 0}
  {hW : Continuous fun x ↦ (⟨x, W x⟩ : TotalSpace F E)} {hW₀ : ∀ x, W x ≠ 0}
  (IM : ModelWithCorners ℝ EM HM) [IsManifold IM ∞ M] [IM.Boundaryless]
  (hEM : finrank ℝ EM = 3) (hF : finrank ℝ F = 3)

/-- **The difference of two vector fields is the Chern class of a line with a section vanishing on
the locus where they are opposite.** Let `V` and `W` be nowhere vanishing sections of `E` over the
closed three-manifold `M`. There is a principal circle bundle `Q` whose line `Q ×_{U(1)} ℂ` has
first Chern class `ε ([W] - [V])`, for the universal sign `ε = TauCeti.circleBundleTransitionSign`,
and a continuous section `σ` of the line, such that

* `σ` vanishes exactly where `W` is a negative multiple of `V`;
* on a disc where `W` is nowhere a positive multiple of `V`, in a continuous family `b` of
  positively oriented orthonormal frames with `b(e₀) = V / ‖V‖`, the section `σ` has as many zeros,
  counted with multiplicity, as `w₁ - i w₂`, where `w` are the coordinates of `W` in `b`. -/
theorem exists_section_uliftIntCohomologyIso_inv_vsub_eq :
    haveI : Nonempty (VectorFieldClass F E) := ⟨mk hV hV₀⟩
    haveI := IM.secondCountableTopology
    haveI := ChartedSpace.secondCountable_of_sigmaCompact HM M
    letI := addTorsor IM (V := E) s o hEM hF
    ∃ (Q : M → Type) (_ : TopologicalSpace (TotalSpace Circle Q))
      (_ : ∀ x, TopologicalSpace (Q x)) (_ : FiberBundle Circle Q)
      (_ : ∀ x, MulAction Circleᵐᵒᵖ (Q x)) (_ : PrincipalBundle Circle Q)
      (σ : ∀ x, AssociatedBundle Circle Q ℂ x) (hσ : Continuous fun x ↦ TotalSpace.mk' ℂ x (σ x)),
      ((TopCat.of M).uliftIntCohomologyIso 2).inv (mk hW hW₀ -ᵥ mk hV hV₀) =
        (circleBundleTransitionSign : ℤ) •
          lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) ∧
      (∀ x, σ x = 0 ↔ SameRay ℝ (V x) (-W x)) ∧
      ∀ (δ : C(𝔻, M)) (b : ∀ z, ℝ³ ≃ₗᵢ[ℝ] E (δ z)) (c : C(𝔻, ℂ)),
        Continuous (fun z ↦ (⟨δ z, b z⟩ : OrthonormalFrameBundle ℝ F E ℝ³)) →
        (∀ z, b z (EuclideanSpace.single 0 1) = NormedSpace.normalize (V (δ z))) →
        (∀ z, Orientation.map (Fin 3) (b z).toLinearEquiv o = s (δ z)) →
        (∀ z, ¬SameRay ℝ (V (δ z)) (W (δ z))) →
        (∀ z, c z = starRingEnd ℂ ⟨(b z).symm (W (δ z)) 1, (b z).symm (W (δ z)) 2⟩) →
        (⟨_, hσ⟩ : C(M, TotalSpace ℂ (AssociatedBundle Circle Q ℂ))).sectionZeroCharge δ =
          (ContinuousMap.id ℂ).zeroCharge c := by
  have : Nonempty (VectorFieldClass F E) := ⟨mk hV hV₀⟩
  have := IM.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact HM M
  let := SpinCStructure.isoClassAddAction IM (F := F) (V := E) (n := 3)
  let := addTorsor IM (V := E) s o hEM hF
  have hR := hV.normalize_bundle_of_continuousFiberNorm hV₀
  have hR₁ (y : M) : ‖NormedSpace.normalize (V y)‖ = 1 :=
    NormedSpace.norm_normalize_eq_one_iff.2 (hV₀ y)
  -- The `Spinᶜ` structure of `W` is a twist of that of `V` by a circle bundle `Q`.
  obtain ⟨Q, i₁, i₂, i₃, i₄, i₅, _, hQ⟩ :=
    SpinCStructure.exists_contMDiff_twist_equiv_of_fiberOrientation_eq IM o
      (OrthonormalFrameBundle.planeFieldSpinCStructure s o hR hR₁ hF)
      (OrthonormalFrameBundle.vectorFieldSpinCStructure s o hW hW₀ hF) fun x ↦ by
        rw [OrthonormalFrameBundle.fiberOrientation_planeFieldSpinCStructure,
          OrthonormalFrameBundle.fiberOrientation_vectorFieldSpinCStructure]
  have hdiff : mk hW hW₀ -ᵥ mk hV hV₀ = circleBundleTransitionClass Q IM := by
    refine (vsub_eq_iff IM s o hEM hF _ _ _).2 ?_
    rw [toSpinCIsoClass_mk, toSpinCIsoClass_mk,
      OrthonormalFrameBundle.vectorFieldSpinCStructure_eq s o hV hV₀ hF]
    exact (SpinCStructure.circleBundleTransitionClass_vadd_mk IM Q _).trans
      (OrthonormalFrameLift.IsoClass.mk_eq_mk_iff.2 hQ)
  -- `W` is the vector field of a spinor field `ψ` of the twist.
  obtain ⟨ψ, hψ, hψW⟩ := SpinCStructure.exists_vectorField_eq_of_equiv s o hW hW₀ hF
    (hQ.map (·.symm))
  -- The section of the line of `Q` given by `ψ` vanishes exactly where `W` is opposite to `V`.
  obtain ⟨σ, hσ, hσ'⟩ := SpinCStructure.exists_section_of_vectorField_eq s o hF hR hR₁ hψ hψW
  exact ⟨Q, i₁, i₂, i₃, i₄, i₅, σ, hσ,
    by rw [hdiff, uliftIntCohomologyIso_inv_circleBundleTransitionClass], hσ'⟩

variable
  -- Homological orientations use an atlas of `M` with values in `EM`; it may be the given atlas
  -- when `HM = EM`.
  [ChartedSpace EM M] (oM : HomologicalOrientation M EM 3)
  {ι : Type*} [Fintype ι] {S : ι → Type} [∀ i, TopologicalSpace (S i)]
  [∀ i, PathConnectedSpace (S i)] {N : ∀ i, S i → Type} [∀ i x, AddCommGroup (N i x)]
  [∀ i x, Module ℝ (N i x)] [∀ i x, TopologicalSpace (N i x)]
  [∀ i, TopologicalSpace (TotalSpace ℂ (N i))] [∀ i, FiberBundle ℂ (N i)]
  [∀ i, VectorBundle ℝ ℂ (N i)] [∀ i x, IsTopologicalAddGroup (N i x)]
  [∀ i x, ContinuousSMul ℝ (N i x)] {f : ∀ i, C(S i, M)} {Φ : ∀ i, C(TotalSpace ℂ (N i), M)}
  (oN : ∀ i, VectorBundleOrientation ℂ (N i) (Fin 2))
  (hΦ : ∀ i, IsOpenEmbedding (Φ i)) (hΦf : ∀ i x, Φ i (zeroSection ℂ (N i) x) = f i x)
  (hf : ∀ i, IsClosed (range (f i)))
  (hd : Pairwise fun i j ↦ Disjoint (range (Φ i)) (range (f j)))
  (hVW : ∀ x ∉ ⋃ i, range (f i), ¬SameRay ℝ (V x) (-W x)) (x : ∀ i, S i)
  (φ : ∀ i, ℂ ≃L[ℝ] N i (x i))
  (hφ : ∀ i, Complex.orientation.map (Fin 2) (φ i).toLinearEquiv = oN i (x i))
  (hVW' : ∀ i z, ¬SameRay ℝ (V ((Φ i).tubeNormalDisc (x i) (φ i) z))
    (W ((Φ i).tubeNormalDisc (x i) (φ i) z)))
  {b : ∀ i z, ℝ³ ≃ₗᵢ[ℝ] E ((Φ i).tubeNormalDisc (x i) (φ i) z)}
  (hb : ∀ i, Continuous fun z ↦
    (⟨(Φ i).tubeNormalDisc (x i) (φ i) z, b i z⟩ : OrthonormalFrameBundle ℝ F E ℝ³))
  (hbV : ∀ i z, b i z (EuclideanSpace.single 0 1) =
    NormedSpace.normalize (V ((Φ i).tubeNormalDisc (x i) (φ i) z)))
  (hbo : ∀ i z, Orientation.map (Fin 3) (b i z).toLinearEquiv o =
    s ((Φ i).tubeNormalDisc (x i) (φ i) z))
  {c : ι → C(𝔻, ℂ)}
  (hc : ∀ i z, c i z = starRingEnd ℂ
    ⟨(b i z).symm (W ((Φ i).tubeNormalDisc (x i) (φ i) z)) 1,
      (b i z).symm (W ((Φ i).tubeNormalDisc (x i) (φ i) z)) 2⟩)
include hΦ hΦf hf hd hVW hφ hVW' hb hbV hbo hc

/-- **The difference of two vector fields is dual to the locus where they are opposite.** Let `V`
and `W` be nowhere vanishing sections of `E` over the closed oriented three-manifold `M`, and let
`Φ i` be finitely many tubes with closed path-connected cores `f i (S i)` on oriented plane bundles
`N i`, the image of each tube missing the cores of the others, such that `W` is opposite to `V` only
on the cores. On a positively oriented normal disc of each tube, on which `W` is nowhere a positive
multiple of `V`, let `b i` be a continuous family of positively oriented orthonormal frames with
`b i (e₀) = V / ‖V‖`, and let `c i = w₁ - i w₂` for the coordinates `w` of `W` in `b i`. Then

`PD([W] - [V]) = ε ∑ i, dᵢ • (f i)_* i^![M]_ℤ` in `H₁(M; ℤ)`,

where `dᵢ` is the number of zeros of `c i` counted with multiplicity, `i^![M]_ℤ ∈ H₁(S i; ℤ)` is the
image of the integral fundamental class of `M` under the shriek map of `Φ i`, and `ε` is the
universal sign `TauCeti.circleBundleTransitionSign`. -/
theorem intCohomologyPoincareDualEquiv_vsub_eq_sum :
    haveI : Nonempty (VectorFieldClass F E) := ⟨mk hV hV₀⟩
    haveI := IM.secondCountableTopology
    haveI := ChartedSpace.secondCountable_of_sigmaCompact HM M
    letI := addTorsor IM (V := E) s o hEM hF
    oM.intCohomologyPoincareDualEquiv hEM (p := 2) (q := 1) rfl (mk hW hW₀ -ᵥ mk hV hV₀) =
      (circleBundleTransitionSign : ℤ) • ∑ i, (ContinuousMap.id ℂ).zeroCharge (c i) •
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map
          (TopCat.ofHom (f i))
          (tubeShriek ℂ (N i) (𝟙_ (ModuleCat.{0} ℤ)) (hΦ i) (hΦf i) (hf i) 2 1 3 rfl
            ((oN i).intThomClass Complex.finrank_real_complex) (oM.intFundamentalClass hEM)) := by
  obtain ⟨Q, _, _, _, _, _, σ, hσ, hdiff, hσ₀, hcharge⟩ :=
    exists_section_uliftIntCohomologyIso_inv_vsub_eq s o (hV := hV) (hV₀ := hV₀) (hW := hW)
      (hW₀ := hW₀) IM hEM hF
  rw [HomologicalOrientation.intCohomologyPoincareDualEquiv_apply, hdiff, map_zsmul, map_zsmul,
    poincareDualEquiv_uliftIntegralCohomologyEquiv_lineFirstChernClass hσ oN oM hEM rfl hΦ hΦf hf
      hd (fun y hy h ↦ hVW y hy ((hσ₀ y).1 h)) x φ hφ]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ congrArg (· • _) ?_)
  exact hcharge _ _ _ (hb i) (hbV i) (hbo i) (hVW' i) (hc i)

/-- **The difference of two vector fields is a signed cycle of the curves where they are
opposite.** In the setting of
`TauCeti.VectorFieldClass.intCohomologyPoincareDualEquiv_vsub_eq_sum`, let the cores `S i` be closed
connected oriented one-manifolds. Then there are signs `δᵢ = ±1` with

`PD([W] - [V]) = ∑ i, δᵢ dᵢ • (f i)_*[S i]_ℤ` in `H₁(M; ℤ)`,

where `dᵢ` is the number of zeros of `c i = w₁ - i w₂` on a normal disc of the curve `f i`, counted
with multiplicity. The sign `δᵢ` compares the orientation of `S i` with the one that `M` and the
tube induce, and includes the universal sign `TauCeti.circleBundleTransitionSign`. -/
theorem exists_intCohomologyPoincareDualEquiv_vsub_eq_sum {G : ι → Type}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, FiniteDimensional ℝ (G i)]
    [∀ i, ChartedSpace (G i) (S i)] [∀ i, T2Space (S i)] [∀ i, CompactSpace (S i)]
    (oS : ∀ i, HomologicalOrientation (S i) (G i) 1) (hG : ∀ i, finrank ℝ (G i) = 1) :
    haveI : Nonempty (VectorFieldClass F E) := ⟨mk hV hV₀⟩
    haveI := IM.secondCountableTopology
    haveI := ChartedSpace.secondCountable_of_sigmaCompact HM M
    letI := addTorsor IM (V := E) s o hEM hF
    ∃ δ : ι → ℤ, (∀ i, δ i = 1 ∨ δ i = -1) ∧
      oM.intCohomologyPoincareDualEquiv hEM (p := 2) (q := 1) rfl (mk hW hW₀ -ᵥ mk hV hV₀) =
        ∑ i, (δ i * (ContinuousMap.id ℂ).zeroCharge (c i)) •
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ (ModuleCat.{0} ℤ))).map
            (TopCat.ofHom (f i)) ((oS i).intFundamentalClass (hG i)) := by
  have hsh (i : ι) := tubeShriek_intFundamentalClass_eq_or_eq_neg oM hEM (hΦ i) (hΦf i) (hf i)
    Complex.finrank_real_complex (oS i) (hG i) rfl
    ((oN i).isThomClass_intThomClass Complex.finrank_real_complex)
  have hδ (i : ι) : ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
      tubeShriek ℂ (N i) (𝟙_ (ModuleCat.{0} ℤ)) (hΦ i) (hΦf i) (hf i) 2 1 3 rfl
        ((oN i).intThomClass Complex.finrank_real_complex) (oM.intFundamentalClass hEM) =
        δ • (oS i).intFundamentalClass (hG i) :=
    (hsh i).elim (fun h ↦ ⟨1, .inl rfl, by simp [h]⟩) fun h ↦ ⟨-1, .inr rfl, by simp [h]⟩
  choose δ hδ hδS using hδ
  refine ⟨fun i ↦ (circleBundleTransitionSign : ℤ) * δ i, fun i ↦ ?_, ?_⟩
  · rcases Int.units_eq_one_or circleBundleTransitionSign with h | h <;>
      rcases hδ i with h' | h' <;> simp [h, h']
  · rw [intCohomologyPoincareDualEquiv_vsub_eq_sum s o IM hEM hF oM oN hΦ hΦf hf hd hVW x φ hφ
      hVW' hb hbV hbo hc, ← Finset.sum_zsmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hδS i, map_zsmul, smul_smul, smul_smul]
    congr 1
    ring

end VectorFieldClass

end TauCeti
