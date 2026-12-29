/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Nondegenerate
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Flat.Neighborhood
public import TauCeti.Geometry.Symplectic.JHolomorphic.SomewhereInjective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Geometry.Manifold.SmoothEmbedding.PartialDiffeomorph
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.QuasiPeriodicFrame
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.HolomorphicFamily

/-!
# The label of the core of a flat tube

Let `X` be a four-manifold with an almost complex structure `J`, and let `Φ` be a flat tube in `X`
(`TauCeti.IsFlatTube`): a pseudoholomorphic identification of a neighbourhood of the zero section of
the flat line `(ℂ × ℂ) / L` of a unitary character `ψ : L → S¹` with an open subset of `X`. The core
of the tube is the image of the zero section, a pseudoholomorphic torus. This file computes the
normal data of the core which enter Taubes's count of multiply covered square-zero tori, in terms of
the holonomy `ψ` alone.

* **The core is a framed torus** (`TauCeti.IsFlatTube.exists_normallyFramedTorus`): it has a smooth
  `J`-holomorphic parametrization by `ℂ ⧸ L` and a smooth nowhere vanishing section of its normal
  line.
* **Nondegeneracy on covers.** The normal operators of all finite covers of the core, twisted by all
  real sign lines, are injective exactly when `ψ` has infinite order
  (`TauCeti.IsFlatTube.isNondegenerateOnCovers_iff`). The untwisted normal operator of the core
  itself is injective exactly when `ψ` is nontrivial
  (`TauCeti.IsFlatTube.twistSign_zero_ne_zero_iff`).
* **The label** of the core is `(+, 0)` as soon as `ψ` is nontrivial
  (`TauCeti.IsFlatTube.label_eq_one_zero`), since its normal operator is complex linear.
* **Injective points outside the tube.** If `ψ` has infinite order, a somewhere injective closed
  curve which is not the core has an injective point outside any closed subset of the tube
  (`TauCeti.IsFlatTube.exists_isInjectivePoint_apply_notMem`). This is the hypothesis under which
  transversality for that curve can be achieved by perturbing `J` outside the subset.

The statements about nondegeneracy and the label hold for every framed torus whose image is the
core, for any parametrization, any normal frame and any metric on `X`.

## The proof

The curves `z ↦ Φ [(z, s)]`, for small `s ∈ ℂ`, are a holomorphic family of (non-closed) curves
whose member at `s = 0` parametrizes the core. By
`TauCeti.NormallyFramedTorus.exists_quasiPeriodic_frame_of_holomorphic_family`, the normal operator
of the core is `∂bar + ν` without antilinear part, and `∂bar a + ν a = 0` has a nowhere vanishing
solution `a` on `ℂ`, the normal component of the derivative of the family in `s`. Since
`[(z + γ, s)] = [(z, ψ(γ)⁻¹ s)]`, it satisfies `a (z + γ) = ψ(γ)⁻¹ a(z)`. In the frame `a` the
twisted solutions on the covers of the core are entire quasi-periodic functions, which are counted
by Liouville's theorem
(`TauCeti.forall_signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_iff_of_quasiPeriodic`).

## Main results

* `TauCeti.IsFlatTube.exists_normallyFramedTorus`: the core is a framed torus.
* `TauCeti.IsFlatTube.isNondegenerateOnCovers_iff`: the core is nondegenerate on all finite covers
  exactly when the holonomy has infinite order.
* `TauCeti.IsFlatTube.twistSign_zero_ne_zero_iff`: its untwisted sign is nonzero exactly when the
  holonomy is nontrivial.
* `TauCeti.IsFlatTube.label_eq_one_zero`: for nontrivial holonomy the label is `(+, 0)`.
* `TauCeti.IsFlatTube.exists_isInjectivePoint_apply_notMem`: curves other than the core have
  injective points outside closed subsets of the tube.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893 (square-zero tori, their twisted normal operators and labels).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Sections 2.5 and 3.4 (injective points, and almost complex structures fixed on a region).
-/

public section

noncomputable section

open Bundle Set Module Complex Function
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure FlatLine

variable {W H' X : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {J : SmoothAlmostComplexStructure I' X} {σ : SmoothTwoForm I' X}
  {L : Submodule ℤ ℂ} [DiscreteTopology L] {ψ : AddChar L Circle}
  {Φ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) I' (FlatLine ψ) X ∞}

/-- The inverse of a character, read through an isomorphism of its source, has the same powers equal
to `1`. -/
private theorem inv_compAddMonoidHom_pow_eq_one_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (ψ : AddChar B Circle) (e : A ≃+ B) (n : ℕ) :
    ψ⁻¹.compAddMonoidHom e.toAddMonoidHom ^ n = 1 ↔ ψ ^ n = 1 := by
  simp only [DFunLike.ext_iff, e.surjective.forall, pow_apply, one_apply,
    AddChar.compAddMonoidHom_apply, AddChar.inv_apply', inv_pow, inv_eq_one,
    AddEquiv.coe_toAddMonoidHom]

/-- The complex line `ℂ` is the model fibre of the normal line of a curve. -/
local instance instFactFinrankComplexFlatCore : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

omit [FiniteDimensional ℝ W] in
/-- The zero section of the flat line, read on the coset space `ℂ ⧸ L` and pushed into `X` by a
partial diffeomorphism defined near it, is a smooth embedding. -/
private theorem isSmoothEmbedding_core [I'.Boundaryless]
    (h : range (zeroSection ψ) ⊆ Φ.source) :
    haveI : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I' ∞
      (Φ ∘ zeroSection ψ ∘ (L.orbitRelQuotientDiffeomorphQuotient (𝕜 := ℝ) ∞).symm) := by
  have : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
  refine Φ.isSmoothEmbedding_comp ?_ (by simp) fun q ↦ h (mem_range_self _)
  let D := L.orbitRelQuotientDiffeomorphQuotient (𝕜 := ℝ) ∞
  refine ((contMDiff_real_zeroSection ψ ∞).comp
    D.symm.contMDiff).isSmoothEmbedding_of_leftInverse (g := D ∘ proj) (by simp) ?_ fun q ↦ ?_
  · exact (D.contMDiff.of_le (by simp)).comp
      (by simpa using (contMDiff_proj (ψ := ψ) 1).restrictScalars ℝ)
  · exact (congrArg D (proj_zeroSection ψ _)).trans (D.apply_symm_apply q)

/-- **Framing by a transverse field.** A pseudoholomorphic embedding `f` of `ℂ ⧸ Λ` with a smooth
vector field `v` along `f` that is nowhere tangent to `f`, framed by the class of `v` in the normal
line. -/
private def framedTorusOfField (hW : finrank ℝ W = 4) {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ.toIntSubmodule] (f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ (ℂ ⧸ Λ) X)
    (hf : IsPseudoholomorphic (ofComplexManifold ℂ (ℂ ⧸ Λ)) J f)
    (v : ∀ x, TangentSpace I' (f x))
    (hv : ContMDiff 𝓘(ℝ, ℂ) I'.tangent ∞ fun x ↦ (⟨f x, v x⟩ : TangentBundle I' X))
    (hv₀ : ∀ x, v x ∉ f.isImmersion.tangentRange x (by simp)) : NormallyFramedTorus J hW where
  lattice := Λ
  toSmoothEmbedding := f
  isPseudoholomorphic := hf
  frame x :=
    letI := f.normalSpaceFiberBundle (n := ∞) (P := ℂ) _ _
    letI := f.normalSpaceVectorBundle (n := ∞) (P := ℂ) _ _
    ((f.normalComplexStructure (P := ℂ) _ J _ fun x ↦
      SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
        (hf.isPseudoholomorphicAt x)).fiberEquiv x).symm
          (f.isImmersion.normalClass x (by simp) (v x))
  frame_ne_zero x := by
    refine (map_eq_zero_iff _ (ContinuousLinearEquiv.injective _)).not.2 fun h ↦ hv₀ x ?_
    exact (f.isImmersion.normalClass_eq_zero_iff x (by simp) _).1 h
  contMDiff_frame := by
    let := f.normalSpaceFiberBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    let := f.normalSpaceVectorBundle (n := ∞) (P := ℂ) (by simp) (by simp [hW])
    exact Bundle.ContinuousComplexStructure.contMDiff_section_fiberEquiv_symm ℂ _
      (f.contMDiff_normalComplexStructure (m := ∞) _ J (by simp) _ _)
      (f.contMDiff_normalClass_section (by simp) (m := ∞) (by simp) (by simp [hW]) v hv)

namespace IsFlatTube

section Label

variable [I'.Boundaryless] [IsZLattice ℝ L] (hW : finrank ℝ W = 4)

/-- **The core of a flat tube is a square-zero torus.** The core of a flat tube `Φ` of holonomy
`ψ : L → S¹` has a uniformization `ℂ ⧸ L → X`, `[z] ↦ Φ [(z, 0)]`, and a smooth normal frame. -/
theorem exists_normallyFramedTorus (h : IsFlatTube σ J Φ) :
    ∃ T : NormallyFramedTorus J hW, T.lattice = L.toAddSubgroup ∧
      (∀ z : ℂ, T.toSmoothEmbedding z = Φ (Quotient.mk _ (z, 0))) ∧
        range T.toSmoothEmbedding = range (Φ ∘ zeroSection ψ) := by
  have : DiscreteTopology L.toAddSubgroup := ‹DiscreteTopology L›
  have : IsZLattice ℝ L.toAddSubgroup.toIntSubmodule :=
    ⟨by rw [Submodule.toAddSubgroup_toIntSubmodule]; exact IsZLattice.span_top⟩
  let D := (L.orbitRelQuotientDiffeomorphQuotient (𝕜 := ℝ) ∞).symm
  let ζ : ℂ ⧸ L.toAddSubgroup → FlatLine ψ := zeroSection ψ ∘ D
  have hζ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ ζ := (contMDiff_real_zeroSection ψ ∞).comp D.contMDiff
  have hζΦ (x) : ζ x ∈ Φ.source := h.range_zeroSection_subset (mem_range_self _)
  have hfe : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ (Φ ∘ ζ) :=
    isSmoothEmbedding_core h.range_zeroSection_subset
  let f : SmoothEmbedding 𝓘(ℝ, ℂ) I' ∞ (ℂ ⧸ L.toAddSubgroup) X := ⟨⟨Φ ∘ ζ, hfe.contMDiff⟩, hfe⟩
  -- The first vector of a symplectic normal frame of the zero section, pushed into `X`.
  obtain ⟨e, he⟩ := exists_isNormalFamily_zeroSection ψ
  let v (x : ℂ ⧸ L.toAddSubgroup) : TangentSpace I' (f x) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) I' Φ (ζ x) (e 0 (D x))
  have hD : IsPseudoholomorphic (ofComplexManifold ℂ (ℂ ⧸ L.toAddSubgroup))
      (ofComplexManifold ℂ (AddAction.orbitRel.Quotient L ℂ)) D := by
    rw [isPseudoholomorphic_ofComplexManifold_iff, L.coe_orbitRelQuotientDiffeomorphQuotient_symm,
      ← L.coe_orbitRelQuotientDiffeomorphQuotient_symm (𝕜 := ℂ) ∞]
    exact (L.orbitRelQuotientDiffeomorphQuotient (𝕜 := ℂ) ∞).symm.contMDiff.mdifferentiable
      (by simp)
  refine ⟨framedTorusOfField hW f (h.isPseudoholomorphic_comp_zeroSection.comp hD) v (fun x ↦ ?_)
    fun x hx ↦ ?_, rfl, fun z ↦ congrArg Φ
      ((congrArg (zeroSection ψ) (L.orbitRelQuotientDiffeomorphQuotient_symm_mk ∞ z)).trans
        (zeroSection_mk ψ z)), D.surjective.range_comp (Φ ∘ zeroSection ψ)⟩
  · exact ((Φ.contMDiffOn.contMDiffAt
      (Φ.open_source.mem_nhds (hζΦ x))).contMDiffAt_tangentMap
        (X := (⟨ζ x, e 0 (D x)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (FlatLine ψ))) (m := ∞)
        (by simp)).comp x ((he.contMDiff 0).comp D.contMDiff x)
  · -- The field is transverse to the zero section, since it pairs to `1` with `e 1`.
    obtain ⟨u, hu⟩ := (Manifold.IsImmersion.mem_tangentRange_iff _ _ _ _).1 hx
    have hu' := (Φ.isInvertible_mfderiv (by simp) (hζΦ x)).injective
      ((mfderiv_comp_apply x (Φ.mdifferentiableAt (by simp) (hζΦ x))
        (hζ.mdifferentiableAt (by simp)) u).symm.trans hu)
    have he' := he.comp ((contMDiff_real_zeroSection ψ ∞).mdifferentiable (by simp)) D.contMDiff
    have h₁ := he'.eval₂_eq 0 1 x
    have h₂ := he'.eval₂_mfderiv 1 x u
    rw [show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (zeroSection ψ ∘ D) x u = e 0 (D x) from hu', h₁] at h₂
    simp at h₂

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  [T2Space X] [SecondCountableTopology X]

/-- **The normal operator of the core of a flat tube.** Some framed torus `T` with image the core
has a complex-linear normal operator `∂bar + ν`, and `∂bar a + ν a = 0` has a nowhere vanishing
solution `a` on `ℂ` with multiplier `ψ⁻¹`, read on the lattice of `T`. -/
private theorem exists_quasiPeriodic_frame (h : IsFlatTube σ J Φ) :
    ∃ T : NormallyFramedTorus J hW, range T.toSmoothEmbedding = range (Φ ∘ zeroSection ψ) ∧
      (∀ x, torusConjCoeff T.normalOperator x = 0) ∧
      ∃ (e : T.lattice ≃+ L) (a : ℂ → ℂ), ContDiff ℝ ∞ a ∧ (∀ z, a z ≠ 0) ∧
        (∀ z, conjWirtingerDeriv a z 1 + torusLinearCoeff T.normalOperator z * a z = 0) ∧
        ∀ (γ : T.lattice) z, a (z + γ) = (ψ⁻¹.compAddMonoidHom e.toAddMonoidHom) γ * a z := by
  obtain ⟨T, hTL, hT, hTr⟩ := h.exists_normallyFramedTorus hW
  let q : ℂ × ℂ → FlatLine ψ := Quotient.mk _
  have hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ q := isLocalDiffeomorph_addQuotientMk
  have hq₀ (z : ℂ) : q (z, 0) ∈ Φ.source :=
    h.range_zeroSection_subset ⟨Quotient.mk _ z, zeroSection_mk ψ z⟩
  obtain ⟨hμ, a, ha, ha₀, haν, haψ⟩ := T.exists_quasiPeriodic_frame_of_holomorphic_family
    (F := Φ ∘ q) (O := q ⁻¹' Φ.source) (Φ.open_source.preimage hq.contMDiff.continuous) hq₀
    (Φ.contMDiffOn.comp hq.contMDiff.contMDiffOn fun _ hp ↦ hp)
    (fun p hp ↦ (h.isPseudoholomorphicAt _ hp).comp
      (isPseudoholomorphicAt_ofComplexManifold_iff.2
        ((isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℂ, ℂ × ℂ)) (n := ⊤)).contMDiff.mdifferentiableAt
          (by simp))))
    (fun z ↦ by
      rw [mfderiv_comp _ (Φ.mdifferentiableAt (by simp) (hq₀ z))
        (hq.contMDiff.mdifferentiableAt (by simp))]
      exact (Φ.isInvertible_mfderiv (by simp) (hq₀ z)).injective.comp
        (hq.isInvertible_mfderiv (by simp) _).injective)
    fun z ↦ (hT z).symm
  let e : T.lattice ≃+ L := AddEquiv.addSubgroupCongr hTL
  refine ⟨T, hTr, hμ, e, a, ha, ha₀, haν, fun γ z ↦ haψ γ _ (fun z s ↦ congrArg Φ ?_) z⟩
  refine mk_eq_mk_iff.2 ⟨e γ, rfl, ?_⟩
  rw [AddChar.compAddMonoidHom_apply, AddChar.inv_apply', Circle.coe_inv]
  exact (mul_inv_cancel_left₀ (Circle.coe_ne_zero _) s).symm

variable {hW} {T : NormallyFramedTorus J hW}

/-- **The core of a flat tube is nondegenerate on its covers exactly when the holonomy has infinite
order.** Let `T` be a framed torus whose image is the core of a flat tube of holonomy `ψ`. The
normal operators of all finite covers of `T`, twisted by all sign characters, have trivial kernel if
and only if no positive power of `ψ` is trivial. -/
theorem isNondegenerateOnCovers_iff (h : IsFlatTube σ J Φ)
    (hT : range T.toSmoothEmbedding = range (Φ ∘ zeroSection ψ)) :
    T.IsNondegenerateOnCovers ↔ ¬IsOfFinOrder ψ := by
  obtain ⟨T₀, hT₀, hμ, e, a, ha, ha₀, haν, haψ⟩ := h.exists_quasiPeriodic_frame hW
  rw [NormallyFramedTorus.isNondegenerateOnCovers_iff_of_range_eq (hT.trans hT₀.symm),
    NormallyFramedTorus.isNondegenerateOnCovers_iff]
  simp only [hμ]
  refine (forall_signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_iff_of_quasiPeriodic
    (ha.of_le (by simp)) ha₀ haν haψ).trans (not_congr ?_)
  simp only [isOfFinOrder_iff_pow_eq_one, inv_compAddMonoidHom_pow_eq_one_iff]

/-- **The untwisted sign of the core of a flat tube.** Let `T` be a framed torus whose image is the
core of a flat tube of holonomy `ψ`. Its untwisted normal operator has trivial kernel, that is, its
sign is nonzero, exactly when `ψ` is nontrivial. -/
theorem twistSign_zero_ne_zero_iff (h : IsFlatTube σ J Φ)
    (hT : range T.toSmoothEmbedding = range (Φ ∘ zeroSection ψ)) :
    T.twistSign 0 ≠ 0 ↔ ψ ≠ 1 := by
  obtain ⟨T₀, hT₀, hμ, e, a, ha, ha₀, haν, haψ⟩ := h.exists_quasiPeriodic_frame hW
  rw [← T.label_fst, NormallyFramedTorus.label_eq_of_range_eq (hT.trans hT₀.symm), T₀.label_fst,
    ne_eq, T₀.twistSign_eq_zero_iff, not_not]
  simp only [hμ]
  refine (signTwisted_inf_contDiffCauchyRiemannKernel_eq_bot_iff_of_quasiPeriodic
    (ha.of_le (by simp)) ha₀ haν haψ 0).trans (not_congr ?_)
  have h₁ : ZMod.toCircle.compAddMonoidHom (0 : T₀.lattice →+ ZMod 2) = 1 :=
    DFunLike.ext _ _ fun _ ↦ by simp
  simpa [h₁] using inv_compAddMonoidHom_pow_eq_one_iff ψ e 1

/-- **The core of a flat tube has label `(+, 0)`.** Let `T` be a framed torus whose image is the
core of a flat tube of nontrivial holonomy `ψ`. Then the label `(σ, i)` of `T` is `(+, 0)`. -/
theorem label_eq_one_zero (h : IsFlatTube σ J Φ) (hψ : ψ ≠ 1)
    (hT : range T.toSmoothEmbedding = range (Φ ∘ zeroSection ψ)) : T.label = (1, 0) := by
  obtain ⟨T₀, hT₀, hμ, -⟩ := h.exists_quasiPeriodic_frame hW
  rw [NormallyFramedTorus.label_eq_of_range_eq (hT.trans hT₀.symm)]
  exact T₀.label_eq_of_torusConjCoeff_eq_zero hμ ((h.twistSign_zero_ne_zero_iff hT₀).2 hψ)

end Label

section InjectivePoint

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [CompactSpace S] [ConnectedSpace S] [T2Space S]

/-- **Curves other than the core have injective points outside the tube.** Let `Φ` be a flat tube
whose holonomy has infinite order and let `K` be a closed subset of `X` contained in the tube. A
somewhere injective `C²` pseudoholomorphic map from a compact connected Riemann surface whose image
is not the core has an injective point mapped outside `K`. -/
theorem exists_isInjectivePoint_apply_notMem [I'.Boundaryless] [IsZLattice ℝ L] [T2Space X]
    (h : IsFlatTube σ J Φ) (hψ : ¬IsOfFinOrder ψ) {K : Set X} (hK : IsClosed K)
    (hKΦ : K ⊆ Φ.target) {u : S → X}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I' 2 u) (hJu : IsPseudoholomorphic (ofComplexManifold ℂ S) J u)
    (hi : IsSomewhereInjective 𝓘(ℝ, ℂ) I' u) (hr : range u ≠ range (Φ ∘ zeroSection ψ)) :
    ∃ z, IsInjectivePoint 𝓘(ℝ, ℂ) I' u z ∧ u z ∉ K := by
  -- A map with an injective point is not constant.
  have hne : ∃ x x', u x ≠ u x' := by
    by_contra! hc
    obtain ⟨z, hz⟩ := isSomewhereInjective_iff.1 hi
    have hd := hz.injective_mfderiv
    rw [show u = fun _ ↦ u z from funext fun x ↦ hc x z, mfderiv_const] at hd
    have h₁ : (1 : ℂ) = 0 := hd (a₁ := (1 : ℂ)) (a₂ := (0 : ℂ)) rfl
    exact one_ne_zero h₁
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := not_subset.1 fun hKu : range u ⊆ K ↦
    hr (h.range_eq_of_isPseudoholomorphic hψ hJu hne (hKu.trans hKΦ))
  exact hi.exists_isInjectivePoint_apply_mem hu hJu hK.isOpen_compl hz

end InjectivePoint

end IsFlatTube

end TauCeti
