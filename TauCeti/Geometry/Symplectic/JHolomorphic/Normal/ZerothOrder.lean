/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Operator
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.CompatiblePart
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.PrescribedDifferential
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure
import TauCeti.Geometry.Manifold.VectorBundle.Section.LineTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization.Smul
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Interpolation

/-!
# Compatible variations with a prescribed normal derivative along a submanifold

Let `f : M → X` be an embedding with closed image whose tangent spaces are invariant under an almost
complex structure `J` compatible with a two-form `σ`, and suppose that its normal bundle `N` is a
complex line bundle with a smooth nowhere vanishing section `e`. Let `u` be a nowhere vanishing
vector field along `f`. This file constructs compatible variations `η` of `J` (sections of `End(TX)`
which anticommute with `J` and are skew-adjoint for `σ`) that vanish along `f` and whose derivative
in the normal directions, evaluated on `u`, is an arbitrary real linear endomorphism of `N`: for
smooth functions `a` and `b` on `M` there is such an `η` with

`[(∂_{c e} η) u] = (a c + b conj c) e`  in `N`, for all `c : ℂ`

(`TauCeti.SmoothEmbedding.exists_contMDiffSection_compatibleTangentSpace_normalClass_eq`). Here
`∂_{c e} η` is the linearization `TauCeti.sectionLinearization` of `η` at a point of its zero set,
in the direction of the representative of `c e` orthogonal to `f`.

For a pseudoholomorphic curve and `u = df(∂ₛ)`, the left-hand side is the change of the normal
Cauchy–Riemann operator when `J` is moved in the direction `η`, so every change of the coefficients
of its zeroth-order term is realized.

**Construction.** There is a smooth function `φ : X → ℂ` that vanishes along `f` and whose
differential there is the coordinate `[v] / e` of the normal class
(`TauCeti.SmoothEmbedding.exists_contMDiffMap_mvfderiv_eq_lineCoord`). Take compatible variations
`S₁` and `S₂` sending `u` to representatives of `(a + b) e` and `i (a - b) e`; then
`η = (re φ) S₁ + (im φ) S₂` works.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.2 (the variations of the almost complex structure in the transversality argument).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set Module Complex ComplexConjugate
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding

variable {E V P H H' M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V H'} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X] [T2Space X] [SigmaCompactSpace X]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  (f : SmoothEmbedding I I' ∞ M X) (J : SmoothAlmostComplexStructure I' X)
  (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
  (hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn))

/-- The complex structure `J_N` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- **Ambient functions with the normal coordinate as differential.** For a smooth nowhere vanishing
section `e` of the complex normal line bundle of `f`, there is a smooth function `φ` on the ambient
manifold that vanishes along `f` and whose differential at `f x` sends `v` to the coordinate of the
normal class of `v` in the frame `e x`. -/
theorem exists_contMDiffMap_mvfderiv_eq_lineCoord (hf : IsClosed (range f)) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {e : Π x, (JN).Fiber x} (he : ∀ x, e x ≠ 0),
      ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e y)) →
      ∃ φ : C^∞⟮I', X; 𝓘(ℝ, ℂ), ℂ⟯, ∀ x, φ (f x) = 0 ∧ ∀ v : TangentSpace I' (f x),
        mvfderiv I' φ (f x) v = VectorBundle.lineCoord (finrank_self ℂ) (he x)
          (((JN).fiberEquiv x).symm (f.isImmersion.normalClass x hn v)) := by
  intro _ he hes
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have hm : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  let A (x : M) : TangentSpace I' (f x) →L[ℝ] ℂ :=
    ((VectorBundle.lineCoord (finrank_self ℂ) (he x) : (JN).Fiber x →L[ℂ] ℂ).restrictScalars ℝ).comp
      ((((JN).fiberEquiv x).symm : _ →L[ℝ] _).comp (f.isImmersion.normalClassL x hn))
  have hAv (x : M) (v : TangentSpace I' (f x)) : A x v = VectorBundle.lineCoord (finrank_self ℂ)
      (he x) (((JN).fiberEquiv x).symm (f.isImmersion.normalClass x hn v)) := by
    simp [A, Manifold.IsImmersion.normalClassL_apply]
  have hq : ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, ℂ) ∞
      fun p : TotalSpace V ((f : M → X) *ᵖ (TangentSpace I')) ↦ A p.proj p.snd := by
    have h := (VectorBundle.lineSectionDiffeomorph (𝕜 := ℝ) (finrank_self ℂ) hes he
      ).symm.contMDiff.comp (((JN).contMDiff_totalSpace_fiberEquiv_symm ℂ
        (f.contMDiff_normalComplexStructure hn J hm hdim hJ)).comp
          ((f.contMDiff_normalQuotientMap hn hm hdim).congr
            fun p ↦ (f.normalQuotientMap_apply hn p).symm))
    simp only [Function.comp_def, VectorBundle.lineSectionDiffeomorph_symm_apply] at h
    exact (Trivial.contMDiff_mk_iff.1 h).2.congr fun p ↦ hAv p.proj p.snd
  have hA : ContMDiff I (I'.prod 𝓘(ℝ, V →L[ℝ] ℂ)) ∞ fun x ↦
      TotalSpace.mk' (V →L[ℝ] ℂ) (E := fun y : X ↦ TangentSpace I' y →L[ℝ] Trivial X ℂ y) (f x)
        (A x) := by
    exact (Bundle.Pullback.contMDiff_hom_section_iff (V := TangentSpace I') (W := Trivial X ℂ) f
      f.contMDiff A).1 ((contMDiff_hom_bundle_iff
        (E₁ := (f : M → X) *ᵖ (TangentSpace I')) (E₂ := (f : M → X) *ᵖ (Trivial X ℂ)) _).2
          ((Pullback.contMDiff_iff f f.contMDiff).2 ⟨contMDiff_proj _, Trivial.contMDiff_mk_iff.2
            ⟨f.contMDiff.comp (contMDiff_proj _), hq⟩⟩))
  obtain ⟨φ, hφ⟩ := f.exists_contMDiffMap_mvfderiv_eq (by simp) hf (g := fun _ ↦ (0 : ℂ))
    contMDiff_const hA fun x ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [mvfderiv_const, ContinuousLinearMap.comp_apply, hAv]
      simp
  exact ⟨φ, fun x ↦ ⟨(hφ x).1, fun v ↦ by rw [(hφ x).2, hAv]⟩⟩

omit [FiniteDimensional ℝ V] [T2Space X] [SigmaCompactSpace X] in
/-- At a zero `p` of a complex function `φ`, the linearization of `(re φ) S₁ + (im φ) S₂` is
`d(re φ) ⊗ S₁ p + d(im φ) ⊗ S₂ p`. -/
private theorem sectionLinearization_re_smul_add_im_smul {φ : C^∞⟮I', X; 𝓘(ℝ, ℂ), ℂ⟯} {p : X}
    (h0 : φ p = 0)
    (S₁ S₂ : Cₛ^∞⟮I'; V →L[ℝ] V, fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯)
    (w : TangentSpace I' p) :
    sectionLinearization (F := V →L[ℝ] V)
        (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id
        (fun y ↦ (φ y).re • S₁ y + (φ y).im • S₂ y) p w =
      (mvfderiv I' φ p w).re • S₁ p + (mvfderiv I' φ p w).im • S₂ p := by
  have hre : ContMDiff I' 𝓘(ℝ) ∞ fun y ↦ (φ y).re := reCLM.contDiff.comp_contMDiff φ.contMDiff
  have him : ContMDiff I' 𝓘(ℝ) ∞ fun y ↦ (φ y).im := imCLM.contDiff.comp_contMDiff φ.contMDiff
  have hd (S : Cₛ^∞⟮I'; V →L[ℝ] V, fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯) :
      MDifferentiableAt I' 𝓘(ℝ, V →L[ℝ] V) (fun y ↦ (trivializationAt (V →L[ℝ] V)
        (fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) p ⟨y, S y⟩).2) p :=
    ((contMDiffAt_totalSpace_iff.1 (S.contMDiff p)).2).mdifferentiableAt (by simp)
  have hφd := φ.contMDiff.mdifferentiableAt (x := p) (by simp)
  have h₁ := sectionLinearization_smul_of_eq_zero (F := V →L[ℝ] V) (b := _root_.id)
    continuousAt_id (hre.mdifferentiableAt (x := p) (by simp)) (by simp [h0]) (hd S₁) w
  have h₂ := sectionLinearization_smul_of_eq_zero (F := V →L[ℝ] V) (b := _root_.id)
    continuousAt_id (him.mdifferentiableAt (x := p) (by simp)) (by simp [h0]) (hd S₂) w
  have hre' : mvfderiv I' (fun y ↦ (φ y).re) p w = (mvfderiv I' φ p w).re :=
    reCLM.mvfderiv_comp_apply hφd w
  have him' : mvfderiv I' (fun y ↦ (φ y).im) p w = (mvfderiv I' φ p w).im :=
    imCLM.mvfderiv_comp_apply hφd w
  rw [hre'] at h₁
  rw [him'] at h₂
  exact (congrArg (fun L : V →L[ℝ] V →L[ℝ] V ↦ L w) (sectionLinearization_add (F := V →L[ℝ] V)
    (IM := I') (b := _root_.id) (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y)
    (x := p) continuousAt_id (hd ⟨_, hre.smul_section S₁.contMDiff⟩)
    (hd ⟨_, him.smul_section S₂.contMDiff⟩))).trans (congrArg₂ (· + ·) h₁ h₂)

variable [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  {σ : SmoothTwoForm I' X}

/-- For a smooth function `g`, there is a compatible variation of `J` sending a given nowhere
vanishing vector field `u` along `f` to the orthogonal representative of the normal section
`g e`. -/
private theorem exists_contMDiffSection_compatibleTangentSpace_apply_eq_normalRepresentative
    (h₀ : σ.Compatible J) (hf : IsClosed (range f)) {u : ∀ x, TangentSpace I' (f x)}
    (hu : ContMDiff I I'.tangent ∞ fun x ↦ TotalSpace.mk' V (f x) (u x)) (hu0 : ∀ x, u x ≠ 0)
    {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {e : Π x, (JN).Fiber x},
      ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e y)) →
      ∃ S : Cₛ^∞⟮I'; V →L[ℝ] V, fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯,
        (∀ y, (S y).toLinearMap ∈ (h₀.isNondegenerate.symplecticFormAt y).compatibleTangentSpace
          (J.almostComplexStructureAt y)) ∧
        ∀ x, S (f x) (u x) = f.normalRepresentative x hn ((JN).fiberEquiv x (g x • e x)) := by
  intro e hes
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have hm : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  have hge : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun y ↦ TotalSpace.mk' ℂ y (g y • e y) :=
    hg.smul_totalSpace hes
  exact h₀.exists_contMDiffSection_compatibleTangentSpace_apply_eq f.isEmbedding
    f.isImmersion.isImmersionAt hf hu ((f.contMDiff_normalRepresentative hn hm hdim).comp
      ((JN).contMDiff_section_fiberEquiv ℂ (f.contMDiff_normalComplexStructure hn J hm hdim hJ)
        hge)) hu0

/-- **Compatible variations with prescribed normal derivative.** Let `J` be compatible with `σ`, let
`e` be a smooth nowhere vanishing section of the complex normal line bundle of `f`, and let `u` be a
smooth nowhere vanishing vector field along `f`. For smooth functions `a` and `b` there is a smooth
section `η` of the endomorphisms anticommuting with `J` and skew-adjoint for `σ` that vanishes along
`f`, and whose derivative at `f x` in the direction of the normal vector `c e x` sends `u x` to a
vector with normal class `(a x * c + b x * conj c) e x`. -/
theorem exists_contMDiffSection_compatibleTangentSpace_normalClass_eq (h₀ : σ.Compatible J)
    (hf : IsClosed (range f)) {u : ∀ x, TangentSpace I' (f x)}
    (hu : ContMDiff I I'.tangent ∞ fun x ↦ TotalSpace.mk' V (f x) (u x)) (hu0 : ∀ x, u x ≠ 0)
    {a b : M → ℂ} (ha : ContMDiff I 𝓘(ℝ, ℂ) ∞ a) (hb : ContMDiff I 𝓘(ℝ, ℂ) ∞ b) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∀ {e : Π x, (JN).Fiber x}, (∀ x, e x ≠ 0) →
      ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun y ↦ TotalSpace.mk' ℂ y (e y)) →
      ∃ η : Cₛ^∞⟮I'; V →L[ℝ] V, fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y⟯,
        (∀ y, (η y).toLinearMap ∈ (h₀.isNondegenerate.symplecticFormAt y).compatibleTangentSpace
          (J.almostComplexStructureAt y)) ∧ (∀ x, η (f x) = 0) ∧
        ∀ x (c : ℂ), f.isImmersion.normalClass x hn (sectionLinearization (F := V →L[ℝ] V)
            (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id η (f x)
            (f.normalRepresentative x hn ((JN).fiberEquiv x (c • e x))) (u x)) =
          (JN).fiberEquiv x ((a x * c + b x * conj c) • e x) := by
  intro e he hes
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  obtain ⟨φ, hφ⟩ := exists_contMDiffMap_mvfderiv_eq_lineCoord f J hn hdim hJ hf he hes
  -- Compatible variations sending `u` to the representatives of `(a + b) e` and `i (a - b) e`.
  obtain ⟨S₁, hS₁, hS₁u⟩ :=
    exists_contMDiffSection_compatibleTangentSpace_apply_eq_normalRepresentative f J hn hdim hJ h₀
      hf hu hu0 (ha.add hb) hes
  obtain ⟨S₂, hS₂, hS₂u⟩ :=
    exists_contMDiffSection_compatibleTangentSpace_apply_eq_normalRepresentative f J hn hdim hJ h₀
      hf hu hu0 (contDiff_mul.comp_contMDiff
        ((contMDiff_const (c := Complex.I)).prodMk_space (ha.sub hb))) hes
  have hre : ContMDiff I' 𝓘(ℝ) ∞ fun y ↦ (φ y).re := reCLM.contDiff.comp_contMDiff φ.contMDiff
  have him : ContMDiff I' 𝓘(ℝ) ∞ fun y ↦ (φ y).im := imCLM.contDiff.comp_contMDiff φ.contMDiff
  refine ⟨⟨fun y ↦ (φ y).re • S₁ y + (φ y).im • S₂ y,
    (hre.smul_section S₁.contMDiff).add_section (him.smul_section S₂.contMDiff)⟩, fun y ↦ ?_,
    fun x ↦ ?_, fun x c ↦ ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hS₁ y)) (Submodule.smul_mem _ _ (hS₂ y))
  · simp [(hφ x).1]
  -- The two sections `(re φ) S₁` and `(im φ) S₂` vanish at `f x`; their linearizations there are
  -- `d(re φ) ⊗ S₁` and `d(im φ) ⊗ S₂`, and `dφ` sends the representative of `c e` to `c`.
  set w := f.normalRepresentative x hn ((JN).fiberEquiv x (c • e x))
  have hφw : mvfderiv I' φ (f x) w = c := by
    rw [(hφ x).2, normalClass_normalRepresentative]
    simp
  -- Unfold only the coercion of the bundled section to the function defining it.
  change f.isImmersion.normalClass x hn (sectionLinearization (F := V →L[ℝ] V)
      (E := fun y : X ↦ TangentSpace I' y →L[ℝ] TangentSpace I' y) I' _root_.id
      (fun y ↦ (φ y).re • S₁ y + (φ y).im • S₂ y) (f x) w (u x)) = _
  rw [sectionLinearization_re_smul_add_im_smul (hφ x).1, hφw]
  -- Evaluate the endomorphism at `u x`; `rw [add_apply]` does not see through `TangentSpace`.
  change f.isImmersion.normalClass x hn (c.re • S₁ (f x) (u x) + c.im • S₂ (f x) (u x)) = _
  have hc : (a x * c + b x * conj c) • e x =
      c.re • ((a + b) x • e x) + c.im • ((Complex.I * (a x - b x)) • e x) := by
    rw [← smul_assoc, ← smul_assoc, ← add_smul]
    congr 1
    apply Complex.ext <;> simp <;> ring
  rw [hS₁u, hS₂u, map_add, LinearMap.map_smul, LinearMap.map_smul,
    normalClass_normalRepresentative, normalClass_normalRepresentative, hc,
    ((JN).fiberEquiv x).map_add, ((JN).fiberEquiv x).map_smul, ((JN).fiberEquiv x).map_smul]
  rfl

end TauCeti.SmoothEmbedding
