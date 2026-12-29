/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.UnitaryFrame
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Truncation
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.UnitaryFrame.Matching
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.VectorBundle.Complex.Circle
import TauCeti.Topology.VectorBundle.Pullback.Hom

/-!
# Unitary frames along a cylinder

Let `σ` be a nondegenerate two-form on a manifold `M`, let `f : ℝ × ℝ / pℤ → M` be a map of the
cylinder and let `K y` be complex structures on `T_(f y) M` compatible with `σ`. A **unitary frame**
along `f` is a family of real-linear isomorphisms `φ y : G ≃ T_(f y) M`, for a complex inner product
space `G`, with `φ y (i v) = K y (φ y v)` and `σ(φ y v, φ y w) = Im ⟪v, w⟫`.

* There is a `Cⁿ` unitary frame along all of `f`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiff_unitary_frame_cylinder`). The cylinder is
  not contractible, but complex vector bundles over it are trivial.
* On either end of the cylinder a unitary frame can be changed so that far out it is a prescribed
  frame `ψ` of the end up to a loop `g` of unitary automorphisms of `G`, that is `ψ(s, θ) ∘ g(θ)`
  (`TauCeti.SmoothTwoForm.exists_contMDiff_unitary_frame_cylinder_eq_comp_loop`). The frame is
  unchanged away from the end, so the two ends can be treated one after the other.

If frames were prescribed on both ends without a loop, the winding numbers of the determinants of
the transitions to a global frame would have to agree.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, second edition, AMS
  (2012), Appendix C, on complex vector bundles over surfaces and their trivializations.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (trivializations along cylinders).
-/

public section

noncomputable section

open Bundle Filter Module Set Topology
open scoped ContDiff Manifold

-- The real inner product `Re ⟪·, ·⟫` of the model fibre, for which the frames are normalized.
attribute [local instance] InnerProductSpace.complexToReal

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {p : ℝ} [Fact (0 < p)] {f : ℝ × AddCircle p → M} {n : ℕ∞}

omit [IsManifold I ∞ M] in
/-- **Continuous complex frames along a cylinder.** For complex structures `K y` on the tangent
spaces along a map `f` of the cylinder which form a continuous map into the endomorphism bundle,
there is a continuous frame along `f` which is complex linear for `K`. -/
private theorem exists_continuous_complex_frame_cylinder [IsManifold I 1 M] [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] {K : ∀ y, AlmostComplexStructure (TangentSpace I (f y))}
    (hK : Continuous fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (f y)
        (K y).toLinearMap.toContinuousLinearMap) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      Continuous (fun q : (ℝ × AddCircle p) × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      ∀ y v, φ y (Complex.I • v) = K y (φ y v) := by
  -- The complex vector bundle `(f^* TM, K)` over the cylinder.
  obtain ⟨g, rfl⟩ : ∃ g : C(ℝ × AddCircle p, M), ⇑g = f :=
    ⟨⟨f, (FiberBundle.continuous_proj (E →L[ℝ] E)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)).comp hK⟩, ContinuousMap.coe_mk _ _⟩
  let Kc : Bundle.ContinuousComplexStructure E
      ((g : ℝ × AddCircle p → M) *ᵖ (TangentSpace I)) :=
    { toFun y := (K y).toLinearMap.toContinuousLinearMap
      comp_self y := ContinuousLinearMap.ext fun v ↦ (K y).apply_apply v
      continuous := (Bundle.Pullback.continuous_hom_section_iff g _).2 hK }
  obtain ⟨φ, hφ⟩ := exists_continuous_frame_prod_addCircle (F := G) (E := Kc.Fiber)
    (Fact.out : 0 < p).ne' continuous_id
  -- Read back as real frames of `TM` along `f`.
  let χ (y : ℝ × AddCircle p) : G ≃L[ℝ] TangentSpace I (g y) :=
    ((φ y).restrictScalars' ℝ).trans (Kc.fiberEquiv y)
  have hχ (y : ℝ × AddCircle p) (v : G) : χ y v = Kc.fiberEquiv y (φ y v) := by
    refine (ContinuousLinearEquiv.trans_apply _ _ _).trans ?_
    exact congrArg (Kc.fiberEquiv y)
      (congrFun (ContinuousLinearEquiv.coe_restrictScalars' ℝ (φ y)) v)
  refine ⟨χ, ((Pullback.continuous_lift E (TangentSpace I) (g : ℝ × AddCircle p → M)).comp
    (Kc.continuous_totalSpaceMk_fiberEquiv G (g := Prod.fst) hφ)).congr fun q ↦ ?_, fun y v ↦ ?_⟩
  · rw [Function.comp_apply, hχ]
    exact Pullback.lift_mk _ _ _
  · rw [hχ, hχ, map_smul, Kc.fiberEquiv_I_smul]
    -- `Kc y` is `K y` as a continuous linear map, by the definition of `Kc`.
    rfl

/-- **Smooth unitary frames along a cylinder.** Let `σ` be a nondegenerate two-form on `M`, `G` a
complex inner product space of half the real dimension of `M`, `f : ℝ × ℝ / pℤ → M` a map of the
cylinder, and `K y` complex structures on `T_(f y) M` compatible with `σ` which form a `Cⁿ` map into
the endomorphism bundle, so that `f` is `Cⁿ`. Then there are real-linear isomorphisms
`φ y : G ≃ T_(f y) M`, `Cⁿ` into the tangent bundle, which are complex linear for `K y` and carry
`Im ⟪·, ·⟫` to `σ`. -/
theorem IsNondegenerate.exists_contMDiff_unitary_frame_cylinder [FiniteDimensional ℝ E]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] (h : σ.IsNondegenerate)
    {K : ∀ y, AlmostComplexStructure (TangentSpace I (f y))}
    (hK : ∀ y, (h.symplecticFormAt (f y)).Compatible (K y))
    (hKs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n fun y ↦
      TotalSpace.mk' (E →L[ℝ] E) (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        (f y) (K y).toLinearMap.toContinuousLinearMap) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, G)) I.tangent n
        (fun q : (ℝ × AddCircle p) × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, φ y (Complex.I • v) = K y (φ y v)) ∧
      ∀ y v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨φ₀, hφ₀, hφ₀K⟩ := exists_continuous_complex_frame_cylinder (G := G) hKs.continuous
  obtain ⟨φ, hφ, hφK, hφσ, -⟩ := h.exists_contMDiff_unitary_frame_eqOn_of_frame hK hKs hφ₀ hφ₀K
    isOpen_empty isClosed_empty subset_rfl (by simp) (by simp)
  exact ⟨φ, hφ, hφK, hφσ⟩

/-- **Prescribing a unitary frame on an end of a cylinder, up to a loop.** Let `f` be a map of the
cylinder `ℝ × ℝ / pℤ` into `M` and `K y` complex structures on the tangent spaces along `f`. Let `φ`
be a `Cⁿ` unitary frame along `f`, and `ψ` one over the points `(s, θ)` with `ε s > T`, where
`ε = 1` for the end `s → ∞` and `ε = -1` for the end `s → -∞`. Then for every `T' > T` there are a
`Cⁿ` unitary frame `χ` along `f`, which is `φ` where `ε s ≤ T`, and a `Cⁿ` loop `g` of unitary
automorphisms of `G` with `χ(s, θ) = ψ(s, θ) ∘ g(θ)` where `ε s ≥ T'`. -/
theorem exists_contMDiff_unitary_frame_cylinder_eq_comp_loop
    {K : ∀ y, AlmostComplexStructure (TangentSpace I (f y))} {ε : ℝ} (hε : ε * ε = 1) {T T' : ℝ}
    (hTT' : T < T') {φ ψ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hφ : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, G)) I.tangent n
      (fun q : (ℝ × AddCircle p) × G ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)))
    (hφK : ∀ y v, φ y (Complex.I • v) = K y (φ y v))
    (hφσ : ∀ y v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im)
    (hψ : ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, G)) I.tangent n
      (fun q : (ℝ × AddCircle p) × G ↦ (⟨f q.1, ψ q.1 q.2⟩ : TangentBundle I M))
      ({y | T < ε * y.1} ×ˢ univ))
    (hψK : ∀ y : ℝ × AddCircle p, T < ε * y.1 → ∀ v, ψ y (Complex.I • v) = K y (ψ y v))
    (hψσ : ∀ y : ℝ × AddCircle p, T < ε * y.1 → ∀ v w,
      σ.eval₂ (f y) (ψ y v) (ψ y w) = (inner ℂ v w).im) :
    ∃ (χ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)) (g : AddCircle p → G ≃ₗᵢ[ℂ] G),
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, G)) I.tangent n
        (fun q : (ℝ × AddCircle p) × G ↦ (⟨f q.1, χ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, χ y (Complex.I • v) = K y (χ y v)) ∧
      (∀ y v w, σ.eval₂ (f y) (χ y v) (χ y w) = (inner ℂ v w).im) ∧
      (∀ v, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, G) n fun θ ↦ g θ v) ∧
      (∀ y, ε * y.1 ≤ T → χ y = φ y) ∧
      ∀ y, T' ≤ ε * y.1 → ∀ v, χ y v = ψ y (g y.2 v) := by
  obtain ⟨b, hTb, hbT'⟩ := exists_between hTT'
  obtain ⟨c, hbc, hcT'⟩ := exists_between hbT'
  obtain ⟨P, hP, hPm, -, hPT', hPid⟩ := exists_contDiff_monotone_truncation hTb hbc.le hcT'
  have hεε (a : ℝ) : ε * (ε * a) = a := by rw [← mul_assoc, hε, one_mul]
  have hh : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) n fun y : ℝ × AddCircle p ↦ ε * y.1 :=
    contMDiff_const.mul contMDiff_fst
  -- The retraction of the end, which moves the points beyond the height `T'` down to it.
  let r (y : ℝ × AddCircle p) : ℝ × AddCircle p := (ε * P (ε * y.1), y.2)
  have hr : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) n r :=
    (contMDiff_const.mul ((hP.of_le (mod_cast le_top)).contMDiff.comp hh)).prodMk contMDiff_snd
  have hb {y : ℝ × AddCircle p} (hy : b < ε * y.1) : T < ε * y.1 := hTb.trans hy
  obtain ⟨χ, k, hχ, hχK, hχσ, -, hkn, hχφ, hχψ⟩ :=
    exists_contMDiffOn_unitary_frame_eq_comp (Ω := univ) (V := {y | b < ε * y.1})
      (C := {y | c ≤ ε * y.1}) (isOpen_lt continuous_const hh.continuous) (subset_univ _)
      (fun y hy ↦ hbc.trans_le hy)
      (isOpen_univ.sdiff (isClosed_le continuous_const hh.continuous)) hφ.contMDiffOn
      (fun y _ ↦ hφK y) (fun y _ ↦ hφσ y) (hψ.mono (prod_mono_left fun _ ↦ hb))
      (fun y hy ↦ hψK y (hb hy)) (fun y hy ↦ hψσ y (hb hy)) hr.contMDiffOn
      (fun y hy ↦ by
        simp only [mem_ofPred_eq, r, hεε]
        rcases le_total (ε * y.1) c with h | h
        · rwa [hPid _ ⟨le_of_lt hy, h⟩]
        · exact hbc.trans_le ((hPid c ⟨hbc.le, le_rfl⟩).ge.trans (hPm h)))
      fun y hy ↦ by simp only [r, hPid _ ⟨le_of_lt hy.1, le_of_not_ge hy.2⟩, hεε]
  refine ⟨χ, fun θ ↦ k (ε * T', θ), contMDiffOn_univ.1 (univ_prod_univ ▸ hχ),
    fun y ↦ hχK y (mem_univ y), fun y ↦ hχσ y (mem_univ y), fun v θ ↦ ?_,
    fun y hy ↦ hχφ y (not_le.2 (hy.trans_lt (hTb.trans hbc))), fun y hy v ↦ ?_⟩
  · exact (hkn (ε * T', θ) (by simpa only [mem_ofPred_eq, hεε] using hbT') v).comp θ
      (contMDiffAt_const.prodMk contMDiffAt_id)
  · rw [hχψ y (hbT'.trans_le hy)]
    simp only [r, hPT' _ hy]

end TauCeti.SmoothTwoForm
