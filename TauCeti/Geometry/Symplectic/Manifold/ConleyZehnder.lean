/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.FrameTrivialization
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Maslov
public import TauCeti.Geometry.Symplectic.ConleyZehnder.FrameChange
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.ConleyZehnder.Parity
import TauCeti.Geometry.Symplectic.ExistsCompatible
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.UnitaryFrame
import TauCeti.Geometry.Symplectic.WittExtension
import TauCeti.LinearAlgebra.Eigenspace.Det
import TauCeti.Topology.VectorBundle.Contractible

/-!
# The Conley–Zehnder index of a path along a capped loop

Let `σ` be a smooth two-form on a manifold `M`, such as a symplectic form, and `(W, ω₀)` a
finite-dimensional symplectic vector space. A **symplectic frame** of the tangent bundle along a map
`f : Y → M` (`TauCeti.SmoothTwoForm.IsSymplecticFrame`) is a family of linear isomorphisms
`φ y : W ≃ T_(f y) M`, continuous into the tangent bundle, carrying `ω₀` to `σ`.

Let `γ : [0, 1] → M` be a path and `Φ(t) : T_(γ 0) M ≃ T_(γ t) M` a continuous family of linear
isomorphisms preserving `σ`, such as the linearized flow `dφ_t(γ 0)` of a Hamiltonian along an
orbit. Read in a symplectic frame `χ` along `γ`, it becomes the path
`t ↦ χ(t)⁻¹ ∘ Φ(t) ∘ χ(0)` of linear symplectic maps of `W`
(`TauCeti.SmoothTwoForm.framePath`), whose Conley–Zehnder index is
`TauCeti.SmoothTwoForm.frameConleyZehnderIndex`.

* **Change of frame.** Two symplectic frames `χ`, `χ'` along `γ` differ by the path
  `t ↦ χ(t)⁻¹ ∘ χ'(t)` of linear symplectic maps of `W`. When it is a loop, for instance when
  `γ` is a loop and both frames are periodic, the index read in `χ'` is the index read in `χ` minus
  twice the Maslov index of this loop
  (`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_sub_maslovIndex`).
* **Frames over a cap.** Let `f : Y → M` be a continuous map from a contractible space, for
  instance a disc bounding the loop `γ = f ∘ β` for a loop `β` in `Y`. Restricted along `β`, any
  two symplectic frames along `f` give the same index
  (`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_comp_eq`), even for different models `W`: the
  change of frame `y ↦ φ(y)⁻¹ ∘ φ'(y)` is defined on all of `Y`, so its loop along `β` has Maslov
  index zero. So the Conley–Zehnder index of `Φ` along the capped loop depends only on the cap
  `f`, not on the trivialization over it.
* **Existence.** When `σ` is nondegenerate and `M` is Hausdorff and σ-compact, there is a
  symplectic frame with any model of the right dimension along every continuous map from a
  contractible paracompact R₁ space
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticFrame`):
  a unitary frame for a compatible almost complex structure
  (`TauCeti.SmoothTwoForm.Compatible.exists_continuous_unitary_frame`), composed with a linear
  symplectomorphism of models. Along every continuous loop there is moreover a periodic symplectic
  frame (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticFrame_loop`), from a periodic
  unitary frame (`TauCeti.SmoothTwoForm.Compatible.exists_continuous_unitary_frame_loop`).

In capped Hamiltonian Floer theory `γ` is a contractible periodic orbit, `f` a cap of it and `Φ`
the linearized flow along `γ`; the index read in a frame over the cap is then the Conley–Zehnder
index of the capped orbit, which grades the generators of the capped Floer complex.

## Main definitions

* `TauCeti.SmoothTwoForm.IsSymplecticFrame`: a symplectic frame of the tangent bundle along a map.
* `TauCeti.SmoothTwoForm.framePath`: a path of linear isomorphisms along `γ`, read in a frame.
* `TauCeti.SmoothTwoForm.frameConleyZehnderIndex`: its Conley–Zehnder index in a symplectic frame.

## Main results

* `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_sub_maslovIndex`: the change of frame law.
* `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_mul_two_pi_eq_of_complex`: for frames with model
  `(G, Im ⟪·, ·⟫)` differing by complex automorphisms `k`, the index changes by twice the winding
  of `det k`; such a `k` exists for frames complex linear for an almost complex structure
  (`TauCeti.SmoothAlmostComplexStructure.exists_continuous_complex_frame_change`).
* `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_of_square`: frames along `γ` extended over a
  square, with change of frame a loop on every segment and constant along the far edge, give the
  same index.
* `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_comp_eq`: independence of the frame over a cap.
* `TauCeti.SmoothTwoForm.framePath_apply_eq_dysonSeriesLeft_trivializedCoeff_apply`,
  `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft`: for
  a frame `χ(t) = Φ(t) ∘ Ψ(t)` written relative to a family `Φ` with `Φ(0) = 1`, the path read in
  `χ` is the propagator of the trivialized coefficient `S(t) = -Ψ(t)⁻¹ Ψ'(t)`
  (`TauCeti.trivializedCoeff`), and the index read in `χ` is the index of that propagator.
* `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_reparam`: reading a family reparametrized by a
  map of the unit interval fixing its endpoints in the reparametrized frame gives the same index.
  The reparametrized family is again a family along the reparametrized curve
  (`TauCeti.SmoothTwoForm.continuous_family_reparam`,
  `TauCeti.SmoothTwoForm.eval₂_family_reparam`).
* `TauCeti.SmoothTwoForm.frameConleyZehnderIndex_comp_symm`: along the reversed loop, in the
  reversed frame, the family `Φ'(t) = Φ(1 - t) Φ(1)⁻¹` has the opposite index.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticFrame`: existence of symplectic frames,
  and `TauCeti.SmoothTwoForm.IsNondegenerate.exists_isSymplecticFrame_loop` of periodic ones along
  loops.
* `TauCeti.SmoothTwoForm.exists_int_frameConleyZehnderIndex_eq`: in a periodic frame, the index
  of a family from the identity whose endpoint fixes no nonzero vector is an integer.
* `TauCeti.SmoothTwoForm.exists_int_frameConleyZehnderIndex_eq_and_negOnePow_eq`: its parity,
  `(-1) ^ (n - k) = sign det (1 - P)` for the end value `P` of the family.
* `TauCeti.SmoothTwoForm.exists_int_frameConleyZehnderIndex_eq_of_seam`,
  `TauCeti.SmoothTwoForm.exists_int_frameConleyZehnderIndex_eq_and_negOnePow_eq_of_seam`: the same
  for a frame along a path carried from its start to its end by a map `D`, `χ 1 = D ∘ χ 0`, as a
  frame along a path seamed by a map `f` is by the differential of `f`, with the endpoint compared
  with `D` and the end value `D ∘ P` of the family.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the Conley–Zehnder index of a capped periodic orbit, in
  a trivialization extending over the cap).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Section 12.1 (the Conley–Zehnder grading of capped periodic orbits).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {ω₀ : SymplecticForm W} {ω' : SymplecticForm W'}
  {Y : Type*} [TopologicalSpace Y] {f : Y → M}

/-! ### Symplectic frames -/

variable (σ ω₀) in
/-- A **symplectic frame** of the tangent bundle along `f : Y → M`, with model a symplectic vector
space `(W, ω₀)`: linear isomorphisms `φ y : W ≃ T_(f y) M`, continuous into the tangent bundle,
carrying `ω₀` to the two-form `σ`. -/
structure IsSymplecticFrame (f : Y → M) (φ : ∀ y, W ≃L[ℝ] TangentSpace I (f y)) : Prop where
  /-- A symplectic frame is continuous into the tangent bundle. -/
  continuous : Continuous fun q : Y × W ↦ (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M)
  /-- A symplectic frame carries `ω₀` to `σ`. -/
  apply_apply (y : Y) (v w : W) : σ.eval₂ (f y) (φ y v) (φ y w) = ω₀ v w

namespace IsSymplecticFrame

variable {φ ψ : ∀ y, W ≃L[ℝ] TangentSpace I (f y)}

/-- A symplectic frame along `f` restricts to a symplectic frame along `f ∘ g`. -/
theorem comp (hφ : IsSymplecticFrame σ ω₀ f φ) {Z : Type*} [TopologicalSpace Z] {g : Z → Y}
    (hg : Continuous g) : IsSymplecticFrame σ ω₀ (f ∘ g) fun z ↦ φ (g z) :=
  ⟨hφ.continuous.comp ((hg.comp continuous_fst).prodMk continuous_snd),
    fun z ↦ hφ.apply_apply (g z)⟩

/-- A symplectic frame precomposed with a continuous family `A` of linear symplectomorphisms of
models `A(y) : W' ≃ W`, `y ↦ φ(y) ∘ A(y)`, is a symplectic frame with model `W'`. -/
theorem trans_of_continuous (hφ : IsSymplecticFrame σ ω₀ f φ) {A : Y → W' ≃L[ℝ] W}
    (hA : Continuous fun y ↦ (A y : W' →L[ℝ] W)) (hAω : ∀ y v w, ω₀ (A y v) (A y w) = ω' v w) :
    IsSymplecticFrame σ ω' f fun y ↦ (A y).trans (φ y) :=
  ⟨hφ.continuous.comp (continuous_fst.prodMk ((hA.comp continuous_fst).clm_apply continuous_snd)),
    fun y v w ↦ by simp only [ContinuousLinearEquiv.trans_apply, hφ.apply_apply, hAω]⟩

/-- A symplectic frame precomposed with a linear symplectomorphism of models `e : W' ≃ W` is a
symplectic frame with model `W'`. -/
theorem trans (hφ : IsSymplecticFrame σ ω₀ f φ) (e : W' ≃L[ℝ] W)
    (he : ∀ v w, ω₀ (e v) (e w) = ω' v w) : IsSymplecticFrame σ ω' f fun y ↦ e.trans (φ y) :=
  hφ.trans_of_continuous (A := fun _ ↦ e) continuous_const fun _ ↦ he

/-- Two symplectic frames along the same map differ by linear symplectic maps of the model:
`ψ(y)⁻¹ ∘ φ(y)` preserves `ω₀`. -/
theorem apply_trans_symm_apply (hφ : IsSymplecticFrame σ ω₀ f φ)
    (hψ : IsSymplecticFrame σ ω₀ f ψ) (y : Y) (v w : W) :
    ω₀ ((φ y).trans (ψ y).symm v) ((φ y).trans (ψ y).symm w) = ω₀ v w := by
  rw [← hψ.apply_apply y, ← hφ.apply_apply y]
  simp

/-- A symplectic frame along `f` is a symplectic frame along every map with the same values. -/
theorem congr (hφ : IsSymplecticFrame σ ω₀ f φ) {f' : Y → M} (hf : ∀ y, f' y = f y) :
    IsSymplecticFrame σ ω₀ f' φ :=
  ⟨hφ.continuous.congr fun q ↦ TotalSpace.ext (hf q.1).symm HEq.rfl,
    fun y v w ↦ (σ.eval₂_congr_basePoint (hf y) _ _).trans (hφ.apply_apply y v w)⟩

end IsSymplecticFrame

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A frame carrying `Im ⟪·, ·⟫_ℂ` on `G = ℂᵏ` to `σ`, such as a unitary frame for a compatible
almost complex structure, followed by a fixed linear symplectomorphism `(W, ω₀) ≃ (G, Im ⟪·, ·⟫_ℂ)`
of models, is a symplectic frame with model `(W, ω₀)`. -/
private theorem exists_isSymplecticFrame_trans_of_im_inner [FiniteDimensional ℝ W] {k : ℕ}
    (hW : finrank ℝ W = finrank ℝ (EuclideanSpace ℂ (Fin k)))
    {φ : ∀ y, EuclideanSpace ℂ (Fin k) ≃L[ℝ] TangentSpace I (f y)}
    (hφc : Continuous fun q : Y × EuclideanSpace ℂ (Fin k) ↦
      (⟨f q.1, φ q.1 q.2⟩ : TangentBundle I M))
    (hφ : ∀ y v w, σ.eval₂ (f y) (φ y v) (φ y w) = (inner ℂ v w).im) :
    ∃ e : W ≃L[ℝ] EuclideanSpace ℂ (Fin k),
      IsSymplecticFrame σ ω₀ f fun y ↦ e.trans (φ y) := by
  obtain ⟨e, he⟩ := SymplecticForm.exists_isSymplectomorphism ω₀ (imInnerSymplecticForm _) hW
  refine ⟨e.toContinuousLinearEquiv, IsSymplecticFrame.trans
    (⟨hφc, fun y v w ↦ ?_⟩ : IsSymplecticFrame σ (imInnerSymplecticForm _) f φ)
    e.toContinuousLinearEquiv fun v w ↦ he.apply v w⟩
  rw [hφ, imInnerSymplecticForm_apply]

omit [FiniteDimensional ℝ E] in
/-- The model `ℂᵏ`, `2 k = dim M`, of unitary frames of an even-dimensional manifold. -/
private theorem finrank_euclideanSpace_complex_eq (hE : Even (finrank ℝ E)) :
    finrank ℝ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) = finrank ℝ E := by
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin, Nat.two_mul_div_two_of_even hE]

/-- **Existence of symplectic frames.** Let `σ` be a fiberwise nondegenerate smooth two-form on a
Hausdorff σ-compact manifold, and `(W, ω₀)` a symplectic vector space of the dimension of `M`.
Along every continuous map `f` from a contractible paracompact R₁ space there is a symplectic
frame of the tangent bundle with model `(W, ω₀)`. -/
theorem IsNondegenerate.exists_isSymplecticFrame [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ W] [R1Space Y] [ParacompactSpace Y] [ContractibleSpace Y]
    (h : σ.IsNondegenerate) (hW : finrank ℝ W = finrank ℝ E) (hf : Continuous f) :
    ∃ φ, IsSymplecticFrame σ ω₀ f φ := by
  -- A unitary frame with model `ℂⁿ`, `2 n = dim M`, for a compatible almost complex structure.
  have hG := finrank_euclideanSpace_complex_eq (hW ▸ ω₀.even_finrank)
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨hG.symm.trans (finrank_real_of_complex _)⟩
  obtain ⟨J, hJ⟩ := h.exists_compatible
  obtain ⟨φ, hφc, -, -, hφ⟩ :=
    hJ.exists_continuous_unitary_frame (G := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) hf
  -- A linear symplectomorphism `(W, ω₀) ≃ (ℂⁿ, Im ⟪·, ·⟫)` moves the model to `W`.
  obtain ⟨e, he⟩ := exists_isSymplecticFrame_trans_of_im_inner (ω₀ := ω₀) (hW.trans hG.symm) hφc hφ
  exact ⟨_, he⟩

/-- **Existence of periodic symplectic frames.** Let `σ` be a fiberwise nondegenerate smooth
two-form on a Hausdorff σ-compact manifold, and `(W, ω₀)` a symplectic vector space of the
dimension of `M`. Along every continuous loop `f : [0, 1] → M`, `f 0 = f 1`, there is a symplectic
frame of the tangent bundle with model `(W, ω₀)` that takes the same value at the two ends of the
loop. -/
theorem IsNondegenerate.exists_isSymplecticFrame_loop [T2Space M] [SigmaCompactSpace M]
    [FiniteDimensional ℝ W] (h : σ.IsNondegenerate) (hW : finrank ℝ W = finrank ℝ E)
    {f : unitInterval → M} (hf : Continuous f) (hf₀₁ : f 0 = f 1) :
    ∃ φ, IsSymplecticFrame σ ω₀ f φ ∧ ∀ v, φ 0 v = φ 1 v := by
  -- A periodic unitary frame with model `ℂⁿ`, `2 n = dim M`, for a compatible almost complex
  -- structure.
  have hG := finrank_euclideanSpace_complex_eq (hW ▸ ω₀.even_finrank)
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨hG.symm.trans (finrank_real_of_complex _)⟩
  obtain ⟨J, hJ⟩ := h.exists_compatible
  obtain ⟨φ, hφc, -, -, hφ, hφ₀₁⟩ :=
    hJ.exists_continuous_unitary_frame_loop (G := EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) hf hf₀₁
  -- A fixed linear symplectomorphism of models keeps the frame periodic.
  obtain ⟨e, he⟩ := exists_isSymplecticFrame_trans_of_im_inner (ω₀ := ω₀) (hW.trans hG.symm) hφc hφ
  exact ⟨_, he, fun v ↦ hφ₀₁ (e v)⟩

/-! ### The Conley–Zehnder index in a symplectic frame -/

variable {γ : unitInterval → M} {χ χ' : ∀ t, W ≃L[ℝ] TangentSpace I (γ t)}
  {Φ : ∀ t, TangentSpace I (γ 0) ≃L[ℝ] TangentSpace I (γ t)}

/-- **A path read in a frame.** For a frame `χ` along a path `γ` and a continuous family of linear
isomorphisms `Φ(t) : T_(γ 0) M ≃ T_(γ t) M`, the path `t ↦ χ(t)⁻¹ ∘ Φ(t) ∘ χ(0)` of linear
automorphisms of the model `W`. -/
def framePath (hχ : Continuous fun q : unitInterval × W ↦
      (⟨γ q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M)) :
    Path ((((χ 0).trans (Φ 0)).trans (χ 0).symm : W ≃L[ℝ] W) : W →L[ℝ] W)
      ((((χ 0).trans (Φ 1)).trans (χ 1).symm : W ≃L[ℝ] W) : W →L[ℝ] W) where
  toFun t := (((χ 0).trans (Φ t)).trans (χ t).symm : W ≃L[ℝ] W)
  continuous_toFun :=
    continuous_trans_symm_of_continuous_frame (φ := fun t ↦ (χ 0).trans (Φ t))
      (hΦ.comp (continuous_fst.prodMk ((χ 0).continuous.comp continuous_snd))) hχ
  source' := rfl
  target' := rfl

/-- At time `t`, the path read in the frame `χ` is `χ(t)⁻¹ ∘ Φ(t) ∘ χ(0)`. -/
@[simp]
theorem framePath_apply (hχ : Continuous fun q : unitInterval × W ↦
      (⟨γ q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (t : unitInterval) (v : W) : framePath hχ hΦ t v = (χ t).symm (Φ t (χ 0 v)) :=
  (rfl)

/-- If `Φ` preserves `σ` and `χ` is a symplectic frame, the path read in `χ` runs through linear
symplectic maps of `(W, ω₀)`. -/
theorem apply_framePath_apply (hχ : IsSymplecticFrame σ ω₀ γ χ)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (t : unitInterval)
    (u v : W) :
    ω₀ (framePath hχ.continuous hΦ t u) (framePath hχ.continuous hΦ t v) = ω₀ u v := by
  rw [framePath_apply, framePath_apply, ← hχ.apply_apply t, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, hΦσ, hχ.apply_apply]

variable (ω₀) in
/-- **The Conley–Zehnder index in a symplectic frame.** The Conley–Zehnder index of the path
`t ↦ χ(t)⁻¹ ∘ Φ(t) ∘ χ(0)` of linear symplectic maps of `(W, ω₀)`, for a family `Φ` of linear
isomorphisms along `γ` preserving `σ`, read in a symplectic frame `χ` along `γ`. -/
def frameConleyZehnderIndex [FiniteDimensional ℝ W] (hχ : IsSymplecticFrame σ ω₀ γ χ)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) : ℝ :=
  ω₀.conleyZehnderIndex (framePath hχ.continuous hΦ) (apply_framePath_apply hχ hΦ hΦσ)

/-- The Conley–Zehnder index in a frame is the Conley–Zehnder index of the path read in it. -/
theorem frameConleyZehnderIndex_def [FiniteDimensional ℝ W] (hχ : IsSymplecticFrame σ ω₀ γ χ)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω₀ hχ hΦ hΦσ =
      ω₀.conleyZehnderIndex (framePath hχ.continuous hΦ) (apply_framePath_apply hχ hΦ hΦσ) :=
  (rfl)

/-- **Change of model.** Precomposing a symplectic frame with a linear symplectomorphism of
models `e : W' ≃ W` does not change the Conley–Zehnder index read in it. -/
theorem frameConleyZehnderIndex_trans [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
    (hχ : IsSymplecticFrame σ ω₀ γ χ) (e : W' ≃L[ℝ] W) (he : ∀ v w, ω₀ (e v) (e w) = ω' v w)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω' (hχ.trans e he) hΦ hΦσ = frameConleyZehnderIndex ω₀ hχ hΦ hΦσ := by
  -- Read in `e⁻¹ ∘ χ`, the path is the conjugate `e⁻¹ ∘ Ψ ∘ e` of the path `Ψ` read in `χ`.
  have he' : SymplecticForm.IsSymplectomorphism ω₀ ω' e.symm.toLinearEquiv :=
    SymplecticForm.isSymplectomorphism_iff.2 fun v w ↦ by
      simpa using (he (e.symm v) (e.symm w)).symm
  rw [frameConleyZehnderIndex_def, frameConleyZehnderIndex_def,
    ← SymplecticForm.conleyZehnderIndex_map_conj ω₀ e.symm he']
  exact ω'.conleyZehnderIndex_congr _ _ _ fun t ↦ by
    ext v
    rw [Path.map_coe, Function.comp_apply]
    simp

/-- **The path read in a frame relative to `Φ` is the propagator of the trivialized loop.** Let
`Φ(t) : T_(γ 0) M ≃ T_(γ t) M` be a family of linear maps along `γ` with `Φ(0) = 1`, and let
`χ(t) = Φ(t) ∘ Ψ(t)` be a frame along `γ` written relative to `Φ`, for a `C¹` family `Ψ` of
invertible maps `W → T_(γ 0) M`. Then the path `χ(t)⁻¹ ∘ Φ(t) ∘ χ(0)` read in `χ` is the
propagator of `ζ' = S(t) ζ` for the trivialized coefficient `S(t) = -Ψ(t)⁻¹ Ψ'(t)`. -/
theorem framePath_apply_eq_dysonSeriesLeft_trivializedCoeff_apply [CompleteSpace W]
    {Ψ : ℝ → W →L[ℝ] E}
    (hχ : Continuous fun q : unitInterval × W ↦ (⟨γ q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₀ : ∀ v, Φ 0 v = v) (hΨ : ContDiff ℝ 1 Ψ) (hΨi : ∀ t, (Ψ t).IsInvertible)
    (hχΨ : ∀ (t : unitInterval) v, χ t v = Φ t (Ψ t v)) (t : unitInterval) (v : W) :
    framePath hχ hΦ t v = dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t v := by
  -- The propagator of `ξ' = 0` is the identity, so the right side is `Ψ(t)⁻¹ (Ψ(0) v)`.
  rw [dysonSeriesLeft_trivializedCoeff_apply hΨ hΨi continuous_const, framePath_apply]
  simp only [dysonSeriesLeft_const, smul_zero, NormedSpace.exp_zero, one_apply_eq_self]
  -- Both sides are carried by `χ(t)` to `Φ(t) (Ψ(0) v)`.
  apply (χ t).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, hχΨ t, (hΨi t).self_apply_inverse, hχΨ 0]
  -- `Φ(0) = 1`; the vectors `Ψ(0) v` live in `T_(γ 0) M = E`, so the step is a term.
  exact congrArg (Φ t) ((hΦ₀ _).trans (congrArg (fun r : ℝ ↦ Ψ r v) Set.Icc.coe_zero))

/-- **The index in a frame relative to `Φ` is the index of the trivialized loop.** Under the
hypotheses of `TauCeti.SmoothTwoForm.framePath_apply_eq_dysonSeriesLeft_trivializedCoeff_apply`,
for a symplectic frame `χ` with model `(W, ω₀)` and a family `Φ` preserving `σ`, the
Conley–Zehnder index of `Φ` read in `χ` is the Conley–Zehnder index of any path `P` of linear
symplectic maps of `(W, ω₀)` that agrees on `[0, 1]` with the propagator of `ζ' = S(t) ζ` for the
trivialized coefficient `S(t) = -Ψ(t)⁻¹ Ψ'(t)`. -/
theorem frameConleyZehnderIndex_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft
    [FiniteDimensional ℝ W] (hχ : IsSymplecticFrame σ ω₀ γ χ) {Ψ : ℝ → W →L[ℝ] E}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΨ : ContDiff ℝ 1 Ψ) (hΨi : ∀ t, (Ψ t).IsInvertible)
    (hχΨ : ∀ (t : unitInterval) v, χ t v = Φ t (Ψ t v)) {A B : W →L[ℝ] W} (P : Path A B)
    (hP : ∀ t u v, ω₀ (P t u) (P t v) = ω₀ u v)
    (hPΨ : ∀ t : unitInterval, P t = dysonSeriesLeft (trivializedCoeff Ψ fun _ ↦ 0) t) :
    frameConleyZehnderIndex ω₀ hχ hΦ hΦσ = ω₀.conleyZehnderIndex P hP := by
  rw [frameConleyZehnderIndex_def]
  exact ω₀.conleyZehnderIndex_congr _ _ _ fun t ↦ ContinuousLinearMap.ext fun v ↦
    (framePath_apply_eq_dysonSeriesLeft_trivializedCoeff_apply hχ.continuous hΦ hΦ₀ hΨ hΨi hχΨ t
      v).trans (by rw [hPΨ])

omit [FiniteDimensional ℝ E] in
/-- A family `Φ` of linear maps along `γ`, continuous into the tangent bundle, reparametrized by a
continuous map `r` of the unit interval, is continuous into the tangent bundle along every curve
`γ'` with `γ' t = γ (r t)`. -/
theorem continuous_family_reparam
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    {r : unitInterval → unitInterval} (hr : Continuous r) {γ' : unitInterval → M}
    (hγ' : ∀ t, γ' t = γ (r t)) :
    Continuous fun q : unitInterval × TangentSpace I (γ' 0) ↦
      (⟨γ' q.1, Φ (r q.1) q.2⟩ : TangentBundle I M) :=
  (hΦ.comp ((hr.comp continuous_fst).prodMk continuous_snd)).congr fun q ↦
    TotalSpace.ext (hγ' q.1).symm HEq.rfl

omit [FiniteDimensional ℝ E] in
/-- A family `Φ` of linear maps along `γ` preserving `σ`, reparametrized by a map `r` of the unit
interval fixing `0`, preserves `σ` along every curve `γ'` with `γ' t = γ (r t)`. -/
theorem eval₂_family_reparam (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
    {r : unitInterval → unitInterval} (hr₀ : r 0 = 0) {γ' : unitInterval → M}
    (hγ' : ∀ t, γ' t = γ (r t)) (t : unitInterval) (u v : TangentSpace I (γ' 0)) :
    σ.eval₂ (γ' t) (Φ (r t) u) (Φ (r t) v) = σ.eval₂ (γ' 0) u v :=
  (σ.eval₂_congr_basePoint (hγ' t) _ _).trans
    ((hΦσ (r t) u v).trans (σ.eval₂_congr_basePoint (by rw [hγ' 0, hr₀]) _ _))

/-- **Reparametrization.** Let `r` be a continuous map of the unit interval fixing `0` and `1`.
Reading the family `t ↦ Φ (r t)` in the frame `t ↦ χ (r t)` gives the same Conley–Zehnder index
as reading `Φ` in `χ`: the path read in the reparametrized frame is the reparametrized path,
which is homotopic to it relative to its endpoints. The reparametrized frame and family are taken
as any frame `ψ` and family `Ψ` along a path `γ'` which agree with them as maps into the model
spaces, so that `γ'` may be `γ ∘ r` up to an equality of points, as for the loops of a cylinder
whose ends are given loops. -/
theorem frameConleyZehnderIndex_reparam [FiniteDimensional ℝ W]
    (hχ : IsSymplecticFrame σ ω₀ γ χ)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v)
    {r : unitInterval → unitInterval} (hr : Continuous r) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1)
    {γ' : unitInterval → M} {ψ : ∀ t, W ≃L[ℝ] TangentSpace I (γ' t)}
    {Ψ : ∀ t, TangentSpace I (γ' 0) ≃L[ℝ] TangentSpace I (γ' t)}
    (hψ : IsSymplecticFrame σ ω₀ γ' ψ)
    (hΨ : Continuous fun q : unitInterval × TangentSpace I (γ' 0) ↦
      (⟨γ' q.1, Ψ q.1 q.2⟩ : TangentBundle I M))
    (hΨσ : ∀ t u v, σ.eval₂ (γ' t) (Ψ t u) (Ψ t v) = σ.eval₂ (γ' 0) u v)
    (hψχ : ∀ t v, ψ t v = χ (r t) v) (hΨΦ : ∀ t v, Ψ t v = Φ (r t) v) :
    frameConleyZehnderIndex ω₀ hψ hΨ hΨσ = frameConleyZehnderIndex ω₀ hχ hΦ hΦσ := by
  -- Read in `ψ`, the family `Ψ` is the path read in `χ` reparametrized by `r`.
  have hpt (t : unitInterval) : framePath hψ.continuous hΨ t =
      (framePath hχ.continuous hΦ).reparam r hr hr₀ hr₁ t := by
    ext v
    rw [Path.coe_reparam, Function.comp_apply, framePath_apply, framePath_apply]
    have h₀ : (ψ 0 v : E) = χ 0 v := (hψχ 0 v).trans (congrArg (fun s ↦ (χ s v : E)) hr₀)
    exact (ψ t).symm_apply_eq.2 (((hΨΦ t _).trans (congrArg (Φ (r t)) h₀)).trans
      ((hψχ t _).trans ((χ (r t)).apply_symm_apply _)).symm)
  rw [frameConleyZehnderIndex_def, frameConleyZehnderIndex_def,
    ω₀.conleyZehnderIndex_congr _ _ _ hpt]
  exact (ω₀.conleyZehnderIndex_eq_of_homotopy (Path.Homotopy.reparam _ r hr hr₀ hr₁)
    fun p ↦ apply_framePath_apply hχ hΦ hΦσ _).symm

/-- **The reflection identity along a loop.** Let `χ` be a symplectic frame along `γ`, and `Φ` a
family of linear maps along `γ` preserving `σ` which starts at the identity, such as the
linearized flow along a one-periodic orbit. Along the reversed loop `t ↦ γ (1 - t)`, read in the
reversed frame `t ↦ χ (1 - t)`, a family `Φ'` with `Φ'(t) ∘ Φ(1) = Φ(1 - t)`, that is
`Φ'(t) = Φ(1 - t) Φ(1)⁻¹`, has the opposite Conley–Zehnder index. For the linearized flow of a
Hamiltonian `H` along a one-periodic orbit `x`, `Φ'` is the linearized flow of the reflected
Hamiltonian `H∨_t = -H_{-t}` along the reflected orbit `x∨(t) = x(-t)`. -/
theorem frameConleyZehnderIndex_comp_symm [FiniteDimensional ℝ W]
    (hχ : IsSymplecticFrame σ ω₀ γ χ)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hΦ₀ : ∀ v, Φ 0 v = v)
    {Φ' : ∀ t, TangentSpace I (γ (unitInterval.symm 0)) ≃L[ℝ]
      TangentSpace I (γ (unitInterval.symm t))}
    (hΦ' : Continuous fun q : unitInterval × TangentSpace I (γ (unitInterval.symm 0)) ↦
      (⟨γ (unitInterval.symm q.1), Φ' q.1 q.2⟩ : TangentBundle I M))
    (hΦ'σ : ∀ t u v, σ.eval₂ (γ (unitInterval.symm t)) (Φ' t u) (Φ' t v) =
      σ.eval₂ (γ (unitInterval.symm 0)) u v)
    (hΦ'Φ : ∀ t v, Φ' t (Φ 1 v) = Φ (unitInterval.symm t) v) :
    frameConleyZehnderIndex ω₀ (γ := γ ∘ unitInterval.symm)
        (hχ.comp unitInterval.continuous_symm) hΦ' hΦ'σ =
      -frameConleyZehnderIndex ω₀ hχ hΦ hΦσ := by
  rw [frameConleyZehnderIndex_def, frameConleyZehnderIndex_def]
  refine ω₀.conleyZehnderIndex_eq_neg_of_apply_apply_eq _ _ _ _ ?_ fun t v ↦ ?_
  · ext v
    simp [hΦ₀]
  · -- `χ(1 - t)⁻¹ Φ'(t) χ(1) χ(1)⁻¹ Φ(1) χ(0) = χ(1 - t)⁻¹ Φ(1 - t) χ(0)`.
    have h₁ (w : W) : χ (unitInterval.symm 0) w = χ 1 w := by rw [unitInterval.symm_zero]
    simpa [h₁] using hΦ'Φ t (χ 0 v)

/-- **The index of a nondegenerate return map is an integer.** Let `χ` be a symplectic frame along
`γ` carried from its value at the start to its value at the end by a map
`D : T_(γ 0) M → T_(γ 1) M`, `χ 1 = D ∘ χ 0`, as a frame along a path seamed by a map `f` is by
the differential of `f`, and let `Φ` be a family of linear maps along `γ` preserving `σ` which
starts at the identity and whose endpoint `Φ(1)` agrees with `D` on no nonzero vector, as the
linearized flow along a nondegenerate seamed orbit does. Then the Conley–Zehnder index of `Φ`
read in `χ` is an integer. -/
theorem exists_int_frameConleyZehnderIndex_eq_of_seam [FiniteDimensional ℝ W]
    (hχ : IsSymplecticFrame σ ω₀ γ χ) {D : TangentSpace I (γ 0) → TangentSpace I (γ 1)}
    (hχ₁ : ∀ v, χ 1 v = D (χ 0 v))
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΦ₁ : ∀ v, Φ 1 v = D v → v = 0) :
    ∃ k : ℤ, frameConleyZehnderIndex ω₀ hχ hΦ hΦσ = k := by
  -- Read in `χ`, the path starts at the identity of the model.
  have hA : (1 : W →L[ℝ] W) = (((χ 0).trans (Φ 0)).trans (χ 0).symm : W ≃L[ℝ] W) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    -- Unfold the composite pointwise: its middle factor `Φ 0` maps `T_(γ 0) M` to itself only
    -- up to the definitional equality of tangent spaces, which `simp` lemmas cannot match.
    change v = (χ 0).symm (Φ 0 (χ 0 v))
    rw [hΦ₀, ContinuousLinearEquiv.symm_apply_apply]
  -- and its endpoint `χ(1)⁻¹ ∘ Φ(1) ∘ χ(0)` fixes no nonzero vector of the model.
  have hB : End.eigenspace (((((χ 0).trans (Φ 1)).trans (χ 1).symm : W ≃L[ℝ] W) : W →L[ℝ] W) :
      W →ₗ[ℝ] W) 1 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
    rw [End.mem_eigenspace_iff, one_smul] at hv
    -- The same unfolding of the composite, applied to `v`.
    have hv' : (χ 1).symm (Φ 1 (χ 0 v)) = v := hv
    exact (χ 0).map_eq_zero_iff.1 (hΦ₁ _ (((χ 1).symm_apply_eq.1 hv').trans (hχ₁ v)))
  obtain ⟨k, hk, -⟩ := ω₀.exists_int_conleyZehnderIndex_eq_of_one
    ((framePath hχ.continuous hΦ).cast hA rfl) (apply_framePath_apply hχ hΦ hΦσ) hB
  exact ⟨k, (ω₀.conleyZehnderIndex_congr (framePath hχ.continuous hΦ)
    ((framePath hχ.continuous hΦ).cast hA rfl) _ fun _ ↦ rfl).trans hk⟩

/-- **The index of a nondegenerate return map is an integer.** Let `χ` be a symplectic frame along
`γ` taking the same values at the two ends, for instance a periodic frame along a loop, and let `Φ`
be a family of linear maps along `γ` preserving `σ` which starts at the identity and whose endpoint
`Φ(1)` fixes no nonzero vector, as the linearized flow along a nondegenerate periodic orbit does.
Then the Conley–Zehnder index of `Φ` read in `χ` is an integer. -/
theorem exists_int_frameConleyZehnderIndex_eq [FiniteDimensional ℝ W]
    (hχ : IsSymplecticFrame σ ω₀ γ χ) (hχ₁ : ∀ v, χ 0 v = χ 1 v)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hΦ₀ : ∀ v, Φ 0 v = v)
    (hΦ₁ : ∀ v, Φ 1 v = v → v = 0) :
    ∃ k : ℤ, frameConleyZehnderIndex ω₀ hχ hΦ hΦσ = k :=
  exists_int_frameConleyZehnderIndex_eq_of_seam hχ (D := fun v ↦ v) (fun v ↦ (hχ₁ v).symm) hΦ hΦσ
    hΦ₀ hΦ₁

/-- **The parity of the index in a seamed frame.** Let `χ` be a symplectic frame along a path `γ`
in a manifold of dimension `2 n`, carried from its value at the start to its value at the end by
a map `D : T_(γ 0) M → T_(γ 1) M`, `χ 1 = D ∘ χ 0`, and let `Φ` be a continuous family of linear
maps along `γ` preserving `σ`, starting at the identity, whose end value is `D ∘ P` for an
endomorphism `P` of `T_(γ 0) M` without the eigenvalue `1`, such as the linearized flow along a
nondegenerate seamed orbit, where `P` is its return map. Then the Conley–Zehnder index of `Φ`
read in `χ` is an integer `k` with `(-1) ^ (n - k) = sign det (1 - P)`. -/
theorem exists_int_frameConleyZehnderIndex_eq_and_negOnePow_eq_of_seam [FiniteDimensional ℝ W]
    (hχ : IsSymplecticFrame σ ω₀ γ χ) {D : TangentSpace I (γ 0) → TangentSpace I (γ 1)}
    (hχ₁ : ∀ v, χ 1 v = D (χ 0 v))
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hΦ₀ : ∀ v, Φ 0 v = v)
    {P : TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)} (hP : ∀ v, Φ 1 v = D (P v))
    (hPdet : LinearMap.det (1 - P) ≠ 0) :
    ∃ k : ℤ, frameConleyZehnderIndex ω₀ hχ hΦ hΦσ = k ∧
      ((((finrank ℝ E / 2 : ℕ) : ℤ) - k).negOnePow : ℤ) =
        SignType.sign (LinearMap.det (1 - P)) := by
  -- Read in `χ`, the path starts at the identity of the model.
  have hA : (1 : W →L[ℝ] W) = (((χ 0).trans (Φ 0)).trans (χ 0).symm : W ≃L[ℝ] W) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change v = (χ 0).symm (Φ 0 (χ 0 v))
    rw [hΦ₀, ContinuousLinearEquiv.symm_apply_apply]
  -- Its end value is the conjugate of `P` by `χ 0`, as `χ 1 = D ∘ χ 0`.
  have hsymm (w : TangentSpace I (γ 0)) : (χ 1).symm (D w) = (χ 0).symm w :=
    (χ 1).symm_apply_eq.2 (by rw [hχ₁, ContinuousLinearEquiv.apply_symm_apply])
  have hdet : LinearMap.det (1 - (((((χ 0).trans (Φ 1)).trans (χ 1).symm : W ≃L[ℝ] W) :
      W →L[ℝ] W) : W →ₗ[ℝ] W)) = LinearMap.det (1 - P) := by
    rw [← LinearMap.det_conj _ (χ 0).symm.toLinearEquiv]
    congr 1
    refine LinearMap.ext fun v ↦ ?_
    change v - (χ 1).symm (Φ 1 (χ 0 v)) = (χ 0).symm (χ 0 v - P (χ 0 v))
    rw [hP, map_sub, ContinuousLinearEquiv.symm_apply_apply, hsymm]
  have hB : End.eigenspace (((((χ 0).trans (Φ 1)).trans (χ 1).symm : W ≃L[ℝ] W) : W →L[ℝ] W) :
      W →ₗ[ℝ] W) 1 = ⊥ := by
    rw [← End.det_smul_one_sub_ne_zero_iff, one_smul, hdet]
    exact hPdet
  have hW : finrank ℝ W = finrank ℝ E := (χ 0).toLinearEquiv.finrank_eq
  obtain ⟨k, hk, hpar⟩ := ω₀.exists_int_conleyZehnderIndex_eq_of_one
    ((framePath hχ.continuous hΦ).cast hA rfl) (apply_framePath_apply hχ hΦ hΦσ) hB
  refine ⟨k, ?_, ?_⟩
  · exact (ω₀.conleyZehnderIndex_congr (framePath hχ.continuous hΦ)
      ((framePath hχ.continuous hΦ).cast hA rfl) _ fun _ ↦ rfl).trans hk
  · rw [← hW, ← hdet]
    exact hpar

/-- **The parity of the index in a periodic frame.** Let `χ` be a symplectic frame along a loop
`γ` in a manifold of dimension `2 n` that takes the same values at the two ends of the loop, and
let `Φ` be a continuous family of linear maps along `γ` preserving `σ`, starting at the identity,
whose end value is an endomorphism `P` of `T_(γ 0) M` without the eigenvalue `1`, such as the
linearized flow along a nondegenerate periodic orbit. Then the Conley–Zehnder index of `Φ` read in
`χ` is an integer `k` with `(-1) ^ (n - k) = sign det (1 - P)`. -/
theorem exists_int_frameConleyZehnderIndex_eq_and_negOnePow_eq [FiniteDimensional ℝ W]
    (hχ : IsSymplecticFrame σ ω₀ γ χ) (hχ₁ : ∀ v, χ 0 v = χ 1 v)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) (hΦ₀ : ∀ v, Φ 0 v = v)
    {P : TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)} (hP : ∀ v, Φ 1 v = P v)
    (hPdet : LinearMap.det (1 - P) ≠ 0) :
    ∃ k : ℤ, frameConleyZehnderIndex ω₀ hχ hΦ hΦσ = k ∧
      ((((finrank ℝ E / 2 : ℕ) : ℤ) - k).negOnePow : ℤ) =
        SignType.sign (LinearMap.det (1 - P)) :=
  exists_int_frameConleyZehnderIndex_eq_and_negOnePow_eq_of_seam hχ (D := fun v ↦ v)
    (fun v ↦ (hχ₁ v).symm) hΦ hΦσ hΦ₀ hP hPdet

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The change of frame `t ↦ χ(t)⁻¹ ∘ χ'(t)` between two frames along `γ`, possibly with different
models, takes the same value at the two ends when both frames are carried from their values at the
start to their values at the end by the same map `D : T_(γ 0) M → T_(γ 1) M`, `χ 1 = D ∘ χ 0` and
`χ' 1 = D ∘ χ' 0`, as frames along a path seamed by a map `f` are by the differential of `f`: this
is the loop condition of `TauCeti.SmoothTwoForm.transitionLoop`. -/
theorem trans_symm_zero_eq_trans_symm_one_of_seam {χ' : ∀ t, W' ≃L[ℝ] TangentSpace I (γ t)}
    {D : TangentSpace I (γ 0) → TangentSpace I (γ 1)} (h : ∀ v, χ 1 v = D (χ 0 v))
    (h' : ∀ v, χ' 1 v = D (χ' 0 v)) :
    (χ' 0).trans (χ 0).symm = (χ' 1).trans (χ 1).symm := by
  ext v
  rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply, h', eq_comm,
    ContinuousLinearEquiv.symm_apply_eq, h, ContinuousLinearEquiv.apply_symm_apply]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The change of frame `t ↦ χ(t)⁻¹ ∘ χ'(t)` between two frames along `γ`, possibly with different
models, takes the same value at the two ends when both frames do: this is the loop condition of
`TauCeti.SmoothTwoForm.transitionLoop`. -/
theorem trans_symm_zero_eq_trans_symm_one {χ' : ∀ t, W' ≃L[ℝ] TangentSpace I (γ t)}
    (h : ∀ v, χ 0 v = χ 1 v) (h' : ∀ v, χ' 0 v = χ' 1 v) :
    (χ' 0).trans (χ 0).symm = (χ' 1).trans (χ 1).symm :=
  trans_symm_zero_eq_trans_symm_one_of_seam (D := fun v ↦ v) (fun v ↦ (h v).symm)
    fun v ↦ (h' v).symm

/-- The change of frame from `χ` to `χ'` along `γ`, the path `t ↦ χ(t)⁻¹ ∘ χ'(t)` of linear
automorphisms of the model, as a loop when it is one (`hper`). -/
def transitionLoop (hχ : Continuous fun q : unitInterval × W ↦
      (⟨γ q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχ' : Continuous fun q : unitInterval × W ↦
      (⟨γ q.1, χ' q.1 q.2⟩ : TangentBundle I M))
    (hper : (χ' 0).trans (χ 0).symm = (χ' 1).trans (χ 1).symm) :
    Path (((χ' 0).trans (χ 0).symm : W ≃L[ℝ] W) : W →L[ℝ] W)
      (((χ' 0).trans (χ 0).symm : W ≃L[ℝ] W) : W →L[ℝ] W) where
  toFun t := ((χ' t).trans (χ t).symm : W ≃L[ℝ] W)
  continuous_toFun := continuous_trans_symm_of_continuous_frame hχ' hχ
  source' := rfl
  target' := by rw [hper]

/-- At time `t` the change of frame from `χ` to `χ'` is `χ(t)⁻¹ ∘ χ'(t)`. -/
@[simp]
theorem transitionLoop_apply
    (hχ : Continuous fun q : unitInterval × W ↦
      (⟨γ q.1, χ q.1 q.2⟩ : TangentBundle I M))
    (hχ' : Continuous fun q : unitInterval × W ↦
      (⟨γ q.1, χ' q.1 q.2⟩ : TangentBundle I M))
    (hper : (χ' 0).trans (χ 0).symm = (χ' 1).trans (χ 1).symm) (t : unitInterval) (v : W) :
    transitionLoop hχ hχ' hper t v = (χ t).symm (χ' t v) :=
  (rfl)

/-- The change of frame between two symplectic frames runs through linear symplectic maps of the
model. -/
theorem apply_transitionLoop_apply (hχ : IsSymplecticFrame σ ω₀ γ χ)
    (hχ' : IsSymplecticFrame σ ω₀ γ χ')
    (hper : (χ' 0).trans (χ 0).symm = (χ' 1).trans (χ 1).symm) (t : unitInterval) (u v : W) :
    ω₀ (transitionLoop hχ.continuous hχ'.continuous hper t u)
      (transitionLoop hχ.continuous hχ'.continuous hper t v) = ω₀ u v := by
  simpa using hχ'.apply_trans_symm_apply hχ t u v

/-- **Change of frame.** Let `χ` and `χ'` be symplectic frames along `γ` whose change of frame
`t ↦ χ(t)⁻¹ ∘ χ'(t)` is a loop, for instance periodic frames along a loop. Then the
Conley–Zehnder index of `Φ` read in `χ'` is its index read in `χ` minus twice the Maslov index
of the change of frame. -/
theorem frameConleyZehnderIndex_eq_sub_maslovIndex [FiniteDimensional ℝ W]
    (hχ : IsSymplecticFrame σ ω₀ γ χ) (hχ' : IsSymplecticFrame σ ω₀ γ χ')
    (hper : (χ' 0).trans (χ 0).symm = (χ' 1).trans (χ 1).symm)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω₀ hχ' hΦ hΦσ = frameConleyZehnderIndex ω₀ hχ hΦ hΦσ -
      2 * ω₀.maslovIndex (transitionLoop hχ.continuous hχ'.continuous hper)
        (apply_transitionLoop_apply hχ hχ' hper) := by
  -- The inverse change of frame `t ↦ χ'(t)⁻¹ ∘ χ(t)` is a loop as well.
  have hper' : (χ 0).trans (χ' 0).symm = (χ 1).trans (χ' 1).symm := by
    ext v
    simpa using congrArg (fun e : W ≃L[ℝ] W ↦ e.symm v) hper
  -- Read in `χ'`, the path is `g(t)⁻¹ Ψ(t) g(0)` for the path `Ψ` read in `χ`.
  rw [frameConleyZehnderIndex_def, frameConleyZehnderIndex_def]
  refine Eq.trans ?_ (ω₀.conleyZehnderIndex_frameChange
    (transitionLoop hχ.continuous hχ'.continuous hper) (apply_transitionLoop_apply hχ hχ' hper)
    (transitionLoop hχ'.continuous hχ.continuous hper') (fun t u ↦ by simp) _ _)
  exact ω₀.conleyZehnderIndex_congr _ _ _ fun t ↦ by
    ext v
    rw [SymplecticForm.frameChange_apply]
    simp

/-- **Frames along `γ` extended over a square.** Let `ψ` and `ψ'` be symplectic frames along a map
`g` of the unit square whose change of frame `p ↦ ψ(p)⁻¹ ∘ ψ'(p)` takes the same value at the two
ends of every segment `s = const` and is constant along the edge `s = 1`. Then symplectic frames
`χ`, `χ'` along `γ` which agree with `ψ` and `ψ'` on the edge `s = 0` give the same Conley–Zehnder
index of `Φ`: their change of frame is contracted through loops over the square. -/
theorem frameConleyZehnderIndex_eq_of_square [FiniteDimensional ℝ W]
    (hχ : IsSymplecticFrame σ ω₀ γ χ) (hχ' : IsSymplecticFrame σ ω₀ γ χ')
    {g : unitInterval × unitInterval → M} {ψ ψ' : ∀ p, W ≃L[ℝ] TangentSpace I (g p)}
    (hψ : IsSymplecticFrame σ ω₀ g ψ) (hψ' : IsSymplecticFrame σ ω₀ g ψ')
    (hχψ : ∀ t v, χ t v = ψ (0, t) v) (hχψ' : ∀ t v, χ' t v = ψ' (0, t) v)
    (hper : ∀ s, (ψ' (s, 0)).trans (ψ (s, 0)).symm = (ψ' (s, 1)).trans (ψ (s, 1)).symm)
    (hone : ∀ t, (ψ' (1, t)).trans (ψ (1, t)).symm = (ψ' (1, 0)).trans (ψ (1, 0)).symm)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex ω₀ hχ' hΦ hΦσ = frameConleyZehnderIndex ω₀ hχ hΦ hΦσ := by
  -- Along `γ` the change of frame is that of `ψ` and `ψ'` along the edge `s = 0`.
  have hedge (t : unitInterval) : (χ' t).trans (χ t).symm = (ψ' (0, t)).trans (ψ (0, t)).symm := by
    ext v
    rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply, hχψ']
    -- `χ t` and `ψ (0, t)` take values in the tangent spaces at `γ t` and `g (0, t)`, equal only
    -- definitionally, so the inverse is cancelled by explicit terms rather than `rw`.
    exact (χ t).symm_apply_eq.2 ((hχψ t _).trans ((ψ (0, t)).apply_symm_apply _)).symm
  have hloop := (hedge 0).trans ((hper 0).trans (hedge 1).symm)
  rw [frameConleyZehnderIndex_eq_sub_maslovIndex hχ hχ' hloop]
  suffices hm : ω₀.maslovIndex (transitionLoop hχ.continuous hχ'.continuous hloop)
      (apply_transitionLoop_apply hχ hχ' hloop) = 0 by
    rw [hm, Int.cast_zero, mul_zero, sub_zero]
  -- The change of frame over the square is a homotopy through loops from the change of frame
  -- along `γ` to the constant loop at its value at the corner `(1, 0)`.
  let F : C(unitInterval × unitInterval, W →L[ℝ] W) :=
    ⟨fun p ↦ ((ψ' p).trans (ψ p).symm : W ≃L[ℝ] W),
      continuous_trans_symm_of_continuous_frame hψ'.continuous hψ.continuous⟩
  refine (ω₀.maslovIndex_eq_of_homotopy _
    (Path.refl (((ψ' (1, 0)).trans (ψ (1, 0)).symm : W ≃L[ℝ] W) : W →L[ℝ] W)) F
    (hψ'.apply_trans_symm_apply hψ) (fun t ↦ ?_) (fun t ↦ ?_) (fun s ↦ ?_)).trans
    (ω₀.maslovIndex_refl _ _)
  · ext v
    rw [transitionLoop_apply, ContinuousMap.coe_mk, ContinuousLinearEquiv.coe_coe, ← hedge t,
      ContinuousLinearEquiv.trans_apply]
  · rw [Path.refl_apply, ContinuousMap.coe_mk, hone t]
  · rw [ContinuousMap.coe_mk, hper s]

/-- **The Conley–Zehnder index over a cap does not depend on the frame.** Let `f : Y → M` be a
continuous map from a contractible space, `β` a loop in `Y`, and `Φ` a family of linear
isomorphisms preserving `σ` along the loop `f ∘ β`. Restricted along `β`, any two symplectic frames
along `f`, with any two models, give the same Conley–Zehnder index of `Φ`. -/
theorem frameConleyZehnderIndex_comp_eq [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
    [ContractibleSpace Y] {φ : ∀ y, W ≃L[ℝ] TangentSpace I (f y)}
    {φ' : ∀ y, W' ≃L[ℝ] TangentSpace I (f y)} (hφ : IsSymplecticFrame σ ω₀ f φ)
    (hφ' : IsSymplecticFrame σ ω' f φ') {y₀ : Y} (β : Path y₀ y₀)
    {Φ : ∀ t, TangentSpace I (f (β 0)) ≃L[ℝ] TangentSpace I (f (β t))}
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (f (β 0)) ↦
      (⟨f (β q.1), Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (f (β t)) (Φ t u) (Φ t v) = σ.eval₂ (f (β 0)) u v) :
    frameConleyZehnderIndex ω' (hφ'.comp β.continuous) hΦ hΦσ =
      frameConleyZehnderIndex ω₀ (hφ.comp β.continuous) hΦ hΦσ := by
  -- Move the model of `φ'` to `(W, ω₀)` by a linear symplectomorphism `e : W ≃ W'`.
  have hdim : finrank ℝ W = finrank ℝ W' :=
    ((φ y₀).toLinearEquiv.finrank_eq).trans (φ' y₀).toLinearEquiv.finrank_eq.symm
  obtain ⟨e, he⟩ := SymplecticForm.exists_isSymplectomorphism ω₀ ω' hdim
  have he' : ∀ v w, ω' (e.toContinuousLinearEquiv v) (e.toContinuousLinearEquiv w) = ω₀ v w :=
    he.apply
  have hφ'' := hφ'.trans e.toContinuousLinearEquiv he'
  rw [← frameConleyZehnderIndex_trans (hφ'.comp β.continuous) e.toContinuousLinearEquiv he']
  -- Both frames are now frames with model `W`; their change of frame is defined on all of `Y`.
  rw [frameConleyZehnderIndex_eq_sub_maslovIndex (hφ.comp β.continuous) (hφ''.comp β.continuous)
    (congrArg (fun y ↦ (e.toContinuousLinearEquiv.trans (φ' y)).trans (φ y).symm)
      (β.source.trans β.target.symm))]
  have ha := continuous_trans_symm_of_continuous_frame
    (φ := fun y ↦ e.toContinuousLinearEquiv.trans (φ' y)) (ψ := φ) hφ''.continuous hφ.continuous
  rw [ω₀.maslovIndex_congr _ (β.map ha) _ fun t ↦ by ext v; simp,
    ω₀.maslovIndex_map_eq_zero ha (hφ''.apply_trans_symm_apply hφ), Int.cast_zero, mul_zero,
    sub_zero]

/-! ### Complex frames -/

section Complex

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- **Change of frame by complex automorphisms.** Let `ψ` and `ψ'` be symplectic frames along `γ`
with model `(G, Im ⟪·, ·⟫)` whose change of frame is a loop, and suppose that they differ by complex
automorphisms of the model, `ψ t = ψ' t ∘ k t`. Then for every continuous lift `θ` of the normalized
determinant of `k` through `Circle.exp`, `2π` times the Conley–Zehnder index of `Φ` read in `ψ'` is
`2π` times its index read in `ψ` plus `2 (θ 1 - θ 0)`: the change of frame is the loop `k⁻¹` of
unitary maps, whose Maslov index is minus the winding of `det k`, and the index changes
by minus twice its Maslov index. -/
theorem frameConleyZehnderIndex_mul_two_pi_eq_of_complex {ψ ψ' : ∀ t, G ≃L[ℝ] TangentSpace I (γ t)}
    (hψ : IsSymplecticFrame σ (imInnerSymplecticForm G) γ ψ)
    (hψ' : IsSymplecticFrame σ (imInnerSymplecticForm G) γ ψ')
    (hper : (ψ' 0).trans (ψ 0).symm = (ψ' 1).trans (ψ 1).symm) {k : unitInterval → G ≃L[ℂ] G}
    (hk : ∀ t v, ψ t v = ψ' t (k t v)) {θ : unitInterval → ℝ} (hθ : Continuous θ)
    (hθk : ∀ t, Circle.exp (θ t) = (k t).normalizedDet)
    (hΦ : Continuous fun q : unitInterval × TangentSpace I (γ 0) ↦
      (⟨γ q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ t u v, σ.eval₂ (γ t) (Φ t u) (Φ t v) = σ.eval₂ (γ 0) u v) :
    frameConleyZehnderIndex (imInnerSymplecticForm G) hψ' hΦ hΦσ * (2 * Real.pi) =
      frameConleyZehnderIndex (imInnerSymplecticForm G) hψ hΦ hΦσ * (2 * Real.pi) +
        2 * (θ 1 - θ 0) := by
  have hm := SymplecticForm.maslovIndex_imInnerSymplecticForm_mul_two_pi_eq
    (transitionLoop hψ.continuous hψ'.continuous hper) (apply_transitionLoop_apply hψ hψ' hper)
    (k := fun t ↦ (k t).symm)
    (fun t v ↦ by
      rw [transitionLoop_apply, ContinuousLinearEquiv.symm_apply_eq, hk,
        ContinuousLinearEquiv.apply_symm_apply])
    (θ := fun t ↦ -θ t) hθ.neg
    fun t ↦ by rw [Circle.exp_neg, hθk, ContinuousLinearEquiv.normalizedDet_symm]
  rw [frameConleyZehnderIndex_eq_sub_maslovIndex hψ hψ' hper hΦ hΦσ]
  linear_combination (-2 : ℝ) * hm

end Complex

end TauCeti.SmoothTwoForm
