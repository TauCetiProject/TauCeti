/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Fibrewise
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import all TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Fibrewise
import all TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Naturality
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import TauCeti.Topology.VectorBundle.Coordinates.Apply

/-!
# Pseudoholomorphic discs in the fibres of a complex vector bundle

Let `E → B` be a smooth complex vector bundle of finite rank over a manifold, with a continuous
fibre norm, and let `J` be a smooth family of almost complex structures on its fibres: for `b : B`
and `x ∈ E_b`, `J b x` is a real endomorphism of `E_b`, equal to multiplication by `i` at `x = 0`
and with square `-1` for `x` near `0`. The model is the restriction `TX|_C` of the tangent bundle of
an almost complex manifold to a pseudoholomorphic curve `C`, with the almost complex structure of
`X` read on `T_zX` in exponential coordinates at `z ∈ C`.

For `ξ ∈ E_b` the disc `pseudoholomorphicDisc (J b) t ξ : ℂ → E_b`
(`TauCeti.pseudoholomorphicDisc`) is defined on the fibre itself, without choosing a frame. This
file shows that these discs form one smooth family over `B`. Over a compact set `K` of base points
there are one bound `c` for the first jets and one bound `t₀` for the rescaling factors such that,
for `0 < t ≤ t₀`, near `K` and for `‖ξ‖ ≤ c`, the disc is `C¹` on the disc of radius `t / 2`, solves
the Cauchy–Riemann equation there with centre `0` and first jet `ξ`, and depends smoothly on `b`,
`ξ` and the point (`TauCeti.exists_pos_forall_contMDiffAt_pseudoholomorphicDisc`).

## Proof

In the trivialization `A_b : F ≃ E_b` of the bundle at a point `b₀` the structures become a smooth
family on the fixed space `F`, for which smooth dependence on parameters is known. The
trivialization is complex linear but in general not isometric. By naturality of the discs under
complex-linear isomorphisms of bounded distortion, `A_b` carries the discs of the structures on `F`
to those of `J b`, for `b` near `b₀` and `t` and `ξ` small. The discs in the fibres are thus read in
every trivialization as smooth families, and no compatibility between different trivializations has
to be arranged. Finitely many trivializations cover `K`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public noncomputable section

open Bundle Complex Metric Set Function Filter
open scoped NNReal Topology Manifold ContDiff

namespace TauCeti

universe u v

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ EB H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type v} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, NormedSpace ℂ (E b)] [FiberBundle F E] [VectorBundle ℝ F E] [VectorBundle ℂ F E]

/-! ### Reading a fibrewise structure in a trivialization -/

section Coordinates

/-- The inverse of the preferred trivialization at `b₀`, as a complex-linear isomorphism of the
model fibre with the fibre at a point `b` of its base set. -/
private def fibreEquiv (b₀ : B) {b : B} (hb : b ∈ (trivializationAt F E b₀).baseSet) :
    F ≃L[ℂ] E b :=
  ((trivializationAt F E b₀).continuousLinearEquivAt ℂ b hb).symm

omit [VectorBundle ℝ F E] in
private theorem fibreEquiv_apply {b₀ b : B} (hb : b ∈ (trivializationAt F E b₀).baseSet) (x : F) :
    fibreEquiv (E := E) b₀ hb x = (trivializationAt F E b₀).symm b x := by
  simp [fibreEquiv]

omit [VectorBundle ℝ F E] in
private theorem fibreEquiv_symm_apply {b₀ b : B} (hb : b ∈ (trivializationAt F E b₀).baseSet)
    (ξ : E b) : (fibreEquiv (F := F) b₀ hb).symm ξ = (trivializationAt F E b₀ ⟨b, ξ⟩).2 := by
  simp [fibreEquiv]

variable (I) in
/-- A fibrewise structure `J` read in the preferred chart and trivialization at `b₀`. -/
private def coordStructure (J : ∀ b, E b → E b →L[ℝ] E b) (b₀ : B) (p : EB) (x : F) :
    F →L[ℝ] F :=
  ContinuousLinearMap.inCoordinates F E F E b₀ ((extChartAt I b₀).symm p) b₀
    ((extChartAt I b₀).symm p)
    (J ((extChartAt I b₀).symm p) ((trivializationAt F E b₀).symm ((extChartAt I b₀).symm p) x))

/-- The trivialization carries the structure read in coordinates to the original one. -/
private theorem apply_fibreEquiv (J : ∀ b, E b → E b →L[ℝ] E b) {b₀ b : B}
    (hb : b ∈ (trivializationAt F E b₀).baseSet) (hbc : b ∈ (chartAt H b₀).source) (x v : F) :
    J b (fibreEquiv b₀ hb x) (fibreEquiv b₀ hb v) =
      fibreEquiv b₀ hb (coordStructure I J b₀ (extChartAt I b₀ b) x v) := by
  have hbs : (extChartAt I b₀).symm (extChartAt I b₀ b) = b :=
    (extChartAt I b₀).left_inv (by rwa [extChartAt_source])
  rw [coordStructure, hbs, fibreEquiv_apply, fibreEquiv_apply, fibreEquiv_apply,
    ContinuousLinearMap.symm_inCoordinates_apply hb hb]

omit [ChartedSpace H B] [VectorBundle ℝ F E] in
/-- The trivialization at `b₀` sends the zero vector to the zero vector at `b₀`. -/
private theorem mk_symm_zero {b₀ b : B} (hb : b = b₀) :
    (⟨b, (trivializationAt F E b₀).symm b 0⟩ : TotalSpace F E) = ⟨b₀, 0⟩ := by
  subst hb
  rw [← fibreEquiv_apply (mem_baseSet_trivializationAt F E b), map_zero]

omit [VectorBundle ℂ F E] in
/-- A map into the total space which is smooth in the trivialization at `b₀` is smooth. -/
private theorem contMDiffAt_of_eventuallyEq_mk_symm {m : ℕ∞ω}
    [ContMDiffVectorBundle m F E I] {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : Type*}
    [TopologicalSpace P] [ChartedSpace HP P] {b₀ : B} {f : P → TotalSpace F E} {β : P → B}
    {G : P → F} {y : P} (hβ : ContMDiffAt IP I m β y)
    (hy : β y ∈ (trivializationAt F E b₀).baseSet) (hG : ContMDiffAt IP 𝓘(ℝ, F) m G y)
    (hf : ∀ᶠ y' in 𝓝 y, f y' = ⟨β y', (trivializationAt F E b₀).symm (β y') (G y')⟩) :
    ContMDiffAt IP (I.prod 𝓘(ℝ, F)) m f y := by
  refine (((trivializationAt F E b₀).contMDiffAt_symm
    ((trivializationAt F E b₀).mk_mem_target.2 hy)).comp y
      (hβ.prodMk hG)).congr_of_eventuallyEq ?_
  filter_upwards [hf, hβ.continuousAt.eventually
    ((trivializationAt F E b₀).open_baseSet.mem_nhds hy)] with y' hy' hb
  rw [hy', (trivializationAt F E b₀).mk_symm hb]
  rfl

variable [I.Boundaryless]

omit [VectorBundle ℂ F E] in
/-- The chart and trivialization at `b₀` give smooth coordinates on the total space near the zero
vector at `b₀`. -/
private theorem contMDiffAt_symm_coord {m : ℕ∞ω} [IsManifold I m B] [ContMDiffVectorBundle m F E I]
    (b₀ : B) : ContMDiffAt 𝓘(ℝ, EB × F) (I.prod 𝓘(ℝ, F)) m
      (fun q : EB × F ↦ (⟨(extChartAt I b₀).symm q.1,
        (trivializationAt F E b₀).symm ((extChartAt I b₀).symm q.1) q.2⟩ : TotalSpace F E))
      (extChartAt I b₀ b₀, 0) := by
  have hb₀ : (extChartAt I b₀).symm (extChartAt I b₀ b₀) = b₀ := extChartAt_to_inv b₀
  exact contMDiffAt_of_eventuallyEq_mk_symm (β := fun q : EB × F ↦ (extChartAt I b₀).symm q.1)
    (((contMDiffOn_extChartAt_symm b₀).contMDiffAt (extChartAt_target_mem_nhds b₀)).comp
      (extChartAt I b₀ b₀, (0 : F)) contDiff_fst.contMDiff.contMDiffAt)
    (by simpa only [hb₀] using mem_baseSet_trivializationAt F E b₀)
    contDiff_snd.contMDiff.contMDiffAt (.of_forall fun _ ↦ rfl)

/-- If the structure is of class `C^m` near the zero vector at `b₀`, it is so in coordinates. -/
private theorem contDiffAt_coordStructure {m : ℕ∞ω} [IsManifold I m B]
    [ContMDiffVectorBundle m F E I] {J : ∀ b, E b → E b →L[ℝ] E b} {b₀ : B}
    (hJ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] F)) m
      (fun v : TotalSpace F E ↦
        (⟨v.proj, J v.proj v.snd⟩ : TotalSpace (F →L[ℝ] F) fun b ↦ E b →L[ℝ] E b)) ⟨b₀, 0⟩) :
    ContDiffAt ℝ m (uncurry (coordStructure (F := F) I J b₀)) (extChartAt I b₀ b₀, 0) := by
  have hb₀ : (extChartAt I b₀).symm (extChartAt I b₀ b₀) = b₀ := extChartAt_to_inv b₀
  rw [contMDiffAt_hom_bundle] at hJ
  have h := contMDiffAt_symm_coord (I := I) (F := F) (E := E) (m := m) b₀
  refine (ContMDiffAt.comp_of_eq hJ.2 h (mk_symm_zero hb₀)).contDiffAt

omit [VectorBundle ℂ F E] [I.Boundaryless] in
/-- The coordinates `(p, x)` of the total space given by the chart and the trivialization at `b₀`
are smooth. -/
private theorem contMDiffAt_coord {m : ℕ∞ω} [IsManifold I m B] [ContMDiffVectorBundle m F E I]
    {b₀ : B} {v : TotalSpace F E} (hv : v.proj ∈ (trivializationAt F E b₀).baseSet)
    (hvc : v.proj ∈ (chartAt H b₀).source) :
    ContMDiffAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, EB × F) m
      (fun v : TotalSpace F E ↦ (extChartAt I b₀ v.proj, (trivializationAt F E b₀ v).2)) v :=
  ((contMDiffAt_extChartAt' hvc).comp v (contMDiffAt_proj E)).prodMk_space
    (((trivializationAt F E b₀).contMDiffAt
      ((trivializationAt F E b₀).mem_source.2 hv)).snd)

/-- In coordinates, a structure which is multiplication by `i` along the zero section and squares to
`-1` near the zero vector at `b₀` is standard at `0` and squares to `-1` near `0`. -/
private theorem eventually_coordStructure [IsManifold I 0 B] {J : ∀ b, E b → E b →L[ℝ] E b} {b₀ : B}
    (hJ0 : ∀ b v, J b 0 v = Complex.I • v)
    (hJJ : ∀ᶠ v : TotalSpace F E in 𝓝 ⟨b₀, 0⟩, ∀ w, J v.proj v.snd (J v.proj v.snd w) = -w) :
    (∀ᶠ p in 𝓝 (extChartAt I b₀ b₀), ∀ v : F, coordStructure I J b₀ p 0 v = Complex.I • v) ∧
      ∀ᶠ q in 𝓝 (extChartAt I b₀ b₀, (0 : F)), ∀ v,
        coordStructure I J b₀ q.1 q.2 (coordStructure I J b₀ q.1 q.2 v) = -v := by
  have hb₀ : (extChartAt I b₀).symm (extChartAt I b₀ b₀) = b₀ := extChartAt_to_inv b₀
  have hbase : ∀ᶠ p in 𝓝 (extChartAt I b₀ b₀), p ∈ (extChartAt I b₀).target ∧
      (extChartAt I b₀).symm p ∈ (trivializationAt F E b₀).baseSet :=
    Filter.Eventually.and (extChartAt_target_mem_nhds b₀) <|
      (continuousAt_extChartAt_symm b₀).eventually ((trivializationAt F E b₀).open_baseSet.mem_nhds
        (by simpa only [hb₀] using mem_baseSet_trivializationAt F E b₀))
  -- At a point `b` of the chart, `A (J_p x v) = J_b (A x) (A v)` for the trivialization `A`.
  have hA (p : EB) (hp : p ∈ (extChartAt I b₀).target ∧
      (extChartAt I b₀).symm p ∈ (trivializationAt F E b₀).baseSet) (x v : F) :
      fibreEquiv b₀ hp.2 (coordStructure I J b₀ p x v) =
        J ((extChartAt I b₀).symm p) (fibreEquiv b₀ hp.2 x) (fibreEquiv b₀ hp.2 v) := by
    have h := apply_fibreEquiv (I := I) J hp.2
      (by simpa only [extChartAt_source] using (extChartAt I b₀).map_target hp.1) x v
    rwa [(extChartAt I b₀).right_inv hp.1, eq_comm] at h
  refine ⟨hbase.mono fun p hp v ↦ (fibreEquiv (F := F) (E := E) b₀ hp.2).injective ?_, ?_⟩
  · rw [hA p hp, map_zero, hJ0, map_smul]
  · have hcont := (contMDiffAt_symm_coord (I := I) (F := F) (E := E) (m := 0) b₀).continuousAt
    have hv : ∀ᶠ q : EB × F in 𝓝 (extChartAt I b₀ b₀, 0), ∀ w,
        J ((extChartAt I b₀).symm q.1) ((trivializationAt F E b₀).symm
          ((extChartAt I b₀).symm q.1) q.2) (J ((extChartAt I b₀).symm q.1)
            ((trivializationAt F E b₀).symm ((extChartAt I b₀).symm q.1) q.2) w) = -w := by
      refine hcont.eventually (p := fun v : TotalSpace F E ↦
        ∀ w, J v.proj v.snd (J v.proj v.snd w) = -w) ?_
      have h0 := mk_symm_zero (F := F) (E := E) hb₀
      dsimp only
      rwa [h0]
    filter_upwards [hv, (continuous_fst.tendsto (extChartAt I b₀ b₀, (0 : F))).eventually hbase]
      with q hq hp v
    refine (fibreEquiv (F := F) (E := E) b₀ hp.2).injective ?_
    rw [hA q.1 hp, hA q.1 hp, map_neg]
    simpa only [fibreEquiv_apply] using hq (fibreEquiv b₀ hp.2 v)

end Coordinates

/-! ### Uniform comparison with the model fibre -/

section Bounds

variable [FiniteDimensional ℂ F] [ContinuousFiberNorm F E]

omit [VectorBundle ℝ F E] in
/-- Near `b₀` the preferred trivialization at `b₀` and its inverse are bounded by one constant. -/
private theorem exists_eventually_norm_fibreEquiv_le [LocallyCompactSpace B] (b₀ : B) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ b in 𝓝 b₀, ∃ hb : b ∈ (trivializationAt F E b₀).baseSet,
      ‖(fibreEquiv b₀ hb : F →L[ℂ] E b)‖ ≤ M ∧ ‖((fibreEquiv b₀ hb).symm : E b →L[ℂ] F)‖ ≤ M := by
  set e := trivializationAt F E b₀
  obtain ⟨K, hK, hKe, hKc⟩ := local_compact_nhds
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E b₀))
  obtain ⟨C, C', hC⟩ := e.exists_norm_symm_le_and_norm_le_of_isCompact ℂ hKc hKe
  refine ⟨1 + C + C', by linarith [C.coe_nonneg, C'.coe_nonneg], ?_⟩
  filter_upwards [hK] with b hb
  refine ⟨hKe hb, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_⟩
  · rw [ContinuousLinearEquiv.coe_coe, fibreEquiv_apply]
    refine ((hC b hb x).1).trans ?_
    gcongr
    linarith [C'.coe_nonneg]
  · obtain ⟨x, rfl⟩ := (fibreEquiv (F := F) b₀ (hKe hb)).surjective ξ
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, fibreEquiv_apply]
    refine ((hC b hb x).2).trans ?_
    gcongr
    linarith [C.coe_nonneg]

end Bounds

/-! ### Local families of discs -/

section Local

variable [FiniteDimensional ℂ F] [∀ b, FiniteDimensional ℂ (E b)]

/-- The properties of the discs of the structure `J b` in the fibre at `b`, for first jets of norm
at most `c`, and the smooth dependence of the discs on all their variables near the fibre at `b`. -/
private structure IsDiscPoint (I : ModelWithCorners ℝ EB H) (J : ∀ b, E b → E b →L[ℝ] E b) (n : ℕ)
    (c t : ℝ) (b : B) : Prop where
  disc : ∀ ξ : E b, ‖ξ‖ ≤ c → ContDiffOn ℝ 1 (pseudoholomorphicDisc (J b) t ξ) (ball 0 (t / 2)) ∧
    fderiv ℝ (pseudoholomorphicDisc (J b) t ξ) 0 1 = ξ ∧
    (∀ z ∈ ball (0 : ℂ) (t / 2), fderiv ℝ (pseudoholomorphicDisc (J b) t ξ) z 1 +
      J b (pseudoholomorphicDisc (J b) t ξ z)
        (fderiv ℝ (pseudoholomorphicDisc (J b) t ξ) z Complex.I) = 0) ∧
    ∀ a : ℂ, ‖a‖ = 1 → ∀ z,
      pseudoholomorphicDisc (J b) t (a • ξ) z = pseudoholomorphicDisc (J b) t ξ (a * z)
  contMDiffAt : n ≠ 0 → ∀ ξ : E b, ‖ξ‖ < c → ∀ z ∈ ball (0 : ℂ) (t / 2),
    ContMDiffAt ((I.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, F)) 1
      (fun q : TotalSpace F E × ℂ ↦
        (⟨q.1.proj, pseudoholomorphicDisc (J q.1.proj) t q.1.snd q.2⟩ : TotalSpace F E))
          (⟨b, ξ⟩, z) ∧
    ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) n
      (fun v : TotalSpace F E ↦
        (⟨v.proj, pseudoholomorphicDisc (J v.proj) t v.snd z⟩ : TotalSpace F E)) ⟨b, ξ⟩

omit [VectorBundle ℝ F E] [VectorBundle ℂ F E] [FiniteDimensional ℂ F] in
/-- The properties `IsDiscPoint` persist for a smaller bound of the first jets. -/
private theorem IsDiscPoint.mono {J : ∀ b, E b → E b →L[ℝ] E b} {n : ℕ} {c c' t : ℝ} {b : B}
    (h : IsDiscPoint (F := F) I J n c t b) (hc : c' ≤ c) : IsDiscPoint (F := F) I J n c' t b :=
  ⟨fun ξ hξ ↦ h.disc ξ (hξ.trans hc), fun hn ξ hξ ↦ h.contMDiffAt hn ξ (hξ.trans_le hc)⟩

/-- The properties of a disc are carried over by a complex-linear isomorphism. -/
private theorem disc_props_map {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (A : V ≃L[ℂ] W) {J : V → V →L[ℝ] V}
    {J' : W → W →L[ℝ] W} (hJ : ∀ x v, J' (A x) (A v) = A (J x v)) {u : ℂ → V} {ξ : V} {ε : ℝ}
    (hu : ContDiffOn ℝ 1 u (ball 0 ε)) (hu1 : fderiv ℝ u 0 1 = ξ)
    (hCR : ∀ z ∈ ball (0 : ℂ) ε, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0) :
    ContDiffOn ℝ 1 (fun z ↦ A (u z)) (ball 0 ε) ∧ fderiv ℝ (fun z ↦ A (u z)) 0 1 = A ξ ∧
      ∀ z ∈ ball (0 : ℂ) ε, fderiv ℝ (fun z ↦ A (u z)) z 1 +
        J' (A (u z)) (fderiv ℝ (fun z ↦ A (u z)) z Complex.I) = 0 := by
  have hd (z w : ℂ) : fderiv ℝ (fun z ↦ A (u z)) z w = A (fderiv ℝ u z w) := by
    simp [fderiv_equiv_comp]
  refine ⟨?_, by rw [hd, hu1], fun z hz ↦ ?_⟩
  · simpa [Function.comp_def] using (A.restrictScalars' ℝ).contDiff.comp_contDiffOn hu
  · rw [hd, hd, hJ, ← map_add, hCR z hz, map_zero]

variable [I.Boundaryless] [FiniteDimensional ℝ EB] [ContinuousFiberNorm F E]

/-- The discs in the fibres near `b₀` are the images under the trivialization at `b₀` of the discs
of the structures read in coordinates, which are small after rescaling by `t`. -/
private theorem exists_forall_pseudoholomorphicDisc_eq_fibreEquiv {n : ℕ} [IsManifold I (n + 2) B]
    [ContMDiffVectorBundle (n + 2) F E I] {J : ∀ b, E b → E b →L[ℝ] E b} {b₀ : B}
    (hJ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] F)) (n + 2)
      (fun v : TotalSpace F E ↦
        (⟨v.proj, J v.proj v.snd⟩ : TotalSpace (F →L[ℝ] F) fun b ↦ E b →L[ℝ] E b)) ⟨b₀, 0⟩)
    (hJ0 : ∀ b v, J b 0 v = Complex.I • v)
    (hJJ : ∀ᶠ v : TotalSpace F E in 𝓝 ⟨b₀, 0⟩, ∀ w, J v.proj v.snd (J v.proj v.snd w) = -w) {η : ℝ}
    (hη : 0 < η) :
    ∃ c > 0, ∃ t₀ > (0 : ℝ), ∃ r : ℝ,
      (∀ t ∈ Ioc 0 t₀, ∀ p ∈ ball (extChartAt I b₀ b₀) r,
        RescaledSmall (coordStructure (F := F) I J b₀ p) η t ∧ ∀ x ∈ closedBall (0 : F) 4,
          ContDiffAt ℝ (n + 2) (uncurry (coordStructure (F := F) I J b₀)) (p, t • x)) ∧
      ∀ᶠ b in 𝓝 b₀, b ∈ (chartAt H b₀).source ∧ extChartAt I b₀ b ∈ ball (extChartAt I b₀ b₀) r ∧
        ∃ hb : b ∈ (trivializationAt F E b₀).baseSet,
          (∀ ξ : E b, ‖(fibreEquiv (F := F) b₀ hb).symm ξ‖ ≤ c⁻¹ * ‖ξ‖) ∧
          ∀ t ∈ Ioc 0 t₀, ∀ ξ : E b, ‖ξ‖ ≤ c → ∀ z, pseudoholomorphicDisc (J b) t ξ z =
            fibreEquiv b₀ hb (pseudoholomorphicDisc (coordStructure I J b₀ (extChartAt I b₀ b)) t
              ((fibreEquiv b₀ hb).symm ξ) z) := by
  have := FiniteDimensional.completeSpace ℂ F
  have := Manifold.locallyCompact_of_finiteDimensional (M := B) I
  have : IsManifold I 0 B := .of_le (n := (n + 2 : ℕ∞ω)) bot_le
  have : ContMDiffVectorBundle 0 F E I := .of_le (n := (n + 2 : ℕ∞ω)) bot_le
  obtain ⟨M, hM, hMb⟩ := exists_eventually_norm_fibreEquiv_le (F := F) (E := E) b₀
  obtain ⟨η₁, hη₁, hmap⟩ := exists_pos_forall_pseudoholomorphicDisc_map.{u, v} F M
  obtain ⟨h0, h2⟩ := eventually_coordStructure (I := I) hJ0 hJJ
  -- The structures read in coordinates are `η'`-small, where `η' ≤ η` and `M² η' ≤ η₁`.
  set η' := min η (η₁ / M ^ 2)
  have hη' : 0 < η' := lt_min hη (by positivity)
  have hη'₁ : M ^ 2 * η' ≤ η₁ :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  obtain ⟨r, hr, t₁, ht₁, hsmall⟩ :=
    exists_pos_forall_rescaledSmall (contDiffAt_coordStructure hJ) h0 h2 hη'
  have hle {t : ℝ} (ht : t ∈ Ioc 0 (t₁ / M)) : t ∈ Ioc 0 t₁ :=
    ⟨ht.1, ht.2.trans (div_le_self ht₁.le hM)⟩
  refine ⟨M⁻¹, by positivity, t₁ / M, by positivity, r, fun t ht p hp ↦ ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hsmall t (hle ht) p (ball_subset_closedBall hp)
    exact ⟨h₁.mono (min_le_left _ _), h₂⟩
  filter_upwards [hMb, (chartAt H b₀).open_source.mem_nhds (mem_chart_source H b₀),
    (continuousAt_extChartAt (I := I) b₀).eventually (ball_mem_nhds _ hr)] with b hb hbc hbr
  obtain ⟨hb, hA, hA'⟩ := hb
  have hsymm (ξ : E b) : ‖(fibreEquiv (F := F) b₀ hb).symm ξ‖ ≤ M * ‖ξ‖ :=
    ((fibreEquiv (F := F) b₀ hb).symm : E b →L[ℂ] F).le_of_opNorm_le hA' ξ
  refine ⟨hbc, hbr, hb, by simpa only [inv_inv] using hsymm, fun t ht ξ hξ z ↦ ?_⟩
  have hξ1 : ‖ξ‖ ≤ 1 := hξ.trans (inv_le_one_of_one_le₀ hM)
  have hξ' : ‖(fibreEquiv (F := F) b₀ hb).symm ξ‖ ≤ 1 := (hsymm ξ).trans <| by
    rw [← mul_inv_cancel₀ (by positivity : M ≠ 0)]
    gcongr
  have hJb := apply_fibreEquiv (I := I) J hb hbc
  have hbt := fun t ht ↦ (hsmall t ht _ (ball_subset_closedBall hbr)).1
  -- The structure on the fibre at `b` is `η₁`-small after rescaling by `t ≤ t₁ / M`.
  have hsE : RescaledSmall (J b) η₁ t := by
    have := (hbt t₁ ⟨ht₁, le_rfl⟩).map hA hA' hJb (div_pos ht.1 ht₁)
      (by rw [div_mul_eq_mul_div, div_le_one ht₁]; exact (le_div_iff₀ (by positivity)).1 ht.2)
    rw [div_mul_cancel₀ _ ht₁.ne'] at this
    exact this.mono hη'₁
  have := hmap (fibreEquiv b₀ hb) hA hA' _ (J b) t
    ((hbt t (hle ht)).mono ((min_le_right _ _).trans (div_le_self hη₁.le (one_le_pow₀ hM)))) hsE
    hJb _ hξ' (by rwa [ContinuousLinearEquiv.apply_symm_apply]) z
  rwa [ContinuousLinearEquiv.apply_symm_apply] at this

/-- Near every point `b₀` the discs in the fibres have the properties `IsDiscPoint`, with one bound
for the first jets and all small rescaling factors. -/
private theorem exists_pos_eventually_isDiscPoint {n : ℕ} [IsManifold I (n + 2) B]
    [ContMDiffVectorBundle (n + 2) F E I] {J : ∀ b, E b → E b →L[ℝ] E b} {b₀ : B}
    (hJ : ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] F)) (n + 2)
      (fun v : TotalSpace F E ↦
        (⟨v.proj, J v.proj v.snd⟩ : TotalSpace (F →L[ℝ] F) fun b ↦ E b →L[ℝ] E b)) ⟨b₀, 0⟩)
    (hJ0 : ∀ b v, J b 0 v = Complex.I • v)
    (hJJ : ∀ᶠ v : TotalSpace F E in 𝓝 ⟨b₀, 0⟩, ∀ w, J v.proj v.snd (J v.proj v.snd w) = -w) :
    ∃ c > 0, ∃ t₀ > (0 : ℝ), ∀ᶠ b in 𝓝 b₀, ∀ t ∈ Ioc 0 t₀, IsDiscPoint (F := F) I J n c t b := by
  obtain ⟨η₁, hη₁, hprops⟩ := exists_pos_forall_pseudoholomorphicDisc_props F
  obtain ⟨η₂, hη₂, hsmooth⟩ := exists_pos_forall_contDiffOn_pseudoholomorphicDisc F
  obtain ⟨c, hc, t₀, ht₀, r, hcoord, hev⟩ :=
    exists_forall_pseudoholomorphicDisc_eq_fibreEquiv hJ hJ0 hJJ (lt_min hη₁ hη₂)
  refine ⟨c, hc, t₀, ht₀, hev.eventually_nhds.mono fun b hbn t ht ↦ ?_⟩
  obtain ⟨hbc, hbr, hb, hsymm, heq⟩ := hbn.self_of_nhds
  refine ⟨fun ξ hξ ↦ ?_, fun hn ξ hξ z hz ↦ ?_⟩
  · have hξ' : ‖(fibreEquiv (F := F) b₀ hb).symm ξ‖ ≤ 1 := (hsymm ξ).trans <| by
      rwa [inv_mul_le_one₀ hc]
    obtain ⟨hu, hu1, hCR, hrot⟩ :=
      hprops ht.1 ((hcoord t ht _ hbr).1.mono (min_le_left _ _)) _ hξ'
    have h := disc_props_map (fibreEquiv b₀ hb) (apply_fibreEquiv (I := I) J hb hbc) hu hu1 hCR
    rw [ContinuousLinearEquiv.apply_symm_apply, ← funext (heq t ht ξ hξ)] at h
    refine ⟨h.1, h.2.1, fun z hz ↦ ?_, fun a ha z ↦ ?_⟩
    · have := h.2.2 z hz
      rwa [← heq t ht ξ hξ] at this
    · rw [heq t ht _ (by rwa [norm_smul, ha, one_mul]), heq t ht ξ hξ, map_smul, hrot a ha]
  · have : IsManifold I 1 B := .of_le (n := (n + 2 : ℕ∞ω)) (by
      exact_mod_cast (by omega : 1 ≤ n + 2))
    have : ContMDiffVectorBundle 1 F E I := .of_le (n := (n + 2 : ℕ∞ω)) (by
      exact_mod_cast (by omega : 1 ≤ n + 2))
    have : IsManifold I n B := .of_le (n := (n + 2 : ℕ∞ω)) (by
      exact_mod_cast (by omega : n ≤ n + 2))
    have : ContMDiffVectorBundle n F E I := .of_le (n := (n + 2 : ℕ∞ω)) (by
      exact_mod_cast (by omega : n ≤ n + 2))
    obtain ⟨hjoint, hfix⟩ := hsmooth ht.1 isOpen_ball hn
      (fun p hp ↦ (hcoord t ht p hp).1.mono (min_le_right _ _)) fun p hp ↦ (hcoord t ht p hp).2
    have hξ' : (trivializationAt F E b₀ ⟨b, ξ⟩).2 ∈ ball (0 : F) 1 := by
      rw [← fibreEquiv_symm_apply hb, mem_ball_zero_iff]
      exact (hsymm ξ).trans_lt (by rwa [inv_mul_lt_one₀ hc])
    have hmem := mk_mem_prod hbr hξ'
    -- Near `(b, ξ)`, the discs are read in the trivialization at `b₀`.
    have hv : ∀ᶠ v : TotalSpace F E in 𝓝 ⟨b, ξ⟩, ∀ z, pseudoholomorphicDisc (J v.proj) t v.snd z =
        (trivializationAt F E b₀).symm v.proj (pseudoholomorphicDisc
          (coordStructure I J b₀ (extChartAt I b₀ v.proj)) t (trivializationAt F E b₀ v).2 z) := by
      filter_upwards [(FiberBundle.continuous_proj F E).continuousAt.eventually hbn,
        (ContinuousFiberNorm.continuous_norm (F := F) (E := E)).continuousAt.eventually
          (Iio_mem_nhds hξ)] with v ⟨_, _, hvb, _, hveq⟩ hvn z
      rw [hveq t ht v.snd (le_of_lt hvn) z, fibreEquiv_symm_apply, fibreEquiv_apply]
    refine ⟨contMDiffAt_of_eventuallyEq_mk_symm ((contMDiffAt_proj E).comp _ contMDiffAt_fst) hb
      (((hjoint.contDiffAt (((isOpen_ball.prod isOpen_ball).prod isOpen_ball).mem_nhds
        (mk_mem_prod hmem hz))).contMDiffAt.comp (⟨b, ξ⟩, z)
          (((contMDiffAt_coord hb hbc).comp _ contMDiffAt_fst).prodMk_space contMDiffAt_snd)))
      ((continuousAt_fst.eventually hv).mono fun q hq ↦ by rw [hq q.2]; rfl),
      contMDiffAt_of_eventuallyEq_mk_symm (contMDiffAt_proj E) hb
      ((((hfix z hz).contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hmem)).contMDiffAt.comp
        (⟨b, ξ⟩ : TotalSpace F E) (contMDiffAt_coord hb hbc)))
      (hv.mono fun v hv ↦ by rw [hv z]; rfl)⟩

end Local

/-! ### Discs over a compact set -/

section Compact

variable [FiniteDimensional ℂ F] [∀ b, FiniteDimensional ℂ (E b)] [I.Boundaryless]
  [FiniteDimensional ℝ EB] [ContinuousFiberNorm F E]

/-- Near a compact set `K` the discs in the fibres have the properties `IsDiscPoint`, with one bound
for the first jets and all small rescaling factors. -/
private theorem exists_pos_forall_isDiscPoint {n : ℕ} [IsManifold I (n + 2) B]
    [ContMDiffVectorBundle (n + 2) F E I] {J : ∀ b, E b → E b →L[ℝ] E b} {K : Set B}
    (hK : IsCompact K)
    (hJ : ∀ b ∈ K, ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] F)) (n + 2)
      (fun v : TotalSpace F E ↦
        (⟨v.proj, J v.proj v.snd⟩ : TotalSpace (F →L[ℝ] F) fun b ↦ E b →L[ℝ] E b)) ⟨b, 0⟩)
    (hJ0 : ∀ b v, J b 0 v = Complex.I • v)
    (hJJ : ∀ b ∈ K, ∀ᶠ v : TotalSpace F E in 𝓝 ⟨b, 0⟩,
      ∀ w, J v.proj v.snd (J v.proj v.snd w) = -w) :
    ∃ c > 0, ∃ t₀ > (0 : ℝ), ∀ᶠ b in 𝓝ˢ K, ∀ t ∈ Ioc 0 t₀, IsDiscPoint (F := F) I J n c t b := by
  refine hK.induction_on (p := fun S ↦ ∃ c > 0, ∃ t₀ > (0 : ℝ), ∀ᶠ b in 𝓝ˢ S, ∀ t ∈ Ioc 0 t₀,
    IsDiscPoint (F := F) I J n c t b) ⟨1, one_pos, 1, one_pos, by simp⟩ ?_ ?_ fun b hb ↦ ?_
  · rintro S S' hS ⟨c, hc, t₀, ht₀, h⟩
    exact ⟨c, hc, t₀, ht₀, h.filter_mono (nhdsSet_mono hS)⟩
  · rintro S S' ⟨c, hc, t₀, ht₀, h⟩ ⟨c', hc', t₀', ht₀', h'⟩
    refine ⟨min c c', lt_min hc hc', min t₀ t₀', lt_min ht₀ ht₀', ?_⟩
    rw [nhdsSet_union, eventually_sup]
    exact ⟨h.mono fun b hb t ht ↦
        (hb t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).mono (min_le_left _ _),
      h'.mono fun b hb t ht ↦
        (hb t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).mono (min_le_right _ _)⟩
  · obtain ⟨c, hc, t₀, ht₀, h⟩ := exists_pos_eventually_isDiscPoint (hJ b hb) hJ0 (hJJ b hb)
    obtain ⟨U, hU, hUo, hbU⟩ := eventually_nhds_iff.1 h
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hbU), c, hc, t₀, ht₀,
      by rw [hUo.nhdsSet_eq]; exact hU⟩

/-- **Pseudoholomorphic discs in the fibres of a complex vector bundle over a compact set.** Let
`E → B` be a complex vector bundle of class `C^(n+2)` with finite-dimensional model fibre `F` and
continuous fibre norm, and let `J b x`, for `x ∈ E_b`, be real endomorphisms of its fibres with
`J b 0 = i`. Let `K` be a compact subset of `B` such that near the zero vectors over `K`, `J` is of
class `C^(n+2)` and `J b x` has square `-1`. Then there are `c > 0` and `t₀ > 0` such that for all
`b` near `K` and `0 < t ≤ t₀`, the discs `u_{b, ξ} = pseudoholomorphicDisc (J b) t ξ` have the
following properties.

* For `‖ξ‖ ≤ c` the disc `u_{b, ξ}` is `C¹` on the disc of radius `t / 2`, with `∂ₛu_{b, ξ}(0) = ξ`,
  and solves `∂ₛu + J b (u) ∂ₜu = 0` there; its centre is `0`
  (`TauCeti.pseudoholomorphicDisc_apply_zero`). Rotating the first jet rotates the parameter,
  `u_{b, a ξ}(z) = u_{b, ξ}(a z)` for `|a| = 1`.
* If `n ≠ 0`, then `((b, ξ), z) ↦ (b, u_{b, ξ}(z))` is a `C¹` map into the total space, and for
  fixed `z` the map `(b, ξ) ↦ (b, u_{b, ξ}(z))` of the total space is `C^n`, where `‖ξ‖ < c` and
  `|z| < t / 2`. -/
theorem exists_pos_forall_contMDiffAt_pseudoholomorphicDisc {n : ℕ} [IsManifold I (n + 2) B]
    [ContMDiffVectorBundle (n + 2) F E I] {J : ∀ b, E b → E b →L[ℝ] E b} {K : Set B}
    (hK : IsCompact K)
    (hJ : ∀ b ∈ K, ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] F)) (n + 2)
      (fun v : TotalSpace F E ↦
        (⟨v.proj, J v.proj v.snd⟩ : TotalSpace (F →L[ℝ] F) fun b ↦ E b →L[ℝ] E b)) ⟨b, 0⟩)
    (hJ0 : ∀ b v, J b 0 v = Complex.I • v)
    (hJJ : ∀ b ∈ K, ∀ᶠ v : TotalSpace F E in 𝓝 ⟨b, 0⟩,
      ∀ w, J v.proj v.snd (J v.proj v.snd w) = -w) :
    ∃ c > 0, ∃ t₀ > (0 : ℝ), ∀ᶠ b in 𝓝ˢ K, ∀ t ∈ Ioc 0 t₀,
      (∀ ξ : E b, ‖ξ‖ ≤ c → ContDiffOn ℝ 1 (pseudoholomorphicDisc (J b) t ξ) (ball 0 (t / 2)) ∧
        fderiv ℝ (pseudoholomorphicDisc (J b) t ξ) 0 1 = ξ ∧
        (∀ z ∈ ball (0 : ℂ) (t / 2), fderiv ℝ (pseudoholomorphicDisc (J b) t ξ) z 1 +
          J b (pseudoholomorphicDisc (J b) t ξ z)
            (fderiv ℝ (pseudoholomorphicDisc (J b) t ξ) z Complex.I) = 0) ∧
        ∀ a : ℂ, ‖a‖ = 1 → ∀ z,
          pseudoholomorphicDisc (J b) t (a • ξ) z = pseudoholomorphicDisc (J b) t ξ (a * z)) ∧
      (n ≠ 0 → ∀ ξ : E b, ‖ξ‖ < c → ∀ z ∈ ball (0 : ℂ) (t / 2),
        ContMDiffAt ((I.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, F)) 1
          (fun q : TotalSpace F E × ℂ ↦
            (⟨q.1.proj, pseudoholomorphicDisc (J q.1.proj) t q.1.snd q.2⟩ : TotalSpace F E))
          (⟨b, ξ⟩, z) ∧
        ContMDiffAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) n
          (fun v : TotalSpace F E ↦
            (⟨v.proj, pseudoholomorphicDisc (J v.proj) t v.snd z⟩ : TotalSpace F E)) ⟨b, ξ⟩) := by
  obtain ⟨c, hc, t₀, ht₀, h⟩ := exists_pos_forall_isDiscPoint hK hJ hJ0 hJJ
  exact ⟨c, hc, t₀, ht₀, h.mono fun b hb t ht ↦ ⟨(hb t ht).disc, (hb t ht).contMDiffAt⟩⟩

end Compact

end TauCeti
