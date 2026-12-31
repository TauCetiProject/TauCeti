/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.FrameSpace
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.VectorBundle.Tendsto

/-!
# Symplectic frames along a pair of pants

Let `(M, σ)` be a symplectic manifold and `u : S → M` a map of the pair of pants `S = ℂ ∖ {0, 1}`,
whose loops along the input ends `0`, `1` and the output end `∞` converge to loops `γ_q`. A
symplectic frame along `u` with asymptotic frames (`TauCeti.Floer.IsPairOfPantsFrame`) is a family
of linear isomorphisms `F z : W ≃ T_(u z) M` carrying a symplectic form `ω₀` of the model to `σ`,
continuous on `S`, whose values converge along every end to those of a symplectic frame `ρ_q` along
`γ_q`. Cauchy–Riemann operators along `u` are read in such frames, and their indices are expressed
through Conley–Zehnder indices read in the `ρ_q`.

This file gives the basic consequences of the definition: the asymptotic frames are periodic, and
the map `u` is continuous on `S` and converges to the asymptotic loops. A frame which far out agrees
with families of frames converging along the ends, up to a loop of symplectic automorphisms of the
model at the output, is a frame with asymptotic frames
(`TauCeti.Floer.isPairOfPantsFrame_of_eq_ends`). Such a frame gives a lift of `u` to the space of
symplectic frames `TauCeti.SmoothTwoForm.SymplecticFrameSpace` whose loops along the ends converge
to the loops of asymptotic frames
(`TauCeti.Floer.IsPairOfPantsFrame.exists_symplecticFrameSpace_lift`). The file also defines complex
frames along a pair of pants (`TauCeti.Floer.IsComplexPairOfPantsFrame`), `C¹` frames carrying the
complex structure of the model to almost complex structures on `M`, in which the linearized Floer
operator is a real Cauchy–Riemann operator.

## Main definitions and results

* `TauCeti.Floer.IsPairOfPantsFrame`: symplectic frames along a pair of pants with asymptotic
  frames.
* `TauCeti.Floer.IsPairOfPantsFrame.totalSpaceMk_apply_zero_eq_apply_one`,
  `TauCeti.Floer.IsPairOfPantsFrame.apply_zero_eq_apply_one`: the asymptotic frames are periodic.
* `TauCeti.Floer.IsPairOfPantsFrame.tendsto_positiveEndChart`: the convergence of such a frame to
  its asymptotic frames, read in the positive end charts.
* `TauCeti.Floer.isPairOfPantsFrame_of_eq_ends`: if frames `ψ_q` converge along the ends to frames
  `ρ_q` along the asymptotic loops, a frame which agrees with them far out, up to a loop `g` at the
  output, is a frame with asymptotic frames `ρ_0`, `ρ_1` and `ρ_∞ t ∘ g(-t)`.
* `TauCeti.Floer.IsPairOfPantsFrame.exists_symplecticFrameSpace_lift`: such a frame as a lift to the
  space of symplectic frames.
* `TauCeti.Floer.IsComplexPairOfPantsFrame`: frames along a pair of pants which are `C¹` and carry
  the complex structure of the model to given almost complex structures.
-/

public section

noncomputable section

open Bundle Module Set Filter TauCeti.ThricePuncturedSphere
open scoped Manifold Topology

namespace TauCeti.Floer

open SmoothTwoForm

local notation "𝕀" => unitInterval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {ω₀ : SymplecticForm W}
  {u : ℝ × ℝ → M} {y : Puncture → M} {γ : ∀ q, Path (y q) (y q)}

variable (σ ω₀ u γ) in
/-- A **symplectic frame along a pair of pants with asymptotic frames.** For a map `u` of the pair
of pants `S` into `M` with asymptotic loops `γ_q`, this is a family `F z : W ≃ T_(u z) M` of linear
isomorphisms carrying `ω₀` to `σ` at the points `z` of `S`, continuous on `S`, whose values at every
vector converge along each end `q` to those of a symplectic frame `ρ_q` along `γ_q`, jointly with
the angular coordinate. -/
structure IsPairOfPantsFrame (F : ∀ z, W ≃L[ℝ] TangentSpace I (u z))
    (ρ : ∀ q t, W ≃L[ℝ] TangentSpace I (γ q t)) : Prop where
  /-- The frame is continuous on the pair of pants into the tangent bundle. -/
  continuousOn : ContinuousOn (fun p : (ℝ × ℝ) × W ↦ (⟨u p.1, F p.1 p.2⟩ : TangentBundle I M))
    (thricePuncturedSphereReal ×ˢ univ)
  /-- The frame carries `ω₀` to `σ`. -/
  apply_apply : ∀ z ∈ thricePuncturedSphereReal, ∀ v w, σ.eval₂ (u z) (F z v) (F z w) = ω₀ v w
  /-- The asymptotic frames are symplectic frames along the asymptotic loops. -/
  isSymplecticFrame : ∀ q, IsSymplecticFrame σ ω₀ (γ q) (ρ q)
  /-- Along the input ends the frame converges to the asymptotic frames as `s → +∞`. -/
  tendsto_input : ∀ q, q ≠ .inf → ∀ (t : 𝕀) v,
    Tendsto (fun z ↦ (⟨u (endChart q z), F (endChart q z) v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ q t, ρ q t v⟩)
  /-- Along the output end the frame converges to the asymptotic frame as `s → -∞`. -/
  tendsto_output : ∀ (t : 𝕀) v,
    Tendsto (fun z ↦ (⟨u (endChart .inf z), F (endChart .inf z) v⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ .inf t, ρ .inf t v⟩)

namespace IsPairOfPantsFrame

variable {F : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} {ρ : ∀ q t, W ≃L[ℝ] TangentSpace I (γ q t)}

variable [T2Space M] in
/-- The limits of a map along an end at the angles `0` and `1` agree. -/
private theorem totalSpaceMk_apply_zero_eq_apply_one_aux {q : Puncture} {l : Filter ℝ} [l.NeBot]
    {v : W}
    (h : ∀ t : 𝕀, Tendsto (fun z ↦ (⟨u (endChart q z), F (endChart q z) v⟩ : TangentBundle I M))
      (l ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ q t, ρ q t v⟩)) :
    (⟨γ q 0, ρ q 0 v⟩ : TangentBundle I M) = ⟨γ q 1, ρ q 1 v⟩ := by
  have hT : T2Space (TangentBundle I M) :=
    inferInstanceAs (T2Space (TotalSpace E (TangentSpace I : M → Type _)))
  have hmk (t : ℝ) : Tendsto (fun s : ℝ ↦ (s, t)) l (l ×ˢ 𝓝 t) :=
    tendsto_id.prodMk tendsto_const_nhds
  have h₁ := (h 1).comp (hmk _)
  refine tendsto_nhds_unique ((h 0).comp (hmk _)) (h₁.congr fun s ↦ ?_)
  have hs : endChart q (s, ((1 : 𝕀) : ℝ)) = endChart q (s, ((0 : 𝕀) : ℝ)) := by
    simpa using endChart_add_one q s 0
  exact congrArg (fun z ↦ (⟨u z, F z v⟩ : TangentBundle I M)) hs

variable [T2Space M] in
/-- The asymptotic frames of a frame along a pair of pants are periodic. -/
theorem totalSpaceMk_apply_zero_eq_apply_one (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) (q : Puncture)
    (v : W) :
    (⟨γ q 0, ρ q 0 v⟩ : TangentBundle I M) = ⟨γ q 1, ρ q 1 v⟩ := by
  rcases eq_or_ne q .inf with rfl | hq
  · exact totalSpaceMk_apply_zero_eq_apply_one_aux (l := atBot) fun t ↦ hF.tendsto_output t v
  · exact totalSpaceMk_apply_zero_eq_apply_one_aux (l := atTop) fun t ↦ hF.tendsto_input q hq t v

variable [T2Space M] in
/-- The asymptotic frames of a frame along a pair of pants are periodic, as maps into the model
space `E`: the tangent spaces at `γ q 0` and at `γ q 1` are different types, both `E` by
definition, and the statement compares the values of the frames there. -/
theorem apply_zero_eq_apply_one (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) (q : Puncture) (v : W) :
    (ρ q 0 v : E) = ρ q 1 v := by
  have h := hF.totalSpaceMk_apply_zero_eq_apply_one q v
  rw [TotalSpace.mk.injEq] at h
  exact eq_of_heq h.2

/-- A map of the pair of pants which carries a frame with asymptotic frames is continuous. -/
theorem continuousOn_map (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) :
    ContinuousOn u thricePuncturedSphereReal :=
  (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp_continuousOn
    (hF.continuousOn.comp (Continuous.prodMk_left (0 : W)).continuousOn
      fun _ hz ↦ mk_mem_prod hz (mem_univ _))

/-- A map into the space of symplectic frames which on the pair of pants has the values of a frame
with asymptotic frames is continuous there. -/
theorem continuousOn_symplecticFrameSpace_lift (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ)
    {g : ℝ × ℝ → SymplecticFrameSpace σ ω₀} (hg : ∀ z ∈ thricePuncturedSphereReal, ∀ v,
      (⟨u z, F z v⟩ : TangentBundle I M) = ⟨(g z).point, (g z).frame v⟩) :
    ContinuousOn g thricePuncturedSphereReal := fun z hz ↦
  SymplecticFrameSpace.tendsto_nhds_iff.2 fun v ↦ by
    rw [← hg z hz v]
    exact (((hF.continuousOn.comp (Continuous.prodMk_left v).continuousOn
      fun z hz ↦ mk_mem_prod hz (mem_univ v)) z hz).tendsto).congr'
        (eventually_nhdsWithin_of_forall fun z hz ↦ hg z hz v)

/-- Along an input end, a map with a frame with asymptotic frames converges to the asymptotic
loop. -/
theorem tendsto_map_input (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) {q : Puncture} (hq : q ≠ .inf)
    (t : 𝕀) : Tendsto (u ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ q t)) :=
  ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp
    (hF.tendsto_input q hq t 0)

/-- Along the output end, a map with a frame with asymptotic frames converges to the asymptotic
loop. -/
theorem tendsto_map_output (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) (t : 𝕀) :
    Tendsto (u ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ .inf t)) :=
  ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp
    (hF.tendsto_output t 0)

/-- **The asymptotic frames in the positive end charts.** In the positive end chart `φ'_q` of any
end, input or output, a frame along a pair of pants converges to the asymptotic frame `ρ_q(t)` as
`s → ∞` and the angle tends to `±t`. -/
theorem tendsto_positiveEndChart (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ)
    (q : Puncture) (t : 𝕀) (v : W) :
    Tendsto (fun z ↦ (⟨u (positiveEndChart q z), F (positiveEndChart q z) v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 (q.endSign * t)) (𝓝 ⟨γ q t, ρ q t v⟩) := by
  rcases eq_or_ne q .inf with rfl | hq
  · -- The positive end chart of the output is the end chart at the reflected point.
    have h : Tendsto (fun z : ℝ × ℝ ↦ (-z.1, -z.2)) (atTop ×ˢ 𝓝 (Puncture.inf.endSign * (t : ℝ)))
        (atBot ×ˢ 𝓝 (t : ℝ)) :=
      tendsto_neg_atTop_atBot.prodMap ((continuous_neg.tendsto' _ _ (by simp)))
    refine ((hF.tendsto_output t v).comp h).congr fun z ↦ ?_
    exact congrArg (fun w ↦ (⟨u w, F w v⟩ : TangentBundle I M))
      (positiveEndChart_inf z.1 z.2).symm
  · have h := Puncture.endSign_eq_one hq
    rw [positiveEndChart_of_endSign_eq_one h, h, one_mul]
    exact hF.tendsto_input q hq t v

end IsPairOfPantsFrame

/-- **Asymptotics of a frame with prescribed ends.** Let `χ` be a continuous symplectic frame along
a map `u : S → M` of the pair of pants. Suppose that beyond the height `T` it agrees on the input
ends with families `ψ_q`, and on the output end with `ψ_∞ z ∘ g(t)`, for the angular coordinate `t`
of the positive end coordinates and a continuous family `g` of symplectic automorphisms of the model
of period one. If the `ψ_q` converge along the ends to symplectic frames `ρ_q` along the loops
`γ_q`, then `χ` is a frame with asymptotic frames `ρ_0`, `ρ_1` and `t ↦ ρ_∞ t ∘ g(-t)`. The sign is
there because the end chart of the output end and its positive end coordinates have opposite angular
coordinates. -/
theorem isPairOfPantsFrame_of_eq_ends [FiniteDimensional ℝ W] {T : ℝ}
    {χ : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} {ψ : Puncture → ∀ z, W ≃L[ℝ] TangentSpace I (u z)}
    {g : ℝ → W ≃L[ℝ] W} {ρ ρ' : ∀ q (t : 𝕀), W ≃L[ℝ] TangentSpace I (γ q t)}
    (hχ : ContinuousOn (fun p : (ℝ × ℝ) × W ↦ (⟨u p.1, χ p.1 p.2⟩ : TangentBundle I M))
      (thricePuncturedSphereReal ×ˢ univ))
    (hχσ : ∀ z ∈ thricePuncturedSphereReal, ∀ v w, σ.eval₂ (u z) (χ z v) (χ z w) = ω₀ v w)
    (hχψ : ∀ q, q ≠ .inf → ∀ z, T ≤ (positiveEndCoord q z).1 → χ z = ψ q z)
    (hχg : ∀ z, T ≤ (positiveEndCoord .inf z).1 → ∀ v,
      χ z v = ψ .inf z (g (positiveEndCoord .inf z).2 v))
    (hg : ∀ v, Continuous fun t ↦ g t v) (hg1 : Function.Periodic g 1)
    (hgω : ∀ t v w, ω₀ (g t v) (g t w) = ω₀ v w)
    (hρ : ∀ q, IsSymplecticFrame σ ω₀ (γ q) (ρ q))
    (hψ_input : ∀ q, q ≠ .inf → ∀ (t : 𝕀) v,
      Tendsto (fun z ↦ (⟨u (endChart q z), ψ q (endChart q z) v⟩ : TangentBundle I M))
        (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ q t, ρ q t v⟩))
    (hψ_output : ∀ (t : 𝕀) v,
      Tendsto (fun z ↦ (⟨u (endChart .inf z), ψ .inf (endChart .inf z) v⟩ : TangentBundle I M))
        (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ⟨γ .inf t, ρ .inf t v⟩))
    (hρ' : ∀ q, q ≠ .inf → ρ' q = ρ q) (hρ'g : ∀ t v, ρ' .inf t v = ρ .inf t (g (-t) v)) :
    IsPairOfPantsFrame σ ω₀ u γ χ ρ' := by
  refine ⟨hχ, hχσ, fun q ↦ ?_, fun q hq t v ↦ ?_, fun t v ↦ ?_⟩
  · by_cases hq : q = .inf
    · subst hq
      have hgc : Continuous fun t : 𝕀 ↦ (g (-t) : W →L[ℝ] W) :=
        continuous_clm_apply.2 fun v ↦ (hg v).comp (by fun_prop)
      have h := (hρ .inf).trans_of_continuous hgc fun t ↦ hgω (-t)
      rwa [show ρ' .inf = fun t : 𝕀 ↦ (g (-t)).trans (ρ .inf t) from
        funext fun t ↦ ContinuousLinearEquiv.ext (funext (hρ'g t))]
    · exact hρ' q hq ▸ hρ q
  · rw [hρ' q hq]
    refine (hψ_input q hq t v).congr' ?_
    filter_upwards [(eventually_ge_atTop T).prod_inl (𝓝 (t : ℝ))] with z hz
    rw [hχψ q hq]
    simpa [Puncture.endSign_eq_one hq] using hz
  · have hfar : ∀ᶠ z : ℝ × ℝ in atBot ×ˢ 𝓝 (t : ℝ),
        T ≤ (positiveEndCoord .inf (endChart .inf z)).1 := by
      filter_upwards [(eventually_le_atBot (-T)).prod_inl (𝓝 (t : ℝ))] with z hz
      rw [fst_positiveEndCoord_endChart, Puncture.endSign_inf]
      linarith
    have hgt : Tendsto (fun z : ℝ × ℝ ↦ g (-z.2) v) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (g (-t) v)) :=
      (((hg v).comp continuous_neg).tendsto _).comp tendsto_snd
    rw [hρ'g]
    refine (Bundle.tendsto_mk_apply (𝕜 := ℝ) (F := E) (Φ := fun z ↦
      (ψ .inf (endChart .inf z) : W →L[ℝ] TangentSpace I (u (endChart .inf z))))
      (Φ₀ := (ρ .inf t : W →L[ℝ] TangentSpace I (γ .inf t))) (hψ_output t) hgt).congr' ?_
    filter_upwards [hfar] with z hz
    -- The loop is read at the angular coordinate `-t`, up to an integer.
    obtain ⟨m, hm⟩ := exists_positiveEndCoord_positiveEndChart .inf (-z)
    have hz' : positiveEndChart .inf (-z) = endChart .inf z := by simp [positiveEndChart_apply]
    have hgz : g (positiveEndCoord .inf (endChart .inf z)).2 = g (-z.2) := by
      rw [← hz', hm]
      simpa using hg1.int_mul m (-z.2)
    simp only [ContinuousLinearEquiv.coe_coe]
    rw [hχg _ hz, hgz]

/-! ### Complex frames along a pair of pants -/

section Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A **complex frame along a pair of pants.** For a map `u` of the pair of pants `S` into `M` and
almost complex structures `J z` on `M` parametrized by the points `z` of `S`, a family `Φ z` of
linear isomorphisms from a complex vector space `F` onto the tangent spaces `T_{u z} M` which is
`C¹` on `S` as a family of maps into the tangent bundle and carries `i` to `J`. -/
structure IsComplexPairOfPantsFrame (J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x))
    (u : ℝ × ℝ → M) (Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)) : Prop where
  /-- The frame is `C¹` on the pair of pants. -/
  contMDiffAt : ∀ v, ∀ z ∈ thricePuncturedSphereReal, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1
    (fun w ↦ (⟨u w, Φ w v⟩ : TangentBundle I M)) z
  /-- The frame consists of isomorphisms. -/
  isInvertible : ∀ z ∈ thricePuncturedSphereReal, (Φ z).IsInvertible
  /-- The frame carries `i` to `J`. -/
  apply_I_smul : ∀ z ∈ thricePuncturedSphereReal, ∀ v, J z (u z) (Φ z v) = Φ z (Complex.I • v)

namespace IsComplexPairOfPantsFrame

variable {J : ℝ × ℝ → ∀ x : M, AlmostComplexStructure (TangentSpace I x)}
  {Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)}

/-- A map of the pair of pants which carries a complex frame is `C¹`. -/
theorem contMDiffAt_map (hΦ : IsComplexPairOfPantsFrame J u Φ) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 u z :=
  (Bundle.contMDiff_proj (TangentSpace I : M → Type _)).contMDiffAt.comp z
    (hΦ.contMDiffAt 0 z hz)

end IsComplexPairOfPantsFrame

end Complex

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [T2Space M] [SigmaCompactSpace M]

/-- **A frame along a pair of pants as a lift to the space of symplectic frames.** A symplectic
frame along a map `u` of the pair of pants with asymptotic frames `ρ_q` gives a lift `u'` of `u` to
the space of symplectic frames, continuous on the pair of pants, whose loops along the ends converge
to the loops of frames `R_q` given by the `ρ_q`. Off the pair of pants `u'` is any frame at
`u z`. -/
theorem IsPairOfPantsFrame.exists_symplecticFrameSpace_lift (hσ : σ.IsNondegenerate)
    {F : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} {ρ : ∀ q t, W ≃L[ℝ] TangentSpace I (γ q t)}
    (hF : IsPairOfPantsFrame σ ω₀ u γ F ρ) :
    ∃ (u' : ℝ × ℝ → SymplecticFrameSpace σ ω₀) (r : Puncture → SymplecticFrameSpace σ ω₀)
      (R : ∀ q, Path (r q) (r q)), (∀ z, u z = (u' z).point) ∧
      ContinuousOn u' thricePuncturedSphereReal ∧
      (∀ q t, R q t = ⟨γ q t, ρ q t, (hF.isSymplecticFrame q).apply_apply t⟩) ∧
      (∀ q, q ≠ .inf → ∀ t : 𝕀,
        Tendsto (u' ∘ endChart q) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (R q t))) ∧
      ∀ t : 𝕀, Tendsto (u' ∘ endChart .inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (R .inf t)) := by
  classical
  -- Off the pair of pants take any symplectic frame at `u z`.
  have hW : finrank ℝ W = finrank ℝ E := (ρ .inf 0).toLinearEquiv.finrank_eq
  have hx (x : M) : ∃ p : SymplecticFrameSpace σ ω₀, x = p.point := by
    obtain ⟨φ, hφ⟩ := hσ.exists_isSymplecticFrame (ω₀ := ω₀) hW
      (continuous_const (X := Unit) (y := x))
    exact ⟨⟨x, φ (), hφ.apply_apply ()⟩, rfl⟩
  choose p hp using hx
  let u' (z : ℝ × ℝ) : SymplecticFrameSpace σ ω₀ :=
    if h : z ∈ thricePuncturedSphereReal then ⟨u z, F z, hF.apply_apply z h⟩ else p (u z)
  have hu'S {z : ℝ × ℝ} (h : z ∈ thricePuncturedSphereReal) :
      u' z = ⟨u z, F z, hF.apply_apply z h⟩ := dite_eq_left h
  have hu' {z : ℝ × ℝ} (h : z ∈ thricePuncturedSphereReal) (v : W) :
      (⟨u z, F z v⟩ : TangentBundle I M) = ⟨(u' z).point, (u' z).frame v⟩ := by
    rw [hu'S h]
  let R (q : Puncture) : Path (⟨γ q 0, ρ q 0, (hF.isSymplecticFrame q).apply_apply 0⟩ :
      SymplecticFrameSpace σ ω₀) ⟨γ q 0, ρ q 0, (hF.isSymplecticFrame q).apply_apply 0⟩ :=
    { toFun t := ⟨γ q t, ρ q t, (hF.isSymplecticFrame q).apply_apply t⟩
      continuous_toFun := (hF.isSymplecticFrame q).continuous_mk
      source' := rfl
      target' := SymplecticFrameSpace.ext fun v ↦
        (hF.totalSpaceMk_apply_zero_eq_apply_one q v).symm }
  refine ⟨u', _, R, fun z ↦ ?_, hF.continuousOn_symplecticFrameSpace_lift fun _ hz ↦ hu' hz,
    fun _ _ ↦ rfl, fun q hq t ↦ SymplecticFrameSpace.tendsto_nhds_iff.2 fun v ↦ ?_,
    fun t ↦ SymplecticFrameSpace.tendsto_nhds_iff.2 fun v ↦ ?_⟩
  · by_cases h : z ∈ thricePuncturedSphereReal
    · rw [hu'S h]
    · have hu'N : u' z = p (u z) := dite_eq_right h
      rw [hu'N, ← hp]
  · refine (hF.tendsto_input q hq t v).congr' ?_
    filter_upwards [(eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
    exact hu' (endChart_mem_thricePuncturedSphereReal_of_nonneg hq hz z.2) v
  · refine (hF.tendsto_output t v).congr' ?_
    filter_upwards [(eventually_le_atBot (0 : ℝ)).prod_inl (𝓝 (t : ℝ))] with z hz
    exact hu' (endChart_inf_mem_thricePuncturedSphereReal_of_nonpos hz z.2) v

end TauCeti.Floer
