/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.FramedCap
public import TauCeti.Geometry.Symplectic.Floer.Cap.Transport
public import TauCeti.Geometry.Symplectic.Floer.Cylinder.Frame

/-!
# The indices of the ends of a cylinder in a frame over it

Let `(M, σ)` be a symplectic manifold and `u` a map of the cylinder into `M` whose loops converge to
loops `γ₀` as `s → -∞` and `γ₁` as `s → ∞`. The Conley–Zehnder indices which enter the index of a
Cauchy–Riemann operator along `u` are read in the asymptotic values `ρ₀`, `ρ₁` of one symplectic
frame of `u^* TM` over the whole cylinder. The gradings of capped Hamiltonian Floer theory are read
in frames which extend over caps of `γ₀` and `γ₁`. This file compares the two. If `Φ₀` and `Φ₁` are
families of linear symplectic maps along `γ₀` and `γ₁`, such as the linearized flows along
Hamiltonian orbits, then for all cap classes `κ₀` of `γ₀` and `κ₁` of `γ₁`

`2 c₁(A) + CZ(κ₁) - CZ(κ₀) = CZ^{ρ₁}(Φ₁) - CZ^{ρ₀}(Φ₀)`,

where `A = κ₁ # u - κ₀` is the class of the sphere made of `u` and the caps: the difference in the
period group between the cap class of `γ₀` obtained by following `κ₁` along `u` and `κ₀`
(`TauCeti.Floer.IsCylinderFrame.two_mul_chern_add_conleyZehnderIndex_sub_eq`), and `c₁` is the first
Chern number of `σ`: a homomorphism `c` on `H₂(M; ℤ)` which agrees with the first Chern class of `σ`
on spherical classes. When the `Φ₀`, `Φ₁` start at the identity and their ends fix no nonzero
vector, as at nondegenerate orbits, the indices on the left are the integer gradings `μ` of the cap
classes (`TauCeti.Floer.IsCylinderFrame.two_mul_chern_add_grading_sub_eq`).

For raw caps the formula says that following a cap along `u` preserves its defect `CZ(κ) - CZ^ρ(Φ)`
against the frame over the cylinder
(`TauCeti.Floer.IsCylinderFrame.conleyZehnderIndex_transportAlong_sub`).

The corresponding formula for the pair of pants is
`TauCeti.Floer.IsPairOfPantsFrame.two_mul_chern_add_conleyZehnderIndex_add_sub_eq`.

## Method

A symplectic frame along `u` is a lift of `u` to the space of symplectic frames
`TauCeti.SmoothTwoForm.SymplecticFrameSpace`, and following discs along `u` commutes with projecting
them (`TauCeti.Floer.RawCap.exists_path_transportAlong_cylinderLoopHomotopy_eq`). Lift a disc
bounding `γ₁` to a disc of frames. Its boundary differs from the loop of asymptotic frames `ρ₁` by a
loop `L` of linear symplectic maps, and twisting the frame at `(s, t)` by `L(t)` makes it converge
to that boundary. Then the disc of frames followed along the twisted frame is a frame over the disc
bounding `γ₀`. The twist changes the index at both ends by twice the Maslov index of `L`.

## Main results

* `TauCeti.Floer.RawCap.exists_path_transportAlong_cylinderLoopHomotopy_eq`: following discs along
  the image of a cylinder.
* `TauCeti.Floer.IsCylinderFrame.conleyZehnderIndex_transportAlong_sub`: invariance of the defect
  for raw caps.
* `TauCeti.Floer.IsCylinderFrame.two_mul_chern_add_conleyZehnderIndex_sub_eq`,
  `TauCeti.Floer.IsCylinderFrame.two_mul_chern_add_grading_sub_eq`: the formula for cap classes,
  for the indices and for the gradings.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. **7**, AMS, 1999, Lecture 2 (the index of a Floer cylinder in terms of capped orbits).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Section 12.1 (the grading of capped periodic orbits).
-/

public section

noncomputable section

open Bundle Module Set CategoryTheory Topology Filter AlgebraicTopology
open scoped Manifold Topology.Homotopy

namespace TauCeti.Floer

open SmoothTwoForm

local notation "𝕀" => unitInterval

/-! ### Following discs along a cylinder commutes with images -/

/-- **Discs followed along the image of a cylinder.** Let `u = v ∘ u'` be a cylinder with asymptotic
loops the images under `v` of those of `u'`, and let the disc `d₁` be the image of a disc `D₁`
bounding the loop of `u'` at `∞`. Then the raw cap obtained by following `d₁` along `u` is the class
of the image `d` of a disc `D` bounding the loop of `u'` at `-∞`. -/
theorem RawCap.exists_path_transportAlong_cylinderLoopHomotopy_eq {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] (v : C(Z, X)) {u : ℝ × ℝ → X} {u' : ℝ × ℝ → Z}
    (h : ∀ z, u z = v (u' z)) (hu : Continuous u) (hu' : Continuous u')
    (hper : ∀ s, u (s, 0) = u (s, 1)) (hper' : ∀ s, u' (s, 0) = u' (s, 1)) {y₀ y₁ : X} {z₀ z₁ : Z}
    {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁} {Γ₀ : Path z₀ z₀} {Γ₁ : Path z₁ z₁}
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 γ₁.toContinuousMap))
    (h₀' : Tendsto (cylinderLoops u' hu') atBot (𝓝 Γ₀.toContinuousMap))
    (h₁' : Tendsto (cylinderLoops u' hu') atTop (𝓝 Γ₁.toContinuousMap))
    (hγΓ : ∀ t, γ₀ t = v (Γ₀ t)) {d₁ : Path γ₁ (Path.refl y₁)} {D₁ : Path Γ₁ (Path.refl z₁)}
    (hd₁ : ∀ r t, d₁ r t = v (D₁ r t)) :
    ∃ (d : Path γ₀ (Path.refl y₀)) (D : Path Γ₀ (Path.refl z₀)), (∀ r t, d r t = v (D r t)) ∧
      transportAlong (cylinderLoopHomotopy hu hper h₀ h₁)
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d₁)) =
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d) :=
  ⟨transportPath (cylinderLoopHomotopy hu hper h₀ h₁) d₁,
    transportPath (cylinderLoopHomotopy hu' hper' h₀' h₁') D₁,
    transportPath_apply_of_apply v (cylinderLoopHomotopy_apply_of_apply v h hu hu' hper hper'
      h₀ h₁ h₀' h₁' hγΓ fun t ↦ by simpa using hd₁ 0 t) hd₁,
    transportAlong_fromPath_mk_eq_transportPath _ _⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W}

/-! ### The index of a cap followed along a cylinder with a frame -/

omit [FiniteDimensional ℝ E] in
/-- **The twisted frame along a cylinder.** Let `u'` be a cylinder in the space of symplectic frames
and let `L` be a loop of linear symplectic maps of the model. Twisting `u'` at `(s, t)` by `L(t)`
gives a cylinder of frames at the same points, which converges at any end at which `u'` converges to
a loop `R` to the loop `R` twisted by `L`. -/
private theorem exists_twisted_lift {u' : ℝ × ℝ → SymplecticFrameSpace σ ω₀} (hu' : Continuous u')
    (hper : ∀ s, u' (s, 0) = u' (s, 1)) {L : C(Circle, W →L[ℝ] W)}
    (hL : ∀ w u v, ω₀ (L w u) (L w v) = ω₀ u v) :
    ∃ u'' : ℝ × ℝ → SymplecticFrameSpace σ ω₀, (∀ z, (u'' z).point = (u' z).point) ∧
      Continuous u'' ∧ (∀ s, u'' (s, 0) = u'' (s, 1)) ∧
      ∀ (l : Filter ℝ) (R : 𝕀 → SymplecticFrameSpace σ ω₀),
        (∀ t : 𝕀, Tendsto (fun z : ℝ × 𝕀 ↦ u' (z.1, z.2)) (l ×ˢ 𝓝 t) (𝓝 (R t))) →
        ∀ t : 𝕀, Tendsto (fun z : ℝ × 𝕀 ↦ u'' (z.1, z.2)) (l ×ˢ 𝓝 t)
          (𝓝 ((R t).twist (L (unitToCircle t)) (hL _))) := by
  refine ⟨fun z ↦ (u' z).twist (L (Circle.exp (2 * Real.pi * z.2))) (hL _),
    fun z ↦ SymplecticFrameSpace.twist_point _ _ _,
    continuous_iff_continuousAt.2 fun z ↦ SymplecticFrameSpace.tendsto_twist (hu'.tendsto z) _ _
      ((by fun_prop : Continuous fun z : ℝ × ℝ ↦ L (Circle.exp (2 * Real.pi * z.2))).tendsto z),
    fun s ↦ SymplecticFrameSpace.twist_congr (hper s) (by simp) _,
    fun l R hR t ↦ SymplecticFrameSpace.tendsto_twist (hR t) (fun _ ↦ hL _) (hL _) ?_⟩
  simpa only [Function.comp_def, unitToCircle_apply] using
    ((L.continuous.comp unitToCircle.continuous).tendsto t).comp
      (tendsto_snd (f := l) (g := 𝓝 t))

variable [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] {u : ℝ × ℝ → M} {y₀ y₁ : M}
  {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}

/-- **The index of a raw cap followed along a cylinder.** Let `u` be a cylinder in a symplectic
manifold with asymptotic loops `γ₀` at `-∞` and `γ₁` at `∞`, each with a smooth based cap, let `F`
be a symplectic frame along `u` with asymptotic frames `ρ₀`, `ρ₁`, and let `Φ₀`, `Φ₁` be continuous
families of linear symplectic maps along `γ₀`, `γ₁`. For every raw cap `κ` of `γ₁`, the index of
`Φ₀` at the raw cap obtained by following `κ` along `u`, minus its index in the frame `ρ₀`, is the
index of `Φ₁` at `κ` minus its index in the frame `ρ₁`. -/
theorem IsCylinderFrame.conleyZehnderIndex_transportAlong_sub (hσ : σ.IsNondegenerate)
    {F : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} {ρ₀ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₀ t)}
    {ρ₁ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₁ t)} (hF : IsCylinderFrame σ ω₀ u γ₀ γ₁ F ρ₀ ρ₁)
    (hcap₀ : ∃ w, IsSmoothBasedCap I γ₀ w) (hcap₁ : ∃ w, IsSmoothBasedCap I γ₁ w)
    {Φ₀ : ∀ t, TangentSpace I (γ₀ 0) ≃L[ℝ] TangentSpace I (γ₀ t)}
    {Φ₁ : ∀ t, TangentSpace I (γ₁ 0) ≃L[ℝ] TangentSpace I (γ₁ t)}
    (hΦ₀ : Continuous fun p : 𝕀 × TangentSpace I (γ₀ 0) ↦
      (⟨γ₀ p.1, Φ₀ p.1 p.2⟩ : TangentBundle I M))
    (hΦ₁ : Continuous fun p : 𝕀 × TangentSpace I (γ₁ 0) ↦
      (⟨γ₁ p.1, Φ₁ p.1 p.2⟩ : TangentBundle I M))
    (hΦ₀σ : ∀ t u v, σ.eval₂ (γ₀ t) (Φ₀ t u) (Φ₀ t v) = σ.eval₂ (γ₀ 0) u v)
    (hΦ₁σ : ∀ t u v, σ.eval₂ (γ₁ t) (Φ₁ t u) (Φ₁ t v) = σ.eval₂ (γ₁ 0) u v) (κ : RawCap γ₁) :
    RawCap.conleyZehnderIndex hσ hcap₀ hΦ₀ hΦ₀σ
        (RawCap.transportAlong (cylinderLoopHomotopy hF.continuous_map hF.map_zero_eq_map_one
          hF.tendsto_cylinderLoops_atBot hF.tendsto_cylinderLoops_atTop) κ) -
        frameConleyZehnderIndex ω₀ hF.isSymplecticFrame_atBot hΦ₀ hΦ₀σ =
      RawCap.conleyZehnderIndex hσ hcap₁ hΦ₁ hΦ₁σ κ -
        frameConleyZehnderIndex ω₀ hF.isSymplecticFrame_atTop hΦ₁ hΦ₁σ := by
  obtain ⟨u', r₀, r₁, R₀, R₁, huu', hu', hper, hR₀, hR₁, hlim₀, hlim₁⟩ :=
    hF.exists_symplecticFrameSpace_lift
  have hγR₀ (t : 𝕀) : γ₀ t = (R₀ t).point := by rw [hR₀]
  have hγR₁ (t : 𝕀) : γ₁ t = (R₁ t).point := by rw [hR₁]
  -- Lift a disc in the class of `κ` to a disc of frames, bounding a loop `Γ₁` of frames which
  -- differs from the asymptotic loop `R₁` by a twist `L`.
  obtain ⟨d, rfl⟩ := Path.Homotopic.Quotient.mk_surjective κ
  obtain ⟨Γ₁, D, hD⟩ := hσ.exists_symplecticFrameSpace_lift_disc d r₁ (by simpa using hγR₁ 0)
  have hγΓ₁ (t : 𝕀) : γ₁ t = (Γ₁ t).point := by simpa using hD 0 t
  obtain ⟨L, hL, -, hRΓ⟩ := SymplecticFrameSpace.exists_eq_twist_unitToCircle R₁ Γ₁
    fun t ↦ (hγR₁ t).symm.trans (hγΓ₁ t)
  -- Twist the frame along `u` by `L`, so that it converges to `Γ₁` at `∞`, and to a loop `Γ₀` at
  -- `-∞`.
  obtain ⟨u'', hu''p, hu'', hper'', hlim⟩ := exists_twisted_lift hu' hper hL
  let Γ₀ : Path ((R₀ 0).twist (L (unitToCircle 0)) (hL _))
      ((R₀ 0).twist (L (unitToCircle 0)) (hL _)) :=
    { toFun t := (R₀ t).twist (L (unitToCircle t)) (hL _)
      continuous_toFun := continuous_iff_continuousAt.2 fun t ↦
        SymplecticFrameSpace.tendsto_twist (R₀.continuous.tendsto t) _ _
          ((L.continuous.comp unitToCircle.continuous).tendsto t)
      source' := rfl
      target' := SymplecticFrameSpace.twist_congr (by simp) (by simp) _ }
  have hγΓ₀ (t : 𝕀) : γ₀ t = (Γ₀ t).point :=
    (hγR₀ t).trans (SymplecticFrameSpace.twist_point _ _ _).symm
  -- The cap followed along `u` is the image of the disc of frames followed along the twisted frame.
  obtain ⟨d', D', hd'D', htr⟩ := RawCap.exists_path_transportAlong_cylinderLoopHomotopy_eq
    ⟨_, SymplecticFrameSpace.continuous_point⟩ (fun z ↦ (huu' z).trans (hu''p z).symm)
    hF.continuous_map hu'' hF.map_zero_eq_map_one hper'' hF.tendsto_cylinderLoops_atBot
    hF.tendsto_cylinderLoops_atTop
    (tendsto_cylinderLoops_of_forall_tendsto (γ := Γ₀.toContinuousMap) _ (hlim _ _ hlim₀))
    (tendsto_cylinderLoops_of_forall_tendsto (γ := Γ₁.toContinuousMap) _ fun t ↦
      (hlim _ _ hlim₁ t).trans_eq (congrArg 𝓝 (hRΓ t).symm)) hγΓ₀ hD
  have h₀ := RawCap.conleyZehnderIndex_fromPath_mk_eq hσ hcap₀ D' hd'D' hγΓ₀ hΦ₀ hΦ₀σ
  have h₁ := RawCap.conleyZehnderIndex_fromPath_mk_eq hσ hcap₁ D hD hγΓ₁ hΦ₁ hΦ₁σ
  -- The twist changes both indices by twice the Maslov index of `L`.
  have m₀ := frameConleyZehnderIndex_eq_add_maslovIndex_of_twist R₀.continuous Γ₀.continuous
    hγR₀ hγΓ₀ (L.toBasedLoopAt 1) (ω₀.apply_toBasedLoopAt_apply L hL 1)
    (fun t ↦ by simp [Γ₀, ContinuousMap.toBasedLoopAt_apply]) hΦ₀ hΦ₀σ
  have m₁ := frameConleyZehnderIndex_eq_add_maslovIndex_of_twist R₁.continuous Γ₁.continuous
    hγR₁ hγΓ₁ (L.toBasedLoopAt 1) (ω₀.apply_toBasedLoopAt_apply L hL 1)
    (fun t ↦ by simpa [ContinuousMap.toBasedLoopAt_apply] using hRΓ t) hΦ₁ hΦ₁σ
  have i₀ := frameConleyZehnderIndex_reparam hF.isSymplecticFrame_atBot hΦ₀ hΦ₀σ continuous_id rfl
    rfl (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ₀) R₀.continuous hγR₀) hΦ₀ hΦ₀σ
    (fun t v ↦ SymplecticFrameSpace.frame_apply_congr (hR₀ t) v) fun _ _ ↦ rfl
  have i₁ := frameConleyZehnderIndex_reparam hF.isSymplecticFrame_atTop hΦ₁ hΦ₁σ continuous_id rfl
    rfl (SymplecticFrameSpace.isSymplecticFrame_of_point_eq (g := γ₁) R₁.continuous hγR₁) hΦ₁ hΦ₁σ
    (fun t v ↦ SymplecticFrameSpace.frame_apply_congr (hR₁ t) v) fun _ _ ↦ rfl
  linear_combination congrArg (RawCap.conleyZehnderIndex hσ hcap₀ hΦ₀ hΦ₀σ) htr +
    h₀ - h₁ + m₀ - m₁ + i₀ - i₁

end TauCeti.Floer

namespace TauCeti.Floer.IsCylinderFrame

open SmoothTwoForm HomotopyGroup SphericalCapClass

local notation "𝕀" => unitInterval

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
  {σ : SmoothTwoForm I M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {ω₀ : SymplecticForm W}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M} {y₀ y₁ : M} {γ₀ : Path y₀ y₀} {γ₁ : Path y₁ y₁}
  {F : ∀ z, W ≃L[ℝ] TangentSpace I (u z)} {ρ₀ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₀ t)}
  {ρ₁ : ∀ t, W ≃L[ℝ] TangentSpace I (γ₁ t)}
  {Φ₀ : ∀ t, TangentSpace I (γ₀ 0) ≃L[ℝ] TangentSpace I (γ₀ t)}
  {Φ₁ : ∀ t, TangentSpace I (γ₁ 0) ≃L[ℝ] TangentSpace I (γ₁ t)}

/-- **The indices of capped ends in a frame over a cylinder.** Let `u` be a cylinder in a symplectic
manifold with asymptotic loops `γ₀` at `-∞` and `γ₁` at `∞`, each with a smooth based cap, let `F`
be a symplectic frame along `u` with asymptotic frames `ρ₀`, `ρ₁`, and let `Φ₀`, `Φ₁` be continuous
families of linear symplectic maps along `γ₀`, `γ₁`. For all cap classes `κ₀` of `γ₀` and `κ₁` of
`γ₁`,

`2 c₁(A) + CZ(κ₁) - CZ(κ₀) = CZ^{ρ₁}(Φ₁) - CZ^{ρ₀}(Φ₀)`,

where `A` is the class of the period group by which the cap class obtained by following `κ₁` along
`u` (`TauCeti.Floer.SphericalCapClass.transportAlong`) differs from `κ₀`, and `c₁(A)` is the value
on `A` of a homomorphism `c` on `H₂(M; ℤ)` which is the first Chern number of `σ` on spherical
classes (the hypotheses `hc₀`, `hc₁`). -/
theorem two_mul_chern_add_conleyZehnderIndex_sub_eq (hσ : σ.IsNondegenerate)
    (hc₀ : ∀ a, c (hurewiczIntHom M y₀ 1 a) = hσ.firstChernHom y₀ a)
    (hc₁ : ∀ a, c (hurewiczIntHom M y₁ 1 a) = hσ.firstChernHom y₁ a)
    (hF : IsCylinderFrame σ ω₀ u γ₀ γ₁ F ρ₀ ρ₁)
    (hcap₀ : ∃ w, IsSmoothBasedCap I γ₀ w) (hcap₁ : ∃ w, IsSmoothBasedCap I γ₁ w)
    (hΦ₀ : Continuous fun p : 𝕀 × TangentSpace I (γ₀ 0) ↦
      (⟨γ₀ p.1, Φ₀ p.1 p.2⟩ : TangentBundle I M))
    (hΦ₁ : Continuous fun p : 𝕀 × TangentSpace I (γ₁ 0) ↦
      (⟨γ₁ p.1, Φ₁ p.1 p.2⟩ : TangentBundle I M))
    (hΦ₀σ : ∀ t u v, σ.eval₂ (γ₀ t) (Φ₀ t u) (Φ₀ t v) = σ.eval₂ (γ₀ 0) u v)
    (hΦ₁σ : ∀ t u v, σ.eval₂ (γ₁ t) (Φ₁ t u) (Φ₁ t v) = σ.eval₂ (γ₁ 0) u v)
    (κ₀ : SphericalCapClass ω c γ₀) (κ₁ : SphericalCapClass ω c γ₁) :
    2 * (PeriodGroup.chern _ _ (transportAlong (cylinderLoopHomotopy hF.continuous_map
          hF.map_zero_eq_map_one hF.tendsto_cylinderLoops_atBot hF.tendsto_cylinderLoops_atTop) κ₁
            -ᵥ κ₀) : ℝ) +
        conleyZehnderIndex hσ hc₁ hcap₁ hΦ₁ hΦ₁σ κ₁ - conleyZehnderIndex hσ hc₀ hcap₀ hΦ₀ hΦ₀σ κ₀ =
      frameConleyZehnderIndex ω₀ hF.isSymplecticFrame_atTop hΦ₁ hΦ₁σ -
        frameConleyZehnderIndex ω₀ hF.isSymplecticFrame_atBot hΦ₀ hΦ₀σ := by
  have h := conleyZehnderIndex_sub_conleyZehnderIndex hσ hc₀ hcap₀ hΦ₀ hΦ₀σ
    (transportAlong (cylinderLoopHomotopy hF.continuous_map hF.map_zero_eq_map_one
      hF.tendsto_cylinderLoops_atBot hF.tendsto_cylinderLoops_atTop) κ₁) κ₀
  rw [PeriodGroup.degree_apply] at h
  push_cast at h
  have h' : conleyZehnderIndex hσ hc₀ hcap₀ hΦ₀ hΦ₀σ
        (transportAlong (cylinderLoopHomotopy hF.continuous_map hF.map_zero_eq_map_one
          hF.tendsto_cylinderLoops_atBot hF.tendsto_cylinderLoops_atTop) κ₁) -
        frameConleyZehnderIndex ω₀ hF.isSymplecticFrame_atBot hΦ₀ hΦ₀σ =
      conleyZehnderIndex hσ hc₁ hcap₁ hΦ₁ hΦ₁σ κ₁ -
        frameConleyZehnderIndex ω₀ hF.isSymplecticFrame_atTop hΦ₁ hΦ₁σ := by
    induction κ₁ using induction_on with | h D =>
    rw [transportAlong_mk, conleyZehnderIndex_mk, conleyZehnderIndex_mk]
    exact hF.conleyZehnderIndex_transportAlong_sub hσ hcap₀ hcap₁ hΦ₀ hΦ₁ hΦ₀σ hΦ₁σ D
  linear_combination h - h'

/-- **The gradings of capped ends in a frame over a cylinder.** In the situation of
`TauCeti.Floer.IsCylinderFrame.two_mul_chern_add_conleyZehnderIndex_sub_eq`, suppose that the
families `Φ₀`, `Φ₁` start at the identity and that neither `Φ₀(1)` nor `Φ₁(1)` fixes a nonzero
vector, as for the linearized flows along nondegenerate orbits. Then the integer
`2 c₁(A) + μ(κ₁) - μ(κ₀)` formed from the gradings of the cap classes is
`CZ^{ρ₁}(Φ₁) - CZ^{ρ₀}(Φ₀)`. -/
theorem two_mul_chern_add_grading_sub_eq (hσ : σ.IsNondegenerate)
    (hc₀ : ∀ a, c (hurewiczIntHom M y₀ 1 a) = hσ.firstChernHom y₀ a)
    (hc₁ : ∀ a, c (hurewiczIntHom M y₁ 1 a) = hσ.firstChernHom y₁ a)
    (hF : IsCylinderFrame σ ω₀ u γ₀ γ₁ F ρ₀ ρ₁)
    (hcap₀ : ∃ w, IsSmoothBasedCap I γ₀ w) (hcap₁ : ∃ w, IsSmoothBasedCap I γ₁ w)
    (hΦ₀ : Continuous fun p : 𝕀 × TangentSpace I (γ₀ 0) ↦
      (⟨γ₀ p.1, Φ₀ p.1 p.2⟩ : TangentBundle I M))
    (hΦ₁ : Continuous fun p : 𝕀 × TangentSpace I (γ₁ 0) ↦
      (⟨γ₁ p.1, Φ₁ p.1 p.2⟩ : TangentBundle I M))
    (hΦ₀σ : ∀ t u v, σ.eval₂ (γ₀ t) (Φ₀ t u) (Φ₀ t v) = σ.eval₂ (γ₀ 0) u v)
    (hΦ₁σ : ∀ t u v, σ.eval₂ (γ₁ t) (Φ₁ t u) (Φ₁ t v) = σ.eval₂ (γ₁ 0) u v)
    (hΦ₀0 : ∀ v, Φ₀ 0 v = v) (hΦ₁0 : ∀ v, Φ₁ 0 v = v)
    (hΦ₀1 : ∀ v, Φ₀ 1 v = v → v = 0) (hΦ₁1 : ∀ v, Φ₁ 1 v = v → v = 0)
    (κ₀ : SphericalCapClass ω c γ₀) (κ₁ : SphericalCapClass ω c γ₁) :
    ((2 * PeriodGroup.chern _ _ (transportAlong (cylinderLoopHomotopy hF.continuous_map
          hF.map_zero_eq_map_one hF.tendsto_cylinderLoops_atBot hF.tendsto_cylinderLoops_atTop) κ₁
            -ᵥ κ₀) +
        grading hσ hc₁ hcap₁ hΦ₁ hΦ₁σ κ₁ - grading hσ hc₀ hcap₀ hΦ₀ hΦ₀σ κ₀ : ℤ) : ℝ) =
      frameConleyZehnderIndex ω₀ hF.isSymplecticFrame_atTop hΦ₁ hΦ₁σ -
        frameConleyZehnderIndex ω₀ hF.isSymplecticFrame_atBot hΦ₀ hΦ₀σ := by
  push_cast
  rw [grading_eq hσ hc₁ hcap₁ hΦ₁ hΦ₁σ hΦ₁0 hΦ₁1, grading_eq hσ hc₀ hcap₀ hΦ₀ hΦ₀σ hΦ₀0 hΦ₀1]
  exact hF.two_mul_chern_add_conleyZehnderIndex_sub_eq hσ hc₀ hc₁ hcap₀ hcap₁ hΦ₀ hΦ₁ hΦ₀σ hΦ₁σ
    κ₀ κ₁

end TauCeti.Floer.IsCylinderFrame
