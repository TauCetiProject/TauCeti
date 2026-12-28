/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Basic

/-!
# Cap classes along translated and cut cylinders

A continuous map `u` of `ℝ × ℝ` with `u(s, 0) = u(s, 1)`, whose loops `t ↦ u(s, t)` converge to
loops `γ₁` as `s → ∞` and `γ₀` as `s → -∞`, such as a Floer cylinder from an input orbit to an
output orbit, sweeps out a free homotopy of loops from `γ₁` to `γ₀`
(`TauCeti.cylinderLoopHomotopy`). Lifting cap classes along it
(`TauCeti.Floer.SphericalCapClass.transportAlong`) gives the class of the cylinder relative to caps
of its ends (`TauCeti.Floer.cylinderClass`). This file proves two properties of these classes that
the counts of capped Floer theory rest on.

* **Translation invariance.** The translated cylinder `(s, t) ↦ u(s + c, t)` lifts cap classes as
  `u` does (`TauCeti.Floer.SphericalCapClass.transportAlong_cylinderLoopHomotopy_comp_add`), so it
  has the class of `u` (`TauCeti.Floer.cylinderClass_transportAlong_cylinderLoopHomotopy_comp_add`).
  The moduli spaces of Floer cylinders are divided by the translations of `ℝ`, and this is what
  makes the class of a point of the quotient well defined.
* **Additivity under cutting.** Cut `u` at the height `L`, whose loop is `γ`, into its upper half
  `(s, t) ↦ u(max s L, t)`, from `γ₁` to `γ`, and its lower half `(s, t) ↦ u(min s L, t)`, from `γ`
  to `γ₀`. Lifting a cap class along `u` is lifting it along the upper half and then along the
  lower half
  (`TauCeti.Floer.SphericalCapClass.transportAlong_cylinderLoopHomotopy_min_transportAlong_max`),
  so the class of `u` relative to caps of two orbits is minus the sum of the classes of its two
  halves relative to any cap class of the loop `γ` at the cut, read on the cap classes of the loops
  (`TauCeti.Floer.cylinderClass_transportAlong_cylinderLoopHomotopy_eq_neg_add`); the sign is the
  one relating classes of orbit cap classes to classes of cap classes of loops
  (`TauCeti.Floer.OrbitCapClass.cylinderClass_transportAlong`). This is the
  splitting of the class of a cylinder along a long neck, where it is close to a broken trajectory.

Both come from the same fact: the free homotopy swept out by `(s, t) ↦ u(φ s, t)` is the one swept
out by `u` read along the path traced by `s ↦ sigmoid (φ s)`
(`TauCeti.exists_cylinderLoopHomotopy_comp_add_eq_reparamTime`,
`TauCeti.exists_cylinderLoopHomotopy_trans_eq_reparamTime`), and a time reparametrization does not
change transport (`TauCeti.Floer.SphericalCapClass.transportAlong_reparamTime`). The class
additivity then follows since transport preserves differences of cap classes
(`TauCeti.Floer.SphericalCapClass.transportAlong_vsub_transportAlong`).

Following a disc along a cylinder commutes with continuous maps `v : Z → X`: the cap obtained by
following the image of a disc along the image of a cylinder is the image of a disc
(`TauCeti.Floer.RawCap.exists_path_transportAlong_cylinderLoopHomotopy_eq`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 12.1, on capped orbits and the classes of Floer
  cylinders.
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, Section 3, on capped orbits.
-/

public section

open ContinuousMap Filter Topology

namespace TauCeti.Floer

open TauCeti

/-! ### Discs along the image of a cylinder -/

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

variable {M : Type} [TopologicalSpace M]
  {ω : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of M) →+ ℝ}
  {c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M}

/-! ### Cap classes of loops -/

namespace SphericalCapClass

variable {a b : M} {γ₀ : Path a a} {γ₁ : Path b b}

/-- **Translating a cylinder does not change transport of cap classes.** Lifting a cap class of
`γ₁` along the translated cylinder `(s, t) ↦ u(s + s₀, t)` is lifting it along `u`. -/
theorem transportAlong_cylinderLoopHomotopy_comp_add (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 γ₁.toContinuousMap)) (s₀ : ℝ)
    (q : SphericalCapClass ω c γ₁) :
    transportAlong (cylinderLoopHomotopy (u := fun z : ℝ × ℝ ↦ u (z.1 + s₀, z.2))
        (by fun_prop) (fun s ↦ hper (s + s₀))
        (tendsto_cylinderLoops_comp hu _ (tendsto_atBot_add_const_right _ s₀ tendsto_id) h₀)
        (tendsto_cylinderLoops_comp hu _ (tendsto_atTop_add_const_right _ s₀ tendsto_id) h₁)) q =
      transportAlong (cylinderLoopHomotopy hu hper h₀ h₁) q := by
  obtain ⟨r, hr, hr₀, hr₁, h⟩ :=
    exists_cylinderLoopHomotopy_comp_add_eq_reparamTime hu hper h₀ h₁ s₀
  rw [h, transportAlong_reparamTime]

/-- **Cutting a cylinder splits transport of cap classes.** Cut the cylinder `u` at the height `L`,
whose loop is `γ`. Lifting a cap class of `γ₁` along the upper half `(s, t) ↦ u(max s L, t)` and
then along the lower half `(s, t) ↦ u(min s L, t)` is lifting it along `u`. -/
theorem transportAlong_cylinderLoopHomotopy_min_transportAlong_max
    (hu : Continuous u) (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 γ₁.toContinuousMap)) (L : ℝ) {z : M}
    {γ : Path z z} (hγ : ∀ t : unitInterval, γ t = u (L, t)) (q : SphericalCapClass ω c γ₁) :
    transportAlong (cylinderLoopHomotopy (u := fun w : ℝ × ℝ ↦ u (min w.1 L, w.2))
          (by fun_prop) (fun s ↦ hper (min s L))
          (tendsto_cylinderLoops_comp hu _
            (tendsto_atBot_mono (fun s ↦ min_le_left s L) tendsto_id) h₀)
          (tendsto_cylinderLoops_comp_of_eventually_eq _
            ((eventually_ge_atTop L).mono fun _ ↦ min_eq_right) hγ))
        (transportAlong (cylinderLoopHomotopy (u := fun w : ℝ × ℝ ↦ u (max w.1 L, w.2))
            (by fun_prop) (fun s ↦ hper (max s L))
            (tendsto_cylinderLoops_comp_of_eventually_eq _
              ((eventually_le_atBot L).mono fun _ ↦ max_eq_right) hγ)
            (tendsto_cylinderLoops_comp hu _
              (tendsto_atTop_mono (fun s ↦ le_max_left s L) tendsto_id) h₁)) q) =
      transportAlong (cylinderLoopHomotopy hu hper h₀ h₁) q := by
  obtain ⟨r, hr, hr₀, hr₁, h⟩ := exists_cylinderLoopHomotopy_trans_eq_reparamTime hu hper h₀ h₁ L hγ
  rw [← transportAlong_trans, h, transportAlong_reparamTime]

end SphericalCapClass

/-! ### Cap classes of orbits -/

section Orbit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {X : ℝ → (x : M) → TangentSpace I x}
  {x₀ x₁ : contractiblePeriodicSolutions X 1}

/-- **Translating a cylinder between orbits does not change transport of their cap classes.** -/
theorem OrbitCapClass.transportAlong_cylinderLoopHomotopy_comp_add (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 (orbitLoop x₀).toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 (orbitLoop x₁).toContinuousMap)) (s₀ : ℝ)
    (q : OrbitCapClass ω c x₁) :
    OrbitCapClass.transportAlong (cylinderLoopHomotopy (u := fun z : ℝ × ℝ ↦ u (z.1 + s₀, z.2))
        (by fun_prop) (fun s ↦ hper (s + s₀))
        (tendsto_cylinderLoops_comp hu _ (tendsto_atBot_add_const_right _ s₀ tendsto_id) h₀)
        (tendsto_cylinderLoops_comp hu _ (tendsto_atTop_add_const_right _ s₀ tendsto_id) h₁)) q =
      OrbitCapClass.transportAlong (cylinderLoopHomotopy hu hper h₀ h₁) q :=
  OrbitCapClass.toSphericalCapClass.injective (by
    rw [OrbitCapClass.toSphericalCapClass_transportAlong,
      OrbitCapClass.toSphericalCapClass_transportAlong,
      SphericalCapClass.transportAlong_cylinderLoopHomotopy_comp_add])

variable [PathConnectedSpace M]

/-- **A translated cylinder has the same class.** The class of the translated cylinder
`(s, t) ↦ u(s + s₀, t)` relative to cap classes `q₁` of the input orbit and `q₀` of the output
orbit is the class of `u`. -/
theorem cylinderClass_transportAlong_cylinderLoopHomotopy_comp_add (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 (orbitLoop x₀).toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 (orbitLoop x₁).toContinuousMap)) (s₀ : ℝ)
    (q₁ : OrbitCapClass ω c x₁) (q₀ : OrbitCapClass ω c x₀) :
    cylinderClass (OrbitCapClass.transportAlong
        (cylinderLoopHomotopy (u := fun z : ℝ × ℝ ↦ u (z.1 + s₀, z.2))
          (by fun_prop) (fun s ↦ hper (s + s₀))
          (tendsto_cylinderLoops_comp hu _ (tendsto_atBot_add_const_right _ s₀ tendsto_id) h₀)
          (tendsto_cylinderLoops_comp hu _ (tendsto_atTop_add_const_right _ s₀ tendsto_id) h₁)))
        q₁ q₀ =
      cylinderClass (OrbitCapClass.transportAlong (cylinderLoopHomotopy hu hper h₀ h₁)) q₁ q₀ := by
  rw [cylinderClass_def, cylinderClass_def,
    OrbitCapClass.transportAlong_cylinderLoopHomotopy_comp_add hu hper h₀ h₁ s₀]

/-- **The class of a cylinder is minus the sum of the classes of its halves.** Cut a cylinder `u`
from the orbit `x₁` to the orbit `x₀` at the height `L`, whose loop is `γ`, and pick any cap class
`q` of `γ`. The class of `u` relative to cap classes `q₁` of `x₁` and `q₀` of `x₀` is minus the
sum of the class `q -ᵥ T₊ q₁` of its upper half `T₊ : (s, t) ↦ u(max s L, t)` and the class
`q₀ -ᵥ T₋ q` of its lower half `T₋ : (s, t) ↦ u(min s L, t)`, read on the cap classes of the
loops; the sign is the one relating classes of orbit cap classes to classes of cap classes of loops
(`TauCeti.Floer.OrbitCapClass.cylinderClass_transportAlong`). -/
theorem cylinderClass_transportAlong_cylinderLoopHomotopy_eq_neg_add (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 (orbitLoop x₀).toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 (orbitLoop x₁).toContinuousMap)) (L : ℝ)
    {z : M} {γ : Path z z} (hγ : ∀ t : unitInterval, γ t = u (L, t)) (q₁ : OrbitCapClass ω c x₁)
    (q : SphericalCapClass ω c γ) (q₀ : OrbitCapClass ω c x₀) :
    cylinderClass (OrbitCapClass.transportAlong (cylinderLoopHomotopy hu hper h₀ h₁)) q₁ q₀ =
      -((q -ᵥ SphericalCapClass.transportAlong
          (cylinderLoopHomotopy (u := fun w : ℝ × ℝ ↦ u (max w.1 L, w.2))
              (by fun_prop) (fun s ↦ hper (max s L))
              (tendsto_cylinderLoops_comp_of_eventually_eq _
                ((eventually_le_atBot L).mono fun _ ↦ max_eq_right) hγ)
              (tendsto_cylinderLoops_comp hu _
                (tendsto_atTop_mono (fun s ↦ le_max_left s L) tendsto_id) h₁))
          (OrbitCapClass.toSphericalCapClass q₁)) +
        (OrbitCapClass.toSphericalCapClass q₀ -ᵥ SphericalCapClass.transportAlong
          (cylinderLoopHomotopy (u := fun w : ℝ × ℝ ↦ u (min w.1 L, w.2))
              (by fun_prop) (fun s ↦ hper (min s L))
              (tendsto_cylinderLoops_comp hu _
                (tendsto_atBot_mono (fun s ↦ min_le_left s L) tendsto_id) h₀)
              (tendsto_cylinderLoops_comp_of_eventually_eq _
                ((eventually_ge_atTop L).mono fun _ ↦ min_eq_right) hγ)) q)) := by
  rw [OrbitCapClass.cylinderClass_transportAlong, cylinderClass_def,
    ← SphericalCapClass.transportAlong_cylinderLoopHomotopy_min_transportAlong_max
      hu hper h₀ h₁ L hγ,
    ← vsub_add_vsub_cancel _ (SphericalCapClass.transportAlong
      (cylinderLoopHomotopy (u := fun w : ℝ × ℝ ↦ u (min w.1 L, w.2))
          (by fun_prop) (fun s ↦ hper (min s L))
          (tendsto_cylinderLoops_comp hu _
            (tendsto_atBot_mono (fun s ↦ min_le_left s L) tendsto_id) h₀)
          (tendsto_cylinderLoops_comp_of_eventually_eq _
            ((eventually_ge_atTop L).mono fun _ ↦ min_eq_right) hγ)) q),
    SphericalCapClass.transportAlong_vsub_transportAlong]
  exact congrArg Neg.neg (add_comm _ _)

end Orbit

end TauCeti.Floer
