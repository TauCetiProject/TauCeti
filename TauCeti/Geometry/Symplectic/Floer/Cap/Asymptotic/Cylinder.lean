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
  so the class of `u` relative to caps of two orbits is the sum of the classes of its two halves,
  for any cap class of the loop `γ` at the cut
  (`TauCeti.Floer.cylinderClass_transportAlong_cylinderLoopHomotopy_eq_neg_add`). This is the
  splitting of the class of a cylinder along a long neck, where it is close to a broken trajectory.

Both come from the same fact: the free homotopy swept out by `(s, t) ↦ u(φ s, t)` is the one swept
out by `u` read along the path traced by `s ↦ sigmoid (φ s)`
(`TauCeti.exists_cylinderLoopHomotopy_comp_add_eq_reparamTime`,
`TauCeti.exists_cylinderLoopHomotopy_trans_eq_reparamTime`), and a time reparametrization does not
change transport (`TauCeti.Floer.SphericalCapClass.transportAlong_reparamTime`). The class
additivity then follows since transport preserves differences of cap classes
(`TauCeti.Floer.SphericalCapClass.transportAlong_vsub_transportAlong`).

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
    (hu' : Continuous fun z : ℝ × ℝ ↦ u (z.1 + s₀, z.2))
    (hper' : ∀ s, u (s + s₀, 0) = u (s + s₀, 1))
    (h₀' : Tendsto (cylinderLoops (fun z : ℝ × ℝ ↦ u (z.1 + s₀, z.2)) hu') atBot
      (𝓝 γ₀.toContinuousMap))
    (h₁' : Tendsto (cylinderLoops (fun z : ℝ × ℝ ↦ u (z.1 + s₀, z.2)) hu') atTop
      (𝓝 γ₁.toContinuousMap)) (q : SphericalCapClass ω c γ₁) :
    transportAlong (cylinderLoopHomotopy hu' hper' h₀' h₁') q =
      transportAlong (cylinderLoopHomotopy hu hper h₀ h₁) q := by
  obtain ⟨r, hr, hr₀, hr₁, h⟩ :=
    exists_cylinderLoopHomotopy_comp_add_eq_reparamTime hu hper h₀ h₁ s₀ hu' hper' h₀' h₁'
  rw [h, transportAlong_reparamTime]

/-- **Cutting a cylinder splits transport of cap classes.** Cut the cylinder `u` at the height `L`,
whose loop is `γ`. Lifting a cap class of `γ₁` along the upper half `(s, t) ↦ u(max s L, t)` and
then along the lower half `(s, t) ↦ u(min s L, t)` is lifting it along `u`. -/
theorem transportAlong_cylinderLoopHomotopy_min_transportAlong_max
    (hu : Continuous u) (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 γ₀.toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 γ₁.toContinuousMap)) (L : ℝ) {z : M}
    {γ : Path z z} (hγ : ∀ t : unitInterval, γ t = u (L, t))
    (huMax : Continuous fun w : ℝ × ℝ ↦ u (max w.1 L, w.2))
    (hperMax : ∀ s, u (max s L, 0) = u (max s L, 1))
    (h₀Max : Tendsto (cylinderLoops (fun w : ℝ × ℝ ↦ u (max w.1 L, w.2)) huMax) atBot
      (𝓝 γ.toContinuousMap))
    (h₁Max : Tendsto (cylinderLoops (fun w : ℝ × ℝ ↦ u (max w.1 L, w.2)) huMax) atTop
      (𝓝 γ₁.toContinuousMap))
    (huMin : Continuous fun w : ℝ × ℝ ↦ u (min w.1 L, w.2))
    (hperMin : ∀ s, u (min s L, 0) = u (min s L, 1))
    (h₀Min : Tendsto (cylinderLoops (fun w : ℝ × ℝ ↦ u (min w.1 L, w.2)) huMin) atBot
      (𝓝 γ₀.toContinuousMap))
    (h₁Min : Tendsto (cylinderLoops (fun w : ℝ × ℝ ↦ u (min w.1 L, w.2)) huMin) atTop
      (𝓝 γ.toContinuousMap)) (q : SphericalCapClass ω c γ₁) :
    transportAlong (cylinderLoopHomotopy huMin hperMin h₀Min h₁Min)
        (transportAlong (cylinderLoopHomotopy huMax hperMax h₀Max h₁Max) q) =
      transportAlong (cylinderLoopHomotopy hu hper h₀ h₁) q := by
  obtain ⟨r, hr, hr₀, hr₁, h⟩ := exists_cylinderLoopHomotopy_trans_eq_reparamTime hu hper h₀ h₁ L
    hγ huMax hperMax h₀Max h₁Max huMin hperMin h₀Min h₁Min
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
    (hu' : Continuous fun z : ℝ × ℝ ↦ u (z.1 + s₀, z.2))
    (hper' : ∀ s, u (s + s₀, 0) = u (s + s₀, 1))
    (h₀' : Tendsto (cylinderLoops (fun z : ℝ × ℝ ↦ u (z.1 + s₀, z.2)) hu') atBot
      (𝓝 (orbitLoop x₀).toContinuousMap))
    (h₁' : Tendsto (cylinderLoops (fun z : ℝ × ℝ ↦ u (z.1 + s₀, z.2)) hu') atTop
      (𝓝 (orbitLoop x₁).toContinuousMap)) (q : OrbitCapClass ω c x₁) :
    OrbitCapClass.transportAlong (cylinderLoopHomotopy hu' hper' h₀' h₁') q =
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
    (hu' : Continuous fun z : ℝ × ℝ ↦ u (z.1 + s₀, z.2))
    (hper' : ∀ s, u (s + s₀, 0) = u (s + s₀, 1))
    (h₀' : Tendsto (cylinderLoops (fun z : ℝ × ℝ ↦ u (z.1 + s₀, z.2)) hu') atBot
      (𝓝 (orbitLoop x₀).toContinuousMap))
    (h₁' : Tendsto (cylinderLoops (fun z : ℝ × ℝ ↦ u (z.1 + s₀, z.2)) hu') atTop
      (𝓝 (orbitLoop x₁).toContinuousMap)) (q₁ : OrbitCapClass ω c x₁)
    (q₀ : OrbitCapClass ω c x₀) :
    cylinderClass (OrbitCapClass.transportAlong (cylinderLoopHomotopy hu' hper' h₀' h₁')) q₁ q₀ =
      cylinderClass (OrbitCapClass.transportAlong (cylinderLoopHomotopy hu hper h₀ h₁)) q₁ q₀ := by
  rw [cylinderClass_def, cylinderClass_def,
    OrbitCapClass.transportAlong_cylinderLoopHomotopy_comp_add hu hper h₀ h₁ s₀ hu' hper' h₀' h₁']

/-- **The class of a cylinder is the sum of the classes of its halves.** Cut a cylinder `u` from
the orbit `x₁` to the orbit `x₀` at the height `L`, whose loop is `γ`, and pick any cap class `q`
of `γ`. The class of `u` relative to cap classes `q₁` of `x₁` and `q₀` of `x₀` is minus the sum of
the class `q -ᵥ T₊ q₁` of its upper half `T₊ : (s, t) ↦ u(max s L, t)` and the class
`q₀ -ᵥ T₋ q` of its lower half `T₋ : (s, t) ↦ u(min s L, t)`, read on the cap classes of the
loops; the sign is the one relating classes of orbit cap classes to classes of cap classes of loops
(`TauCeti.Floer.OrbitCapClass.cylinderClass_transportAlong`). -/
theorem cylinderClass_transportAlong_cylinderLoopHomotopy_eq_neg_add (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 (orbitLoop x₀).toContinuousMap))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 (orbitLoop x₁).toContinuousMap)) (L : ℝ)
    {z : M} {γ : Path z z} (hγ : ∀ t : unitInterval, γ t = u (L, t))
    (huMax : Continuous fun w : ℝ × ℝ ↦ u (max w.1 L, w.2))
    (hperMax : ∀ s, u (max s L, 0) = u (max s L, 1))
    (h₀Max : Tendsto (cylinderLoops (fun w : ℝ × ℝ ↦ u (max w.1 L, w.2)) huMax) atBot
      (𝓝 γ.toContinuousMap))
    (h₁Max : Tendsto (cylinderLoops (fun w : ℝ × ℝ ↦ u (max w.1 L, w.2)) huMax) atTop
      (𝓝 (orbitLoop x₁).toContinuousMap))
    (huMin : Continuous fun w : ℝ × ℝ ↦ u (min w.1 L, w.2))
    (hperMin : ∀ s, u (min s L, 0) = u (min s L, 1))
    (h₀Min : Tendsto (cylinderLoops (fun w : ℝ × ℝ ↦ u (min w.1 L, w.2)) huMin) atBot
      (𝓝 (orbitLoop x₀).toContinuousMap))
    (h₁Min : Tendsto (cylinderLoops (fun w : ℝ × ℝ ↦ u (min w.1 L, w.2)) huMin) atTop
      (𝓝 γ.toContinuousMap)) (q₁ : OrbitCapClass ω c x₁) (q : SphericalCapClass ω c γ)
    (q₀ : OrbitCapClass ω c x₀) :
    cylinderClass (OrbitCapClass.transportAlong (cylinderLoopHomotopy hu hper h₀ h₁)) q₁ q₀ =
      -((q -ᵥ SphericalCapClass.transportAlong (cylinderLoopHomotopy huMax hperMax h₀Max h₁Max)
          (OrbitCapClass.toSphericalCapClass q₁)) +
        (OrbitCapClass.toSphericalCapClass q₀ -ᵥ SphericalCapClass.transportAlong
          (cylinderLoopHomotopy huMin hperMin h₀Min h₁Min) q)) := by
  rw [OrbitCapClass.cylinderClass_transportAlong, cylinderClass_def,
    ← SphericalCapClass.transportAlong_cylinderLoopHomotopy_min_transportAlong_max
      hu hper h₀ h₁ L hγ huMax hperMax h₀Max h₁Max huMin hperMin h₀Min h₁Min,
    ← vsub_add_vsub_cancel _ (SphericalCapClass.transportAlong
      (cylinderLoopHomotopy huMin hperMin h₀Min h₁Min) q),
    SphericalCapClass.transportAlong_vsub_transportAlong]
  exact congrArg Neg.neg (add_comm _ _)

end Orbit

end TauCeti.Floer
