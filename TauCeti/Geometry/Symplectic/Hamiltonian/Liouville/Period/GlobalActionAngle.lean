/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Model
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Monodromy
import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Compact
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Hamiltonian
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LatticeQuotient.DevelopingMap
import Mathlib.Algebra.Group.Subgroup.Finsupp
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.RegularValue
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.LinearAlgebra.Matrix.TransposeLattice
import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Action–angle coordinates: Duistermaat's criterion and uniqueness

Let `σ` be a symplectic form on a boundaryless manifold `M`, let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
and let `p > 0`. **Global action–angle coordinates** are an injective local diffeomorphism

`Φ : M → T*(ι → ℝ/pℤ)`

into the cotangent bundle of the torus which pulls the canonical form `ω = ∑ j, dθ_j ∧ dI_j` back
to `σ` and whose actions are functions on the base, `I ∘ Φ = a ∘ π` for a map `a : B → ℝ^ι`
(`TauCeti.CotangentBundle.torusActions`). Without injectivity of `Φ`, we call a symplectic local
diffeomorphism with actions `a ∘ π` which is only injective on every fibre of `π`
**action–angle coordinates on `B × Tⁿ`**: such a `Φ` gives a diffeomorphism `M ≃ B × Tⁿ` over `B`,
the map `y ↦ (π y, θ(Φ y))` recording the base point and the angles of `Φ y`
(`IsLagrangianFibration.exists_diffeomorph_prod_of_actionAngle`). Here `a` is a local
diffeomorphism but need not be injective.

`IsLagrangianTorusFibration.exists_actionAngle_of_lagrangian_section` is the sufficiency half of
Duistermaat's criterion. This file proves the necessity half: coordinates on `B × Tⁿ` force

* **exact periods**: the period lattice at `b` is spanned by the covectors `p • da_j(b)`
  (`IsLagrangianTorusFibration.periodLattice_eq_closure_of_actionAngle`), so the period forms are
  exact and globally framed, and the linear monodromy is trivial;
* **a Lagrangian section**: the zero angles `θ = 0` give a smooth section `s` of `π` with
  `s^* σ = 0` (`IsLagrangianFibration.exists_lagrangian_section_of_actionAngle`), so the
  Lagrangian class of `π` vanishes;

and global action–angle coordinates moreover force

* **injective actions**: the developing map `a` is injective
  (`IsLagrangianFibration.injective_of_actionAngle`).

Smoothness of the actions descends along any submersion with boundaryless source model at
every point of its image. For a Lagrangian fibration the differential of the actions is
invertible there, even for noncompact fibres. If `B` is compact and both `B` and `ι` are nonempty,
the actions of even a continuous open map cannot descend to `B`. The range of `a` would be both
open and compact in `ℝ^ι`
(`Topology.IsQuotientMap.not_exists_actionAngle_of_compactSpace`).

Together these are **Duistermaat's criterion**: for a local diffeomorphism `a`, there are
action–angle coordinates on `B × Tⁿ` with actions `a` exactly when the period lattice is spanned by
the `p • da_j` and `π` has a smooth Lagrangian section
(`IsLagrangianTorusFibration.exists_actionAngle_iff`), and global action–angle coordinates exactly
when moreover `a` is injective (`IsLagrangianTorusFibration.exists_injective_actionAngle_iff`,
which over a base of dimension `|ι|` asks only that `a` be smooth). A globally framed period lattice
has trivial linear monodromy, and conversely trivial monodromy over a connected base gives a global
frame of closed one-forms
(`IsLagrangianTorusFibration.exists_periodLattice_eq_closure_of_latticeMonodromyHom_eq_one`).

The Hamiltonian flows of `(c ⬝ᵥ a) ∘ π` on `M` and `c ⬝ᵥ I` on `T*Tⁿ` are related by `Φ`,
since `Φ` is symplectic and `(c ⬝ᵥ a) ∘ π = (c ⬝ᵥ I) ∘ Φ`,
and the latter turns the angles linearly, `κ(θ, I) ↦ κ(θ + t c, I)`
(`TauCeti.CotangentBundle.isMIntegralCurve_actionAngleCover_add_smul`). The covector
`∑ j, c_j da_j(b)` acts on the fibre over `b` by the time-one map of the first flow, so in the
chart it translates the angles by `c`
(`IsLagrangianTorusFibration.apply_fiberAction_of_actionAngle`). A covector is a period exactly
when this translation fixes a point, that is, by injectivity of `Φ` on the fibre, when
`c ∈ p ℤ^ι`. Every covector at `b` has this form, because `da_b` is invertible
(`IsLagrangianFibration.bijective_mfderiv_of_actionAngle`): the actions are a submersion and
`B` has half the dimension of `M`.

Fibre coverage is independent of symplecticity of `Φ`. The map `y ↦ (π y, θ(Φ y))` is a local
diffeomorphism, so the angles on each fibre form an open subset of the torus. For a nonempty
compact fibre this subset is also closed and nonempty, hence the whole torus. Thus two fibres
with the same actions have images meeting in a point and coincide if `Φ` is injective. Fibrewise
injectivity suffices for the product map to be a diffeomorphism, because angles and actions
determine a covector (`TauCeti.CotangentBundle.ext_torusActions`). For a symplectic chart the zero
angles `(b, 0)` then give the Lagrangian section, since `κ(0, ·)` pulls `ω` back to zero
(`TauCeti.CotangentBundle.mpullback_actionAngleCover_zero_comp_symplecticForm`).

Coordinates on `B × Tⁿ` are **unique up to integral affine changes and an angle gauge**.
Assume only that each chart is injective on the fibres of `π`. If `Φ'` is a second chart with
actions `a'` over a preconnected base, then `a' = P a + b₀` for some
`P ∈ GL(ι, ℤ)` and `b₀ : ι → ℝ` (`IsLagrangianTorusFibration.exists_eq_mulVec_add_of_actionAngle`),
and on each fibre the change is `(θ, I) ↦ (P⁻ᵀ θ + g, P I + b₀)` for angles `g`,
smooth modulo `p ℤ^ι`, with `∑ i, dg_i ∧ da'_i = 0`
(`IsLagrangianTorusFibration.exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle`).
So for local real lifts of `g` the one-form `∑ i, g_i dI'_i` in the actions `I' = a'` is closed, and
by the Poincaré lemma `g` is locally a gradient `∂S/∂I'` of a function of the actions: the angle
gauge of local action–angle coordinates.

The proof compares the period lattices. At each point both `p • da_j(b)` and `p • da'_j(b)` span
the period lattice, so `da' = N da` with `N ∈ GL(ι, ℤ)`
(`IsLagrangianTorusFibration.exists_mfderiv_eq_mulVec_of_actionAngle`). The matrix is locally
constant since `da` is invertible, hence constant on the preconnected base. This gives the
affine relation by `TauCeti.exists_eq_mulVec_add_of_forall_exists_mfderiv_eq`.
The covector `θ ⬝ᵥ da` then equals
`θ P⁻¹ ⬝ᵥ da'`, so the fibre action that moves the point `s(b)` with zero angles in `Φ` to the point
with angles `θ` translates the angles in `Φ'` by `θ P⁻¹`; the gauge `g(b)` is the angle of `s(b)`
in `Φ'`. Since `s` is Lagrangian, `Φ' ∘ s` pulls the canonical form back to zero, which in angle and
action differentials (`TauCeti.CotangentBundle.eval₂_symplecticForm_eq_dotProduct_sub`) is the
closedness of the gauge.

## Main results

* `Manifold.IsSubmersion.contMDiffAt_of_actionAngle` and
  `Manifold.IsSubmersion.contMDiff_of_actionAngle`: when the actions of a `C^n` map factor through
  a `C^n` submersion, they descend with the same regularity at every point of its image, hence on
  the whole base for a surjective submersion.
* `IsLagrangianFibration.bijective_mfderiv_of_actionAngle`: the differential of the actions is
  invertible on the image of the fibration.
* `IsLagrangianFibration.exists_apply_eq_actionAngleCover_of_actionAngle`: every nonempty
  compact fibre attains all angles, even without symplecticity of the local diffeomorphism.
* `IsLagrangianFibration.injOn_of_actionAngle`: for compact fibres and injective coordinates,
  the actions distinguish points in the image of the fibration.
* `Topology.IsQuotientMap.not_exists_actionAngle_of_compactSpace`: over a compact nonempty
  base, even a continuous open map cannot have a nonempty family of actions on the base.

For surjective Lagrangian fibrations with compact fibres, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianFibration`:

* `exists_diffeomorph_prod_of_actionAngle`: a chart injective on fibres gives a diffeomorphism
  `M ≃ B × Tⁿ` over `B`.
* `injective_of_actionAngle` and `isOpenEmbedding_of_actionAngle`: the actions of an injective
  chart embed the base as an open set.
* `isOpen_range_and_exists_contMDiffOn_apply_eq_of_actionAngle`: the actions identify the base
  with the open set `a(B)`, with smooth inverse `c ↦ π(Φ⁻¹(κ(0, c)))`.
* `exists_lagrangian_section_of_actionAngle`: the zero angles give a smooth Lagrangian section.

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`:

* `apply_fiberAction_of_actionAngle`: in global action–angle coordinates the covector
  `∑ j, c_j da_j(b)` translates the angles by `c`.
* `periodLattice_eq_closure_of_actionAngle`: the period lattice is spanned by the `p • da_j`.
* `periodLattice_eq_closure_developingForm`: exact period forms `p • da_j` spanning the period
  lattice are the developing forms of `a`.
* `latticeMonodromyHom_eq_one_of_periodLattice_eq_closure_smul_mfderiv`: exact period forms
  `p • da_j` spanning the period lattice force trivial linear monodromy.
* `exists_actionAngle_iff`, `exists_injective_actionAngle_iff`: Duistermaat's criterion for
  action–angle coordinates on `B × Tⁿ` and for global action–angle coordinates.
* `exists_mfderiv_eq_mulVec_of_actionAngle`: the differentials of the actions of two charts differ
  by an element of `GL(ι, ℤ)` at every point.
* `exists_eq_mulVec_add_of_actionAngle`: over a preconnected base, the actions of two charts differ
  by an integral affine change.
* `exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle`: over a preconnected base,
  two charts differ by an integral affine change of the actions and an angle gauge.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Sections 1–2 (the integral affine structure of the actions, and the obstructions to
  global action–angle coordinates).
* R. Sjamaar, *Hans Duistermaat's contributions to Poisson geometry*, Bull. Braz. Math. Soc.
  (N.S.) 42 (2011), 783–803, arXiv:1110.5627, pp. 6–10 (Duistermaat's criterion for action–angle
  coordinates on `B × Tⁿ` with a locally diffeomorphic action map).
-/

public section

noncomputable section

open Bundle (TotalSpace)
open Function Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open CotangentBundle

variable {E H M F H' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  [T2Space B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) [Fact (0 < p)] {a : B → ι → ℝ}
  {Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}

variable (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)
  (hΦ : IsLocalDiffeomorph I
    ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ)
  (hΦσ : SmoothForm.mpullback Φ hΦ.contMDiff
    (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) =
      σ)
  (hΦa : ∀ y, torusActions p (Φ y) = a (π y))

/-! ### Openness and smoothness of the actions -/

section Differential

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ F]
  [IsManifold J ∞ B] [T2Space B]

omit [I.Boundaryless] [IsManifold I ∞ M] in
include hΦa in
/-- If the actions of an open map into the torus cotangent bundle factor through a continuous
surjection, the induced action map on the base is open. -/
theorem _root_.TauCeti.CotangentBundle.isOpenMap_of_actionAngle (hπ : Continuous π)
    (hsurj : Surjective π) (hopen : IsOpenMap Φ) : IsOpenMap a := by
  refine IsOpenMap.of_comp hπ hsurj ?_
  rw [show a ∘ π = torusActions p ∘ Φ from (funext hΦa).symm]
  exact (isSubmersion_torusActions (ι := ι) p).isOpenMap.comp hopen

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- **No action–angle coordinates over a compact base.** For a quotient map onto a nonempty
compact base, the actions of a continuous open map cannot descend to the base if there is at
least one action. Their range would be both open and compact in a positive-dimensional vector
space. This applies in particular to every surjective submersion with boundaryless source. -/
theorem _root_.Topology.IsQuotientMap.not_exists_actionAngle_of_compactSpace [CompactSpace B]
    [Nonempty B] [Nonempty ι] (hπ : Topology.IsQuotientMap π) :
    ¬ ∃ (a : B → ι → ℝ)
      (Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)),
      Continuous Φ ∧ IsOpenMap Φ ∧ ∀ y, torusActions p (Φ y) = a (π y) := by
  rintro ⟨a, Φ, hΦc, hΦo, hΦa⟩
  have ha : Continuous a := by
    rw [hπ.continuous_iff, show a ∘ π = torusActions p ∘ Φ from (funext hΦa).symm]
    exact (contMDiff_torusActions (ι := ι) p).continuous.comp hΦc
  have hopen := isOpenMap_of_actionAngle p hΦa hπ.continuous hπ.surjective hΦo
  have hc := isCompact_range ha
  exact hc.ne_univ (IsClopen.eq_univ ⟨hc.isClosed, hopen.isOpen_range⟩ (range_nonempty a))

section Descent

variable {n : ℕ∞} (hπ : Manifold.IsSubmersion I J n π) (hsurj : Surjective π)
  (hΦm : ContMDiff I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
    𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) n Φ)

omit [IsManifold I ∞ M]
include hπ hΦa hΦm

/-- If the actions of a `C^n` map `Φ` factor through a `C^n` submersion `π` with boundaryless
source model, the induced actions are `C^n` at each point in the image of `π`. -/
theorem _root_.Manifold.IsSubmersion.contMDiffAt_of_actionAngle (b : B) (hb : b ∈ range π) :
    ContMDiffAt J 𝓘(ℝ, ι → ℝ) n a b := by
  obtain ⟨y, rfl⟩ := hb
  refine ((hπ.isSubmersionAt y).contMDiffAt_comp_iff le_rfl).1 ?_
  rw [show a ∘ π = torusActions p ∘ Φ from (funext hΦa).symm]
  exact ((contMDiff_torusActions (ι := ι) p).of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).comp hΦm y

include hsurj in
/-- The actions of a `C^n` map descend along a surjective `C^n` submersion with boundaryless
source model. -/
theorem _root_.Manifold.IsSubmersion.contMDiff_of_actionAngle : ContMDiff J 𝓘(ℝ, ι → ℝ) n a :=
  fun b ↦ hπ.contMDiffAt_of_actionAngle p hΦa hΦm b (hsurj b)

end Descent

/-! ### The differential of the actions -/

omit [I.Boundaryless] [IsManifold I ∞ M] [DecidableEq ι] in
include hΦ in
/-- A chart at a point identifies the model of `M` with a finite-dimensional space.
The differential of `π` then exhibits the model of `B` as a quotient. -/
private theorem finiteDimensional_of_actionAngle [Nonempty M]
    (hπ : Manifold.IsSubmersion I J ∞ π) :
    FiniteDimensional ℝ E ∧ FiniteDimensional ℝ F := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hE : FiniteDimensional ℝ E :=
    ((hΦ x).mfderivToContinuousLinearEquiv (by simp)).symm.toLinearEquiv.finiteDimensional
  exact ⟨hE, FiniteDimensional.of_surjective (mfderiv I J π x).toLinearMap
    (hπ.surjective_mfderiv (by simp) x)⟩

include hΦ hΦa in
/-- **The differential of the actions is invertible.** If the actions of a local diffeomorphism
factor through a Lagrangian fibration, then `da_b` is bijective at every point in its image.
The action map is a submersion and `B` has half the dimension of `M`. -/
theorem IsLagrangianFibration.bijective_mfderiv_of_actionAngle (h : hσ.IsLagrangianFibration J π)
    (b : B) (hb : b ∈ range π) : Bijective (mfderiv J 𝓘(ℝ, ι → ℝ) a b) := by
  obtain ⟨y, rfl⟩ := hb
  have : Nonempty M := ⟨y⟩
  obtain ⟨_, _⟩ := finiteDimensional_of_actionAngle p hΦ h.isSubmersion
  have hreg : IsRegularPoint J 𝓘(ℝ, ι → ℝ) a (π y) := by
    rw [← (h.isSubmersion.isSubmersionAt y).isRegularPoint_comp_iff (by simp),
      show a ∘ π = torusActions p ∘ Φ from (funext hΦa).symm,
      (hΦ y).isRegularPoint_comp_iff (by simp), isRegularPoint_iff]
    exact surjective_mfderiv_torusActions p (Φ y)
  have hE := (hΦ y).finrank_eq (by simp)
  rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, ← h.two_mul_finrank] at hE
  have hF : Module.finrank ℝ F = Module.finrank ℝ (ι → ℝ) := by omega
  exact ⟨(isRegularPoint_iff_injective_mfderiv hF).1 hreg, isRegularPoint_iff.1 hreg⟩

end Differential

/-! ### Local coordinates given by the base point and the angles -/

section Product

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [FiniteDimensional ℝ F]
  [T2Space B]
include hΦ hΦa

omit [IsManifold J ∞ B] [I.Boundaryless] [IsManifold I ∞ M] in
/-- A tangent vector killed by `dπ` and by the differential of the angles `y ↦ θ(Φ y)` is zero:
its image under `dΦ` pairs to zero with every vector under the canonical form. -/
private theorem eq_zero_of_mfderiv_eq_zero_of_actionAngle {y : M} {v : TangentSpace I y}
    (hπ : MDifferentiableAt I J π y) (ha : MDifferentiableAt J 𝓘(ℝ, ι → ℝ) a (π y))
    (hv₁ : mfderiv I J π y v = 0)
    (hv₂ : mfderiv I (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun y ↦ (Φ y).proj) y v = 0) :
    v = 0 := by
  have hΦy := (hΦ.contMDiff y).mdifferentiableAt (by simp)
  have hdθ : mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
      (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) TotalSpace.proj (Φ y)
      (mfderiv I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) Φ y v) =
        (0 : ι → ℝ) := by
    rw [← mfderiv_comp_apply y
      ((Bundle.contMDiff_proj (n := ∞) _ (Φ y)).mdifferentiableAt (by simp)) hΦy]
    exact hv₂
  have hdI : mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
      𝓘(ℝ, ι → ℝ) (torusActions p) (Φ y)
      (mfderiv I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) Φ y v) =
        (0 : ι → ℝ) := by
    rw [← mfderiv_comp_apply y
        ((contMDiff_torusActions (ι := ι) p _).mdifferentiableAt (by simp)) hΦy,
      show torusActions p ∘ Φ = a ∘ π from funext hΦa,
      mfderiv_comp_apply y ha hπ, hv₁, map_zero]
    -- The zero tangent vector of `ℝ^ι` is the zero of `ℝ^ι`.
    rfl
  refine (injective_iff_map_eq_zero _).1 ((hΦ y).isInvertible_mfderiv (by simp)).injective v ?_
  refine SmoothTwoForm.isNondegenerate_iff_separatingLeft.1
    isSymplectic_symplecticForm.isNondegenerate _ _ fun w ↦ ?_
  rw [eval₂_symplecticForm_eq_dotProduct_sub, hdθ, hdI]
  simp [dotProduct]

/-- The base point and the angles, `y ↦ (π y, θ(Φ y))`, form a local diffeomorphism
`M → B × Tⁿ`. -/
private theorem isLocalDiffeomorph_prodMk_proj_of_actionAngle
    (h : hσ.IsLagrangianFibration J π) :
    IsLocalDiffeomorph I (J.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) ∞
      fun y ↦ (π y, (Φ y).proj) := by
  have hθ : ContMDiff I (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ fun y ↦ (Φ y).proj :=
    (Bundle.contMDiff_proj _).comp hΦ.contMDiff
  intro y
  have : Nonempty M := ⟨y⟩
  obtain ⟨_, _⟩ := finiteDimensional_of_actionAngle p hΦ h.isSubmersion
  have hda := h.bijective_mfderiv_of_actionAngle p hΦ hΦa (π y) ⟨y, rfl⟩
  refine isLocalDiffeomorphAt_of_injective_mfderiv (h.contMDiff.prodMk hθ).contMDiffOn isOpen_univ
    (mem_univ y) BoundarylessManifold.isInteriorPoint (by simp)
    ((injective_iff_map_eq_zero _).2 fun v hv ↦ ?_) ?_
  · rw [mfderiv_prodMk (h.mdifferentiableAt y) ((hθ y).mdifferentiableAt (by simp))] at hv
    exact eq_zero_of_mfderiv_eq_zero_of_actionAngle p hΦ hΦa (h.mdifferentiableAt y)
      (isRegularPoint_iff.2 hda.2).mdifferentiableAt (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  · -- `M` has dimension `2 dim B`, and `dim B = |ι|` since `da` is invertible.
    have hF := (LinearEquiv.ofBijective _ hda).finrank_eq
    -- The tangent spaces of `B` and `ℝ^ι` are their model spaces.
    change Module.finrank ℝ F = Module.finrank ℝ (ι → ℝ) at hF
    have hE := h.two_mul_finrank
    rw [Module.finrank_prod]
    omega

namespace IsLagrangianFibration

variable (hL : hσ.IsLagrangianFibration J π)

include hL

/-- The angles attained over a nonempty compact fibre form a nonempty clopen subset of the
connected torus. Openness follows by slicing the open image of the local product coordinates. -/
private theorem image_proj_eq_univ_of_actionAngle (b : B) (hb : b ∈ range π)
    (hc : IsCompact (π ⁻¹' {b})) :
    (fun y ↦ (Φ y).proj) '' (π ⁻¹' {b}) = univ := by
  have hloc := isLocalDiffeomorph_prodMk_proj_of_actionAngle p hΦ hΦa hL
  have hθ := continuous_snd.comp hloc.contMDiff.continuous
  refine IsClopen.eq_univ ⟨(hc.image hθ).isClosed, ?_⟩ ?_
  · have heq : (fun y ↦ (Φ y).proj) '' (π ⁻¹' {b}) =
        Prod.mk b ⁻¹' range (fun y ↦ (π y, (Φ y).proj)) := by
      ext θ
      simp
    rw [heq]
    exact hloc.isOpenMap.isOpen_range.preimage (continuous_const.prodMk continuous_id)
  · obtain ⟨x, hx⟩ := hb
    exact ⟨_, x, hx, rfl⟩

/-- **The fibre fills the torus of its actions.** If the actions of a local diffeomorphism are
`a ∘ π`, then every point `κ(θ, a(b))` is attained over `b` whenever its fibre is nonempty and
compact. No preservation of the symplectic form is required. -/
theorem exists_apply_eq_actionAngleCover_of_actionAngle (b : B) (hb : b ∈ range π)
    (hc : IsCompact (π ⁻¹' {b})) (θ : ι → ℝ) :
    ∃ y, π y = b ∧ Φ y = actionAngleCover p (θ, a b) := by
  obtain ⟨y, hy, hθ⟩ := Set.eq_univ_iff_forall.1
    (hL.image_proj_eq_univ_of_actionAngle p hΦ hΦa b hb hc) (actionAngleCover p (θ, a b)).proj
  refine ⟨y, hy, ext_torusActions p hθ ?_⟩
  rw [hΦa, show π y = b from hy, torusActions_actionAngleCover]

variable (hsurj : Surjective π) (hc : ∀ b, IsCompact (π ⁻¹' {b}))

include hc

include hsurj in
/-- **Fibrewise injective coordinates trivialise the fibration.** Suppose that `π` is surjective
with compact fibres. If the local diffeomorphism `Φ` has actions `a ∘ π` and is injective on each
fibre, then the base point and the angles give a diffeomorphism `M ≃ B × Tⁿ` over `B`. -/
theorem exists_diffeomorph_prod_of_actionAngle (hΦi : ∀ b, InjOn Φ (π ⁻¹' {b})) :
    ∃ Ψ : M ≃ₘ⟮I, J.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))⟯ B × (ι → AddCircle p),
      ∀ y, Ψ y = (π y, (Φ y).proj) := by
  have hbij : Bijective fun y ↦ (π y, (Φ y).proj) := by
    refine ⟨fun y y' hyy' ↦ ?_, fun ⟨b, θ⟩ ↦ ?_⟩
    · obtain ⟨hπ, hθy⟩ := Prod.mk.inj hyy'
      exact hΦi (π y') hπ rfl (ext_torusActions p hθy (by rw [hΦa, hΦa, hπ]))
    · obtain ⟨y, hy, hθ⟩ := Set.eq_univ_iff_forall.1
        (hL.image_proj_eq_univ_of_actionAngle p hΦ hΦa b (hsurj b) (hc b)) θ
      exact ⟨y, Prod.ext hy hθ⟩
  have hloc := isLocalDiffeomorph_prodMk_proj_of_actionAngle p hΦ hΦa hL
  exact ⟨hloc.diffeomorphOfBijective hbij,
    fun y ↦ by rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]⟩

/-! ### Injective actions -/

/-- If the local diffeomorphism `Φ` is injective, its actions separate points in the image of `π`.
Two nonempty compact fibres with the same actions both attain the same point with zero angles. -/
theorem injOn_of_actionAngle (hΦi : Injective Φ) : InjOn a (range π) := by
  intro b hb b' hb' hbb'
  obtain ⟨y, hy, hθ⟩ :=
    hL.exists_apply_eq_actionAngleCover_of_actionAngle p hΦ hΦa b hb (hc b) 0
  obtain ⟨y', hy', hθ'⟩ :=
    hL.exists_apply_eq_actionAngleCover_of_actionAngle p hΦ hΦa b' hb' (hc b') 0
  rw [hbb'] at hθ
  rw [← hy, hΦi (hθ.trans hθ'.symm), hy']

include hsurj

/-- On a surjective Lagrangian fibration with compact fibres, an injective local diffeomorphism
with actions `a ∘ π` has injective actions on the entire base. -/
theorem injective_of_actionAngle (hΦi : Injective Φ) : Injective a :=
  fun _ _ ↦ hL.injOn_of_actionAngle p hΦ hΦa hc hΦi (hsurj _) (hsurj _)

/-- The actions of an injective local diffeomorphism embed the base as an open subset of
action space. -/
theorem isOpenEmbedding_of_actionAngle (hΦi : Injective Φ) : Topology.IsOpenEmbedding a :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hL.isSubmersion.contMDiff_of_actionAngle p hΦa hsurj hΦ.contMDiff).continuous
    (hL.injective_of_actionAngle p hΦ hΦa hsurj hc hΦi)
    (isOpenMap_of_actionAngle p hΦa hL.contMDiff.continuous hsurj hΦ.isOpenMap)

/-- **The actions identify the base with an open set of actions.** For an injective local
diffeomorphism `Φ` with actions `a ∘ π`, the set `a(B)` is open and the map `c ↦ π(Φ⁻¹(κ(0, c)))` is
smooth on `a(B)` and inverts `a`. -/
theorem isOpen_range_and_exists_contMDiffOn_apply_eq_of_actionAngle [Nonempty M]
    (hΦi : Injective Φ) :
    IsOpen (range a) ∧
      ∃ e : (ι → ℝ) → B, ContMDiffOn 𝓘(ℝ, ι → ℝ) J ∞ e (range a) ∧ ∀ b, e (a b) = b := by
  set k : (ι → ℝ) → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p) :=
    fun c ↦ actionAngleCover p ((0 : ι → ℝ), c)
  have hk : ContMDiff 𝓘(ℝ, ι → ℝ)
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ k :=
    (contMDiff_actionAngleCover p).comp (contMDiff_const.prodMk_space contMDiff_id)
  have hopen := hL.isOpenEmbedding_of_actionAngle p hΦ hΦa hsurj hc hΦi
  -- The zero angles over every action value lie in the image of `Φ`.
  refine ⟨hopen.isOpen_range, π ∘ invFunOn Φ univ ∘ k, ?_, fun b ↦ ?_⟩
  · refine hL.contMDiff.comp_contMDiffOn
      ((IsLocalDiffeomorphOn.contMDiffOn_invFunOn (hΦ.isLocalDiffeomorphOn univ) isOpen_univ
        hΦi.injOn).comp hk.contMDiffOn ?_)
    rintro _ ⟨b, rfl⟩
    obtain ⟨y, -, hy⟩ :=
      hL.exists_apply_eq_actionAngleCover_of_actionAngle p hΦ hΦa b (hsurj b) (hc b) 0
    exact ⟨y, mem_univ _, hy⟩
  · -- `Φ⁻¹(κ(0, a b))` is the point with zero angles over `b`.
    obtain ⟨y, hyb, hy⟩ :=
      hL.exists_apply_eq_actionAngleCover_of_actionAngle p hΦ hΦa b (hsurj b) (hc b) 0
    have hinv : invFunOn Φ univ (k (a b)) = y :=
      hΦi ((invFunOn_eq ⟨y, mem_univ _, hy⟩).trans hy.symm)
    simp only [Function.comp_apply, hinv, hyb]

/-! ### A Lagrangian section -/

include hΦσ in
/-- **Action–angle coordinates give a Lagrangian section.** For action–angle coordinates `Φ` with
actions `a ∘ π`, injective on every fibre of `π`, the zero angles `θ = 0` define a smooth section
`s` of `π`, `Φ(s(b)) = κ(0, a(b))`, and `s^* σ = 0` because `κ(0, ·)` pulls the canonical form back
to zero. -/
theorem exists_lagrangian_section_of_actionAngle (hΦi : ∀ b, InjOn Φ (π ⁻¹' {b})) :
    ∃ (s : B → M) (hsm : ContMDiff J I ∞ s),
      (∀ b, π (s b) = b ∧ Φ (s b) = actionAngleCover p ((0 : ι → ℝ), a b)) ∧
      SmoothForm.mpullback s hsm σ = 0 := by
  have ha := hL.isSubmersion.contMDiff_of_actionAngle p hΦa hsurj hΦ.contMDiff
  obtain ⟨Ψ, hΨ⟩ := hL.exists_diffeomorph_prod_of_actionAngle p hΦ hΦa hsurj hc hΦi
  -- The section of zero angles is `s(b) = Ψ⁻¹(b, 0)`, smooth since `Ψ` is a diffeomorphism.
  set s : B → M := fun b ↦ Ψ.symm (b, 0)
  have hsm : ContMDiff J I ∞ s := Ψ.symm.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hΨs (b : B) : π (s b) = b ∧ (Φ (s b)).proj = 0 := by
    have hb := hΨ (s b)
    rw [Diffeomorph.apply_symm_apply] at hb
    exact ⟨(congrArg Prod.fst hb).symm, (congrArg Prod.snd hb).symm⟩
  -- The covector `Φ(s(b))` has zero angles and actions `a(b)`.
  have hΦs (b : B) : Φ (s b) = actionAngleCover p ((0 : ι → ℝ), a b) := by
    refine ext_torusActions p ?_ (by rw [hΦa, (hΨs b).1, torusActions_actionAngleCover])
    rw [(hΨs b).2, proj_actionAngleCover]
    funext
    simp
  refine ⟨s, hsm, fun b ↦ ⟨(hΨs b).1, hΦs b⟩, ?_⟩
  -- `Φ ∘ s = κ(0, a(·))`, so `s^* σ` is the pullback of `ω` along the zero angles.
  rw [← hΦσ, SmoothForm.mpullback_mpullback_of_comp_eq hsm hΦ.contMDiff
    (contMDiff_const.prodMk_space ha) (contMDiff_actionAngleCover p) (funext hΦs),
    SmoothForm.mpullback_mpullback]
  exact mpullback_actionAngleCover_zero_comp_symplecticForm p ha

end IsLagrangianFibration

end Product

namespace IsLagrangianTorusFibration

/-! ### The fibre action in action–angle coordinates -/

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]
  [FiniteDimensional ℝ F] [IsManifold J ∞ B] [T2Space B] [DecidableEq ι] in
include hΦσ in
/-- The pullback of the closed canonical form is closed. -/
private theorem isClosed_of_actionAngle : σ.IsClosed :=
  hΦσ ▸ (isSymplectic_symplecticForm (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
    (M := ι → AddCircle p)).isClosed.mpullback Φ hΦ.contMDiff

section Necessity

include h hΦσ hΦa

/-- **The fibre action translates the angles.** Let `Φ` be a symplectic local diffeomorphism with
actions `a ∘ π`, and let `α` be the covector
`v ↦ c ⬝ᵥ da_b(v)` at `b`. If a point `x` of the fibre over `b` has coordinates `κ(θ, a(b))`, then
the action of `α` moves it to the point with coordinates `κ(θ + c, a(b))`. -/
theorem apply_fiberAction_of_actionAngle (b : B) (c : ι → ℝ) {α : F →L[ℝ] ℝ}
    (hα : ∀ v, α v = c ⬝ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a b v) (x : π ⁻¹' {b}) (θ : ι → ℝ)
    (hx : Φ x = actionAngleCover p (θ, a b)) :
    Φ (h.fiberAction hσc b α x) = actionAngleCover p (θ + c, a b) := by
  have ha := h.isSubmersion.contMDiff_of_actionAngle p hΦa h.surjective hΦ.contMDiff
  -- The function `g = c ⬝ᵥ a` on the base has differential `α` at `b`.
  set L : (ι → ℝ) →L[ℝ] ℝ := dotProductCLM c
  have hL (v : ι → ℝ) : L v = c ⬝ᵥ v := dotProductCLM_apply c v
  have hg : ContMDiff J 𝓘(ℝ) 2 (L ∘ a) := (L.contMDiff.comp ha).of_le (by simp)
  have hgα : mvfderiv J (L ∘ a) b = α := ContinuousLinearMap.ext fun v ↦ by
    rw [L.mvfderiv_comp_apply ((ha b).mdifferentiableAt (by simp)), hL,
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
    exact (hα v).symm
  -- On `M`, the function `g ∘ π` is the function `L ∘ I` of the actions read through `Φ`.
  have hcomp : (L ∘ a) ∘ π = (L ∘ torusActions p) ∘ Φ :=
    funext fun y ↦ by simp only [comp_apply, hΦa]
  have hX := h.isCompleteVectorField_hamiltonianVectorField_comp h.isProperMap hg
  rw [h.coe_fiberAction_eq_flowOf hσc b hg hgα x]
  rw [hcomp] at hX ⊢
  have hω := (isSymplectic_symplecticForm (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
    (M := ι → AddCircle p)).isNondegenerate
  have hLI : ContMDiff ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
      𝓘(ℝ) ∞ (L ∘ torusActions p) := L.contMDiff.comp (contMDiff_torusActions p)
  -- `Φ` relates the two Hamiltonian vector fields, so it conjugates their flows.
  rw [(hΦ.contMDiff.mdifferentiable (by simp)).apply_flowOf
    (hω.contMDiff_hamiltonianVectorField (n := 1) (by simp) (hLI.of_le (by simp)))
    (fun z ↦ hσ.mfderiv_hamiltonianVectorField_comp hω hΦ.contMDiff hΦσ
      ((hΦ.isInvertible_mfderiv (by simp) z).surjective)
      ((hLI (Φ z)).mdifferentiableAt (by simp)))
    (hX.mem_flowDomain 1 x), hx]
  -- On `T*Tⁿ` the flow of `L ∘ I` turns the angles with the constant frequencies `c`.
  have hcurve := isMIntegralCurve_actionAngleCover_add_smul p θ (a b) (h := L) L.differentiableAt
  have hfreq : (fun j ↦ fderiv ℝ L (a b) (Pi.single j 1)) = c :=
    funext fun j ↦ by rw [L.fderiv, hL, dotProduct_single_one]
  rw [hfreq] at hcurve
  have h0 := flowOf_eq_of_isMIntegralCurve
    (hω.contMDiff_hamiltonianVectorField (n := 1) (by simp) (hLI.of_le (by simp))) hcurve 1
  simp only [zero_smul, add_zero, one_smul] at h0
  exact h0

/-! ### Exact periods -/

/-- **The period lattice at a single fibre.** Let `Φ` be a symplectic local diffeomorphism with
period `p` and actions `a ∘ π`. If `Φ` is injective on the fibre over `b`, then the covectors
`p • da_j(b)` span the period lattice at `b`. -/
theorem periodLattice_eq_closure_of_actionAngle (b : B) (hΦi : InjOn Φ (π ⁻¹' {b})) :
    h.periodLattice hσc b = AddSubgroup.closure (range fun j ↦
      p • ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
        (mfderiv J 𝓘(ℝ, ι → ℝ) a b) : F →L[ℝ] ℝ)) := by
  obtain ⟨y, hy, hzero⟩ := h.exists_apply_eq_actionAngleCover_of_actionAngle p hΦ hΦa b
    (h.surjective b) (h.isCompact_preimage_singleton b) 0
  let x : π ⁻¹' {b} := ⟨y, hy⟩
  have hx : Φ x = actionAngleCover p (0, a b) := hzero
  -- A covector `v ↦ c ⬝ᵥ da_b(v)` is a period exactly when `c ∈ p ℤ^ι`.
  have hmem (c : ι → ℝ) {α : F →L[ℝ] ℝ} (hα : ∀ v, α v = c ⬝ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a b v) :
      α ∈ h.periodLattice hσc b ↔ ∃ m : ι → ℤ, c = fun i ↦ m i * p := by
    rw [h.mem_periodLattice_iff_fiberAction_eq hσc b x, Subtype.ext_iff,
      ← hΦi.eq_iff (Subtype.property _) x.property,
      h.apply_fiberAction_of_actionAngle p hσc hΦ hΦσ hΦa b c hα x 0 hx, hx, zero_add,
      eq_comm, actionAngleCover_eq_actionAngleCover_iff]
    simp
  refine le_antisymm (fun α hα ↦ ?_) ((AddSubgroup.closure_le _).2 ?_)
  · -- Every covector is `v ↦ c ⬝ᵥ da_b(v)`, since `da_b` is invertible.
    set D₀ : F →L[ℝ] ι → ℝ := mfderiv J 𝓘(ℝ, ι → ℝ) a b
    set D := LinearEquiv.ofBijective D₀.toLinearMap
      (h.bijective_mfderiv_of_actionAngle p hΦ hΦa b (h.surjective b))
    set c : ι → ℝ := fun j ↦ α (D.symm (Pi.single j 1))
    have hα' (v : F) : α v = c ⬝ᵥ D₀ v := by
      calc α v = α (D.symm (∑ j, D₀ v j • Pi.single j (1 : ℝ))) := by
            rw [← pi_eq_sum_univ' (D₀ v)]
            exact congrArg α (LinearEquiv.ofBijective_symm_apply_apply D₀.toLinearMap v).symm
        _ = ∑ j, D₀ v j * c j := by simp only [map_sum, map_smul, smul_eq_mul, c]
        _ = c ⬝ᵥ D₀ v := by simp only [dotProduct, mul_comm]
    obtain ⟨m, hm⟩ := (hmem c hα').1 hα
    refine AddSubgroup.mem_closure_range_iff_of_fintype.2 ⟨m, ContinuousLinearMap.ext fun v ↦ ?_⟩
    rw [hα' v, hm]
    simp [dotProduct, zsmul_eq_mul, mul_assoc]
  · rintro _ ⟨j, rfl⟩
    refine (hmem (Pi.single j p) fun v ↦ ?_).2 ⟨Pi.single j 1, funext fun i ↦ ?_⟩
    · exact (single_dotProduct (v := (mfderiv J 𝓘(ℝ, ι → ℝ) a b v : ι → ℝ)) p j).symm
    · by_cases hij : i = j <;> simp [hij]

end Necessity

/-! ### Duistermaat's criterion -/

section ExactForms

omit [DecidableEq ι] [Fact (0 < p)]

/-- **The exact period forms as developing forms.** If the period lattice at `b` is spanned by the
exact one-forms `p • da_j` of a smooth map `a : B → ℝ^ι`, then it is spanned by the values at `b` of
the closed one-forms `TauCeti.CotangentBundle.developingForm p a j`, which are these forms. -/
theorem periodLattice_eq_closure_developingForm (ha : ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ a) {b : B}
    (hΛ : h.periodLattice hσc b = AddSubgroup.closure (range fun j ↦
      p • ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
        (mfderiv J 𝓘(ℝ, ι → ℝ) a b) : F →L[ℝ] ℝ))) :
    h.periodLattice hσc b = AddSubgroup.closure (range fun j ↦
      (SmoothForm.degreeOneEquiv (developingForm p ⟨a, ha⟩ j) b : F →L[ℝ] ℝ)) := by
  rw [hΛ]
  congr 2
  funext j
  ext v
  -- Both covectors take the value `p * (da_b v)_j`. The left side `(p • proj j ∘L da_b) v` is
  -- matched with `p * da_b v j` by definitional unfolding in `exact`: the covector is read through
  -- the definitional identification `TangentSpace J b = F`, so rewriting it with `smul_apply` or
  -- `comp_apply` (by `rw` or `simp`) produces a motive that is not type-correct.
  exact (degreeOneEquiv_developingForm_apply p ⟨a, ha⟩ j b v).symm

/-- **Exact period forms force trivial monodromy.** If the period lattice is spanned at every point
by the exact one-forms `p • da_j` of a `C¹` map `a : B → ℝ^ι`, then its linear monodromy is
trivial: these are the differentials of the `C¹` functions `p • a_j`
(`latticeMonodromyHom_eq_one_of_periodLattice_eq_closure_mvfderiv`). -/
theorem latticeMonodromyHom_eq_one_of_periodLattice_eq_closure_smul_mfderiv
    (hL : IsCoveringMap (latticeProj (F →L[ℝ] ℝ) (E := fun b : B ↦ TangentSpace J b →L[ℝ] ℝ)
      (h.periodLattice hσc)))
    (ha : ContMDiff J 𝓘(ℝ, ι → ℝ) 1 a)
    (hΛ : ∀ b, h.periodLattice hσc b = AddSubgroup.closure (range fun j ↦
      p • ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
        (mfderiv J 𝓘(ℝ, ι → ℝ) a b) : F →L[ℝ] ℝ))) (x : B) :
    latticeMonodromyHom hL x = 1 := by
  refine h.latticeMonodromyHom_eq_one_of_periodLattice_eq_closure_mvfderiv hσc hL
    (g := fun j b ↦ p • a b j) (fun j ↦ (contMDiff_pi_module_iff.1 ha j).const_smul p)
    (fun b ↦ ?_) x
  have hab := ha.mdifferentiableAt (x := b) one_ne_zero
  rw [hΛ b]
  congr 2
  funext j
  rw [mvfderiv_const_smul (mdifferentiableAt_pi_space.1 hab j), mvfderiv_apply hab]
  -- `rfl`: `mvfderiv J a b` is `mfderiv J 𝓘(ℝ, ι → ℝ) a b` read through the definitional
  -- identifications `TangentSpace J b = F` and `TangentSpace 𝓘(ℝ, ι → ℝ) (a b) = ι → ℝ`.
  rfl

end ExactForms

section Criterion

/-- The sufficiency half of Duistermaat's criterion, with `exists_actionAngle_of_lagrangian_section`
stated for the exact frame of a local diffeomorphism `a`. -/
private theorem exists_actionAngle_of_periodLattice_eq (hσc : σ.IsClosed)
    (ha : IsLocalDiffeomorph J 𝓘(ℝ, ι → ℝ) ∞ a)
    (hΛ : ∀ b, h.periodLattice hσc b = AddSubgroup.closure (range fun j ↦
      p • ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
        (mfderiv J 𝓘(ℝ, ι → ℝ) a b) : F →L[ℝ] ℝ)))
    {s : B → M} (hsm : ContMDiff J I ∞ s) (hs : ∀ b, π (s b) = b)
    (hsσ : SmoothForm.mpullback s hsm σ = 0) :
    ∃ (Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ : IsLocalDiffeomorph I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      (∀ b, InjOn Φ (π ⁻¹' {b})) ∧ (Injective Φ ↔ Injective a) ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
              (ι → AddCircle p)) = σ ∧
        ∀ y, torusActions p (Φ y) = a (π y) := by
  have : BoundarylessManifold J B :=
    h.isSubmersion.boundarylessManifold_of_surjective (by simp) h.surjective
  -- The exact frame `α_j = p • da_j` of the developing map spans the period lattice.
  set a' : C^∞⟮J, B; 𝓘(ℝ, ι → ℝ), ι → ℝ⟯ := ⟨a, ha.contMDiff⟩
  have hα := isLocalFrameOn_developingForm (Fact.out : 0 < p).ne' (a := a') fun b ↦
    ⟨(ha.isInvertible_mfderiv (by simp) b).injective,
      (ha.isInvertible_mfderiv (by simp) b).surjective⟩
  obtain ⟨Φ, hΦ, hΦi, hΦa', hΦσ, hΦa, -⟩ := h.exists_actionAngle_of_lagrangian_section hσc hs hα
    (fun b ↦ h.periodLattice_eq_closure_developingForm p hσc ha.contMDiff (hΛ b)) p hsm hsσ
    ha.contMDiff (degreeOneEquiv_developingForm_apply p a')
  exact ⟨Φ, hΦ, hΦi, hΦa', hΦσ, hΦa⟩

/-- **Duistermaat's criterion for action–angle coordinates.** Let `σ` be closed and let
`a : B → ℝ^ι` be a local diffeomorphism. There is a symplectic local diffeomorphism
`Φ : M → T*Tⁿ` with actions `a ∘ π` which is injective on every fibre of `π` (action–angle
coordinates on `B × Tⁿ` with actions `a`, which give a diffeomorphism `M ≃ B × Tⁿ` over `B` by
`IsLagrangianFibration.exists_diffeomorph_prod_of_actionAngle`) exactly when

* the period lattice is spanned at every point by the exact forms `p • da_j`: the linear monodromy
  is trivial and the period forms are exact, with developing map `a`; and
* `π` has a smooth Lagrangian section, the vanishing of its Lagrangian class.

The developing map `a` need not be injective; with it injective this is
`exists_injective_actionAngle_iff`. -/
theorem exists_actionAngle_iff (hσc : σ.IsClosed)
    (ha : IsLocalDiffeomorph J 𝓘(ℝ, ι → ℝ) ∞ a) :
    (∃ (Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
      (hΦ : IsLocalDiffeomorph I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
      (∀ b, InjOn Φ (π ⁻¹' {b})) ∧
        SmoothForm.mpullback Φ hΦ.contMDiff
            (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
              (ι → AddCircle p)) = σ ∧
        ∀ y, torusActions p (Φ y) = a (π y)) ↔
      (∀ b, h.periodLattice hσc b = AddSubgroup.closure (range fun j ↦
        p • ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
          (mfderiv J 𝓘(ℝ, ι → ℝ) a b) : F →L[ℝ] ℝ))) ∧
      ∃ (s : B → M) (hsm : ContMDiff J I ∞ s), (∀ b, π (s b) = b) ∧
        SmoothForm.mpullback s hsm σ = 0 := by
  refine ⟨fun ⟨Φ, hΦ, hΦi, hΦσ, hΦa⟩ ↦ ?_, fun ⟨hΛ, s, hsm, hs, hsσ⟩ ↦ ?_⟩
  · obtain ⟨s, hsm, hs, hsσ⟩ :=
      h.exists_lagrangian_section_of_actionAngle p hΦ hΦσ hΦa h.surjective
        h.isCompact_preimage_singleton hΦi
    exact ⟨fun b ↦ h.periodLattice_eq_closure_of_actionAngle p hσc hΦ hΦσ hΦa b (hΦi b),
      s, hsm, fun b ↦ (hs b).1, hsσ⟩
  · obtain ⟨Φ, hΦ, hΦi, -, hΦσ, hΦa⟩ :=
      h.exists_actionAngle_of_periodLattice_eq p hσc ha hΛ hsm hs hsσ
    exact ⟨Φ, hΦ, hΦi, hΦσ, hΦa⟩

/-- **Duistermaat's criterion for global action–angle coordinates.** Let `π` be a regular
Lagrangian torus fibration over a base of dimension `|ι|`. There are global action–angle
coordinates with period `p` and actions `a ∘ π` exactly when `a` is smooth and injective, the period
lattice is spanned at every point by the exact one-forms `p • da_j`, and `π` has a smooth Lagrangian
section. A period lattice spanned by a global frame has trivial linear monodromy
(`latticeMonodromyHom_eq_one_of_periodLattice_eq_closure_mvfderiv`), and conversely trivial
monodromy over a connected base gives a closed global frame
(`exists_periodLattice_eq_closure_of_latticeMonodromyHom_eq_one`); the period condition asks that
it can be chosen exact with an injective developing map. -/
theorem exists_injective_actionAngle_iff (hι : Fintype.card ι = Module.finrank ℝ F) :
    (∃ (Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p))
        (hΦ : IsLocalDiffeomorph I
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ),
        Injective Φ ∧
          SmoothForm.mpullback Φ hΦ.contMDiff (CotangentBundle.symplecticForm
            (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) = σ ∧
          ∀ y, torusActions p (Φ y) = a (π y)) ↔
      ContMDiff J 𝓘(ℝ, ι → ℝ) ∞ a ∧ Injective a ∧
        (∀ b, h.periodLattice hσc b = AddSubgroup.closure (range fun j ↦
          p • ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp
            (mfderiv J 𝓘(ℝ, ι → ℝ) a b) : F →L[ℝ] ℝ))) ∧
        ∃ (s : B → M) (hsm : ContMDiff J I ∞ s), (∀ b, π (s b) = b) ∧
          SmoothForm.mpullback s hsm σ = 0 := by
  constructor
  · rintro ⟨Φ, hΦ, hΦi, hΦσ, hΦa⟩
    obtain ⟨s, hsm, hs, hsσ⟩ :=
      h.exists_lagrangian_section_of_actionAngle p hΦ hΦσ hΦa h.surjective
        h.isCompact_preimage_singleton fun _ ↦ hΦi.injOn
    exact ⟨h.isSubmersion.contMDiff_of_actionAngle p hΦa h.surjective hΦ.contMDiff,
      h.injective_of_actionAngle p hΦ hΦa h.surjective h.isCompact_preimage_singleton hΦi,
      fun b ↦ h.periodLattice_eq_closure_of_actionAngle p hσc hΦ hΦσ hΦa b hΦi.injOn, s, hsm,
      fun b ↦ (hs b).1, hsσ⟩
  · rintro ⟨ha, hinj, hΛ, s, hsm, hs, hsσ⟩
    have : BoundarylessManifold J B :=
      h.isSubmersion.boundarylessManifold_of_surjective (by simp) h.surjective
    -- The exact frame `α_j = p • da_j` spans the period lattice.
    let α : ι → SmoothForm J B ℝ 1 := CotangentBundle.developingForm p ⟨a, ha⟩
    have hα (j : ι) (b : B) (v : TangentSpace J b) :
        SmoothForm.degreeOneEquiv (α j) b v = p * mfderiv J 𝓘(ℝ, ι → ℝ) a b v j :=
      CotangentBundle.degreeOneEquiv_developingForm_apply p ⟨a, ha⟩ j b v
    have hαΛ (b : B) := h.periodLattice_eq_closure_developingForm p hσc ha (hΛ b)
    have hli (b : B) : LinearIndependent ℝ fun j ↦ SmoothForm.degreeOneEquiv (α j) b :=
      h.linearIndependent_of_periodLattice_le_closure hσc hι.le (hαΛ b).le
    have hframe : IsLocalFrameOn J (F →L[ℝ] ℝ) ∞
        (fun j b ↦ SmoothForm.degreeOneEquiv (α j) b) univ :=
      .of_linearIndependent_of_card_eq_finrank (by simp [hι, ContinuousLinearMap.dual_finrank_eq])
        (fun j ↦ (SmoothForm.degreeOneEquiv (α j)).contMDiff.contMDiffOn) fun b _ ↦ hli b
    obtain ⟨Φ, hΦ, -, hΦi, hΦσ, hΦa, -⟩ :=
      h.exists_actionAngle_of_lagrangian_section hσc hs hframe hαΛ p hsm hsσ ha hα
    exact ⟨Φ, hΦ, hΦi.2 hinj, hΦσ, hΦa⟩

end Criterion

/-! ### Uniqueness of global action–angle coordinates -/

section Uniqueness

open Matrix

variable {a' : B → ι → ℝ}
  {Φ' : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}
  (hΦ' : IsLocalDiffeomorph I
    ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ')
  (hΦ'σ : SmoothForm.mpullback Φ' hΦ'.contMDiff
    (CotangentBundle.symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) =
      σ)
  (hΦ'a : ∀ y, torusActions p (Φ' y) = a' (π y))

include hΦ'σ hΦ'a

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]
  [FiniteDimensional ℝ F] [T2Space B] in
/-- Along a Lagrangian section `s` of `π`, the angles `θ` of `Φ' ∘ s` and the actions `a'` satisfy
`dθ(v) ⬝ᵥ da'(w) = dθ(w) ⬝ᵥ da'(v)`, since `(Φ' ∘ s)^* ω = s^* σ = 0`. -/
private theorem mfderiv_proj_dotProduct_comm_of_lagrangian {s : B → M}
    (hsm : ContMDiff J I ∞ s) (hs : ∀ b, π (s b) = b) (hsσ : SmoothForm.mpullback s hsm σ = 0)
    (b : B) (v w : TangentSpace J b) :
    mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun b ↦ (Φ' (s b)).proj) b v ⬝ᵥ
        mfderiv J 𝓘(ℝ, ι → ℝ) a' b w =
      mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun b ↦ (Φ' (s b)).proj) b w ⬝ᵥ
        mfderiv J 𝓘(ℝ, ι → ℝ) a' b v := by
  have hΨ := ((hΦ'.contMDiff.comp hsm) b).mdifferentiableAt (n := ∞) (by simp)
  -- `(Φ' ∘ s)^* ω = s^* σ = 0`.
  have h0 : SmoothBundleForm.eval₂ (SmoothForm.mpullback s hsm σ) b v w = 0 := by
    rw [hsσ]
    simp
  simp only [← hΦ'σ, SmoothForm.mpullback_mpullback, SmoothForm.eval₂_mpullback] at h0
  rw [eval₂_symplecticForm_eq_dotProduct_sub, sub_eq_zero] at h0
  -- The angles and actions of `Φ' ∘ s` are `proj ∘ Φ' ∘ s` and `a'`.
  have hIΨ : torusActions p ∘ Φ' ∘ s = a' := funext fun b ↦ by simp [hΦ'a, hs]
  have hproj (u : TangentSpace J b) :
      mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
          (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) TotalSpace.proj (Φ' (s b))
          (mfderiv J _ (Φ' ∘ s) b u) =
        mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun b ↦ (Φ' (s b)).proj) b u :=
    (mfderiv_comp_apply b
      ((Bundle.contMDiff_proj (n := ∞) _ (Φ' (s b))).mdifferentiableAt (by simp)) hΨ u).symm
  have hI (u : TangentSpace J b) :
      mfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
          𝓘(ℝ, ι → ℝ) (torusActions p) (Φ' (s b)) (mfderiv J _ (Φ' ∘ s) b u) =
        mfderiv J 𝓘(ℝ, ι → ℝ) a' b u :=
    (mfderiv_comp_apply b ((contMDiff_torusActions p (Φ' (s b))).mdifferentiableAt (by simp)) hΨ
      u).symm.trans (congrArg (fun f ↦ mfderiv J 𝓘(ℝ, ι → ℝ) f b u) hIΨ)
  rwa [Function.comp_apply, hproj, hproj, hI, hI] at h0

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BoundarylessManifold I M]
include h hΦσ hΦa

/-- **The actions of two charts differ by `GL(ι, ℤ)` to first order.** If both symplectic local
diffeomorphisms with actions `a ∘ π` and `a' ∘ π` are injective on the fibre over `b`, then
`da'_b = N da_b` for an invertible integer matrix `N`. The covectors `p • da_j(b)` and
`p • da'_j(b)` are two bases of the same period lattice. -/
theorem exists_mfderiv_eq_mulVec_of_actionAngle (b : B) (hΦi : InjOn Φ (π ⁻¹' {b}))
    (hΦ'i : InjOn Φ' (π ⁻¹' {b})) :
    ∃ N : GL ι ℤ, ∀ v, mfderiv J 𝓘(ℝ, ι → ℝ) a' b v =
      (N : Matrix ι ι ℤ).map (↑) *ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a b v := by
  have hσc := isClosed_of_actionAngle p hΦ hΦσ
  have : Nonempty M := (h.surjective b).nonempty
  obtain ⟨_, _⟩ := finiteDimensional_of_actionAngle p hΦ h.isSubmersion
  -- The period lattice at `b` is spanned both by the `p • da_j(b)` and by the `p • da'_j(b)`;
  -- dividing by `p`, the `da_j(b)` and the `da'_j(b)` span the same subgroup of covectors.
  have hcl (D : F →L[ℝ] ι → ℝ) : AddSubgroup.closure (range fun j ↦
      p • ((ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp D : F →L[ℝ] ℝ)) =
      (AddSubgroup.closure (range fun j ↦
        (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp D)).map
        (DistribSMul.toAddMonoidHom (F →L[ℝ] ℝ) p) := by
    rw [AddMonoidHom.map_closure, ← range_comp]
    simp [Function.comp_def]
  have hL : AddSubgroup.closure (range fun j ↦
      (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp (mfderiv J 𝓘(ℝ, ι → ℝ) a b)) =
      AddSubgroup.closure (range fun j ↦
        (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).comp (mfderiv J 𝓘(ℝ, ι → ℝ) a' b)) := by
    refine AddSubgroup.map_injective (f := DistribSMul.toAddMonoidHom (F →L[ℝ] ℝ) p)
      (fun α β hαβ ↦ smul_right_injective _ (Fact.out : 0 < p).ne' (by simpa using hαβ)) ?_
    exact (hcl _).symm.trans
      (((h.periodLattice_eq_closure_of_actionAngle p hσc hΦ hΦσ hΦa b hΦi).symm.trans
        (h.periodLattice_eq_closure_of_actionAngle p hσc hΦ' hΦ'σ hΦ'a b hΦ'i)).trans (hcl _))
  exact ContinuousLinearMap.exists_generalLinearGroup_mulVec_eq_of_closure_range_proj_comp_eq
    (h.bijective_mfderiv_of_actionAngle p hΦ hΦa b (h.surjective b)).2 hL

variable (hΦi : ∀ b, InjOn Φ (π ⁻¹' {b})) (hΦ'i : ∀ b, InjOn Φ' (π ⁻¹' {b}))

include hΦi hΦ'i

/-- **Actions are unique up to integral affine changes.** If `Φ` and `Φ'` are action–angle
coordinates on `B × Tⁿ` with period `p` for the same fibration over a preconnected base, with
actions `a ∘ π` and `a' ∘ π`, then `a' = P a + b₀` for some `P ∈ GL(ι, ℤ)` and `b₀ : ι → ℝ`, and
hence `da' = P da` at every point. -/
theorem exists_eq_mulVec_add_of_actionAngle [PreconnectedSpace B] :
    ∃ (P : GL ι ℤ) (b₀ : ι → ℝ), (∀ b, a' b = (P : Matrix ι ι ℤ).map (↑) *ᵥ a b + b₀) ∧
      ∀ b v, mfderiv J 𝓘(ℝ, ι → ℝ) a' b v =
        (P : Matrix ι ι ℤ).map (↑) *ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a b v := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₁⟩⟩
  · exact ⟨1, 0, isEmptyElim, isEmptyElim⟩
  have ha := h.isSubmersion.contMDiff_of_actionAngle p hΦa h.surjective hΦ.contMDiff
  have ha' := h.isSubmersion.contMDiff_of_actionAngle p hΦ'a h.surjective hΦ'.contMDiff
  have hda (b : B) := h.bijective_mfderiv_of_actionAngle p hΦ hΦa b (h.surjective b)
  have : FiniteDimensional ℝ F :=
    (LinearEquiv.ofBijective _ (hda b₁)).symm.finiteDimensional
  have : BoundarylessManifold J B :=
    h.isSubmersion.boundarylessManifold_of_surjective (by simp) h.surjective
  choose N hN using fun b ↦
    h.exists_mfderiv_eq_mulVec_of_actionAngle p hΦ hΦσ hΦa hΦ' hΦ'σ hΦ'a b (hΦi b) (hΦ'i b)
  obtain ⟨A, b₀, hA⟩ := exists_eq_mulVec_add_of_forall_exists_mfderiv_eq
    (ha.of_le (by simp)) hda (ha'.of_le (by simp)) fun b ↦ ⟨N b, hN b⟩
  -- Differentiating the affine relation identifies `A` with the invertible matrix at `b₁`.
  have hd (b : B) (v : TangentSpace J b) :
      mfderiv J 𝓘(ℝ, ι → ℝ) a' b v = A.map (↑) *ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a b v := by
    let L := (A.map (Int.cast : ℤ → ℝ)).mulVecCLM
    have heq : a' = fun x ↦ (L ∘ a) x + b₀ := funext fun x ↦ by
      simp only [Function.comp_apply, L, mulVecCLM_apply, hA]
    simp only [mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply]
    rw [heq, mvfderiv_add_const, L.mvfderiv_comp_apply (ha.mdifferentiableAt (by simp)),
      mulVecCLM_apply]
  have hAN : A = N b₁ := by
    refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (Matrix.ext_iff_mulVec.2 fun w ↦ ?_)
    obtain ⟨v, rfl⟩ := (hda b₁).2 w
    exact (hd b₁ v).symm.trans (hN b₁ v)
  subst A
  exact ⟨N b₁, b₀, hA, hd⟩

/-- **Uniqueness of action–angle coordinates on `B × Tⁿ`.** Let `Φ` and `Φ'` be action–angle
coordinates injective on the fibres of the same fibration over a preconnected base, with
period `p` and actions `a ∘ π` and `a' ∘ π`. Then they differ by an integral affine change of the
actions, the corresponding change of the angles and an angle gauge. There are `P ∈ GL(ι, ℤ)`,
`b₀ : ι → ℝ` and angles `g : B → ι → ℝ`, smooth modulo `p ℤ^ι`, such that `a' = P a + b₀` and,
at every point with coordinates `Φ x = κ(θ, a(π x))`,

`Φ' x = κ(θ P⁻¹ + g(π x), P a(π x) + b₀)`,

that is, `(θ, I) ↦ (P⁻ᵀ θ + g, P I + b₀)` in action–angle coordinates: the integral affine change
`TauCeti.CotangentBundle.integralAffineDiffeomorph P⁻ᵀ b₀` followed by a translation of the angles
by `g`. The gauge `g(b)` is the angle in `Φ'` of the point with zero angles in `Φ` over `b`, and it
is closed in the actions: `dg(v) ⬝ᵥ da'(w) = dg(w) ⬝ᵥ da'(v)`, that is, `∑ i, dg_i ∧ da'_i = 0`. -/
theorem exists_eq_mulVec_add_and_apply_eq_actionAngleCover_of_actionAngle [PreconnectedSpace B] :
    ∃ (P : GL ι ℤ) (b₀ : ι → ℝ) (g : B → ι → ℝ),
      (∀ b, a' b = (P : Matrix ι ι ℤ).map (↑) *ᵥ a b + b₀) ∧
      ContMDiff J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ∞ (fun b i ↦ (g b i : AddCircle p)) ∧
      (∀ b v w,
        mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun b i ↦ (g b i : AddCircle p)) b v ⬝ᵥ
            mfderiv J 𝓘(ℝ, ι → ℝ) a' b w =
          mfderiv J (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (fun b i ↦ (g b i : AddCircle p)) b w ⬝ᵥ
            mfderiv J 𝓘(ℝ, ι → ℝ) a' b v) ∧
      ∀ x θ, Φ x = actionAngleCover p (θ, a (π x)) →
        Φ' x = actionAngleCover p
          (θ ᵥ* ((P⁻¹ : GL ι ℤ) : Matrix ι ι ℤ).map (↑) + g (π x), a' (π x)) := by
  have hσc := isClosed_of_actionAngle p hΦ hΦσ
  obtain ⟨P, b₀, hP, hdP⟩ :=
    h.exists_eq_mulVec_add_of_actionAngle p hΦ hΦσ hΦa hΦ' hΦ'σ hΦ'a hΦi hΦ'i
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₁⟩⟩
  · exact ⟨P, b₀, 0, hP, fun b ↦ isEmptyElim b, isEmptyElim, fun x ↦ isEmptyElim (π x)⟩
  have : Nonempty M := (h.surjective b₁).nonempty
  obtain ⟨_, _⟩ := finiteDimensional_of_actionAngle p hΦ h.isSubmersion
  -- The points `s b` with zero angles in `Φ`, and their angles `g b` in `Φ'`.
  obtain ⟨s, hsm, hs, hsσ⟩ :=
    h.exists_lagrangian_section_of_actionAngle p hΦ hΦσ hΦa h.surjective
      h.isCompact_preimage_singleton hΦi
  have hg (b : B) : ∃ θ : ι → ℝ, Φ' (s b) = actionAngleCover p (θ, a' b) := by
    obtain ⟨⟨θ, A⟩, hθ⟩ := surjective_actionAngleCover p (Φ' (s b))
    have hA : A = a' b := by
      rw [← (hs b).1, ← hΦ'a, ← hθ, torusActions_actionAngleCover]
    exact ⟨θ, hθ ▸ hA ▸ rfl⟩
  choose g hg using hg
  -- `[g b]` is the base point of `Φ'(s b)`.
  have hgs : (fun b i ↦ (g b i : AddCircle p)) = fun b ↦ (Φ' (s b)).proj :=
    funext fun b ↦ by rw [hg b, proj_actionAngleCover]
  refine ⟨P, b₀, g, hP, hgs ▸ (Bundle.contMDiff_proj _).comp (hΦ'.contMDiff.comp hsm),
    hgs ▸ mfderiv_proj_dotProduct_comm_of_lagrangian p hΦ' hΦ'σ hΦ'a hsm (fun b ↦ (hs b).1) hsσ,
    fun x θ hx ↦ ?_⟩
  -- The covector `α = θ ⬝ᵥ da` is `θ P⁻¹ ⬝ᵥ da'`, and moves `s b` to `x`.
  set b := π x
  set Q : Matrix ι ι ℝ := ((P⁻¹ : GL ι ℤ) : Matrix ι ι ℤ).map (↑)
  have hQP : Q * (P : Matrix ι ι ℤ).map (↑) = 1 :=
    congrArg Units.val (Matrix.GeneralLinearGroup.map_inv_mul_map (Int.castRingHom ℝ) P)
  set α : F →L[ℝ] ℝ := (dotProductCLM θ).comp (mfderiv J 𝓘(ℝ, ι → ℝ) a b)
  have hα (v : F) : α v = θ ⬝ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a b v := dotProductCLM_apply _ _
  have hα' (v : F) : α v = (θ ᵥ* Q) ⬝ᵥ mfderiv J 𝓘(ℝ, ι → ℝ) a' b v := by
    rw [hα, hdP b v]
    refine Eq.symm ((dotProduct_mulVec _ _ _).trans ?_)
    rw [vecMul_vecMul, hQP, vecMul_one]
  let x₀ : π ⁻¹' {b} := ⟨s b, (hs b).1⟩
  have h₁ := h.apply_fiberAction_of_actionAngle p hσc hΦ hΦσ hΦa b θ hα x₀ 0 (hs b).2
  have hx₀ : (h.fiberAction hσc b α x₀ : M) = x :=
    hΦi b (h.fiberAction hσc b α x₀).property rfl (h₁.trans (by rw [zero_add, hx]))
  have h₂ := h.apply_fiberAction_of_actionAngle p hσc hΦ' hΦ'σ hΦ'a b (θ ᵥ* Q) hα' x₀ (g b)
    (hg b)
  rw [hx₀, add_comm] at h₂
  exact h₂

end Uniqueness

end IsLagrangianTorusFibration

end TauCeti.SmoothTwoForm.IsNondegenerate
