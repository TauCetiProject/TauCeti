/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FlatLine
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping

/-!
# The zero section of a flat line over a torus

Let `ψ` be a unitary character of a lattice `L ⊆ ℂ`. The flat line of holonomy `ψ` over the torus
`ℂ / L` (`TauCeti.FlatLine ψ`) has the zero section `[z] ↦ [(z, 0)]`
(`TauCeti.FlatLine.zeroSection`). It is a holomorphic embedding of the torus, with left inverse the
projection.

When `L` is a full lattice and `ψ` has infinite order, every nonconstant holomorphic map from a
compact connected Riemann surface to the flat line has its image in the zero section
(`TauCeti.FlatLine.exists_eq_mk_zero_of_mdifferentiable`). Its projection to the torus is then a
nonconstant holomorphic map, hence surjective, so the image is the whole zero section
(`TauCeti.FlatLine.range_eq_range_zeroSection_of_mdifferentiable`): the zero section is the only
compact irreducible holomorphic curve in the flat line.

## Main definitions

* `TauCeti.FlatLine.zeroSection ψ`: the zero section `ℂ / L → FlatLine ψ`.

## Main results

* `TauCeti.FlatLine.mem_range_zeroSection_iff`, `TauCeti.FlatLine.mk_mem_range_zeroSection_iff`:
  the points of the zero section, the classes of the pairs `(z, 0)`.
* `TauCeti.FlatLine.contMDiff_zeroSection`, `TauCeti.FlatLine.isEmbedding_zeroSection`: it is a
  holomorphic map and a topological embedding.
* `TauCeti.FlatLine.mfderiv_zeroSection_mk`: the real differential of the zero section.
* `TauCeti.FlatLine.range_eq_range_zeroSection_of_mdifferentiable`: the image of every nonconstant
  compact holomorphic curve in a flat line of infinite order is the zero section.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (square-zero tori and the flat model of their normal bundles).
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti.FlatLine

variable {L : Submodule ℤ ℂ} (ψ : AddChar L Circle)

/-- The **zero section** `[z] ↦ [(z, 0)]` of the flat line of holonomy `ψ` over `ℂ / L`. -/
def zeroSection : AddAction.orbitRel.Quotient L ℂ → FlatLine ψ :=
  Quotient.lift (fun z ↦ Quotient.mk _ (z, 0)) fun z z' h ↦ by
    have hz := L.orbitRelQuotient_mk_eq_mk_iff.1 (Quotient.sound h)
    exact mk_eq_mk_iff.2 ⟨⟨z - z', hz⟩, by simp, by simp⟩

/-- The value of the zero section at the class of `z`. -/
@[simp]
theorem zeroSection_mk (z : ℂ) :
    zeroSection ψ (Quotient.mk (AddAction.orbitRel L ℂ) z) = Quotient.mk _ (z, 0) :=
  (rfl)

/-- The zero section is a section of the projection to the torus. -/
@[simp]
theorem proj_zeroSection (q : AddAction.orbitRel.Quotient L ℂ) : proj (zeroSection ψ q) = q := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
  simp

/-- The zero section is injective. -/
theorem zeroSection_injective : Injective (zeroSection ψ) :=
  LeftInverse.injective (proj_zeroSection ψ)

/-- A point of the flat line lies on the zero section exactly when it is the value of the zero
section at its projection. -/
theorem mem_range_zeroSection_iff {x : FlatLine ψ} :
    x ∈ range (zeroSection ψ) ↔ zeroSection ψ (proj x) = x := by
  refine ⟨?_, fun h ↦ ⟨_, h⟩⟩
  rintro ⟨q, rfl⟩
  rw [proj_zeroSection]

/-- The class of `(z, v)` lies on the zero section exactly when `v = 0`. This is not a `simp`
lemma: `simp` first unfolds membership in a range by `Set.mem_range`. -/
theorem mk_mem_range_zeroSection_iff (z v : ℂ) :
    (Quotient.mk _ (z, v) : FlatLine ψ) ∈ range (zeroSection ψ) ↔ v = 0 := by
  refine ⟨?_, fun h ↦ ⟨Quotient.mk _ z, by rw [h, zeroSection_mk]⟩⟩
  rintro ⟨q, hq⟩
  obtain ⟨z', rfl⟩ := Quotient.mk_surjective q
  rw [zeroSection_mk] at hq
  obtain ⟨γ, -, h⟩ := mk_eq_mk_iff.1 hq.symm
  simpa using h

variable [DiscreteTopology L]

/-- The zero section is holomorphic. -/
theorem contMDiff_zeroSection (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) n (zeroSection ψ) := by
  refine ((isLocalDiffeomorph_addQuotientMk (G := L) (M := ℂ)
    (I := 𝓘(ℂ)) (n := ⊤)).contMDiff_comp_iff Quotient.mk_surjective le_top).1 ?_
  exact ((isLocalDiffeomorph_addQuotientMk (G := FlatLineLattice ψ) (M := ℂ × ℂ)
    (I := 𝓘(ℂ, ℂ × ℂ)) (n := ⊤)).contMDiff.of_le le_top).comp
      (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const))

/-- The zero section is real smooth. -/
theorem contMDiff_real_zeroSection (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) n (zeroSection ψ) := by
  simpa using (contMDiff_zeroSection ψ n).restrictScalars ℝ

/-- The quotient map `ℂ × ℂ → FlatLine ψ` has its manifold derivative at every point. -/
theorem hasMFDerivAt_mk (p : ℂ × ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
      (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) p
      (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) p) :=
  ((isLocalDiffeomorph_addQuotientMk (G := FlatLineLattice ψ) (M := ℂ × ℂ)
    (I := 𝓘(ℝ, ℂ × ℂ)) (n := ∞)).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt

/-- The differential of the zero section at `[z]` sends `u` to the image of `(u, 0)`. -/
theorem mfderiv_zeroSection_mk (z : ℂ) (u : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (zeroSection ψ) (Quotient.mk (AddAction.orbitRel L ℂ) z) u =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ)
        (Quotient.mk (AddAction.orbitRel (FlatLineLattice ψ) (ℂ × ℂ))) (z, 0) (u, 0) := by
  have h₁ := ((contMDiff_real_zeroSection ψ ∞).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (L.hasMFDerivAt_orbitRelQuotient_mk z)
  have h₂ := (hasMFDerivAt_mk ψ (z, 0)).comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z)).hasMFDerivAt
  have h := hasMFDerivAt_unique h₁
    (h₂.congr_of_eventuallyEq (.of_forall fun z ↦ zeroSection_mk ψ z))
  -- The tangent spaces of `ℂ`, `ℂ / L` and the flat line are definitionally the model spaces `ℂ`
  -- and `ℂ × ℂ`, so `h` equates two maps `ℂ →L[ℝ] ℂ × ℂ`. At `u`, the composite differentials
  -- reduce definitionally to the two sides of the goal: the differential of `ℂ → ℂ / L` is the
  -- identity, and that of `z ↦ (z, 0)` is `u ↦ (u, 0)`. A rewrite with `h` would have to see
  -- through these composites, so `h` is evaluated at `u` instead.
  exact congrArg (fun A : ℂ →L[ℝ] ℂ × ℂ ↦ A u) h

/-- The zero section is a topological embedding of the torus. -/
theorem isEmbedding_zeroSection : IsEmbedding (zeroSection ψ) :=
  .of_leftInverse (proj_zeroSection ψ) (contMDiff_proj 0).continuous
    (contMDiff_zeroSection ψ 0).continuous

variable {ψ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [ConnectedSpace X] [T2Space X] {u : X → FlatLine ψ}

/-- **The compact holomorphic curves in a flat line of infinite order are the zero section.** If
no positive power of `ψ` is trivial, the image of a nonconstant holomorphic map from a compact
connected Riemann surface to the flat line of `ψ` is the whole zero section. -/
theorem range_eq_range_zeroSection_of_mdifferentiable [IsZLattice ℝ L]
    (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) u) (hne : ∃ x x', u x ≠ u x') (hψ : ¬IsOfFinOrder ψ) :
    range u = range (zeroSection ψ) := by
  have hzero (x : X) : u x = zeroSection ψ (proj (u x)) := by
    obtain ⟨z, hz⟩ := exists_eq_mk_zero_of_mdifferentiable hu hne hψ x
    rw [hz, proj_mk, zeroSection_mk]
  refine Subset.antisymm (range_subset_iff.2 fun x ↦ ⟨_, (hzero x).symm⟩) ?_
  -- The projection to the torus is constant near no point, so it is surjective.
  have hsurj : Surjective fun x ↦ proj (u x) :=
    RiemannSurface.surjective_of_forall_not_eventuallyConst (mdifferentiable_proj_comp hu)
      (not_eventuallyConst_proj_comp hu hne)
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, rfl⟩ := hsurj q
  exact ⟨x, hzero x⟩

end TauCeti.FlatLine
