/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.GenusOne
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Curve
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.LatticeQuotient
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Model

/-!
# Compact curves near a nondegenerate square-zero torus lie on the torus

Let `C = ℂ / L` be an embedded square-zero pseudoholomorphic torus, with normal line the flat line
`N = TauCeti.FlatLine ψ` of a unitary character `ψ : L → S¹` and the almost complex structure
`J_N` of its normal model (`TauCeti.FlatLine.smoothNormalModelStructure`), built from the
coefficients `ν`, `μ` of the normal Cauchy–Riemann operator `D v = ∂bar v + ν v + μ conj v`. In
Taubes's analysis of a torus that a limit of Seiberg–Witten solutions covers with multiplicity, the
limit is a `J_N`-holomorphic cycle in `N`, and each component is the image of a compact connected
Riemann surface `X`, its normalization, under a `J_N`-curve `f : X → N`. This file shows that when
`D` is nondegenerate on every finite cover of `C`, every nonconstant such component whose
normalization has genus at most one lies on the zero section, that is on `C` itself.

* **Nonvertical components.** If the projection `p = proj ∘ f` to the torus is not constant, it is
  holomorphic, since `proj` is pseudoholomorphic from `J_N`, and so a finite holomorphic map from
  `X` onto `C` (`TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable`). The torus has
  Euler characteristic zero (`Submodule.eulerChar_orbitRelQuotient`), so Riemann–Hurwitz gives
  `genus X ≥ 1`, with equality exactly when `p` is a covering map
  (`TauCeti.RiemannSurface.FiniteHolomorphicMap.isCoveringMap_iff_genus_eq_one`). For
  `genus X ≤ 1`, `p` is therefore an unbranched cover with finite fibres, and the component lies on
  the zero section by the finite-cover gap (`TauCeti.FlatLine.exists_eq_mk_zero_of_isCoveringMap`,
  `TauCeti.FlatLine.exists_eq_mk_zero_of_genus_le_one_of_proj_ne`).
* **Vertical components.** If `p` is constant, the component lies in one fibre `ℂ` of `N`, and its
  fibre coordinate is constant by the maximum principle
  (`TauCeti.FlatLine.apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure_of_proj_eq`), so
  a nonconstant component is never vertical
  (`TauCeti.FlatLine.exists_eq_mk_zero_of_genus_le_one`).
* **Adjunction.** For a component whose class is a multiple `n A` of a class `A` with square zero
  and zero pairing with the canonical class `κ`, the adjunction formula
  `2 genus X - 2 + 2 δ = (n A) · (n A) + κ · (n A)` with singularity number `δ ≥ 0` gives
  `genus X ≤ 1` (`TauCeti.FlatLine.exists_eq_mk_zero_of_adjunction`). As in
  `TauCeti.RiemannSurface.FiniteHolomorphicMap.`
  `isCoveringMap_and_genus_eq_one_and_singularity_eq_zero`, the intersection form `B` and the
  canonical class `κ` are an arbitrary integral bilinear form and linear functional on an abelian
  group, and the adjunction formula is a hypothesis.

## Main results

* `TauCeti.FlatLine.exists_eq_mk_zero_of_genus_le_one_of_proj_ne`: a `C¹` `J_N`-curve from a
  compact connected Riemann surface of genus at most one, with nonconstant projection to the torus,
  lies on the zero section.
* `TauCeti.FlatLine.exists_eq_mk_zero_of_genus_le_one`: the same for a nonconstant smooth
  `J_N`-curve, vertical or not.
* `TauCeti.FlatLine.exists_eq_mk_zero_of_adjunction`: the same for a nonconstant smooth
  `J_N`-curve whose class is a multiple of a square-zero class orthogonal to the canonical class
  and which satisfies the adjunction formula.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (the nondegeneracy of the normal operators of the covers of a torus).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 2.6 (the adjunction formula).
-/

public section

noncomputable section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

namespace FlatLine

open SmoothAlmostComplexStructure RiemannSurface

variable {L : Submodule ℤ ℂ} {ψ : AddChar L Circle} {ν μ : ℂ → ℂ} [DiscreteTopology L]
  [IsZLattice ℝ L]
  (hν : ContDiff ℝ ∞ ν) (hμ : ContDiff ℝ ∞ μ) (hνL : ∀ (γ : L) z, ν (z + γ) = ν z)
  (hμL : ∀ (γ : L) z, μ (z + γ) = (ψ γ : ℂ) ^ 2 * μ z)
  {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ∞ X] [CompactSpace X]
  [T2Space X] [ConnectedSpace X] [FiniteCWType X]

/-- **Nonvertical compact curves of genus at most one lie on the torus.** Let `X` be a compact
connected Riemann surface of genus at most one and `f : X → N` a `C¹` map, pseudoholomorphic from
the complex structure of `X` to the normal model structure of the flat line, whose projection to
the torus `ℂ / L` is not constant. Suppose that the normal operator is nondegenerate on every
finite cover `ℂ / Λ` of the torus: for every subgroup `Λ ≤ L` of finite index, every `C¹` solution
`v` of `∂bar v + ν v + μ conj v = 0` with `v (z + γ) = ψ γ v z` for `γ ∈ Λ` vanishes. Then every
point of `f` lies on the zero section `{[(z, 0)]}`. -/
theorem exists_eq_mk_zero_of_genus_le_one_of_proj_ne {f : X → FlatLine ψ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) 1 f)
    (hhol : IsPseudoholomorphic (ofComplexManifold ℂ X) (smoothNormalModelStructure hν hμ hνL hμL)
      f)
    (hproj : ∃ x x', proj (f x) ≠ proj (f x')) (hX : genus X ≤ 1)
    (hgap : ∀ (Λ : AddSubgroup ℂ) (hΛ : Λ ≤ L.toAddSubgroup), Λ.relIndex L.toAddSubgroup ≠ 0 →
      ∀ v ∈ contDiffCauchyRiemannKernel ν μ,
        (∀ γ (hγ : γ ∈ Λ), ∀ z, v (z + γ) = ψ ⟨γ, hΛ hγ⟩ * v z) → v = 0)
    (x : X) :
    ∃ z : ℂ, f x = Quotient.mk _ (z, 0) := by
  -- The projection is a finite holomorphic map onto the torus.
  have hp : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (proj ∘ f) := isPseudoholomorphic_ofComplexManifold_iff.1
    ((isPseudoholomorphic_proj_smoothNormalModelStructure hν hμ hνL hμL).comp hhol)
  set p := FiniteHolomorphicMap.ofMDifferentiable hp hproj
  -- Riemann–Hurwitz over the torus, of Euler characteristic zero: `p` is a covering map.
  have hY := L.eulerChar_orbitRelQuotient
  have hcov : IsCoveringMap p :=
    (p.isCoveringMap_iff_genus_eq_one hY).2 (le_antisymm hX (p.one_le_genus hY))
  have hfin := p.finite_fiber (p x)
  rw [FiniteHolomorphicMap.coe_ofMDifferentiable] at hcov hfin
  exact exists_eq_mk_zero_of_isCoveringMap hν hμ hνL hμL hf hhol hcov hfin hgap x

/-- **Nonconstant compact curves of genus at most one lie on the torus.** Let `X` be a compact
connected Riemann surface of genus at most one and `f : X → N` a nonconstant smooth map,
pseudoholomorphic from the complex structure of `X` to the normal model structure of the flat line.
If the normal operator is nondegenerate on every finite cover `ℂ / Λ` of the torus, as in
`TauCeti.FlatLine.exists_eq_mk_zero_of_genus_le_one_of_proj_ne`, then every point of `f` lies on
the zero section `{[(z, 0)]}`. No such curve lies in a single fibre of `N`. -/
theorem exists_eq_mk_zero_of_genus_le_one {f : X → FlatLine ψ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ f)
    (hhol : IsPseudoholomorphic (ofComplexManifold ℂ X) (smoothNormalModelStructure hν hμ hνL hμL)
      f)
    (hne : ∃ x x', f x ≠ f x') (hX : genus X ≤ 1)
    (hgap : ∀ (Λ : AddSubgroup ℂ) (hΛ : Λ ≤ L.toAddSubgroup), Λ.relIndex L.toAddSubgroup ≠ 0 →
      ∀ v ∈ contDiffCauchyRiemannKernel ν μ,
        (∀ γ (hγ : γ ∈ Λ), ∀ z, v (z + γ) = ψ ⟨γ, hΛ hγ⟩ * v z) → v = 0)
    (x : X) :
    ∃ z : ℂ, f x = Quotient.mk _ (z, 0) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, ℂ) ∞ X)
  refine exists_eq_mk_zero_of_genus_le_one_of_proj_ne hν hμ hνL hμL (hf.of_le (by simp)) hhol ?_
    hX hgap x
  -- A curve with constant projection lies in one fibre, where it is constant.
  by_contra! hproj
  obtain ⟨x₁, x₂, h⟩ := hne
  exact h (apply_eq_of_isPseudoholomorphicAt_smoothNormalModelStructure_of_proj_eq hν hμ hνL hμL
    (o := (complexManifoldOrientation ℂ X).reindex
      (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
    hf (orientation_eq_orientationAt_of_apply_one_eq_ofComplexManifold _)
    hhol.isPseudoholomorphicAt hproj x₁ x₂)

/-- **Compact curves near a square-zero torus satisfying the adjunction formula lie on the
torus.** Let `A` be a class with `B A A = 0` and `κ A = 0`, for an integral bilinear form `B` and a
linear functional `κ`, and let `f : X → N` be a nonconstant smooth `J_N`-curve from a compact
connected Riemann surface whose class `n • A` satisfies the adjunction formula
`2 genus X - 2 + 2 δ = B (n • A) (n • A) + κ (n • A)` for some singularity number `δ`. If the normal
operator is nondegenerate on every finite cover `ℂ / Λ` of the torus, as in
`TauCeti.FlatLine.exists_eq_mk_zero_of_genus_le_one_of_proj_ne`, then every point of `f` lies on
the zero section `{[(z, 0)]}`. -/
theorem exists_eq_mk_zero_of_adjunction {H : Type*} [AddCommGroup H]
    {B : LinearMap.BilinForm ℤ H} {κ : H →ₗ[ℤ] ℤ} {A : H} (hA : B A A = 0) (hκA : κ A = 0)
    {f : X → FlatLine ψ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ f)
    (hhol : IsPseudoholomorphic (ofComplexManifold ℂ X) (smoothNormalModelStructure hν hμ hνL hμL)
      f)
    (hne : ∃ x x', f x ≠ f x') {n δ : ℕ}
    (hadj : 2 * (genus X : ℤ) - 2 + 2 * δ = B (n • A) (n • A) + κ (n • A))
    (hgap : ∀ (Λ : AddSubgroup ℂ) (hΛ : Λ ≤ L.toAddSubgroup), Λ.relIndex L.toAddSubgroup ≠ 0 →
      ∀ v ∈ contDiffCauchyRiemannKernel ν μ,
        (∀ γ (hγ : γ ∈ Λ), ∀ z, v (z + γ) = ψ ⟨γ, hΛ hγ⟩ * v z) → v = 0)
    (x : X) :
    ∃ z : ℂ, f x = Quotient.mk _ (z, 0) := by
  simp only [map_nsmul, LinearMap.smul_apply, hA, hκA, smul_zero, add_zero] at hadj
  exact exists_eq_mk_zero_of_genus_le_one hν hμ hνL hμL hf hhol hne (by omega) hgap x

end FlatLine

end TauCeti
