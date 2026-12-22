/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.DehnFilling.Diagram
public import TauCeti.LowDimTopology.Heegaard.LensSpace.StraightDiagram

/-!
# The curve homology of the lens space diagram is the first homology of the lens space

Fix `p ≥ 1`, a unit `q` of `ℤ/p` and an integer `m` lifting it. The incidence data
`TauCeti.HeegaardRegionSystem.lensSpace p q r` records the genus-one diagram on the torus
`T² = ℝ² / ℤ²` with straight circles `α` of direction `(1, 0)` and `β` of direction `(m, p)`, and
its group `CurveHomology` of `1`-cycles of `α ∪ β` modulo boundaries of domains is
`H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨(1, 0), (m, p)⟩`
(`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologyStraightEquiv`). This file identifies it with
the first singular homology of the lens space the diagram presents.

For `s p + t m = 1` and `ℓ₁ = -m ℓ₀` modulo `p`, the lens space `L(p; ℓ₀, ℓ₁)` is the filling of
the exterior of the unknot whose gluing carries the meridian of the filling solid torus to the
`(p, m)` curve (`TauCeti.unknotLensSpaceDehnFilling`). The diagram drawn on its Heegaard torus by
`TauCeti.DehnFilling.unknotDiagramTorusMap` has `α` bounding the meridian disc of the exterior and
`β` the meridian of the filling solid torus, and the drawing induces
`ℤ² / ⟨(1, 0), (m, p)⟩ ≃ H₁(L(p; ℓ₀, ℓ₁); ℤ)` (`TauCeti.DehnFilling.unknotDiagramQuotientEquiv`).
Composing,

  `CurveHomology ≃ H₁(L(p; ℓ₀, ℓ₁); ℤ)`

(`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv`), which sends the class
of a cycle of `α ∪ β` to the class in the lens space of the loop it draws on the Heegaard torus
(`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv_mk`). This is the
identification of the native `CurveHomology` with `H₁(Y)`, through the Mayer–Vietoris quotient
`H₁(Σ) / ⟨[α], [β]⟩`, for the genus-one diagrams of lens spaces.

Under it the class `ε(x, y)` of two generators, built from paths along the arcs of `α` from `x`
to `y` and back along the arcs of `β`, is the class in `H₁(L(p; ℓ₀, ℓ₁))` of the loop drawn by the
straight diagram (`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv_epsilon`).
Read in `H₁(L(p; ℓ₀, ℓ₁); ℤ) ≅ ℤ/p` (`TauCeti.DehnFilling.unknotFirstHomologyEquivZMod`), it is
`-q⁻¹ (b - a)` for the generators at the points `a` and `b` of `ℤ/p`
(`HeegaardRegionSystem.unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv_epsilon`).
So distinct generators have distinct classes `ε` in the first homology of the lens space, and
every class of `H₁(L(p; ℓ₀, ℓ₁))` is `ε(x, y)` for exactly one `y`.

## Main definitions

* `TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv`: the isomorphism
  `CurveHomology ≃ H₁(L(p; ℓ₀, ℓ₁); ℤ)`.

## Main results

* `TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv_mk`: a cycle of `α ∪ β`
  goes to the class of the loop it draws.
* `TauCeti.HeegaardRegionSystem.unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv`:
  read in `ℤ/p`, the isomorphism is `-q⁻¹` times the identification
  `TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologyEquiv` of the region system.
* `TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologySingularEquiv_epsilon`,
  `HeegaardRegionSystem.unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv_epsilon`:
  the classes `ε(x, y)` in the first homology of the lens space.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. **159** (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.1 (the first homology of the
  manifold presented by a Heegaard diagram), §2.4 (Definition 2.11 of `ε(x, y)`) and §3.1 (the
  genus-one diagrams of lens spaces).
-/

public section

noncomputable section

open ContinuousMap (singularHomologyMap)

namespace TauCeti

namespace HeegaardRegionSystem

variable {p : ℕ} [NeZero p] {q : (ZMod p)ˣ} {r : ZMod p} {m : ℤ} {ℓ : Fin 2 → (ZMod p)ˣ}
  {s t : ℤ} (hm : (m : ZMod p) = q) (hst : s * p + t * m = 1) (hℓ : (ℓ 1 : ZMod p) = -m * ℓ 0)

variable (r) in
/-- **The curve homology of the lens space diagram is the first homology of the lens space.** For
an integer `m` lifting the unit `q` of `ℤ/p`, with `s p + t m = 1` and `ℓ₁ = -m ℓ₀` modulo `p`,
the group `CurveHomology` of the region system `lensSpace p q r` is isomorphic to the first
singular homology of the lens space `L(p; ℓ₀, ℓ₁)`: identify it with
`H₁(T²) / ⟨[α], [β]⟩ = ℤ² / ⟨(1, 0), (m, p)⟩` on the torus where the diagram is drawn
(`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologyStraightEquiv`), and draw that torus on the
Heegaard torus of `L(p; ℓ₀, ℓ₁)`, presented as the `p / m`-surgery on the unknot
(`TauCeti.DehnFilling.unknotDiagramQuotientEquiv`). -/
def lensSpaceCurveHomologySingularEquiv :
    (lensSpace p q r).CurveHomology ≃+
      ((singularChains ℤ).obj (TopCat.of (LensSpace p ℓ))).homology 1 :=
  (lensSpaceCurveHomologyStraightEquiv r hm).trans
    ((unknotLensSpaceDehnFilling p ℓ hst hℓ).unknotDiagramQuotientEquiv
      (E := EuclideanSpace ℝ (Fin 3)) (unknotLensSpaceDehnFilling_gluing_torusCurve hst hℓ)
      (by simp))

/-- **A cycle of `α ∪ β` goes to the class of the loop it draws.** The isomorphism
`CurveHomology ≃ H₁(L(p; ℓ₀, ℓ₁); ℤ)` sends the class of a cycle of `α ∪ β` to the image in the
lens space, along the drawing of the diagram on its Heegaard torus, of the class in
`H₁(ℝ² / ℤ²; ℤ)` of the displacement of the cycle (`lensSpaceArcClass`). -/
@[simp]
theorem lensSpaceCurveHomologySingularEquiv_mk (c : (lensSpace p q r).arcCycles) :
    lensSpaceCurveHomologySingularEquiv r hm hst hℓ (CurveHomology.mk _ c) =
      singularHomologyMap ℤ 1 (unknotLensSpaceDehnFilling p ℓ hst hℓ).unknotDiagramTorusMap
        ((torusFirstHomologyEquiv (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ one_ne_zero).symm
          (lensSpaceArcClass r hm c)) := by
  rw [lensSpaceCurveHomologySingularEquiv, AddEquiv.trans_apply,
    lensSpaceCurveHomologyStraightEquiv_mk, DehnFilling.unknotDiagramQuotientEquiv_mk]

/-- **The isomorphism read in `ℤ/p`.** Through the first homology
`H₁(L(p; ℓ₀, ℓ₁); ℤ) ≅ ℤ/p` of the surgery on the unknot, the isomorphism
`CurveHomology ≃ H₁(L(p; ℓ₀, ℓ₁); ℤ)` is `-q⁻¹` times the identification
`TauCeti.HeegaardRegionSystem.lensSpaceCurveHomologyEquiv` of `CurveHomology` with `ℤ/p` by the
winding of cycles around `β`. -/
theorem unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv
    (ξ : (lensSpace p q r).CurveHomology) :
    (unknotLensSpaceDehnFilling p ℓ hst hℓ).unknotFirstHomologyEquivZMod
        (E := EuclideanSpace ℝ (Fin 3)) (by simp)
        (unknotLensSpaceDehnFilling_gluing_torusCurve hst hℓ)
        (lensSpaceCurveHomologySingularEquiv r hm hst hℓ ξ) =
      ZMod.ringEquivCongr (Int.natAbs_natCast p).symm
        (-((q⁻¹ : (ZMod p)ˣ) * lensSpaceCurveHomologyEquiv p q r ξ)) := by
  rw [lensSpaceCurveHomologySingularEquiv, AddEquiv.trans_apply,
    DehnFilling.unknotFirstHomologyEquivZMod_unknotDiagramQuotientEquiv,
    lensQuotientEquiv_lensSpaceCurveHomologyStraightEquiv]

/-- **The classes `ε` in the first homology of the lens space.** Under the isomorphism
`CurveHomology ≃ H₁(L(p; ℓ₀, ℓ₁); ℤ)`, the class `ε(x, y)` of two generators of the region system
is the image of the class `ε(x, y)` of the corresponding intersection points of the drawn straight
diagram, the class of a loop from `x` to `y` along `α` and back along `β`. -/
theorem lensSpaceCurveHomologySingularEquiv_epsilon (x y : (lensSpace p q r).Generator) :
    lensSpaceCurveHomologySingularEquiv r hm hst hℓ ((lensSpace p q r).epsilon x y) =
      (unknotLensSpaceDehnFilling p ℓ hst hℓ).unknotDiagramQuotientEquiv
        (E := EuclideanSpace ℝ (Fin 3)) (unknotLensSpaceDehnFilling_gluing_torusCurve hst hℓ)
        (by simp)
        (straightDiagramEpsilon (by simp [isCoprime_one_left])
          (by simpa using ZMod.isCoprime_of_intCast_eq_unit hm)
          (by simp [NeZero.ne p]) (lensSpaceStraightGeneratorEquiv hm x)
          (lensSpaceStraightGeneratorEquiv hm y)) := by
  rw [lensSpaceCurveHomologySingularEquiv, AddEquiv.trans_apply,
    lensSpaceCurveHomologyStraightEquiv_epsilon]

/-- **The classes `ε` read in `ℤ/p`.** Through `H₁(L(p; ℓ₀, ℓ₁); ℤ) ≅ ℤ/p`, the class `ε(x, y)` of
the generators at the points `a` and `b` of `ℤ/p` is `-q⁻¹ (b - a)`. In particular distinct
generators have distinct classes `ε` in the first homology of the lens space. -/
theorem unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv_epsilon
    (x y : (lensSpace p q r).Generator) :
    (unknotLensSpaceDehnFilling p ℓ hst hℓ).unknotFirstHomologyEquivZMod
        (E := EuclideanSpace ℝ (Fin 3)) (by simp)
        (unknotLensSpaceDehnFilling_gluing_torusCurve hst hℓ)
        (lensSpaceCurveHomologySingularEquiv r hm hst hℓ ((lensSpace p q r).epsilon x y)) =
      ZMod.ringEquivCongr (Int.natAbs_natCast p).symm
        (-((q⁻¹ : (ZMod p)ˣ) * ((lensSpace p q r).point y 0 - (lensSpace p q r).point x 0))) := by
  rw [unknotFirstHomologyEquivZMod_lensSpaceCurveHomologySingularEquiv,
    lensSpaceCurveHomologyEquiv_epsilon]

end HeegaardRegionSystem

end TauCeti
