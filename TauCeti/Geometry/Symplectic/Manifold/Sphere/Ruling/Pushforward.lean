/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Sphere.HomologyAction
public import TauCeti.Geometry.Manifold.Degree.DeRham
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.ProductRotation
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Incidence
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Gromov's group `G₀` acts on incident ruling spheres

Let `S² = OnePoint ℂ` be the Riemann sphere and `p₀` a point of it. The incidence space
`TauCeti.rulingIncidence J p₀` of an almost complex structure `J` on `S² × S²` consists of the
pairs `(u, v)` of smooth `J`-holomorphic spheres of bidegrees `(1, 0)` and `(0, 1)`, the classes
`A = [S² × pt]` and `B = [pt × S²]`, with `u p₀ = v p₀`. For a two-form `Ω` on `S² × S²`, the
**incidence bundle** `TauCeti.rulingIncidenceBundle Ω p₀` consists of the triples `(J, u, v)` with
`J` tamed by `Ω` and `(u, v)` in the incidence space of `J`. This is the space `E` through which
Gromov compares the group `G₀` of symplectomorphisms of the equal-area `S² × S²` acting trivially
on `H₂(S² × S²; ℤ)` with the rotation group `SO(3) × SO(3)`.

**Bidegrees.** The bidegree of a sphere `u` is the pair of mapping degrees of its components
`pr₁ ∘ u` and `pr₂ ∘ u`. If a smooth self-map `g` of `S² × S²` acts trivially on
`H₂(S² × S²; ℝ)`, then `pr₁ ∘ g` and `pr₁` induce the same map `H₂(S² × S²; ℝ) → H₂(S²; ℝ)`, and
likewise for `pr₂`, so `g ∘ u` has the same bidegree as `u`: the degree of `p ∘ g ∘ u` only depends
on the homology map of `g`
(`TauCeti.degree_comp_comp_eq_degree_comp_comp_of_singularHomologyMap_eq`). If instead `g` acts on
`H₂(S² × S²; ℝ)` as the factor swap does, then composing with `g` exchanges the two degrees. A
diffeomorphism `φ` acting on `H₂(S² × S²; ℤ)` as the identity or as the swap acts on
`H₂(S² × S²; ℝ)` in the same way
(`Diffeomorph.singularHomologyMap_onePoint_prod_eq_of_singularHomologyAction_eq`), and by
`TauCeti.SmoothTwoForm.singularHomologyAction_eq_one_or_eq_prodComm_onePoint` every
symplectomorphism of the equal-area form is of one of these two kinds.

**The action on incidence data.** A diffeomorphism `φ` of `S² × S²` pushes a triple `(J, u, v)`
forward to `φ • (J, u, v) = (φ_* J, φ ∘ u, φ ∘ v)`, where `φ_* J = (φ⁻¹)^* J`
(`TauCeti.rulingPushforward`). This is an action of the diffeomorphism group
(`TauCeti.rulingPushforward_one`, `TauCeti.rulingPushforward_mul`), and `φ` is pseudoholomorphic
from `J` to `φ_* J`, so composing with `φ` turns `J`-holomorphic spheres into `φ_* J`-holomorphic
ones and back (`TauCeti.SmoothAlmostComplexStructure.isPseudoholomorphic_comp_iff`). When `φ` acts
trivially on `H₂(S² × S²; ℤ)` it preserves bidegrees, so it maps the incidence space of `J` onto
that of `φ_* J` (`TauCeti.rulingPushforward_mem_rulingIncidence_iff`), and the two incidence spaces
are homeomorphic for the compact-open topology (`TauCeti.rulingIncidenceHomeomorphPullbackSymm`);
a diffeomorphism acting on homology as the swap maps it onto the incidence space of `φ_* J` with
the two spheres exchanged (`TauCeti.comp_swap_mem_rulingIncidence_pullback_symm_iff`). When
moreover `φ` preserves `Ω`, it maps tame structures to tame structures
(`TauCeti.SmoothTwoForm.tames_pullback_symm_iff`), so `G₀` acts on the incidence bundle
(`TauCeti.rulingPushforward_mem_rulingIncidenceBundle_iff`).

**The pushforward of the standard data.** For the product structure `J₀ = i × i`, the standard
leaves `z ↦ (z, p₀)` and `w ↦ (p₀, w)` form an incident pair. Pushing this triple forward along
`φ ∈ G₀` gives Gromov's map `A : G₀ → E`, `A(φ) = (φ_* J₀, φ ∘ u₀, φ ∘ v₀)`
(`TauCeti.rulingStandardPushforward`), defined whenever `Ω` tames `J₀`. It sends the identity to
the standard triple (`TauCeti.coe_rulingStandardPushforward_one`), it is equivariant, being the
orbit map of the standard triple (`TauCeti.coe_rulingStandardPushforward_mul`), and on the product
rotations `(x, y) ↦ (g • x, h • y)` of the split form `pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)`, which
preserve `J₀` (`TauCeti.pullback_moebiusProdHom_ofComplexManifold_prod`), it is the
parametrization `TauCeti.rulingLeafPair p₀ (g, h)` of the fibre over `J₀`
(`TauCeti.coe_rulingStandardPushforward_moebiusProdHom`).

## Main definitions

* `TauCeti.rulingIncidenceBundle Ω p₀`: the triples `(J, u, v)` with `J` tamed by `Ω` and `(u, v)`
  incident ruling spheres for `J`.
* `TauCeti.rulingPushforward φ`: the pushforward `(J, u, v) ↦ (φ_* J, φ ∘ u, φ ∘ v)`.
* `TauCeti.rulingStandardPushforward`: Gromov's map `A : G₀ → E`, the pushforward of the standard
  triple.

## Main results

* `TauCeti.rulingPushforward_mem_rulingIncidence_iff`,
  `TauCeti.comp_swap_mem_rulingIncidence_pullback_symm_iff`: diffeomorphisms acting on
  `H₂(S² × S²; ℤ)` as the identity preserve the incidence spaces, and those acting as the swap
  exchange the two spheres.
* `TauCeti.rulingIncidenceHomeomorphPullbackSymm`: the homeomorphism of incidence spaces induced
  by a diffeomorphism acting trivially on `H₂(S² × S²; ℤ)`.
* `TauCeti.rulingPushforward_mem_rulingIncidenceBundle_iff`: `G₀` acts on the incidence bundle.
* `TauCeti.coe_rulingStandardPushforward_mul`,
  `TauCeti.coe_rulingStandardPushforward_moebiusProdHom`: `A` is the orbit map of the standard
  triple, and it parametrizes the fibre over `J₀` on the product rotations.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §2.4 (the symplectomorphism group of `S² × S²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 9.5 (the symplectomorphism group of `S² × S²`).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Function
open scoped Manifold ContDiff MatrixGroups TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

/-! ### The pushforward of incidence data -/

section Pushforward

/-- **The pushforward of incidence data along a diffeomorphism.** A diffeomorphism `φ` of
`S² × S²` sends a triple `(J, u, v)` of an almost complex structure and two spheres to
`(φ_* J, φ ∘ u, φ ∘ v)`, where `φ_* J = (φ⁻¹)^* J` is the structure for which `φ` is
pseudoholomorphic from `J`. -/
def rulingPushforward
    (φ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
      (OnePoint ℂ × OnePoint ℂ))
    (x : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) ×
      (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))) :
    SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) ×
      (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)) :=
  (x.1.pullback φ.symm, ((⟨φ, φ.continuous⟩ : C(_, _)).comp x.2.1,
    (⟨φ, φ.continuous⟩ : C(_, _)).comp x.2.2))

variable {φ ψ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
    (OnePoint ℂ × OnePoint ℂ)}
  {x : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) ×
    (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))}

@[simp]
theorem rulingPushforward_fst : (rulingPushforward φ x).1 = x.1.pullback φ.symm :=
  (rfl)

@[simp]
theorem rulingPushforward_snd_fst_apply (z : OnePoint ℂ) :
    (rulingPushforward φ x).2.1 z = φ (x.2.1 z) :=
  (rfl)

@[simp]
theorem rulingPushforward_snd_snd_apply (z : OnePoint ℂ) :
    (rulingPushforward φ x).2.2 z = φ (x.2.2 z) :=
  (rfl)

/-- The identity diffeomorphism pushes every triple forward to itself. -/
@[simp]
theorem rulingPushforward_one : rulingPushforward 1 x = x := by
  -- The inverse of the identity is the identity, along which pulling back does nothing.
  exact Prod.ext (by
      rw [rulingPushforward_fst, ← Diffeomorph.inv_def, inv_one,
        SmoothAlmostComplexStructure.pullback_one])
    (Prod.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl))

/-- **The pushforward is an action of the diffeomorphism group**:
`(φ ψ) • (J, u, v) = φ • (ψ • (J, u, v))`. -/
theorem rulingPushforward_mul :
    rulingPushforward (φ * ψ) x = rulingPushforward φ (rulingPushforward ψ x) := by
  -- `(φ ψ)⁻¹ = ψ⁻¹ φ⁻¹`, and pulling back is a right action.
  exact Prod.ext (by
      rw [rulingPushforward_fst, rulingPushforward_fst, rulingPushforward_fst,
        ← Diffeomorph.inv_def (φ * ψ), mul_inv_rev, Diffeomorph.inv_def ψ, Diffeomorph.inv_def φ,
        SmoothAlmostComplexStructure.pullback_mul])
    (Prod.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl))

/-- Composing a sphere `w` with a diffeomorphism `φ` preserves smoothness and turns
`J`-holomorphic spheres into `φ_* J`-holomorphic spheres, and back; `P` and `P'` are conditions
which agree for smooth `w`. -/
private theorem comp_sphere_iff
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
    {w : OnePoint ℂ → OnePoint ℂ × OnePoint ℂ} {P P' : Prop}
    (hP : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ w → (P ↔ P')) :
    (ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (φ ∘ w) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (J.pullback φ.symm) (φ ∘ w) ∧ P) ↔
      (ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ w ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J w ∧
          P') := by
  rw [φ.contMDiff_diffeomorph_comp_iff le_rfl,
    SmoothAlmostComplexStructure.isPseudoholomorphic_comp_iff,
    SmoothAlmostComplexStructure.pullback_pullback_symm]
  exact and_congr_right fun hw ↦ and_congr_right fun _ ↦ hP hw

/-- **Diffeomorphisms acting trivially on integral homology act on incident pairs.** If a
diffeomorphism `φ` of `S² × S²` acts trivially on `H₂(S² × S²; ℤ)`, it pushes the incidence space
of `J` onto that of `φ_* J`: `(φ ∘ u, φ ∘ v)` is an incident pair of ruling spheres for `φ_* J`
exactly when `(u, v)` is one for `J`. -/
theorem rulingPushforward_mem_rulingIncidence_iff
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1) {p₀ : OnePoint ℂ} :
    (rulingPushforward φ x).2 ∈ rulingIncidence (rulingPushforward φ x).1 p₀ ↔
      x.2 ∈ rulingIncidence x.1 p₀ := by
  -- `φ` induces the same map of `H₂(S² × S²; ℝ)` as the identity.
  have hH := Diffeomorph.singularHomologyMap_onePoint_prod_eq_of_singularHomologyAction_eq ℝ 2
    (φ := φ) (ψ := 1) (by rw [hφ, map_one, map_one])
  obtain ⟨J, u, v⟩ := x
  simp only [rulingPushforward, mem_rulingIncidence_iff, ContinuousMap.coe_comp,
    ContinuousMap.coe_mk, ContinuousMap.comp_apply]
  refine and_congr (comp_sphere_iff fun hu ↦ ?_) (and_congr (comp_sphere_iff fun hv ↦ ?_)
    φ.injective.eq_iff) <;>
  rw [degree_comp_comp_eq_degree_comp_comp_of_singularHomologyMap_eq _ _ contMDiff_fst
      φ.contMDiff (Diffeomorph.contMDiff 1) hH ‹_›,
    degree_comp_comp_eq_degree_comp_comp_of_singularHomologyMap_eq _ _ contMDiff_snd
      φ.contMDiff (Diffeomorph.contMDiff 1) hH ‹_›, Diffeomorph.coe_one, Function.id_comp]

/-- **Diffeomorphisms acting as the swap exchange the incident pairs.** If a diffeomorphism `φ`
of `S² × S²` acts on `H₂(S² × S²; ℤ)` as the factor swap does, then `(φ ∘ v, φ ∘ u)` is an incident
pair of ruling spheres for `φ_* J` exactly when `(u, v)` is one for `J`: composing with `φ`
exchanges the two ruling classes. -/
theorem comp_swap_mem_rulingIncidence_pullback_symm_iff
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) =
        Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
          (Diffeomorph.toHomeomorphHom
            (Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞)))
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
    {p₀ : OnePoint ℂ} {e : C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) ×
      C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)} :
    ((⟨φ, φ.continuous⟩ : C(_, _)).comp e.2, (⟨φ, φ.continuous⟩ : C(_, _)).comp e.1) ∈
        rulingIncidence (J.pullback φ.symm) p₀ ↔
      e ∈ rulingIncidence J p₀ := by
  -- `φ` induces the same map of `H₂(S² × S²; ℝ)` as the factor swap, whose components are the
  -- projections in the other order.
  have hH := Diffeomorph.singularHomologyMap_onePoint_prod_eq_of_singularHomologyAction_eq ℝ 2 hφ
  have hfst (w : OnePoint ℂ → OnePoint ℂ × OnePoint ℂ) :
      Prod.fst ∘ Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞ ∘ w =
        Prod.snd ∘ w := by
    rw [Diffeomorph.coe_prodComm]
    exact funext fun _ ↦ Prod.fst_swap
  have hsnd (w : OnePoint ℂ → OnePoint ℂ × OnePoint ℂ) :
      Prod.snd ∘ Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞ ∘ w =
        Prod.fst ∘ w := by
    rw [Diffeomorph.coe_prodComm]
    exact funext fun _ ↦ Prod.snd_swap
  obtain ⟨u, v⟩ := e
  simp only [mem_rulingIncidence_iff, ContinuousMap.coe_comp, ContinuousMap.coe_mk,
    ContinuousMap.comp_apply]
  refine (and_congr (comp_sphere_iff fun hv ↦ ?_) (and_congr (comp_sphere_iff fun hu ↦ ?_)
    (φ.injective.eq_iff.trans eq_comm))).trans and_left_comm <;>
  rw [degree_comp_comp_eq_degree_comp_comp_of_singularHomologyMap_eq _ _ contMDiff_fst
      φ.contMDiff (Diffeomorph.contMDiff _) hH ‹_›,
    degree_comp_comp_eq_degree_comp_comp_of_singularHomologyMap_eq _ _ contMDiff_snd
      φ.contMDiff (Diffeomorph.contMDiff _) hH ‹_›, hfst, hsnd, and_comm]

/-- **The homeomorphism of incidence spaces induced by a homologically trivial diffeomorphism.**
Postcomposition with a diffeomorphism `φ` of `S² × S²` acting trivially on `H₂(S² × S²; ℤ)`
identifies the incident pairs of `J`-holomorphic ruling spheres with those of
`φ_* J`-holomorphic ruling spheres, for the compact-open topology. -/
def rulingIncidenceHomeomorphPullbackSymm
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1)
    (J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ))
    (p₀ : OnePoint ℂ) :
    rulingIncidence J p₀ ≃ₜ rulingIncidence (J.pullback φ.symm) p₀ :=
  (((Homeomorph.refl _).arrowCongr φ.toHomeomorph).prodCongr
    ((Homeomorph.refl _).arrowCongr φ.toHomeomorph)).subtype fun e ↦
      (rulingPushforward_mem_rulingIncidence_iff (x := (J, e)) hφ).symm

/-- `TauCeti.rulingIncidenceHomeomorphPullbackSymm` composes both spheres of the pair with `φ`. -/
@[simp]
theorem coe_rulingIncidenceHomeomorphPullbackSymm_apply
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1)
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
    {p₀ : OnePoint ℂ} (e : rulingIncidence J p₀) :
    (rulingIncidenceHomeomorphPullbackSymm hφ J p₀ e :
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)) =
      ((⟨φ, φ.continuous⟩ : C(_, _)).comp e.val.1, (⟨φ, φ.continuous⟩ : C(_, _)).comp e.val.2) :=
  Prod.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl)

/-- The inverse of `TauCeti.rulingIncidenceHomeomorphPullbackSymm` composes both spheres of the
pair with `φ⁻¹`. -/
@[simp]
theorem coe_rulingIncidenceHomeomorphPullbackSymm_symm_apply
    (hφ : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      (Diffeomorph.toHomeomorphHom φ) = 1)
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)}
    {p₀ : OnePoint ℂ} (e : rulingIncidence (J.pullback φ.symm) p₀) :
    ((rulingIncidenceHomeomorphPullbackSymm hφ J p₀).symm e :
        C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ)) =
      ((⟨φ.symm, φ.symm.continuous⟩ : C(_, _)).comp e.val.1,
        (⟨φ.symm, φ.symm.continuous⟩ : C(_, _)).comp e.val.2) :=
  Prod.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl)

end Pushforward

/-! ### The incidence bundle and the pushforward of the standard data -/

section Bundle

/-- **The incidence bundle of the rulings of `S² × S²`.** For a two-form `Ω` on `S² × S²` and a
base point `p₀` of the Riemann sphere, the triples `(J, u, v)` of an almost complex structure `J`
tamed by `Ω` and a pair `(u, v)` in the incidence space `TauCeti.rulingIncidence J p₀`: smooth
`J`-holomorphic spheres of the ruling classes `A` and `B` agreeing at `p₀`. -/
def rulingIncidenceBundle
    (Ω : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)) (p₀ : OnePoint ℂ) :
    Set (SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) ×
      (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))) :=
  {x | Ω.Tames x.1 ∧ x.2 ∈ rulingIncidence x.1 p₀}

variable {Ω : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ)} {p₀ : OnePoint ℂ}
  {φ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
    (OnePoint ℂ × OnePoint ℂ)}
  {x : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) ×
    (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))}

theorem mem_rulingIncidenceBundle_iff :
    x ∈ rulingIncidenceBundle Ω p₀ ↔ Ω.Tames x.1 ∧ x.2 ∈ rulingIncidence x.1 p₀ :=
  Iff.rfl

/-- **`G₀` acts on the incidence bundle.** A diffeomorphism `φ` of `S² × S²` preserving `Ω` and
acting trivially on `H₂(S² × S²; ℤ)`, that is, an element of Gromov's group `G₀` when `Ω` is the
equal-area form, pushes a triple `(J, u, v)` forward into the incidence bundle exactly when the
triple lies in it. -/
theorem rulingPushforward_mem_rulingIncidenceBundle_iff
    (hφ : φ ∈ Ω.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    rulingPushforward φ x ∈ rulingIncidenceBundle Ω p₀ ↔ x ∈ rulingIncidenceBundle Ω p₀ := by
  rw [SmoothForm.mem_homologicallyTrivialStabilizer] at hφ
  exact and_congr (SmoothTwoForm.tames_pullback_symm_iff hφ.1)
    (rulingPushforward_mem_rulingIncidence_iff hφ.2)

/-- **Gromov's map `A : G₀ → E`, the pushforward of the standard data.** If `Ω` tames the product
structure `J₀ = i × i`, an element `φ` of the group of diffeomorphisms preserving `Ω` and acting
trivially on `H₂(S² × S²; ℤ)` is sent to the triple `(φ_* J₀, φ ∘ u₀, φ ∘ v₀)` of the incidence
bundle, where `u₀ = (z ↦ (z, p₀))` and `v₀ = (w ↦ (p₀, w))` are the standard leaves through
`(p₀, p₀)`. -/
def rulingStandardPushforward
    (hω : Ω.Tames ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))))
    (p₀ : OnePoint ℂ) (φ : Ω.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    rulingIncidenceBundle Ω p₀ :=
  ⟨rulingPushforward φ ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)), rulingLeafPair p₀ 1),
    (rulingPushforward_mem_rulingIncidenceBundle_iff φ.property).2
      ⟨hω, rulingLeafPair_mem_rulingIncidence p₀ 1⟩⟩

variable {hω : Ω.Tames ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
  (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)))}

theorem coe_rulingStandardPushforward
    (φ : Ω.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    (rulingStandardPushforward hω p₀ φ : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (OnePoint ℂ × OnePoint ℂ) ×
          (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))) =
      rulingPushforward φ ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)), rulingLeafPair p₀ 1) :=
  (rfl)

/-- **`A` sends the identity to the standard data**: the product structure with the standard
leaves through `(p₀, p₀)`. -/
@[simp]
theorem coe_rulingStandardPushforward_one :
    (rulingStandardPushforward hω p₀ 1 : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (OnePoint ℂ × OnePoint ℂ) ×
          (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))) =
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)), rulingLeafPair p₀ 1) :=
  rulingPushforward_one

/-- **`A` is equivariant**: it is the orbit map of the standard data, `A(φ ψ) = φ • A(ψ)`. -/
theorem coe_rulingStandardPushforward_mul
    (φ ψ : Ω.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    (rulingStandardPushforward hω p₀ (φ * ψ) : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (OnePoint ℂ × OnePoint ℂ) ×
          (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))) =
      rulingPushforward φ (rulingStandardPushforward hω p₀ ψ) :=
  rulingPushforward_mul

/-- **On the product rotations, `A` parametrizes the fibre over the product structure.** For the
split form `pr₁^*(a • ω_FS) + pr₂^*(b • ω_FS)` and rotations `g`, `h` in `PSU(2)`, the image under
`A` of the product rotation `(x, y) ↦ (g • x, h • y)` is the product structure with the pair of
leaves `(z ↦ (g • z, h • p₀), w ↦ (g • p₀, h • w))` (`TauCeti.rulingLeafPair`). -/
theorem coe_rulingStandardPushforward_moebiusProdHom {a b : ℝ}
    {hω : ((a • OnePoint.fubiniStudyForm).prod (b • OnePoint.fubiniStudyForm)).Tames
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)))}
    {g : PSL(2, ℂ) × PSL(2, ℂ)} (hg₁ : g.1 ∈ Matrix.specialUnitaryGroup.toPSL.range)
    (hg₂ : g.2 ∈ Matrix.specialUnitaryGroup.toPSL.range) :
    (rulingStandardPushforward hω p₀
        ⟨moebiusProdHom g, moebiusProdHom_mem_homologicallyTrivialStabilizer a b hg₁ hg₂⟩ :
          SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) ×
            (C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ) × C(OnePoint ℂ, OnePoint ℂ × OnePoint ℂ))) =
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)).prod
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)), rulingLeafPair p₀ g) := by
  -- The inverse of the rotation of `g` is the rotation of `g⁻¹`.
  have hsymm : (moebiusProdHom g).symm = moebiusProdHom g⁻¹ := by
    rw [← Diffeomorph.inv_def, map_inv]
  refine Prod.ext ?_ (Prod.ext (ContinuousMap.ext fun z ↦ ?_) (ContinuousMap.ext fun w ↦ ?_))
  · rw [coe_rulingStandardPushforward, rulingPushforward_fst, hsymm,
      pullback_moebiusProdHom_ofComplexManifold_prod]
  · simp [coe_rulingStandardPushforward, rulingLeafPair_fst_apply]
  · simp [coe_rulingStandardPushforward, rulingLeafPair_snd_apply]

end Bundle

end TauCeti
