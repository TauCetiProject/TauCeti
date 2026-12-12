/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Geometry.Diffeomorphism.HomologyAction
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Compactification.OnePoint.Sphere
import TauCeti.AlgebraicTopology.Sphere.Puncture

/-!
# The factor swap of `S² × S²` on integral homology

For the product of two area forms of equal area on `S² × S²`, the homologically trivial
stabilizer `TauCeti.SmoothForm.homologicallyTrivialStabilizer σ (ModuleCat.of ℤ (ULift ℤ)) 2`, for
`H₂(·; ℤ)`, is the group `G₀` in Gromov's description of the symplectomorphism group of
`S² × S²`. The factor swap is never in it: it exchanges the classes `A = [S² × pt]` and
`B = [pt × S²]` of the two rulings in `H₂(S² × S²; ℤ)`. This holds both for the round spheres
`S² ⊆ ℝ³` and for the product `OnePoint ℂ × OnePoint ℂ` of two Riemann spheres, oriented by their
complex structures.

The integral homology of `S² × S²` is free, by the Künneth theorem
(`TauCeti.free_singularHomology_onePoint_prod`). So nothing is lost in passing to real
coefficients: two homeomorphisms of `S² × S²` act in the same way on integral homology exactly
when they do on real homology (`Homeomorph.singularHomologyAction_onePoint_prod_eq_iff_of_flat`);
in particular two diffeomorphisms with the same action on integral homology induce the same map of
real homology (`Diffeomorph.singularHomologyMap_onePoint_prod_eq_of_singularHomologyAction_eq`),
and for every smooth form `σ` on `S² × S²`, a diffeomorphism preserving `σ` acts
trivially on `Hₘ(S² × S²; ℤ)` exactly when it acts trivially on `Hₘ(S² × S²; ℝ)`, or on
`Hₘ(S² × S²; S)` for any flat `ℤ`-algebra `S` into which `ℤ` embeds
(`TauCeti.SmoothForm.homologicallyTrivialStabilizer_onePoint_prod_eq_of_flat`). This identifies
`G₀` with the kernel of the action on real homology, where it can be computed with de Rham
cohomology.

For the weak Whitney topology, the action of the diffeomorphisms of `S² × S²` on homology is
locally constant (`Diffeomorph.isLocallyConstant_singularHomologyAction_onePoint_prod`). Through the
stereographic homeomorphism with the round sphere of `ℝ³`, a diffeomorphism `φ` close to `ψ` has
both factors of `φ x` nowhere antipodal to those of `ψ x`, so the radial projection of the straight
segment between them is a homotopy from `φ` to `ψ`
(`ContinuousMap.homotopic_of_forall_ne_neg`). Hence the homologically trivial stabilizer of every
form is open and closed in its stabilizer
(`TauCeti.SmoothForm.isClopen_homologicallyTrivialStabilizer_onePoint_prod`), and it contains the
connected component of the identity
(`SmoothForm.coe_mem_homologicallyTrivialStabilizer_onePoint_prod_of_mem_connectedComponent`);
for the equal-area form this places the identity component of the symplectomorphism group in `G₀`.

## Main results

* `TauCeti.free_singularHomology_onePoint_prod`: the homology of the product of two Riemann
  spheres, with coefficients in any commutative ring, is free.
* `Homeomorph.singularHomologyAction_onePoint_prod_eq_iff_of_flat`: two homeomorphisms of
  `S² × S²` act in the same way on integral homology exactly when they do on real homology.
* `Diffeomorph.singularHomologyMap_onePoint_prod_eq_of_singularHomologyAction_eq`: two
  diffeomorphisms of `S² × S²` acting in the same way on integral homology induce the same map of
  real homology.
* `TauCeti.SmoothForm.homologicallyTrivialStabilizer_onePoint_prod_eq_of_flat`: on `S² × S²`, the
  homologically trivial stabilizer for integral homology is the one for real homology.
* `TauCeti.SmoothForm.prodComm_sphere_notMem_homologicallyTrivialStabilizer`: the factor swap of
  `S² × S²` acts nontrivially on `H₂(S² × S²; ℤ)`.
* `TauCeti.SmoothForm.prodComm_onePoint_notMem_homologicallyTrivialStabilizer`: the same for the
  product of two Riemann spheres.
* `Diffeomorph.isLocallyConstant_singularHomologyAction_onePoint_prod`: the action of the
  diffeomorphisms of `S² × S²` on homology is locally constant for the weak Whitney topology.
* `TauCeti.SmoothForm.isClopen_homologicallyTrivialStabilizer_onePoint_prod`: on `S² × S²`, the
  homologically trivial stabilizer of a form is open and closed in its stabilizer.
* `SmoothForm.coe_mem_homologicallyTrivialStabilizer_onePoint_prod_of_mem_connectedComponent`:
  on `S² × S²`, the identity component of the stabilizer acts trivially on homology.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347, §2.4 (the symplectomorphism group of `S² × S²`).
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open AlgebraicTopology CategoryTheory MonoidalCategory

/-- **The homology of `S² × S²` is free**, in every degree, with coefficients in any commutative
ring `k`. The product `OnePoint ℂ × OnePoint ℂ` of two Riemann spheres is homeomorphic, by
stereographic projection, to the product of two standard `2`-spheres, whose homology is free by the
Künneth theorem. -/
instance free_singularHomology_onePoint_prod (k : Type) [CommRing k] (m : ℕ) :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{0} k) m).obj (ModuleCat.of k k)).obj
      (TopCat.of (OnePoint ℂ × OnePoint ℂ))) :=
  .of_equiv (((singularHomologyFunctor (ModuleCat.{0} k) m).obj (ModuleCat.of k k)).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (OnePoint ℂ × OnePoint ℂ))
      (Y := TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2)
      (onePointHomeomorphTopCatSphere.prodCongr onePointHomeomorphTopCatSphere))).toLinearEquiv.symm

end TauCeti

namespace Homeomorph

/-- **On `S² × S²`, integral and real homology see the same actions.** Two homeomorphisms of the
product `OnePoint ℂ × OnePoint ℂ` of two Riemann spheres act in the same way on
`Hₘ(S² × S²; ℤ)` exactly when they act in the same way on `Hₘ(S² × S²; S)`, for every flat
`ℤ`-algebra `S` into which `ℤ` embeds, such as `ℚ` or `ℝ`: the integral homology of `S² × S²` is
free. -/
theorem singularHomologyAction_onePoint_prod_eq_iff_of_flat (S : Type) [CommRing S]
    [Module.Flat ℤ S] [FaithfulSMul ℤ S] (m : ℕ)
    (ψ₁ ψ₂ : (OnePoint ℂ × OnePoint ℂ) ≃ₜ (OnePoint ℂ × OnePoint ℂ)) :
    singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) m ψ₁ =
        singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) m ψ₂ ↔
      singularHomologyAction (ModuleCat.of S S) m ψ₁ =
        singularHomologyAction (ModuleCat.of S S) m ψ₂ :=
  (singularHomologyAction_eq_iff_of_iso ULift.moduleEquiv.toModuleIso ψ₁ ψ₂).trans
    (singularHomologyAction_eq_iff_of_flat (R := ℤ) m ψ₁ ψ₂).symm

end Homeomorph

namespace Diffeomorph

open scoped TauCeti.DiffeomorphWeakWhitney Topology

/-- **On `S² × S²`, the action on integral homology determines the homology maps.** Two
diffeomorphisms of the product `OnePoint ℂ × OnePoint ℂ` of two Riemann spheres acting in the same
way on `Hₘ(S² × S²; ℤ)` induce the same map of `Hₘ(S² × S²; S)`, for every flat `ℤ`-algebra `S`
into which `ℤ` embeds, such as `ℝ`. -/
theorem singularHomologyMap_onePoint_prod_eq_of_singularHomologyAction_eq (S : Type) [CommRing S]
    [Module.Flat ℤ S] [FaithfulSMul ℤ S] (m : ℕ) {n : ℕ∞ω}
    {φ ψ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ^n⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
      (OnePoint ℂ × OnePoint ℂ)}
    (h : Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) m (toHomeomorphHom φ) =
      Homeomorph.singularHomologyAction (ModuleCat.of ℤ (ULift.{0} ℤ)) m (toHomeomorphHom ψ)) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} S) m).obj (ModuleCat.of S S)).map
        (TopCat.ofHom ⟨φ, φ.continuous⟩) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} S) m).obj (ModuleCat.of S S)).map
        (TopCat.ofHom ⟨ψ, ψ.continuous⟩) := by
  rw [Homeomorph.singularHomologyAction_onePoint_prod_eq_iff_of_flat S] at h
  ext c
  rw [← singularHomologyAction_toHomeomorphHom_apply, h,
    singularHomologyAction_toHomeomorphHom_apply]

/-- **Nearby diffeomorphisms of `S² × S²` act in the same way on homology.** For the weak Whitney
topology on the `C^n` diffeomorphisms of the product `OnePoint ℂ × OnePoint ℂ` of two Riemann
spheres, their action on `Hₘ(S² × S²; R)` is locally constant, for all coefficients `R` and every
degree `m`. -/
theorem isLocallyConstant_singularHomologyAction_onePoint_prod {k : Type} [Ring k]
    (R : ModuleCat.{0} k) (m : ℕ) {n : ℕ∞ω} :
    IsLocallyConstant fun φ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ^n⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ),
        𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯ (OnePoint ℂ × OnePoint ℂ) ↦
      Homeomorph.singularHomologyAction R m (toHomeomorphHom φ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun ψ ↦ ?_
  -- Through the stereographic homeomorphism `e` with the round sphere of `ℝ³`, the diffeomorphisms
  -- `φ` near `ψ` are those whose factors are nowhere antipodal to those of `ψ`, by continuity of
  -- evaluation and compactness of `S² × S²`. Such a `φ` is homotopic to `ψ`.
  let e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  let P (φ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ^n⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
      (OnePoint ℂ × OnePoint ℂ)) (x : OnePoint ℂ × OnePoint ℂ) : Prop :=
    (e (φ x).1 : EuclideanSpace ℝ (Fin 3)) ≠ -(e (ψ x).1 : EuclideanSpace ℝ (Fin 3)) ∧
      (e (φ x).2 : EuclideanSpace ℝ (Fin 3)) ≠ -(e (ψ x).2 : EuclideanSpace ℝ (Fin 3))
  have hopen : IsOpen {p : _ × _ | P p.1 p.2} := by
    have hev : Continuous fun p : ((OnePoint ℂ × OnePoint ℂ) ≃ₘ^n⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ),
        𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯ (OnePoint ℂ × OnePoint ℂ)) × (OnePoint ℂ × OnePoint ℂ) ↦
          p.1 p.2 := continuous_eval
    have he : Continuous fun y : OnePoint ℂ ↦ (e y : EuclideanSpace ℝ (Fin 3)) :=
      continuous_subtypeVal.comp e.continuous
    have hψ : Continuous fun p : ((OnePoint ℂ × OnePoint ℂ) ≃ₘ^n⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ),
        𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯ (OnePoint ℂ × OnePoint ℂ)) × (OnePoint ℂ × OnePoint ℂ) ↦
          ψ p.2 := ψ.continuous.comp continuous_snd
    exact (isOpen_ne_fun (he.comp (continuous_fst.comp hev))
        (he.comp (continuous_fst.comp hψ)).neg).inter
      (isOpen_ne_fun (he.comp (continuous_snd.comp hev)) (he.comp (continuous_snd.comp hψ)).neg)
  have hne (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      (y : EuclideanSpace ℝ (Fin 3)) ≠ -(y : EuclideanSpace ℝ (Fin 3)) := fun h ↦
    ne_neg_of_mem_unit_sphere ℝ y (Subtype.ext h)
  have hnear : ∀ᶠ φ in 𝓝 ψ, ∀ x ∈ Set.univ, P φ x :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦
      hopen.mem_nhds (x := (ψ, x)) ⟨hne _, hne _⟩
  filter_upwards [hnear] with φ hφ
  refine Homeomorph.singularHomologyAction_eq_of_homotopic ?_
  let E := e.prodCongr e
  have h₁ := ContinuousMap.homotopic_of_forall_ne_neg
    (f := ⟨fun x ↦ e (φ x).1, by fun_prop⟩) (g := ⟨fun x ↦ e (ψ x).1, by fun_prop⟩)
    fun x ↦ (hφ x trivial).1
  have h₂ := ContinuousMap.homotopic_of_forall_ne_neg
    (f := ⟨fun x ↦ e (φ x).2, by fun_prop⟩) (g := ⟨fun x ↦ e (ψ x).2, by fun_prop⟩)
    fun x ↦ (hφ x trivial).2
  convert (ContinuousMap.Homotopic.refl E.symm.toContinuousMap).comp (h₁.prodMk h₂) using 1 <;>
    ext x <;> simp [E]

end Diffeomorph

namespace TauCeti.SmoothForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}

/-- **The swap of `S² × S²` is not homologically trivial.** For every smooth form `σ` on
`S² × S²`, such as the product of two area forms of equal area, the factor swap does not lie in
the homologically trivial stabilizer of `σ` for `H₂(S² × S²; ℤ)`: it exchanges the classes
`A = [S² × pt]` and `B = [pt × S²]` of the two rulings. -/
theorem prodComm_sphere_notMem_homologicallyTrivialStabilizer
    (σ : SmoothForm ((𝓡 2).prod (𝓡 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) F j) :
    Diffeomorph.prodComm (𝓡 2) (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞ ∉
      σ.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 := by
  have := simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (finrank_euclideanSpace_fin (n := 2))
  exact o.prodComm_notMem_homologicallyTrivialStabilizer finrank_euclideanSpace_fin two_ne_zero σ

/-- **The factor swap of `S² × S²` is not in `G₀`.** For every smooth form `σ` on the product
`OnePoint ℂ × OnePoint ℂ` of two Riemann spheres, such as the equal-area form
`pr₁^*(a • ω_FS) + pr₂^*(a • ω_FS)`, which the swap preserves, the swap `(x, y) ↦ (y, x)` acts
nontrivially on `H₂(S² × S²; ℤ)`: it exchanges the classes `A = [S² × pt]` and `B = [pt × S²]`. -/
theorem prodComm_onePoint_notMem_homologicallyTrivialStabilizer
    (σ : SmoothForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) F j) :
    Diffeomorph.prodComm 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint ℂ) (OnePoint ℂ) ∞ ∉
      σ.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  (complexHomologicalOrientation (OnePoint ℂ)).prodComm_notMem_homologicallyTrivialStabilizer
    Complex.finrank_real_complex two_ne_zero σ

/-- **On `S² × S²`, `G₀` is the kernel of the action on real homology.** For every smooth form `σ`
on the product `OnePoint ℂ × OnePoint ℂ` of two Riemann spheres, such as an equal-area split
symplectic form, and every degree `m`, the diffeomorphisms preserving `σ` and acting trivially on
`Hₘ(S² × S²; ℤ)` are those acting trivially on `Hₘ(S² × S²; S)`, for every flat `ℤ`-algebra `S`
into which `ℤ` embeds, such as `ℚ` or `ℝ`: the integral homology of `S² × S²` is free. -/
theorem homologicallyTrivialStabilizer_onePoint_prod_eq_of_flat (S : Type) [CommRing S]
    [Module.Flat ℤ S] [FaithfulSMul ℤ S]
    (σ : SmoothForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) F j) (m : ℕ) :
    σ.homologicallyTrivialStabilizer (ModuleCat.of ℤ (ULift.{0} ℤ)) m =
      σ.homologicallyTrivialStabilizer (ModuleCat.of S S) m :=
  homologicallyTrivialStabilizer_eq_of_forall_iff
    (Homeomorph.singularHomologyAction_onePoint_prod_eq_iff_of_flat S m)

open scoped TauCeti.DiffeomorphWeakWhitney in
/-- **The homologically trivial stabilizer is open and closed.** For every smooth form `σ` on the
product `OnePoint ℂ × OnePoint ℂ` of two Riemann spheres, such as an equal-area split symplectic
form, the diffeomorphisms preserving `σ` and acting trivially on `Hₘ(S² × S²; R)` form an open and
closed subgroup of the stabilizer of `σ`, for the weak Whitney topology. For `H₂(S² × S²; ℤ)` and
the equal-area form, this is Gromov's group `G₀` inside the symplectomorphism group. -/
theorem isClopen_homologicallyTrivialStabilizer_onePoint_prod {k : Type} [Ring k]
    (R : ModuleCat.{0} k) (m : ℕ)
    (σ : SmoothForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) F j) :
    IsClopen (((σ.homologicallyTrivialStabilizer R m).subgroupOf (diffeomorphStabilizer σ) :
      Subgroup (diffeomorphStabilizer σ)) : Set (diffeomorphStabilizer σ)) :=
  isClopen_homologicallyTrivialStabilizer_of_isLocallyConstant σ
    (Diffeomorph.isLocallyConstant_singularHomologyAction_onePoint_prod R m)

open scoped TauCeti.DiffeomorphWeakWhitney in
/-- **The identity component of the stabilizer acts trivially on homology.** For every smooth form
`σ` on `OnePoint ℂ × OnePoint ℂ`, a diffeomorphism in the connected component of the identity of
the stabilizer of `σ`, for the weak Whitney topology, acts trivially on `Hₘ(S² × S²; R)`. For the
equal-area form and `H₂(S² × S²; ℤ)`, the identity component of the symplectomorphism group lies
in `G₀`. -/
theorem coe_mem_homologicallyTrivialStabilizer_onePoint_prod_of_mem_connectedComponent
    {k : Type} [Ring k] {R : ModuleCat.{0} k} {m : ℕ}
    {σ : SmoothForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (OnePoint ℂ × OnePoint ℂ) F j}
    {φ : diffeomorphStabilizer σ} (hφ : φ ∈ connectedComponent 1) :
    (φ : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
      (OnePoint ℂ × OnePoint ℂ)) ∈ σ.homologicallyTrivialStabilizer R m :=
  coe_mem_homologicallyTrivialStabilizer_of_mem_connectedComponent
    (Diffeomorph.isLocallyConstant_singularHomologyAction_onePoint_prod R m) hφ

end TauCeti.SmoothForm
