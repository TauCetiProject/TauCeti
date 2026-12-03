/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
public import TauCeti.Analysis.Normed.Module.TensorProduct.Associator
public import TauCeti.Topology.VectorBundle.Coordinates

/-!
# The tensor and dual laws for the line bundles `𝒪(k)` on projective space

Let `𝕜` be a complete nontrivially normed field and `ℙⁿ = ℙ 𝕜 (Fin (n + 1) → 𝕜)`. The transition
function of `𝒪(k)` from the chart `i` to the chart `j` is `[v] ↦ (v i / v j) ^ k`
(`Projectivization.twistTransition`), so the transitions of `𝒪(a + b)` are the products of those of
`𝒪(a)` and `𝒪(b)`, and those of `𝒪(-k)` are the inverses of those of `𝒪(k)`. This file turns these
identities of cocycles into isomorphisms of analytic line bundles,

`𝒪(a) ⊗ 𝒪(b) ≃ 𝒪(a + b)` and `𝒪(k)* ≃ 𝒪(-k)`,

for all integers `a`, `b` and `k`, where `𝒪(k)*` is the bundle of linear maps from `𝒪(k)` to the
trivial line. For `𝕜 = ℂ` they are holomorphic isomorphisms of holomorphic line bundles on `ℂPⁿ`.

**The tensor law.** At `x`, the fibre map `Projectivization.twistTensorEquiv a b x` multiplies the
coordinates in the frames of the preferred chart: `c ⊗ d ↦ c * d`. In the trivializations at any
`x₀` it is again the product of coordinates
(`Projectivization.trivializationAt_twistTensorEquiv_tmul`), because the transition functions
satisfy `twistTransition (a + b) = twistTransition a * twistTransition b`. Its expression in these
trivializations is therefore the constant map `ProjectiveTensor.lid`
(`Projectivization.inCoordinates_twistTensorEquiv`), so it is an analytic section of the Hom
bundle (`Projectivization.contMDiff_twistTensorEquiv`) and gives an analytic diffeomorphism of
total spaces (`Projectivization.twistTensorDiffeomorph`). The tensor product of the sections
defined by two polynomials is the section defined by their product
(`Projectivization.twistTensorEquiv_homogeneousSection_tmul`).

**The dual law.** At `x`, the fibre map `Projectivization.twistDualEquiv k x` evaluates a linear
form on `𝒪(k)` at the frame of the preferred chart; its inverse sends `c` to the form `d ↦ d * c`.
Read in the trivializations at `x₀`, it evaluates the coordinate expression of the form at `1`
(`Projectivization.trivializationAt_twistDualEquiv`), since
`twistTransition (-k) i j = twistTransition k j i`. Its expression in coordinates is the constant
evaluation map `𝕜 →L[𝕜] 𝕜 → 𝕜` at `1` (`Projectivization.inCoordinates_twistDualEquiv`), so it gives
an analytic diffeomorphism of total spaces (`Projectivization.twistDualDiffeomorph`).

The tensor product fibres `𝒪(a)ₓ ⊗ 𝒪(b)ₓ` are assumed to carry the `𝕜`-module topology, as for the
tensor product bundle in `TauCeti.Geometry.Manifold.VectorBundle.TensorProduct`; opening
`TauCeti.ModuleTopology` provides it.

## Main declarations

* `Projectivization.twistTensorEquiv`: the fibrewise isomorphism `𝒪(a) ⊗ 𝒪(b) ≃ 𝒪(a + b)`.
* `Projectivization.twistTensorDiffeomorph`: the analytic diffeomorphism of total spaces.
* `Projectivization.twistDualEquiv`: the fibrewise isomorphism `𝒪(k)* ≃ 𝒪(-k)`.
* `Projectivization.twistDualDiffeomorph`: the analytic diffeomorphism of total spaces.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 0, §5
  (transition functions of tensor products and duals of vector bundles).
* Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, Section 2.2
  (holomorphic line bundles by cocycles, and the line bundles `𝒪(k)` on projective space).
-/

public noncomputable section

open Bundle Set TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization TensorProduct

namespace Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}

section Tensor

variable (a b : ℤ)
  [∀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜),
    TopologicalSpace ((twistCore a).Fiber x ⊗[𝕜] (twistCore b).Fiber x)]
  [∀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜),
    IsModuleTopology 𝕜 ((twistCore a).Fiber x ⊗[𝕜] (twistCore b).Fiber x)]

/-- **The fibres of `𝒪(a) ⊗ 𝒪(b)` and `𝒪(a + b)`.** At `x`, the tensor product of vectors with
coordinates `c` and `d` in the frames of the preferred chart goes to the vector with coordinate
`c * d` (`Projectivization.twistTensorEquiv_tmul`). -/
def twistTensorEquiv (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    (twistCore a).Fiber x ⊗[𝕜] (twistCore b).Fiber x ≃L[𝕜] (twistCore (a + b)).Fiber x :=
  haveI : IsModuleTopology 𝕜 ((twistCore (𝕜 := 𝕜) (n := n) (a + b)).Fiber x) :=
    inferInstanceAs (IsModuleTopology 𝕜 𝕜)
  -- The fibres of a vector bundle core are its model fibre `𝕜`, by definition.
  (((LinearEquiv.refl 𝕜 ((twistCore a).Fiber x ⊗[𝕜] (twistCore b).Fiber x)).trans
    (TensorProduct.lid 𝕜 𝕜)).trans
      (LinearEquiv.refl 𝕜 ((twistCore (a + b)).Fiber x))).toContinuousLinearEquivOfIsModuleTopology

/-- The isomorphism `𝒪(a) ⊗ 𝒪(b) ≃ 𝒪(a + b)` multiplies the coordinates in the frames of the
preferred chart. -/
@[simp]
theorem twistTensorEquiv_tmul (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (c d : 𝕜) :
    twistTensorEquiv a b x (c ⊗ₜ d) = c * d := by
  simp only [twistTensorEquiv, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
  -- The two identity equivalences only identify the fibres with `𝕜`.
  exact TensorProduct.lid_tmul d c

/-- The inverse isomorphism `𝒪(a + b) ≃ 𝒪(a) ⊗ 𝒪(b)` sends a vector with coordinate `c` in the
frame of the preferred chart to the frame of `𝒪(a)` tensored with the vector of `𝒪(b)` with
coordinate `c`. -/
@[simp]
theorem twistTensorEquiv_symm_apply (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (c : 𝕜) :
    (twistTensorEquiv a b x).symm c = (1 : 𝕜) ⊗ₜ c := by
  simp only [twistTensorEquiv, LinearEquiv.symm_toContinuousLinearEquivOfIsModuleTopology,
    LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
  exact TensorProduct.lid_symm_apply c

/-- **The tensor law in the trivializations of a chart.** Read in the trivializations at `x₀`, the
isomorphism `𝒪(a) ⊗ 𝒪(b) ≃ 𝒪(a + b)` again multiplies the coordinates, since the transition
functions of `𝒪(a + b)` are the products of those of `𝒪(a)` and `𝒪(b)`. -/
theorem trivializationAt_twistTensorEquiv_tmul {x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (a + b)).Fiber x₀).baseSet)
    (c d : 𝕜) :
    (trivializationAt 𝕜 (twistCore (a + b)).Fiber x₀ ⟨x, twistTensorEquiv a b x (c ⊗ₜ d)⟩).2 =
      (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) a).Fiber x₀ ⟨x, c⟩).2 *
        (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) b).Fiber x₀ ⟨x, d⟩).2 := by
  have hx' := mem_affineOpen_twistCore_indexAt (𝕜 := 𝕜) (n := n) (a + b) x
  rw [twistCore_trivializationAt_baseSet] at hx
  simp only [twistCore_indexAt] at hx hx'
  simp only [twistTensorEquiv_tmul, twistCore_trivializationAt_apply_snd, twistCore_indexAt,
    twistTransition_add a b hx' hx]
  ring

variable [CompleteSpace 𝕜]

/-- **The tensor law in coordinates.** In the trivializations of `𝒪(a) ⊗ 𝒪(b)` and `𝒪(a + b)` at
`x₀`, the isomorphism `𝒪(a) ⊗ 𝒪(b) ≃ 𝒪(a + b)` is the constant map `c ⊗ d ↦ c * d` on the model
fibres. -/
theorem inCoordinates_twistTensorEquiv {x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (a + b)).Fiber x₀).baseSet) :
    ContinuousLinearMap.inCoordinates (ProjectiveTensor 𝕜 𝕜 𝕜)
        (fun y ↦ (twistCore a).Fiber y ⊗[𝕜] (twistCore b).Fiber y) 𝕜 (twistCore (a + b)).Fiber
        x₀ x x₀ x (twistTensorEquiv a b x).toContinuousLinearMap =
      ((ProjectiveTensor.lid 𝕜 𝕜 : ProjectiveTensor 𝕜 𝕜 𝕜 ≃ₗᵢ[𝕜] 𝕜) :
        ProjectiveTensor 𝕜 𝕜 𝕜 →L[𝕜] 𝕜) := by
  have hx₁ : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) a).Fiber x₀).baseSet := by
    simpa only [twistCore_trivializationAt_baseSet, twistCore_indexAt] using hx
  have hx₂ : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) b).Fiber x₀).baseSet := by
    simpa only [twistCore_trivializationAt_baseSet, twistCore_indexAt] using hx
  have hx₁₂ : x ∈ (trivializationAt (ProjectiveTensor 𝕜 𝕜 𝕜)
      (fun y ↦ (twistCore (𝕜 := 𝕜) (n := n) a).Fiber y ⊗[𝕜] (twistCore b).Fiber y) x₀).baseSet := by
    rw [tensorProduct_trivializationAt_baseSet]
    exact ⟨hx₁, hx₂⟩
  ext u v
  rw [ContinuousLinearMap.inCoordinates_eq hx₁₂ hx]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    Trivialization.symm_continuousLinearEquivAt_eq, Trivialization.coe_continuousLinearEquivAt_eq,
    Trivialization.symmL_apply _ hx₁₂]
  rw [tensorProduct_trivializationAt_symm_apply_tmul hx₁ hx₂,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) (e := _) hx]
  refine (trivializationAt_twistTensorEquiv_tmul a b hx _ _).trans ?_
  rw [Trivialization.apply_mk_symm _ hx₁, Trivialization.apply_mk_symm _ hx₂]
  simp

/-- **The tensor law is analytic.** The fibrewise isomorphisms `𝒪(a) ⊗ 𝒪(b) ≃ 𝒪(a + b)` form an
analytic section of the Hom bundle; for `𝕜 = ℂ` it is holomorphic. -/
theorem contMDiff_twistTensorEquiv :
    ContMDiff 𝓘(𝕜, Fin n → 𝕜) (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, ProjectiveTensor 𝕜 𝕜 𝕜 →L[𝕜] 𝕜)) ω
      (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 𝕜 𝕜 →L[𝕜] 𝕜)
        (E := fun y ↦ ((twistCore a).Fiber y ⊗[𝕜] (twistCore b).Fiber y) →L[𝕜]
          (twistCore (a + b)).Fiber y)
        x (twistTensorEquiv a b x).toContinuousLinearMap) :=
  contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ((ProjectiveTensor.lid 𝕜 𝕜 : ProjectiveTensor 𝕜 𝕜 𝕜 ≃ₗᵢ[𝕜] 𝕜) :
      ProjectiveTensor 𝕜 𝕜 𝕜 →L[𝕜] 𝕜))
    fun _ _ _ hx ↦ inCoordinates_twistTensorEquiv a b hx

/-- **`𝒪(a) ⊗ 𝒪(b) ≃ 𝒪(a + b)`.** The fibrewise isomorphisms
`Projectivization.twistTensorEquiv` form an analytic diffeomorphism from the total space of
`𝒪(a) ⊗ 𝒪(b)` to that of `𝒪(a + b)`, covering the identity of projective space. For `𝕜 = ℂ` it is
the holomorphic isomorphism `𝒪(a) ⊗ 𝒪(b) ≃ 𝒪(a + b)` of line bundles on `ℂPⁿ`. -/
def twistTensorDiffeomorph :
    TotalSpace (ProjectiveTensor 𝕜 𝕜 𝕜)
        (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦ (twistCore a).Fiber x ⊗[𝕜] (twistCore b).Fiber x)
      ≃ₘ^ω⟮𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, ProjectiveTensor 𝕜 𝕜 𝕜), 𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜)⟯
      TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (a + b)).Fiber :=
  bundleDiffeomorphOfHom (twistTensorEquiv a b) (contMDiff_twistTensorEquiv a b)

@[simp]
theorem twistTensorDiffeomorph_apply
    (p : TotalSpace (ProjectiveTensor 𝕜 𝕜 𝕜)
      (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦ (twistCore a).Fiber x ⊗[𝕜] (twistCore b).Fiber x)) :
    twistTensorDiffeomorph a b p = ⟨p.proj, twistTensorEquiv a b p.proj p.snd⟩ :=
  bundleDiffeomorphOfHom_apply _ _ p

@[simp]
theorem twistTensorDiffeomorph_symm_apply
    (p : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (a + b)).Fiber) :
    (twistTensorDiffeomorph a b).symm p = ⟨p.proj, (twistTensorEquiv a b p.proj).symm p.snd⟩ :=
  bundleDiffeomorphOfHom_symm_apply _ _ p

end Tensor

/-- **Products of homogeneous sections.** Under the isomorphism `𝒪(d) ⊗ 𝒪(e) ≃ 𝒪(d + e)`, the tensor
product of the sections of `𝒪(d)` and `𝒪(e)` defined by polynomials `P` and `Q` is the section of
`𝒪(d + e)` defined by `P * Q`. -/
theorem twistTensorEquiv_homogeneousSection_tmul (d e : ℕ)
    [∀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜),
      TopologicalSpace ((twistCore (d : ℤ)).Fiber x ⊗[𝕜] (twistCore (e : ℤ)).Fiber x)]
    [∀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜),
      IsModuleTopology 𝕜 ((twistCore (d : ℤ)).Fiber x ⊗[𝕜] (twistCore (e : ℤ)).Fiber x)]
    (P Q : MvPolynomial (Fin (n + 1)) 𝕜) (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    twistTensorEquiv d e x
        (homogeneousSection (𝕜 := 𝕜) d P x ⊗ₜ homogeneousSection (𝕜 := 𝕜) e Q x) =
      homogeneousSection (d + e) (P * Q) x := by
  rw [twistTensorEquiv_tmul]
  simp only [homogeneousSection_def, twistCore_indexAt, map_mul, pow_add]
  exact div_mul_div_comm (α := 𝕜) _ _ _ _

section Dual

variable (k : ℤ)

/-- **The fibres of `𝒪(k)*` and `𝒪(-k)`.** At `x`, a linear form `φ` on the fibre of `𝒪(k)` goes to
the vector of `𝒪(-k)` whose coordinate in the frame of the preferred chart is the value `φ 1` of `φ`
on the frame of `𝒪(k)` (`Projectivization.twistDualEquiv_apply`). -/
def twistDualEquiv (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    ((twistCore k).Fiber x →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 x) ≃L[𝕜]
      (twistCore (-k)).Fiber x :=
  -- The fibres of a vector bundle core and of the trivial bundle are `𝕜`, by definition.
  ((ContinuousLinearEquiv.refl 𝕜
      ((twistCore k).Fiber x →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 x)).trans
    (ContinuousLinearMap.toSpanSingletonLIE 𝕜 𝕜).symm.toContinuousLinearEquiv).trans
      (ContinuousLinearEquiv.refl 𝕜 ((twistCore (-k)).Fiber x))

/-- The isomorphism `𝒪(k)* ≃ 𝒪(-k)` evaluates a linear form at the frame of the preferred chart. -/
@[simp]
theorem twistDualEquiv_apply (x : ℙ 𝕜 (Fin (n + 1) → 𝕜))
    (φ : (twistCore k).Fiber x →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 x) :
    twistDualEquiv k x φ = φ (1 : 𝕜) :=
  (rfl)

/-- The inverse isomorphism `𝒪(-k) ≃ 𝒪(k)*` sends a vector with coordinate `c` to the linear form
multiplying coordinates by `c`. -/
@[simp]
theorem twistDualEquiv_symm_apply_apply (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (c d : 𝕜) :
    (twistDualEquiv k x).symm c d = d * c :=
  (rfl)

/-- **The dual law in the trivializations of a chart.** Read in the trivializations at `x₀`, the
isomorphism `𝒪(k)* ≃ 𝒪(-k)` evaluates the coordinate expression of a linear form at `1`, since the
transition functions of `𝒪(-k)` are those of `𝒪(k)` in the opposite direction. -/
theorem trivializationAt_twistDualEquiv {x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (-k)).Fiber x₀).baseSet)
    (φ : (twistCore k).Fiber x →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 x) :
    (trivializationAt 𝕜 (twistCore (-k)).Fiber x₀ ⟨x, twistDualEquiv k x φ⟩).2 =
      (trivializationAt (𝕜 →L[𝕜] 𝕜)
        (fun y ↦ (twistCore k).Fiber y →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 y) x₀
          ⟨x, φ⟩).2 1 := by
  have hxk : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) k).Fiber x₀).baseSet := by
    simpa only [twistCore_trivializationAt_baseSet, twistCore_indexAt] using hx
  simp only [twistCore_trivializationAt_apply_snd, twistDualEquiv_apply]
  rw [hom_trivializationAt, Trivialization.continuousLinearMap_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) (e := _) (mem_univ x)]
  have h : twistTransition (-k) ((twistCore (-k)).indexAt x) ((twistCore (-k)).indexAt x₀) x =
      twistTransition k ((twistCore (𝕜 := 𝕜) (n := n) k).indexAt x₀)
        ((twistCore (𝕜 := 𝕜) (n := n) k).indexAt x) x := by
    simp only [twistCore_indexAt, twistTransition_def, zpow_neg, ← inv_zpow, inv_div]
  -- The trivialization of the trivial bundle is the identity on fibres, and the coordinate change
  -- of `𝒪(k)` is multiplication by its transition function, so both sides agree by linearity of
  -- `φ`. The fibres of `𝒪(k)` and of the trivial bundle are `𝕜` by definition; rewriting under `φ`
  -- would break this identification, so the chain is assembled with `Eq.trans`.
  exact (congrArg (· * φ (1 : 𝕜)) h).trans ((φ.map_smul _ (1 : 𝕜)).symm.trans
    ((congrArg (fun y : 𝕜 ↦ φ y) (twistCore_coordChange_apply k _ _ x 1).symm).trans
      (congrArg (fun L : 𝕜 →L[𝕜] (twistCore k).Fiber x ↦ φ (L 1))
        (VectorBundleCore.trivializationAt_symmL _ hxk).symm)))

/-- **The dual law in coordinates.** In the trivializations of `𝒪(k)*` and `𝒪(-k)` at `x₀`, the
isomorphism `𝒪(k)* ≃ 𝒪(-k)` is the constant map `ψ ↦ ψ 1` on the model fibres. -/
theorem inCoordinates_twistDualEquiv {x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (-k)).Fiber x₀).baseSet) :
    ContinuousLinearMap.inCoordinates (𝕜 →L[𝕜] 𝕜)
        (fun y ↦ (twistCore k).Fiber y →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 y) 𝕜
        (twistCore (-k)).Fiber x₀ x x₀ x (twistDualEquiv k x).toContinuousLinearMap =
      ((ContinuousLinearMap.toSpanSingletonLIE 𝕜 𝕜).symm.toContinuousLinearEquiv :
        (𝕜 →L[𝕜] 𝕜) →L[𝕜] 𝕜) := by
  have hxk : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) k).Fiber x₀).baseSet := by
    simpa only [twistCore_trivializationAt_baseSet, twistCore_indexAt] using hx
  have hxd : x ∈ (trivializationAt (𝕜 →L[𝕜] 𝕜)
      (fun y ↦ (twistCore (𝕜 := 𝕜) (n := n) k).Fiber y →L[𝕜]
        Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 y) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hxk, mem_univ _⟩
  ext ψ
  rw [ContinuousLinearMap.inCoordinates_eq hxd hx]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    Trivialization.symm_continuousLinearEquivAt_eq, Trivialization.coe_continuousLinearEquivAt_eq]
  rw [Trivialization.symmL_apply _ hxd,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) (e := _) hx,
    trivializationAt_twistDualEquiv k hx, Trivialization.apply_mk_symm _ hxd]
  simp

/-- **The dual law is analytic.** The fibrewise isomorphisms `𝒪(k)* ≃ 𝒪(-k)` form an analytic
section of the Hom bundle; for `𝕜 = ℂ` it is holomorphic. -/
theorem contMDiff_twistDualEquiv :
    ContMDiff 𝓘(𝕜, Fin n → 𝕜) (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, (𝕜 →L[𝕜] 𝕜) →L[𝕜] 𝕜)) ω
      (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦ TotalSpace.mk' ((𝕜 →L[𝕜] 𝕜) →L[𝕜] 𝕜)
        (E := fun y ↦ ((twistCore k).Fiber y →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 y) →L[𝕜]
          (twistCore (-k)).Fiber y)
        x (twistDualEquiv k x).toContinuousLinearMap) :=
  contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ((ContinuousLinearMap.toSpanSingletonLIE 𝕜 𝕜).symm.toContinuousLinearEquiv :
      (𝕜 →L[𝕜] 𝕜) →L[𝕜] 𝕜))
    fun _ _ _ hx ↦ inCoordinates_twistDualEquiv k hx

variable [CompleteSpace 𝕜]

/-- **`𝒪(k)* ≃ 𝒪(-k)`.** The fibrewise isomorphisms `Projectivization.twistDualEquiv` form an
analytic diffeomorphism from the total space of the dual `𝒪(k)*` of `𝒪(k)` to that of `𝒪(-k)`,
covering the identity of projective space. For `𝕜 = ℂ` it is the holomorphic isomorphism
`𝒪(k)* ≃ 𝒪(-k)` of line bundles on `ℂPⁿ`. -/
def twistDualDiffeomorph :
    TotalSpace (𝕜 →L[𝕜] 𝕜)
        (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦
          (twistCore k).Fiber x →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 x)
      ≃ₘ^ω⟮𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, 𝕜 →L[𝕜] 𝕜), 𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜)⟯
      TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (-k)).Fiber :=
  bundleDiffeomorphOfHom (twistDualEquiv k) (contMDiff_twistDualEquiv k)

@[simp]
theorem twistDualDiffeomorph_apply
    (p : TotalSpace (𝕜 →L[𝕜] 𝕜) (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦
      (twistCore k).Fiber x →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 x)) :
    twistDualDiffeomorph k p = ⟨p.proj, twistDualEquiv k p.proj p.snd⟩ :=
  bundleDiffeomorphOfHom_apply _ _ p

@[simp]
theorem twistDualDiffeomorph_symm_apply
    (p : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (-k)).Fiber) :
    (twistDualDiffeomorph k).symm p = ⟨p.proj, (twistDualEquiv k p.proj).symm p.snd⟩ :=
  bundleDiffeomorphOfHom_symm_apply _ _ p

end Dual

end Projectivization
