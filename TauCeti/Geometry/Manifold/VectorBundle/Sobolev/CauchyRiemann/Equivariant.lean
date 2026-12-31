/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Isotypic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Representation
import Mathlib.RepresentationTheory.Maschke
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Fredholm
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density

/-!
# Equivariant Cauchy–Riemann operators and their isotypic blocks

Let a group `Γ` act on a closed Riemann surface `M`, on the sections of a complex vector bundle
`V → M` by smooth maps of sections `ρ g`, and on `V`-valued one-forms by smooth maps of sections
`ρ' g` which preserve the type `(0,1)`. Then `Γ` acts on the Sobolev spaces of sections and of
`(0,1)`-forms (`TauCeti.SobolevSection.representation`,
`TauCeti.zeroOneSobolevSections.representation`). A smooth real Cauchy–Riemann operator `D` with
`D (ρ g s) = ρ' g (D s)` for smooth sections `s` is equivariant on every Sobolev space: its
realization `W^{k+1,p} → W^{k,p}`, `1 ≤ p < ∞`, is a continuous intertwining map
(`TauCeti.IsRealCauchyRiemannOperator.sobolevIntertwiningMap`), since smooth sections are dense.

For a finite group `Γ`, the isotypic components of the two real representations are closed
(`ContRepresentation.isClosed_isotypicComponent`), the realization is block diagonal with respect to
the isotypic decompositions (`ContIntertwiningMap.isotypicEquivPi_apply_eq_piMap`), and for
`1 < p < ∞` each block is Fredholm and the indices of the blocks add up to the index of `D`.

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.sobolevIntertwiningMap`: the realization of an equivariant
  Cauchy–Riemann operator, as a continuous intertwining map.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.isFredholm_isotypicMap_sobolevIntertwiningMap`: the isotypic
  blocks are Fredholm.
* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevSuccL_eq_sum_isotypicMap`: their indices add up
  to the index of the operator.
* `TauCeti.IsRealCauchyRiemannOperator.isFredholm_restrictEigenspace_sobolevIntertwiningMap`,
  `TauCeti.IsRealCauchyRiemannOperator.index_sobolevSuccL_eq_index_restrictEigenspace_add`: for an
  element `g` with `g * g = 1`, the same for the restrictions to invariant and to anti-invariant
  elements.

## References

* C. Wendl, *Transversality and super-rigidity for multiply covered holomorphic curves*, Ann. of
  Math. 198 (2023), §3 (numbering of arXiv:1609.09867v7).
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealSobolevEquivariant : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  {Γ : Type*} [Group Γ] [MulAction Γ M] [ContMDiffConstSMul 𝓘(ℝ, ℂ) ∞ Γ M]
  (A : FiniteBundleAtlas ℂ M F V)
  {ρ : Representation ℝ Γ (∀ x, V x)}
  (hρ : ∀ g, IsSmoothSectionMap ℂ F F (fun x : M ↦ g⁻¹ • x) (ρ g))
  {ρ' : Representation ℝ Γ (∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x)}
  (hρ' : ∀ g, IsSmoothSectionMap ℂ (ℂ →L[ℝ] F) (ℂ →L[ℝ] F) (fun x : M ↦ g⁻¹ • x) (ρ' g))
  (h01 : ∀ g θ, (∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (θ x)) →
    ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (ρ' g θ x))

namespace IsRealCauchyRiemannOperator

variable {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  (hDρ : ∀ (g : Γ) (s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯), D (ρ g s) = ρ' g (D s))

section Intertwining

variable (μ : Measure ℂ) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (k : ℕ)

include hDρ hp in
/-- **An equivariant Cauchy–Riemann operator is equivariant on Sobolev spaces.** If
`D (ρ g s) = ρ' g (D s)` for all smooth sections `s`, then the realization `W^{k+1,p} → W^{k,p}` of
`D`, `1 ≤ p < ∞`, commutes with the actions of `g`. -/
theorem sobolevSuccL_representation (g : Γ) (w : SobolevSection A μ p (k + 1)) :
    hD.sobolevSuccL A hDs μ p k (SobolevSection.representation A hρ μ p (k + 1) g w) =
      zeroOneSobolevSections.representation A hρ' h01 μ p k g (hD.sobolevSuccL A hDs μ p k w) := by
  refine (SobolevSection.denseRange_ofContMDiffSection_comp_ofLE A μ p (k + 1) hp).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun s ↦ Subtype.ext ?_
  have hs : SobolevSection.Represents (((SobolevSection.ofContMDiffSection A μ p (k + 1)).comp
      (ContMDiffSection.ofLE (I := 𝓘(ℝ, ℂ)) (F := F) (V := V) ENat.LEInfty.out)) s) s :=
    SobolevSection.represents_ofContMDiffSection_ofLE A μ p ENat.LEInfty.out s
  rw [zeroOneSobolevSections.coe_representation_apply, eq_comm,
    SobolevSection.representation_apply_eq_iff
      (represents_sobolevSuccL A hD hDs μ p k ENat.LEInfty.out s hs), ← hDρ]
  exact represents_sobolevSuccL A hD hDs μ p k ENat.LEInfty.out
    ⟨ρ g s, (hρ g).contMDiff_apply s⟩ (SobolevSection.Represents.representation hs g)

/-- **The realization of an equivariant Cauchy–Riemann operator as an intertwining map.** The
realization `W^{k+1,p} → W^{k,p}`, `1 ≤ p < ∞`, of a smooth real Cauchy–Riemann operator `D` with
`D (ρ g s) = ρ' g (D s)`, as a continuous intertwining map between the actions on Sobolev sections
and on Sobolev `(0,1)`-forms. -/
def sobolevIntertwiningMap :
    ContIntertwiningMap (SobolevSection.representation A hρ μ p (k + 1))
      (zeroOneSobolevSections.representation A hρ' h01 μ p k) where
  toContinuousLinearMap := hD.sobolevSuccL A hDs μ p k
  isIntertwining' g := ContinuousLinearMap.ext fun w ↦
    sobolevSuccL_representation A hρ hρ' h01 hD hDs hDρ μ hp k g w

/-- The continuous linear map underlying `sobolevIntertwiningMap` is the realization of `D`. -/
@[simp]
theorem toContinuousLinearMap_sobolevIntertwiningMap :
    (sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ μ hp k).toContinuousLinearMap =
      hD.sobolevSuccL A hDs μ p k :=
  (rfl)

@[simp]
theorem sobolevIntertwiningMap_apply (w : SobolevSection A μ p (k + 1)) :
    sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ μ hp k w = hD.sobolevSuccL A hDs μ p k w :=
  (rfl)

end Intertwining

/-! ### The isotypic blocks -/

section Isotypic

variable [Finite Γ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
  (hp_top : p ≠ ⊤) (k : ℕ)

include hp

/-- **The isotypic blocks of an equivariant Cauchy–Riemann operator are Fredholm.** For a finite
group `Γ`, a real irreducible representation `σ` and `1 < p < ∞`, the realization
`W^{k+1,p} → W^{k,p}` of an equivariant smooth real Cauchy–Riemann operator restricts to a Fredholm
operator between the `σ`-isotypic components. -/
theorem isFredholm_isotypicMap_sobolevIntertwiningMap {W : Type*} [AddCommGroup W] [Module ℝ W]
    (σ : Representation ℝ Γ W) [σ.IsIrreducible] :
    letI X := SobolevSection.representation A hρ volume p (k + 1)
    letI : AddCommGroup (X.toRepresentation.isotypicComponent σ) := Submodule.addCommGroup _
    ((sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ volume hp_top k).isotypicMap σ).IsFredholm :=
  ContIntertwiningMap.isFredholm_isotypicMap (isFredholm_sobolevSuccL A hD hDs hp hp_top k) σ

/-- **The indices of the isotypic blocks add up to the index of the operator.** For a finite group
`Γ`, a complete family `σ i` of real irreducible representations and `1 < p < ∞`, the index of the
realization `W^{k+1,p} → W^{k,p}` of an equivariant smooth real Cauchy–Riemann operator is the sum
of the indices of its restrictions to the isotypic components. -/
theorem index_sobolevSuccL_eq_sum_isotypicMap {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)] {σ : ∀ i, Representation ℝ Γ (W i)}
    (hσ : Representation.IsCompleteIrreducibleFamily σ) :
    (hD.sobolevSuccL A hDs volume p k).index =
      ∑ i, ((sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ volume hp_top k).isotypicMap
        (σ i)).index :=
  ContIntertwiningMap.index_eq_sum_isotypicMap_of_isFredholm hσ
    (T := sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ volume hp_top k)
    (isFredholm_sobolevSuccL A hD hDs hp hp_top k)

end Isotypic

/-! ### Splitting by an involution -/

section Involution

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) {g : Γ} (hg : g * g = 1)

include hp hg

/-- **The blocks of an involution are Fredholm.** If `g * g = 1`, such as for the deck involution of
a double cover, then the realization `W^{k+1,p} → W^{k,p}`, `1 < p < ∞`, of an equivariant smooth
real Cauchy–Riemann operator restricts to Fredholm operators `D_+` and `D_-` between the spaces of
invariant sections and forms, `g w = w`, and of anti-invariant ones, `g w = -w`. -/
theorem isFredholm_restrictEigenspace_sobolevIntertwiningMap :
    -- `Submodule.addCommGroup` on eigenspaces, given directly: under the local bundle instances
    -- above, instance search for it fails or exceeds the default budget.
    letI {X : Type} [AddCommGroup X] [Module ℝ X] (f : Module.End ℝ X) (c : ℝ) :
      AddCommGroup (f.eigenspace c) := Submodule.addCommGroup _
    letI T := sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ volume hp_top k
    (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) 1).IsFredholm ∧
      (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) (-1)).IsFredholm :=
  ContIntertwiningMap.isFredholm_restrictEigenspace
    (T := sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ volume hp_top k)
    (isFredholm_sobolevSuccL A hD hDs hp hp_top k) hg

/-- **The index splits along an involution**: `ind D = ind D_+ + ind D_-`, for the realization
`W^{k+1,p} → W^{k,p}`, `1 < p < ∞`, of an equivariant smooth real Cauchy–Riemann operator and its
restrictions to the invariant and to the anti-invariant sections and forms of an element `g` with
`g * g = 1`. -/
theorem index_sobolevSuccL_eq_index_restrictEigenspace_add :
    -- `Submodule.addCommGroup` on eigenspaces, given directly: under the local bundle instances
    -- above, instance search for it fails or exceeds the default budget.
    letI {X : Type} [AddCommGroup X] [Module ℝ X] (f : Module.End ℝ X) (c : ℝ) :
      AddCommGroup (f.eigenspace c) := Submodule.addCommGroup _
    letI T := sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ volume hp_top k
    (hD.sobolevSuccL A hDs volume p k).index =
      (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) 1).index +
        (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) (-1)).index :=
  ContIntertwiningMap.index_eq_index_restrictEigenspace_add_of_isFredholm
    (T := sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ volume hp_top k)
    (isFredholm_sobolevSuccL A hD hDs hp hp_top k) hg

end Involution

end IsRealCauchyRiemannOperator

end TauCeti
