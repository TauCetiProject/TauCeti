/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.Isotypic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.HigherOrder.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SectionMap.Representation
public import TauCeti.RepresentationTheory.Continuous.Subrepresentation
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

* `TauCeti.zeroOneSobolevSections.representation`: the action on Sobolev `(0,1)`-forms.
* `TauCeti.IsRealCauchyRiemannOperator.sobolevIntertwiningMap`: the realization of an equivariant
  Cauchy–Riemann operator, as a continuous intertwining map.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.isFredholm_isotypicMap_sobolevIntertwiningMap`: the isotypic
  blocks are Fredholm.
* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevSuccL_eq_sum_isotypicMap`: their indices add up
  to the index of the operator.
* `TauCeti.IsRealCauchyRiemannOperator.isFredholm_restrictEigenspace_sobolevIntertwiningMap`,
  `TauCeti.IsRealCauchyRiemannOperator.index_sobolevSuccL_eq_index_restrictEigenspace_add`: for an
  element of order two, the same for the restrictions to invariant and to anti-invariant elements.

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

/-! ### The action on Sobolev `(0,1)`-forms -/

section ZeroOne

variable (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- **Group actions on Sobolev `(0,1)`-forms.** The action on `W^{k,p}(M, Λ^{0,1} ⊗ V)` induced by
an action of `Γ` on `V`-valued one-forms by smooth maps of sections which preserve the type `(0,1)`:
the restriction of the action on Sobolev one-forms (`TauCeti.SobolevSection.representation`). -/
def zeroOneSobolevSections.representation :
    ContRepresentation ℝ Γ (zeroOneSobolevSections A μ p k) :=
  (SobolevSection.representation A.tangentHom hρ' μ p k).subrepresentation _ fun g w hw ↦ by
    obtain ⟨θ, hθ, hwθ⟩ := SobolevSection.exists_isZeroOneForm_represents ⟨w, hw⟩
    exact mem_zeroOneSobolevSections_of_isZeroOneForm
      (SobolevSection.Represents.representation hwθ g) (h01 g θ hθ)

/-- The one-form underlying the image of a Sobolev `(0,1)`-form under the action of `g`. -/
@[simp]
theorem zeroOneSobolevSections.coe_representation_apply (g : Γ)
    (w : zeroOneSobolevSections A μ p k) :
    (representation A hρ' h01 μ p k g w : SobolevSection A.tangentHom μ p k) =
      SobolevSection.representation A.tangentHom hρ' μ p k g w :=
  ContRepresentation.coe_subrepresentation_apply g w

end ZeroOne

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
  -- On smooth sections the realization is represented by `D`.
  have key (t : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯) {w : SobolevSection A μ p (k + 1)} (hw : w.Represents t) :
      SobolevSection.Represents (A := A.tangentHom)
        (hD.sobolevSuccL A hDs μ p k w : SobolevSection A.tangentHom μ p k) (D t) := by
    intro i
    have h := chartValueL_sobolevSuccL_ofContMDiffSection_ae A hD hDs μ p k
      (ContMDiffSection.ofLE ENat.LEInfty.out t) i
    have hμ : μ.restrict (A.image i : Set ℂ) = μ.restrict (A.tangentHom.image i : Set ℂ) :=
      congrArg (fun U : TopologicalSpace.Opens ℂ ↦ μ.restrict (U : Set ℂ))
        (A.image_tangentHom i).symm
    simp only [hμ, ContMDiffSection.coe_ofLE] at h
    rwa [SobolevSection.eq_of_ae_eq_coord hw (fun j ↦ ?_)]
    simpa only [ContMDiffSection.coe_ofLE] using
      SobolevSection.chartValueL_ofContMDiffSection_ae A μ p (k + 1)
        (ContMDiffSection.ofLE ENat.LEInfty.out t) j
  refine (SobolevSection.denseRange_ofContMDiffSection_comp_ofLE A μ p (k + 1) hp).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun s ↦ Subtype.ext ?_
  have hs : SobolevSection.Represents (((SobolevSection.ofContMDiffSection A μ p (k + 1)).comp
      (ContMDiffSection.ofLE (I := 𝓘(ℝ, ℂ)) (F := F) (V := V) ENat.LEInfty.out)) s) s := fun j ↦ by
    simpa only [LinearMap.comp_apply, ContMDiffSection.coe_ofLE] using
      SobolevSection.chartValueL_ofContMDiffSection_ae A μ p (k + 1)
        (ContMDiffSection.ofLE ENat.LEInfty.out s) j
  rw [zeroOneSobolevSections.coe_representation_apply, eq_comm,
    SobolevSection.representation_apply_eq_iff (key s hs), ← hDρ]
  exact key ⟨ρ g s, (hρ g).contMDiff_apply s⟩ (SobolevSection.Represents.representation hs g)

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
  ContIntertwiningMap.index_eq_sum_isotypicMap hσ
    (T := sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ volume hp_top k)
    (isFredholm_sobolevSuccL A hD hDs hp hp_top k)

end Isotypic

/-! ### Splitting by an involution -/

section Involution

/-- The additive group structure on an eigenspace of an operator on Sobolev sections, which
unification does not find in the statements below. -/
local instance instAddCommGroupEigenspaceSobolevSection {A : FiniteBundleAtlas ℂ M F V}
    {μ : Measure ℂ} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
    (f : Module.End ℝ (SobolevSection A μ p k)) (c : ℝ) :
    AddCommGroup (Module.End.eigenspace f c) :=
  Submodule.addCommGroup _

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) {g : Γ} (hg : g * g = 1)

include hp hg

/-- **The blocks of an involution are Fredholm.** If `g * g = 1`, such as for the deck involution of
a double cover, then the realization `W^{k+1,p} → W^{k,p}`, `1 < p < ∞`, of an equivariant smooth
real Cauchy–Riemann operator restricts to Fredholm operators `D_+` and `D_-` between the spaces of
invariant sections and forms, `g w = w`, and of anti-invariant ones, `g w = -w`. -/
theorem isFredholm_restrictEigenspace_sobolevIntertwiningMap :
    letI T := sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ volume hp_top k
    (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) 1).IsFredholm ∧
      (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) (-1)).IsFredholm :=
  ContIntertwiningMap.isFredholm_restrictEigenspace
    (T := sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ volume hp_top k)
    (isFredholm_sobolevSuccL A hD hDs hp hp_top k) hg

/-- **The index splits along an involution**: `ind D = ind D_+ + ind D_-`, for the restrictions of
an equivariant smooth real Cauchy–Riemann operator to the invariant and to the anti-invariant
sections and forms of an element `g` with `g * g = 1`. -/
theorem index_sobolevSuccL_eq_index_restrictEigenspace_add :
    letI T := sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ volume hp_top k
    (hD.sobolevSuccL A hDs volume p k).index =
      (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) 1).index +
        (T.toContinuousLinearMap.restrictEigenspace (T.isIntertwining' g) (-1)).index :=
  ContIntertwiningMap.index_eq_index_restrictEigenspace_add
    (T := sobolevIntertwiningMap A hρ hρ' h01 hD hDs hDρ volume hp_top k)
    (isFredholm_sobolevSuccL A hD hDs hp hp_top k) hg

end Involution

end IsRealCauchyRiemannOperator

end TauCeti
