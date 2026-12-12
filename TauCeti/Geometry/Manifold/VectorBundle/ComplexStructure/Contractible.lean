/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Cayley
public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Polar
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Tame and compatible complex structures on a symplectic vector bundle form contractible spaces

Let `V → B` be a smooth real vector bundle of finite rank over a manifold, carrying a field `σ` of
symplectic forms on its fibres, and let `n ≤ ∞`. A `C^n` *complex structure tamed by `σ`* on `V`
is a `C^n` section `S` of the endomorphism bundle `End(V)` which is a continuous complex structure
(`TauCeti.Bundle.ContinuousComplexStructure`) tamed by `σ` on every fibre; it is *compatible with
`σ`* when it is compatible on every fibre. These form the subsets
`TauCeti.Bundle.tameComplexStructures n σ` and `TauCeti.Bundle.compatibleComplexStructures n σ`
of the space of `C^n` sections of `End(V)`, which carries the compact derivative topology
`ContMDiffSection.frameTopology` of a covering frame system.

Fix a `C^n` complex structure `J₀` compatible with `σ`. The Cayley path
`TauCeti.Bundle.ContinuousComplexStructure.cayleyPath` from `J₀` to a tame `J` consists of tame
`C^n` complex structures, depends continuously on the time and on `J` in this topology, and is
constant when `J = J₀`. Running it backwards therefore deforms the space of tame `C^n` complex
structures onto `J₀`, keeping `J₀` fixed
(`TauCeti.Bundle.tameCayleyContraction`): at time `t` the deformation sends `J` to the Cayley path
from `J₀` to `J` at time `1 - t` (`TauCeti.Bundle.coe_tameCayleyContraction_apply`), whose linear
Cayley coordinate at `J₀` is `β (1 - t)` times that of `J` at every point, with
`β = smoothTransition`
(`TauCeti.Bundle.ContinuousComplexStructure.cayley_almostComplexStructureAt_cayleyPath`). Since
the Cayley path between compatible structures stays compatible, the deformation restricts to the
compatible structures (`TauCeti.Bundle.compatibleCayleyContraction`).

When `σ` is a smooth field over a Hausdorff σ-compact manifold, a smooth compatible complex
structure exists (`TauCeti.Bundle.exists_compatible_contMDiff`), so the spaces of tame and of
compatible `C^n` complex structures on `V` are contractible
(`TauCeti.Bundle.contractibleSpace_tameComplexStructures_frameTopology`,
`TauCeti.Bundle.contractibleSpace_compatibleComplexStructures_frameTopology`). This is the bundle
version of the contractibility of the spaces of tame and compatible almost complex structures on a
symplectic manifold
(`TauCeti.ContMDiffAlmostComplexStructure.contractibleSpace_compatible_frameTopology`), for bundles
which are not tangent bundles, such as the vertical bundle of a symplectic mapping torus.

The Cayley path is constant at every point where its endpoints agree
(`TauCeti.Bundle.ContinuousComplexStructure.cayleyPath_apply_of_apply_eq`), so the contraction
centred at `J₀` keeps the values of `J` wherever `J` agrees with `J₀`
(`TauCeti.Bundle.tameCayleyContraction_apply_of_apply_eq`). Hence, for any set `A ⊆ B`, the tame
and the compatible `C^n` complex structures agreeing on `A` with a given compatible `S₀` form
contractible spaces, with no σ-compactness needed since `S₀` is the centre
(`TauCeti.Bundle.contractibleSpace_tameComplexStructures_eqOn_frameTopology`,
`TauCeti.Bundle.contractibleSpace_compatibleComplexStructures_eqOn_frameTopology`): the extensions
of compatible data prescribed on a region form a contractible space.

## Main definitions

* `TauCeti.Bundle.tameComplexStructures n σ`, `TauCeti.Bundle.compatibleComplexStructures n σ`:
  the `C^n` sections of `End(V)` which are complex structures tamed by, respectively compatible
  with, `σ`.
* `TauCeti.Bundle.tameCayleyContraction`: for a compatible `J₀`, the deformation of the tame `C^n`
  complex structures onto `J₀`, as a homotopy relative to `{J₀}`.
* `TauCeti.Bundle.compatibleCayleyContraction`: its restriction to the compatible structures.

## Main results

* `TauCeti.Bundle.coe_tameCayleyContraction_apply`: at time `t` the deformation is the Cayley path
  from `J₀` to `J` at time `1 - t`.
* `TauCeti.Bundle.tameCayleyContraction_apply_of_eq`: at a point where `J` agrees with `J₀`, the
  deformation keeps the value of `J₀`.
* `TauCeti.Bundle.contractibleSpace_tameComplexStructures_frameTopology`,
  `TauCeti.Bundle.contractibleSpace_compatibleComplexStructures_frameTopology`: the spaces of tame
  and of compatible `C^n` complex structures on a smooth symplectic vector bundle over a Hausdorff
  σ-compact manifold are contractible.
* `TauCeti.Bundle.contractibleSpace_tameComplexStructures_eqOn_frameTopology`,
  `TauCeti.Bundle.contractibleSpace_compatibleComplexStructures_eqOn_frameTopology`: the tame and
  the compatible `C^n` complex structures agreeing with a compatible `S₀` on a set `A` form
  contractible spaces.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.6 (the spaces of compatible and of tame complex structures on
  a symplectic vector bundle are contractible).
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.Bundle

variable {B : Type*} [TopologicalSpace B]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B] {n : ℕ∞}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

variable (IB F) in
/-- The `C^n` sections of the endomorphism bundle of `V` which are complex structures tamed by the
field `σ` of symplectic forms: those equal to a continuous complex structure on `V` tamed by
`σ b` on every fibre. -/
def tameComplexStructures (n : ℕ∞) (σ : ∀ b, SymplecticForm (V b)) :
    Set Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯ :=
  {S | ∃ J : ContinuousComplexStructure F V, (∀ b, S b = J b) ∧
    ∀ b, (σ b).Tames (J.almostComplexStructureAt b)}

variable (IB F) in
/-- The `C^n` sections of the endomorphism bundle of `V` which are complex structures compatible
with the field `σ` of symplectic forms: those equal to a continuous complex structure on `V`
compatible with `σ b` on every fibre. -/
def compatibleComplexStructures (n : ℕ∞) (σ : ∀ b, SymplecticForm (V b)) :
    Set Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯ :=
  {S | ∃ J : ContinuousComplexStructure F V, (∀ b, S b = J b) ∧
    ∀ b, (σ b).Compatible (J.almostComplexStructureAt b)}

variable {σ : ∀ b, SymplecticForm (V b)}

/-- The defining characterization of the tame `C^n` complex structures. -/
theorem mem_tameComplexStructures_iff {S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯} :
    S ∈ tameComplexStructures IB F n σ ↔ ∃ J : ContinuousComplexStructure F V,
      (∀ b, S b = J b) ∧ ∀ b, (σ b).Tames (J.almostComplexStructureAt b) :=
  Iff.rfl

/-- The defining characterization of the compatible `C^n` complex structures. -/
theorem mem_compatibleComplexStructures_iff {S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯} :
    S ∈ compatibleComplexStructures IB F n σ ↔ ∃ J : ContinuousComplexStructure F V,
      (∀ b, S b = J b) ∧ ∀ b, (σ b).Compatible (J.almostComplexStructureAt b) :=
  Iff.rfl

/-- A `C^n` section equal to a continuous complex structure tamed by `σ` is a tame `C^n` complex
structure. -/
theorem mem_tameComplexStructures {S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯}
    {J : ContinuousComplexStructure F V} (hS : ∀ b, S b = J b)
    (hJ : ∀ b, (σ b).Tames (J.almostComplexStructureAt b)) :
    S ∈ tameComplexStructures IB F n σ :=
  ⟨J, hS, hJ⟩

/-- A `C^n` section equal to a continuous complex structure compatible with `σ` is a compatible
`C^n` complex structure. -/
theorem mem_compatibleComplexStructures {S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯}
    {J : ContinuousComplexStructure F V} (hS : ∀ b, S b = J b)
    (hJ : ∀ b, (σ b).Compatible (J.almostComplexStructureAt b)) :
    S ∈ compatibleComplexStructures IB F n σ :=
  ⟨J, hS, hJ⟩

/-- A `C^n` section equal to a continuous complex structure compatible with `σ` is a tame `C^n`
complex structure. -/
theorem mem_tameComplexStructures_of_compatible {S₀ : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯}
    {J₀ : ContinuousComplexStructure F V} (hS₀ : ∀ b, S₀ b = J₀ b)
    (h₀ : ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b)) :
    S₀ ∈ tameComplexStructures IB F n σ :=
  mem_tameComplexStructures hS₀ fun b ↦ (h₀ b).tames

/-- Compatible complex structures are tame. -/
theorem compatibleComplexStructures_subset_tameComplexStructures :
    compatibleComplexStructures IB F n σ ⊆ tameComplexStructures IB F n σ :=
  fun _ ⟨J, hS, hJ⟩ ↦ ⟨J, hS, fun b ↦ (hJ b).tames⟩

/-- The continuous complex structure on `V` given by a tame `C^n` complex structure. -/
def tameComplexStructures.complexStructure (S : tameComplexStructures IB F n σ) :
    ContinuousComplexStructure F V :=
  (mem_tameComplexStructures_iff.1 S.property).choose

/-- A tame `C^n` complex structure is its continuous complex structure. -/
theorem tameComplexStructures.apply_eq (S : tameComplexStructures IB F n σ) (b : B) :
    (S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b =
      tameComplexStructures.complexStructure S b :=
  (mem_tameComplexStructures_iff.1 S.property).choose_spec.1 b

/-- The continuous complex structure of a tame `C^n` complex structure is tamed by `σ`. -/
theorem tameComplexStructures.tames (S : tameComplexStructures IB F n σ) (b : B) :
    (σ b).Tames ((tameComplexStructures.complexStructure S).almostComplexStructureAt b) :=
  (mem_tameComplexStructures_iff.1 S.property).choose_spec.2 b

/-- The continuous complex structure of a tame `C^n` complex structure `S` is the continuous
complex structure equal to `S`. -/
theorem tameComplexStructures.complexStructure_eq (S : tameComplexStructures IB F n σ)
    {J : ContinuousComplexStructure F V}
    (hSJ : ∀ b, (S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = J b) :
    tameComplexStructures.complexStructure S = J :=
  ContinuousComplexStructure.coe_injective <| funext fun b ↦
    (tameComplexStructures.apply_eq S b).symm.trans (hSJ b)

/-- The continuous complex structure of a tame `C^n` complex structure which is compatible with
`σ` is compatible with `σ`. -/
theorem tameComplexStructures.compatible_of_mem (S : tameComplexStructures IB F n σ)
    (hS : (S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) ∈
      compatibleComplexStructures IB F n σ) (b : B) :
    (σ b).Compatible ((tameComplexStructures.complexStructure S).almostComplexStructureAt b) := by
  obtain ⟨J, hSJ, hJ⟩ := hS
  rw [tameComplexStructures.complexStructure_eq S hSJ]
  exact hJ b

section Contraction

variable [FiniteDimensional ℝ F]
  {S₀ : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯} {J₀ : ContinuousComplexStructure F V}

/-- The Cayley path from a compatible `C^n` complex structure to a tame `C^n` complex structure, at
each time, as a `C^n` section of the endomorphism bundle. -/
def cayleyPathSection (hS₀ : ∀ b, S₀ b = J₀ b)
    (h₀ : ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b))
    (S : tameComplexStructures IB F n σ) (t : ℝ) : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯ where
  toFun := ContinuousComplexStructure.cayleyPath h₀ (tameComplexStructures.tames S) t
  contMDiff_toFun := ContinuousComplexStructure.contMDiff_cayleyPath_apply h₀ _
    (S₀.contMDiff.congr fun b ↦ by rw [hS₀ b])
    ((S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯).contMDiff.congr fun b ↦ by
      rw [tameComplexStructures.apply_eq S b]) t

/-- The value of the Cayley path section is the Cayley path. -/
@[simp]
theorem cayleyPathSection_apply (hS₀ : ∀ b, S₀ b = J₀ b)
    (h₀ : ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b))
    (S : tameComplexStructures IB F n σ) (t : ℝ) (b : B) :
    cayleyPathSection hS₀ h₀ S t b =
      ContinuousComplexStructure.cayleyPath h₀ (tameComplexStructures.tames S) t b :=
  (rfl)

/-- The value of the Cayley path section at `b` only depends on the values of `J₀` and of the
target section at `b`: it is the Cayley path from `J₀` to any continuous complex structure `J`
tamed by `σ` and equal to the target section. -/
theorem cayleyPathSection_apply_eq (hS₀ : ∀ b, S₀ b = J₀ b)
    (h₀ : ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b))
    (S : tameComplexStructures IB F n σ) {J : ContinuousComplexStructure F V}
    (hJ : ∀ b, (σ b).Tames (J.almostComplexStructureAt b))
    (hSJ : ∀ b, (S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = J b) (t : ℝ) (b : B) :
    cayleyPathSection hS₀ h₀ S t b = ContinuousComplexStructure.cayleyPath h₀ hJ t b := by
  obtain rfl := tameComplexStructures.complexStructure_eq S hSJ
  rfl

/-- The Cayley path sections are tame complex structures. -/
theorem cayleyPathSection_mem (hS₀ : ∀ b, S₀ b = J₀ b)
    (h₀ : ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b))
    (S : tameComplexStructures IB F n σ) (t : ℝ) :
    cayleyPathSection hS₀ h₀ S t ∈ tameComplexStructures IB F n σ :=
  mem_tameComplexStructures (fun _ ↦ rfl) (ContinuousComplexStructure.tames_cayleyPath h₀ _ t)

variable (hS₀ : ∀ b, S₀ b = J₀ b) (h₀ : ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b))

/-- At time `1` the Cayley path section is the target section. -/
@[simp]
theorem cayleyPathSection_one (S : tameComplexStructures IB F n σ) :
    cayleyPathSection hS₀ h₀ S 1 = S :=
  ContMDiffSection.ext fun b ↦ by
    rw [cayleyPathSection_apply, ContinuousComplexStructure.cayleyPath_of_one_le _ _ le_rfl,
      tameComplexStructures.apply_eq S b]

/-- At time `0` the Cayley path section is `J₀`. -/
@[simp]
theorem cayleyPathSection_zero (S : tameComplexStructures IB F n σ) :
    cayleyPathSection hS₀ h₀ S 0 = S₀ :=
  ContMDiffSection.ext fun b ↦ by
    rw [cayleyPathSection_apply, ContinuousComplexStructure.cayleyPath_of_nonpos _ _ le_rfl, hS₀ b]

/-- The Cayley path section from `J₀` to itself is constant. -/
@[simp]
theorem cayleyPathSection_self (t : ℝ) :
    cayleyPathSection hS₀ h₀ ⟨S₀, mem_tameComplexStructures_of_compatible hS₀ h₀⟩ t = S₀ :=
  ContMDiffSection.ext fun b ↦ by
    rw [cayleyPathSection_apply_eq hS₀ h₀ _ (fun b ↦ (h₀ b).tames) hS₀,
      ContinuousComplexStructure.cayleyPath_self, hS₀ b]

/-- At a point where the target section agrees with `J₀`, the Cayley path section is constant. -/
theorem cayleyPathSection_apply_of_eq (S : tameComplexStructures IB F n σ) {b : B}
    (hb : (S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = S₀ b) (t : ℝ) :
    cayleyPathSection hS₀ h₀ S t b = S₀ b := by
  rw [cayleyPathSection_apply, ContinuousComplexStructure.cayleyPath_apply_of_eq _ _
    (by rw [← tameComplexStructures.apply_eq S b, hb, hS₀ b]), hS₀ b]

variable [IsManifold IB ∞ B] [LocallyCompactSpace EB] [ContMDiffVectorBundle ∞ F V IB]
  {ι : Type*}
  (e : ι → Trivialization (F →L[ℝ] F) (π (F →L[ℝ] F) (fun b : B ↦ V b →L[ℝ] V b)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens B) (hU : ∀ i, (U i : Set B) ⊆ (e i).baseSet)

/-- **The Cayley path sections depend continuously on the time and the endpoint.** -/
theorem continuous_cayleyPathSection_frameTopology (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    Continuous fun p : ℝ × tameComplexStructures IB F n σ ↦ cayleyPathSection hS₀ h₀ p.2 p.1 := by
  intro _
  exact ContinuousComplexStructure.continuous_cayleyPath_family_frameTopology e U hU hcover
    (K₀ := fun _ ↦ J₀) (K₁ := fun p : ℝ × tameComplexStructures IB F n σ ↦
      tameComplexStructures.complexStructure p.2)
    (fun _ ↦ h₀) (fun p ↦ tameComplexStructures.tames p.2) (S₀ := fun _ ↦ S₀)
    (S₁ := fun p ↦ p.2) (fun _ ↦ hS₀) (fun p ↦ tameComplexStructures.apply_eq p.2)
    (fun _ _ ↦ rfl) continuous_fst continuous_const (continuous_subtypeVal.comp continuous_snd)

variable (S₀) in
/-- **The Cayley contraction of tame complex structures on a symplectic vector bundle.** Let `J₀`
be a `C^n` complex structure on `V` compatible with `σ`. At time `t` the deformation sends a
`σ`-tame `C^n` complex structure `J` to the Cayley path from `J₀` to `J` at time `1 - t`. For the
`C^n` topology of a covering frame system of `End(V)`, it is a homotopy from the identity to the
constant map at `J₀` which fixes `J₀`. -/
def tameCayleyContraction (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ContinuousMap.HomotopyRel (ContinuousMap.id (tameComplexStructures IB F n σ))
      (ContinuousMap.const _ ⟨S₀, mem_tameComplexStructures_of_compatible hS₀ h₀⟩)
      {⟨S₀, mem_tameComplexStructures_of_compatible hS₀ h₀⟩} :=
  let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
  { toFun := fun p ↦ ⟨cayleyPathSection hS₀ h₀ p.2 (unitInterval.symm p.1 : ℝ),
      cayleyPathSection_mem hS₀ h₀ p.2 _⟩
    continuous_toFun := Continuous.subtype_mk
      ((continuous_cayleyPathSection_frameTopology hS₀ h₀ e U hU hcover).comp
      ((continuous_subtypeVal.comp (unitInterval.continuous_symm.comp continuous_fst)).prodMk
        continuous_snd)) _
    map_zero_left S := Subtype.ext <| by
      rw [unitInterval.symm_zero, Set.Icc.coe_one]
      exact cayleyPathSection_one hS₀ h₀ S
    map_one_left S := Subtype.ext <| by
      rw [unitInterval.symm_one, Set.Icc.coe_zero]
      exact cayleyPathSection_zero hS₀ h₀ S
    prop' t S hS := by
      rw [Set.mem_singleton_iff] at hS
      subst hS
      exact Subtype.ext (cayleyPathSection_self hS₀ h₀ _) }

/-- **The Cayley contraction is the Cayley path run backwards.** At time `t` the deformation
`tameCayleyContraction` sends `J` to the Cayley path from `J₀` to `J` at time `1 - t`, at every
point. -/
theorem coe_tameCayleyContraction_apply (hcover : ∀ b, ∃ i, b ∈ U i) (t : unitInterval)
    (S : tameComplexStructures IB F n σ) {J : ContinuousComplexStructure F V}
    (hJ : ∀ b, (σ b).Tames (J.almostComplexStructureAt b))
    (hSJ : ∀ b, (S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = J b) (b : B) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    (tameCayleyContraction S₀ hS₀ h₀ e U hU hcover (t, S) :
        Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b =
      ContinuousComplexStructure.cayleyPath h₀ hJ (unitInterval.symm t : ℝ) b :=
  cayleyPathSection_apply_eq hS₀ h₀ S hJ hSJ _ b

/-- **The Cayley contraction keeps compatible structures compatible.** -/
theorem tameCayleyContraction_mem_compatibleComplexStructures (hcover : ∀ b, ∃ i, b ∈ U i)
    (t : unitInterval) (S : tameComplexStructures IB F n σ)
    (hS : (S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) ∈
      compatibleComplexStructures IB F n σ) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    (tameCayleyContraction S₀ hS₀ h₀ e U hU hcover (t, S) :
        Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) ∈ compatibleComplexStructures IB F n σ := by
  intro _
  obtain ⟨J, hSJ, hJ⟩ := hS
  exact mem_compatibleComplexStructures
    (coe_tameCayleyContraction_apply hS₀ h₀ e U hU hcover t S (fun b ↦ (hJ b).tames) hSJ)
    (ContinuousComplexStructure.compatible_cayleyPath h₀ hJ _)

/-- **The Cayley contraction is relative to regions of the base.** At a point `b` where `J` agrees
with `J₀`, the deformation `tameCayleyContraction` keeps the value of `J₀` at every time. -/
theorem tameCayleyContraction_apply_of_eq (hcover : ∀ b, ∃ i, b ∈ U i) (t : unitInterval)
    (S : tameComplexStructures IB F n σ) {b : B}
    (hb : (S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = S₀ b) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    (tameCayleyContraction S₀ hS₀ h₀ e U hU hcover (t, S) :
        Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = S₀ b := by
  intro _
  rw [coe_tameCayleyContraction_apply hS₀ h₀ e U hU hcover t S (tameComplexStructures.tames S)
      (tameComplexStructures.apply_eq S),
    ContinuousComplexStructure.cayleyPath_apply_of_eq _ _
      (by rw [← tameComplexStructures.apply_eq S b, hb, hS₀ b]), hS₀ b]

variable (S₀) in
/-- **The Cayley contraction of compatible complex structures on a symplectic vector bundle.** Let
`J₀` be a `C^n` complex structure on `V` compatible with `σ`. The restriction of
`tameCayleyContraction` to the `σ`-compatible `C^n` complex structures is, for the `C^n` topology
of a covering frame system of `End(V)`, a homotopy from the identity to the constant map at `J₀`
which fixes `J₀`. -/
def compatibleCayleyContraction (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ContinuousMap.HomotopyRel (ContinuousMap.id (compatibleComplexStructures IB F n σ))
      (ContinuousMap.const _ ⟨S₀, mem_compatibleComplexStructures hS₀ h₀⟩)
      {⟨S₀, mem_compatibleComplexStructures hS₀ h₀⟩} :=
  let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
  (tameCayleyContraction S₀ hS₀ h₀ e U hU hcover).restrictSubtype
    (P := (· ∈ tameComplexStructures IB F n σ)) (Q := (· ∈ compatibleComplexStructures IB F n σ))
    (fun _ hS ↦ compatibleComplexStructures_subset_tameComplexStructures hS)
    (mem_compatibleComplexStructures hS₀ h₀)
    fun t _ hS ↦ tameCayleyContraction_mem_compatibleComplexStructures hS₀ h₀ e U hU hcover t _ hS

/-- The deformation `compatibleCayleyContraction` is `tameCayleyContraction` on the compatible
structures. -/
@[simp]
theorem coe_compatibleCayleyContraction_apply (hcover : ∀ b, ∃ i, b ∈ U i) (t : unitInterval)
    (S : compatibleComplexStructures IB F n σ) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    (compatibleCayleyContraction S₀ hS₀ h₀ e U hU hcover (t, S) :
        Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) =
      tameCayleyContraction S₀ hS₀ h₀ e U hU hcover
        (t, ⟨S, compatibleComplexStructures_subset_tameComplexStructures S.property⟩) := by
  intro _
  exact ContinuousMap.HomotopyRel.coe_restrictSubtype_apply ..

/-- **The Cayley contraction keeps the values where a structure agrees with `S₀`.** At a point
`b` where a tame `C^n` complex structure `S` agrees with `S₀`, every stage of the deformation
`tameCayleyContraction` of `S` takes the value `S₀ b`. -/
theorem tameCayleyContraction_apply_of_apply_eq (hcover : ∀ b, ∃ i, b ∈ U i) (t : unitInterval)
    (S : tameComplexStructures IB F n σ) {b : B}
    (hb : (S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = S₀ b) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    (tameCayleyContraction S₀ hS₀ h₀ e U hU hcover (t, S) :
        Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = S₀ b := by
  intro _
  rw [coe_tameCayleyContraction_apply hS₀ h₀ e U hU hcover t S (tameComplexStructures.tames S)
      (tameComplexStructures.apply_eq S),
    ContinuousComplexStructure.cayleyPath_apply_of_apply_eq _ _
      (by rw [← tameComplexStructures.apply_eq, hb, hS₀]), hS₀]

end Contraction

section Relative

/-! ### Relative contractions

Prescribing a complex structure on a subset `A ⊆ B` leaves a contractible space of extensions: the
Cayley contraction centred at one compatible extension `S₀` is constant at the points of `A`, so it
restricts to the structures agreeing with `S₀` on `A`. -/

variable [FiniteDimensional ℝ F] [IsManifold IB ∞ B] [LocallyCompactSpace EB]
  [ContMDiffVectorBundle ∞ F V IB] {ι : Type*}
  (e : ι → Trivialization (F →L[ℝ] F) (π (F →L[ℝ] F) (fun b : B ↦ V b →L[ℝ] V b)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens B) (hU : ∀ i, (U i : Set B) ⊆ (e i).baseSet)
  {S₀ : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯}

/-- **Cayley-invariant structures with prescribed values form a contractible space.** Let `S₀` be
a `C^n` complex structure on `V` equal to a continuous complex structure `J₀` compatible with `σ`,
and let `T` be a set of `σ`-tame `C^n` complex structures containing `S₀` and mapped into itself by
every stage of the Cayley contraction `tameCayleyContraction` centred at `S₀`. For any set
`A ⊆ B`, the structures in `T` which agree with `S₀` on `A` form a contractible space for the
`C^n` topology of a covering frame system of `End(V)`. -/
theorem contractibleSpace_eqOn_frameTopology_of_tameCayleyContraction_mem
    {J₀ : ContinuousComplexStructure F V} (hS₀ : ∀ b, S₀ b = J₀ b)
    (h₀ : ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b)) (hcover : ∀ b, ∃ i, b ∈ U i)
    {T : Set Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯}
    (hT : T ⊆ tameComplexStructures IB F n σ) (hS₀T : S₀ ∈ T)
    (hmap : ∀ t (S : tameComplexStructures IB F n σ),
      (S : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) ∈ T →
        (tameCayleyContraction S₀ hS₀ h₀ e U hU hcover (t, S) :
          Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) ∈ T)
    (A : Set B) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ContractibleSpace {S ∈ T | ∀ b ∈ A, S b = S₀ b} := by
  intro _
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨((tameCayleyContraction S₀ hS₀ h₀ e U hU
    hcover).restrictSubtype (P := (· ∈ tameComplexStructures IB F n σ))
    (Q := (· ∈ {S ∈ T | ∀ b ∈ A, S b = S₀ b})) (fun _ hS ↦ hT hS.1) ⟨hS₀T, fun _ _ ↦ rfl⟩
    fun t _ hS ↦ ⟨hmap t _ hS.1, fun b hb ↦
      tameCayleyContraction_apply_of_apply_eq hS₀ h₀ e U hU hcover t _ (hS.2 b hb)⟩).toHomotopy⟩⟩

/-- **The tame extensions of compatible prescribed data form a contractible space.** Let `S₀` be a
`C^n` complex structure on `V` compatible with `σ`, and let `A ⊆ B` be any set. The `σ`-tame
`C^n` complex structures on `V` which agree with `S₀` on `A` form a contractible space for the
`C^n` topology of any covering frame system of `End(V)`. -/
theorem contractibleSpace_tameComplexStructures_eqOn_frameTopology
    (hS₀ : S₀ ∈ compatibleComplexStructures IB F n σ) (A : Set B) (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ContractibleSpace
      {S ∈ tameComplexStructures IB F n σ | ∀ b ∈ A, S b = S₀ b} := by
  obtain ⟨J₀, hS₀J, h₀⟩ := hS₀
  exact contractibleSpace_eqOn_frameTopology_of_tameCayleyContraction_mem e U hU hS₀J h₀ hcover
    subset_rfl (mem_tameComplexStructures_of_compatible hS₀J h₀) (fun _ _ _ ↦ Subtype.property _) A

/-- **The compatible extensions of prescribed data form a contractible space.** Let `S₀` be a
`C^n` complex structure on `V` compatible with `σ`, and let `A ⊆ B` be any set. The
`σ`-compatible `C^n` complex structures on `V` which agree with `S₀` on `A` form a contractible
space for the `C^n` topology of any covering frame system of `End(V)`. For a closed region `A`,
these are the compatible structures with the prescribed values of `S₀` on `A`. -/
theorem contractibleSpace_compatibleComplexStructures_eqOn_frameTopology
    (hS₀ : S₀ ∈ compatibleComplexStructures IB F n σ) (A : Set B) (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ContractibleSpace
      {S ∈ compatibleComplexStructures IB F n σ | ∀ b ∈ A, S b = S₀ b} := by
  obtain ⟨J₀, hS₀J, h₀⟩ := hS₀
  exact contractibleSpace_eqOn_frameTopology_of_tameCayleyContraction_mem e U hU hS₀J h₀ hcover
    compatibleComplexStructures_subset_tameComplexStructures
    (mem_compatibleComplexStructures hS₀J h₀)
    (tameCayleyContraction_mem_compatibleComplexStructures hS₀J h₀ e U hU hcover) A

end Relative

section Contractible

variable [FiniteDimensional ℝ F] [∀ b, FiniteDimensional ℝ (V b)] [FiniteDimensional ℝ EB]
  [T2Space B] [SigmaCompactSpace B] [IsManifold IB ∞ B] [ContMDiffVectorBundle ∞ F V IB]
  {ι : Type*}
  (e : ι → Trivialization (F →L[ℝ] F) (π (F →L[ℝ] F) (fun b : B ↦ V b →L[ℝ] V b)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens B) (hU : ∀ i, (U i : Set B) ⊆ (e i).baseSet)
  {Ω : Π b, V b →L[ℝ] V b →L[ℝ] ℝ}
  (hΩ : ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
    (fun b ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun b ↦ V b →L[ℝ] V b →L[ℝ] ℝ) b (Ω b)))
  (hσ : ∀ b u v, Ω b u v = σ b u v)

include hΩ hσ in
/-- A smooth symplectic vector bundle over a Hausdorff σ-compact manifold carries a compatible
`C^n` complex structure, given by a `C^n` section of its endomorphism bundle, for every `n`. -/
theorem exists_compatible_contMDiffSection :
    ∃ (S₀ : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) (J₀ : ContinuousComplexStructure F V),
      (∀ b, S₀ b = J₀ b) ∧ ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b) := by
  obtain ⟨J₀, h₀, hJ₀⟩ := exists_compatible_contMDiff hΩ σ hσ
  exact ⟨⟨J₀, hJ₀.of_le (WithTop.coe_le_coe.2 le_top)⟩, J₀, fun _ ↦ rfl, h₀⟩

include hΩ hσ in
/-- **The tame complex structures on a symplectic vector bundle form a contractible space.** For a
smooth field `σ` of symplectic forms on a smooth vector bundle of finite rank over a Hausdorff
σ-compact manifold with finite-dimensional model, the `C^n` complex structures tamed by `σ` form a
contractible space for the `C^n` topology of any covering frame system of `End(V)`. -/
theorem contractibleSpace_tameComplexStructures_frameTopology (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ContractibleSpace (tameComplexStructures IB F n σ) := by
  intro _
  obtain ⟨S₀, J₀, hS₀, h₀⟩ := exists_compatible_contMDiffSection (n := n) hΩ hσ
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_,
    ⟨(tameCayleyContraction S₀ hS₀ h₀ e U hU hcover).toHomotopy⟩⟩

include hΩ hσ in
/-- **The compatible complex structures on a symplectic vector bundle form a contractible space.**
For a smooth field `σ` of symplectic forms on a smooth vector bundle of finite rank over a
Hausdorff σ-compact manifold with finite-dimensional model, the `C^n` complex structures compatible
with `σ` form a contractible space for the `C^n` topology of any covering frame system of
`End(V)`. -/
theorem contractibleSpace_compatibleComplexStructures_frameTopology (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ContractibleSpace (compatibleComplexStructures IB F n σ) := by
  intro _
  obtain ⟨S₀, J₀, hS₀, h₀⟩ := exists_compatible_contMDiffSection (n := n) hΩ hσ
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_,
    ⟨(compatibleCayleyContraction S₀ hS₀ h₀ e U hU hcover).toHomotopy⟩⟩

end Contractible

end TauCeti.Bundle
