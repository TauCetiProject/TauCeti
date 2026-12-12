/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure.Contractible
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Relative Cayley homotopies of complex structures on a symplectic vector bundle

Let `V → B` be a smooth real vector bundle of finite rank over a manifold, carrying a field `σ` of
symplectic forms on its fibres, and let `n ≤ ∞`. The `C^n` complex structures on `V` tamed by,
respectively compatible with, `σ` (`TauCeti.Bundle.tameComplexStructures`,
`TauCeti.Bundle.compatibleComplexStructures`) carry the compact derivative topology of a covering
frame system of `End(V)`. This file proves the relative forms of their contractibility, relative
both to a set of parameters and to a region of the base.

**Homotopies of families.** Let `f` and `g` be continuous families, over a parameter space `X`, of
`C^n` complex structures on `V`, with `f` compatible and `g` tame. Running the Cayley path from
`f p` to `g p` (`TauCeti.Bundle.ContinuousComplexStructure.cayleyPath`) for each `p` gives a
homotopy from `f` to `g` through tame `C^n` complex structures
(`TauCeti.Bundle.tameCayleyHomotopy`), and through compatible ones when `g` is compatible too
(`TauCeti.Bundle.compatibleCayleyHomotopy`). It is continuous for the `C^n` topology because the
Cayley path depends continuously on both endpoints and the time
(`TauCeti.Bundle.ContinuousComplexStructure.continuous_cayleyPath_family_frameTopology`). It is
relative in two senses, because the Cayley path from a structure to itself is constant, pointwise
(`TauCeti.Bundle.ContinuousComplexStructure.cayleyPath_apply_of_eq`):

* *relative to parameters*: it is stationary at every parameter `p` with `f p = g p`, for instance
  on a closed face of the parameter space on which two families have been prescribed alike;
* *relative to regions of the base*: at every time, at a point `b` where `f p b = g p b` the
  homotopy keeps the common value
  (`TauCeti.Bundle.tameCayleyHomotopy_apply_of_eq`,
  `TauCeti.Bundle.compatibleCayleyHomotopy_apply_of_eq`). So two families that agree with
  prescribed data over a region `A ⊆ B` are joined through families agreeing with the same data
  over `A`.

**Relative contractibility.** For a compatible `C^n` complex structure `J₁` and any set `A ⊆ B`,
for instance a neighbourhood of a closed region on which structures are prescribed, the `C^n`
complex structures compatible with `σ` that agree with `J₁` over `A` form a contractible space,
and so do the tame ones agreeing with `J₁` over `A`
(`TauCeti.Bundle.contractibleSpace_compatibleComplexStructures_eqOn_frameTopology`,
`TauCeti.Bundle.contractibleSpace_tameComplexStructures_eqOn_frameTopology`): the Cayley
contraction onto `J₁` (`TauCeti.Bundle.tameCayleyContraction`) keeps the values over `A` of the
structures agreeing with `J₁` there (`TauCeti.Bundle.tameCayleyContraction_apply_of_eq`), so it
restricts to a contraction of this space.

## Main definitions

* `TauCeti.Bundle.tameCayleyHomotopy`: for continuous families `f` compatible and `g` tame, the
  Cayley homotopy from `f` to `g` through tame structures, relative to the parameters where
  `f = g`.
* `TauCeti.Bundle.compatibleCayleyHomotopy`: the same through compatible structures, when both
  families are compatible.

## Main results

* `TauCeti.Bundle.coe_tameCayleyHomotopy_apply`: at time `t` and parameter `p` the homotopy is the
  Cayley path from `f p` to `g p` at time `t`.
* `TauCeti.Bundle.tameCayleyHomotopy_apply_of_eq`,
  `TauCeti.Bundle.compatibleCayleyHomotopy_apply_of_eq`: where `f p` and `g p` agree at a point of
  the base, the homotopy keeps their common value there.
* `TauCeti.Bundle.tameCayleyHomotopy_mem_compatibleComplexStructures`: when `g p` is compatible,
  so is the homotopy at `p`.
* `TauCeti.Bundle.contractibleSpace_compatibleComplexStructures_eqOn_frameTopology`,
  `TauCeti.Bundle.contractibleSpace_tameComplexStructures_eqOn_frameTopology`: the compatible,
  respectively tame, `C^n` complex structures agreeing with a given compatible one over a set form
  a contractible space.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.6 (contractibility of the spaces of compatible and tame
  complex structures on a symplectic vector bundle) and Section 4.1 (compatible structures with
  prescribed values on a closed set).
-/

public section

noncomputable section

open Bundle TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.Bundle

variable {B : Type*} [TopologicalSpace B]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B] {n : ℕ∞}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {σ : ∀ b, SymplecticForm (V b)}

/-! ### The Cayley path between two sections -/

section Path

/-- The Cayley path from a compatible `C^n` complex structure `S₀` to a tame `C^n` complex
structure `S₁`, at time `t`, as a `C^n` section of the endomorphism bundle. -/
private def pathSection (S₀ : compatibleComplexStructures IB F n σ)
    (S₁ : tameComplexStructures IB F n σ) (t : ℝ) :
    Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯ :=
  cayleyPathSection
    (tameComplexStructures.apply_eq
      (Set.inclusion compatibleComplexStructures_subset_tameComplexStructures S₀))
    (tameComplexStructures.compatible_of_mem
      (Set.inclusion compatibleComplexStructures_subset_tameComplexStructures S₀) S₀.property)
    S₁ t

/-- The value of the Cayley path section between `S₀` and `S₁` is the Cayley path between any
continuous complex structures equal to them. -/
private theorem pathSection_apply_eq (S₀ : compatibleComplexStructures IB F n σ)
    (S₁ : tameComplexStructures IB F n σ) {J₀ J₁ : ContinuousComplexStructure F V}
    (h₀ : ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b))
    (h₁ : ∀ b, (σ b).Tames (J₁.almostComplexStructureAt b))
    (hS₀ : ∀ b, (S₀ : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = J₀ b)
    (hS₁ : ∀ b, (S₁ : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = J₁ b) (t : ℝ) (b : B) :
    pathSection S₀ S₁ t b = ContinuousComplexStructure.cayleyPath h₀ h₁ t b := by
  obtain rfl := tameComplexStructures.complexStructure_eq
    (Set.inclusion compatibleComplexStructures_subset_tameComplexStructures S₀) hS₀
  exact cayleyPathSection_apply_eq _ _ S₁ h₁ hS₁ t b

variable [IsManifold IB ∞ B] [LocallyCompactSpace EB] [ContMDiffVectorBundle ∞ F V IB]
  {ι : Type*}
  (e : ι → Trivialization (F →L[ℝ] F) (π (F →L[ℝ] F) (fun b : B ↦ V b →L[ℝ] V b)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens B) (hU : ∀ i, (U i : Set B) ⊆ (e i).baseSet)
  {X : Type*} [TopologicalSpace X]

/-- For continuous families of compatible and of tame structures, the Cayley path sections
between them depend continuously on the time and the parameter. -/
private theorem continuous_pathSection (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ∀ {f : X → compatibleComplexStructures IB F n σ} {g : X → tameComplexStructures IB F n σ},
      Continuous f → Continuous g →
        Continuous fun x : unitInterval × X ↦ pathSection (f x.2) (g x.2) x.1 := by
  intro _ f g hf hg
  exact ContinuousComplexStructure.continuous_cayleyPath_family_frameTopology e U hU hcover
    (K₀ := fun x : unitInterval × X ↦ tameComplexStructures.complexStructure
      (Set.inclusion compatibleComplexStructures_subset_tameComplexStructures (f x.2)))
    (K₁ := fun x ↦ tameComplexStructures.complexStructure (g x.2))
    (fun x ↦ tameComplexStructures.compatible_of_mem _ (f x.2).property)
    (fun x ↦ tameComplexStructures.tames (g x.2)) (τ := fun x ↦ x.1)
    (S₀ := fun x ↦ f x.2) (S₁ := fun x ↦ g x.2)
    (fun x ↦ tameComplexStructures.apply_eq
      (Set.inclusion compatibleComplexStructures_subset_tameComplexStructures (f x.2)))
    (fun x ↦ tameComplexStructures.apply_eq (g x.2))
    (fun _ _ ↦ cayleyPathSection_apply _ _ _ _ _) (continuous_subtypeVal.comp continuous_fst)
    (continuous_subtypeVal.comp (hf.comp continuous_snd))
    (continuous_subtypeVal.comp (hg.comp continuous_snd))

end Path

/-! ### Cayley homotopies of families -/

section Homotopy

variable [IsManifold IB ∞ B] [LocallyCompactSpace EB] [ContMDiffVectorBundle ∞ F V IB]
  {ι : Type*}
  (e : ι → Trivialization (F →L[ℝ] F) (π (F →L[ℝ] F) (fun b : B ↦ V b →L[ℝ] V b)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens B) (hU : ∀ i, (U i : Set B) ⊆ (e i).baseSet)
  {X : Type*} [TopologicalSpace X]

/-- **The Cayley homotopy between families of tame complex structures.** Let `f` and `g` be
continuous families over `X` of `C^n` complex structures on `V`, with `f p` compatible with `σ`
and `g p` tamed by `σ`. At time `t` and parameter `p` the homotopy is the Cayley path from `f p`
to `g p` at time `t`. For the `C^n` topology of a covering frame system of `End(V)`, it is a
homotopy from `f` to `g` through tame `C^n` complex structures, stationary at the parameters where
`f p = g p`. -/
def tameCayleyHomotopy (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ∀ (f : C(X, compatibleComplexStructures IB F n σ)) (g : C(X, tameComplexStructures IB F n σ)),
      ((ContinuousMap.inclusion compatibleComplexStructures_subset_tameComplexStructures).comp
        f).HomotopyRel g {p | (f p : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) = g p} :=
  let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
  fun f g ↦
  { toFun := fun x ↦ ⟨pathSection (f x.2) (g x.2) x.1, cayleyPathSection_mem _ _ _ _⟩
    continuous_toFun :=
      (continuous_pathSection e U hU hcover f.continuous g.continuous).subtype_mk _
    map_zero_left _ := Subtype.ext (cayleyPathSection_zero _ _ _)
    map_one_left _ := Subtype.ext (cayleyPathSection_one _ _ _)
    prop' t _ hp := Subtype.ext <| ContMDiffSection.ext fun b ↦
      cayleyPathSection_apply_of_eq _ _ _ (congrArg (fun S ↦ S b) hp).symm t }

/-- **The Cayley homotopy is the Cayley path.** At time `t` and parameter `p` the homotopy
`tameCayleyHomotopy` is, at every point, the Cayley path at time `t` from any continuous complex
structure equal to `f p` to any continuous complex structure equal to `g p`. -/
theorem coe_tameCayleyHomotopy_apply (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ∀ (f : C(X, compatibleComplexStructures IB F n σ)) (g : C(X, tameComplexStructures IB F n σ))
      (t : unitInterval) (p : X) {J₀ J₁ : ContinuousComplexStructure F V}
      (h₀ : ∀ b, (σ b).Compatible (J₀.almostComplexStructureAt b))
      (h₁ : ∀ b, (σ b).Tames (J₁.almostComplexStructureAt b)),
      (∀ b, (f p : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = J₀ b) →
      (∀ b, (g p : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = J₁ b) → ∀ b,
      (tameCayleyHomotopy e U hU hcover f g (t, p) : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯)
          b = ContinuousComplexStructure.cayleyPath h₀ h₁ t b := by
  intro _ f g t p J₀ J₁ h₀ h₁ hf hg b
  exact pathSection_apply_eq _ _ h₀ h₁ hf hg _ b

/-- **The Cayley homotopy is relative to regions of the base.** At a point `b` where `f p` and
`g p` agree, the homotopy `tameCayleyHomotopy` keeps their common value at every time. -/
theorem tameCayleyHomotopy_apply_of_eq (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ∀ (f : C(X, compatibleComplexStructures IB F n σ)) (g : C(X, tameComplexStructures IB F n σ))
      (t : unitInterval) (p : X) {b : B},
      (f p : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = (g p : Cₛ^n⟮IB; F →L[ℝ] F,
        fun b ↦ V b →L[ℝ] V b⟯) b →
      (tameCayleyHomotopy e U hU hcover f g (t, p) : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯)
          b = (f p : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b := by
  intro _ f g t p b hb
  exact cayleyPathSection_apply_of_eq _ _ _ hb.symm _

/-- **The tame Cayley homotopy keeps compatible structures compatible.** If `g p` is compatible
with `σ`, then at every time the homotopy `tameCayleyHomotopy` is compatible with `σ` at `p`. -/
theorem tameCayleyHomotopy_mem_compatibleComplexStructures (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ∀ (f : C(X, compatibleComplexStructures IB F n σ)) (g : C(X, tameComplexStructures IB F n σ))
      (x : unitInterval × X),
      (g x.2 : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) ∈ compatibleComplexStructures IB F n σ →
      (tameCayleyHomotopy e U hU hcover f g x : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) ∈
        compatibleComplexStructures IB F n σ := by
  intro _ f g x hg
  obtain ⟨J₀, hJ₀, h₀⟩ := mem_compatibleComplexStructures_iff.1 (f x.2).property
  obtain ⟨J₁, hJ₁, h₁⟩ := mem_compatibleComplexStructures_iff.1 hg
  exact mem_compatibleComplexStructures
    (coe_tameCayleyHomotopy_apply e U hU hcover f g x.1 x.2 h₀ (fun b ↦ (h₁ b).tames) hJ₀ hJ₁)
    (ContinuousComplexStructure.compatible_cayleyPath h₀ h₁ _)

/-- **The Cayley homotopy between families of compatible complex structures.** Let `f` and `g`
be continuous families over `X` of `C^n` complex structures on `V` compatible with `σ`. The Cayley
homotopy `tameCayleyHomotopy` from `f` to `g` consists of compatible structures, so it is, for the
`C^n` topology of a covering frame system of `End(V)`, a homotopy from `f` to `g` through
compatible `C^n` complex structures, stationary at the parameters where `f p = g p`. -/
def compatibleCayleyHomotopy (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ∀ f g : C(X, compatibleComplexStructures IB F n σ),
      f.HomotopyRel g {p | (f p : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) = g p} :=
  let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
  fun f g ↦
  -- Restrict the codomain of the tame Cayley homotopy to the compatible structures.
  let H := tameCayleyHomotopy e U hU hcover f
    ((ContinuousMap.inclusion compatibleComplexStructures_subset_tameComplexStructures).comp g)
  { toFun := fun x ↦ ⟨H x,
      tameCayleyHomotopy_mem_compatibleComplexStructures e U hU hcover _ _ x (g x.2).property⟩
    continuous_toFun := (continuous_subtypeVal.comp H.continuous).subtype_mk _
    map_zero_left p := Subtype.ext congr(Subtype.val $(H.apply_zero p))
    map_one_left p := Subtype.ext congr(Subtype.val $(H.apply_one p))
    prop' t _ hp := Subtype.ext congr(Subtype.val $(H.eq_fst t hp)) }

/-- The homotopy `compatibleCayleyHomotopy` is `tameCayleyHomotopy` on compatible families. -/
@[simp]
theorem coe_compatibleCayleyHomotopy_apply (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ∀ (f g : C(X, compatibleComplexStructures IB F n σ)) (x : unitInterval × X),
      (compatibleCayleyHomotopy e U hU hcover f g x :
          Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) =
        tameCayleyHomotopy e U hU hcover f
          ((ContinuousMap.inclusion compatibleComplexStructures_subset_tameComplexStructures).comp
            g) x := by
  intro _ f g x
  -- `compatibleCayleyHomotopy` is defined as `tameCayleyHomotopy` with a restricted codomain.
  rfl

/-- **The compatible Cayley homotopy is relative to regions of the base.** At a point `b` where
`f p` and `g p` agree, the homotopy `compatibleCayleyHomotopy` keeps their common value at every
time. -/
theorem compatibleCayleyHomotopy_apply_of_eq (hcover : ∀ b, ∃ i, b ∈ U i) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ∀ (f g : C(X, compatibleComplexStructures IB F n σ)) (t : unitInterval) (p : X) {b : B},
      (f p : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b = (g p : Cₛ^n⟮IB; F →L[ℝ] F,
        fun b ↦ V b →L[ℝ] V b⟯) b →
      (compatibleCayleyHomotopy e U hU hcover f g (t, p) :
          Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b =
        (f p : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b := by
  intro _ f g t p b hb
  rw [coe_compatibleCayleyHomotopy_apply]
  exact tameCayleyHomotopy_apply_of_eq e U hU hcover f _ t p hb

end Homotopy

/-! ### Relative contractibility -/

section Contractible

variable [IsManifold IB ∞ B] [LocallyCompactSpace EB] [ContMDiffVectorBundle ∞ F V IB]
  {ι : Type*}
  (e : ι → Trivialization (F →L[ℝ] F) (π (F →L[ℝ] F) (fun b : B ↦ V b →L[ℝ] V b)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens B) (hU : ∀ i, (U i : Set B) ⊆ (e i).baseSet)

/-- **Compatible complex structures with prescribed values form a contractible space.** For a
compatible `C^n` complex structure `J₁` on `V` and a set `A ⊆ B`, the `C^n` complex structures
compatible with `σ` which agree with `J₁` over `A` form a contractible space for the `C^n`
topology of any covering frame system of `End(V)`. -/
theorem contractibleSpace_compatibleComplexStructures_eqOn_frameTopology
    (hcover : ∀ b, ∃ i, b ∈ U i) (J₁ : compatibleComplexStructures IB F n σ) (A : Set B) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ContractibleSpace {S ∈ compatibleComplexStructures IB F n σ |
      ∀ b ∈ A, S b = (J₁ : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b} := by
  intro _
  let J₁' := Set.inclusion compatibleComplexStructures_subset_tameComplexStructures J₁
  -- The Cayley contraction onto `J₁` keeps over `A` the value of the structures agreeing with
  -- `J₁` there, so it restricts to the space.
  let H := compatibleCayleyContraction (J₁ : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯)
    (tameComplexStructures.apply_eq J₁') (tameComplexStructures.compatible_of_mem J₁' J₁.property)
    e U hU hcover
  refine (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨(ContinuousMap.HomotopyRel.restrictSubtype
    (Q := fun S ↦ S ∈ compatibleComplexStructures IB F n σ ∧
      ∀ b ∈ A, S b = (J₁ : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b)
    (fun _ hS ↦ hS.1) ⟨J₁.property, fun _ _ ↦ rfl⟩ H
    fun t S hS ↦ ⟨(H _).property, fun b hb ↦ ?_⟩).toHomotopy⟩⟩
  rw [coe_compatibleCayleyContraction_apply]
  exact tameCayleyContraction_apply_of_eq _ _ e U hU hcover t _ (hS.2 b hb)

/-- **Tame complex structures with prescribed values form a contractible space.** For a
compatible `C^n` complex structure `J₁` on `V` and a set `A ⊆ B`, the `C^n` complex structures
tamed by `σ` which agree with `J₁` over `A` form a contractible space for the `C^n` topology of
any covering frame system of `End(V)`. -/
theorem contractibleSpace_tameComplexStructures_eqOn_frameTopology (hcover : ∀ b, ∃ i, b ∈ U i)
    (J₁ : compatibleComplexStructures IB F n σ) (A : Set B) :
    let _ := ContMDiffSection.frameTopology (I := IB) (n := n) e U hU
    ContractibleSpace {S ∈ tameComplexStructures IB F n σ |
      ∀ b ∈ A, S b = (J₁ : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b} := by
  intro _
  let J₁' := Set.inclusion compatibleComplexStructures_subset_tameComplexStructures J₁
  -- The Cayley contraction onto `J₁` keeps over `A` the value of the structures agreeing with
  -- `J₁` there, so it restricts to the space.
  let H := tameCayleyContraction (J₁ : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯)
    (tameComplexStructures.apply_eq J₁') (tameComplexStructures.compatible_of_mem J₁' J₁.property)
    e U hU hcover
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨(ContinuousMap.HomotopyRel.restrictSubtype
    (Q := fun S ↦ S ∈ tameComplexStructures IB F n σ ∧
      ∀ b ∈ A, S b = (J₁ : Cₛ^n⟮IB; F →L[ℝ] F, fun b ↦ V b →L[ℝ] V b⟯) b)
    (fun _ hS ↦ hS.1) ⟨J₁'.property, fun _ _ ↦ rfl⟩ H fun t S hS ↦ ⟨(H _).property, fun b hb ↦
      tameCayleyContraction_apply_of_eq _ _ e U hU hcover t _ (hS.2 b hb)⟩).toHomotopy⟩⟩

end Contractible

end TauCeti.Bundle
