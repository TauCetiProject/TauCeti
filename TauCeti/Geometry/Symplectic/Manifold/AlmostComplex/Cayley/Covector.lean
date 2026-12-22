/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cayley.Covector
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Contractible
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Segment
import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Cayley segments and contractions with a prescribed composite

Let `σ` be a smooth two-form on a manifold `M` and `J₀` a smooth almost complex structure
compatible with `σ`. At a point `x`, let `a : T_x M →ₗ[ℝ] W` be a linear map, for instance a
covector. A `σ`-tame structure `J` satisfies `a ∘ J_x = a ∘ J₀ x` exactly when its Cayley
coordinate `C` at `x` relative to `J₀` satisfies `a ∘ C = 0`
(`TauCeti.AlmostComplexStructure.comp_cayley_eq_zero_iff`). This is a linear condition on `C`, so
it survives the two constructions of the Cayley chart on almost complex structures:

* the **Cayley segment** `TauCeti.SmoothTwoForm.Compatible.cayleySegment` from `J₁` to `J₂`, whose
  Cayley coordinate is a combination of those of `J₁` and `J₂`: if `J₁` and `J₂` agree with `J₀`
  after `a` at `x`, so does every structure on the segment
  (`TauCeti.SmoothTwoForm.Compatible.apply_cayleySegment_apply`);
* the **Cayley contraction** `TauCeti.SmoothAlmostComplexStructure.tameCayleyContraction` onto
  `J₀`, which multiplies the Cayley coordinate by `1 - t`
  (`TauCeti.SmoothAlmostComplexStructure.apply_tameCayleyContraction_apply`).

Consequently, for a set `S ⊆ M` and linear maps `a x` on the tangent spaces at the points of `S`,
the smooth `σ`-compatible structures `J` with `a x (J x v) = a x (J₀ x v)` for all `x ∈ S` form a
contractible space, for the `C^∞` topology of any covering frame system of `End(TM)`
(`TauCeti.SmoothAlmostComplexStructure.contractibleSpace_compatible_and_apply_eq_frameTopology`).
With `a x = dr_x` on the cylindrical end `S` of a Liouville completion, and a `J₀` of contact type
there, these are the compatible structures of contact type on `S`.

## Main results

* `TauCeti.SmoothTwoForm.Compatible.apply_cayleySegment_apply`: Cayley segments between structures
  agreeing with `J₀` after `a` at `x` agree with `J₀` after `a` at `x`.
* `TauCeti.SmoothAlmostComplexStructure.apply_tameCayleyContraction_apply`: so does the Cayley
  contraction of such a structure, at all times.
* `TauCeti.SmoothAlmostComplexStructure.contractibleSpace_compatible_and_apply_eq_frameTopology`:
  the compatible structures agreeing with `J₀` after prescribed linear maps on a set form a
  contractible space.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Proposition 2.5.13 (the Cayley chart on tame and compatible complex
  structures, and the contractibility of the spaces of tame and of compatible structures).
-/

public section

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [AddCommGroup W] [Module ℝ W]
  {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

omit [FiniteDimensional ℝ E] in
/-- At a point `x`, a smooth structure `J` agrees with `J₀` after `a` exactly when the
corresponding complex structures on `T_x M` do. -/
private theorem comp_almostComplexStructureAt_eq_iff {J : SmoothAlmostComplexStructure I M}
    {x : M} {a : TangentSpace I x →ₗ[ℝ] W} :
    a ∘ₗ (J.almostComplexStructureAt x).toLinearMap =
        a ∘ₗ (J₀.almostComplexStructureAt x).toLinearMap ↔
      ∀ v, a (J x v) = a (J₀ x v) := by
  simp only [LinearMap.ext_iff, LinearMap.comp_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    ContinuousLinearMap.coe_coe]

/-- **Cayley coordinates killed by `a` give structures agreeing with `J₀` after `a`.** At a point
`x`, a `σ`-tame structure `J` whose Cayley coordinate relative to the `σ`-compatible `J₀` is killed
by `a` satisfies `a (J x v) = a (J₀ x v)`. -/
private theorem apply_apply_eq_of_comp_cayley_eq_zero (h₀ : σ.Compatible J₀)
    {J : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J) {x : M}
    {a : TangentSpace I x →ₗ[ℝ] W}
    (ha : a ∘ₗ (J₀.almostComplexStructureAt x).cayley (J.almostComplexStructureAt x) = 0)
    (v : TangentSpace I x) : a (J x v) = a (J₀ x v) :=
  comp_almostComplexStructureAt_eq_iff.1 ((AlmostComplexStructure.comp_cayley_eq_zero_iff
    ((h₀.compatibleAt x).tames.isUnit_one_sub_mul (h₀.isNondegenerate.tames_iff.mp hJ x))).1 ha) v

/-! ### Cayley segments -/

namespace SmoothTwoForm.Compatible

variable {J₁ J₂ : SmoothAlmostComplexStructure I M}

/-- **Cayley segments keep a prescribed composite.** Let `J₀` be `σ`-compatible and `J₁`, `J₂` be
`σ`-tame. If at a point `x` both `J₁` and `J₂` agree with `J₀` after a linear map `a` on `T_x M`,
that is `a (J₁ x v) = a (J₀ x v)` and `a (J₂ x v) = a (J₀ x v)` for all `v`, then so does every
structure on the Cayley segment from `J₁` to `J₂`. -/
theorem apply_cayleySegment_apply (h₀ : σ.Compatible J₀) (h₁ : σ.Tames J₁) (h₂ : σ.Tames J₂)
    {x : M} {a : TangentSpace I x →ₗ[ℝ] W} (ha₁ : ∀ v, a (J₁ x v) = a (J₀ x v))
    (ha₂ : ∀ v, a (J₂ x v) = a (J₀ x v)) (t : ℝ) (v : TangentSpace I x) :
    a (h₀.cayleySegment h₁ h₂ t x v) = a (J₀ x v) := by
  refine apply_apply_eq_of_comp_cayley_eq_zero h₀ (h₀.tames_cayleySegment h₁ h₂ t) ?_ v
  rw [h₀.cayley_almostComplexStructureAt_cayleySegment, LinearMap.comp_add, LinearMap.comp_smul,
    LinearMap.comp_smul,
    AlmostComplexStructure.comp_cayley_eq_zero (comp_almostComplexStructureAt_eq_iff.2 ha₁),
    AlmostComplexStructure.comp_cayley_eq_zero (comp_almostComplexStructureAt_eq_iff.2 ha₂)]
  simp

end SmoothTwoForm.Compatible

/-! ### The Cayley contraction -/

namespace SmoothAlmostComplexStructure

variable {ι : Type*}
  (e : ι → Trivialization (E →L[ℝ] E)
    (π (E →L[ℝ] E) (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → TopologicalSpace.Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  (hσ : σ.IsNondegenerate)

/-- **The Cayley contraction keeps a prescribed composite.** If a `σ`-tame structure `J` agrees
with the `σ`-compatible `J₀` after a linear map `a` on `T_x M`, so does the structure the Cayley
contraction onto `J₀` assigns to `J` at every time. -/
theorem apply_tameCayleyContraction_apply (hcover : ∀ x, ∃ i, x ∈ U i) (h₀ : σ.Compatible J₀)
    (t : unitInterval) (J : {J : SmoothAlmostComplexStructure I M // σ.Tames J}) {x : M}
    {a : TangentSpace I x →ₗ[ℝ] W} (ha : ∀ v, a (J.val x v) = a (J₀ x v))
    (v : TangentSpace I x) :
    let _ := frameTopology e U hU
    a ((tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).val x v) = a (J₀ x v) := by
  intro _
  refine apply_apply_eq_of_comp_cayley_eq_zero h₀
    (tameCayleyContraction e U hU hσ J₀ hcover h₀ (t, J)).property ?_ v
  rw [cayley_almostComplexStructureAt_tameCayleyContraction, LinearMap.comp_smul,
    AlmostComplexStructure.comp_cayley_eq_zero (comp_almostComplexStructureAt_eq_iff.2 ha),
    smul_zero]

include hσ in
/-- **Compatible structures with a prescribed composite form a contractible space.** Let `J₀` be
a smooth structure compatible with a nondegenerate two-form `σ`, let `S` be a set of points and
`a x : T_x M →ₗ[ℝ] W` a linear map at each point `x`. The smooth `σ`-compatible structures `J` with
`a x (J x v) = a x (J₀ x v)` for all `x ∈ S` and all `v` form a contractible space, for the `C^∞`
topology of any covering frame system of `End(TM)`: the Cayley contraction onto `J₀` stays among
them. -/
theorem contractibleSpace_compatible_and_apply_eq_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    (h₀ : σ.Compatible J₀) (S : Set M) (a : (x : M) → TangentSpace I x →ₗ[ℝ] W) :
    let _ := frameTopology e U hU
    ContractibleSpace {J : SmoothAlmostComplexStructure I M //
      σ.Compatible J ∧ ∀ x ∈ S, ∀ v, a x (J x v) = a x (J₀ x v)} := by
  intro _
  let H := ContinuousMap.HomotopyRel.restrictSubtype
    (Q := fun J : SmoothAlmostComplexStructure I M ↦
      σ.Compatible J ∧ ∀ x ∈ S, ∀ v, a x (J x v) = a x (J₀ x v))
    (fun _ hJ ↦ hJ.1) (x₀ := ⟨J₀, h₀⟩) ⟨h₀, fun _ _ _ ↦ rfl⟩
    (compatibleCayleyContraction e U hU hσ J₀ hcover h₀) fun t J hJ ↦
      ⟨(compatibleCayleyContraction e U hU hσ J₀ hcover h₀ (t, ⟨J, hJ.1⟩)).property,
        fun x hx v ↦ by
          rw [coe_compatibleCayleyContraction_apply]
          exact apply_tameCayleyContraction_apply e U hU hσ hcover h₀ t _ (hJ.2 x hx) v⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨H.toHomotopy⟩⟩

end SmoothAlmostComplexStructure

end TauCeti
