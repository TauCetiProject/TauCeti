/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Evaluation
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Curry

/-!
# Smooth families of diffeomorphisms and their topologies

A smooth family of diffeomorphisms has a jointly `C^n` adjoint on the product of its parameter
manifold and its source. `Diffeomorph.ofSmoothFamilyEquiv` identifies these families with the
continuous diffeomorphism-valued maps having the same smooth-adjoint property.

The joint weak Whitney topology on adjoints is finer than the compact-open topology on the
resulting families. The comparison is continuous; strictness is exhibited by circle
counterexamples in `TauCeti.Geometry.Diffeomorphism.SmoothFamily.Circle`.

## Main declarations

* `Diffeomorph.SmoothFamily`: diffeomorphism families with jointly `C^n` adjoints.
* `Diffeomorph.ofSmoothFamilyEquiv`: the smooth-adjoint characterization of `ofSmoothFamily`.
* `Diffeomorph.continuous_adjoint`: adjoints of continuous families are jointly continuous.
* `Diffeomorph.SmoothFamily.jointWeakWhitney_le_compactOpen`: the topology comparison.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

/-- A family of diffeomorphisms whose adjoint is jointly `C^n`. -/
@[expose]
def SmoothFamily := {f : P → M ≃ₘ^n⟮I, J⟯ N //
  ContMDiff (I'.prod I) J n fun z : P × M ↦ f z.1 z.2}

namespace SmoothFamily

/-- The adjoint of a smooth family, as a bundled `C^n` map. -/
def adjoint (f : SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N) (n := n)) :
    C^n⟮I'.prod I, P × M; J, N⟯ :=
  ⟨fun z ↦ f.val z.1 z.2, f.property⟩

/-- The adjoint evaluates to the diffeomorphism at the given parameter. -/
@[simp]
theorem adjoint_apply
    (f : SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N) (n := n))
    (z : P × M) : f.adjoint z = f.val z.1 z.2 := by
  -- The adjoint is bundled from exactly this function.
  rfl

/-- Two smooth families are equal when their diffeomorphisms agree at every parameter. -/
@[ext]
theorem ext {f g : SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N) (n := n)}
    (h : ∀ p, f.val p = g.val p) : f = g :=
  Subtype.ext (funext h)

variable [CompactSpace M] [IsManifold I n M] [IsManifold J n N] [IsManifold I' n P]

/-- A smooth family bundled by `Diffeomorph.ofSmoothFamily`. -/
noncomputable def ofSmoothFamily
    (f : SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N) (n := n)) :
    C(P, M ≃ₘ^n⟮I, J⟯ N) :=
  Diffeomorph.ofSmoothFamily f.val f.property

/-- The smooth-families map is the original family at every parameter. -/
@[simp]
theorem ofSmoothFamily_apply
    (f : SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N) (n := n)) (p : P) :
    f.ofSmoothFamily p = f.val p :=
  Diffeomorph.ofSmoothFamily_apply f.val f.property p

end SmoothFamily

variable [CompactSpace M] [IsManifold I n M] [IsManifold J n N] [IsManifold I' n P]

/-- `ofSmoothFamily` is a bijection from jointly smooth families onto continuous families with
jointly smooth adjoints. -/
noncomputable def ofSmoothFamilyEquiv :
    SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N) (n := n) ≃
      {f : C(P, M ≃ₘ^n⟮I, J⟯ N) //
        ContMDiff (I'.prod I) J n fun z : P × M ↦ f z.1 z.2} where
  toFun f := ⟨f.ofSmoothFamily, by
    simpa only [SmoothFamily.ofSmoothFamily_apply] using f.property⟩
  invFun f := ⟨fun p ↦ f.val p, f.property⟩
  left_inv f := Subtype.ext <| funext fun p ↦ SmoothFamily.ofSmoothFamily_apply f p
  right_inv f := Subtype.ext <| ContinuousMap.ext fun p ↦
    Diffeomorph.ofSmoothFamily_apply (fun p ↦ f.val p) f.property p

/-- The forward direction of `ofSmoothFamilyEquiv` recovers the original diffeomorphism. -/
@[simp]
theorem ofSmoothFamilyEquiv_apply
    (f : SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N) (n := n)) (p : P) :
    (ofSmoothFamilyEquiv f).val p = f.val p :=
  SmoothFamily.ofSmoothFamily_apply f p

/-- The inverse direction of `ofSmoothFamilyEquiv` unbundles the continuous family. -/
@[simp]
theorem ofSmoothFamilyEquiv_symm_apply
    (f : {f : C(P, M ≃ₘ^n⟮I, J⟯ N) //
      ContMDiff (I'.prod I) J n fun z : P × M ↦ f z.1 z.2}) (p : P) :
    (ofSmoothFamilyEquiv.symm f).val p = f.val p := by
  -- The inverse equivalence takes the underlying family and its smooth-adjoint proof.
  rfl

variable [LocallyCompactSpace E]

/-- The adjoint of every continuous family of diffeomorphisms is jointly continuous. -/
omit [ChartedSpace H' P] [IsManifold I' n P] in
theorem continuous_adjoint (f : C(P, M ≃ₘ^n⟮I, J⟯ N)) :
    Continuous fun z : P × M ↦ f z.1 z.2 := by
  fun_prop

namespace SmoothFamily

/-- The topology on smooth families induced by the joint weak Whitney topology on adjoints. -/
omit [CompactSpace M] [LocallyCompactSpace E] in
@[instance_reducible]
noncomputable def jointWeakWhitneyTopology :
    TopologicalSpace (SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N)
      (n := n)) :=
  .induced adjoint ContMDiffMap.manifoldWeakWhitneyTopology

/-- The joint weak Whitney topology is induced by the adjoint. -/
omit [CompactSpace M] [LocallyCompactSpace E] in
theorem isInducing_adjoint :
    @IsInducing (SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N) (n := n))
      C^n⟮I'.prod I, P × M; J, N⟯ jointWeakWhitneyTopology
      ContMDiffMap.manifoldWeakWhitneyTopology adjoint := by
  constructor
  -- This is the defining induced topology.
  rfl

/-- The topology on smooth families induced by compact-open convergence in the diffeomorphism
space. -/
omit [LocallyCompactSpace E] in
@[instance_reducible]
noncomputable def compactOpenTopology :
    TopologicalSpace (SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N)
      (n := n)) :=
  .induced ofSmoothFamily ContinuousMap.compactOpen

/-- The compact-open topology is induced by `ofSmoothFamily`. -/
omit [LocallyCompactSpace E] in
theorem isInducing_ofSmoothFamily :
    @IsInducing (SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N) (n := n))
      C(P, M ≃ₘ^n⟮I, J⟯ N) compactOpenTopology ContinuousMap.compactOpen ofSmoothFamily := by
  constructor
  -- This is the defining induced topology.
  rfl

variable [LocallyCompactSpace E']

attribute [local instance] jointWeakWhitneyTopology

/-- The smooth-families map is continuous from the joint weak Whitney topology to the
compact-open topology. -/
theorem continuous_ofSmoothFamily :
    @Continuous (SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N) (n := n))
      C(P, M ≃ₘ^n⟮I, J⟯ N) jointWeakWhitneyTopology ContinuousMap.compactOpen
      ofSmoothFamily := by
  let c : SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N) (n := n) →
      C(P, C^n⟮I, M; J, N⟯) := fun f ↦ ContMDiffMap.manifoldWeakWhitneyCurry f.adjoint
  have hc : @Continuous _ _ jointWeakWhitneyTopology ContinuousMap.compactOpen c :=
    ContMDiffMap.continuous_manifoldWeakWhitneyCurry.comp continuous_induced_dom
  let _ : LocallyCompactSpace H' := I'.locallyCompactSpace
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace H' P
  have he : Continuous (fun q : SmoothFamily (I := I) (I' := I') (J := J) (P := P) (M := M)
      (N := N) (n := n) × P ↦ (c q.1) q.2) :=
    ContinuousEval.continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd)
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_weakWhitney_iff.mpr
  refine he.congr fun ⟨f, p⟩ ↦ ?_
  apply ContMDiffMap.ext
  intro x
  simp only [c, ContMDiffMap.manifoldWeakWhitneyCurry_apply, SmoothFamily.ofSmoothFamily_apply,
    coe_toContMDiffMap, SmoothFamily.adjoint_apply, Function.uncurry_apply_pair]

/-- Compact-open convergence on smooth families is coarser than joint weak Whitney convergence
of their adjoints. -/
theorem jointWeakWhitney_le_compactOpen :
    jointWeakWhitneyTopology (I := I) (I' := I') (J := J) (P := P) (M := M) (N := N) (n := n) ≤
      compactOpenTopology :=
  continuous_ofSmoothFamily.le_induced

end SmoothFamily

end Diffeomorph
