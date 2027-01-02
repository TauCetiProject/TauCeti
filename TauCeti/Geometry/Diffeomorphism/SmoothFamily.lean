/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Curry

/-!
# Smooth families of diffeomorphisms and their topologies

A smooth family of diffeomorphisms `M → N` over a manifold `P` has a jointly `C^n` adjoint on
`P × M`. `Diffeomorph.ofSmoothFamilyEquiv` identifies these families with the continuous
diffeomorphism-valued maps on `P` with the same property.

There are two topologies on the set of these families: the joint weak Whitney topology of the
adjoints, and the compact-open topology of the continuous maps from `P` to the diffeomorphisms. The
first is finer. On the circle it is strictly finer, and there are continuous families which are not
smooth: see `TauCeti.Examples.Geometry.Diffeomorphism.SmoothFamily`.

## Main declarations

* `Diffeomorph.SmoothFamily`: families of diffeomorphisms with jointly `C^n` adjoint.
* `Diffeomorph.SmoothFamily.adjoint`, `Diffeomorph.SmoothFamily.toContinuousMap`: a smooth family as
  a `C^n` map on `P × M` and as a continuous map on `P`.
* `Diffeomorph.ofSmoothFamilyEquiv`: smooth families are the continuous families with jointly `C^n`
  adjoint.
* `Diffeomorph.SmoothFamily.jointWeakWhitneyTopology_le_compactOpenTopology`: the comparison of the
  two topologies.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {n : ℕ∞ω}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

variable (I' I J n P M N) in
/-- A family of `C^n` diffeomorphisms `M → N` over `P` whose adjoint `P × M → N` is `C^n`. -/
structure SmoothFamily where
  /-- The diffeomorphism at a parameter. Use the coercion to functions instead. -/
  toFun : P → M ≃ₘ^n⟮I, J⟯ N
  /-- The adjoint is `C^n`. Use `Diffeomorph.SmoothFamily.contMDiff` instead. -/
  contMDiff_toFun : ContMDiff (I'.prod I) J n fun z : P × M ↦ toFun z.1 z.2

namespace SmoothFamily

instance : FunLike (SmoothFamily I' I J n P M N) P (M ≃ₘ^n⟮I, J⟯ N) where
  coe := toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- The family given by a function with jointly `C^n` adjoint is that function. -/
@[simp]
theorem coe_mk (f : P → M ≃ₘ^n⟮I, J⟯ N)
    (hf : ContMDiff (I'.prod I) J n fun z : P × M ↦ f z.1 z.2) :
    ⇑(⟨f, hf⟩ : SmoothFamily I' I J n P M N) = f :=
  rfl

/-- The adjoint of a smooth family is `C^n`. -/
protected theorem contMDiff (f : SmoothFamily I' I J n P M N) :
    ContMDiff (I'.prod I) J n fun z : P × M ↦ f z.1 z.2 :=
  f.contMDiff_toFun

/-- Two smooth families are equal when their diffeomorphisms agree at every parameter. -/
@[ext]
theorem ext {f g : SmoothFamily I' I J n P M N} (h : ∀ p, f p = g p) : f = g :=
  DFunLike.ext f g h

/-- The adjoint of a smooth family, as a bundled `C^n` map. -/
def adjoint (f : SmoothFamily I' I J n P M N) : C^n⟮I'.prod I, P × M; J, N⟯ :=
  ⟨fun z ↦ f z.1 z.2, f.contMDiff⟩

/-- The adjoint evaluates the diffeomorphism at the given parameter. -/
@[simp]
theorem adjoint_apply (f : SmoothFamily I' I J n P M N) (z : P × M) : f.adjoint z = f z.1 z.2 :=
  (rfl)

/-- A smooth family is determined by its adjoint. -/
theorem adjoint_injective :
    Function.Injective (adjoint : SmoothFamily I' I J n P M N → C^n⟮I'.prod I, P × M; J, N⟯) :=
  fun f g h ↦ SmoothFamily.ext fun p ↦ Diffeomorph.ext fun x ↦ by
    simpa only [adjoint_apply] using DFunLike.congr_fun h (p, x)

variable [IsManifold I n M] [IsManifold J n N] [IsManifold I' n P]

/-- The topology on smooth families induced by the weak Whitney topology on adjoints. -/
@[instance_reducible]
noncomputable def jointWeakWhitneyTopology : TopologicalSpace (SmoothFamily I' I J n P M N) :=
  .induced adjoint ContMDiffMap.manifoldWeakWhitneyTopology

/-- The adjoint embeds the smooth families with their joint weak Whitney topology in the `C^n`
maps. -/
theorem isEmbedding_adjoint :
    @IsEmbedding (SmoothFamily I' I J n P M N) C^n⟮I'.prod I, P × M; J, N⟯
      jointWeakWhitneyTopology ContMDiffMap.manifoldWeakWhitneyTopology adjoint :=
  let _ := jointWeakWhitneyTopology (I' := I') (I := I) (J := J) (n := n) (P := P) (M := M) (N := N)
  ⟨.induced _, adjoint_injective⟩

variable [CompactSpace M]

/-- A smooth family, as a continuous map to the diffeomorphisms. -/
noncomputable def toContinuousMap (f : SmoothFamily I' I J n P M N) : C(P, M ≃ₘ^n⟮I, J⟯ N) :=
  ofSmoothFamily f f.contMDiff

/-- The continuous map underlying a smooth family is the original family at every parameter. -/
@[simp]
theorem toContinuousMap_apply (f : SmoothFamily I' I J n P M N) (p : P) :
    f.toContinuousMap p = f p :=
  ofSmoothFamily_apply f f.contMDiff p

/-- A smooth family is determined by its underlying continuous map. -/
theorem toContinuousMap_injective :
    Function.Injective
      (toContinuousMap : SmoothFamily I' I J n P M N → C(P, M ≃ₘ^n⟮I, J⟯ N)) :=
  fun f g h ↦ SmoothFamily.ext fun p ↦ by
    simpa only [toContinuousMap_apply] using DFunLike.congr_fun h p

/-- The topology on smooth families induced by the compact-open topology on continuous maps to the
diffeomorphisms. -/
@[instance_reducible]
noncomputable def compactOpenTopology : TopologicalSpace (SmoothFamily I' I J n P M N) :=
  .induced toContinuousMap ContinuousMap.compactOpen

/-- The smooth families with their compact-open topology are embedded in the continuous maps to the
diffeomorphisms. -/
theorem isEmbedding_toContinuousMap :
    @IsEmbedding (SmoothFamily I' I J n P M N) C(P, M ≃ₘ^n⟮I, J⟯ N)
      compactOpenTopology ContinuousMap.compactOpen toContinuousMap :=
  let _ := compactOpenTopology (I' := I') (I := I) (J := J) (n := n) (P := P) (M := M) (N := N)
  ⟨.induced _, toContinuousMap_injective⟩

end SmoothFamily

variable [IsManifold I n M] [IsManifold J n N] [IsManifold I' n P] [CompactSpace M]

/-- **Smooth families are the continuous families with jointly `C^n` adjoint.** -/
noncomputable def ofSmoothFamilyEquiv :
    SmoothFamily I' I J n P M N ≃ {f : C(P, M ≃ₘ^n⟮I, J⟯ N) //
      ContMDiff (I'.prod I) J n fun z : P × M ↦ f z.1 z.2} where
  toFun f := ⟨f.toContinuousMap, by
    simpa only [SmoothFamily.toContinuousMap_apply] using f.contMDiff⟩
  invFun f := ⟨f.val, f.property⟩
  left_inv f := SmoothFamily.ext fun p ↦ f.toContinuousMap_apply p
  right_inv f := Subtype.ext <| ContinuousMap.ext fun p ↦ SmoothFamily.toContinuousMap_apply _ p

/-- The continuous map that `ofSmoothFamilyEquiv` assigns to a smooth family is its underlying
continuous map. -/
@[simp]
theorem coe_ofSmoothFamilyEquiv (f : SmoothFamily I' I J n P M N) :
    (ofSmoothFamilyEquiv f : C(P, M ≃ₘ^n⟮I, J⟯ N)) = f.toContinuousMap :=
  (rfl)

/-- The inverse of `ofSmoothFamilyEquiv` keeps the diffeomorphisms of the family. -/
@[simp]
theorem ofSmoothFamilyEquiv_symm_apply
    (f : {f : C(P, M ≃ₘ^n⟮I, J⟯ N) //
      ContMDiff (I'.prod I) J n fun z : P × M ↦ f z.1 z.2}) (p : P) :
    ofSmoothFamilyEquiv.symm f p = f.val p :=
  (rfl)

namespace SmoothFamily

variable [LocallyCompactSpace E] [LocallyCompactSpace E']

/-- The continuous map underlying a smooth family depends continuously on the family, from the joint
weak Whitney topology to the compact-open topology. -/
theorem continuous_toContinuousMap :
    @Continuous (SmoothFamily I' I J n P M N) C(P, M ≃ₘ^n⟮I, J⟯ N) jointWeakWhitneyTopology
      ContinuousMap.compactOpen toContinuousMap := by
  let _ := jointWeakWhitneyTopology (I' := I') (I := I) (J := J) (n := n) (P := P) (M := M) (N := N)
  have hc : Continuous fun f : SmoothFamily I' I J n P M N ↦
      ContMDiffMap.manifoldWeakWhitneyCurry f.adjoint :=
    ContMDiffMap.continuous_manifoldWeakWhitneyCurry.comp isEmbedding_adjoint.continuous
  -- Postcomposition with the embedding `Diff(M, N) → C^n(M, N)` is an embedding.
  refine (ContinuousMap.isEmbedding_postcomp ⟨toContMDiffMap, continuous_toContMDiffMap⟩
    isEmbedding_toContMDiffMap).continuous_iff.mpr (hc.congr fun f ↦ ?_)
  refine ContinuousMap.ext fun p ↦ ContMDiffMap.ext fun x ↦ ?_
  simp

/-- The joint weak Whitney topology on smooth families is finer than their compact-open topology. -/
theorem jointWeakWhitneyTopology_le_compactOpenTopology :
    jointWeakWhitneyTopology ≤
      (compactOpenTopology : TopologicalSpace (SmoothFamily I' I J n P M N)) :=
  continuous_toContinuousMap.le_induced

end SmoothFamily

end Diffeomorph
