/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.NaturalAction
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
import TauCeti.AlgebraicGeometry.GroupAction.TwistedInertia
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Graph
import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections

/-!
# The dimension of a twisted inertia, in terms of comodule algebras

Let an affine group scheme `G = Spec H` of finite type over a field `k` act on an affine scheme
`X = Spec B` of finite type, and let `f` be an endomorphism of `B`. The twisted inertia of `Spec f`
is the scheme of pairs `(g, p)` with `g • p = p ∘ f`. Its dimension is at most the dimension of `G`
if the orbits of the rational points of `X` cover the image of `(g, p) ↦ p`
(`TauCeti.topologicalKrullDim_twistedInertia_le`).

This file states the bound for a closed subscheme `Spec C` of the twisted inertia, and only with
algebra homomorphisms: the action on points is `AlgHom.pointAct`, and the hypothesis is about points
with values in algebraically closed extensions of `k`. Thus an application needs no scheme theory.

## Main declarations

* `TauCeti.ComoduleAlgebra.ringKrullDim_le_of_forall_geometricPoint`: the bound.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Lemma VIII.1.4.
-/

public section

open CategoryTheory WithConv AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.ComoduleAlgebra

universe u

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [ComoduleAlgebra k H B]

/-- The affine group scheme `G = Spec H` over `Spec k`. -/
local notation "𝐆[" k ", " H "]" =>
  Grp.X (Functor.obj (hopfSpec (CommRingCat.of k)) (op (CommHopfAlgCat.of k H)))

/-- The affine scheme `X = Spec B` over `Spec k`. -/
local notation "𝐗[" k ", " B "]" =>
  Functor.obj (algSpec (CommRingCat.of k)) (op (CommAlgCat.of k B))

attribute [local instance] specModObj

/-- The point of `Spec H` with values in `E` that an algebra homomorphism `H → E` gives. The
underlying scheme of `𝐆[k, H]` is `𝐗[k, H]` by definition. -/
private noncomputable def groupPoint {E : Type u} [CommRing E] [Algebra k E]
    (g : WithConv (H →ₐ[k] E)) : 𝐗[k, E] ⟶ 𝐆[k, H] :=
  (algSpec (.of k)).map (CommAlgCat.ofHom g.ofConv).op

/-- Each morphism of schemes from `Spec E` to `Spec H` over `Spec k` is the spectrum of an algebra
homomorphism. -/
private theorem exists_algSpec_map_eq {A E : Type u} [CommRing A] [Algebra k A] [CommRing E]
    [Algebra k E] (g : 𝐗[k, E] ⟶ 𝐗[k, A]) :
    ∃ g' : A →ₐ[k] E, (algSpec (.of k)).map (CommAlgCat.ofHom g').op = g :=
  ⟨algSpecHomEquivAlgHom (R := .of k) (.of k A) (.of k E) g, algSpec_map_algSpecHomEquivAlgHom ..⟩

/-- The action on algebra-valued points, for points of the group scheme `𝐆[k, H]`. -/
private theorem groupPoint_smul {E : Type u} [CommRing E] [Algebra k E]
    (g : WithConv (H →ₐ[k] E)) (p : B →ₐ[k] E) :
    groupPoint g • (algSpec (.of k)).map (CommAlgCat.ofHom p).op =
      (algSpec (.of k)).map (CommAlgCat.ofHom (p.pointAct g⁻¹)).op :=
  specModObj_smul_map_eq_pointAct k H B E g p

/-- The pair of algebra-valued points `(g, p)` is a point of the twisted inertia of `Spec f` if and
only if the translate of `p` by `g⁻¹` is `p ∘ f`. -/
private theorem groupPoint_smul_eq_iff (f : B →ₐ[k] B) {E : Type u} [CommRing E] [Algebra k E]
    (g : WithConv (H →ₐ[k] E)) (p : B →ₐ[k] E) :
    groupPoint g • (algSpec (.of k)).map (CommAlgCat.ofHom p).op =
        (algSpec (.of k)).map (CommAlgCat.ofHom p).op ≫
          (algSpec (.of k)).map (CommAlgCat.ofHom f).op ↔
      p.pointAct g⁻¹ = p.comp f := by
  rw [groupPoint_smul, ← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  exact congrArg CommAlgCat.Hom.hom (Quiver.Hom.op_inj
    ((algSpec.fullyFaithful (R := .of k)).map_injective h))

/-- If each pair `(g, p)` of `E`-points with `p.pointAct g⁻¹ = p ∘ f` has its second component in
the orbit of a rational point, then the same is true for the morphisms from `Spec E`. -/
private theorem exists_smul_toSection_eq (f : B →ₐ[k] B) {E : Type u} [CommRing E] [Algebra k E]
    (h : ∀ (g : WithConv (H →ₐ[k] E)) (p : B →ₐ[k] E), p.pointAct g⁻¹ = p.comp f →
      ∃ (q : B →ₐ[k] k) (a : WithConv (H →ₐ[k] E)), ((Algebra.ofId k E).comp q).pointAct a = p)
    (g : 𝐗[k, E] ⟶ 𝐆[k, H]) (p : 𝐗[k, E] ⟶ 𝐗[k, B])
    (hgp : g • p = p ≫ (algSpec (.of k)).map (CommAlgCat.ofHom f).op) :
    ∃ (q : B →ₐ[k] k) (a : 𝐗[k, E] ⟶ 𝐆[k, H]), a • (toUnit _ ≫ q.toSection) = p := by
  obtain ⟨g, rfl⟩ : ∃ g', groupPoint g' = g :=
    (exists_algSpec_map_eq (k := k) (A := H) (E := E) g).imp' toConv fun _ h ↦ h
  obtain ⟨p, rfl⟩ := exists_algSpec_map_eq p
  obtain ⟨q, a, rfl⟩ := h g p ((groupPoint_smul_eq_iff f g p).1 hgp)
  refine ⟨q, groupPoint a⁻¹, ?_⟩
  rw [AlgHom.toUnit_algSpec_comp_toSection, groupPoint_smul, inv_inv]

/-- The morphism to the twisted inertia given by a pair of points is inducing if the images of the
two points generate the algebra of values. -/
private theorem isInducing_lift (f : B →ₐ[k] B) {C : Type u} [CommRing C] [Algebra k C]
    (u : WithConv (H →ₐ[k] C)) (r : B →ₐ[k] C)
    (hs : Function.Surjective (Algebra.TensorProduct.productMap u.ofConv r))
    (c : 𝐗[k, C] ⟶ twistedInertia 𝐆[k, H] ((algSpec (.of k)).map (CommAlgCat.ofHom f).op))
    (hc : c ≫ twistedInertia.incl 𝐆[k, H] _ =
      lift (groupPoint u) ((algSpec (.of k)).map (CommAlgCat.ofHom r).op)) :
    Topology.IsInducing c.left := by
  have hi : Topology.IsInducing (c ≫ twistedInertia.incl 𝐆[k, H] _).left := by
    rw [hc]
    exact (isClosedImmersion_lift_algSpec_map u.ofConv r hs).isClosedEmbedding.isInducing
  exact .of_comp c.left.continuous (twistedInertia.incl 𝐆[k, H] _).left.continuous hi

/-- **The dimension of a closed subscheme of the twisted inertia.** Let `G = Spec H` be an affine
group scheme of finite type over a field `k`, let `B` be a finitely generated `H`-comodule algebra,
and let `f` be an endomorphism of the algebra `B`.

Let `(u, r)` be a pair of points of `G` and `Spec B` with values in `C`, such that the translate of
`r` by `u⁻¹` is `r ∘ f`. Let the images of `u` and `r` generate `C`, so that `Spec C` is a closed
subscheme of the twisted inertia of `Spec f`. Suppose that, for each algebraically closed extension
`E` of `k` and each such pair `(g, p)` with values in `E`, the point `p` is a translate of a
rational point of `Spec B`. Then the dimension of `C` is at most the dimension of `G`. -/
theorem ringKrullDim_le_of_forall_geometricPoint [Algebra.FiniteType k H] [Algebra.FiniteType k B]
    (f : B →ₐ[k] B) {C : Type u} [CommRing C] [Algebra k C] (u : WithConv (H →ₐ[k] C))
    (r : B →ₐ[k] C) (hur : r.pointAct u⁻¹ = r.comp f)
    (hs : Function.Surjective (Algebra.TensorProduct.productMap u.ofConv r))
    (h : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra k E] (g : WithConv (H →ₐ[k] E))
      (p : B →ₐ[k] E), p.pointAct g⁻¹ = p.comp f →
      ∃ (q : B →ₐ[k] k) (a : WithConv (H →ₐ[k] E)), ((Algebra.ofId k E).comp q).pointAct a = p) :
    ringKrullDim C ≤ ringKrullDim H := by
  have hc := isInducing_lift f u r hs (twistedInertia.lift _ _ _ _
    ((groupPoint_smul_eq_iff f u r).2 hur)) (twistedInertia.lift_incl _ _ _ _ _)
  have key := topologicalKrullDim_twistedInertia_le_of_geometricPoint 𝐆[k, H]
    ((algSpec (.of k)).map (CommAlgCat.ofHom f).op) (AlgHom.toSection (R := k) (A := B))
      fun E _ _ _ ↦ exists_smul_toSection_eq f (h E)
  -- The underlying schemes of `𝐗[k, C]` and `𝐆[k, H]` are `Spec C` and `Spec H` by definition
  -- (`hopfSpec_obj_X_left`).
  have h' : topologicalKrullDim (Spec (.of C)) ≤ topologicalKrullDim (Spec (.of H)) :=
    hc.topologicalKrullDim_le.trans key
  rwa [topologicalKrullDim_Spec, topologicalKrullDim_Spec] at h'

end TauCeti.ComoduleAlgebra
