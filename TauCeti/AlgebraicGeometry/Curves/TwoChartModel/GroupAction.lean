/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.ProjectiveEmbedding.Automorphism
public import TauCeti.AlgebraicGeometry.GroupAction.HigherGenusCurve
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Genus

/-!
# Group schemes inducing the automorphisms of a curve of genus at least two

Let `k` be algebraically closed and `F / k` a function field of genus `g ≥ 2`, with two-chart
model `X`, and let `G` be a group scheme locally of finite type over `k` acting on `X`. Every
`k`-automorphism `σ` of `F` induces an automorphism `X(σ)` of `X`
(`TauCeti.AlgebraicGeometry.twoChartModel.homOfAlgHom`), and `σ` is determined by it. Say that a
rational point `p` of `G` *induces* `σ` when translation by `p` is `X(σ)`.

Translation by a rational point of the identity component `G⁰` is the identity of `X`
(`TauCeti.AlgebraicGeometry.translation_eq_refl_of_mem_identityComponentPoints`), so such a point
induces only the identity automorphism, and two points in the same coset of `G⁰(k)` induce the same
automorphism. Hence, if every automorphism of `F` is induced by some rational point of `G` and
`G⁰(k)` has finite index in `G(k)` (for instance when `G` is of finite type), then `F` has at most
`[G(k) : G⁰(k)]` automorphisms, and in particular finitely many.

This is the final step of Rosenlicht's proof that a curve of genus at least two has finitely many
automorphisms, in which `G` is the stabilizer of the equations of a pluricanonical model. There,
`X` is embedded into a projective space `Proj (Sym_k L(D))` by the sections of a pole divisor `D`
whose linear equivalence class is automorphism-invariant, and each rational point of `G` acts on
the projective space by the projective transformation of a twist `f ↦ u σ(f)` of `L(D)`. If the
embedding intertwines translation by `p` with this projective transformation, then `p` induces `σ`
(`TauCeti.AlgebraicGeometry.twoChartModel.comp_toProjSymmetricAlgebra_eq_iff`), so the same
conclusions hold with this hypothesis.

## Main results

* `TauCeti.AlgebraicGeometry.twoChartModel.eq_one_of_translation_hom_left_eq_homOfAlgHom`: a
  rational point of the identity component induces only the identity automorphism.
* `TauCeti.AlgebraicGeometry.twoChartModel.natCard_algEquiv_le_index_identityComponentPoints`
  and `TauCeti.AlgebraicGeometry.twoChartModel.finite_algEquiv_of_forall_exists_translation`:
  if the rational points of `G` induce every automorphism, there are at most
  `[G(k) : G⁰(k)]` of them, and finitely many.
* `TauCeti.AlgebraicGeometry.twoChartModel.eq_one_of_translation_comp_toProjSymmetricAlgebra_eq`
  and
  `TauCeti.AlgebraicGeometry.twoChartModel.finite_algEquiv_of_forall_exists_translation_comp_toProjSymmetricAlgebra`:
  when the points act on a projective embedding of the model by the projective transformations
  of twists `f ↦ u σ(f)`, a twist compatible with a rational point of the identity component has
  `σ = 1`, and if every automorphism `σ` has such a twist compatible with some rational point,
  then there are finitely many automorphisms.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, proof of the theorem, p. 4.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.twoChartModel

open Divisor

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
  {hF : IsFunctionField k F} {x : F} {hx : x ≠ 0} (hxt : Transcendental k x)
  {G : Grp (Over (Spec (.of k)))} [LocallyOfFiniteType G.X.hom]
  [ModObj G.X (Over.mk (twoChartModel hF hx ↘ Spec (.of k)))]

/-- Points of `G` in the same coset of the identity component induce the same automorphism. -/
private theorem eq_of_translation_hom_left_eq_homOfAlgHom (hg : 2 ≤ genus k F)
    {p q : 𝟙_ (Over (Spec (.of k))) ⟶ G.X} (hpq : p⁻¹ * q ∈ G.identityComponentPoints)
    {σ τ : F ≃ₐ[k] F}
    (hp : (translation (Over.mk (twoChartModel hF hx ↘ Spec (.of k))) p).hom.left =
      homOfAlgHom hF hF hx hx hxt hxt σ.toAlgHom)
    (hq : (translation (Over.mk (twoChartModel hF hx ↘ Spec (.of k))) q).hom.left =
      homOfAlgHom hF hF hx hx hxt hxt τ.toAlgHom) :
    σ = τ := by
  have := smoothOfRelativeDimension_one_of_perfectField (hF := hF) (hx := hx) hxt
  rw [translation_eq_translation_of_inv_mul_mem_identityComponentPoints
    ((genus_functionField hxt).symm ▸ hg) hpq, hq] at hp
  -- The morphism of the model induced by `τ` pulls rational functions back along `τ`.
  exact AlgEquiv.ext fun z ↦ by
    simpa using ((eq_homOfAlgHom_iff hF hF hx hx σ.toAlgHom _).mp hp z).symm

/-- **A point of the identity component induces only the identity.** Over an algebraically closed
field `k`, let a group scheme `G` locally of finite type act on the two-chart model of a function
field `F / k` of genus at least two. If translation by a rational point of the identity component
of `G` is the automorphism of the model induced by `σ ∈ Aut(F / k)`, then `σ` is the identity. -/
theorem eq_one_of_translation_hom_left_eq_homOfAlgHom (hg : 2 ≤ genus k F)
    {p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X} (hp : p ∈ G.identityComponentPoints)
    {σ : F ≃ₐ[k] F}
    (h : (translation (Over.mk (twoChartModel hF hx ↘ Spec (.of k))) p).hom.left =
      homOfAlgHom hF hF hx hx hxt hxt σ.toAlgHom) :
    σ = 1 :=
  -- The unit point induces the identity automorphism.
  eq_of_translation_hom_left_eq_homOfAlgHom hxt hg (q := 1) (by rwa [_root_.mul_one, inv_mem_iff]) h
    (by rw [translation_one, Iso.refl_hom, Over.id_left]; exact (homOfAlgHom_id hF hx).symm)

/-- Points inducing every automorphism embed the automorphism group into the component group: a
choice of inducing point for each `σ ∈ Aut(F / k)` determines `σ` by its coset of `G⁰(k)`. -/
private theorem nonempty_algEquiv_embedding_quotient (hg : 2 ≤ genus k F)
    (h : ∀ σ : F ≃ₐ[k] F, ∃ p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X,
      (translation (Over.mk (twoChartModel hF hx ↘ Spec (.of k))) p).hom.left =
        homOfAlgHom hF hF hx hx hxt hxt σ.toAlgHom) :
    Nonempty ((F ≃ₐ[k] F) ↪ (𝟙_ (Over (Spec (.of k))) ⟶ G.X) ⧸ G.identityComponentPoints) := by
  choose p hp using h
  exact ⟨⟨fun σ ↦ (p σ : _ ⧸ G.identityComponentPoints), fun σ τ hστ ↦
    eq_of_translation_hom_left_eq_homOfAlgHom hxt hg (QuotientGroup.eq.mp hστ) (hp σ) (hp τ)⟩⟩

/-- **Points inducing every automorphism bound the automorphism group by the component group.**
Over an algebraically closed field `k`, let a group scheme `G` locally of finite type act on the
two-chart model of a function field `F / k` of genus at least two, and suppose that the rational
points of the identity component have finite index in those of `G`. If every `σ ∈ Aut(F / k)` is
induced by a rational point of `G`, in the sense that translation by the point is the automorphism
of the model induced by `σ`, then `F` has at most `[G(k) : G⁰(k)]` automorphisms. -/
theorem natCard_algEquiv_le_index_identityComponentPoints
    [G.identityComponentPoints.FiniteIndex] (hg : 2 ≤ genus k F)
    (h : ∀ σ : F ≃ₐ[k] F, ∃ p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X,
      (translation (Over.mk (twoChartModel hF hx ↘ Spec (.of k))) p).hom.left =
        homOfAlgHom hF hF hx hx hxt hxt σ.toAlgHom) :
    Nat.card (F ≃ₐ[k] F) ≤ G.identityComponentPoints.index :=
  have := Subgroup.finite_quotient_of_finiteIndex (H := G.identityComponentPoints)
  have ⟨e⟩ := nonempty_algEquiv_embedding_quotient hxt hg h
  Finite.card_le_of_embedding e

/-- **Points inducing every automorphism make the automorphism group finite** (Rosenlicht, §2).
Over an algebraically closed field `k`, let a group scheme `G` locally of finite type act on the
two-chart model of a function field `F / k` of genus at least two, and suppose that the rational
points of the identity component have finite index in those of `G`, as they do when `G` has
finitely many connected components. If every `σ ∈ Aut(F / k)` is induced by a rational point of
`G`, then `F` has finitely many `k`-automorphisms. -/
theorem finite_algEquiv_of_forall_exists_translation [G.identityComponentPoints.FiniteIndex]
    (hg : 2 ≤ genus k F)
    (h : ∀ σ : F ≃ₐ[k] F, ∃ p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X,
      (translation (Over.mk (twoChartModel hF hx ↘ Spec (.of k))) p).hom.left =
        homOfAlgHom hF hF hx hx hxt hxt σ.toAlgHom) :
    Finite (F ≃ₐ[k] F) :=
  have := Subgroup.finite_quotient_of_finiteIndex (H := G.identityComponentPoints)
  have ⟨e⟩ := nonempty_algEquiv_embedding_quotient hxt hg h
  Finite.of_injective e e.injective

section ProjectiveEmbedding

variable {z : Fˣ} (hzt : Transcendental k (z : F))
  (hgen : ∀ n ≠ 0, riemannRochSpace (n • poles hF z) ≤ riemannRochSpace (poles hF z) ^ n)
  [ModObj G.X (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k)))]

include hzt in
/-- **A twist compatible with a point of the identity component has trivial field automorphism.**
Over an algebraically closed field `k`, let `F / k` be a function field of genus at least two and
`z ∈ Fˣ` transcendental, whose pole divisor `D = (z)_∞` has section ring generated in degree one,
so that the two-chart model `X` embeds into `Proj (Sym_k L(D))` by `ι`. Let a group scheme `G`
locally of finite type act on `X`. If `ι` intertwines translation by a rational point of the
identity component of `G` with the projective transformation induced by a twist `f ↦ u σ(f)` of
`L(D)`, then `σ` is the identity: the twist may still multiply by a nontrivial scalar, but its
underlying field automorphism is trivial. -/
theorem eq_one_of_translation_comp_toProjSymmetricAlgebra_eq (hg : 2 ≤ genus k F)
    {p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X} (hp : p ∈ G.identityComponentPoints)
    {σ : F ≃ₐ[k] F} {u : Fˣ} (hD : poles hF z = σ • poles hF z - principal hF u)
    (h : (translation (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))) p).hom.left ≫
        toProjSymmetricAlgebra hF z hgen =
      toProjSymmetricAlgebra hF z hgen ≫
        (Proj.symmetricAlgebraMapIso k (riemannRochSpaceTwistEquiv σ hF u hD)).hom) :
    σ = 1 :=
  eq_one_of_translation_hom_left_eq_homOfAlgHom hzt hg hp
    ((comp_toProjSymmetricAlgebra_eq_iff hF hzt σ u hD hgen _).mp h)

include hzt in
/-- **Points acting by twists make the automorphism group finite** (Rosenlicht, §2). Over an
algebraically closed field `k`, let `F / k` be a function field of genus at least two and
`z ∈ Fˣ` transcendental, whose pole divisor `D = (z)_∞` has section ring generated in degree one,
so that the two-chart model `X` embeds into `Proj (Sym_k L(D))` by `ι`. Let a group scheme `G`
locally of finite type act on `X`, with the rational points of its identity component of finite
index. Suppose that for every `σ ∈ Aut(F / k)` there are `u ∈ Fˣ` with `σ • D - D = div u` and a
rational point `p` of `G` such that `ι` intertwines translation by `p` with the projective
transformation induced by the twist `f ↦ u σ(f)` of `L(D)`. Then `F` has finitely many
`k`-automorphisms. -/
theorem finite_algEquiv_of_forall_exists_translation_comp_toProjSymmetricAlgebra
    [G.identityComponentPoints.FiniteIndex] (hg : 2 ≤ genus k F)
    (h : ∀ σ : F ≃ₐ[k] F, ∃ (u : Fˣ) (hD : poles hF z = σ • poles hF z - principal hF u)
      (p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X),
      (translation (Over.mk (twoChartModel hF z.ne_zero ↘ Spec (.of k))) p).hom.left ≫
          toProjSymmetricAlgebra hF z hgen =
        toProjSymmetricAlgebra hF z hgen ≫
          (Proj.symmetricAlgebraMapIso k (riemannRochSpaceTwistEquiv σ hF u hD)).hom) :
    Finite (F ≃ₐ[k] F) :=
  finite_algEquiv_of_forall_exists_translation hzt hg fun σ ↦
    have ⟨u, hD, p, hp⟩ := h σ
    ⟨p, (comp_toProjSymmetricAlgebra_eq_iff hF hzt σ u hD hgen _).mp hp⟩

end ProjectiveEmbedding

end TauCeti.AlgebraicGeometry.twoChartModel
