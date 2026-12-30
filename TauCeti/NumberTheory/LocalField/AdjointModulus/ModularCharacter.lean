/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.NumberTheory.LocalField.AdjointModulus.Basic
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.GroupScheme.Equidimensional
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Measure.Haar.InnerAutomorphism
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.Topology.Algebra.PointTopology.Scheme.Manifold.Haar

/-!
# The modular character of a smooth affine group over a local field

Let `E` be a nonarchimedean local field of any characteristic, and let `G = Spec H` be an affine
group over a commutative ring `k` with a homomorphism to `E`, for instance `k = E`, whose base
change to `E` is smooth. The group of points `G(E) = WithConv (H →ₐ[k] E)` is locally compact, and
its modular character is the adjoint modulus

`Δ(g) = |det Ad(g)|_E`

(`TauCeti.LocalIntegration.modularCharacter_eq_adjointModulus`). In other words the image of a left
Haar measure `μ` under right translation by `g` is `|det Ad(g)|_E • μ`. This is the convention of
`MeasureTheory.Measure.modularCharacter`; some authors call the inverse of `Δ` the modulus.

The proof applies the theorem
`mulEquivHaarChar_eq_normalizedAbsoluteValue_det_dualCotangentMap` in the namespace
`TauCeti.SchemePointTopology`, on automorphisms of the Lie group of points of a smooth group scheme,
to conjugation by `g`. That theorem is about points as morphisms of schemes, for a smooth
group of a given relative dimension over a normed local field; here the points are algebra
homomorphisms, no dimension is given, the topology is that of a valuative local field, and `G` may
be defined over a subring.

Smoothness cannot be dropped in characteristic `p`: for `G = αₚ ⋊ 𝔾ₘ`, with `𝔾ₘ` acting on `αₚ` by
scaling, `G(E) = Eˣ` is commutative, but `|det Ad(t)|_E = |t|_E`.

## Main results

* `TauCeti.LocalIntegration.modularCharacter_eq_adjointModulus`: the modular character of `G(E)`.
* `TauCeti.LocalIntegration.map_mul_right_eq_adjointModulus_smul`: right translation of a left Haar
  measure.
* `TauCeti.LocalIntegration.isMulRightInvariant_iff_adjointModulus_eq_one`: `G(E)` is unimodular
  exactly when the adjoint modulus is trivial.
* `TauCeti.LocalIntegration.isMulRightInvariant_of_subsingleton_groupLike`: `G(E)` is unimodular if
  `G` has no nontrivial characters.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, Theorem 3.71, p. 196, and the calculation of the modulus of an automorphism on
  p. 197. The source assumes characteristic zero, which is not needed here.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5, p. 16.
-/

public section

open AlgebraicGeometry CategoryTheory MeasureTheory WithConv
open scoped NNReal TauCeti.PointTopology TauCeti.SchemePointTopology TensorProduct

universe u

namespace TauCeti.LocalIntegration

open MonObj in
/-- The points of the affine group scheme `Spec H`, as algebra homomorphisms and as morphisms of
schemes, are isomorphic topological groups, by the functor `Spec`. -/
private theorem exists_continuousMulEquiv_points (K H : Type u) [CommRing K] [TopologicalSpace K]
    [CommRing H] [Bialgebra K H] :
    ∃ e : WithConv (H →ₐ[K] K) ≃ₜ*
        SchemePointTopology.Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom,
      ∀ x, (e x).val = Spec.map (CommRingCat.ofHom (x.ofConv : H →+* K)) := by
  -- `Spec` is multiplicative by Mathlib and a homeomorphism by `affineHomeomorph`.
  let e₀ : WithConv (H →ₐ[K] K) ≃*
      SchemePointTopology.Points (R := K) ((Spec (.of H)).asOver (Spec (.of K))).hom :=
    Spec.mapMulEquiv.trans
      (SchemePointTopology.overHomMulEquiv K ((Spec (.of H)).asOver (Spec (.of K))))
  have he₀ (x : WithConv (H →ₐ[K] K)) :
      (e₀ x).val = Spec.map (CommRingCat.ofHom (x.ofConv : H →+* K)) :=
    (congrArg Subtype.val (congrFun (SchemePointTopology.coe_overHomMulEquiv _) _)).trans
      (SchemePointTopology.overHomEquiv_apply_val (Spec.mapMulEquiv x))
  let h := PointTopology.isHomeomorph_ofConv.homeomorph.trans
    (SchemePointTopology.affineHomeomorph (k := K) (R := K) H)
  have hh (x : WithConv (H →ₐ[K] K)) : h x = e₀ x := Subtype.ext <| by
    rw [he₀]
    exact (congrArg Subtype.val (SchemePointTopology.affineHomeomorph_apply H x.ofConv)).trans
      (Spec.homEquivAlgHom_symm_apply_val x.ofConv)
  refine ⟨{ h with map_mul' := fun x y ↦ ?_ }, fun x ↦ (congrArg Subtype.val (hh x)).trans (he₀ x)⟩
  exact (hh _).trans ((map_mul e₀ x y).trans (congrArg₂ (· * ·) (hh x).symm (hh y).symm))

/-- `modularCharacter_eq_adjointModulus` for a group over a normed local field. -/
private theorem modularCharacter_eq_adjointModulus_of_normed {K H : Type u} [CommRing H]
    [NontriviallyNormedField K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [HopfAlgebra K H] [Algebra.Smooth K H] (g : WithConv (H →ₐ[K] K)) :
    Measure.modularCharacter g = adjointModulus K H K g := by
  let φ := (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom
  let G := (Spec (.of H)).asOver (Spec (.of K))
  -- The structure morphism of `G` is `Spec.algebraMap K H` by definition.
  have hs : Smooth G.hom := smooth_Spec_algebraMap_iff.2 ‹Algebra.Smooth K H›
  obtain ⟨n, hn, -⟩ := GroupScheme.exists_smoothOfRelativeDimension G
  obtain ⟨e, he⟩ := exists_continuousMulEquiv_points K H
  -- By definition `hopfSpec` sends `H` to `G` (`TauCeti.hopfSpec_obj_eq_asOver`), so the
  -- endomorphism `f` of `G` given by conjugation by `g` typechecks.
  let f : G ⟶ G := ((hopfSpec (.of K)).map (CommHopfAlgCat.ofHom φ).op).hom.hom
  have : IsMonHom f := ((hopfSpec (.of K)).map (CommHopfAlgCat.ofHom φ).op).hom.isMonHom_hom
  have hf : f.left = Spec.map (CommRingCat.ofHom (φ : H →+* H)) := hopfSpec_map_hom_hom_left _
  have : LocallyCompactSpace (SchemePointTopology.Points (R := K) G.hom) :=
    e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  borelize (SchemePointTopology.Points (R := K) G.hom)
  -- The modular character of `G(K)` at `g` is the scaling factor of conjugation by `g`.
  rw [adjointModulus_apply, ← Derivation.det_dualCotangentMap_pointConjugationBialgEquiv,
    ← e.modularCharacter_apply, ← mulEquivHaarChar_conj]
  refine SchemePointTopology.mulEquivHaarChar_eq_normalizedAbsoluteValue_det_dualCotangentMap
    (n := n) φ f hf _ fun y ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : e g * e x * (e g)⁻¹ = e (BialgHom.mapDomain φ x) := by
    rw [HopfAlgebra.mapDomain_pointConjugationBialgEquiv_self, map_mul, map_mul, map_inv]
  have hφ : ((BialgHom.mapDomain φ x).ofConv : H →+* K) = (x.ofConv : H →+* K).comp φ := by
    ext
    simp
  refine (ContinuousAut.conj_apply (e g) (e x)).trans (hx.trans (Subtype.ext ?_))
  rw [SchemePointTopology.mapMonoidHom_apply, SchemePointTopology.map_val, he, he, hf, hφ,
    CommRingCat.ofHom_comp]
  -- A term, not `rw`: the composite passes through the scheme underlying `G`, which is `Spec H` by
  -- definition only.
  exact Spec.map_comp _ _

/-- `modularCharacter_eq_adjointModulus` for a group over the local field itself. -/
private theorem modularCharacter_eq_adjointModulus_self {E H : Type u} [Field E] [ValuativeRel E]
    [t : TopologicalSpace E] [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H]
    [Algebra.Smooth E H] (g : WithConv (H →ₐ[E] E)) :
    Measure.modularCharacter g = adjointModulus E H E g := by
  -- The topology `t` is that of the normalized absolute value, for which the formula is known.
  have key (t' : TopologicalSpace E) (_ : IsNonarchimedeanLocalField E)
      (ht : t' = @normalizedNormedFieldTopology E _ _ t _) :
      Measure.modularCharacter g = adjointModulus E H E g := by
    subst ht
    let _ := @normalizedNontriviallyNormedField E _ _ t _
    exact modularCharacter_eq_adjointModulus_of_normed g
  exact key t inferInstance (normalizedNormedField_topology_eq E).symm

variable {k : Type*} {H E : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [Field E] [Algebra k E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra.Smooth E (E ⊗[k] H)]

/-- **The modular character of a smooth affine group over a local field** is the normalized absolute
value of the determinant of the adjoint action: `Δ(g) = |det Ad(g)|_E`. The group may be defined
over any ring `k` with a homomorphism to `E`, and only its base change to `E` has to be smooth. The
group of points is then locally compact; this is an instance when `H` is of finite type over `k`. -/
theorem modularCharacter_eq_adjointModulus [LocallyCompactSpace (WithConv (H →ₐ[k] E))]
    (g : WithConv (H →ₐ[k] E)) :
    Measure.modularCharacter g = adjointModulus k H E g := by
  rw [← adjointModulus_baseChangePointsMulEquiv, ← modularCharacter_eq_adjointModulus_self,
    ← PointTopology.baseChangePointsContinuousMulEquiv_apply,
    ContinuousMulEquiv.modularCharacter_apply]

section Measure

variable (k H E) in
omit [Algebra.Smooth E (E ⊗[k] H)] in
/-- The points of a group whose base change to the local field is of finite type are a locally
compact and `σ`-compact space. -/
private theorem locallyCompactSpace_and_sigmaCompactSpace [Algebra.FiniteType E (E ⊗[k] H)] :
    LocallyCompactSpace (WithConv (H →ₐ[k] E)) ∧ SigmaCompactSpace (WithConv (H →ₐ[k] E)) := by
  have he := (PointTopology.baseChangePointsContinuousMulEquiv
    (k := k) (K := E) (A := H) (R := E)).toHomeomorph.isClosedEmbedding
  exact ⟨he.locallyCompactSpace, he.sigmaCompactSpace⟩

variable [MeasurableSpace (WithConv (H →ₐ[k] E))] [BorelSpace (WithConv (H →ₐ[k] E))]
  (μ : Measure (WithConv (H →ₐ[k] E))) [μ.IsHaarMeasure]

/-- **Right translation of a left Haar measure** on the points of a smooth affine group over a local
field: the image of `μ` under `x ↦ x * g` is `|det Ad(g)|_E • μ`. -/
theorem map_mul_right_eq_adjointModulus_smul (g : WithConv (H →ₐ[k] E)) :
    μ.map (· * g) = adjointModulus k H E g • μ := by
  obtain ⟨_, _⟩ := locallyCompactSpace_and_sigmaCompactSpace k H E
  rw [Measure.map_right_mul_eq_modularCharacter_smul_of_sigmaCompactSpace,
    modularCharacter_eq_adjointModulus]

/-- **Unimodularity.** A left Haar measure on the points of a smooth affine group over a local field
is right invariant if and only if the adjoint modulus is trivial. -/
theorem isMulRightInvariant_iff_adjointModulus_eq_one :
    μ.IsMulRightInvariant ↔ adjointModulus k H E = 1 := by
  obtain ⟨_, _⟩ := locallyCompactSpace_and_sigmaCompactSpace k H E
  rw [← Measure.modularCharacter_eq_one_iff_isMulRightInvariant μ, MonoidHom.ext_iff,
    MonoidHom.ext_iff]
  exact forall_congr' fun g ↦ by rw [← modularCharacter_eq_adjointModulus]

/-- **A smooth affine group without nontrivial characters is unimodular** at every local field: left
Haar measures on its points are right invariant. -/
theorem isMulRightInvariant_of_subsingleton_groupLike
    [Module.Free k (Bialgebra.CotangentSpace k H)] [Subsingleton (GroupLike k H)] :
    μ.IsMulRightInvariant :=
  (isMulRightInvariant_iff_adjointModulus_eq_one μ).2
    (adjointModulus_eq_one_of_subsingleton_groupLike k H E)

end Measure

end TauCeti.LocalIntegration
