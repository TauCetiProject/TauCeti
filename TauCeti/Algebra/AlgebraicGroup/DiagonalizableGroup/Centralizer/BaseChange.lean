/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Adjoint
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Weight.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors

/-!
# Central homomorphisms from a diagonalizable group to a base change

Let `G` be an affine group over a field `E`, with coordinate ring `H`, and let `L` be a field over
`E`. This file studies the homomorphisms `ν : D(X) → G_L` from the diagonalizable group of a
commutative group `X` that are central in `G_L`, but need not be defined over `E`. The criteria are
in terms of representations of `G` over `E`. The main example is the Newton morphism of a point of
`G(L)`, for which `X = ℚ`: it is central exactly when the point is *basic*.

Centrality is meant scheme-theoretically (`TauCeti.HopfAlgebra.IsCentralPoint`): over every
commutative `L`-algebra, `ν` maps the points of `D(X)` to points that commute with all points of
`G`. If `G` is smooth and geometrically connected, then `ν` is central exactly when it acts
trivially on the adjoint representation, that is, when `L ⊗[E] Lie G` has only the trivial weight.
The criteria for a faithful representation and for `GL_n` need only a commutative monoid `X`.

## Main results

* `BialgHom.isCentralPoint_iff_weightSpace_adjoint_eq_top`: the criterion in terms of the adjoint
  representation.
* `BialgHom.isCentralPoint_of_comp_map`: centrality can be tested after composition with a
  homomorphism `G → G'` with central kernel.
* `BialgHom.isCentralPoint_of_weightSpace_eq_top`: a homomorphism with only one weight on a faithful
  representation is central.
* `BialgHom.isCentralPoint_iff_exists_weightSpace_standardComodule_eq_top`: a homomorphism to `GL_n`
  is central if and only if it has only one weight on the standard representation.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open CategoryTheory TauCeti WithConv
open scoped TensorProduct

namespace BialgHom

universe u w

variable {E L : Type u} [Field E] [Field L] [Algebra E L] {X : Type w}

attribute [local instance] Comodule.baseChange

/-- **A homomorphism `D(X) → G_L` with only one weight on a faithful representation of `G` is
central.** -/
theorem isCentralPoint_of_weightSpace_eq_top [CommMonoid X] {H V : Type u} [CommRing H]
    [HopfAlgebra E H] [AddCommMonoid V] [Module E V] [Comodule E H V]
    (hV : Comodule.IsFaithful (k := E) (H := H) (V := V))
    {ν : L ⊗[E] H →ₐc[L] MonoidAlgebra L X} {x : X}
    (hx : DiagonalizableGroup.weightSpace (L ⊗[E] V) ν.toCoalgHom x = ⊤) :
    HopfAlgebra.IsCentralPoint (toConv ν.toAlgHom) :=
  HopfAlgebra.isCentralPoint_of_endOfPoint_one_tmul_eq_tmul (hV.baseChange (K := L)) fun v ↦
    (DiagonalizableGroup.mem_weightSpace_iff_endOfPoint _ _ _ v).mp (hx ▸ Submodule.mem_top)

section Smooth

variable [CommGroup X] [Small.{u} X] {G : FiniteTypeCommHopfAlgCat.{u, u} E} [Algebra.Smooth E G]
  {ν : L ⊗[E] G →ₐc[L] MonoidAlgebra L X}

attribute [local instance] Derivation.adjointComodule

/-- **The adjoint criterion for centrality.** Let `G` be a smooth geometrically connected affine
group of finite type over `E`. A homomorphism `ν : D(X) → G_L` is central if and only if the scalar
extension `L ⊗[E] Lie G` of the adjoint representation has only the trivial weight for `ν`, that is,
its subspace of trivial weight is everything. -/
theorem isCentralPoint_iff_weightSpace_adjoint_eq_top
    (hG : geometricallyConnectedCommHopfAlgProperty E G.obj) :
    HopfAlgebra.IsCentralPoint (toConv ν.toAlgHom) ↔ DiagonalizableGroup.weightSpace
      (L ⊗[E] Module.Dual E (Bialgebra.CotangentSpace E G)) ν.toCoalgHom 1 = ⊤ := by
  let G' := FiniteTypeCommHopfAlgCat.baseChange (K := L) G
  have : Algebra.Smooth L G' := FiniteTypeCommHopfAlgCat.smooth_baseChange_iff.mpr ‹_›
  have hG' : geometricallyConnectedCommHopfAlgProperty L G'.obj := hG.baseChange E L G.obj
  refine ((isCentralPoint_iff_nontrivialAdjointWeights_eq_empty hG' ν).trans
    (Derivation.nontrivialAdjointWeights_eq_empty_iff _)).trans ?_
  rw [Derivation.adjointWeightSpace_eq_map_weightSpace (R := E) (S := L) (H := G)]
  exact Submodule.map_eq_top_iff

/-- **Centrality can be tested modulo a central subgroup.** Let `G` be a smooth geometrically
connected affine group of finite type over `E`, and let `f` be the coordinate map of a homomorphism
`G → G'` with central kernel. If `D(X) → G_L → G'_L` is central, then so is `ν : D(X) → G_L`. This
applies to `G → G / Z(G)`. -/
theorem isCentralPoint_of_comp_map (hG : geometricallyConnectedCommHopfAlgProperty E G.obj)
    {K : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E K] {f : K ⟶ G.obj}
    (hf : (CommHopfAlgCat.kernelHopfIdeal f).IsCentral)
    (hν : HopfAlgebra.IsCentralPoint
      (toConv (ν.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) f.hom)).toAlgHom)) :
    HopfAlgebra.IsCentralPoint (toConv ν.toAlgHom) := by
  let G' := FiniteTypeCommHopfAlgCat.baseChange (K := L) G
  have : Algebra.Smooth L G' := FiniteTypeCommHopfAlgCat.smooth_baseChange_iff.mpr ‹_›
  have hG' : geometricallyConnectedCommHopfAlgProperty L G'.obj := hG.baseChange E L G.obj
  refine isCentralPoint_of_isCentral_kernelHopfIdeal hG'
    (f := CommHopfAlgCat.baseChangeMap (K := L) f) ?_ hν
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal]
  exact CommHopfAlgCat.isCentral_baseChangeHopfIdeal hf

end Smooth

section GeneralLinear

variable [CommMonoid X] {n : ℕ}

attribute [local instance] GeneralLinear.standardComodule

/-- **Central homomorphisms `D(X) → GL_n`.** A homomorphism `ν : D(X) → GL_n` over `L` is central if
and only if it has only one weight on the standard representation. For `n = 0` every character is
such a weight. -/
theorem isCentralPoint_iff_exists_weightSpace_standardComodule_eq_top
    {ν : L ⊗[E] GeneralLinear.coordinateHopfAlgebra E n →ₐc[L] MonoidAlgebra L X} :
    HopfAlgebra.IsCentralPoint (toConv ν.toAlgHom) ↔
      ∃ x, DiagonalizableGroup.weightSpace (L ⊗[E] (Fin n → E)) ν.toCoalgHom x = ⊤ := by
  refine ⟨fun hν ↦ ?_, fun ⟨_, hx⟩ ↦
    isCentralPoint_of_weightSpace_eq_top (GeneralLinear.isFaithful_standardComodule E n) hx⟩
  let e := TensorProduct.piScalarRight E L L (Fin n)
  rcases subsingleton_or_nontrivial (L ⊗[E] (Fin n → E)) with _ | _
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨x, hx⟩ := DiagonalizableGroup.exists_weightSpace_ne_bot (L ⊗[E] (Fin n → E))
    ν.toCoalgHom
  obtain ⟨w, hw, hw₀⟩ := (Submodule.ne_bot_iff _).mp hx
  refine ⟨x, eq_top_iff.mpr fun v _ ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · exact zero_mem _
  -- `GL_n(L)` preserves the weight space, and it is transitive on nonzero vectors.
  obtain ⟨g, hg⟩ := TauCeti.exists_smul_eq_of_ne_zero (e.map_ne_zero_iff.mpr hw₀)
    (e.map_ne_zero_iff.mpr hv)
  let g' := GeneralLinear.generalLinearToPoint (R := E) n g
  have hgw : Comodule.endOfPoint (Fin n → E) g'.ofConv w = v := by
    refine e.injective ((LinearMap.congr_fun
      (GeneralLinear.piScalarRight_comp_endOfPoint E n g') w).trans (Eq.trans ?_ hg))
    simp [g', e, Units.smul_def, Matrix.smul_eq_mulVec]
  -- A central homomorphism is normalized by every point, with trivial action on the characters.
  have h := DiagonalizableGroup.basePointsRepresentation_mem_weightSpace ν
    (AlgHom.baseChangePointsMulEquiv (K := L) g') (MulEquiv.refl X)
    (by rw [hν.comp_pointConjugationAlgHom_eq_self]; ext; simp) hw
  rwa [MulEquiv.refl_apply, Comodule.basePointsRepresentation_baseChangePointsMulEquiv, hgw] at h

end GeneralLinear

end BialgHom
