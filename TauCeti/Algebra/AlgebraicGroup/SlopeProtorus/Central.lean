/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Center.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.Algebra.AlgebraicGroup.Hopf.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Center.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Center.Functoriality
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.Adjoint
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Central.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroVectors

/-!
# Central homomorphisms from the slope protorus

Let `G` be an affine group over a field `E`, with coordinate ring `H`, and let `L` be a field over
`E`. This file studies the homomorphisms `ν : D → G_L` from the slope protorus `D`, whose characters
are the rational numbers, that are central in `G_L`. The Newton morphism of a point of `G(L)` is
such a homomorphism `ν`, and it is central exactly when the point is *basic*.

Centrality is meant scheme-theoretically (`TauCeti.HopfAlgebra.IsCentralPoint`): over every
commutative `L`-algebra, `ν` maps the points of `D` to points that commute with all points of `G`.
If `G` is smooth and geometrically connected, then `ν` is central exactly when it acts trivially on
the adjoint representation, that is, when `L ⊗[E] Lie G` has only the weight `0`.

## Main definitions

* `TauCeti.SlopeProtorus.IsCentral ν`: the homomorphism `ν : D → G_L` is central.

## Main results

* `TauCeti.SlopeProtorus.isCentral_iff_forall_mem_centerDefiningIdeal`: `ν` is central if and only
  if it factors through the center of `G`.
* `TauCeti.SlopeProtorus.isCentral_iff_weightSpace_adjoint_eq_top`: the criterion in terms of the
  adjoint representation.
* `TauCeti.SlopeProtorus.IsCentral.comp_pointConjugationBialgEquiv_eq_self`,
  `TauCeti.SlopeProtorus.isCentral_comp_pointConjugationBialgEquiv_iff`: a central homomorphism is
  unchanged by conjugation, and conjugation preserves centrality.
* `TauCeti.SlopeProtorus.IsCentral.comp_map`, `TauCeti.SlopeProtorus.IsCentral.of_comp_map`: the
  behavior under a homomorphism `G → G'` which is dominant, respectively has central kernel.
* `TauCeti.SlopeProtorus.isCentral_of_weightSpace_eq_top`: `ν` is central if it has only one weight
  on a faithful representation.
* `TauCeti.SlopeProtorus.isCentral_iff_exists_weightSpace_standardComodule_eq_top`: for `GL_n` this
  is an equivalence for the standard representation.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §5.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open CategoryTheory Multiplicative WithConv
open scoped TensorProduct

namespace TauCeti.SlopeProtorus

universe u w

section Definition

variable {E L H : Type*} [Field E] [Field L] [Algebra E L] [CommRing H] [HopfAlgebra E H]
  {ν : L ⊗[E] H →ₐc[L] CoordinateRing L}

/-- **Central homomorphisms from the slope protorus.** For an affine group `G` over `E` with
coordinate ring `H`, a homomorphism `ν : D → G_L`, given by its coordinate map, is *central* if it
is a central point of `G_L` with values in the coordinate ring of `D`. Equivalently, it factors
through the scheme-theoretic center of `G`; see `isCentral_iff_forall_mem_centerDefiningIdeal`. -/
def IsCentral (ν : L ⊗[E] H →ₐc[L] CoordinateRing L) : Prop :=
  HopfAlgebra.IsCentralPoint (toConv (ν : L ⊗[E] H →ₐ[L] CoordinateRing L))

/-- The defining condition for `ν : D → G_L` to be central. -/
theorem isCentral_iff_isCentralPoint : IsCentral ν ↔
    HopfAlgebra.IsCentralPoint (toConv (ν : L ⊗[E] H →ₐ[L] CoordinateRing L)) :=
  Iff.rfl

/-- **A homomorphism `D → G_L` is central exactly when it factors through the center of `G`**: it
kills the functions on `G` that vanish on the center. -/
theorem isCentral_iff_forall_mem_centerDefiningIdeal :
    IsCentral ν ↔ ∀ x ∈ CommHopfAlgCat.centerDefiningIdeal (.of E H), ν (1 ⊗ₜ x) = 0 :=
  isCentral_iff_isCentralPoint.trans
    (CommHopfAlgCat.isCentralPoint_iff_forall_mem_centerDefiningIdeal _)

variable (E L H) in
/-- The trivial homomorphism `D → G_L` is central. -/
@[simp]
theorem isCentral_unitBialgHom_comp_counitBialgHom :
    IsCentral ((Bialgebra.unitBialgHom L (CoordinateRing L)).comp
      (Bialgebra.counitBialgHom L (L ⊗[E] H))) := by
  have h : toConv ((Bialgebra.unitBialgHom L (CoordinateRing L)).comp
      (Bialgebra.counitBialgHom L (L ⊗[E] H)) : L ⊗[E] H →ₐ[L] CoordinateRing L) = 1 :=
    ofConv_injective (AlgHom.ext fun x ↦ by simp [AlgHom.convOne_def, Algebra.ofId_apply])
  rw [isCentral_iff_isCentralPoint, h]
  exact HopfAlgebra.isCentralPoint_one

/-- If `G` is commutative, then every homomorphism `D → G_L` is central. -/
theorem isCentral_of_isCocomm [Coalgebra.IsCocomm E H] (ν : L ⊗[E] H →ₐc[L] CoordinateRing L) :
    IsCentral ν :=
  isCentral_iff_isCentralPoint.mpr (HopfAlgebra.isCentralPoint_of_isCocomm _)

/-- **A central homomorphism is unchanged by conjugation** by a point `g` of `G_L`. -/
theorem IsCentral.comp_pointConjugationBialgEquiv_eq_self (hν : IsCentral ν)
    (g : WithConv (L ⊗[E] H →ₐ[L] L)) :
    ν.comp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom = ν := by
  refine BialgHom.coe_toAlgHom_injective (toConv_injective ?_)
  have hconj := HopfAlgebra.comp_pointConjugationAlgHom g
    (toConv (ν : L ⊗[E] H →ₐ[L] CoordinateRing L))
  rw [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom,
    ← ((isCentral_iff_isCentralPoint.mp hν).commute _).eq, mul_inv_cancel_right] at hconj
  rwa [BialgHom.comp_toAlgHom]

/-- Conjugation by a point `g` of `G_L` preserves and reflects centrality. -/
@[simp]
theorem isCentral_comp_pointConjugationBialgEquiv_iff (g : WithConv (L ⊗[E] H →ₐ[L] L)) :
    IsCentral (ν.comp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom) ↔ IsCentral ν := by
  simpa only [BialgHom.mapDomain_apply, isCentral_iff_isCentralPoint, BialgHom.comp_toAlgHom] using
    HopfAlgebra.isCentralPoint_mapDomain_bialgEquiv_iff (HopfAlgebra.pointConjugationBialgEquiv g)
      (toConv (ν : L ⊗[E] H →ₐ[L] CoordinateRing L))

end Definition

/-- **Dominant homomorphisms preserve centrality.** Let `f` be the coordinate map of a homomorphism
`G → G'`. If `f` is injective and `ν : D → G_L` is central, then so is `D → G_L → G'_L`. -/
theorem IsCentral.comp_map {E L : Type*} {H H' : Type w} [Field E] [Field L] [Algebra E L]
    [CommRing H] [HopfAlgebra E H] [CommRing H'] [HopfAlgebra E H']
    {ν : L ⊗[E] H →ₐc[L] CoordinateRing L} (hν : IsCentral ν) {f : H' →ₐc[E] H}
    (hf : Function.Injective f) :
    IsCentral (ν.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) f)) := by
  have hfL : Function.Injective (Bialgebra.TensorProduct.map (BialgHom.id L L) f) := by
    rw [BialgHom.coe_tensorProduct_map_id]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hf
  simpa only [BialgHom.mapDomain_apply, isCentral_iff_isCentralPoint, BialgHom.comp_toAlgHom] using
    (isCentral_iff_isCentralPoint.mp hν).mapDomain_of_injective hfL

attribute [local instance] Comodule.baseChange

/-- **A homomorphism `D → G_L` with only one weight on a faithful representation is central.** -/
theorem isCentral_of_weightSpace_eq_top {E L H V : Type u} [Field E] [Field L] [Algebra E L]
    [CommRing H] [HopfAlgebra E H] [AddCommMonoid V] [Module E V] [Comodule E H V]
    {ν : L ⊗[E] H →ₐc[L] CoordinateRing L}
    (hV : Comodule.IsFaithful (k := E) (H := H) (V := V)) {q : ℚ}
    (hq : DiagonalizableGroup.weightSpace (L ⊗[E] V) ν.toCoalgHom (ofAdd q) = ⊤) :
    IsCentral ν :=
  isCentral_iff_isCentralPoint.mpr <|
    HopfAlgebra.isCentralPoint_of_endOfPoint_one_tmul_eq_tmul (hV.baseChange (K := L)) fun x ↦
      (DiagonalizableGroup.mem_weightSpace_iff_endOfPoint _ _ _ x).mp (hq ▸ Submodule.mem_top)

section Smooth

variable {E L : Type u} [Field E] [Field L] [Algebra E L] {G : FiniteTypeCommHopfAlgCat.{u, u} E}
  [Algebra.Smooth E G] {ν : L ⊗[E] G →ₐc[L] CoordinateRing L}

attribute [local instance] Derivation.adjointComodule

/-- **The adjoint criterion for centrality.** Let `G` be a smooth geometrically connected affine
group of finite type over `E`. A homomorphism `ν : D → G_L` is central if and only if the scalar
extension `L ⊗[E] Lie G` of the adjoint representation has only the weight `0` for `ν`, that is, its
subspace of weight `0` is everything. -/
theorem isCentral_iff_weightSpace_adjoint_eq_top
    (hG : geometricallyConnectedCommHopfAlgProperty E G.obj) :
    IsCentral ν ↔ DiagonalizableGroup.weightSpace
      (L ⊗[E] Module.Dual E (Bialgebra.CotangentSpace E G)) ν.toCoalgHom (ofAdd (0 : ℚ)) = ⊤ := by
  let G' := FiniteTypeCommHopfAlgCat.baseChange (K := L) G
  have : Algebra.Smooth L G' := FiniteTypeCommHopfAlgCat.smooth_baseChange_iff.mpr ‹_›
  have hG' : geometricallyConnectedCommHopfAlgProperty L G'.obj := hG.baseChange E L G.obj
  refine (isCentral_iff_isCentralPoint.trans <|
    (BialgHom.isCentralPoint_iff_nontrivialAdjointWeights_eq_empty hG' ν).trans
      (Derivation.nontrivialAdjointWeights_eq_empty_iff _)).trans ?_
  rw [Derivation.adjointWeightSpace_eq_map_weightSpace (R := E) (S := L) (H := G), ofAdd_zero]
  exact Submodule.map_eq_top_iff

/-- **Centrality can be tested modulo a central subgroup.** Let `G` be a smooth geometrically
connected affine group of finite type over `E`, and let `f` be the coordinate map of a homomorphism
`G → G'` with central kernel. If `D → G_L → G'_L` is central, then so is `ν : D → G_L`. This applies
to `G → G / Z(G)`. -/
theorem IsCentral.of_comp_map (hG : geometricallyConnectedCommHopfAlgProperty E G.obj)
    {K : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E K] {f : K ⟶ G.obj}
    (hf : (CommHopfAlgCat.kernelHopfIdeal f).IsCentral)
    (hν : IsCentral (ν.comp (Bialgebra.TensorProduct.map (BialgHom.id L L) f.hom))) :
    IsCentral ν := by
  let G' := FiniteTypeCommHopfAlgCat.baseChange (K := L) G
  have : Algebra.Smooth L G' := FiniteTypeCommHopfAlgCat.smooth_baseChange_iff.mpr ‹_›
  have hG' : geometricallyConnectedCommHopfAlgProperty L G'.obj := hG.baseChange E L G.obj
  refine isCentral_iff_isCentralPoint.mpr <|
    BialgHom.isCentralPoint_of_isCentral_kernelHopfIdeal hG'
      (f := CommHopfAlgCat.baseChangeMap (K := L) f) ?_ (isCentral_iff_isCentralPoint.mp hν)
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_kernelHopfIdeal]
  exact CommHopfAlgCat.isCentral_baseChangeHopfIdeal hf

end Smooth

section GeneralLinear

variable {E L : Type u} [Field E] [Field L] [Algebra E L] {n : ℕ}

attribute [local instance] GeneralLinear.standardComodule

/-- **Central homomorphisms `D → GL_n`.** A homomorphism `ν : D → GL_n` over `L` is central if and
only if it has only one weight on the standard representation. For `n = 0` every rational number
is such a weight. -/
theorem isCentral_iff_exists_weightSpace_standardComodule_eq_top
    {ν : L ⊗[E] GeneralLinear.coordinateHopfAlgebra E n →ₐc[L] CoordinateRing L} :
    IsCentral ν ↔ ∃ q : ℚ, DiagonalizableGroup.weightSpace (L ⊗[E] (Fin n → E)) ν.toCoalgHom
      (ofAdd q) = ⊤ := by
  refine ⟨fun hν ↦ ?_, fun ⟨q, hq⟩ ↦
    isCentral_of_weightSpace_eq_top (GeneralLinear.isFaithful_standardComodule E n) hq⟩
  let e := TensorProduct.piScalarRight E L L (Fin n)
  rcases subsingleton_or_nontrivial (L ⊗[E] (Fin n → E)) with _ | _
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨q, hq⟩ := DiagonalizableGroup.exists_weightSpace_ne_bot (L ⊗[E] (Fin n → E))
    ν.toCoalgHom
  obtain ⟨w, hw, hw₀⟩ := (Submodule.ne_bot_iff _).mp hq
  refine ⟨q.toAdd, eq_top_iff.mpr fun x _ ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_mem _
  -- `GL_n(L)` preserves the weight space, and it is transitive on nonzero vectors.
  obtain ⟨g, hg⟩ := TauCeti.exists_smul_eq_of_ne_zero (e.map_ne_zero_iff.mpr hw₀)
    (e.map_ne_zero_iff.mpr hx)
  let g' := GeneralLinear.generalLinearToPoint (R := E) n g
  have hgw : Comodule.endOfPoint (Fin n → E) g'.ofConv w = x := by
    refine e.injective ((LinearMap.congr_fun
      (GeneralLinear.piScalarRight_comp_endOfPoint E n g') w).trans (Eq.trans ?_ hg))
    simp [g', e, Units.smul_def, Matrix.smul_eq_mulVec]
  have h := (isCentral_iff_isCentralPoint.mp hν).basePointsRepresentation_mem_weightSpace
    (AlgHom.baseChangePointsMulEquiv (K := L) g') hw
  rwa [Comodule.basePointsRepresentation_baseChangePointsMulEquiv, hgw] at h

end GeneralLinear

end TauCeti.SlopeProtorus
