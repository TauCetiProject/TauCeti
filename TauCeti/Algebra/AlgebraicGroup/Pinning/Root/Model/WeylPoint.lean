/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isomorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.LieAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.WeylPoint
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.Lie.Presentation.Serre.DoubleBond
import TauCeti.Algebra.Lie.Presentation.Serre.SingleBond
import TauCeti.Algebra.Lie.Presentation.Serre.TripleBond
import TauCeti.Algebra.Lie.Sl2.EigenspaceMap

/-!
# Representatives of the simple reflections in a pinned reductive group

Let `G` be a split reductive group over a field `k` of characteristic zero, with a pinning and a
root model `M` of a based root datum `(P, b)` on its torus `T`. The simple root vector `Xᵢ` belongs
to a unique `sl₂`-triple `(hᵢ, Xᵢ, Yᵢ)` with `hᵢ` the simple coroot. So the pinning determines the
rational point `nᵢ = exp(Xᵢ) exp(-Yᵢ) exp(Xᵢ)` of `G`. This file proves the properties of these
points that Tits established for the corresponding elements of a Chevalley group:

* `nᵢ` normalizes `T` and represents the simple reflection `sᵢ`;
* the `nᵢ` satisfy the braid relations;
* isomorphisms that preserve the pinnings permute them.

The group is not assumed to be semisimple or simply connected, and no Chevalley basis is chosen.
Each statement is deduced from the Lie algebra. For the first one, a point acts on `T` as its
adjoint action on `Lie T` prescribes
(`BialgHom.conjugatesBy_iff_basePointsRepresentation_tangentVector`). For the second one, `G` has a
faithful finite-dimensional representation, in which the `nᵢ` are the Weyl units of a Serre system.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.simpleLoweringVector`: the vector `Yᵢ`.
* `TauCeti.SplitMaximalTorus.RootModel.simpleWeylPoint`: the point `nᵢ`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.conjugatesBy_simpleWeylPoint` and
  `TauCeti.SplitMaximalTorus.RootModel.conjugatesBy_prod_map_simpleWeylPoint`: the point `nᵢ`
  represents `sᵢ`, and a product of these points represents the product of the reflections.
* `TauCeti.SplitMaximalTorus.RootModel.prod_map_simpleWeylPoint_braidWord`: the braid relations.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.mapDomain_simpleWeylPoint`: pinned isomorphisms
  match the points `nᵢ`.

## References

* J. Tits, *Normalisateurs de tores. I. Groupes de Coxeter étendus*, J. Algebra 4 (1966), 96–116.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapters 3 and 6.
-/

public section

open BialgHom TauCeti.Bialgebra WithConv

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {k : Type u} [Field k] [CharZero k]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} (M : p.torus.RootModel p.borel b)

/-! ### The simple `sl₂`-triples -/

/-- **The simple lowering vector** `Yᵢ` of a pinned group: the vector that completes the simple
coroot and the simple root vector `Xᵢ` to an `sl₂`-triple. -/
noncomputable def simpleLoweringVector : b.support → Module.Dual k (CotangentSpace k H) :=
  M.exists_isPinning.choose

/-- The vectors of `Lie T`, the simple root vectors and the simple lowering vectors are a pinning of
the Lie algebra. -/
theorem isPinning : KacMoody.IsPinning (b.cartanRealization k) M.torusVector M.simpleRootVector
    M.simpleLoweringVector :=
  M.exists_isPinning.choose_spec

/-- The simple coroot, the simple root vector and the simple lowering vector of a node form an
`sl₂`-triple. -/
theorem isSl2Triple (i : b.support) :
    IsSl2Triple (M.torusVector ((b.cartanRealization k).coroot i)) (M.simpleRootVector i)
      (M.simpleLoweringVector i) :=
  M.isPinning.isSerreSystem.isSl2Triple (by simp) <| (map_ne_zero_iff _ M.torusVector_injective).mpr
    ((b.cartanRealization k).coroot_linearIndependent.ne_zero i)

/-- The simple lowering vector is the only one that completes the simple coroot and the simple root
vector to an `sl₂`-triple. -/
theorem simpleLoweringVector_eq_iff {i : b.support} {y : Module.Dual k (CotangentSpace k H)} :
    M.simpleLoweringVector i = y ↔
      IsSl2Triple (M.torusVector ((b.cartanRealization k).coroot i)) (M.simpleRootVector i) y :=
  ⟨fun h ↦ h ▸ M.isSl2Triple i, fun t ↦ (M.isSl2Triple i).f_eq_of_isSl2Triple k t⟩

/-- The simple `sl₂`-triple of a node in the model of the Lie algebra by derivations. -/
theorem isSl2Triple_cotangentDualLieEquiv (i : b.support) :
    IsSl2Triple
      (Derivation.cotangentDualLieEquiv (M.torusVector ((b.cartanRealization k).coroot i)))
      (Derivation.cotangentDualLieEquiv (M.simpleRootVector i))
      (Derivation.cotangentDualLieEquiv (M.simpleLoweringVector i)) :=
  (M.isSl2Triple i).mapLieEquiv (Derivation.cotangentDualLieEquiv (R := k) (H := H))

/-! ### The representatives of the simple reflections -/

/-- **The representative of a simple reflection** given by the pinning: the rational point
`nᵢ = exp(Xᵢ) exp(-Yᵢ) exp(Xᵢ)`. -/
noncomputable def simpleWeylPoint (i : b.support) : WithConv (H →ₐ[k] k) :=
  (M.isSl2Triple_cotangentDualLieEquiv i).weylPoint

/-- The representative of a simple reflection is the Weyl point of the simple `sl₂`-triple. -/
theorem simpleWeylPoint_def (i : b.support) :
    M.simpleWeylPoint i = (M.isSl2Triple_cotangentDualLieEquiv i).weylPoint :=
  (rfl)

/-- **The point `nᵢ` represents the simple reflection `sᵢ`**: it normalizes the torus and acts on
the characters as `sᵢ`. -/
theorem conjugatesBy_simpleWeylPoint (i : b.support) :
    p.torus.coordinateMap.hom.ConjugatesBy (M.simpleWeylPoint i)
      (M.characterAut (RootPairing.Equiv.reflection P i)).toMonoidHom := by
  have h := (conjugatesBy_iff_basePointsRepresentation_tangentVector
    (X := ULift.{u} (Fin r) →₀ ℤ) (π := p.torus.coordinateMap.hom) (n := M.simpleWeylPoint i)
    (w := AddMonoidHom.toMultiplicative.symm
      (M.characterAut (RootPairing.Equiv.reflection P i)).toMonoidHom)).mpr fun c ↦ ?_
  · simpa using h
  obtain ⟨v, rfl⟩ : ∃ v : X →ₗ[ℤ] k, v ∘ₗ M.characterEquiv.symm.toLinearMap = c :=
    ⟨c ∘ₗ M.characterEquiv.toLinearMap, LinearMap.ext fun x ↦ by simp⟩
  have hv := (M.isSl2Triple i).basePointsRepresentation_adjoint_weylPoint (y := M.torusVector v)
    (M.isPinning.lie_cartan_positive v i) (M.isPinning.lie_cartan_negative v i)
  rw [← map_smul, ← map_sub, torusVector_apply M v] at hv
  refine hv.trans ((M.torusVector_apply _).trans (congrArg _ (LinearMap.ext fun x ↦ ?_)))
  simp [RootPairing.Equiv.reflection_smul, RootPairing.reflection_apply, mul_comm]

attribute [local instance 100] LieRing.ofAssociativeRing in
open CoxeterSystem in
/-- **The braid relations.** For two simple roots with Coxeter entry `m`, the two alternating
products of `nᵢ` and `nⱼ` of length `m` are equal. -/
theorem prod_map_simpleWeylPoint_braidWord (i j : b.support) :
    ((braidWord (coxeterMatrixOfBase P b) i j).map M.simpleWeylPoint).prod =
      ((braidWord (coxeterMatrixOfBase P b) j i).map M.simpleWeylPoint).prod := by
  have := M.finite_index
  -- It suffices to compare the operators in a faithful finite-dimensional representation `V`.
  obtain ⟨V, hV⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  let : Module ℚ V := Module.compHom V (algebraMap ℚ k)
  let ρ := Comodule.basePointsRepresentation (R := k) (H := H) V
  have hρ : Function.Injective ρ := fun g g' h ↦
    Comodule.pointsAction_injective_of_isFaithful hV <| LinearEquiv.toLinearMap_injective <| by
      simpa only [ρ, Comodule.basePointsRepresentation_eq_conj_endOfPoint,
        EmbeddingLike.apply_eq_iff_eq, Comodule.pointsAction_toLinearMap] using h
  -- The differential carries the pinning of the Lie algebra to a Serre system of operators on `V`,
  -- and the operators of the points `nᵢ` are its Weyl units.
  let d : Module.Dual k (CotangentSpace k H) →ₗ⁅k⁆ Module.End k V :=
    (Comodule.differential (R := k) (H := H) (M := V)).comp
      (Derivation.cotangentDualLieEquiv (R := k) (H := H)).toLieHom
  have hE (i : b.support) : IsNilpotent (d (M.simpleRootVector i)) :=
    (M.isSl2Triple_cotangentDualLieEquiv i).isNilpotent_differential_e
  have hF (i : b.support) : IsNilpotent (d (M.simpleLoweringVector i)) :=
    (M.isSl2Triple_cotangentDualLieEquiv i).symm.isNilpotent_differential_e
  have hs := (M.isPinning.isSerreSystem.map d).changeScalars (S := ℚ)
  have hw : ρ ∘ M.simpleWeylPoint = Units.coeHom _ ∘ fun i ↦ weylUnit (hE i) (hF i) := by
    ext1 i
    simp only [ρ, Function.comp_apply, simpleWeylPoint, Units.coeHom_apply, coe_weylUnit,
      IsSl2Triple.basePointsRepresentation_weylPoint]
    simp only [d, LieHom.comp_apply, LieEquiv.coe_toLieHom]
  have hC (i j : b.support) : b.cartanMatrix.transpose i j = P.pairing j i := by
    simpa using b.algebraMap_cartanMatrixIn_apply ℤ j i
  apply hρ
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map, hw, ← List.map_map, ← List.map_map,
    ← map_list_prod, ← map_list_prod]
  refine congrArg _ (b.prod_map_braidWord_eq_of_rankTwo _ (fun i j h ↦ ?_) (fun i j h h' ↦ ?_)
    (fun i j h h' ↦ ?_) (fun i j h h' ↦ ?_) i j)
  · exact hs.commute_weylUnit_of_cartan_eq_zero ((hC i j).trans h.2) _ _ _ _
  · exact hs.weylUnit_braid_of_cartan_eq_neg_one (by simp) (by simp) ((hC i j).trans h')
      ((hC j i).trans h) _ _ _ _
  · exact (hs.weylUnit_braid_of_cartan_eq_neg_two (by simp) (by simp) ((hC j i).trans h)
      ((hC i j).trans h') _ _ _ _).symm
  · exact (hs.weylUnit_braid_of_cartan_eq_neg_three (by simp) (by simp) ((hC j i).trans h)
      ((hC i j).trans h') _ _ _ _).symm

/-- **The product of the points `nᵢ` along a word represents the product of the reflections.** A
point acts on the characters from the right, so the action is that of the inverse Weyl element. The
word need not be reduced. -/
theorem conjugatesBy_prod_map_simpleWeylPoint [Finite ι] [P.IsReduced] (l : List b.support) :
    p.torus.coordinateMap.hom.ConjugatesBy (l.map M.simpleWeylPoint).prod
      (M.characterAut ((weylCoxeterSystem P b).wordProd l : P.weylGroup)⁻¹).toMonoidHom := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil, CoxeterSystem.wordProd_nil, Subgroup.coe_one, inv_one, map_one]
    exact conjugatesBy_one
  | cons i l ih =>
    have h := (M.conjugatesBy_simpleWeylPoint i).mul ih
    rw [CoxeterSystem.wordProd_cons, weylCoxeterSystem_simple, Subgroup.coe_mul, mul_inv_rev,
      map_mul, RootPairing.weylGroup.coe_ofIdx, RootPairing.Equiv.reflection_inv, List.map_cons,
      List.prod_cons]
    exact h

/-! ### Pinned isomorphisms -/

section IsPinnedIso

variable {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y'] {P' : RootDatum ι' X' Y'}
  {b' : P'.Base} {H' : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H'] [Algebra.Smooth k H']
  {p' : Pinning k H' r} {M} {M' : p'.torus.RootModel p'.borel b'} {g : P.Equiv P'} {e : H ≅ H'}

omit [CharZero k] in
/-- **A pinned isomorphism on the Lie algebras of the tori.** The vector of `v` goes to the vector
of the composite of `v` with `g`. -/
theorem IsPinnedIso.dualCotangentMap_torusVector (h : M.IsPinnedIso M' g e) (v : X' →ₗ[ℤ] k) :
    Derivation.dualCotangentMap e.hom.hom (M'.torusVector v) =
      M.torusVector (v ∘ₗ g.weightEquiv.toLinearMap) :=
  M'.dualCotangentMap_torusVector M
    (by rw [h.hom_comp_coordinateMap, torusHom_weightEquiv]) v

/-- **A pinned isomorphism matches the simple lowering vectors.** -/
theorem IsPinnedIso.dualCotangentMap_simpleLoweringVector (h : M.IsPinnedIso M' g e)
    (i : b.support) (j : b'.support) (hij : g.indexEquiv i = j) :
    Derivation.dualCotangentMap e.hom.hom (M'.simpleLoweringVector j) =
      M.simpleLoweringVector i := by
  have hc : Derivation.dualCotangentMap e.hom.hom
      (M'.torusVector ((b'.cartanRealization k).coroot j)) =
        M.torusVector ((b.cartanRealization k).coroot i) := by
    rw [h.dualCotangentMap_torusVector]
    congr 1
    ext x
    simpa [← hij] using congrArg (Int.cast (R := k)) (g.coroot'_weightEquiv i x)
  have t := (M'.isSl2Triple j).map
    { Derivation.dualCotangentMap e.hom.hom with
      map_lie' := BialgHom.dualCotangentMap_lie e.hom.hom _ _ }
    (hc.trans_ne (M.isSl2Triple i).h_ne_zero)
  exact (M.simpleLoweringVector_eq_iff.mpr
    (hc ▸ h.dualCotangentMap_simpleRootVector i j hij ▸ t)).symm

/-- **A pinned isomorphism matches the representatives of the simple reflections.** -/
theorem IsPinnedIso.mapDomain_simpleWeylPoint (h : M.IsPinnedIso M' g e) (i : b.support)
    (j : b'.support) (hij : g.indexEquiv i = j) :
    e.hom.hom.mapDomain (M'.simpleWeylPoint j) = M.simpleWeylPoint i := by
  rw [simpleWeylPoint_def, simpleWeylPoint_def]
  refine IsSl2Triple.mapDomain_weylPoint _ _ _ ?_ ?_
  · rw [← h.dualCotangentMap_simpleRootVector i j hij, Derivation.cotangentDualLieEquiv_apply,
      Derivation.cotangentDualLieEquiv_apply, Derivation.cotangentLinearEquiv_dualCotangentMap]
  · rw [← h.dualCotangentMap_simpleLoweringVector i j hij, Derivation.cotangentDualLieEquiv_apply,
      Derivation.cotangentDualLieEquiv_apply, Derivation.cotangentLinearEquiv_dualCotangentMap]

end IsPinnedIso

end TauCeti.SplitMaximalTorus.RootModel
