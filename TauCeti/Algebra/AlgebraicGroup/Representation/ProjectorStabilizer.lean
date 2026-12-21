/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.SubspaceStabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Subcomodule.Comap
public import TauCeti.Algebra.AlgebraicGroup.Representation.VectorStabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.LinearHom.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Linearly reductive closed subgroups as projector stabilizers

Let `Φ : M → H` be a comodule morphism from a finite-dimensional representation to the regular
representation whose image contains generators of the defining ideal `I` of a closed subgroup.
An equivariant projector of `M` onto the vectors that `Φ` sends into `I` has the closed subgroup
as its stabilizer in the conjugation representation on endomorphisms. The Hom comodule
identifies this vector with a tensor in the dual of `M` tensored with `M`. The case of a finite
regular subcomodule, with `Φ` its inclusion, is Chevalley's construction; allowing an arbitrary
`Φ` lets `M` be built from a given representation, such as the mixed tensors of a faithful one.

## Main results

* `HopfIdeal.stabilizerHopfIdeal_eq_of_isProj` identifies the stabilizer Hopf ideal of a given
  equivariant projector with the defining ideal.
* `HopfIdeal.exists_isProj_stabilizerHopfIdeal_eq` obtains such a projector when the subgroup is
  linearly reductive.
* `HopfIdeal.exists_finite_subcomodule_projector_stabilizer` specializes to a finite regular
  subcomodule when the defining ideal is finitely generated.

## References

* P. Deligne, *Hodge cycles on abelian varieties*, Proposition 3.1(b–c), pp. 22–23,
  <https://jmilne.org/math/Documents/Deligne82.pdf>. We use the projection onto the defining
  subspace directly in the endomorphism representation.
-/

public section

namespace TauCeti.HopfIdeal

universe u v

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k}

section Comap

variable {M : Type*} [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Finite k M]

/-- Let `Φ` be a comodule morphism from a finite representation `M` to the regular
representation whose image contains generators of `I`. A projector of `M` onto the vectors that
`Φ` sends into `I` has stabilizer Hopf ideal `I`, in the conjugation representation on
endomorphisms, if it is equivariant for the subgroup cut out by `I`. -/
theorem stabilizerHopfIdeal_eq_of_isProj (I : HopfIdeal k H) (Φ : Comodule.Hom k H M H)
    (hgen : I.toIdeal ≤ Ideal.span (Set.range Φ ∩ (I : Set H))) :
    letI : Comodule k (H ⧸ I.toIdeal) M :=
      Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
    ∀ (p : Comodule.Hom k (H ⧸ I.toIdeal) M M),
      LinearMap.IsProj (I.comapSubspace Φ.toLinearMap) p.toLinearMap →
      letI : Comodule k H (Module.End k M) := Comodule.linearHom
      Comodule.stabilizerHopfIdeal k H p.toLinearMap = I := by
  let : Comodule k (H ⧸ I.toIdeal) M :=
    Comodule.Corestrict (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
  let : Comodule k H (Module.End k M) := Comodule.linearHom
  intro p hp
  refine eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_
  ext g
  rw [Comodule.mem_quotientPointsSubgroup_stabilizerHopfIdeal_iff_endOfPoint,
    Comodule.endOfPoint_linearHom_one_tmul_eq_iff]
  constructor
  · intro hcomm
    apply I.mem_quotientPointsSubgroup_of_mapsTo_comapSubspace Φ hgen A g
    -- Commuting with the scalar-extended projector preserves its image.
    intro x hx
    rw [← hp.range, ← LinearMap.range_baseChange] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨Comodule.endOfPoint M g.ofConv y, LinearMap.congr_fun hcomm y⟩
  · intro hg
    -- The subgroup is the range of the underlying monoid hom, with the same point map.
    change g ∈ Set.range (CommHopfAlgCat.quotientPointsHom H I A) at hg
    obtain ⟨q, rfl⟩ := hg
    rw [CommHopfAlgCat.quotientPointsHom_apply, WithConv.ofConv_toConv]
    simpa only [Comodule.endOfPoint_corestrict] using
      Comodule.baseChange_comp_endOfPoint p q.ofConv

/-- Let `Φ` be a comodule morphism from a finite representation `M` to the regular
representation whose image contains generators of `I`. If the closed subgroup cut out by `I` is
linearly reductive, it is the scheme-theoretic stabilizer of a projector of `M` onto the vectors
that `Φ` sends into `I`, acting by conjugation on the endomorphisms of `M`. -/
theorem exists_isProj_stabilizerHopfIdeal_eq (I : HopfIdeal k H) (Φ : Comodule.Hom k H M H)
    (hgen : I.toIdeal ≤ Ideal.span (Set.range Φ ∩ (I : Set H)))
    (hred : Coalgebra.IsLinearlyReductive.{u, v, u} k (H ⧸ I.toIdeal)) :
    letI : Comodule k H (Module.End k M) := Comodule.linearHom
    ∃ p : Module.End k M, LinearMap.IsProj (I.comapSubspace Φ.toLinearMap) p ∧
      Comodule.stabilizerHopfIdeal k H p = I := by
  let f := (CommHopfAlgCat.mkQuotient H I).hom.toCoalgHom
  let : Comodule k (H ⧸ I.toIdeal) M := Comodule.Corestrict f
  let : Comodule k (H ⧸ I.toIdeal) H := Comodule.Corestrict f
  -- The vectors sent into `I` form the kernel of `Φ` followed by restriction to the subgroup.
  let ρ : Comodule.Hom k (H ⧸ I.toIdeal) M (H ⧸ I.toIdeal) :=
    f.toComoduleHom.comp (Comodule.corestrictHom f Φ)
  have hρ : ρ.ker.toSubmodule = I.comapSubspace Φ.toLinearMap := by
    ext x
    rw [Comodule.Hom.ker_toSubmodule, LinearMap.mem_ker, mem_comapSubspace]
    simp [ρ, f, Comodule.corestrictHom_toLinearMap, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨p, hp⟩ := Comodule.isCompletelyReducible_iff_forall_exists_hom.mp
    hred.isCompletelyReducible ρ.ker
  rw [hρ] at hp
  exact ⟨p.toLinearMap, hp, I.stabilizerHopfIdeal_eq_of_isProj Φ hgen p hp⟩

end Comap

/-- A linearly reductive closed subgroup with finitely generated defining ideal `I` is the
scheme-theoretic stabilizer of a projector in the conjugation representation on the
endomorphisms of a finite regular subcomodule `V`. The projector has image the functions in
`V` vanishing on the subgroup. This characterization holds over every commutative value algebra. -/
theorem exists_finite_subcomodule_projector_stabilizer (I : HopfIdeal k H) (hI : I.toIdeal.FG)
    (hred : Coalgebra.IsLinearlyReductive.{u, v, u} k (H ⧸ I.toIdeal)) :
    ∃ (V : Subcomodule k H H) (hV : Module.Finite k V),
      letI : Module.Finite k V := hV
      letI : Comodule k H (Module.End k V) := Comodule.linearHom
      ∃ p : Module.End k V, LinearMap.IsProj (I.definingSubspace V) p ∧
        Comodule.stabilizerHopfIdeal k H p = I := by
  obtain ⟨V, hFinite, hgen⟩ := I.exists_finite_subcomodule_generating hI
  -- The subcomodule and its underlying submodule have the same carrier and module structure.
  have hV : Module.Finite k V := hFinite
  refine ⟨V, hV, ?_⟩
  rw [definingSubspace_eq_comapSubspace]
  refine I.exists_isProj_stabilizerHopfIdeal_eq (Subcomodule.subtype V) ?_ hred
  rwa [Subcomodule.range_subtype]

end TauCeti.HopfIdeal
