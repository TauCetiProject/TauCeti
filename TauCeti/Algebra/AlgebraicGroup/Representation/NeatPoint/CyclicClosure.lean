/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.EigenvalueGroup
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.Connected.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
import TauCeti.Algebra.Coalgebra.Comodule.Finite.MatrixCoefficient
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.MonoidAlgebra.Torsion
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import TauCeti.RepresentationTheory.Basic
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.TensorProduct.PointSeparation

/-!
# The Zariski closure of the powers of a point

Let `G = Spec H` be an affine group over a field `k` and `γ ∈ G(k)` a rational point. The Zariski
closure `S` of the cyclic subgroup `{γⁿ : n ∈ ℤ}` is the closed subgroup cut out by
`TauCeti.HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)`: its coordinate ring is the Hopf quotient
`O(S) = H ⧸ I` (`CommHopfAlgCat.quotient`), where `I` consists of the functions vanishing at
every power of `γ` (`TauCeti.HopfIdeal.mem_vanishingIdeal_zpowers_iff`).

The **eigenvalue group** `Λ_γ = TauCeti.HopfAlgebra.eigenvalueSubgroup γ ≤ kˣ` consists of the units
`z` for which some function `f ∈ H` satisfies `f(γⁿ) = zⁿ` for every `n ∈ ℤ`. Such an `f` restricts
to a character of `S` whose value at `γ` is `z`, so `Λ_γ` is the group of values at `γ` of the
characters of `S`. By `TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint.EigenvalueGroup`,
`Λ_γ` is the set of eigenvalues in `k` of `γ` on the finite-dimensional representations of `G`,
and `γ` is neat exactly when `Λ_γ` is torsion free
(`TauCeti.HopfAlgebra.isNeatPoint_iff_isMulTorsionFree_eigenvalueSubgroup`).

Sending `z ∈ Λ_γ` to the class of a function realizing it defines an injective bialgebra map
`k[Λ_γ] → O(S)` (`TauCeti.HopfAlgebra.eigenvalueSubgroupBialgHom`): distinct characters `n ↦ zⁿ`
of `ℤ` are linearly independent. When `k` is algebraically closed and `γ` is semisimple, `γ` acts
diagonalizably on every finite-dimensional representation, so every function on `S` is a linear
combination of such characters and the map is an isomorphism
`k[Λ_γ] ≃ O(S)` (`TauCeti.HopfAlgebra.eigenvalueSubgroupBialgEquiv`). It is compatible with the
comultiplications, because pairs of powers of `γ` are dense in `S × S`, so `S` is the diagonalizable
group with character group `Λ_γ`.

The consequence is the characterization of neat semisimple points by their cyclic closures
(`TauCeti.HopfAlgebra.geometricallyConnected_quotient_vanishingIdeal_zpowers_iff_isNeatPoint`):
over an algebraically closed field, the Zariski closure of the powers of a semisimple point is
(geometrically) connected exactly when the point is neat. A connected closure always forces
neatness (`TauCeti.HopfAlgebra.isNeatPoint_of_connectedSpace`), since a torsion element of `Λ_γ`
gives a nontrivial idempotent of `k[Λ_γ] ⊆ O(S)`. For the converse, `k[Λ_γ]` is a domain when
`Λ_γ` is torsion free, and over an algebraically closed field connectedness of `S` is geometric
connectedness. If `G` is of finite type, then `Λ_γ` is finitely generated, so `S` is a torus exactly
when `γ` is neat.

Both hypotheses of the converse are needed. Over `k` of characteristic `p > 0`, the unipotent
point `γ = !![1, 1; 0, 1]` of `GL₂` is neat (its only eigenvalue is `1`), but `γᵖ = 1`, so its
closure is a finite group of order `p` and is disconnected. Over `ℝ`, a rotation of order `3` in
`SO₂` is semisimple and neat (its only real eigenvalue on any representation is `1`), but its
closure is the constant group `ℤ/3ℤ` (three real points), which is disconnected, while
`ℝ[Λ_γ] = ℝ`. In the other direction, the closure of `-1 ∈ 𝔾ₘ` is `μ₂`, which is disconnected,
and indeed `-1` is not neat. In characteristic zero, a nontrivial unipotent point has trivial
eigenvalue group but closure `𝔾ₐ`, so `k[Λ_γ] → O(S)` is not surjective without semisimplicity.

## Main declarations

* `TauCeti.HopfAlgebra.eigenvalueSubgroupBialgHom`: the injective bialgebra map
  `k[Λ_γ] → O(S)`.
* `TauCeti.HopfAlgebra.isMulFG_eigenvalueSubgroup`: `Λ_γ` is finitely generated when `G` is of
  finite type.
* `TauCeti.HopfAlgebra.eigenvalueSubgroupBialgEquiv`: for semisimple `γ` over an algebraically
  closed field, `k[Λ_γ] ≃ O(S)`.
* `TauCeti.HopfAlgebra.isNeatPoint_of_connectedSpace`: if `S` is connected, then `γ` is neat.
* `TauCeti.HopfAlgebra.geometricallyConnected_quotient_vanishingIdeal_zpowers`: for neat
  semisimple `γ` over an algebraically closed field, `S` is geometrically connected.
* `TauCeti.HopfAlgebra.geometricallyConnected_quotient_vanishingIdeal_zpowers_iff_isNeatPoint`:
  for semisimple `γ` over an algebraically closed field, `S` is geometrically connected exactly
  when `γ` is neat.
* `TauCeti.HopfAlgebra.torusCommHopfAlgProperty_quotient_vanishingIdeal_zpowers_iff_isNeatPoint`: if
  moreover `G` is of finite type, then `S` is a torus exactly when `γ` is neat.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math.
  J. 171 (2022), §2.1.8.
* A. Borel, *Linear Algebraic Groups*, second edition, Springer (1991), §8.4 and §8.7.
* J. S. Milne, *Algebraic Groups* (2017), §§12.a and 12.c.
-/

public section

open CategoryTheory WithConv Module
open scoped TensorProduct

namespace TauCeti

namespace HopfAlgebra

universe u v

section Closure

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- Two functions on the closure `S` of the powers of `γ` are equal when they agree at every power
`γⁿ`. -/
private theorem eq_of_forall_liftQuotientPoint_zpow_apply_eq {γ : WithConv (H →ₐ[k] k)}
    {x y : CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
      (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))}
    (h : ∀ n : ℤ, (CommHopfAlgCat.liftQuotientPoint (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) (CommAlgCat.of k k) (γ ^ n)
        fun f hf ↦ (HopfIdeal.mem_vanishingIdeal_zpowers_iff γ f).mp hf n).ofConv x =
      (CommHopfAlgCat.liftQuotientPoint (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) (CommAlgCat.of k k) (γ ^ n)
        fun f hf ↦ (HopfIdeal.mem_vanishingIdeal_zpowers_iff γ f).mp hf n).ofConv y) :
    x = y := by
  refine sub_eq_zero.mp (HopfIdeal.eq_zero_of_forall_liftQuotientPoint_apply_eq_zero _ _
    (Subgroup.forall_zpowers.mpr fun n ↦ ?_))
  rw [map_sub, sub_eq_zero]
  exact h n

/-- The class in `O(S)` of a function `f` with `f(γⁿ) = zⁿ` for every `n` is group-like: it is a
character of `S`. -/
private theorem isGroupLikeElem_mk_of_forall_zpow_apply_eq {γ : WithConv (H →ₐ[k] k)} {z : kˣ}
    {f : H} (hf : ∀ n : ℤ, (γ ^ n).ofConv f = ((z ^ n : kˣ) : k)) :
    IsGroupLikeElem k (Ideal.Quotient.mk _ f : CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
      (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))) where
  counit_eq_one := by
    -- The counit is evaluation at the point `γ⁰`.
    simpa [AlgHom.convOne_apply] using hf 0
  comul_eq_tmul_self := by
    set I := HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)
    let ev (n : ℤ) := (CommHopfAlgCat.liftQuotientPoint (CommHopfAlgCat.of k H) I
      (CommAlgCat.of k k) (γ ^ n) fun f hf ↦ (HopfIdeal.mem_vanishingIdeal_zpowers_iff γ f).mp hf n)
    have hsep (x : CommHopfAlgCat.quotient (CommHopfAlgCat.of k H) I)
        (hx : ∀ n, (ev n).ofConv x = 0) : x = 0 :=
      eq_of_forall_liftQuotientPoint_zpow_apply_eq fun n ↦ (hx n).trans (map_zero _).symm
    -- Pairs of powers of `γ` separate the points of `S × S`.
    refine sub_eq_zero.mp (tensor_eq_zero_of_forall_productMap_eq_zero
      (fun n ↦ (ev n).ofConv) (fun n ↦ (ev n).ofConv) hsep hsep _ fun m n ↦ ?_)
    have hval (n : ℤ) : (ev n).ofConv (Ideal.Quotient.mk _ f) = ((z ^ n : kˣ) : k) := by
      rw [CommHopfAlgCat.liftQuotientPoint_mk, hf]
    have hev (n : ℤ) : CommHopfAlgCat.quotientPointsHom (CommHopfAlgCat.of k H) I
        (CommAlgCat.of k k) (ev n) = γ ^ n :=
      CommHopfAlgCat.quotientPointsHom_liftQuotientPoint _ _ _ _ _
    have hmul : ev m * ev n = ev (m + n) :=
      CommHopfAlgCat.quotientPointsHom_injective _ _ _ <| by
        rw [map_mul, hev, hev, hev, zpow_add]
    rw [map_sub, sub_eq_zero]
    -- `productMap` is by definition the lift in the formula for the product of two points.
    refine (AlgHom.convMul_apply (ev m) (ev n) _).symm.trans ?_
    rw [hmul, hval, Algebra.TensorProduct.productMap_apply_tmul, hval, hval, zpow_add,
      Units.val_mul]

/-- The class in `O(S)` of a function realizing an element of the eigenvalue group, as a monoid
homomorphism to the group-like elements: it is the character of the closure with the given value
at `γ`. -/
private noncomputable def eigenvalueSubgroupGroupLikeHom (γ : WithConv (H →ₐ[k] k)) :
    eigenvalueSubgroup γ →* GroupLike k (CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
      (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))) where
  toFun z := ⟨_, isGroupLikeElem_mk_of_forall_zpow_apply_eq
    (mem_eigenvalueSubgroup_iff.mp z.property).choose_spec⟩
  map_one' := by
    refine GroupLike.val_injective (eq_of_forall_liftQuotientPoint_zpow_apply_eq fun n ↦ ?_)
    rw [CommHopfAlgCat.liftQuotientPoint_mk, GroupLike.val_one, map_one,
      (mem_eigenvalueSubgroup_iff.mp (eigenvalueSubgroup γ).one_mem).choose_spec, one_zpow,
      Units.val_one]
  map_mul' z w := by
    refine GroupLike.val_injective (eq_of_forall_liftQuotientPoint_zpow_apply_eq fun n ↦ ?_)
    rw [GroupLike.val_mul, map_mul, CommHopfAlgCat.liftQuotientPoint_mk,
      CommHopfAlgCat.liftQuotientPoint_mk, CommHopfAlgCat.liftQuotientPoint_mk,
      (mem_eigenvalueSubgroup_iff.mp (z * w).property).choose_spec,
      (mem_eigenvalueSubgroup_iff.mp z.property).choose_spec,
      (mem_eigenvalueSubgroup_iff.mp w.property).choose_spec, Subgroup.coe_mul, mul_zpow,
      Units.val_mul]

/-- The character of `S` attached to `z ∈ Λ_γ` takes the value `zⁿ` at `γⁿ`. -/
private theorem liftQuotientPoint_eigenvalueSubgroupGroupLikeHom (γ : WithConv (H →ₐ[k] k))
    (z : eigenvalueSubgroup γ) (n : ℤ) :
    (CommHopfAlgCat.liftQuotientPoint (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) (CommAlgCat.of k k) (γ ^ n)
        fun f hf ↦ (HopfIdeal.mem_vanishingIdeal_zpowers_iff γ f).mp hf n).ofConv
        (eigenvalueSubgroupGroupLikeHom γ z).val = (((z : kˣ) ^ n : kˣ) : k) :=
  (CommHopfAlgCat.liftQuotientPoint_mk _ _ _ _ _ _).trans
    ((mem_eigenvalueSubgroup_iff.mp z.property).choose_spec n)

/-- The bialgebra map `k[Λ_γ] → O(S)` from the group algebra of the eigenvalue group of `γ` to the
coordinate ring of the Zariski closure `S` of the powers of `γ`, sending `z` to the class of any
function `f` with `f(γⁿ) = zⁿ` (`TauCeti.HopfAlgebra.eigenvalueSubgroupBialgHom_single_one`). It is
injective (`TauCeti.HopfAlgebra.eigenvalueSubgroupBialgHom_injective`), and bijective for semisimple
`γ` over an algebraically closed field
(`TauCeti.HopfAlgebra.eigenvalueSubgroupBialgHom_surjective`). -/
noncomputable def eigenvalueSubgroupBialgHom (γ : WithConv (H →ₐ[k] k)) :
    MonoidAlgebra k (eigenvalueSubgroup γ) →ₐc[k]
      CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) :=
  MonoidAlgebra.liftGroupLikeBialgHom.comp
    (MonoidAlgebra.mapDomainBialgHom k (eigenvalueSubgroupGroupLikeHom γ))

/-- The bialgebra map `k[Λ_γ] → O(S)` sends `z` to the attached character of `S`. -/
private theorem eigenvalueSubgroupBialgHom_single (γ : WithConv (H →ₐ[k] k))
    (z : eigenvalueSubgroup γ) (c : k) :
    eigenvalueSubgroupBialgHom γ (MonoidAlgebra.single z c) =
      c • (eigenvalueSubgroupGroupLikeHom γ z).val := by
  rw [eigenvalueSubgroupBialgHom, BialgHom.comp_apply, MonoidAlgebra.mapDomainBialgHom_single,
    GroupLike.liftGroupLikeBialgHom_single]

/-- The bialgebra map `k[Λ_γ] → O(S)` sends `z ∈ Λ_γ` to the class of any function `f` with
`f(γⁿ) = zⁿ` for every `n`. -/
theorem eigenvalueSubgroupBialgHom_single_one {γ : WithConv (H →ₐ[k] k)}
    (z : eigenvalueSubgroup γ) {f : H}
    (hf : ∀ n : ℤ, (γ ^ n).ofConv f = (((z : kˣ) ^ n : kˣ) : k)) :
    eigenvalueSubgroupBialgHom γ (MonoidAlgebra.single z 1) =
      Ideal.Quotient.mk (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)).toIdeal f := by
  rw [eigenvalueSubgroupBialgHom_single, one_smul]
  refine eq_of_forall_liftQuotientPoint_zpow_apply_eq fun n ↦ ?_
  rw [liftQuotientPoint_eigenvalueSubgroupGroupLikeHom, CommHopfAlgCat.liftQuotientPoint_mk, hf]

/-- Evaluating the image of `p ∈ k[Λ_γ]` at `γⁿ` gives `∑ p(z) zⁿ`. -/
private theorem liftQuotientPoint_eigenvalueSubgroupBialgHom (γ : WithConv (H →ₐ[k] k))
    (p : MonoidAlgebra k (eigenvalueSubgroup γ)) (n : ℤ) :
    (CommHopfAlgCat.liftQuotientPoint (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) (CommAlgCat.of k k) (γ ^ n)
        fun f hf ↦ (HopfIdeal.mem_vanishingIdeal_zpowers_iff γ f).mp hf n).ofConv
        (eigenvalueSubgroupBialgHom γ p) =
      p.coeff.sum fun z c ↦ c * (((z : kˣ) ^ n : kˣ) : k) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single p, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun z _ ↦ ?_
  rw [eigenvalueSubgroupBialgHom_single, map_smul, smul_eq_mul,
    liftQuotientPoint_eigenvalueSubgroupGroupLikeHom]

/-- **The characters of the closure are linearly independent.** The bialgebra map `k[Λ_γ] → O(S)` is
injective. -/
theorem eigenvalueSubgroupBialgHom_injective (γ : WithConv (H →ₐ[k] k)) :
    Function.Injective (eigenvalueSubgroupBialgHom γ) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  -- The geometric sequences `n ↦ zⁿ` attached to distinct `z` are linearly independent.
  have hli := TauCeti.linearIndependent_geometric (a := fun z : eigenvalueSubgroup γ ↦
    ((z : kˣ) : k)) (Units.val_injective.comp Subtype.val_injective)
  rw [← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_zero]
  refine linearIndependent_iff.mp hli p.coeff (funext fun n ↦ ?_)
  have h := congrArg (CommHopfAlgCat.liftQuotientPoint (CommHopfAlgCat.of k H)
    (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) (CommAlgCat.of k k)
    (γ ^ (n : ℤ)) fun f hf ↦
      (HopfIdeal.mem_vanishingIdeal_zpowers_iff γ f).mp hf _).ofConv hp
  rw [liftQuotientPoint_eigenvalueSubgroupBialgHom, map_zero] at h
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using h

end Closure

section Connected

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- If `G` is of finite type, then the eigenvalue group of every point is finitely generated: it is
the character group of a quotient of the closure of the powers of the point. -/
instance isMulFG_eigenvalueSubgroup [Algebra.FiniteType k H] (γ : WithConv (H →ₐ[k] k)) :
    IsMulFG (eigenvalueSubgroup γ) := by
  have : Algebra.FiniteType k (CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
      (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FiniteType k (MonoidAlgebra k (eigenvalueSubgroup γ)) :=
    _root_.CommHopfAlgCat.finiteType_of_injective
      (H := .of k (MonoidAlgebra k (eigenvalueSubgroup γ)))
      (_root_.CommHopfAlgCat.ofHom (eigenvalueSubgroupBialgHom γ))
      (eigenvalueSubgroupBialgHom_injective γ)
  exact MonoidAlgebra.finiteType_iff_fg.mp this

/-- For a semisimple point over an algebraically closed field, every function on the closure of
its powers is, on those powers, a linear combination of characters `n ↦ zⁿ` with `z` in the
eigenvalue group. -/
private theorem exists_eigenvalueSubgroupBialgHom_eq [IsAlgClosed k]
    {γ : WithConv (H →ₐ[k] k)} (hγ : IsSemisimplePoint γ) (f : H) :
    ∃ p : MonoidAlgebra k (eigenvalueSubgroup γ),
      ∀ n : ℤ, (p.coeff.sum fun z c ↦ c * (((z : kˣ) ^ n : kˣ) : k)) = (γ ^ n).ofConv f := by
  obtain ⟨M, φ, m, rfl⟩ := FGComoduleCat.exists_matrixCoefficient_eq (K := k) f
  set ρ := Comodule.basePointsRepresentation (R := k) (H := H) M
  -- `γ` acts on `M` diagonalizably, and the claim is additive in the vector of `M`.
  have htop := Module.End.IsSemisimple.iSup_eigenspace_eq_top
    (hγ.isSemisimple_basePointsRepresentation (M := M))
  have key : ∀ x : M, ∃ p : MonoidAlgebra k (eigenvalueSubgroup γ),
      ∀ n : ℤ, (p.coeff.sum fun z c ↦ c * (((z : kˣ) ^ n : kˣ) : k)) = φ (ρ (γ ^ n) x) := by
    intro x
    have hx : x ∈ ⨆ μ : k, (ρ γ).eigenspace μ := htop ▸ Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem μ x hx =>
      rcases eq_or_ne x 0 with rfl | hx0
      · exact ⟨0, fun n ↦ by simp⟩
      have hev : (ρ γ).HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector ⟨hx, hx0⟩
      have hμ : μ ≠ 0 := Comodule.ne_zero_of_hasEigenvalue_basePointsRepresentation hev
      have hxz : x ∈ (ρ γ).eigenspace ((Units.mk0 μ hμ : kˣ) : k) := by rwa [Units.val_mk0]
      refine ⟨MonoidAlgebra.single ⟨Units.mk0 μ hμ, mem_eigenvalueSubgroup_of_hasEigenvalue
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨hxz, hx0⟩)⟩ (φ x), fun n ↦ ?_⟩
      rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _),
        Representation.zpow_apply_of_mem_eigenspace _ hxz, map_smul, smul_eq_mul, mul_comm]
    | zero => exact ⟨0, fun n ↦ by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      refine ⟨p + q, fun n ↦ ?_⟩
      rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ ↦ zero_mul _)
        (fun _ _ _ ↦ add_mul _ _ _), hp, hq, map_add, map_add]
  obtain ⟨p, hp⟩ := key m
  exact ⟨p, fun n ↦ by rw [hp, Comodule.apply_matrixCoefficient]⟩

/-- **Functions on the closure of a semisimple point are spanned by characters.** Over an
algebraically closed field, for semisimple `γ` the bialgebra map `k[Λ_γ] → O(S)` is surjective. -/
theorem eigenvalueSubgroupBialgHom_surjective [IsAlgClosed k] {γ : WithConv (H →ₐ[k] k)}
    (hγ : IsSemisimplePoint γ) : Function.Surjective (eigenvalueSubgroupBialgHom γ) := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨p, hp⟩ := exists_eigenvalueSubgroupBialgHom_eq hγ f
  refine ⟨p, eq_of_forall_liftQuotientPoint_zpow_apply_eq fun n ↦ ?_⟩
  rw [liftQuotientPoint_eigenvalueSubgroupBialgHom, hp, CommHopfAlgCat.liftQuotientPoint_mk]

/-- **The coordinate ring of the closure of the powers of a semisimple point.** Over an
algebraically closed field, the Zariski closure `S` of the powers of a semisimple point `γ` has
coordinate ring `O(S) ≃ k[Λ_γ]`, the group algebra of the eigenvalue group of `γ`, as a bialgebra:
`S` is the diagonalizable group with character group `Λ_γ`. -/
noncomputable def eigenvalueSubgroupBialgEquiv [IsAlgClosed k] {γ : WithConv (H →ₐ[k] k)}
    (hγ : IsSemisimplePoint γ) :
    MonoidAlgebra k (eigenvalueSubgroup γ) ≃ₐc[k]
      CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ)) :=
  BialgEquiv.ofBijective (eigenvalueSubgroupBialgHom γ)
    ⟨eigenvalueSubgroupBialgHom_injective γ, eigenvalueSubgroupBialgHom_surjective hγ⟩

/-- The equivalence `k[Λ_γ] ≃ O(S)` is the bialgebra map
`TauCeti.HopfAlgebra.eigenvalueSubgroupBialgHom`. -/
@[simp]
theorem coe_eigenvalueSubgroupBialgEquiv [IsAlgClosed k] {γ : WithConv (H →ₐ[k] k)}
    (hγ : IsSemisimplePoint γ) :
    ⇑(eigenvalueSubgroupBialgEquiv hγ) = eigenvalueSubgroupBialgHom γ :=
  BialgEquiv.coe_ofBijective _ _

end Connected

section ConnectedSpace

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- **A connected cyclic closure forces neatness.** If the Zariski closure of the powers of `γ` is
connected, then `γ` is neat; no semisimplicity is assumed. -/
theorem isNeatPoint_of_connectedSpace {γ : WithConv (H →ₐ[k] k)}
    [ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
      (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))))] :
    IsNeatPoint γ := by
  -- A torsion element of the eigenvalue group would give a nontrivial idempotent of `k[Λ_γ]`,
  -- which embeds in the reduced coordinate ring of the closure.
  have hinj := eigenvalueSubgroupBialgHom_injective γ
  have : ConnectedSpace (PrimeSpectrum (MonoidAlgebra k (eigenvalueSubgroup γ))) :=
    (eigenvalueSubgroupBialgHom γ).toAlgHom.toRingHom.connectedSpace_primeSpectrum_of_injective hinj
  have : IsReduced (MonoidAlgebra k (eigenvalueSubgroup γ)) :=
    isReduced_of_injective (eigenvalueSubgroupBialgHom γ) hinj
  exact isNeatPoint_of_isMulTorsionFree_eigenvalueSubgroup
    (isMulTorsionFree_of_isReduced_monoidAlgebra_of_connectedSpace k _)

end ConnectedSpace

section GeometricallyConnected

variable {k H : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H]

/-- **A neat semisimple point has a geometrically connected cyclic closure.** Over an
algebraically closed field, the Zariski closure of the powers of a neat semisimple point is
geometrically connected. -/
theorem geometricallyConnected_quotient_vanishingIdeal_zpowers [IsAlgClosed k]
    {γ : WithConv (H →ₐ[k] k)} (hγ : IsSemisimplePoint γ) (hneat : IsNeatPoint γ) :
    geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
        (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))) := by
  -- The coordinate ring is `k[Λ_γ]`, which is a domain since `Λ_γ` is torsion free.
  have : IsMulTorsionFree (eigenvalueSubgroup γ) :=
    (isNeatPoint_iff_isMulTorsionFree_eigenvalueSubgroup γ).mp hneat
  rw [geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace]
  exact (PrimeSpectrum.homeomorphOfRingEquiv
    (eigenvalueSubgroupBialgEquiv hγ).toAlgEquiv.symm.toRingEquiv).connectedSpace_iff.mpr
      inferInstance

/-- **Neat semisimple points are those with connected cyclic closure.** Over an algebraically
closed field, the Zariski closure of the powers of a semisimple point `γ` is geometrically
connected exactly when `γ` is neat. -/
theorem geometricallyConnected_quotient_vanishingIdeal_zpowers_iff_isNeatPoint [IsAlgClosed k]
    {γ : WithConv (H →ₐ[k] k)} (hγ : IsSemisimplePoint γ) :
    geometricallyConnectedCommHopfAlgProperty k
        (CommHopfAlgCat.quotient (CommHopfAlgCat.of k H)
          (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))) ↔
      IsNeatPoint γ := by
  refine ⟨fun h ↦ ?_, geometricallyConnected_quotient_vanishingIdeal_zpowers hγ⟩
  have := h.connectedSpace
  exact isNeatPoint_of_connectedSpace

section FiniteType

variable [Algebra.FiniteType k H]

/-- **Neat semisimple points are those whose cyclic closure is a torus.** Over an algebraically
closed field, the Zariski closure of the powers of a semisimple point `γ` of an affine group of
finite type is a torus exactly when `γ` is neat. -/
theorem torusCommHopfAlgProperty_quotient_vanishingIdeal_zpowers_iff_isNeatPoint [IsAlgClosed k]
    {γ : WithConv (H →ₐ[k] k)} (hγ : IsSemisimplePoint γ) :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient
      ⟨_root_.CommHopfAlgCat.of k H, (finiteTypeCommHopfAlgProperty_iff _).2 inferInstance⟩
      (HopfIdeal.vanishingIdeal (Subgroup.zpowers γ))) ↔ IsNeatPoint γ := by
  refine ⟨fun h ↦ (geometricallyConnected_quotient_vanishingIdeal_zpowers_iff_isNeatPoint hγ).mp
    (h.geometricallyConnected k _), fun hneat ↦ ?_⟩
  -- The coordinate ring is `k[Λ_γ]`, and `Λ_γ` is finitely generated and torsion free.
  have : IsMulTorsionFree (eigenvalueSubgroup γ) :=
    (isNeatPoint_iff_isMulTorsionFree_eigenvalueSubgroup γ).mp hneat
  exact (torusCommHopfAlgProperty k).prop_of_iso
    (ObjectProperty.isoMk _ (_root_.CommHopfAlgCat.isoMk (eigenvalueSubgroupBialgEquiv hγ)))
    ((splitTorusCommHopfAlgProperty_coordinateRing k (.of (eigenvalueSubgroup γ))).torus k _)

end FiniteType

end GeometricallyConnected

end HopfAlgebra

end TauCeti
