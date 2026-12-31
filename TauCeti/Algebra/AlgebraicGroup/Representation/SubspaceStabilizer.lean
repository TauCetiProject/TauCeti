/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Regular
public import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.Coalgebra.Subcomodule.Noetherian
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-!
# Closed subgroups as stabilizers of subspaces

A closed subgroup of an affine group of finite type over a field is the stabilizer of a
subspace of a finite-dimensional representation. More generally, let `Φ : M → H` be a comodule
morphism to the regular representation whose range contains generators of the defining ideal
`I`. Then the closed subgroup cut out by `I` is the stabilizer of `HopfIdeal.comapSubspace I Φ`,
the vectors that `Φ` sends into `I`. The representation can be taken inside the regular
representation: choose a finite-dimensional subcomodule `V` containing generators of the
defining ideal, take `Φ` to be its inclusion, and the subspace is `HopfIdeal.definingSubspace`,
the intersection of `V` with that ideal. The stabilizer identity holds over every commutative
value algebra, so it detects nonreduced subgroup schemes as well as reduced ones.

This is the subspace form of Chevalley's stabilizer construction. Passing to a suitable
exterior power gives a line stabilizer, the input for constructing homogeneous spaces as
orbits in projective space.

## Main results

* `TauCeti.HopfIdeal.exists_finite_subcomodule_generating`: for a projective coordinate ring, a
  finitely generated Hopf ideal has generators in a finite regular subcomodule
  (`TauCeti.HopfIdeal.exists_finite_subcomodule_generating_of_flat` for a flat coordinate ring over
  a noetherian ring).
* `TauCeti.HopfIdeal.endOfPoint_mapsTo_comapSubspace`: points of the closed subgroup preserve
  `comapSubspace I Φ` after scalar extension to a flat value algebra.
* `TauCeti.HopfIdeal.endOfPoint_mapsTo_comapSubspace_of_flat_quotient`: points of a flat closed
  subgroup preserve `comapSubspace I Φ` after scalar extension to any value algebra
  (`TauCeti.HopfIdeal.endOfPoint_mapsTo_definingSubspace_of_flat_quotient` for the defining
  subspace).
* `TauCeti.HopfIdeal.mem_quotientPointsSubgroup_iff_mapsTo_comapSubspace`: conversely, a point
  preserving `comapSubspace I Φ` lies in the closed subgroup, when the range of `Φ` contains
  generators of `I`.
* `TauCeti.HopfIdeal.mem_quotientPointsSubgroup_iff_mapsTo_definingSubspace`: the case of a
  regular subcomodule `V` with `Φ` its inclusion, Chevalley's construction.
* `TauCeti.HopfIdeal.exists_finite_subcomodule_stabilizer`: a closed subgroup with finitely
  generated defining ideal is the stabilizer of a subspace of a finite regular subcomodule.
* `TauCeti.HopfIdeal.stabilizerHopfIdeal_comapSubspace`,
  `TauCeti.HopfIdeal.stabilizerHopfIdeal_definingSubspace` and
  `TauCeti.HopfIdeal.exists_finite_subcomodule_stabilizerHopfIdeal_eq`: the last three statements
  as equalities of Hopf ideals, for `Submodule.stabilizerHopfIdeal`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 4.27, the subspace-stabilizer step
  in the proof of Chevalley's theorem. See also the updated text:
  <https://www.jmilne.org/math/Books/iAG2022.pdf>.
-/

public section

open scoped TensorProduct
open CategoryTheory WithConv

namespace TauCeti.HopfIdeal

universe u v w

section Ring

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k}

section Comap

variable {M : Type*} [AddCommMonoid M] [Module k M]

/-- The vectors that a linear map `Φ : M → H` sends into the ideal `I`. When `Φ` is a comodule
morphism to the regular representation, these are the vectors whose associated functions
vanish on the closed subgroup cut out by `I`. -/
noncomputable def comapSubspace (I : HopfIdeal k H) (Φ : M →ₗ[k] H) : Submodule k M :=
  LinearMap.ker ((Ideal.Quotient.mkₐ k I.toIdeal).toLinearMap ∘ₗ Φ)

/-- A vector belongs to `comapSubspace I Φ` exactly when `Φ` sends it into `I`. -/
@[simp]
theorem mem_comapSubspace (I : HopfIdeal k H) (Φ : M →ₗ[k] H) (x : M) :
    x ∈ I.comapSubspace Φ ↔ Φ x ∈ I := by
  simp [comapSubspace, Ideal.Quotient.eq_zero_iff_mem]

/-- Over a flat value algebra, scalar extension of `comapSubspace I Φ` is the kernel of the
scalar extension of `Φ` followed by restriction to the subgroup. -/
theorem baseChange_comapSubspace (I : HopfIdeal k H) (Φ : M →ₗ[k] H)
    (A : Type w) [CommRing A] [Algebra k A] [Module.Flat k A] :
    (I.comapSubspace Φ).baseChange A =
      LinearMap.ker (((Ideal.Quotient.mkₐ k I.toIdeal).toLinearMap ∘ₗ Φ).baseChange A) := by
  -- The flat-kernel lemma is stated for groups; every module over a ring is one.
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  exact (LinearMap.ker_baseChange_of_flat A _).symm

end Comap

/-- The intersection of a regular subcomodule with the ideal defining a closed subgroup,
viewed as a subspace of the subcomodule. -/
noncomputable def definingSubspace (I : HopfIdeal k H) (V : Subcomodule k H H) : Submodule k V :=
  I.comapSubspace (SMulMemClass.subtype V)

/-- The defining subspace of a regular subcomodule is the subspace pulled back along its
inclusion into the regular representation. -/
theorem definingSubspace_eq_comapSubspace [Module.Flat k H] (I : HopfIdeal k H)
    (V : Subcomodule k H H) :
    I.definingSubspace V = I.comapSubspace (Subcomodule.subtype V).toLinearMap := by
  rw [Subcomodule.subtype_toLinearMap, definingSubspace]

/-- A vector belongs to the defining subspace exactly when its underlying function vanishes
on the closed subgroup. -/
@[simp]
theorem mem_definingSubspace (I : HopfIdeal k H) (V : Subcomodule k H H) (x : V) :
    x ∈ I.definingSubspace V ↔ (x : H) ∈ I := by
  rw [definingSubspace, mem_comapSubspace, SMulMemClass.coe_subtype]

/-- Scalar extension of the defining subspace is the kernel of restriction to the subgroup. -/
theorem baseChange_definingSubspace (I : HopfIdeal k H) (V : Subcomodule k H H)
    (A : Type w) [CommRing A] [Algebra k A] [Module.Flat k A] :
    (I.definingSubspace V).baseChange A =
      LinearMap.ker (((Ideal.Quotient.mkₐ k I.toIdeal).toLinearMap.comp
        (SMulMemClass.subtype V)).baseChange A) :=
  I.baseChange_comapSubspace _ A

/-- If every function on the group lies in a finite regular subcomodule, then a finitely generated
Hopf ideal has generators in one finite regular subcomodule. -/
theorem exists_finite_subcomodule_generating_of_exists_mem
    (hH : ∀ m : H, ∃ N : Subcomodule k H H, Module.Finite k N.toSubmodule ∧ m ∈ N)
    (I : HopfIdeal k H) (hI : I.toIdeal.FG) :
    ∃ V : Subcomodule k H H, Module.Finite k V.toSubmodule ∧
      I.toIdeal ≤ Ideal.span ((V : Set H) ∩ (I : Set H)) := by
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp hI
  obtain ⟨V, hV, hsV⟩ := Subcomodule.exists_finite_subcomodule_of_setFinite_of_exists_mem hH hs
  refine ⟨V, hV, ?_⟩
  rw [← hspan]
  apply Ideal.span_mono
  intro x hx
  have hxI : x ∈ I.toIdeal := hspan ▸ Submodule.subset_span hx
  exact ⟨hsV hx, hxI⟩

/-- Over a projective coordinate Hopf algebra, a finitely generated Hopf ideal has generators in
one finite regular subcomodule. The generator property lets the same subcomodule be used in
the stabilizer characterizations at any value-algebra universe. -/
theorem exists_finite_subcomodule_generating [Module.Projective k H]
    (I : HopfIdeal k H) (hI : I.toIdeal.FG) :
    ∃ V : Subcomodule k H H, Module.Finite k V.toSubmodule ∧
      I.toIdeal ≤ Ideal.span ((V : Set H) ∩ (I : Set H)) :=
  exists_finite_subcomodule_generating_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem I hI

/-- Over a flat coordinate Hopf algebra and a noetherian base ring, a finitely generated Hopf ideal
has generators in one finite regular subcomodule. -/
theorem exists_finite_subcomodule_generating_of_flat [IsNoetherianRing k] [Module.Flat k H]
    (I : HopfIdeal k H) (hI : I.toIdeal.FG) :
    ∃ V : Subcomodule k H H, Module.Finite k V.toSubmodule ∧
      I.toIdeal ≤ Ideal.span ((V : Set H) ∩ (I : Set H)) :=
  exists_finite_subcomodule_generating_of_exists_mem
    Subcomodule.exists_finite_subcomodule_mem_of_flat I hI

section Comap

variable {M : Type*} [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- Every point of the closed subgroup preserves the vectors that a comodule morphism `Φ` to
the regular representation sends into the defining ideal, over any value algebra flat over the
base. -/
theorem endOfPoint_mapsTo_comapSubspace (I : HopfIdeal k H) (Φ : Comodule.Hom k H M H)
    (A : CommAlgCat.{w} k) [Module.Flat k A] (g : HopfAlgebra.points (R := k) (H := H) A)
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A) :
    Set.MapsTo (Comodule.endOfPoint M g.ofConv)
      ((I.comapSubspace Φ.toLinearMap).baseChange A)
      ((I.comapSubspace Φ.toLinearMap).baseChange A) := by
  obtain ⟨g', rfl⟩ := hg
  let q := (CommHopfAlgCat.mkQuotient H I).hom
  -- Restriction to the subgroup and `Φ` are both equivariant.
  have hnat := BialgHom.baseChange_comp_endOfPoint_regular q g'.ofConv
  have hsub := Comodule.baseChange_comp_endOfPoint Φ (g'.ofConv.comp q.toAlgHom)
  rw [baseChange_comapSubspace, CommHopfAlgCat.quotientPointsHom_apply, ofConv_toConv]
  rw [CommHopfAlgCat.mkQuotient_toLinearMap] at hnat
  intro x hx
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.baseChange_comp,
    LinearMap.comp_apply] at hx ⊢
  have hs := LinearMap.congr_fun hsub x
  simp only [LinearMap.comp_apply] at hs
  rw [hs]
  have hn := LinearMap.congr_fun hnat (Φ.toLinearMap.baseChange A x)
  simp only [LinearMap.comp_apply] at hn
  rw [hn, hx, map_zero]

/-- Every point of a flat closed subgroup preserves the vectors that a comodule morphism `Φ` to the
regular representation sends into the defining ideal, over any value algebra. -/
theorem endOfPoint_mapsTo_comapSubspace_of_flat_quotient
    (I : HopfIdeal k H) [Module.Flat k (CommHopfAlgCat.quotient H I)] (Φ : Comodule.Hom k H M H)
    (A : CommAlgCat.{w} k) (g : HopfAlgebra.points (R := k) (H := H) A)
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A) :
    Set.MapsTo (Comodule.endOfPoint M g.ofConv)
      ((I.comapSubspace Φ.toLinearMap).baseChange A)
      ((I.comapSubspace Φ.toLinearMap).baseChange A) := by
  obtain ⟨φ, rfl⟩ := hg
  -- Every point is a specialization of the tautological point of the subgroup, with values in its
  -- own coordinate ring, which is flat.
  let p : WithConv (H →ₐ[k] CommHopfAlgCat.quotient H I) :=
    toConv ((CommHopfAlgCat.mkQuotient H I).hom : H →ₐ[k] CommHopfAlgCat.quotient H I)
  have hp := I.endOfPoint_mapsTo_comapSubspace Φ (.of k (CommHopfAlgCat.quotient H I)) p
    ⟨toConv (AlgHom.id k _), CommHopfAlgCat.quotientPointsHom_apply H I _ _⟩
  rintro _ ⟨t, rfl⟩
  induction t with
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul a m =>
    obtain ⟨t, ht⟩ := hp (Submodule.tmul_mem_baseChange_of_mem 1 m.property)
    have h := LinearMap.congr_fun (Comodule.rTensor_comp_endOfPoint M φ.ofConv p.ofConv)
      (1 ⊗ₜ (m : M))
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, ← ht,
      LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at h
    rw [LinearMap.baseChange_tmul, Submodule.subtype_apply, TensorProduct.tmul_eq_smul_one_tmul,
      map_smul, CommHopfAlgCat.quotientPointsHom_apply, ofConv_toConv]
    refine Submodule.smul_mem _ a (h ▸ ⟨φ.ofConv.toLinearMap.rTensor _ t, ?_⟩)
    exact (LinearMap.rTensor_baseChange φ.ofConv t _).symm

/-- If the image of a comodule morphism `Φ` to the regular representation contains generators
of the defining ideal, a point preserving the vectors that `Φ` sends into that ideal lies in the
subgroup. -/
theorem mem_quotientPointsSubgroup_of_mapsTo_comapSubspace
    (I : HopfIdeal k H) (Φ : Comodule.Hom k H M H)
    (hgen : I.toIdeal ≤ Ideal.span (Set.range Φ ∩ (I : Set H)))
    (A : CommAlgCat.{w} k) (g : HopfAlgebra.points (R := k) (H := H) A)
    (hg : Set.MapsTo (Comodule.endOfPoint M g.ofConv)
      ((I.comapSubspace Φ.toLinearMap).baseChange A)
      ((I.comapSubspace Φ.toLinearMap).baseChange A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A := by
  -- Pairing with `counit ∘ Φ` evaluates the functions `Φ m` at the point `g`.
  let φ : Module.Dual k M := (Coalgebra.counit (R := k) (A := H)).comp Φ.toLinearMap
  have heval (z : A ⊗[k] M) (hz : z ∈ (I.comapSubspace Φ.toLinearMap).baseChange A) :
      Module.Dual.baseChangeEvaluation (1 ⊗ₜ[k] φ) z = 0 := by
    obtain ⟨t, rfl⟩ := hz
    rw [Module.Dual.baseChangeEvaluation_one_tmul_baseChange]
    have hφ : φ ∘ₗ (I.comapSubspace Φ.toLinearMap).subtype = 0 := by
      ext x
      simpa [φ] using I.counit_eq_zero ((mem_comapSubspace I _ (x : M)).mp x.property)
    rw [hφ, TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]
  have hker : I.toIdeal ≤ RingHom.ker g.ofConv.toRingHom := by
    refine hgen.trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨⟨m, rfl⟩, hxI⟩
    have hx : m ∈ I.comapSubspace Φ.toLinearMap := (mem_comapSubspace I _ m).mpr hxI
    have h := heval _ (hg (Submodule.tmul_mem_baseChange_of_mem 1 hx))
    apply RingHom.mem_ker.mpr
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    simpa only [Comodule.baseChangeEvaluation_endOfPoint_tmul, one_mul, φ,
      Comodule.matrixCoefficient_counit_comp] using h
  exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff H I A g).mpr fun x hx ↦ hker hx

/-- If the image of a comodule morphism `Φ` to the regular representation contains generators
of the defining ideal, the closed subgroup is the stabilizer of the vectors that `Φ` sends into
that ideal, over every flat value algebra. -/
theorem mem_quotientPointsSubgroup_iff_mapsTo_comapSubspace
    (I : HopfIdeal k H) (Φ : Comodule.Hom k H M H)
    (hgen : I.toIdeal ≤ Ideal.span (Set.range Φ ∩ (I : Set H)))
    (A : CommAlgCat.{w} k) [Module.Flat k A] (g : HopfAlgebra.points (R := k) (H := H) A) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A ↔
      Set.MapsTo (Comodule.endOfPoint M g.ofConv)
        ((I.comapSubspace Φ.toLinearMap).baseChange A)
        ((I.comapSubspace Φ.toLinearMap).baseChange A) :=
  ⟨I.endOfPoint_mapsTo_comapSubspace Φ A g,
    I.mem_quotientPointsSubgroup_of_mapsTo_comapSubspace Φ hgen A g⟩

end Comap

variable [Module.Flat k H]

/-- Every point of the closed subgroup preserves the defining subspace over any value algebra
flat over the base. -/
theorem endOfPoint_mapsTo_definingSubspace (I : HopfIdeal k H) (V : Subcomodule k H H)
    (A : CommAlgCat.{w} k) [Module.Flat k A] (g : HopfAlgebra.points (R := k) (H := H) A)
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A) :
    Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((I.definingSubspace V).baseChange A) ((I.definingSubspace V).baseChange A) := by
  rw [definingSubspace_eq_comapSubspace]
  exact I.endOfPoint_mapsTo_comapSubspace (Subcomodule.subtype V) A g hg

/-- Every point of a flat closed subgroup preserves the defining subspace, over any value
algebra. -/
theorem endOfPoint_mapsTo_definingSubspace_of_flat_quotient
    (I : HopfIdeal k H) [Module.Flat k (CommHopfAlgCat.quotient H I)] (V : Subcomodule k H H)
    (A : CommAlgCat.{w} k) (g : HopfAlgebra.points (R := k) (H := H) A)
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A) :
    Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((I.definingSubspace V).baseChange A) ((I.definingSubspace V).baseChange A) := by
  rw [definingSubspace_eq_comapSubspace]
  exact I.endOfPoint_mapsTo_comapSubspace_of_flat_quotient (Subcomodule.subtype V) A g hg

/-- If the functions in the defining subspace generate the defining ideal, preserving that
subspace forces a point to lie in the subgroup. -/
theorem mem_quotientPointsSubgroup_of_mapsTo_definingSubspace
    (I : HopfIdeal k H) (V : Subcomodule k H H)
    (hgen : I.toIdeal ≤ Ideal.span ((V : Set H) ∩ (I : Set H)))
    (A : CommAlgCat.{w} k) (g : HopfAlgebra.points (R := k) (H := H) A)
    (hg : Set.MapsTo (Comodule.endOfPoint V g.ofConv)
      ((I.definingSubspace V).baseChange A) ((I.definingSubspace V).baseChange A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A := by
  rw [definingSubspace_eq_comapSubspace] at hg
  refine I.mem_quotientPointsSubgroup_of_mapsTo_comapSubspace (Subcomodule.subtype V) ?_ A g hg
  rwa [Subcomodule.range_subtype]

/-- A regular subcomodule containing ideal generators realizes the closed subgroup as the
stabilizer of its defining subspace, over every flat value algebra. -/
theorem mem_quotientPointsSubgroup_iff_mapsTo_definingSubspace
    (I : HopfIdeal k H) (V : Subcomodule k H H)
    (hgen : I.toIdeal ≤ Ideal.span ((V : Set H) ∩ (I : Set H)))
    (A : CommAlgCat.{w} k) [Module.Flat k A] (g : HopfAlgebra.points (R := k) (H := H) A) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A ↔
      Set.MapsTo (Comodule.endOfPoint V g.ofConv)
        ((I.definingSubspace V).baseChange A) ((I.definingSubspace V).baseChange A) :=
  ⟨I.endOfPoint_mapsTo_definingSubspace V A g,
    I.mem_quotientPointsSubgroup_of_mapsTo_definingSubspace V hgen A g⟩

/-- If the regular subcomodule `V` contains generators of the defining ideal, and the points of the
subgroup preserve the scalar-extended defining subspace, then the subgroup is the full stabilizer of
that subspace, with equality rather than just preservation. -/
private theorem mem_quotientPointsSubgroup_iff_map_definingSubspace_eq_of_forall_mapsTo
    (I : HopfIdeal k H) (V : Subcomodule k H H)
    (hgen : I.toIdeal ≤ Ideal.span ((V : Set H) ∩ (I : Set H))) (A : CommAlgCat.{w} k)
    (h : ∀ g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A,
      Set.MapsTo (Comodule.endOfPoint V g.ofConv)
        ((I.definingSubspace V).baseChange A) ((I.definingSubspace V).baseChange A))
    (g : HopfAlgebra.points (R := k) (H := H) A) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A ↔
      ((I.definingSubspace V).baseChange A).map (Comodule.endOfPoint V g.ofConv) =
        (I.definingSubspace V).baseChange A :=
  ⟨fun hg ↦ Comodule.map_endOfPoint_eq_of_mapsTo V g g⁻¹ (mul_inv_cancel g) _ (h g hg)
      (h g⁻¹ (inv_mem hg)),
    fun hg ↦ I.mem_quotientPointsSubgroup_of_mapsTo_definingSubspace V hgen A g
      fun _ hx ↦ hg ▸ Submodule.mem_map_of_mem hx⟩

/-- If the regular subcomodule `V` contains generators of the defining ideal, the subgroup is the
full stabilizer of the defining subspace over every flat value algebra, with equality rather than
just preservation of the scalar-extended subspace. -/
theorem mem_quotientPointsSubgroup_iff_map_definingSubspace_eq
    (I : HopfIdeal k H) (V : Subcomodule k H H)
    (hgen : I.toIdeal ≤ Ideal.span ((V : Set H) ∩ (I : Set H)))
    (A : CommAlgCat.{w} k) [Module.Flat k A] (g : HopfAlgebra.points (R := k) (H := H) A) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A ↔
      ((I.definingSubspace V).baseChange A).map (Comodule.endOfPoint V g.ofConv) =
        (I.definingSubspace V).baseChange A :=
  I.mem_quotientPointsSubgroup_iff_map_definingSubspace_eq_of_forall_mapsTo V hgen A
    (I.endOfPoint_mapsTo_definingSubspace V A) g

/-- If the regular subcomodule `V` contains generators of the defining ideal, a flat closed subgroup
is the full stabilizer of its defining subspace in `V` over every value algebra, flat or not. -/
theorem mem_quotientPointsSubgroup_iff_map_definingSubspace_eq_of_flat_quotient
    (I : HopfIdeal k H) [Module.Flat k (CommHopfAlgCat.quotient H I)] (V : Subcomodule k H H)
    (hgen : I.toIdeal ≤ Ideal.span ((V : Set H) ∩ (I : Set H)))
    (A : CommAlgCat.{w} k) (g : HopfAlgebra.points (R := k) (H := H) A) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A ↔
      ((I.definingSubspace V).baseChange A).map (Comodule.endOfPoint V g.ofConv) =
        (I.definingSubspace V).baseChange A :=
  I.mem_quotientPointsSubgroup_iff_map_definingSubspace_eq_of_forall_mapsTo V hgen A
    (I.endOfPoint_mapsTo_definingSubspace_of_flat_quotient V A) g

end Ring

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{v} k}

/-- A closed subgroup with finitely generated defining ideal is the stabilizer of a subspace
in a finite-dimensional regular subcomodule. In particular this applies to every closed subgroup
of a finite-type affine group. The same subspace works for all value algebras. -/
theorem exists_finite_subcomodule_stabilizer (I : HopfIdeal k H) (hI : I.toIdeal.FG) :
    ∃ V : Subcomodule k H H, Module.Finite k V.toSubmodule ∧
      ∀ (A : CommAlgCat.{w} k) (g : HopfAlgebra.points (R := k) (H := H) A),
        g ∈ CommHopfAlgCat.quotientPointsSubgroup H I A ↔
          ((I.definingSubspace V).baseChange A).map (Comodule.endOfPoint V g.ofConv) =
            (I.definingSubspace V).baseChange A := by
  obtain ⟨V, hV, hgen⟩ := I.exists_finite_subcomodule_generating hI
  exact ⟨V, hV, fun A g ↦ I.mem_quotientPointsSubgroup_iff_map_definingSubspace_eq V hgen A g⟩

/-- If the image of a comodule morphism `Φ` to the regular representation contains generators of
the Hopf ideal `I`, the stabilizer Hopf ideal of the subspace of vectors that `Φ` sends into `I`
is `I`. -/
theorem stabilizerHopfIdeal_comapSubspace {M : Type*} [AddCommGroup M] [Module k M]
    [Comodule k H M] (I : HopfIdeal k H) (Φ : Comodule.Hom k H M H)
    (hgen : I.toIdeal ≤ Ideal.span (Set.range Φ ∩ (I : Set H))) :
    (I.comapSubspace Φ.toLinearMap).stabilizerHopfIdeal H = I := by
  refine eq_of_forall_quotientPointsSubgroup_eq fun A ↦ ?_
  ext g
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker, AlgHom.toRingHom_eq_coe,
    Submodule.stabilizerHopfIdeal_le_ker_iff, Comodule.map_endOfPoint_eq_iff_mapsTo]
  exact ⟨fun h ↦ I.mem_quotientPointsSubgroup_of_mapsTo_comapSubspace Φ hgen A g h.1,
    fun h ↦ ⟨I.endOfPoint_mapsTo_comapSubspace Φ A g h,
      I.endOfPoint_mapsTo_comapSubspace Φ A g⁻¹ (inv_mem h)⟩⟩

/-- If a regular subcomodule `V` contains generators of the Hopf ideal `I`, the stabilizer Hopf
ideal of the subspace `V ∩ I` of `V` is `I`. -/
theorem stabilizerHopfIdeal_definingSubspace (I : HopfIdeal k H) (V : Subcomodule k H H)
    (hgen : I.toIdeal ≤ Ideal.span ((V : Set H) ∩ (I : Set H))) :
    (I.definingSubspace V).stabilizerHopfIdeal H = I := by
  rw [definingSubspace_eq_comapSubspace]
  exact I.stabilizerHopfIdeal_comapSubspace _ (by rwa [Subcomodule.range_subtype])

/-- A finitely generated Hopf ideal is the stabilizer Hopf ideal of a subspace of a
finite-dimensional regular subcomodule. -/
theorem exists_finite_subcomodule_stabilizerHopfIdeal_eq (I : HopfIdeal k H)
    (hI : I.toIdeal.FG) :
    ∃ V : Subcomodule k H H, Module.Finite k V ∧
      ∃ W : Submodule k V, W.stabilizerHopfIdeal H = I := by
  obtain ⟨V, hV, hgen⟩ := I.exists_finite_subcomodule_generating hI
  exact ⟨V, hV, I.definingSubspace V, I.stabilizerHopfIdeal_definingSubspace V hgen⟩

end TauCeti.HopfIdeal
