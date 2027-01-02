/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.ConstantLoop
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Orbit
public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Dominance
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RelativePosition
import TauCeti.CategoryTheory.Sites.Subsheaf
import TauCeti.RingTheory.Idempotents.Connected.Geometric

/-!
# The part of the loop Grassmannian bounded by a coweight

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `k`,
let `P` be a root datum on the character lattice of `T`, and fix a base of `P`. For a coweight `μ`
this file defines the subfunctor `Gr_{≤μ}` of the loop Grassmannian `Gr_G`. A point of `Gr_G` over
`A` belongs to it if its image over every field `K` over `A` lies in the orbit of `t^ν` under the
positive loops, for some dominant `ν ≤ μ`. This condition only depends on the points over fields. So
`Gr_{≤μ}` is an fpqc sheaf, but no scheme structure is constructed here, and it can have more points
over nonreduced algebras than the Schubert variety of `μ`, the closure of the orbit of `t^μ`.

Over a field `k`, let `G` be connected with a system of root groups for `T` and `P`. Then the orbits
of `t^μ` and `t^ν` for different dominant coweights `μ` and `ν` have no common point over a nonzero
algebra. So the coweight `ν` in the definition of `Gr_{≤μ}` is unique, and `Gr_{≤μ}` contains the
orbit of `t^ν` exactly when `ν ≤ μ`.

For `GL_n` and in terms of lattices this is
`TauCeti.AffineGrassmannian.schubertLatticeSubfunctor`.

## Main definitions

* `TauCeti.SplitMaximalTorus.schubertSubfunctor`: the subfunctor `Gr_{≤μ}` of `Gr_G`.

## Main results

* `TauCeti.SplitMaximalTorus.isSheaf_schubertSubfunctor`: `Gr_{≤μ}` is an fpqc sheaf.
* `TauCeti.SplitMaximalTorus.positiveLoopPerm_mem_schubertSubfunctor_iff`: it is stable under
  positive loops.
* `TauCeti.SplitMaximalTorus.isConstantLoopStable_schubertSubfunctor`: it is stable under constant
  loops.
* `TauCeti.SplitMaximalTorus.mem_schubertSubfunctor_obj_field_iff`: its points over a field.
* `TauCeti.SplitMaximalTorus.RootGroups.eq_of_mem_positiveLoopOrbit_loopPoint_cocharacter`: the
  orbits of `t^μ` and `t^ν` for different dominant `μ` and `ν` are disjoint.
* `TauCeti.SplitMaximalTorus.RootGroups.positiveLoopOrbit_le_schubertSubfunctor_iff`: for a dominant
  coweight `ν`, the orbit of `t^ν` is contained in `Gr_{≤μ}` exactly when `ν ≤ μ`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  IAS/Park City Math. Ser. 24 (2017), §2.1.
-/

public section

open CategoryTheory Opposite WithConv RootPairing TauCeti.Cocharacter TauCeti.FunctorOfPoints
  TauCeti.HopfAlgebra
open TauCeti.LaurentSeries (unitX)
open scoped LaurentSeries PowerSeries TensorProduct

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u v w

namespace TauCeti.SplitMaximalTorus

noncomputable section

section Definition

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable (T : SplitMaximalTorus k H r) {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (b : P.Base)

/-- **The bounded part `Gr_{≤μ}` of the loop Grassmannian.** For a coweight `μ`, the subfunctor of
the points of `Gr_G` over `A` whose image over every field `K` over `A` lies in the orbit of `t^ν`
under the positive loops, for a dominant coweight `ν ≤ μ`. -/
def schubertSubfunctor (μ : Y) : Subfunctor (loopGrassmannian k H).obj where
  obj A := {z | ∀ ⦃K : Type u⦄ [Field K] [Algebra k K] (f : A.unop.unop ⟶ .of k K),
    ∃ ν ∈ dominantChamber P.flip b.flip, P.flip.rootLE b.flip ν μ ∧
      (loopGrassmannian k H).obj.map f.op.op z ∈
        (positiveLoopOrbit (loopPoint k (T.cocharacter P ν))).obj (op (op (.of k K)))}
  map f z hz K _ _ g := by
    obtain ⟨ν, hν, hle, h⟩ := hz (f.unop.unop ≫ g)
    exact ⟨ν, hν, hle, by simpa using h⟩

variable {T b} {μ ν : Y}

/-- A point of `Gr_G` lies in `Gr_{≤μ}` exactly when its image over every field lies in the orbit of
`t^ν` for a dominant coweight `ν ≤ μ`. -/
theorem mem_schubertSubfunctor_iff {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    {z : (loopGrassmannian k H).obj.obj A} :
    z ∈ (T.schubertSubfunctor b μ).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [Algebra k K] (f : A.unop.unop ⟶ .of k K),
        ∃ ν ∈ dominantChamber P.flip b.flip, P.flip.rootLE b.flip ν μ ∧
          (loopGrassmannian k H).obj.map f.op.op z ∈
            (positiveLoopOrbit (loopPoint k (T.cocharacter P ν))).obj (op (op (.of k K))) :=
  Iff.rfl

/-- `Gr_{≤μ}` grows with `μ`. -/
theorem schubertSubfunctor_mono (h : P.flip.rootLE b.flip μ ν) :
    T.schubertSubfunctor b μ ≤ T.schubertSubfunctor b ν := fun _ _ hz _ _ _ f ↦
  let ⟨κ, hκ, hle, hmem⟩ := hz f
  ⟨κ, hκ, P.flip.rootLE_trans b.flip hle h, hmem⟩

/-- **`Gr_{≤μ}` is stable under positive loops.** -/
@[simp]
theorem positiveLoopPerm_mem_schubertSubfunctor_iff {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)) {z : (loopGrassmannian k H).obj.obj A} :
    positiveLoopPerm k H A g z ∈ (T.schubertSubfunctor b μ).obj A ↔
      z ∈ (T.schubertSubfunctor b μ).obj A := by
  refine forall₄_congr fun K _ _ f ↦ exists_congr fun ν ↦ and_congr_right' (and_congr_right' ?_)
  rw [loopGrassmannian_map_positiveLoopPerm]
  exact positiveLoopPerm_mem_positiveLoopOrbit_iff _

variable (T b μ) in
/-- `Gr_{≤μ}` is stable under constant loops. -/
theorem isConstantLoopStable_schubertSubfunctor {K : Type*} [Semiring K] [Bialgebra k K]
    (π : H →ₐc[k] K) : IsConstantLoopStable π (T.schubertSubfunctor b μ) :=
  isConstantLoopStable_of_forall_positiveLoopPerm_mem π fun g _ ↦
    (positiveLoopPerm_mem_schubertSubfunctor_iff g).mpr

/-- `Gr_{≤μ}` contains the orbit of `t^ν` for every dominant coweight `ν ≤ μ`. -/
theorem positiveLoopOrbit_le_schubertSubfunctor (hν : ν ∈ dominantChamber P.flip b.flip)
    (h : P.flip.rootLE b.flip ν μ) :
    positiveLoopOrbit (loopPoint k (T.cocharacter P ν)) ≤ T.schubertSubfunctor b μ :=
  fun _ _ hz _ _ _ f ↦ ⟨ν, hν, h, (positiveLoopOrbit _).map f.op.op hz⟩

/-- **The points of `Gr_{≤μ}` over a field** are the points of the orbits of `t^ν` for the dominant
coweights `ν ≤ μ`. -/
theorem mem_schubertSubfunctor_obj_field_iff {K : Type u} [Field K] [Algebra k K]
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k K)))} :
    z ∈ (T.schubertSubfunctor b μ).obj (op (op (.of k K))) ↔
      ∃ ν ∈ dominantChamber P.flip b.flip, P.flip.rootLE b.flip ν μ ∧
        z ∈ (positiveLoopOrbit (loopPoint k (T.cocharacter P ν))).obj (op (op (.of k K))) := by
  refine ⟨fun h ↦ ?_, fun ⟨ν, hν, hle, h⟩ ↦ positiveLoopOrbit_le_schubertSubfunctor hν hle _ h⟩
  simpa using h (𝟙 _)

variable (T b μ) in
/-- **`Gr_{≤μ}` is a sheaf for the fpqc topology.** -/
theorem isSheaf_schubertSubfunctor :
    Presieve.IsSheaf (CommAlgCat.fpqcTopology k) (T.schubertSubfunctor b μ).toFunctor := by
  have hF := (isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property
  refine (Subfunctor.isSheaf_iff _ hF).mpr fun A z hz K _ _ f ↦ ?_
  -- The covering sieve on which `z` lies in `Gr_{≤μ}` induces a covering of `K`. One of its
  -- algebras `C i` is nonzero, and `z` lies in an orbit over a residue field `L` of `C i`.
  obtain ⟨n, C, g, hff, hmem⟩ := CommAlgCat.mem_fpqcTopology_iff.mp
    ((CommAlgCat.fpqcTopology k).pullback_stable f.op hz)
  obtain ⟨i, hi⟩ : ∃ i, Nontrivial (C i) := by
    by_contra! h
    exact not_subsingleton K hff.injective.subsingleton
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (C i)
  let := Ideal.Quotient.field m
  let q : C i ⟶ .of k (C i ⧸ m) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)
  obtain ⟨ν, hν, hle, h⟩ := hmem i q
  -- `K → L` is faithfully flat, so `z` lies in this orbit already over `K`.
  refine ⟨ν, hν, hle, (Subfunctor.mem_obj_iff_of_covering_singleton _ hF
    (isSheaf_positiveLoopOrbit _) (g i ≫ q).op
    (CommAlgCat.generate_singleton_op_mem_fpqcTopology _ ?_) _).mpr ?_⟩
  · let := (g i ≫ q).hom.toRingHom.toAlgebra
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  · simpa using h

end Definition

namespace RootGroups

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) {b : P.Base} {μ ν : Y}

include D

/-- **The orbits of different dominant coweights are disjoint.** Let `G` be connected with root
groups over a field. If the orbits of `t^μ` and `t^ν` for dominant coweights `μ` and `ν` have a
common point over a nonzero algebra, then `μ = ν`. -/
theorem eq_of_mem_positiveLoopOrbit_loopPoint_cocharacter
    (hμ : μ ∈ dominantChamber P.flip b.flip) (hν : ν ∈ dominantChamber P.flip b.flip)
    {A : CommAlgCat.{u} k} [Nontrivial A] {z : (loopGrassmannian k H).obj.obj (op (op A))}
    (hzμ : z ∈ (positiveLoopOrbit (loopPoint k (T.cocharacter P μ))).obj (op (op A)))
    (hzν : z ∈ (positiveLoopOrbit (loopPoint k (T.cocharacter P ν))).obj (op (op A))) :
    μ = ν := by
  obtain ⟨K, _, _, -, h⟩ :=
    exists_field_extendLoop_mem_doubleCoset_of_mem_positiveLoopOrbit hzμ hzν
  rw [extendLoop_loopPoint, extendLoop_loopPoint, loopPoint_def, loopPoint_def] at h
  have : IsScalarTower k K⟦X⟧ K⸨X⸩ := .of_algebraMap_eq fun x ↦ by
    simp [HahnSeries.algebraMap_apply, PowerSeries.algebraMap_apply, HahnSeries.C_apply]
  have hX : algebraMap K⟦X⟧ K⸨X⸩ PowerSeries.X = (unitX : K⸨X⸩ˣ) := by simp
  -- `h` is stated with `HahnSeries.ofPowerSeriesAlg`, and the relative position with the structure
  -- map of `K⸨X⸩` over `K⟦X⟧`.
  have hι : HahnSeries.ofPowerSeriesAlg ℤ k = IsScalarTower.toAlgHom k K⟦X⟧ K⸨X⸩ := by ext; simp
  rw [hι] at h
  have := D.algebraSmooth
  have : ConnectedSpace (PrimeSpectrum (K⸨X⸩ ⊗[k] H)) :=
    (PrimeSpectrum.homeomorphOfRingEquiv
      (Algebra.TensorProduct.comm k H K⸨X⸩).toRingEquiv).connectedSpace_iff.mp
        (connectedSpace_primeSpectrum_tensorProduct_of_algHom (Bialgebra.counitAlgHom k H) _)
  exact D.eq_of_hasRelativePosition_of_mem_dominantChamber (O := K⟦X⟧) hμ hν
    (hasRelativePosition_iff.mpr ⟨_, _, PowerSeries.irreducible_X, hX, h⟩)
    (hasRelativePosition_pointsHom _ PowerSeries.irreducible_X hX)

/-- **The dominance order on the orbits.** Let `G` be connected with root groups over a field. For a
dominant coweight `ν`, the orbit of `t^ν` is contained in `Gr_{≤μ}` exactly when `ν ≤ μ`. -/
theorem positiveLoopOrbit_le_schubertSubfunctor_iff (hν : ν ∈ dominantChamber P.flip b.flip) :
    positiveLoopOrbit (loopPoint k (T.cocharacter P ν)) ≤ T.schubertSubfunctor b μ ↔
      P.flip.rootLE b.flip ν μ := by
  refine ⟨fun h ↦ ?_, positiveLoopOrbit_le_schubertSubfunctor hν⟩
  have hmem := constPt_loopGrassmannianClass_mem_positiveLoopOrbit
    (loopPoint k (T.cocharacter P ν)) (op (op (.of k k)))
  obtain ⟨κ, hκ, hle, h'⟩ := mem_schubertSubfunctor_obj_field_iff.mp (h _ hmem)
  rwa [D.eq_of_mem_positiveLoopOrbit_loopPoint_cocharacter hν hκ hmem h']

end RootGroups

end

end TauCeti.SplitMaximalTorus
