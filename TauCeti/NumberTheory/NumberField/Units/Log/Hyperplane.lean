/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
public import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.RepresentationTheory.RestrictScalars

/-!
# The unit logarithmic lattice in the sum-zero hyperplane

The weighted logarithms of the units of a number field form a full lattice in the hyperplane
of functions on its infinite places whose coordinate sum is zero. Unlike a logarithmic embedding
which omits a distinguished place, this presentation is compatible with field automorphisms:
an automorphism permutes the logarithmic coordinates by its action on infinite places.
`Subgroup.unitLogLattice` gives the logarithmic image of a subgroup of units as a discrete
sublattice of `fullUnitLattice`. `unitLogProjection` projects `ℝ^{InfinitePlace K}` onto the
hyperplane along the vector of multiplicities of the infinite places.

This is the archimedean part of the equivariant S-unit logarithmic lattice used to compute
Herbrand quotients. We transfer the lattice property from Mathlib's `NumberField.Units.unitLattice`
and use its torsion-kernel theorem, rather than proving Dirichlet's theorem again.

## References

* J. S. Milne, *Class Field Theory*, Chapter VII, §4, the logarithmic unit lattice.
-/

public noncomputable section

open NumberField NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem
open scoped NumberField

namespace TauCeti

variable (K : Type*) [Field K] [NumberField K]

/-- The weighted logarithm of a unit, retaining every infinite place. The product formula
places its image in the sum-zero hyperplane `singleParityCheckCode ℝ (InfinitePlace K)`. -/
def unitLogEmbedding : Additive (𝓞 K)ˣ →+ singleParityCheckCode ℝ (InfinitePlace K) where
  toFun u := ⟨fun w => (mult w : ℝ) * Real.log (w (u.toMul : K)),
    (mem_singleParityCheckCode ℝ (InfinitePlace K)).mpr
      (NumberField.Units.sum_mult_mul_log u.toMul)⟩
  map_zero' := by ext w; simp
  map_add' u v := by
    ext w
    simp [Real.log_mul, mul_add]

/-- The coordinate of the full logarithmic embedding at an infinite place. -/
@[simp] theorem unitLogEmbedding_apply (u : Additive (𝓞 K)ˣ) (w : InfinitePlace K) :
    (unitLogEmbedding K u).val w = (mult w : ℝ) * Real.log (w (u.toMul : K)) :=
  (rfl)

/-- The kernel of the full logarithmic embedding consists exactly of the roots of unity. -/
@[simp] theorem unitLogEmbedding_eq_zero_iff (u : Additive (𝓞 K)ˣ) :
    unitLogEmbedding K u = 0 ↔ u.toMul ∈ NumberField.Units.torsion K := by
  rw [NumberField.Units.mem_torsion]
  constructor
  · intro h w
    exact mult_log_place_eq_zero.mp
      (congrArg (fun x : singleParityCheckCode ℝ (InfinitePlace K) => x.val w) h)
  · intro h
    ext w
    simp [unitLogEmbedding, h w]

/-- The kernel of the full logarithmic embedding is the additive torsion subgroup of units. -/
theorem unitLogEmbedding_ker :
    (unitLogEmbedding K).ker = (NumberField.Units.torsion K).toAddSubgroup := by
  ext u
  simp only [AddMonoidHom.mem_ker, unitLogEmbedding_eq_zero_iff, Additive.mem_toAddSubgroup]

/-- The unit logarithmic lattice, as an integral submodule of the sum-zero hyperplane. -/
def fullUnitLattice : Submodule ℤ (singleParityCheckCode ℝ (InfinitePlace K)) :=
  (unitLogEmbedding K).toIntLinearMap.range

/-- The full unit lattice is exactly the set of logarithmic images of units. -/
@[simp] theorem mem_fullUnitLattice (x : singleParityCheckCode ℝ (InfinitePlace K)) :
    x ∈ fullUnitLattice K ↔ ∃ u, unitLogEmbedding K u = x :=
  (Iff.rfl)

/-- The **unit logarithmic subgroup** `log |(𝓞 K)ˣ| ⊆ ℝ^{InfinitePlace K}`: the weighted logarithms
`(mult(v) log |u|_v)_v` of the units `u` of `𝓞 K`, that is the image of `TauCeti.unitLogEmbedding`
in the ambient space of functions on the infinite places. -/
def unitLogSubgroup : AddSubgroup (InfinitePlace K → ℝ) :=
  ((singleParityCheckCode ℝ (InfinitePlace K)).subtype.toAddMonoidHom.comp
    (unitLogEmbedding K)).range

variable {K} in
/-- The unit logarithmic subgroup consists exactly of the weighted logarithms of units. -/
@[simp] theorem mem_unitLogSubgroup {l : InfinitePlace K → ℝ} :
    l ∈ unitLogSubgroup K ↔
      ∃ u : (𝓞 K)ˣ, (unitLogEmbedding K (Additive.ofMul u) : InfinitePlace K → ℝ) = l :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u.toMul, hu⟩, fun ⟨u, hu⟩ ↦ ⟨Additive.ofMul u, hu⟩⟩

/-! Comparison with Mathlib's coordinates transfers Dirichlet's lattice property and supplies
the coordinate map used for the Euclidean covolume comparison in `Log.Covolume`.
The distinguished place is not part of the full logarithmic embedding. -/

open Classical in
/-- Dropping the distinguished place identifies the sum-zero hyperplane with Mathlib's
logarithmic coordinate space. Its inverse restores that coordinate using the product formula. -/
def unitLogCoordinates : singleParityCheckCode ℝ (InfinitePlace K) ≃ₗ[ℝ] logSpace K where
  toFun x w := x.val w.val
  invFun x := ⟨NumberField.Units.logSpaceExtend K x,
    (mem_singleParityCheckCode ℝ (InfinitePlace K)).mpr
      (NumberField.Units.sum_logSpaceExtend x)⟩
  left_inv x := Subtype.ext (NumberField.Units.logSpaceExtend_eq_self
    ((mem_singleParityCheckCode ℝ (InfinitePlace K)).mp x.property))
  right_inv x := funext (NumberField.Units.logSpaceExtend_apply_val x)
  map_add' x y := by rfl
  map_smul' a x := by rfl

/-- The logarithmic coordinate map retains each coordinate away from the distinguished place. -/
@[simp] theorem unitLogCoordinates_apply (x : singleParityCheckCode ℝ (InfinitePlace K))
    (w : {w : InfinitePlace K // w ≠ w₀}) :
    unitLogCoordinates K x w = x.val w.val :=
  (rfl)

/-- The inverse coordinate map restores the distinguished coordinate as minus the sum of
the others. -/
@[simp] theorem unitLogCoordinates_symm_apply (y : logSpace K) (w : InfinitePlace K) :
    ((unitLogCoordinates K).symm y).val w = NumberField.Units.logSpaceExtend K y w := by rfl

/-- The projection of `ℝ^{InfinitePlace K}` onto the sum-zero hyperplane along the vector of
multiplicities `(mult w)_w`, sending `f` to `(f w - (mult w / [K : ℚ]) ∑_v f v)_w`. It is Mathlib's
`NumberField.mixedEmbedding.fundamentalCone.realSpaceToLogSpace` read in the coordinates
`TauCeti.unitLogCoordinates`. -/
def unitLogProjection :
    (InfinitePlace K → ℝ) →ₗ[ℝ] singleParityCheckCode ℝ (InfinitePlace K) :=
  (unitLogCoordinates K).symm.toLinearMap ∘ₗ mixedEmbedding.fundamentalCone.realSpaceToLogSpace

variable {K} in
/-- In the coordinates omitting the distinguished place, the projection onto the sum-zero hyperplane
is Mathlib's `NumberField.mixedEmbedding.fundamentalCone.realSpaceToLogSpace`. -/
theorem unitLogCoordinates_unitLogProjection (f : InfinitePlace K → ℝ) :
    unitLogCoordinates K (unitLogProjection K f) =
      mixedEmbedding.fundamentalCone.realSpaceToLogSpace f :=
  (unitLogCoordinates K).apply_symm_apply _

variable {K} in
/-- The coordinates of the projection onto the sum-zero hyperplane. -/
@[simp] theorem coe_unitLogProjection_apply (f : InfinitePlace K → ℝ) (w : InfinitePlace K) :
    (unitLogProjection K f : InfinitePlace K → ℝ) w =
      f w - (mult w / Module.finrank ℚ K : ℝ) * ∑ v, f v := by
  set g : InfinitePlace K → ℝ := fun w ↦ f w - (mult w / Module.finrank ℚ K : ℝ) * ∑ v, f v
  have hg : ∑ w, g w = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mult_div_finrank K, one_mul, sub_self]
  have h : mixedEmbedding.fundamentalCone.realSpaceToLogSpace f = fun w ↦ g w.val := by
    ext w
    rw [mixedEmbedding.fundamentalCone.realSpaceToLogSpace_apply]
    ring
  rw [← (unitLogCoordinates K).symm_apply_apply (unitLogProjection K f),
    unitLogCoordinates_unitLogProjection, h, unitLogCoordinates_symm_apply,
    NumberField.Units.logSpaceExtend_eq_self hg]

variable {K} in
/-- The projection onto the sum-zero hyperplane fixes the hyperplane. -/
@[simp] theorem unitLogProjection_coe (x : singleParityCheckCode ℝ (InfinitePlace K)) :
    unitLogProjection K (x : InfinitePlace K → ℝ) = x := by
  ext w
  rw [coe_unitLogProjection_apply,
    (mem_singleParityCheckCode ℝ (InfinitePlace K)).mp x.property, mul_zero, sub_zero]

/-- The full logarithmic embedding has Mathlib's logarithmic embedding as its coordinates. -/
@[simp] theorem unitLogCoordinates_embedding (u : Additive (𝓞 K)ˣ) :
    unitLogCoordinates K (unitLogEmbedding K u) = NumberField.Units.logEmbedding K u := by
  funext w
  rw [unitLogCoordinates_apply, unitLogEmbedding_apply]
  exact (logEmbedding_component u.toMul w).symm

open Classical in
/-- The full logarithmic lattice is the pullback of Mathlib's unit lattice under coordinates. -/
theorem fullUnitLattice_eq_comap :
    fullUnitLattice K = ZLattice.comap ℝ (E := logSpace K)
      (F := singleParityCheckCode ℝ (InfinitePlace K))
      (NumberField.Units.unitLattice K)
      (unitLogCoordinates K).toContinuousLinearEquiv.toLinearMap := by
  ext x
  rw [mem_fullUnitLattice]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, trivial, unitLogCoordinates_embedding K u⟩
  · rintro ⟨u, _, hu⟩
    exact ⟨u, (unitLogCoordinates K).injective ((unitLogCoordinates_embedding K u).trans hu)⟩

/-- The unit logarithmic lattice is discrete. -/
instance discreteTopology_fullUnitLattice : DiscreteTopology (fullUnitLattice K) := by
  classical
  rw [fullUnitLattice_eq_comap]
  infer_instance

/-- **Dirichlet's unit lattice theorem, with all places retained.** The logarithmic image of
the units is a full integral lattice in the sum-zero hyperplane. -/
instance isZLattice_fullUnitLattice : IsZLattice ℝ (fullUnitLattice K) := by
  classical
  simp only [fullUnitLattice_eq_comap]
  infer_instance

section SubgroupLattice

variable {K}

/-- The **logarithmic lattice of a subgroup of units** `Γ ≤ (𝓞 K)ˣ` is the weighted logarithmic
image of its units, as a `ℤ`-submodule of the sum-zero hyperplane. -/
def _root_.Subgroup.unitLogLattice (Γ : Subgroup (𝓞 K)ˣ) :
    Submodule ℤ (singleParityCheckCode ℝ (InfinitePlace K)) :=
  (Γ.toAddSubgroup.map (unitLogEmbedding K)).toIntSubmodule

/-- The logarithmic lattice of `Γ` is the integer submodule associated to its logarithmic image. -/
theorem _root_.Subgroup.unitLogLattice_def (Γ : Subgroup (𝓞 K)ˣ) :
    Γ.unitLogLattice = (Γ.toAddSubgroup.map (unitLogEmbedding K)).toIntSubmodule :=
  (rfl)

/-- The additive subgroup underlying the logarithmic lattice of `Γ` is its logarithmic image. -/
@[simp]
theorem _root_.Subgroup.toAddSubgroup_unitLogLattice (Γ : Subgroup (𝓞 K)ˣ) :
    Γ.unitLogLattice.toAddSubgroup = Γ.toAddSubgroup.map (unitLogEmbedding K) := by
  rw [Γ.unitLogLattice_def, AddSubgroup.toIntSubmodule_toAddSubgroup]

/-- The logarithmic lattice of `Γ` consists of the logarithmic images of the units in `Γ`. -/
@[simp]
theorem _root_.Subgroup.mem_unitLogLattice (Γ : Subgroup (𝓞 K)ˣ)
    {x : singleParityCheckCode ℝ (InfinitePlace K)} :
    x ∈ Γ.unitLogLattice ↔ ∃ u ∈ Γ, unitLogEmbedding K (Additive.ofMul u) = x := by
  rw [← Submodule.mem_toAddSubgroup, Γ.toAddSubgroup_unitLogLattice, AddSubgroup.mem_map]
  exact ⟨fun ⟨u, hu, hx⟩ ↦ ⟨u.toMul, hu, hx⟩, fun ⟨u, hu, hx⟩ ↦ ⟨Additive.ofMul u, hu, hx⟩⟩

/-- The logarithmic lattice is monotone in the subgroup of units. -/
theorem _root_.Subgroup.unitLogLattice_mono : Monotone (Subgroup.unitLogLattice (K := K)) := by
  intro Γ Δ h
  rw [Γ.unitLogLattice_def, Δ.unitLogLattice_def]
  exact AddSubgroup.toIntSubmodule.monotone
    (AddSubgroup.map_mono (Subgroup.toAddSubgroup.monotone h))

variable (K) in
/-- The logarithmic lattice of all units is the full unit lattice. -/
@[simp]
theorem _root_.Subgroup.unitLogLattice_top :
    (⊤ : Subgroup (𝓞 K)ˣ).unitLogLattice = fullUnitLattice K := by
  ext x
  simp

/-- The logarithmic lattice of a subgroup of units lies in the full unit lattice. -/
theorem _root_.Subgroup.unitLogLattice_le_fullUnitLattice (Γ : Subgroup (𝓞 K)ˣ) :
    Γ.unitLogLattice ≤ fullUnitLattice K :=
  Subgroup.unitLogLattice_top K ▸ Subgroup.unitLogLattice_mono le_top

/-- The logarithmic lattice of a subgroup of units is discrete because the full unit lattice
is discrete. -/
instance _root_.Subgroup.discreteTopology_unitLogLattice (Γ : Subgroup (𝓞 K)ˣ) :
    DiscreteTopology Γ.unitLogLattice :=
  DiscreteTopology.of_subset (inferInstance : DiscreteTopology (fullUnitLattice K))
    Γ.unitLogLattice_le_fullUnitLattice

end SubgroupLattice

/-- **Equivariance of the logarithmic embedding.** Transporting a unit along a field
isomorphism transports its coordinate at `w` to the coordinate at the pulled-back place. -/
theorem unitLogEmbedding_mapRingEquiv {L : Type*} [Field L] [NumberField L]
    (e : K ≃+* L) (u : (𝓞 K)ˣ) (w : InfinitePlace L) :
    (unitLogEmbedding L (.ofMul (Units.map (RingOfIntegers.mapRingEquiv e) u))).val w =
      (unitLogEmbedding K (.ofMul u)).val (w.comap (e : K →+* L)) := by
  have hm : mult (w.comap (e : K →+* L)) = mult w := by
    rw [mult, mult, isReal_comap_iff e]
  simp only [unitLogEmbedding_apply, toMul_ofMul, Units.coe_map,
    ← RingOfIntegers.coe_eq_algebraMap, comap_apply, hm]
  exact congrArg (fun x : L => (mult w : ℝ) * Real.log (w x))
    (RingOfIntegers.mapRingEquiv_apply e (u : 𝓞 K))

section GaloisAction

variable (k : Type*) [Field k] [Algebra k K]

/-- The permutation representation on the logarithmic hyperplane: an automorphism acts by
pullback along its inverse on infinite places. -/
def unitLogRepresentation :
    Representation ℝ Gal(K/k) (singleParityCheckCode ℝ (InfinitePlace K)) where
  toFun σ :=
    { toFun x := ⟨fun w => x.val (σ⁻¹ • w), by
        rw [mem_singleParityCheckCode]
        exact (Equiv.sum_comp (MulAction.toPerm σ⁻¹) x.val).trans
          ((mem_singleParityCheckCode ℝ (InfinitePlace K)).mp x.property)⟩
      map_add' x y := by rfl
      map_smul' a x := by rfl }
  map_one' := by ext x w; simp
  map_mul' σ τ := by ext x w; simp [mul_smul]

/-- The Galois action on logarithmic vectors is the permutation of their coordinates. -/
@[simp] theorem unitLogRepresentation_apply (σ : Gal(K/k))
    (x : singleParityCheckCode ℝ (InfinitePlace K))
    (w : InfinitePlace K) :
    (unitLogRepresentation K k σ x).val w = x.val (σ⁻¹ • w) :=
  (rfl)

/-- The full logarithmic embedding intertwines the action on units and the permutation
representation on infinite places. -/
@[simp] theorem unitLogRepresentation_embedding (σ : Gal(K/k)) (u : (𝓞 K)ˣ) :
    unitLogRepresentation K k σ (unitLogEmbedding K (.ofMul u)) =
      unitLogEmbedding K (.ofMul (Units.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) u)) := by
  ext w
  rw [unitLogRepresentation_apply, unitLogEmbedding_mapRingEquiv]
  exact congrArg (fun v : InfinitePlace K => (unitLogEmbedding K (.ofMul u)).val v)
    (smul_eq_comap σ⁻¹ w)

/-- The full unit lattice is Galois-stable, so it is an integral lattice in the permutation
representation on the logarithmic hyperplane. -/
theorem unitLogRepresentation_mem_fullUnitLattice (σ : Gal(K/k))
    {x : singleParityCheckCode ℝ (InfinitePlace K)} (hx : x ∈ fullUnitLattice K) :
    unitLogRepresentation K k σ x ∈ fullUnitLattice K := by
  obtain ⟨u, rfl⟩ := (mem_fullUnitLattice K x).mp hx
  exact (mem_fullUnitLattice K _).mpr
    ⟨.ofMul (Units.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv) u.toMul),
      (unitLogRepresentation_embedding K k σ u.toMul).symm⟩

/-- The integral Galois representation on the full unit logarithmic lattice, obtained by
restricting the permutation representation on the logarithmic hyperplane. -/
def fullUnitLatticeRepresentation : Representation ℤ Gal(K/k) (fullUnitLattice K) :=
  ((unitLogRepresentation K k).restrictScalars ℤ).subrepresentation (fullUnitLattice K)
    fun σ _ hx => by
      simpa only [Submodule.mem_comap, Representation.restrictScalars_apply] using
        unitLogRepresentation_mem_fullUnitLattice K k σ hx

/-- The integral action on the full unit lattice agrees with the ambient permutation action. -/
@[simp] theorem fullUnitLatticeRepresentation_apply (σ : Gal(K/k)) (x : fullUnitLattice K) :
    (fullUnitLatticeRepresentation K k σ x).val = unitLogRepresentation K k σ x.val := by
  simp only [fullUnitLatticeRepresentation, Representation.subrepresentation_apply,
    LinearMap.restrict_apply, Representation.restrictScalars_apply]

end GaloisAction

end TauCeti
