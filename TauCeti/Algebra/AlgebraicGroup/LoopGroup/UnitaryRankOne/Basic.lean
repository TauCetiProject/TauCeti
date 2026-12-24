/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Isometry.RankOne.LatticeStabilizer
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Loop groups of the rank-one unitary group

Let `A` be a commutative algebra over a commutative ring `k`, with a `k`-algebra endomorphism `ρ`,
in applications an involution. For a commutative `k`-algebra `R` let `S = A ⊗[k] R`. The
endomorphism

`∑ aₙ Xⁿ ↦ ∑ (-1)ⁿ ρ(aₙ) Xⁿ`

of `S⸨X⸩` satisfies `X ↦ -X`. This file defines the loop group `R ↦ SU₃(S⸨X⸩)` of the rank-one
unitary group for this endomorphism, and for `n₀, n₁, n₂ ∈ ℤ` the subgroup of loops that stabilize
the lattice `X^{n₀} S⟦X⟧ ⊕ X^{n₁} S⟦X⟧ ⊕ X^{n₂} S⟦X⟧`.

Let `A` be a field. If `ρ = id`, then `A⸨X⸩` is a ramified quadratic extension of the
fixed field `A⸨X²⸩`, for `2 ≠ 0` in `A`. If `ρ` is an involution with fixed field `A₀ ≠ A` and
`c ∈ Aˣ` satisfies `ρ(c) = -c`, then `A⸨X⸩ = A⸨c X⸩` is an unramified quadratic extension of the
fixed field `A₀⸨c X⸩`. Thus both kinds of quasi-split special unitary groups in three variables
occur, together with their restrictions of scalars to `k`.

## Main definitions

* `TauCeti.UnitaryRankOne.loopTwist`: the endomorphism of `S⸨X⸩` given by an endomorphism of `S` and
  `X ↦ -X`.
* `TauCeti.UnitaryRankOne.mapPositiveLoops`: the homomorphism between the stabilizers of the
  lattices `⊕ X^{nᵢ} S⟦X⟧` and `⊕ X^{nᵢ} T⟦X⟧` given by a homomorphism `S → T`.
* `TauCeti.UnitaryRankOne.loopGroup`: the loop group of the rank-one unitary group.
* `TauCeti.UnitaryRankOne.positiveLoopGroup`: the loops that stabilize `⊕ X^{nᵢ} S⟦X⟧`.
* `TauCeti.UnitaryRankOne.positiveLoopToLoop`: its inclusion into the loop group.

## Main results

* `TauCeti.UnitaryRankOne.mem_positiveLoops_iff`: a loop stabilizes the lattice
  exactly when its `(i, j)` entry has no terms of degree less than `nᵢ - nⱼ`.

## References

* G. Pappas and M. Rapoport, *Twisted loop groups and their affine flag varieties*.
-/

public section

open CategoryTheory Matrix LaurentSeries TensorProduct

universe u v w

namespace TauCeti.UnitaryRankOne

/-! ### The twisted endomorphism of Laurent series -/

section LoopTwist

variable {S T : Type*} [CommRing S] [CommRing T]

/-- The endomorphism `∑ aₙ Xⁿ ↦ ∑ (-1)ⁿ ρ(aₙ) Xⁿ` of `S⸨X⸩`: it acts on the coefficients by `ρ` and
sends `X` to `-X`. -/
noncomputable def loopTwist (ρ : S →+* S) : S⸨X⸩ →+* S⸨X⸩ :=
  (LaurentSeries.rescale (-1 : Sˣ) : S⸨X⸩ →+* S⸨X⸩).comp (HahnSeries.mapRingHom ρ)

variable (ρ : S →+* S)

/-- The coefficients of the twisted endomorphism. -/
@[simp]
theorem coeff_loopTwist (f : S⸨X⸩) (n : ℤ) :
    (loopTwist ρ f).coeff n = ((-1 : Sˣ) ^ n : Sˣ) * ρ (f.coeff n) := by
  simp [loopTwist]

/-- The twisted endomorphism on monomials. -/
@[simp]
theorem loopTwist_single (n : ℤ) (a : S) :
    loopTwist ρ (HahnSeries.single n a) = HahnSeries.single n (((-1 : Sˣ) ^ n : Sˣ) * ρ a) := by
  simp [loopTwist, LaurentSeries.rescale_single]

/-- The twisted endomorphism acts on constant series by the endomorphism of the coefficients. -/
theorem loopTwist_C (a : S) : loopTwist ρ (HahnSeries.C a) = HahnSeries.C (ρ a) := by
  simp [HahnSeries.C_apply, loopTwist_single]

/-- The twisted endomorphism sends `X` to `-X`. -/
theorem loopTwist_unitX :
    loopTwist ρ (LaurentSeries.unitX : S⸨X⸩ˣ) = -(LaurentSeries.unitX : S⸨X⸩ˣ) := by
  simp [loopTwist_single]

variable {ρ}

/-- The twisted endomorphism of an involution is an involution. -/
theorem loopTwist_involutive (hρ : Function.Involutive ρ) : Function.Involutive (loopTwist ρ) := by
  intro f
  ext n
  simp [hρ _, map_val_neg_one_zpow, ← mul_assoc, ← Units.val_mul, ← mul_zpow,
    -Units.val_zpow_eq_zpow_val]

/-- The twisted endomorphisms are compatible with homomorphisms of coefficient rings. -/
theorem mapRingHom_loopTwist {τ : T →+* T} {φ : S →+* T} (h : ∀ a, φ (ρ a) = τ (φ a)) (f : S⸨X⸩) :
    HahnSeries.mapRingHom φ (loopTwist ρ f) = loopTwist τ (HahnSeries.mapRingHom φ f) := by
  ext n
  simp [h, map_val_neg_one_zpow]

/-! ### Loops that stabilize a lattice -/

variable (ρ)

/-- The isometries over `S⸨X⸩` that stabilize the lattice `⊕ X^{nᵢ} S⟦X⟧`. For `n = 0` these are the
isometries over `S⟦X⟧`. -/
noncomputable def positiveLoops (n : Fin 3 → ℤ) :
    Subgroup (UnitaryRankOne.Group S⸨X⸩ (loopTwist ρ)) :=
  latticeStabilizer _ (HahnSeries.ofPowerSeries ℤ S).range fun i ↦ LaurentSeries.unitX ^ n i

/-- The group of isometries that stabilize `⊕ X^{nᵢ} S⟦X⟧`, as a lattice stabilizer. -/
theorem positiveLoops_def (n : Fin 3 → ℤ) :
    positiveLoops ρ n = latticeStabilizer (loopTwist ρ) (HahnSeries.ofPowerSeries ℤ S).range
      fun i ↦ LaurentSeries.unitX ^ n i :=
  (rfl)

variable {ρ}

/-- **An isometry stabilizes the lattice `⊕ X^{nᵢ} S⟦X⟧` exactly when its `(i, j)` entry has no
terms of degree less than `nᵢ - nⱼ`.** -/
theorem mem_positiveLoops_iff {n : Fin 3 → ℤ} {g : UnitaryRankOne.Group S⸨X⸩ (loopTwist ρ)} :
    g ∈ positiveLoops ρ n ↔ ∀ i j, ∀ m < n i - n j,
      ((g : SpecialLinearGroup (Fin 3) S⸨X⸩) i j).coeff m = 0 := by
  rw [positiveLoops, mem_latticeStabilizer_iff]
  refine forall₂_congr fun i j ↦ ?_
  refine (LaurentSeries.mem_range_ofPowerSeries_iff (f := _)).trans ?_
  rw [← _root_.zpow_neg, LaurentSeries.val_unitX_zpow, LaurentSeries.val_unitX_zpow]
  simp only [HahnSeries.coeff_mul_single, HahnSeries.coeff_single_mul, one_mul, mul_one]
  exact ⟨fun h m hm ↦ by simpa using h (m - n i + n j) (by omega),
    fun h m hm ↦ h _ (by omega)⟩

/-- A homomorphism of coefficient rings preserves the isometries that stabilize a lattice. -/
theorem mapHom_mem_positiveLoops {τ : T →+* T} {φ : S →+* T} (h : ∀ a, φ (ρ a) = τ (φ a))
    {n : Fin 3 → ℤ} {g : UnitaryRankOne.Group S⸨X⸩ (loopTwist ρ)} (hg : g ∈ positiveLoops ρ n) :
    mapHom (HahnSeries.mapRingHom φ) (mapRingHom_loopTwist h) g ∈ positiveLoops τ n :=
  mem_positiveLoops_iff.mpr fun i j m hm ↦ by
    simp [coe_mapHom, mem_positiveLoops_iff.mp hg i j m hm]

/-- The homomorphism between the stabilizers of the lattices `⊕ X^{nᵢ} S⟦X⟧` and `⊕ X^{nᵢ} T⟦X⟧`
that is induced by a homomorphism `S → T` of coefficient rings. -/
noncomputable def mapPositiveLoops {τ : T →+* T} {φ : S →+* T} (h : ∀ a, φ (ρ a) = τ (φ a))
    (n : Fin 3 → ℤ) : positiveLoops ρ n →* positiveLoops τ n :=
  ((mapHom (HahnSeries.mapRingHom φ) (mapRingHom_loopTwist h)).comp
    (positiveLoops ρ n).subtype).codRestrict _ fun g ↦ mapHom_mem_positiveLoops h g.property

/-- The induced homomorphism between stabilizers is the restriction of the one between the groups of
isometries. -/
@[simp]
theorem coe_mapPositiveLoops {τ : T →+* T} {φ : S →+* T} (h : ∀ a, φ (ρ a) = τ (φ a))
    {n : Fin 3 → ℤ} (g : positiveLoops ρ n) :
    (mapPositiveLoops h n g : UnitaryRankOne.Group T⸨X⸩ (loopTwist τ)) =
      mapHom (HahnSeries.mapRingHom φ) (mapRingHom_loopTwist h) g :=
  (rfl)

/-- The identity of the coefficient ring induces the identity of the stabilizer. -/
@[simp]
theorem mapPositiveLoops_id (h : ∀ a, RingHom.id S (ρ a) = ρ (RingHom.id S a)) (n : Fin 3 → ℤ) :
    mapPositiveLoops h n = MonoidHom.id (positiveLoops ρ n) :=
  MonoidHom.ext fun g ↦ Subtype.ext <| by
    simp only [coe_mapPositiveLoops, HahnSeries.mapRingHom_id, mapHom_id, MonoidHom.id_apply]

/-- The homomorphisms between stabilizers induced by homomorphisms of coefficient rings compose. -/
theorem mapPositiveLoops_comp {U : Type*} [CommRing U] {τ : T →+* T} {υ : U →+* U} {φ : S →+* T}
    {ψ : T →+* U} (h : ∀ a, φ (ρ a) = τ (φ a)) (h' : ∀ a, ψ (τ a) = υ (ψ a)) (n : Fin 3 → ℤ) :
    (mapPositiveLoops h' n).comp (mapPositiveLoops h n) =
      mapPositiveLoops (φ := ψ.comp φ) (fun a ↦ by simp [h, h']) n :=
  MonoidHom.ext fun g ↦ Subtype.ext <| by
    simp only [coe_mapPositiveLoops, HahnSeries.mapRingHom_comp, MonoidHom.comp_apply,
      ← mapHom_comp _ _ (mapRingHom_loopTwist h) (mapRingHom_loopTwist h')]

end LoopTwist

/-! ### The loop group and its positive loop groups -/

variable {k : Type u} [CommRing k] {A : Type v} [CommRing A] [Algebra k A] (ρ : A →ₐ[k] A)

/-- The endomorphism `ρ ⊗ id` of `A ⊗[k] R`. -/
noncomputable abbrev coeffTwist (R : Type w) [CommRing R] [Algebra k R] :
    A ⊗[k] R →+* A ⊗[k] R :=
  (Algebra.TensorProduct.map ρ (AlgHom.id k R)).toRingHom

/-- The endomorphism `ρ ⊗ id` is an involution if `ρ` is one. -/
theorem coeffTwist_involutive {ρ : A →ₐ[k] A} (hρ : Function.Involutive ρ) (R : Type w)
    [CommRing R] [Algebra k R] : Function.Involutive (coeffTwist ρ R) := by
  intro x
  induction x with
  | tmul a r => simp [hρ a]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The homomorphism `A ⊗[k] R → A ⊗[k] R'` of coefficient rings induced by `f : R ⟶ R'`: the
ring homomorphism underlying the extension of scalars of `f` to `A`. -/
noncomputable abbrev coeffMap (A : Type v) [CommRing A] [Algebra k A] {R R' : CommAlgCat.{w} k}
    (f : R ⟶ R') : A ⊗[k] R →+* A ⊗[k] R' :=
  ((CommAlgCat.extendScalars k A).map f).hom.toRingHom

/-- The homomorphisms of coefficient rings commute with the endomorphisms `ρ ⊗ id`. -/
theorem coeffMap_coeffTwist {R R' : CommAlgCat.{w} k} (f : R ⟶ R') (x : A ⊗[k] R) :
    coeffMap A f (coeffTwist ρ R x) = coeffTwist ρ R' (coeffMap A f x) := by
  induction x with
  | tmul a r => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The homomorphism of coefficient rings on pure tensors. -/
theorem coeffMap_tmul {R R' : CommAlgCat.{w} k} (f : R ⟶ R') (a : A) (r : R) :
    coeffMap A f (a ⊗ₜ r) = a ⊗ₜ f r := by
  simp

private theorem coeffMap_id (R : CommAlgCat.{w} k) : coeffMap A (𝟙 R) = RingHom.id _ :=
  congrArg (·.hom.toRingHom) ((CommAlgCat.extendScalars k A).map_id R)

private theorem coeffMap_comp {R R' R'' : CommAlgCat.{w} k} (f : R ⟶ R') (f' : R' ⟶ R'') :
    coeffMap A (f ≫ f') = (coeffMap A f').comp (coeffMap A f) :=
  congrArg (·.hom.toRingHom) ((CommAlgCat.extendScalars k A).map_comp f f')

/-- The **loop group of the rank-one unitary group**: the functor that sends a commutative
`k`-algebra `R` to the rank-one unitary group over `(A ⊗[k] R)⸨X⸩` for the endomorphism that is
`ρ` on `A` and sends `X` to `-X`. -/
@[expose] noncomputable def loopGroup : CommAlgCat.{w} k ⥤ GrpCat.{max v w} where
  obj R := GrpCat.of (UnitaryRankOne.Group (A ⊗[k] R)⸨X⸩ (loopTwist (coeffTwist ρ R)))
  map f := GrpCat.ofHom <| mapHom (HahnSeries.mapRingHom (coeffMap A f))
    (mapRingHom_loopTwist (coeffMap_coeffTwist ρ f))
  map_id R := by
    simp only [coeffMap_id, HahnSeries.mapRingHom_id, mapHom_id]
    exact GrpCat.ofHom_id
  map_comp f f' := by
    simp only [coeffMap_comp, HahnSeries.mapRingHom_comp]
    rw [← GrpCat.ofHom_comp, mapHom_comp]

/-- The group of loops over `R` is the rank-one unitary group over `(A ⊗[k] R)⸨X⸩`. -/
theorem loopGroup_obj (R : CommAlgCat.{w} k) :
    (loopGroup ρ).obj R =
      GrpCat.of (UnitaryRankOne.Group (A ⊗[k] R)⸨X⸩ (loopTwist (coeffTwist ρ R))) :=
  (rfl)

/-- A morphism `f : R ⟶ R'` acts on a loop by applying `id ⊗ f` to the coefficients of its
entries. -/
theorem loopGroup_map_apply {R R' : CommAlgCat.{w} k} (f : R ⟶ R')
    (g : UnitaryRankOne.Group (A ⊗[k] R)⸨X⸩ (loopTwist (coeffTwist ρ R))) :
    (loopGroup ρ).map f g = mapHom (HahnSeries.mapRingHom (coeffMap A f))
      (mapRingHom_loopTwist (coeffMap_coeffTwist ρ f)) g :=
  (rfl)

/-- The functor of the loops that stabilize the lattice `⊕ X^{nᵢ} S⟦X⟧`, where `S = A ⊗[k] R`. For
`n = 0` these are the isometries over `S⟦X⟧`. -/
@[expose] noncomputable def positiveLoopGroup (n : Fin 3 → ℤ) :
    CommAlgCat.{w} k ⥤ GrpCat.{max v w} where
  obj R := GrpCat.of (positiveLoops (coeffTwist ρ R) n)
  map f := GrpCat.ofHom (mapPositiveLoops (coeffMap_coeffTwist ρ f) n)
  map_id R := by
    simp only [coeffMap_id, mapPositiveLoops_id]
    exact GrpCat.ofHom_id
  map_comp f f' := by
    simp only [coeffMap_comp]
    rw [← GrpCat.ofHom_comp, mapPositiveLoops_comp]

/-- The group of positive loops over `R` is the group of isometries over `(A ⊗[k] R)⸨X⸩` that
stabilize the lattice. -/
theorem positiveLoopGroup_obj (n : Fin 3 → ℤ) (R : CommAlgCat.{w} k) :
    (positiveLoopGroup ρ n).obj R = GrpCat.of (positiveLoops (coeffTwist ρ R) n) :=
  (rfl)

/-- A morphism `f : R ⟶ R'` acts on a positive loop as on a loop, by applying `id ⊗ f` to the
coefficients of its entries. -/
@[simp]
theorem coe_positiveLoopGroup_map_apply (n : Fin 3 → ℤ) {R R' : CommAlgCat.{w} k} (f : R ⟶ R')
    (g : positiveLoops (coeffTwist ρ R) n) :
    ((positiveLoopGroup ρ n).map f g : positiveLoops (coeffTwist ρ R') n).val =
      mapHom (HahnSeries.mapRingHom (coeffMap A f))
        (mapRingHom_loopTwist (coeffMap_coeffTwist ρ f)) g.val :=
  coe_mapPositiveLoops (coeffMap_coeffTwist ρ f) g

/-- The inclusion of the loops that stabilize a lattice into the loop group. -/
noncomputable def positiveLoopToLoop (n : Fin 3 → ℤ) :
    positiveLoopGroup.{u, v, w} ρ n ⟶ loopGroup ρ where
  app R := GrpCat.ofHom (positiveLoops (coeffTwist ρ R) n).subtype
  naturality _ _ f := GrpCat.ext fun g ↦
    (coe_positiveLoopGroup_map_apply ρ n f g).trans (loopGroup_map_apply ρ f g.val).symm

/-- The components of the inclusion are the inclusions of the subgroups. -/
@[simp]
theorem positiveLoopToLoop_app_apply (n : Fin 3 → ℤ) (R : CommAlgCat.{w} k)
    (g : positiveLoops (coeffTwist ρ R) n) : (positiveLoopToLoop ρ n).app R g = g.val :=
  (rfl)

/-- The image of the inclusion consists of the loops that stabilize the lattice. -/
theorem range_positiveLoopToLoop_app (n : Fin 3 → ℤ) (R : CommAlgCat.{w} k) :
    ((positiveLoopToLoop ρ n).app R).hom.range = positiveLoops (coeffTwist ρ R) n :=
  Subgroup.range_subtype _

end TauCeti.UnitaryRankOne
