/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CommonDeterminant
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.GroupTheory.Index
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Centres of determinant fibre products

Let `A` be a commutative ring and `f : B →* Aˣ` a homomorphism from a commutative group.
In the pullback of the determinant along `f`, the central pairs are precisely
`(u I, b)` with `u ^ d = f b`, where `d` is the matrix size. This calculation uses
Mathlib's scalar criterion `Matrix.mem_range_scalar_of_commute_transvectionStruct`.

For the Hilbert modular group with scalar determinant, take `d = 2` and let `f` be
the map on units of a coefficient algebra. After splitting the algebra,
`Matrix.GeneralLinearGroup.detScalarMulEquivCommonDeterminant` identifies this group
with tuples of matrices of equal determinant. The centre then consists of scalar
tuples with equal squares. These equations work over arbitrary test rings, including
rings with nilpotents.

Choosing a factor gives `commonDeterminantSubgroup.centerEquivUnitsProdRootsOfUnity`.
It separates the diagonal unit from the ratios to that unit, one root of unity
per remaining factor. The ratios identify the quotient by diagonal scalars,
which in size two over a field of characteristic zero has order `2 ^ (g - 1)`
for `g` factors. The unit and ratio formulas commute with change of coefficients
by `commonDeterminantSubgroup.mapCenter`.

The determinant convention follows Birkbeck, Heuer and Williams, *Overconvergent
Hilbert modular forms via perfectoid modular varieties*, Notation 5.1.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n A B R ι : Type*} [Fintype n] [DecidableEq n] [CommRing A] [CommGroup B]
  [CommRing R]

section Pullback

variable {f : B →* Aˣ}

/-- In the determinant pullback, centrality is detected on the matrix coordinate.
All determinant-one matrices lift with second coordinate one. -/
theorem mem_center_detPullback_iff
    {x : (det.comp (MonoidHom.fst (GL n A) B)).eqLocus (f.comp (MonoidHom.snd _ _))} :
    x ∈ Subgroup.center _ ↔ x.val.1 ∈ Subgroup.center (GL n A) := by
  constructor
  · intro hx
    rw [mem_center_iff_val_mem_range_scalar]
    refine Matrix.mem_range_scalar_of_commute_transvectionStruct fun t ↦ ?_
    let g : SpecialLinearGroup n A := ⟨t.toMatrix, t.det⟩
    have hg : det (g : GL n A) = f 1 := by simp
    have h := Subgroup.mem_center_iff.mp hx ⟨(g, 1), hg⟩
    exact congrArg (fun z ↦ z.val.1.val) h
  · exact fun hx ↦ Subgroup.mem_center_iff.mpr fun y ↦
      Subtype.ext (Prod.ext (Subgroup.mem_center_iff.mp hx y.val.1) (mul_comm y.val.2 x.val.2))

variable (n) [Nonempty n] (f)

/-- The centre of the determinant pullback is the pullback of the power map on units.
In particular the multiplier is retained even when `f` is not injective. -/
noncomputable def powPullbackEquivCenterDetPullback :
    ((powMonoidHom (Fintype.card n)).comp (MonoidHom.fst Aˣ B)).eqLocus
        (f.comp (MonoidHom.snd _ _)) ≃*
      Subgroup.center ((det.comp (MonoidHom.fst (GL n A) B)).eqLocus
        (f.comp (MonoidHom.snd _ _))) := by
  let P := ((powMonoidHom (Fintype.card n)).comp (MonoidHom.fst Aˣ B)).eqLocus
    (f.comp (MonoidHom.snd _ _))
  let G := (det.comp (MonoidHom.fst (GL n A) B)).eqLocus (f.comp (MonoidHom.snd _ _))
  have lift (x : P) : (scalar n x.val.1, x.val.2) ∈ G := by
    exact (det_scalar x.val.1).trans x.property
  let φ : P →* Subgroup.center G :=
    { toFun := fun x ↦ ⟨⟨_, lift x⟩, mem_center_detPullback_iff.mpr
        (center_eq_range_scalar.ge ⟨x.val.1, rfl⟩)⟩
      map_one' := Subtype.ext (Subtype.ext (Prod.ext (map_one (scalar n)) rfl))
      map_mul' := fun x y ↦ Subtype.ext (Subtype.ext
        (Prod.ext (map_mul (scalar n) x.val.1 y.val.1) rfl)) }
  refine MulEquiv.ofBijective φ ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
  · exact Subtype.ext (Prod.ext (scalar_injective (n := n)
      (congrArg (fun w ↦ w.val.val.1) h)) (congrArg (fun w ↦ w.val.val.2) h))
  · obtain ⟨u, hu⟩ := center_eq_range_scalar.le (mem_center_detPullback_iff.mp z.property)
    have h : u ^ Fintype.card n = f z.val.val.2 := by
      rw [← det_scalar, hu]
      exact z.val.property
    exact ⟨⟨(u, z.val.val.2), h⟩, Subtype.ext (Subtype.ext (Prod.ext hu rfl))⟩

/-- The power pullback parametrizes the centre by scalar matrices and their multipliers. -/
@[simp] theorem powPullbackEquivCenterDetPullback_apply
    (x : ((powMonoidHom (Fintype.card n)).comp (MonoidHom.fst Aˣ B)).eqLocus
      (f.comp (MonoidHom.snd _ _))) :
    (powPullbackEquivCenterDetPullback n f x).val.val = (scalar n x.val.1, x.val.2) :=
  (rfl)

/-- The inverse recovers the scalar of the original matrix. -/
@[simp] theorem scalar_powPullbackEquivCenterDetPullback_symm_apply_fst
    (z : Subgroup.center ((det.comp (MonoidHom.fst (GL n A) B)).eqLocus
      (f.comp (MonoidHom.snd _ _)))) :
    scalar n ((powPullbackEquivCenterDetPullback n f).symm z).val.1 = z.val.val.1 := by
  simpa only [powPullbackEquivCenterDetPullback_apply] using
    congrArg (fun w ↦ w.val.val.1) ((powPullbackEquivCenterDetPullback n f).apply_symm_apply z)

@[simp] theorem powPullbackEquivCenterDetPullback_symm_apply_snd
    (z : Subgroup.center ((det.comp (MonoidHom.fst (GL n A) B)).eqLocus
      (f.comp (MonoidHom.snd _ _)))) :
    ((powPullbackEquivCenterDetPullback n f).symm z).val.2 = z.val.val.2 := by
  simpa only [powPullbackEquivCenterDetPullback_apply] using
    congrArg (fun w ↦ w.val.val.2) ((powPullbackEquivCenterDetPullback n f).apply_symm_apply z)

end Pullback

/-- A common-determinant tuple is central if and only if each factor is central in the
full general linear group. Constant tuples test commutation in every factor. -/
theorem mem_center_commonDeterminantSubgroup_iff
    {g : commonDeterminantSubgroup ι (R := R) (n := n)} :
    g ∈ Subgroup.center _ ↔ ∀ i, g.val i ∈ Subgroup.center (GL n R) := by
  constructor
  · intro hg i
    refine Subgroup.mem_center_iff.mpr fun a ↦ ?_
    have ha : (fun _ : ι ↦ a) ∈ commonDeterminantSubgroup ι :=
      mem_commonDeterminantSubgroup_iff.mpr fun _ _ ↦ rfl
    exact congrArg (fun z ↦ z.val i) (Subgroup.mem_center_iff.mp hg ⟨_, ha⟩)
  · exact fun h ↦ Subgroup.mem_center_iff.mpr fun a ↦
      Subtype.ext (funext fun i ↦ Subgroup.mem_center_iff.mp (h i) (a.val i))

namespace commonDeterminantSubgroup

/-- The diagonal scalar homomorphism into the common-determinant centre. -/
def diagonalScalar (ι n : Type*) [Fintype n] [DecidableEq n] :
    Rˣ →* Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n)) where
  toFun a :=
    ⟨⟨fun _ ↦ scalar n a, mem_commonDeterminantSubgroup_iff.mpr fun _ _ ↦ rfl⟩,
      mem_center_commonDeterminantSubgroup_iff.mpr fun _ ↦
        center_eq_range_scalar.ge ⟨a, rfl⟩⟩
  map_one' := Subtype.ext (Subtype.ext (funext fun _ ↦ map_one (scalar n)))
  map_mul' a b := Subtype.ext (Subtype.ext (funext fun _ ↦ map_mul (scalar n) a b))

@[simp] theorem diagonalScalar_apply (a : Rˣ) (i : ι) :
    (diagonalScalar ι n a).val.val i = scalar n a :=
  (rfl)

section BaseChange

variable {S T : Type*} [CommRing S] [CommRing T]

/-- Entrywise change of coefficients on central tuples. This works even when the
ring homomorphism is neither injective nor surjective. -/
def mapCenter (f : R →+* S) :
    Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n)) →*
      Subgroup.center (commonDeterminantSubgroup ι (R := S) (n := n)) :=
  let G := commonDeterminantSubgroup ι (R := R) (n := n)
  let φ := ((map f).compLeft ι).comp G.subtype
  have hφ (x : G) : φ x ∈ commonDeterminantSubgroup ι := by
    refine mem_commonDeterminantSubgroup_iff.mpr fun i j ↦ ?_
    simp only [φ, MonoidHom.comp_apply, MonoidHom.compLeft_apply, Subgroup.subtype_apply,
      Function.comp_apply, GeneralLinearGroup.map_det,
      mem_commonDeterminantSubgroup_iff.mp x.property i j]
  ((φ.codRestrict _ hφ).comp (Subgroup.center G).subtype).codRestrict _ fun z ↦
    mem_center_commonDeterminantSubgroup_iff.mpr fun i ↦
      map_center_le f (mem_center_commonDeterminantSubgroup_iff.mp z.property i)

@[simp] theorem mapCenter_apply (f : R →+* S)
    (z : Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n))) (i : ι) :
    (mapCenter f z).val.val i = map f (z.val.val i) :=
  (rfl)

@[simp] theorem mapCenter_id :
    mapCenter (n := n) (ι := ι) (RingHom.id R) = MonoidHom.id _ := by
  refine MonoidHom.ext fun z ↦ Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
  simp [map_id]

@[simp] theorem mapCenter_comp (f : R →+* S) (g : S →+* T) :
    mapCenter (n := n) (ι := ι) (g.comp f) = (mapCenter g).comp (mapCenter f) := by
  refine MonoidHom.ext fun z ↦ Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
  simp

@[simp] theorem mapCenter_diagonalScalar (f : R →+* S) (a : Rˣ) :
    mapCenter f (diagonalScalar ι n a) = diagonalScalar ι n (Units.map f a) := by
  refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
  simp [map_scalar]

end BaseChange

variable [Nonempty n]

/-- The unit multiplying the identity matrix at the `i`th coordinate of a central tuple. -/
noncomputable def centerUnit (i : ι) :
    Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n)) →* Rˣ :=
  let eval := (Pi.evalMonoidHom (fun _ : ι ↦ GL n R) i).comp
    ((commonDeterminantSubgroup ι).subtype.comp (Subgroup.center _).subtype)
  (MonoidHom.ofInjective scalar_injective).symm.toMonoidHom.comp
    (eval.codRestrict (scalar n).range fun z ↦
      center_eq_range_scalar.le (mem_center_commonDeterminantSubgroup_iff.mp z.property i))

/-- Reconstruct the matrix in a factor from its central unit. -/
@[simp] theorem scalar_centerUnit (i : ι)
    (z : Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n))) :
    scalar n (centerUnit i z) = z.val.val i := by
  simp [centerUnit]

/-- The map to the unit in each factor jointly detects equality in the centre. -/
@[ext] theorem center_ext
    {z w : Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n))}
    (h : ∀ i, centerUnit i z = centerUnit i w) : z = w := by
  refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
  rw [← scalar_centerUnit i z, h, scalar_centerUnit]

/-- The common determinant, evaluated at any factor, is the power of the central unit
at any other factor. -/
theorem centerUnit_pow_eq_det (i j : ι)
    (z : Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n))) :
    centerUnit i z ^ Fintype.card n = det (z.val.val j) := by
  rw [← det_scalar, scalar_centerUnit]
  exact mem_commonDeterminantSubgroup_iff.mp z.val.property i j

/-- Central units relative to a distinguished factor, as roots of unity. -/
noncomputable def centerRatios (i : ι) :
    Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n)) →*
      ({j // j ≠ i} → rootsOfUnity (Fintype.card n) R) :=
  MonoidHom.pi fun j ↦ MonoidHom.codRestrict (centerUnit j.val / centerUnit i) _ fun z ↦ by
    rw [mem_rootsOfUnity, div_apply, div_pow,
      centerUnit_pow_eq_det j.val i, centerUnit_pow_eq_det i i, div_self']

@[simp] theorem coe_centerRatios_apply (i : ι)
    (z : Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n))) (j : {j // j ≠ i}) :
    (centerRatios i z j : Rˣ) = centerUnit j.val z / centerUnit i z :=
  (rfl)

/-- Choosing one factor splits the centre into the diagonal unit group and one copy
of the roots of unity for each remaining factor. In size two the latter are `μ₂`. -/
noncomputable def centerEquivUnitsProdRootsOfUnity (i : ι) :
    Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n)) ≃*
      Rˣ × ({j // j ≠ i} → rootsOfUnity (Fintype.card n) R) := by
  classical
  refine MulEquiv.ofBijective ((centerUnit i).prod (centerRatios i)) ⟨?_, ?_⟩
  · intro z w h
    have hi : centerUnit i z = centerUnit i w := congrArg Prod.fst h
    refine center_ext fun j ↦ ?_
    by_cases hj : j = i
    · exact hj ▸ hi
    have he : centerRatios i z ⟨j, hj⟩ = centerRatios i w ⟨j, hj⟩ :=
      congrFun (congrArg Prod.snd h) ⟨j, hj⟩
    simpa only [coe_centerRatios_apply, hi, div_left_inj] using congrArg Subtype.val he
  · rintro ⟨a, ξ⟩
    let u (j : ι) : Rˣ := if h : j = i then a else (ξ ⟨j, h⟩ : Rˣ) * a
    have hu (j : ι) : u j ^ Fintype.card n = a ^ Fintype.card n := by
      by_cases h : j = i
      · simp [u, h]
      · simp only [u, dite_eq_right h, mul_pow,
          (mem_rootsOfUnity ..).mp (ξ ⟨j, h⟩).property, one_mul]
    have hm : (fun j ↦ scalar n (u j)) ∈ commonDeterminantSubgroup ι :=
      mem_commonDeterminantSubgroup_iff.mpr fun j k ↦ by simp only [det_scalar, hu]
    let z : Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n)) :=
      ⟨⟨_, hm⟩, mem_center_commonDeterminantSubgroup_iff.mpr fun j ↦
        center_eq_range_scalar.ge ⟨u j, rfl⟩⟩
    have hz (j : ι) : centerUnit j z = u j :=
      scalar_injective (n := n) (scalar_centerUnit j z)
    refine ⟨z, Prod.ext ((hz i).trans (by simp [u])) (funext fun j ↦ Subtype.ext ?_)⟩
    simp [hz, u, j.property]

@[simp] theorem centerEquivUnitsProdRootsOfUnity_apply (i : ι)
    (z : Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n))) :
    centerEquivUnitsProdRootsOfUnity i z = (centerUnit i z, centerRatios i z) :=
  (rfl)

/-- The distinguished factor of the reconstructed tuple has the given unit. -/
@[simp] theorem centerUnit_centerEquivUnitsProdRootsOfUnity_symm (i : ι)
    (x : Rˣ × ({j // j ≠ i} → rootsOfUnity (Fintype.card n) R)) :
    centerUnit i ((centerEquivUnitsProdRootsOfUnity (n := n) i).symm x) = x.1 := by
  have h := (centerEquivUnitsProdRootsOfUnity (n := n) i).apply_symm_apply x
  rw [centerEquivUnitsProdRootsOfUnity_apply] at h
  exact congrArg Prod.fst h

/-- The ratios of the reconstructed tuple are the prescribed roots. -/
@[simp] theorem centerRatios_centerEquivUnitsProdRootsOfUnity_symm (i : ι)
    (x : Rˣ × ({j // j ≠ i} → rootsOfUnity (Fintype.card n) R)) :
    centerRatios i ((centerEquivUnitsProdRootsOfUnity (n := n) i).symm x) = x.2 := by
  have h := (centerEquivUnitsProdRootsOfUnity (n := n) i).apply_symm_apply x
  rw [centerEquivUnitsProdRootsOfUnity_apply] at h
  exact congrArg Prod.snd h

/-- Every other unit is obtained by multiplying the distinguished unit by its ratio. -/
@[simp] theorem centerUnit_centerEquivUnitsProdRootsOfUnity_symm_of_ne {i j : ι} (h : j ≠ i)
    (x : Rˣ × ({j // j ≠ i} → rootsOfUnity (Fintype.card n) R)) :
    centerUnit j ((centerEquivUnitsProdRootsOfUnity (n := n) i).symm x) =
      (x.2 ⟨j, h⟩ : Rˣ) * x.1 := by
  have hr := congrFun (centerRatios_centerEquivUnitsProdRootsOfUnity_symm
    (n := n) i x) ⟨j, h⟩
  simpa only [coe_centerRatios_apply, centerUnit_centerEquivUnitsProdRootsOfUnity_symm,
    div_eq_iff_eq_mul] using congrArg Subtype.val hr

/-- Projecting the centre to the ratio factors is surjective. -/
theorem centerRatios_surjective (i : ι) :
    Function.Surjective (centerRatios (R := R) (n := n) i) := by
  intro ξ
  exact ⟨_, centerRatios_centerEquivUnitsProdRootsOfUnity_symm (n := n) i (1, ξ)⟩

@[simp] theorem centerUnit_diagonalScalar (a : Rˣ) (i : ι) :
    centerUnit i (diagonalScalar ι n a) = a :=
  scalar_injective (n := n) (scalar_centerUnit i _)

/-- The distinguished unit splits the diagonal scalar inclusion. -/
theorem diagonalScalar_injective [Nonempty ι] :
    Function.Injective (diagonalScalar (R := R) ι n) :=
  Function.LeftInverse.injective (centerUnit_diagonalScalar · (Classical.arbitrary ι))

/-- Diagonal scalars have trivial ratios. -/
@[simp] theorem centerRatios_diagonalScalar (a : Rˣ) (i : ι) :
    centerRatios i (diagonalScalar ι n a) = 1 := by
  funext j
  exact Subtype.ext (by simp)

/-- The diagonal scalar subgroup is the kernel of the ratios for any distinguished factor. -/
theorem ker_centerRatios (i : ι) :
    (centerRatios (R := R) (n := n) i).ker = (diagonalScalar ι n).range := by
  ext z
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  refine ⟨fun h ↦ ⟨centerUnit i z, ?_⟩, ?_⟩
  · apply (centerEquivUnitsProdRootsOfUnity i).injective
    simp [h]
  · rintro ⟨a, rfl⟩
    exact centerRatios_diagonalScalar _ _

/-- The centre modulo diagonal scalars is the full product of the ratio groups. -/
noncomputable def quotientDiagonalScalarEquiv (i : ι) :
    (Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n)) ⧸
      (diagonalScalar ι n).range) ≃* ({j // j ≠ i} → rootsOfUnity (Fintype.card n) R) :=
  QuotientGroup.liftEquiv _ (centerRatios_surjective i) (ker_centerRatios i).symm

@[simp] theorem quotientDiagonalScalarEquiv_mk (i : ι)
    (z : Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n))) :
    quotientDiagonalScalarEquiv i (QuotientGroup.mk z) = centerRatios i z :=
  QuotientGroup.liftEquiv_mk _ _ _ _

/-- A representative of a quotient class with distinguished unit one. -/
theorem quotientDiagonalScalarEquiv_symm_apply (i : ι)
    (ξ : {j // j ≠ i} → rootsOfUnity (Fintype.card n) R) :
    (quotientDiagonalScalarEquiv (n := n) i).symm ξ =
      QuotientGroup.mk ((centerEquivUnitsProdRootsOfUnity (n := n) i).symm (1, ξ)) := by
  apply (quotientDiagonalScalarEquiv i).injective
  rw [MulEquiv.apply_symm_apply, quotientDiagonalScalarEquiv_mk,
    centerRatios_centerEquivUnitsProdRootsOfUnity_symm]

/-- For finitely many factors the index of diagonal scalars in the centre is the
number of independent choices of root of unity. As usual, infinite index is encoded by zero. -/
theorem index_range_diagonalScalar [Finite ι] :
    (diagonalScalar (R := R) ι n).range.index =
      Nat.card (rootsOfUnity (Fintype.card n) R) ^ (Nat.card ι - 1) := by
  classical
  cases isEmpty_or_nonempty ι
  · rw [Nat.card_of_isEmpty (α := ι), Nat.zero_sub, pow_zero, Subgroup.index_eq_one]
    exact Subsingleton.elim _ _
  let i := Classical.arbitrary ι
  let _ := Fintype.ofFinite ι
  have hi : Nat.card {j // j ≠ i} = Nat.card ι - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl (fun j ↦ j = i), Fintype.card_subtype_eq]
  rw [Subgroup.index_eq_card,
    Nat.card_congr (quotientDiagonalScalarEquiv (n := n) (R := R) i).toEquiv,
    Nat.card_fun, hi]

/-- For size two over a domain of characteristic different from two, a tuple has
one independent sign per factor beyond the first. -/
theorem index_range_diagonalScalar_fin_two [Finite ι] [NoZeroDivisors R]
    (h : (2 : R) ≠ 0) :
    (diagonalScalar (R := R) ι (Fin 2)).range.index = 2 ^ (Nat.card ι - 1) := by
  rw [index_range_diagonalScalar, Fintype.card_fin, TauCeti.card_rootsOfUnity_two_eq_two_iff.mpr h]

/-- The unit coordinate commutes with arbitrary changes of test ring. -/
@[simp] theorem centerUnit_mapCenter {S : Type*} [CommRing S] (f : R →+* S)
    (z : Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n))) (i : ι) :
    centerUnit i (mapCenter f z) = Units.map f (centerUnit i z) := by
  apply scalar_injective (n := n)
  rw [scalar_centerUnit, mapCenter_apply, ← map_scalar, scalar_centerUnit]

/-- The root-of-unity coordinates of the splitting transform by the induced map on roots. -/
@[simp] theorem centerRatios_mapCenter {S : Type*} [CommRing S] (f : R →+* S)
    (z : Subgroup.center (commonDeterminantSubgroup ι (R := R) (n := n))) (i : ι)
    (j : {j // j ≠ i}) :
    centerRatios i (mapCenter f z) j =
      restrictRootsOfUnity f (Fintype.card n) (centerRatios i z j) := by
  apply Subtype.ext
  apply Units.ext
  simp only [coe_centerRatios_apply, centerUnit_mapCenter, ← map_div,
    restrictRootsOfUnity_coe_apply, Units.coe_map, MonoidHom.coe_ofClass]

/-- After splitting a coefficient algebra, the unit of a central pair in the determinant
pullback becomes the tuple of its images under the splitting maps. -/
@[simp] theorem centerUnit_centerCongr_detScalarMulEquivCommonDeterminant
    [Algebra R A] [Nonempty ι] (e : A ≃ₐ[R] (ι → R))
    (x : ((powMonoidHom (Fintype.card n)).comp (MonoidHom.fst Aˣ Rˣ)).eqLocus
      ((Units.map (algebraMap R A)).comp (MonoidHom.snd _ _))) (i : ι) :
    centerUnit i (Subgroup.centerCongr (detScalarMulEquivCommonDeterminant (n := n) e)
        (powPullbackEquivCenterDetPullback n (Units.map (algebraMap R A : R →* A)) x)) =
      Units.map ((Pi.evalRingHom (fun _ : ι ↦ R) i).comp e.toRingHom) x.val.1 := by
  apply scalar_injective (n := n)
  rw [scalar_centerUnit]
  let z := powPullbackEquivCenterDetPullback n (Units.map (algebraMap R A : R →* A)) x
  calc
    _ = (detScalarMulEquivCommonDeterminant e z.val).val i :=
      congrArg (fun g ↦ g.val i)
        (Subgroup.centerCongr_apply_coe (detScalarMulEquivCommonDeterminant e) z)
    _ = _ := by
      rw [detScalarMulEquivCommonDeterminant_apply]
      simp only [z, powPullbackEquivCenterDetPullback_apply, map_scalar]

end commonDeterminantSubgroup

end Matrix.GeneralLinearGroup
