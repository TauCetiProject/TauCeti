/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.Units
import Mathlib.RingTheory.KrullDimension.Basic
import TauCeti.Algebra.Group.Subgroup.SplitKernel
import TauCeti.Algebra.Polynomial.AlgebraMap

/-!
# The relative determinant and `SK₁` of an ideal

Let `I` be an ideal of a commutative ring `R`, and `U(R, I)` the group of units `u ≡ 1 mod I`. The
class in `K₁(R)` of an element of `GL_∞(R, I)` dies in `K₁(R ⧸ I)`, so its determinant reduces to
`1` modulo `I`. The determinant of `K₁(R)` therefore restricts along `K₁(R, I) → K₁(R)` to the
**relative determinant**

  `det : K₁(R, I) →* U(R, I)`,

which sends the class `[(u)]` of `u ∈ U(R, I)` to `u`. So the relative determinant is split
surjective, and its kernel `SK₁(R, I)` is a direct factor:

  `K₁(R, I) ≃* U(R, I) × SK₁(R, I)`, `x ↦ (det x, x · [(det x)⁻¹])`.

`SK₁(R, I)` is the preimage of `SK₁(R)` under `K₁(R, I) → K₁(R)`. When `I` lies in the Jacobson
radical of `R`, every class of `K₁(R, I)` is the class of a unit
(`TauCeti.idealAlgebraicK1.ofUnits_surjective_of_le_jacobson`), so `SK₁(R, I)` is trivial, the
relative determinant is an isomorphism `K₁(R, I) ≃* U(R, I)`, and `K₁(R, I) → K₁(R)` is injective.

## Main definitions

* `TauCeti.idealAlgebraicK1.det`: the relative determinant `K₁(R, I) →* U(R, I)`.
* `TauCeti.specialIdealAlgebraicK1`: the subgroup `SK₁(R, I)`, the kernel of the relative
  determinant.
* `TauCeti.idealAlgebraicK1.equivUnitsProdSpecial`: the splitting
  `K₁(R, I) ≃* U(R, I) × SK₁(R, I)`.
* `TauCeti.idealAlgebraicK1.detEquiv`: the isomorphism `K₁(R, I) ≃* U(R, I)` given by the relative
  determinant when `SK₁(R, I)` is trivial, for instance when `I` lies in the Jacobson radical.
* `TauCeti.specialIdealAlgebraicK1.map`: the homomorphism `SK₁(R, I) →* SK₁(S, J)` induced by a
  morphism of pairs.

## Main results

* `TauCeti.idealAlgebraicK1.coe_det`: the relative determinant of `x` is the determinant of the
  image of `x` in `K₁(R)`.
* `TauCeti.idealAlgebraicK1.det_ofUnits`: the relative determinant is a retraction of
  `u ↦ [(u)]`.
* `TauCeti.idealAlgebraicK1.det_map`: the relative determinant is natural in morphisms of pairs.
* `TauCeti.comap_toAlgebraicK1_specialAlgebraicK1`: `SK₁(R, I)` is the preimage of `SK₁(R)`.
* `TauCeti.specialIdealAlgebraicK1_eq_bot_iff_toAlgebraicK1_injective`: if `SK₁(R)` is trivial,
  then `SK₁(R, I)` is trivial exactly when `K₁(R, I) → K₁(R)` is injective.
* `StableGeneralLinearGroup.of_mem_relativeElementarySubgroup_iff_of_specialIdealAlgebraicK1_eq_bot`
  (in the namespace `TauCeti`): if `SK₁(R, I)` is trivial, then `E_∞(R, I)` contains the class of
  every matrix of determinant one congruent to the identity modulo `I`.
* `TauCeti.specialIdealAlgebraicK1_eq_bot_iff_ofUnits_surjective`: `SK₁(R, I)` is trivial exactly
  when every class of `K₁(R, I)` is the class of a unit.
* `TauCeti.specialIdealAlgebraicK1_eq_bot_of_le_jacobson`: `SK₁(R, I)` is trivial when `I` lies
  in the Jacobson radical.
* `TauCeti.idealAlgebraicK1.toAlgebraicK1_injective_of_specialIdealAlgebraicK1_eq_bot`,
  `TauCeti.idealAlgebraicK1.toAlgebraicK1_injective_of_le_jacobson`: `K₁(R, I) → K₁(R)` is
  injective when `SK₁(R, I)` is trivial, in particular when `I` lies in the Jacobson radical.
* `TauCeti.AlgebraicK1.ofUnits_det_of_map_mk'_eq_one`: when `I` lies in the Jacobson radical, a
  class of `K₁(R)` which becomes trivial in `K₁(R ⧸ I)` is the class of its determinant.
* `TauCeti.AlgebraicK1.mkOfFintype_eq_ofUnits_of_coe_eq_map_aeval`: if `M` is a polynomial matrix
  with `M(0) = 1` and `N` is a nilpotent element of an algebra, `M(N)` has the class of
  `(det M)(N)`.

## Implementation notes

The splitting `TauCeti.idealAlgebraicK1.equivUnitsProdSpecial` is the splitting
`MonoidHom.mulEquivKerProdOfRightInverse` of the relative determinant along `u ↦ [(u)]`, with its
factors swapped. It, its component lemmas and `TauCeti.idealAlgebraicK1.detEquiv` follow the
absolute `TauCeti.AlgebraicK1.equivUnitsProdSpecial` and `TauCeti.AlgebraicK1.detEquiv` of
`TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/DeterminantK1.lean`, from `K₁(R)` to `K₁(R, I)`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, §2 (the relative group `SK₁(R, I)` and Lemma 2.4).
-/

public section

noncomputable section

open TwoSidedIdeal

namespace TauCeti

open StableGeneralLinearGroup

variable {R S : Type*} [CommRing R] [CommRing S]

/-! ### The relative determinant -/

namespace idealAlgebraicK1

variable (I : TwoSidedIdeal R)

/-- The determinant of the image in `K₁(R)` of a class of `K₁(R, I)` is congruent to one modulo
`I`. -/
private theorem det_toAlgebraicK1_mem_principalUnitGroup (x : idealAlgebraicK1 I) :
    AlgebraicK1.det R (toAlgebraicK1 I x) ∈ I.asIdeal.principalUnitGroup := by
  -- The class dies in `K₁(R ⧸ I)`, so its determinant reduces to `1` modulo `I`.
  have h := congrArg Units.val (AlgebraicK1.det_map I.ringCon.mk' (toAlgebraicK1 I x))
  rw [(mulExact_toAlgebraicK1_map_mk' (I := I)).apply_apply_eq_one] at h
  rw [Ideal.mem_principalUnitGroup, mem_asIdeal, ← rel_iff, ← RingCon.eq]
  simpa using h.symm

/-- The **relative determinant** `K₁(R, I) →* U(R, I)` of an ideal `I` of a commutative ring `R`:
the determinant of the image in `K₁(R)`, a unit congruent to one modulo `I`. -/
def det : idealAlgebraicK1 I →* I.asIdeal.principalUnitGroup :=
  ((AlgebraicK1.det R).comp (toAlgebraicK1 I)).codRestrict _
    (det_toAlgebraicK1_mem_principalUnitGroup I)

variable {I}

/-- The relative determinant of `x` is the determinant of the image of `x` in `K₁(R)`. -/
theorem coe_det (x : idealAlgebraicK1 I) :
    (det I x : Rˣ) = AlgebraicK1.det R (toAlgebraicK1 I x) :=
  (rfl)

/-- The relative determinant of the class of an invertible matrix congruent to the identity is its
determinant. -/
@[simp]
theorem coe_det_mk_of {n : ℕ} {u : GL (Fin n) R} (hu : of R n u ∈ congruenceSubgroup I) :
    (det I (mk I ⟨of R n u, hu⟩) : Rˣ) = Matrix.GeneralLinearGroup.det u := by
  rw [coe_det, toAlgebraicK1_mk_of, AlgebraicK1.det_mk]

/-- The relative determinant of the class `[(u)]` of `u ∈ U(R, I)` is `u`. -/
@[simp]
theorem det_ofUnits (u : I.asIdeal.principalUnitGroup) : det I (ofUnits I u) = u :=
  Subtype.ext (by rw [coe_det, toAlgebraicK1_ofUnits, AlgebraicK1.det_ofUnits])

/-- The relative determinant is a retraction of `u ↦ [(u)]`. -/
theorem det_comp_ofUnits : (det I).comp (ofUnits I) = MonoidHom.id _ :=
  MonoidHom.ext det_ofUnits

/-- The relative determinant `K₁(R, I) →* U(R, I)` is surjective. -/
theorem det_surjective : Function.Surjective (det I) :=
  fun u ↦ ⟨ofUnits I u, det_ofUnits u⟩

/-- Over a commutative ring, distinct units congruent to one have distinct classes in
`K₁(R, I)`. -/
theorem ofUnits_injective : Function.Injective (ofUnits I) :=
  Function.LeftInverse.injective det_ofUnits

/-- The relative determinant is natural in morphisms of pairs `(R, I) → (S, J)`. -/
@[simp]
theorem det_map {J : TwoSidedIdeal S} (f : R →+* S) (h : I ≤ J.comap f)
    (x : idealAlgebraicK1 I) :
    det J (map f h x) = Ideal.principalUnitGroupMap f
      (fun a ha ↦ by simpa using (mem_comap f).1 (h (mem_asIdeal.1 ha))) (det I x) :=
  Subtype.ext (by simp [coe_det])

end idealAlgebraicK1

/-! ### `SK₁` of an ideal and the splitting -/

open idealAlgebraicK1

variable (I : TwoSidedIdeal R)

/-- `SK₁(R, I)`, the kernel of the relative determinant `K₁(R, I) →* U(R, I)` of an ideal `I` of a
commutative ring `R`. -/
def specialIdealAlgebraicK1 : Subgroup (idealAlgebraicK1 I) :=
  (det I).ker

variable {I}

/-- A class lies in `SK₁(R, I)` exactly when its relative determinant is one. -/
@[simp]
theorem mem_specialIdealAlgebraicK1_iff {x : idealAlgebraicK1 I} :
    x ∈ specialIdealAlgebraicK1 I ↔ det I x = 1 :=
  MonoidHom.mem_ker

variable (I) in
/-- `SK₁(R, I)` is the preimage of `SK₁(R)` under the forgetful map `K₁(R, I) → K₁(R)`. -/
theorem comap_toAlgebraicK1_specialAlgebraicK1 :
    (specialAlgebraicK1 R).comap (toAlgebraicK1 I) = specialIdealAlgebraicK1 I := by
  ext x
  rw [Subgroup.mem_comap, mem_specialAlgebraicK1_iff, mem_specialIdealAlgebraicK1_iff,
    ← coe_det, OneMemClass.coe_eq_one]

namespace idealAlgebraicK1

variable (I) in
/-- The kernel of the relative determinant is `SK₁(R, I)`. -/
theorem ker_det : (det I).ker = specialIdealAlgebraicK1 I :=
  (rfl)

variable (I) in
/-- The **determinant splitting** `K₁(R, I) ≃* U(R, I) × SK₁(R, I)` of an ideal `I` of a
commutative ring: a class `x` goes to its relative determinant and to `x · [(det x)⁻¹]`. -/
def equivUnitsProdSpecial :
    idealAlgebraicK1 I ≃* I.asIdeal.principalUnitGroup × specialIdealAlgebraicK1 I :=
  -- Split along the section `u ↦ [(u)]` of the relative determinant, whose kernel is `SK₁(R, I)`.
  ((det I).mulEquivKerProdOfRightInverse (ofUnits I) det_ofUnits fun _ _ ↦ Commute.all _ _).trans <|
    MulEquiv.prodComm.trans <| .prodCongr (.refl _) (.subgroupCongr (ker_det I))

/-- The first component of the determinant splitting is the relative determinant. -/
@[simp]
theorem equivUnitsProdSpecial_apply_fst (x : idealAlgebraicK1 I) :
    (equivUnitsProdSpecial I x).1 = det I x := by
  simp [equivUnitsProdSpecial, MulEquiv.prodCongr]

/-- The second component of the determinant splitting of `x` is `x · [(det x)⁻¹]`. -/
@[simp]
theorem coe_equivUnitsProdSpecial_apply_snd (x : idealAlgebraicK1 I) :
    ((equivUnitsProdSpecial I x).2 : idealAlgebraicK1 I) = x * ofUnits I (det I x)⁻¹ := by
  simp [equivUnitsProdSpecial, MulEquiv.prodCongr]

/-- The inverse of the determinant splitting multiplies the class of a unit with a class in
`SK₁(R, I)`. -/
@[simp]
theorem equivUnitsProdSpecial_symm_apply
    (p : I.asIdeal.principalUnitGroup × specialIdealAlgebraicK1 I) :
    (equivUnitsProdSpecial I).symm p = ofUnits I p.1 * p.2 := by
  rw [mul_comm]
  simp [equivUnitsProdSpecial, MulEquiv.prodCongr]

/-- The relative determinant is injective when `SK₁(R, I)` is trivial. -/
theorem det_injective_of_specialIdealAlgebraicK1_eq_bot (h : specialIdealAlgebraicK1 I = ⊥) :
    Function.Injective (det I) :=
  (MonoidHom.ker_eq_bot_iff _).1 h

/-- When `SK₁(R, I)` is trivial, the relative determinant is an isomorphism
`K₁(R, I) ≃* U(R, I)`. -/
def detEquiv (h : specialIdealAlgebraicK1 I = ⊥) :
    idealAlgebraicK1 I ≃* I.asIdeal.principalUnitGroup :=
  MulEquiv.ofBijective (det I) ⟨det_injective_of_specialIdealAlgebraicK1_eq_bot h, det_surjective⟩

/-- The isomorphism `K₁(R, I) ≃* U(R, I)` is the relative determinant. -/
@[simp]
theorem detEquiv_apply (h : specialIdealAlgebraicK1 I = ⊥) (x : idealAlgebraicK1 I) :
    detEquiv h x = det I x :=
  (rfl)

/-- The inverse of the isomorphism `K₁(R, I) ≃* U(R, I)` sends `u` to the class `[(u)]`. -/
@[simp]
theorem detEquiv_symm_apply (h : specialIdealAlgebraicK1 I = ⊥)
    (u : I.asIdeal.principalUnitGroup) : (detEquiv h).symm u = ofUnits I u :=
  (detEquiv h).symm_apply_eq.2 (det_ofUnits u).symm

/-- When `SK₁(R, I)` is trivial, the forgetful map `K₁(R, I) → K₁(R)` is injective. -/
theorem toAlgebraicK1_injective_of_specialIdealAlgebraicK1_eq_bot
    (h : specialIdealAlgebraicK1 I = ⊥) : Function.Injective (toAlgebraicK1 I) := by
  refine (injective_iff_map_eq_one _).2 fun x hx ↦
    det_injective_of_specialIdealAlgebraicK1_eq_bot h (Subtype.ext ?_)
  rw [coe_det, hx, map_one, map_one, OneMemClass.coe_one]

end idealAlgebraicK1

/-- When `SK₁(R)` is trivial, `SK₁(R, I)` is trivial exactly when `K₁(R, I) → K₁(R)` is
injective. -/
theorem specialIdealAlgebraicK1_eq_bot_iff_toAlgebraicK1_injective
    (h : specialAlgebraicK1 R = ⊥) :
    specialIdealAlgebraicK1 I = ⊥ ↔ Function.Injective (toAlgebraicK1 I) := by
  rw [← comap_toAlgebraicK1_specialAlgebraicK1, h, MonoidHom.comap_bot, MonoidHom.ker_eq_bot_iff]

namespace StableGeneralLinearGroup

/-- When `SK₁(R, I)` is trivial, an invertible matrix has stable class in the relative elementary
subgroup `E_∞(R, I)` exactly when it is congruent to the identity modulo `I` and has determinant
one. -/
theorem of_mem_relativeElementarySubgroup_iff_of_specialIdealAlgebraicK1_eq_bot
    (h : specialIdealAlgebraicK1 I = ⊥) {n : ℕ} {u : GL (Fin n) R} :
    of R n u ∈ relativeElementarySubgroup I ↔
      (∀ i j, (u : Matrix (Fin n) (Fin n) R) i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I) ∧
        Matrix.GeneralLinearGroup.det u = 1 := by
  rw [← of_mem_congruenceSubgroup_iff]
  refine ⟨fun hu ↦ ?_, fun ⟨hu, hdet⟩ ↦ ?_⟩
  · have hu' := relativeElementarySubgroup_le_congruenceSubgroup hu
    have := (mk_eq_one_iff (g := ⟨_, hu'⟩)).2 hu
    exact ⟨hu', by rw [← coe_det_mk_of hu', this, map_one, OneMemClass.coe_one]⟩
  · refine (mk_eq_one_iff (g := ⟨_, hu⟩)).1 ?_
    refine det_injective_of_specialIdealAlgebraicK1_eq_bot h (Subtype.ext ?_)
    rw [coe_det_mk_of, hdet, map_one, OneMemClass.coe_one]

end StableGeneralLinearGroup

/-- `SK₁(R, I)` is trivial exactly when every class of `K₁(R, I)` is the class `[(u)]` of a unit
`u ≡ 1 mod I`. -/
theorem specialIdealAlgebraicK1_eq_bot_iff_ofUnits_surjective :
    specialIdealAlgebraicK1 I = ⊥ ↔ Function.Surjective (ofUnits I) := by
  refine ⟨fun h x ↦ ⟨det I x, det_injective_of_specialIdealAlgebraicK1_eq_bot h (det_ofUnits _)⟩,
    fun h ↦ (Subgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_⟩
  obtain ⟨u, rfl⟩ := h x
  rw [mem_specialIdealAlgebraicK1_iff, det_ofUnits] at hx
  rw [hx, map_one]

/-! ### Functoriality of `SK₁` -/

namespace specialIdealAlgebraicK1

variable {T : Type*} [CommRing T] {J : TwoSidedIdeal S} {K : TwoSidedIdeal T}

/-- The homomorphism `SK₁(R, I) →* SK₁(S, J)` induced by a ring homomorphism `f` carrying `I` into
`J`, the restriction of `TauCeti.idealAlgebraicK1.map`. -/
def map (f : R →+* S) (h : I ≤ J.comap f) :
    specialIdealAlgebraicK1 I →* specialIdealAlgebraicK1 J :=
  ((idealAlgebraicK1.map f h).comp (Subgroup.subtype _)).codRestrict _ fun x ↦ by
    simp [mem_specialIdealAlgebraicK1_iff.1 x.property]

/-- The class underlying the image of `x ∈ SK₁(R, I)` is the image of `x` in `K₁(S, J)`. -/
@[simp]
theorem coe_map (f : R →+* S) (h : I ≤ J.comap f) (x : specialIdealAlgebraicK1 I) :
    (map f h x : idealAlgebraicK1 J) = idealAlgebraicK1.map f h x :=
  (rfl)

/-- The identity ring homomorphism induces the identity of `SK₁(R, I)`. -/
@[simp]
theorem map_id : map (RingHom.id R) (fun _ hx ↦ (mem_comap _).2 hx) =
    MonoidHom.id (specialIdealAlgebraicK1 I) :=
  MonoidHom.ext fun x ↦ Subtype.ext (by simp)

/-- The induced maps on `SK₁` compose according to the ring homomorphisms. -/
theorem map_comp (f : R →+* S) (g : S →+* T) (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) :
    map (g.comp f) (fun _ hx ↦ (mem_comap _).2 ((mem_comap g).1 (hg ((mem_comap f).1 (hf hx))))) =
      (map g hg).comp (map f hf) :=
  MonoidHom.ext fun x ↦ Subtype.ext (by simp [idealAlgebraicK1.map_comp f g hf hg])

end specialIdealAlgebraicK1

/-! ### Ideals in the Jacobson radical -/

/-- **`SK₁(R, I)` vanishes for an ideal `I` in the Jacobson radical** of a commutative ring `R`. -/
theorem specialIdealAlgebraicK1_eq_bot_of_le_jacobson (hI : I.asIdeal ≤ Ring.jacobson R) :
    specialIdealAlgebraicK1 I = ⊥ :=
  specialIdealAlgebraicK1_eq_bot_iff_ofUnits_surjective.2 (ofUnits_surjective_of_le_jacobson hI)

/-- For an ideal `I` in the Jacobson radical of a commutative ring `R`, the forgetful map
`K₁(R, I) → K₁(R)` is injective. -/
theorem idealAlgebraicK1.toAlgebraicK1_injective_of_le_jacobson
    (hI : I.asIdeal ≤ Ring.jacobson R) : Function.Injective (toAlgebraicK1 I) :=
  toAlgebraicK1_injective_of_specialIdealAlgebraicK1_eq_bot
    (specialIdealAlgebraicK1_eq_bot_of_le_jacobson hI)

/-- For an ideal `I` in the Jacobson radical of a commutative ring `R`, a class of `K₁(R)` which
becomes trivial in `K₁(R ⧸ I)` is the class of its determinant. -/
theorem AlgebraicK1.ofUnits_det_of_map_mk'_eq_one (hI : I.asIdeal ≤ Ring.jacobson R)
    {x : AlgebraicK1 R} (hx : AlgebraicK1.map I.ringCon.mk' x = 1) :
    AlgebraicK1.ofUnits R (AlgebraicK1.det R x) = x := by
  obtain ⟨y, rfl⟩ := (mulExact_toAlgebraicK1_map_mk' (I := I) x).1 hx
  obtain ⟨u, rfl⟩ := ofUnits_surjective_of_le_jacobson hI y
  rw [toAlgebraicK1_ofUnits, AlgebraicK1.det_ofUnits]

open Polynomial Matrix in
/-- **Polynomial matrices at a nilpotent element**. Let `N` be a nilpotent element of a possibly
noncommutative `R`-algebra `S`, and `M` a square matrix over `R[X]` which is the identity at
`X = 0`. Then the invertible matrix `M(N)` over `S` has the same class in `K₁(S)` as the unit
`(det M)(N)` of `S`. -/
theorem AlgebraicK1.mkOfFintype_eq_ofUnits_of_coe_eq_map_aeval {κ S : Type*} [Fintype κ]
    [DecidableEq κ] [Ring S] [Algebra R S] {N : S} (hN : IsNilpotent N) {M : Matrix κ κ R[X]}
    (hM : M.map constantCoeff = 1) {u : GL κ S} {v : Sˣ}
    (hu : (u : Matrix κ κ S) = M.map (aeval N)) (hv : (v : S) = aeval N M.det) :
    mkOfFintype S κ u = ofUnits S v := by
  -- Work over the commutative ring `T = R[X] ⧸ ker (X ↦ N)`, which embeds in `S`. There `X` is
  -- nilpotent, and `M ≡ 1` modulo `X`.
  let φ : R[X] →+* S := (aeval N : R[X] →ₐ[R] S)
  let T := R[X] ⧸ RingHom.ker φ
  let q : R[X] →+* T := Ideal.Quotient.mk _
  let ψ : T →+* S := RingHom.kerLift φ
  have hψ (p : R[X]) : ψ (q p) = aeval N p := RingHom.kerLift_mk φ p
  have hX : IsNilpotent (q X) := by
    refine (IsNilpotent.map_iff (RingHom.kerLift_injective φ)).1 ?_
    rw [show RingHom.kerLift φ (q X) = N by simpa using hψ X]
    exact hN
  have hdet : M.det.coeff 0 = 1 := by
    rw [← constantCoeff_apply, RingHom.map_det, RingHom.mapMatrix_apply, hM, Matrix.det_one]
  have hq (p : R[X]) : aeval (q X) p = q p := by
    simp only [q, ← Ideal.Quotient.mkₐ_eq_mk R, aeval_algHom_apply, aeval_X_left_apply]
  have hunit : IsUnit (q M.det) :=
    hq M.det ▸ isUnit_aeval_of_isNilpotent hX (hdet ▸ isUnit_one)
  let I : TwoSidedIdeal T := (Ideal.span {q X}).toTwoSided
  have hI : I.asIdeal ≤ Ring.jacobson T := by
    rw [Ideal.asIdeal_toTwoSided, Ideal.span_singleton_le_iff_mem]
    exact nilradical_le_jacobson T (mem_nilradical.2 hX)
  let m : GL κ T := GeneralLinearGroup.mk'' (M.map q) (by
    rwa [← RingHom.mapMatrix_apply, ← RingHom.map_det])
  have hm : map I.ringCon.mk' (mkOfFintype T κ m) = 1 := by
    have hXI : I.ringCon.mk' (q X) = 0 := by
      rw [← TwoSidedIdeal.mem_ker, TwoSidedIdeal.ker_ringCon_mk']
      exact Ideal.mem_toTwoSided.2 (Ideal.mem_span_singleton_self _)
    rw [map_mkOfFintype]
    convert map_one (mkOfFintype I.ringCon.Quotient κ)
    ext i j
    have hij : (M i j).coeff 0 = (1 : Matrix κ κ R) i j := by
      rw [← hM, Matrix.map_apply, constantCoeff_apply]
    have h : I.ringCon.mk' (q (M i j)) = (1 : Matrix κ κ I.ringCon.Quotient) i j := by
      conv_lhs => rw [← X_mul_divX_add (M i j), hij]
      rw [map_add, map_add, map_mul, map_mul, hXI, zero_mul, zero_add]
      obtain rfl | hne := eq_or_ne i j <;> simp [*]
    exact h
  have key := congrArg (map ψ) (ofUnits_det_of_map_mk'_eq_one hI hm)
  rw [det_mkOfFintype, map_ofUnits, map_mkOfFintype] at key
  convert key.symm using 2
  · ext i j
    simp [hu, m, hψ]
  · ext
    simp [hv, m, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hψ]

end TauCeti
