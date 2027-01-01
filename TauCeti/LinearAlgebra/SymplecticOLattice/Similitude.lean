/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.LinearAlgebra.End.ScalarExtension.Automorphism
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.LinearAlgebra.SymplecticOLattice.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.LinearAlgebra.BilinearForm.Similitude.BaseChange

/-!
# Order-linear symplectic similitudes

Let `L` be a symplectic `O`-lattice and `R` a commutative ring. The group
`SymplecticOLattice.similitudePoints L R` consists of the pairs `(g, r)` of an `R`-linear
automorphism `g` of `R ⊗ L` commuting with `O` and a unit `r` of `R` with
`⟨g x, g y⟩ = r ⟨x, y⟩`. This is the group of `R`-points of the similitude group of a PEL datum;
the complex structure of the datum does not enter. No flatness is needed for the definition, and
the group is functorial in `R` (`SymplecticOLattice.similitudeMap`).

The multiplier `r` is part of the data. It is determined by `g` when some value of the pairing is
a nonzerodivisor on `R` (`SymplecticOLattice.similitudeMultiplier_unique_of_isSMulRegular`), in
particular when `L ≠ 0` and `R` is flat over `ℤ`
(`SymplecticOLattice.similitudeMultiplier_unique`), but not in general: the zero lattice has
similitude group `Rˣ` (`SymplecticOLattice.similitudePointsEquivUnits`), and a nonzero form may
vanish modulo a prime.

## Main declarations

* `SymplecticOLattice.similitudePoints`, with membership criterion `mem_similitudePoints_iff`;
  for `O = ℤ` only the multiplier equation remains (`mem_similitudePoints_int_iff`).
* `SymplecticOLattice.similitudeMultiplier`: the character `(g, r) ↦ r`.
* `SymplecticOLattice.scalarSimilitude`: the scalar similitudes `r`, with multiplier `r²`.
* `SymplecticOLattice.isometryPoints`: the `O`-linear isometries of `R ⊗ L`, identified with the
  kernel of the multiplier by `isometryPointsEquivKer`.
* `SymplecticOLattice.similitudeMap` and `SymplecticOLattice.isometryMap`: change of rings, by
  linear extension of the automorphism (`Module.End.mapValueAut`), functorial in the ring;
  `eq_similitudeMap_iff` characterizes the extended similitude.
* `SymplecticOLattice.mem_range_similitudeMap_iff` and
  `SymplecticOLattice.mem_range_isometryMap_iff`: for an injective `R → S`, the similitudes and
  isometries of `S ⊗ L` which are extended from `R` are those preserving the image of `R ⊗ L`, with
  multiplier in `Rˣ`.
* `SymplecticOLattice.similitudeMultiplier_unique_of_isSMulRegular` and
  `SymplecticOLattice.similitudeMultiplier_unique`: uniqueness of the multiplier.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Definition 1.2.1.5.
* K.-W. Lan, *Errata to the thesis version of* Arithmetic compactifications of PEL-type Shimura
  varieties, https://www.kwlan.org/articles/cpt-PEL-type-thesis-errata.pdf, p. 4, correcting
  Definition 1.2.1.5: uniqueness of the multiplier needs a hypothesis such as flatness.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.SymplecticOLattice

variable {O V : Type*} [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V] [Module O V]
  (L : SymplecticOLattice O V)

section Group

variable (R : Type*) [CommRing R]

/-- The `R`-linear automorphisms of `R ⊗ L` commuting with the action of `O`. -/
private def equivariantAut : Subgroup (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) :=
  (Submonoid.centralizer (Set.range (baseChangeToModuleEnd ℤ R O L.lattice))).units.comap
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R (R ⊗[ℤ] L.lattice)).symm.toMonoidHom

variable {R} in
private theorem mem_equivariantAut_iff {g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice} :
    g ∈ L.equivariantAut R ↔ ∀ (a : O) (x : R ⊗[ℤ] L.lattice),
      g (baseChangeToModuleEnd ℤ R O L.lattice a x) =
        baseChangeToModuleEnd ℤ R O L.lattice a (g x) := by
  rw [equivariantAut, Subgroup.mem_comap, Submonoid.mem_units_centralizer_iff,
    Submonoid.mem_centralizer_iff, Set.forall_mem_range]
  exact forall_congr' fun a ↦ ⟨fun h x ↦ (LinearMap.congr_fun h x).symm,
    fun h ↦ LinearMap.ext fun x ↦ (h x).symm⟩

/-- **The similitude group of a symplectic `O`-lattice over `R`**: the pairs `(g, r)` of an
`O ⊗ R`-linear automorphism `g` of `R ⊗ L` and a unit `r` of `R` such that
`⟨g x, g y⟩ = r ⟨x, y⟩`. -/
def similitudePoints : Subgroup ((R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ) :=
  (L.baseChange R).similitudeGroup R ⊓ (L.equivariantAut R).comap (MonoidHom.fst _ _)

/-- **The `O`-linear isometry group of a symplectic `O`-lattice over `R`.** -/
def isometryPoints : Subgroup (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) :=
  (L.baseChange R).isometryGroup ⊓ L.equivariantAut R

variable {R}

/-- Membership in the similitude group: linearity over the order and the multiplier equation. -/
theorem mem_similitudePoints_iff {p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ} :
    p ∈ L.similitudePoints R ↔
      (∀ (a : O) (x : R ⊗[ℤ] L.lattice),
        p.1 (baseChangeToModuleEnd ℤ R O L.lattice a x) =
          baseChangeToModuleEnd ℤ R O L.lattice a (p.1 x)) ∧
      ∀ x y, L.baseChange R (p.1 x) (p.1 y) = p.2 * L.baseChange R x y := by
  rw [similitudePoints, Subgroup.mem_inf, and_comm, Subgroup.mem_comap, MonoidHom.coe_fst,
    mem_equivariantAut_iff, LinearMap.mem_similitudeGroup_iff]
  simp only [Units.smul_def, smul_eq_mul]

/-- Membership in the isometry group. -/
theorem mem_isometryPoints_iff {g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice} :
    g ∈ L.isometryPoints R ↔
      (∀ (a : O) (x : R ⊗[ℤ] L.lattice),
        g (baseChangeToModuleEnd ℤ R O L.lattice a x) =
          baseChangeToModuleEnd ℤ R O L.lattice a (g x)) ∧
      ∀ x y, L.baseChange R (g x) (g y) = L.baseChange R x y := by
  rw [isometryPoints, Subgroup.mem_inf, and_comm, mem_equivariantAut_iff,
    LinearMap.mem_isometryGroup_iff]

/-- An isometry is a similitude with multiplier `1`, and conversely. -/
@[simp]
theorem mk_one_mem_similitudePoints_iff {g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice} :
    (g, (1 : Rˣ)) ∈ L.similitudePoints R ↔ g ∈ L.isometryPoints R := by
  simp [mem_similitudePoints_iff, mem_isometryPoints_iff]

/-- Similitudes for the order are similitudes of the underlying alternating form: this is the
embedding into the symplectic similitude group which forgets the order. -/
theorem similitudePoints_le_similitudeGroup :
    L.similitudePoints R ≤ (L.baseChange R).similitudeGroup R :=
  inf_le_left

variable (R) in
/-- **The multiplier** `(g, r) ↦ r` of a similitude. -/
def similitudeMultiplier : L.similitudePoints R →* Rˣ :=
  (MonoidHom.snd _ _).comp (L.similitudePoints R).subtype

@[simp]
theorem similitudeMultiplier_apply (p : L.similitudePoints R) :
    L.similitudeMultiplier R p = (p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).2 :=
  (rfl)

/-- A similitude lies in the kernel of the multiplier exactly when its multiplier is `1`. -/
theorem mem_ker_similitudeMultiplier_iff (p : L.similitudePoints R) :
    p ∈ (L.similitudeMultiplier R).ker ↔
      (p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).2 = 1 := by
  rw [MonoidHom.mem_ker, similitudeMultiplier_apply]

variable (R) in
/-- **The kernel of the multiplier is the isometry group**, through `g ↦ (g, 1)`. -/
def isometryPointsEquivKer : L.isometryPoints R ≃* (L.similitudeMultiplier R).ker :=
  (Subgroup.kerSndEquiv L.similitudeMultiplier_apply fun _ ↦ L.mk_one_mem_similitudePoints_iff).symm

@[simp]
theorem coe_isometryPointsEquivKer (g : L.isometryPoints R) :
    ((L.isometryPointsEquivKer R g : L.similitudePoints R) :
      (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ) = (g.val, 1) := by
  rw [isometryPointsEquivKer, Subgroup.coe_kerSndEquiv_symm_apply]

@[simp]
theorem coe_isometryPointsEquivKer_symm (p : (L.similitudeMultiplier R).ker) :
    ((L.isometryPointsEquivKer R).symm p : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) =
      ((p : L.similitudePoints R) : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).1 := by
  rw [isometryPointsEquivKer, MulEquiv.symm_symm, Subgroup.coe_kerSndEquiv_apply]

end Group

/-! ### Lattices over `ℤ` -/

section Int

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : SymplecticOLattice ℤ V)
  {R : Type*} [CommRing R]

/-- For `O = ℤ`, linearity over the order is automatic. -/
theorem mem_similitudePoints_int_iff {p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ} :
    p ∈ L.similitudePoints R ↔
      ∀ x y, L.baseChange R (p.1 x) (p.1 y) = p.2 * L.baseChange R x y := by
  refine L.mem_similitudePoints_iff.trans (and_iff_right fun a x ↦ ?_)
  rw [← Int.cast_id (n := a), map_intCast, intCast_apply_eq_smul, intCast_apply_eq_smul,
    map_zsmul]

/-- For `O = ℤ`, the isometry group is that of the alternating form. -/
theorem mem_isometryPoints_int_iff {g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice} :
    g ∈ L.isometryPoints R ↔ ∀ x y, L.baseChange R (g x) (g y) = L.baseChange R x y := by
  simp [← mk_one_mem_similitudePoints_iff, mem_similitudePoints_int_iff]

end Int

/-! ### Uniqueness of the multiplier -/

section Unique

variable {R : Type*} [CommRing R]

/-- **The multiplier is determined by the automorphism** when some value of the integral pairing is
a nonzerodivisor on the coefficient ring. -/
theorem similitudeMultiplier_unique_of_isSMulRegular {x y : L.lattice}
    (hxy : IsSMulRegular R (L.integralPairing x y))
    {g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice} {r r' : Rˣ}
    (h : (g, r) ∈ L.similitudePoints R) (h' : (g, r') ∈ L.similitudePoints R) : r = r' := by
  have e := ((L.mem_similitudePoints_iff.mp h).2 (1 ⊗ₜ x) (1 ⊗ₜ y)).symm.trans
    ((L.mem_similitudePoints_iff.mp h').2 (1 ⊗ₜ x) (1 ⊗ₜ y))
  simp only [baseChange_tmul, mul_one, mul_smul_comm] at e
  exact Units.ext (hxy e)

/-- **The multiplier is determined by the automorphism** when the lattice is nonzero and the
coefficient ring is flat over `ℤ`. The flatness hypothesis is that of Lan's errata to
Definition 1.2.1.5; without it the statement fails (`exists_ne_mem_similitudePoints_plane_five`). -/
theorem similitudeMultiplier_unique [Nontrivial V] [Module.Flat ℤ R]
    {g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice} {r r' : Rˣ}
    (h : (g, r) ∈ L.similitudePoints R) (h' : (g, r') ∈ L.similitudePoints R) : r = r' := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, L.integralPairing x y ≠ 0 := by
    by_contra! hzero
    exact L.integralPairing_ne_zero (LinearMap.ext₂ fun x y ↦ hzero x y)
  exact L.similitudeMultiplier_unique_of_isSMulRegular (smul_right_injective R hxy) h h'

/-- Under the hypotheses of `similitudeMultiplier_unique`, a similitude is determined by its
automorphism. -/
theorem similitudePoints_fst_injective [Nontrivial V] [Module.Flat ℤ R] :
    Function.Injective fun p : L.similitudePoints R ↦
      (p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).1 := by
  rintro ⟨⟨g, r⟩, hp⟩ ⟨⟨g', r'⟩, hq⟩ (rfl : g = g')
  obtain rfl := L.similitudeMultiplier_unique hp hq
  rfl

end Unique

/-! ### Change of rings -/

section Map

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- The linear extension of a similitude along a ring homomorphism, with the image of its
multiplier, is a similitude. -/
private theorem mapValueAut_mem (φ : R →+* S) (p : L.similitudePoints R) :
    ((Module.End.mapValueAut φ.toIntAlgHom).prodMap (Units.map (φ : R →* S))) p ∈
      L.similitudePoints S := by
  have hO := (L.mem_similitudePoints_iff.mp p.property).1
  simp only [baseChangeToModuleEnd_apply] at hO
  rw [MonoidHom.coe_prodMap, Prod.map_apply']
  refine Subgroup.mem_inf.mpr ⟨?_, L.mem_equivariantAut_iff.mpr fun a ↦ ?_⟩
  · have h := L.similitudePoints_le_similitudeGroup p.property
    rw [baseChange_def] at h ⊢
    exact LinearMap.BilinForm.mapValueAut_mem_similitudeGroup_baseChange _ φ.toIntAlgHom h
  · have hcomm := LinearMap.baseChange_comp_mapValue φ.toIntAlgHom
      (DistribSMul.toLinearMap ℤ L.lattice a) (DistribSMul.toLinearMap ℤ L.lattice a)
      p.val.1.toLinearMap p.val.1.toLinearMap
      (LinearMap.ext fun x ↦ (hO a x).symm)
    rw [← Module.End.coe_mapValueAut] at hcomm
    rw [baseChangeToModuleEnd_apply]
    exact fun x ↦ (LinearMap.congr_fun hcomm x).symm

/-- **Change of rings on similitudes.** A ring homomorphism `R → S` sends `(g, r)` to the
`S`-linear extension of `g` and the image of `r`. -/
def similitudeMap (φ : R →+* S) : L.similitudePoints R →* L.similitudePoints S :=
  (((Module.End.mapValueAut φ.toIntAlgHom).prodMap (Units.map (φ : R →* S))).comp
    (L.similitudePoints R).subtype).codRestrict _ (L.mapValueAut_mem φ)

@[simp]
theorem coe_similitudeMap (φ : R →+* S) (p : L.similitudePoints R) :
    (L.similitudeMap φ p : (S ⊗[ℤ] L.lattice ≃ₗ[S] S ⊗[ℤ] L.lattice) × Sˣ) =
      (Module.End.mapValueAut φ.toIntAlgHom
          (p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).1,
        Units.map (φ : R →* S) (p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).2) :=
  (rfl)

/-- The extended similitude agrees with the original one on the image of `R ⊗ L`. -/
theorem similitudeMap_apply_rTensor (φ : R →+* S) (p : L.similitudePoints R)
    (x : R ⊗[ℤ] L.lattice) :
    (L.similitudeMap φ p : (S ⊗[ℤ] L.lattice ≃ₗ[S] S ⊗[ℤ] L.lattice) × Sˣ).1
        (φ.toIntAlgHom.toLinearMap.rTensor L.lattice x) =
      φ.toIntAlgHom.toLinearMap.rTensor L.lattice
        ((p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).1 x) := by
  simp

/-- Change of rings commutes with the multiplier. -/
-- Not `@[simp]`: `similitudeMultiplier_apply` rewrites the left-hand side first, and `simp` then
-- proves the statement with `coe_similitudeMap`.
theorem similitudeMultiplier_similitudeMap (φ : R →+* S) (p : L.similitudePoints R) :
    L.similitudeMultiplier S (L.similitudeMap φ p) =
      Units.map (φ : R →* S) (L.similitudeMultiplier R p) := by
  simp

/-- **The extended similitude is characterized by its values on the image of `R ⊗ L` and its
multiplier.** -/
theorem eq_similitudeMap_iff (φ : R →+* S) (p : L.similitudePoints R)
    (q : L.similitudePoints S) :
    q = L.similitudeMap φ p ↔
      (∀ x, (q : (S ⊗[ℤ] L.lattice ≃ₗ[S] S ⊗[ℤ] L.lattice) × Sˣ).1
          (φ.toIntAlgHom.toLinearMap.rTensor L.lattice x) =
        φ.toIntAlgHom.toLinearMap.rTensor L.lattice
          ((p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).1 x)) ∧
      L.similitudeMultiplier S q = Units.map (φ : R →* S) (L.similitudeMultiplier R p) := by
  rw [Subtype.ext_iff, Prod.ext_iff, coe_similitudeMap, Module.End.eq_mapValueAut_iff,
    similitudeMultiplier_apply, similitudeMultiplier_apply]

@[simp]
theorem similitudeMap_id : L.similitudeMap (RingHom.id R) = MonoidHom.id _ := by
  refine MonoidHom.ext fun p ↦ Subtype.ext (Prod.ext ?_ (Units.ext ?_))
  · rw [coe_similitudeMap, RingHom.toIntAlgHom_id, Module.End.mapValueAut_id, MonoidHom.id_apply,
      MonoidHom.id_apply]
  · simp

theorem similitudeMap_comp (ψ : S →+* T) (φ : R →+* S) :
    L.similitudeMap (ψ.comp φ) = (L.similitudeMap ψ).comp (L.similitudeMap φ) := by
  refine MonoidHom.ext fun p ↦ Subtype.ext (Prod.ext ?_ (Units.ext ?_))
  · rw [MonoidHom.comp_apply, coe_similitudeMap, coe_similitudeMap, coe_similitudeMap,
      RingHom.toIntAlgHom_comp, Module.End.mapValueAut_comp, MonoidHom.comp_apply]
  · simp

/-- **Change of rings on isometries**: a ring homomorphism `R → S` sends an isometry to its
`S`-linear extension. -/
def isometryMap (φ : R →+* S) : L.isometryPoints R →* L.isometryPoints S :=
  ((Module.End.mapValueAut φ.toIntAlgHom).comp (L.isometryPoints R).subtype).codRestrict _
    fun g ↦ by
      simpa using L.mapValueAut_mem φ
        ⟨(g.val, 1), L.mk_one_mem_similitudePoints_iff.mpr g.property⟩

@[simp]
theorem coe_isometryMap (φ : R →+* S) (g : L.isometryPoints R) :
    (L.isometryMap φ g : S ⊗[ℤ] L.lattice ≃ₗ[S] S ⊗[ℤ] L.lattice) =
      Module.End.mapValueAut φ.toIntAlgHom
        (g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) :=
  (rfl)

/-- Change of rings on isometries is that on similitudes with multiplier `1`. -/
theorem coe_isometryPointsEquivKer_isometryMap (φ : R →+* S) (g : L.isometryPoints R) :
    (L.isometryPointsEquivKer S (L.isometryMap φ g) : L.similitudePoints S) =
      L.similitudeMap φ (L.isometryPointsEquivKer R g) :=
  Subtype.ext <| by simp

@[simp]
theorem isometryMap_id : L.isometryMap (RingHom.id R) = MonoidHom.id _ :=
  MonoidHom.ext fun g ↦ (L.isometryPointsEquivKer R).injective <| Subtype.ext <| by
    rw [coe_isometryPointsEquivKer_isometryMap, similitudeMap_id, MonoidHom.id_apply,
      MonoidHom.id_apply]

theorem isometryMap_comp (ψ : S →+* T) (φ : R →+* S) :
    L.isometryMap (ψ.comp φ) = (L.isometryMap ψ).comp (L.isometryMap φ) :=
  MonoidHom.ext fun g ↦ (L.isometryPointsEquivKer T).injective <| Subtype.ext <| by
    rw [MonoidHom.comp_apply, coe_isometryPointsEquivKer_isometryMap,
      coe_isometryPointsEquivKer_isometryMap, coe_isometryPointsEquivKer_isometryMap,
      similitudeMap_comp, MonoidHom.comp_apply]

/-- For an injective `R → S`, the map `R ⊗ L → S ⊗ L` is injective. -/
theorem rTensor_lattice_injective {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (φ.toIntAlgHom.toLinearMap.rTensor L.lattice) :=
  Module.Flat.rTensor_preserves_injective_linearMap _ hφ

/-- **Similitudes defined over a subring.** For an injective ring homomorphism `R → S`, a similitude
`(g, r)` of `S ⊗ L` is extended from `R` exactly when `r` comes from a unit of `R` and `g` maps the
image of `R ⊗ L` onto itself. -/
theorem mem_range_similitudeMap_iff {φ : R →+* S} (hφ : Function.Injective φ)
    {p : L.similitudePoints S} :
    p ∈ (L.similitudeMap φ).range ↔
      L.similitudeMultiplier S p ∈ (Units.map (φ : R →* S)).range ∧
        ∀ x, (p : (S ⊗[ℤ] L.lattice ≃ₗ[S] S ⊗[ℤ] L.lattice) × Sˣ).1 x ∈
            LinearMap.range (φ.toIntAlgHom.toLinearMap.rTensor L.lattice) ↔
          x ∈ LinearMap.range (φ.toIntAlgHom.toLinearMap.rTensor L.lattice) := by
  have hi := L.rTensor_lattice_injective hφ
  rw [← Module.End.mem_range_mapValueAut_iff hi, similitudeMultiplier_apply]
  constructor
  · rintro ⟨q, rfl⟩
    rw [coe_similitudeMap]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨g, hg⟩⟩
    have hp := L.mem_similitudePoints_iff.mp p.property
    rw [← hg, ← hr] at hp
    have hq : (g, r) ∈ L.similitudePoints R := by
      refine L.mem_similitudePoints_iff.mpr ⟨fun a x ↦ hi ?_, fun x y ↦ hφ ?_⟩
      · have ha (z : R ⊗[ℤ] L.lattice) :
            φ.toIntAlgHom.toLinearMap.rTensor L.lattice
                (baseChangeToModuleEnd ℤ R O L.lattice a z) =
              baseChangeToModuleEnd ℤ S O L.lattice a
                (φ.toIntAlgHom.toLinearMap.rTensor L.lattice z) := by
          induction z using TensorProduct.inductionOn with
          | add x y hx hy => simp only [map_add, hx, hy]
          | tmul s x => simp
        rw [ha, ← Module.End.mapValueAut_rTensor, ← Module.End.mapValueAut_rTensor, ha, hp.1]
      · have hφB (x y : R ⊗[ℤ] L.lattice) :
            φ (L.baseChange R x y) = L.baseChange S (φ.toIntAlgHom.toLinearMap.rTensor L.lattice x)
              (φ.toIntAlgHom.toLinearMap.rTensor L.lattice y) := by
          rw [baseChange_def, baseChange_def, LinearMap.BilinForm.baseChange_rTensor_rTensor]
          simp
        have h := hp.2 (φ.toIntAlgHom.toLinearMap.rTensor L.lattice x)
          (φ.toIntAlgHom.toLinearMap.rTensor L.lattice y)
        rw [Module.End.mapValueAut_rTensor, Module.End.mapValueAut_rTensor, ← hφB, ← hφB] at h
        simpa using h
    exact ⟨⟨(g, r), hq⟩, Subtype.ext (by rw [coe_similitudeMap]; exact Prod.ext hg hr)⟩

/-- **Isometries defined over a subring.** For an injective ring homomorphism `R → S`, an isometry
of `S ⊗ L` is extended from `R` exactly when it maps the image of `R ⊗ L` onto itself. -/
theorem mem_range_isometryMap_iff {φ : R →+* S} (hφ : Function.Injective φ)
    {g : L.isometryPoints S} :
    g ∈ (L.isometryMap φ).range ↔
      ∀ x, (g : S ⊗[ℤ] L.lattice ≃ₗ[S] S ⊗[ℤ] L.lattice) x ∈
          LinearMap.range (φ.toIntAlgHom.toLinearMap.rTensor L.lattice) ↔
        x ∈ LinearMap.range (φ.toIntAlgHom.toLinearMap.rTensor L.lattice) := by
  have h := L.mem_range_similitudeMap_iff hφ (p := L.isometryPointsEquivKer S g)
  rw [similitudeMultiplier_apply, coe_isometryPointsEquivKer, and_iff_right (one_mem _)] at h
  rw [← h]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨L.isometryPointsEquivKer R g, (L.coe_isometryPointsEquivKer_isometryMap φ g).symm⟩
  · rintro ⟨q, hq⟩
    have hq' := congrArg Subtype.val hq
    rw [coe_similitudeMap, coe_isometryPointsEquivKer] at hq'
    have hq1 : (q : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).2 = 1 :=
      Units.map_injective hφ ((congrArg Prod.snd hq').trans (map_one _).symm)
    refine ⟨⟨(q : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).1,
      L.mk_one_mem_similitudePoints_iff.mp (hq1 ▸ q.property)⟩, Subtype.ext ?_⟩
    exact (L.coe_isometryMap φ _).trans (congrArg Prod.fst hq')

end Map

/-! ### Scalar similitudes -/

section Scalar

variable {R : Type*} [CommRing R]

/-- **Scalar similitudes**: multiplication by a unit `r` of `R` is a similitude with multiplier
`r²`, for every symplectic `O`-lattice. This is the central homomorphism `𝔾_m → G` on points. -/
def scalarSimilitude : Rˣ →* L.similitudePoints R :=
  ((DistribMulAction.toModuleAut R (R ⊗[ℤ] L.lattice)).prod (powMonoidHom 2)).codRestrict _ fun r ↦
    L.mem_similitudePoints_iff.mpr
      ⟨fun a x ↦ by simp [Units.smul_def], fun x y ↦ by simp [Units.smul_def, sq, mul_assoc]⟩

@[simp]
theorem coe_scalarSimilitude (r : Rˣ) :
    (L.scalarSimilitude r : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ) =
      (DistribMulAction.toModuleAut R (R ⊗[ℤ] L.lattice) r, r ^ 2) :=
  (rfl)

/-- The multiplier of the scalar similitude `r` is `r²`. -/
-- Not `@[simp]`: `similitudeMultiplier_apply` and `coe_scalarSimilitude` prove it.
theorem similitudeMultiplier_scalarSimilitude (r : Rˣ) :
    L.similitudeMultiplier R (L.scalarSimilitude r) = r ^ 2 := by
  simp

/-- Scalar similitudes commute with all similitudes. -/
theorem commute_scalarSimilitude (r : Rˣ) (p : L.similitudePoints R) :
    Commute (L.scalarSimilitude r) p :=
  Subtype.ext <| Prod.ext (LinearEquiv.ext fun x ↦ by simp [Units.smul_def]) (mul_comm _ _)

/-- Scalar similitudes commute with change of rings: the extension of the scalar similitude `r`
along `φ` is the scalar similitude `φ(r)`. -/
@[simp]
theorem similitudeMap_scalarSimilitude {S : Type*} [CommRing S] (φ : R →+* S) (r : Rˣ) :
    L.similitudeMap φ (L.scalarSimilitude r) = L.scalarSimilitude (Units.map (φ : R →* S) r) := by
  refine ((L.eq_similitudeMap_iff φ _ _).mpr ⟨fun x ↦ ?_, by simp⟩).symm
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x => simp [Units.smul_def, TensorProduct.smul_tmul']

end Scalar

/-! ### The zero lattice -/

section Zero

variable (R : Type*) [CommRing R] [Subsingleton V]

/-- **The similitude group of the zero lattice is `Rˣ`**: every unit is a multiplier of the
identity. -/
def similitudePointsEquivUnits : L.similitudePoints R ≃* Rˣ :=
  have : Subsingleton (R ⊗[ℤ] L.lattice) := inferInstance
  { L.similitudeMultiplier R with
    invFun r := ⟨(1, r), L.mem_similitudePoints_iff.mpr
      ⟨fun _ _ ↦ Subsingleton.elim _ _, fun x y ↦ by simp [Subsingleton.elim x 0]⟩⟩
    left_inv p := Subtype.ext (Prod.ext
      (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _) rfl)
    right_inv _ := rfl }

@[simp]
theorem similitudePointsEquivUnits_apply (p : L.similitudePoints R) :
    L.similitudePointsEquivUnits R p = L.similitudeMultiplier R p :=
  (rfl)

@[simp]
theorem coe_similitudePointsEquivUnits_symm (r : Rˣ) :
    ((L.similitudePointsEquivUnits R).symm r :
      (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ) = (1, r) :=
  (rfl)

end Zero

end TauCeti.SymplecticOLattice
