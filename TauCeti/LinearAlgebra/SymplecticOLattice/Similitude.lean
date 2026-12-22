/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.LinearAlgebra.SymplecticOLattice.Basic
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Order-linear symplectic similitudes

Let `L` be a symplectic `O`-lattice and `R` a commutative ring. The group
`SymplecticOLattice.similitudePoints L R` consists of the pairs `(g, r)` of an `R`-linear
automorphism `g` of `R ⊗ L` commuting with `O` and a unit `r` of `R` with
`⟨g x, g y⟩ = r ⟨x, y⟩`. This is the group of `R`-points of the similitude group of a PEL datum;
the complex structure of the datum does not enter. No flatness is needed for the definition, and
the group is functorial in `R` (`SymplecticOLattice.similitudeMap`).

The multiplier `r` is part of the data. It is determined by `g` when `L ≠ 0` and `R` is flat over
`ℤ` (`SymplecticOLattice.similitudeMultiplier_unique`), but not in general: the zero lattice has
similitude group `Rˣ` (`SymplecticOLattice.similitudePointsEquivUnits`), and a nonzero form may
vanish modulo a prime.

## Main declarations

* `SymplecticOLattice.similitudePoints`, with membership criterion `mem_similitudePoints_iff`.
* `SymplecticOLattice.similitudeMultiplier`: the character `(g, r) ↦ r`.
* `SymplecticOLattice.isometryPoints`: the `O`-linear isometries of `R ⊗ L`, identified with the
  kernel of the multiplier by `isometryPointsEquivKer`.
* `SymplecticOLattice.similitudeMap`: change of rings, characterized by
  `similitudeMap_apply_rTensor`, with `similitudeMap_id` and `similitudeMap_comp`.
* `SymplecticOLattice.similitudeMultiplier_unique`: uniqueness of the multiplier.

## References

* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Definition 1.2.1.5.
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

variable (R) in
/-- **The kernel of the multiplier is the isometry group**, through `g ↦ (g, 1)`. -/
def isometryPointsEquivKer : L.isometryPoints R ≃* (L.similitudeMultiplier R).ker where
  toFun g := ⟨⟨(g, 1), L.mk_one_mem_similitudePoints_iff.mpr g.property⟩, rfl⟩
  invFun p := ⟨p.val.val.1, L.mk_one_mem_similitudePoints_iff.mp (by
    have h : p.val.val.2 = 1 := p.property
    rw [← h]
    exact p.val.property)⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Subtype.ext <| Prod.ext rfl
    (show p.val.val.2 = 1 from p.property).symm
  map_mul' _ _ := Subtype.ext <| Subtype.ext <| Prod.ext rfl (mul_one 1).symm

@[simp]
theorem coe_isometryPointsEquivKer (g : L.isometryPoints R) :
    ((L.isometryPointsEquivKer R g : L.similitudePoints R) :
      (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ) = (g.val, 1) :=
  (rfl)

@[simp]
theorem coe_isometryPointsEquivKer_symm (p : (L.similitudeMultiplier R).ker) :
    ((L.isometryPointsEquivKer R).symm p : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) =
      ((p : L.similitudePoints R) : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).1 :=
  (rfl)

end Group

/-! ### Uniqueness of the multiplier -/

section Unique

variable {R : Type*} [CommRing R]

/-- The integral pairing on a nonzero symplectic lattice is nonzero. -/
theorem integralPairing_ne_zero [Nontrivial V] : L.integralPairing ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  refine hx (L.nondegenerate.1 x fun y ↦ ?_)
  let e : ℚ ⊗[ℤ] L.lattice ≃ₗ[ℚ] V := Submodule.rationalizationEquiv L.lattice
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [L.pairing_rationalizationEquiv, baseChange_def, h]
  simp

/-- **The multiplier is determined by the automorphism** when the lattice is nonzero and the
coefficient ring is flat over `ℤ`. -/
theorem similitudeMultiplier_unique [Nontrivial V] [Module.Flat ℤ R]
    {g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice} {r r' : Rˣ}
    (h : (g, r) ∈ L.similitudePoints R) (h' : (g, r') ∈ L.similitudePoints R) : r = r' := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, L.integralPairing x y ≠ 0 := by
    by_contra! hzero
    exact L.integralPairing_ne_zero (LinearMap.ext₂ fun x y ↦ hzero x y)
  have e := ((L.mem_similitudePoints_iff.mp h).2 (1 ⊗ₜ x) (1 ⊗ₜ y)).symm.trans
    ((L.mem_similitudePoints_iff.mp h').2 (1 ⊗ₜ x) (1 ⊗ₜ y))
  simp only [baseChange_tmul, mul_one, mul_smul_comm] at e
  exact Units.ext (smul_right_injective R hxy e)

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

/-- The linear automorphisms of `R ⊗ L` extended along a ring homomorphism `R → S`. -/
private def extendAut (φ : R →+* S) :
    (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) →* (S ⊗[ℤ] L.lattice ≃ₗ[S] S ⊗[ℤ] L.lattice) :=
  letI := φ.toAlgebra
  (LinearEquiv.autCongr
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ R S S L.lattice)).toMonoidHom.comp
    { toFun := LinearEquiv.baseChange R S _ _
      map_one' := LinearEquiv.baseChange_one ..
      map_mul' := LinearEquiv.baseChange_mul _ _ _ }

private theorem extendAut_rTensor (φ : R →+* S) (g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice)
    (x : R ⊗[ℤ] L.lattice) :
    L.extendAut φ g (φ.toIntAlgHom.toLinearMap.rTensor L.lattice x) =
      φ.toIntAlgHom.toLinearMap.rTensor L.lattice (g x) := by
  let := φ.toAlgebra
  have h (z : R ⊗[ℤ] L.lattice) : φ.toIntAlgHom.toLinearMap.rTensor L.lattice z =
      TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ R S S L.lattice (1 ⊗ₜ z) := by
    rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, one_smul]
    rfl
  rw [h, h, extendAut, MonoidHom.comp_apply]
  simp [LinearEquiv.autCongr_apply_apply]

/-- Linear maps out of `S ⊗ L` agreeing on the image of `R ⊗ L` are equal. -/
private theorem hom_ext_rTensor (φ : R →+* S) {M : Type*} [AddCommGroup M] [Module S M]
    {f g : S ⊗[ℤ] L.lattice →ₗ[S] M}
    (h : ∀ x, f (φ.toIntAlgHom.toLinearMap.rTensor L.lattice x) =
      g (φ.toIntAlgHom.toLinearMap.rTensor L.lattice x)) : f = g := by
  ext x
  simpa using h (1 ⊗ₜ x)

private theorem baseChangeToModuleEnd_rTensor (φ : R →+* S) (a : O) (x : R ⊗[ℤ] L.lattice) :
    baseChangeToModuleEnd ℤ S O L.lattice a (φ.toIntAlgHom.toLinearMap.rTensor L.lattice x) =
      φ.toIntAlgHom.toLinearMap.rTensor L.lattice
        (baseChangeToModuleEnd ℤ R O L.lattice a x) := by
  simp only [baseChangeToModuleEnd_apply, LinearMap.baseChange_eq_lTensor,
    ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

private theorem extendAut_mem (φ : R →+* S) (p : L.similitudePoints R) :
    ((L.extendAut φ).prodMap (Units.map (φ : R →* S))) p ∈ L.similitudePoints S := by
  obtain ⟨hO, hform⟩ := L.mem_similitudePoints_iff.mp p.property
  refine L.mem_similitudePoints_iff.mpr ⟨fun a ↦ ?_, ?_⟩
  · refine LinearMap.congr_fun (L.hom_ext_rTensor φ
      (f := (L.extendAut φ p.val.1).toLinearMap ∘ₗ baseChangeToModuleEnd ℤ S O L.lattice a)
      (g := baseChangeToModuleEnd ℤ S O L.lattice a ∘ₗ (L.extendAut φ p.val.1).toLinearMap)
      fun x ↦ ?_)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, extendAut_rTensor,
      baseChangeToModuleEnd_rTensor, hO]
  · refine LinearMap.congr_fun₂ (L.hom_ext_rTensor φ
      (f := (L.baseChange S).compl₁₂ (L.extendAut φ p.val.1).toLinearMap
        (L.extendAut φ p.val.1).toLinearMap)
      (g := φ p.val.2 • L.baseChange S) fun x ↦ L.hom_ext_rTensor φ fun y ↦ ?_)
    simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, extendAut_rTensor,
      LinearMap.smul_apply, smul_eq_mul, baseChange_def,
      LinearMap.BilinForm.baseChange_rTensor_rTensor]
    simpa [baseChange_def] using congrArg φ (hform x y)

/-- **Change of rings on similitudes.** A ring homomorphism `R → S` sends `(g, r)` to the
`S`-linear extension of `g` and the image of `r`. -/
def similitudeMap (φ : R →+* S) : L.similitudePoints R →* L.similitudePoints S :=
  (((L.extendAut φ).prodMap (Units.map (φ : R →* S))).comp
    (L.similitudePoints R).subtype).codRestrict _ (L.extendAut_mem φ)

/-- The extended similitude agrees with the original one on the image of `R ⊗ L`. -/
@[simp]
theorem similitudeMap_apply_rTensor (φ : R →+* S) (p : L.similitudePoints R)
    (x : R ⊗[ℤ] L.lattice) :
    (L.similitudeMap φ p : (S ⊗[ℤ] L.lattice ≃ₗ[S] S ⊗[ℤ] L.lattice) × Sˣ).1
        (φ.toIntAlgHom.toLinearMap.rTensor L.lattice x) =
      φ.toIntAlgHom.toLinearMap.rTensor L.lattice
        ((p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ).1 x) :=
  L.extendAut_rTensor φ _ x

/-- Change of rings commutes with the multiplier. -/
theorem similitudeMultiplier_similitudeMap (φ : R →+* S) (p : L.similitudePoints R) :
    L.similitudeMultiplier S (L.similitudeMap φ p) =
      Units.map (φ : R →* S) (L.similitudeMultiplier R p) :=
  (rfl)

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
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ Subtype.ext (Prod.ext (LinearEquiv.toLinearMap_injective
    (L.hom_ext_rTensor φ fun x ↦ ?_)) h₂)⟩
  · rintro rfl
    exact ⟨L.similitudeMap_apply_rTensor φ p, L.similitudeMultiplier_similitudeMap φ p⟩
  · exact (h₁ x).trans (L.similitudeMap_apply_rTensor φ p x).symm

@[simp]
theorem similitudeMap_id : L.similitudeMap (RingHom.id R) = MonoidHom.id _ := by
  refine MonoidHom.ext fun p ↦ ((L.eq_similitudeMap_iff _ p p).mpr ⟨fun x ↦ ?_, ?_⟩).symm
  · have h : (RingHom.id R).toIntAlgHom.toLinearMap.rTensor L.lattice = LinearMap.id :=
      LinearMap.rTensor_id ..
    rw [h, LinearMap.id_apply, LinearMap.id_apply]
  · ext
    simp

theorem similitudeMap_comp (ψ : S →+* T) (φ : R →+* S) :
    L.similitudeMap (ψ.comp φ) = (L.similitudeMap ψ).comp (L.similitudeMap φ) := by
  refine MonoidHom.ext fun p ↦ ((L.eq_similitudeMap_iff _ p _).mpr ⟨fun x ↦ ?_, ?_⟩).symm
  · have h (z : R ⊗[ℤ] L.lattice) : (ψ.comp φ).toIntAlgHom.toLinearMap.rTensor L.lattice z =
        ψ.toIntAlgHom.toLinearMap.rTensor L.lattice
          (φ.toIntAlgHom.toLinearMap.rTensor L.lattice z) :=
      LinearMap.congr_fun (LinearMap.rTensor_comp L.lattice ψ.toIntAlgHom.toLinearMap
        φ.toIntAlgHom.toLinearMap) z
    rw [h, h, MonoidHom.comp_apply, similitudeMap_apply_rTensor, similitudeMap_apply_rTensor]
  · rw [MonoidHom.comp_apply, similitudeMultiplier_similitudeMap,
      similitudeMultiplier_similitudeMap]
    rfl

end Map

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

end Zero

end TauCeti.SymplecticOLattice
