/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.Plane
public import TauCeti.LinearAlgebra.SymplecticOLattice.Prod
public import TauCeti.LinearAlgebra.SymplecticOLattice.Similitude
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Similitudes of symplectic lattices of rank two

For `O = ℤ` linearity over the order is automatic, so a similitude of a symplectic lattice is a
similitude of the alternating form. When the lattice has rank two every automorphism `g` of `R ⊗ L`
scales the form by `det g`, so `(g, det g)` is always a similitude. For the principal plane
`plane 1` the determinant is the only multiplier of `g`, and the similitude group over `R` is the
whole automorphism group of the rank-two module `R ⊗ L`, that is, `GSp₂ = GL₂`.

Two examples delimit these statements. Over a ring in which `d = 0` the form of `plane d` vanishes,
so every unit is a multiplier of every automorphism: the multiplier is not determined by the
automorphism over a ring which is not flat over `ℤ`. In rank four the automorphism `diag(2, 1, 1, 1)`
is not a similitude for any multiplier.

## Main declarations

* `SymplecticOLattice.mem_similitudePoints_int_iff`: for `O = ℤ` only the multiplier equation
  remains.
* `SymplecticOLattice.mk_det_mem_similitudePoints`: in rank two `(g, det g)` is a similitude.
* `SymplecticOLattice.similitudePointsPlaneOneEquiv`: the similitude group of the principal plane is
  the automorphism group.
* `SymplecticOLattice.mem_isometryPoints_plane_one_iff`: its isometries are the automorphisms of
  determinant one.
* `SymplecticOLattice.similitudePoints_plane_eq_top`: over a ring in which `d = 0`, every pair is a
  similitude of `plane d`.
* `SymplecticOLattice.exists_forall_notMem_similitudePoints_plane_one_prod`: an automorphism of a
  lattice of rank four which is not a similitude.

## References

* K.-W. Lan, *Errata to the thesis version of* Arithmetic compactifications of PEL-type Shimura
  varieties, https://www.kwlan.org/articles/cpt-PEL-type-thesis-errata.pdf, p. 4, for the example of
  a multiplier which is not unique (`SymplecticOLattice.exists_ne_mem_similitudePoints_plane_five`).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.SymplecticOLattice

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

variable {L}

/-- In rank two an automorphism scales the pairing by its determinant. -/
theorem baseChange_apply_apply_eq_det_mul (hL : Module.finrank ℤ L.lattice = 2)
    (g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) (x y : R ⊗[ℤ] L.lattice) :
    L.baseChange R (g x) (g y) = LinearEquiv.det g * L.baseChange R x y := by
  have h := (L.baseChange_isAlt R).compl₁₂_self_eq_det_smul
    ((Module.finBasisOfFinrankEq ℤ L.lattice hL).baseChange R) g.toLinearMap
  simpa using LinearMap.congr_fun₂ h x y

/-- **In rank two every automorphism is a similitude, with multiplier its determinant.** -/
theorem mk_det_mem_similitudePoints (hL : Module.finrank ℤ L.lattice = 2)
    (g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) :
    (g, LinearEquiv.det g) ∈ L.similitudePoints R :=
  L.mem_similitudePoints_int_iff.mpr (baseChange_apply_apply_eq_det_mul hL g)

end Int

section PlaneOne

variable {R : Type*} [CommRing R]

/-- The principal plane has two lattice vectors with pairing one. -/
private theorem exists_integralPairing_plane_one_eq_one :
    ∃ x y, (plane 1 one_ne_zero).integralPairing x y = 1 := by
  refine ⟨⟨(1, 0), (plane 1 one_ne_zero).mem_lattice.mpr (by simp)⟩,
    ⟨(0, 1), (plane 1 one_ne_zero).mem_lattice.mpr (by simp)⟩, ?_⟩
  apply Int.cast_injective (α := ℚ)
  simp

/-- **A pair `(g, r)` is a similitude of the principal plane exactly when `r = det g`**, over every
commutative ring. -/
theorem mem_similitudePoints_plane_one_iff
    {p : (R ⊗[ℤ] (plane 1 one_ne_zero).lattice ≃ₗ[R] R ⊗[ℤ] (plane 1 one_ne_zero).lattice) × Rˣ} :
    p ∈ (plane 1 one_ne_zero).similitudePoints R ↔ p.2 = LinearEquiv.det p.1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x, y, hxy⟩ := exists_integralPairing_plane_one_eq_one
    exact similitudeMultiplier_unique_of_isSMulRegular _ (hxy ▸ IsSMulRegular.one R) h
      (mk_det_mem_similitudePoints (finrank_lattice_plane 1 one_ne_zero) p.1)
  · obtain ⟨g, r⟩ := p
    rintro (rfl : r = LinearEquiv.det g)
    exact mk_det_mem_similitudePoints (finrank_lattice_plane 1 one_ne_zero) g

variable (R) in
/-- **`GSp₂ = GL₂`**: the similitude group of the principal plane is the automorphism group, through
`g ↦ (g, det g)`. -/
def similitudePointsPlaneOneEquiv :
    (R ⊗[ℤ] (plane 1 one_ne_zero).lattice ≃ₗ[R] R ⊗[ℤ] (plane 1 one_ne_zero).lattice) ≃*
      (plane 1 one_ne_zero).similitudePoints R where
  toFun g := ⟨(g, LinearEquiv.det g), mem_similitudePoints_plane_one_iff.mpr rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Prod.ext rfl (mem_similitudePoints_plane_one_iff.mp p.property).symm
  map_mul' g h := Subtype.ext <| Prod.ext rfl (map_mul _ g h)

@[simp]
theorem coe_similitudePointsPlaneOneEquiv
    (g : R ⊗[ℤ] (plane 1 one_ne_zero).lattice ≃ₗ[R] R ⊗[ℤ] (plane 1 one_ne_zero).lattice) :
    (similitudePointsPlaneOneEquiv R g :
      (R ⊗[ℤ] (plane 1 one_ne_zero).lattice ≃ₗ[R] R ⊗[ℤ] (plane 1 one_ne_zero).lattice) × Rˣ) =
        (g, LinearEquiv.det g) :=
  (rfl)

@[simp]
theorem similitudePointsPlaneOneEquiv_symm_apply (p : (plane 1 one_ne_zero).similitudePoints R) :
    (similitudePointsPlaneOneEquiv R).symm p = p.val.1 :=
  (rfl)

/-- **The isometries of the principal plane are the automorphisms of determinant one.** For
example `diag(2, 1)` over a nontrivial ring in which `2` is a unit is a similitude but not an
isometry. -/
theorem mem_isometryPoints_plane_one_iff
    {g : R ⊗[ℤ] (plane 1 one_ne_zero).lattice ≃ₗ[R] R ⊗[ℤ] (plane 1 one_ne_zero).lattice} :
    g ∈ (plane 1 one_ne_zero).isometryPoints R ↔ LinearEquiv.det g = 1 := by
  rw [← mk_one_mem_similitudePoints_iff, mem_similitudePoints_plane_one_iff, eq_comm]

end PlaneOne

/-! ### The multiplier over a nonflat ring -/

/-- The pairing of `plane d` vanishes over a ring in which `d = 0`. -/
theorem baseChange_plane_eq_zero {R : Type*} [CommRing R] {d : ℤ} (hd : d ≠ 0) (hR : (d : R) = 0) :
    (plane d hd).baseChange R = 0 := by
  have hdvd (x y : (plane d hd).lattice) : d ∣ (plane d hd).integralPairing x y := by
    obtain ⟨h₁, h₂⟩ := mem_plane.mp ((plane d hd).mem_lattice.mp x.property)
    obtain ⟨h₃, h₄⟩ := mem_plane.mp ((plane d hd).mem_lattice.mp y.property)
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp h₁
    obtain ⟨b, hb⟩ := Submodule.mem_one.mp h₂
    obtain ⟨c, hc⟩ := Submodule.mem_one.mp h₃
    obtain ⟨e, he⟩ := Submodule.mem_one.mp h₄
    refine ⟨a * e - b * c, Int.cast_injective (α := ℚ) ?_⟩
    simp [← ha, ← hb, ← hc, ← he]
  refine LinearMap.ext₂ fun x y ↦ ?_
  induction x with
  | add x x' hx hx' => simp [hx, hx']
  | tmul r x =>
    induction y with
    | add y y' hy hy' => simp [hy, hy']
    | tmul s y =>
      obtain ⟨k, hk⟩ := hdvd x y
      simp [hk, hR]

/-- **Over a ring in which `d = 0`, every unit is a multiplier of every automorphism of
`plane d`.** -/
theorem similitudePoints_plane_eq_top {R : Type*} [CommRing R] {d : ℤ} (hd : d ≠ 0)
    (hR : (d : R) = 0) : (plane d hd).similitudePoints R = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun _ ↦ (mem_similitudePoints_int_iff _).mpr fun _ _ ↦ by
    simp [baseChange_plane_eq_zero hd hR]

/-- The multiplier is not determined by the automorphism over `𝔽₅`: for the form of weight `5` the
identity has the distinct multipliers `1` and `2`. This is the example in Lan's errata to
Definition 1.2.1.5. Compare `SymplecticOLattice.similitudeMultiplier_unique`, which assumes
flatness. -/
theorem exists_ne_mem_similitudePoints_plane_five :
    ∃ r r' : (ZMod 5)ˣ, r ≠ r' ∧ (1, r) ∈ (plane 5 (by decide)).similitudePoints (ZMod 5) ∧
      (1, r') ∈ (plane 5 (by decide)).similitudePoints (ZMod 5) := by
  rw [similitudePoints_plane_eq_top _ (by decide)]
  exact ⟨1, ⟨2, 3, by decide, by decide⟩, by decide, Subgroup.mem_top _, Subgroup.mem_top _⟩

/-! ### An automorphism in rank four which is not a similitude -/

/-- **In rank four an automorphism need not be a similitude**: on the sum of two principal planes
`diag(2, 1, 1, 1)` scales `⟨e₁, f₁⟩` by `2` and `⟨e₂, f₂⟩` by `1`. -/
theorem exists_forall_notMem_similitudePoints_plane_one_prod :
    ∃ g, ∀ r : ℚˣ,
      (g, r) ∉ ((plane 1 one_ne_zero).prod (plane 1 one_ne_zero)).similitudePoints ℚ := by
  set L := (plane 1 one_ne_zero).prod (plane 1 one_ne_zero)
  let e : ℚ ⊗[ℤ] L.lattice ≃ₗ[ℚ] (ℚ × ℚ) × ℚ × ℚ := Submodule.rationalizationEquiv L.lattice
  let D : ((ℚ × ℚ) × ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) × ℚ × ℚ :=
    ((LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero).prodCongr (.refl ℚ ℚ)).prodCongr (.refl ℚ (ℚ × ℚ))
  refine ⟨e.trans (D.trans e.symm), fun r h ↦ ?_⟩
  have key (x y : (ℚ × ℚ) × ℚ × ℚ) : L.pairing (D x) (D y) = r * L.pairing x y := by
    have h' := L.mem_similitudePoints_int_iff.mp h (e.symm x) (e.symm y)
    rw [← L.pairing_rationalizationEquiv, ← L.pairing_rationalizationEquiv] at h'
    simpa [e] using h'
  have h₁ := key ((1, 0), 0) ((0, 1), 0)
  have h₂ := key (0, (1, 0)) (0, (0, 1))
  simp [L, D, pairing_prod] at h₁ h₂
  linarith

end TauCeti.SymplecticOLattice
