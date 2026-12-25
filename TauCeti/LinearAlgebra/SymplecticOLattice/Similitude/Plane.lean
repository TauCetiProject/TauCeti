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

When a symplectic `O`-lattice `L` has rank two over `ℤ`, every automorphism `g` of `R ⊗ L` scales
the form by `det g`, so `(g, det g)` is a similitude exactly when `g` is linear over `O`. When some
value of the pairing is a nonzerodivisor on `R`, the determinant is the only multiplier of `g`. For
`O = ℤ` linearity over the order is automatic, so the similitude group over `R` is then the whole
automorphism group of the rank-two module `R ⊗ L`. For the principal plane `plane 1` this holds over
every `R`, that is, `GSp₂ = GL₂`.

Two examples delimit these statements. Over a ring in which `d = 0` the form of `plane d` vanishes,
so every unit is a multiplier of every automorphism: the multiplier need not be determined by the
automorphism over a ring which is not flat over `ℤ`. On the sum of two principal planes, over `ℚ`,
the automorphism `diag(2, 1, 1, 1)` is not a similitude for any multiplier.

## Main declarations

* `SymplecticOLattice.mk_det_mem_similitudePoints_iff`,
  `SymplecticOLattice.mem_similitudePoints_iff_and_eq_det` and
  `SymplecticOLattice.mem_isometryPoints_iff_and_det_eq_one`: over a general order, in rank two,
  `(g, det g)` is a similitude exactly when `g` is linear over the order; when some value of the
  pairing is a nonzerodivisor on `R`, these are all the similitudes, and the isometries are those
  with `det g = 1`.
* `SymplecticOLattice.mk_det_mem_similitudePoints`: for `O = ℤ`, in rank two, `(g, det g)` is a
  similitude.
* `SymplecticOLattice.mem_similitudePoints_iff_eq_det`,
  `SymplecticOLattice.similitudePointsEquivOfFinrankEqTwo` and
  `SymplecticOLattice.mem_isometryPoints_iff_det_eq_one`: for `O = ℤ`, in rank two, when some value
  of the pairing is a nonzerodivisor on `R`, the similitudes are the pairs `(g, det g)`, the
  similitude group is the automorphism group, and the isometries are the automorphisms of
  determinant one.
* `SymplecticOLattice.similitudePointsPlaneOneEquiv`: the similitude group of the principal plane is
  the automorphism group.
* `SymplecticOLattice.mem_isometryPoints_plane_one_iff`: its isometries are the automorphisms of
  determinant one.
* `SymplecticOLattice.similitudePoints_plane_eq_top`: over a ring in which `d = 0`, every pair is a
  similitude of `plane d`.
* `SymplecticOLattice.exists_forall_notMem_similitudePoints_plane_one_prod`: an automorphism, over
  `ℚ`, of a lattice of rank four which is not a similitude.

## References

* K.-W. Lan, *Errata to the thesis version of* Arithmetic compactifications of PEL-type Shimura
  varieties, https://www.kwlan.org/articles/cpt-PEL-type-thesis-errata.pdf, p. 4, for the example of
  a multiplier which is not unique (`SymplecticOLattice.exists_ne_mem_similitudePoints_plane_five`).
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.SymplecticOLattice

section Order

variable {O V : Type*} [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V] [Module O V]
  {L : SymplecticOLattice O V} {R : Type*} [CommRing R]

/-- In rank two an automorphism scales the pairing by its determinant. -/
theorem baseChange_apply_apply_eq_det_mul (hL : Module.finrank ℤ L.lattice = 2)
    (g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice)
    (x y : R ⊗[ℤ] L.lattice) :
    L.baseChange R (g x) (g y) = LinearEquiv.det g * L.baseChange R x y := by
  have h := (L.baseChange_isAlt R).compl₁₂_self_eq_det_smul
    ((Module.finBasisOfFinrankEq ℤ L.lattice hL).baseChange R) g.toLinearMap
  simpa using LinearMap.congr_fun₂ h x y

/-- **In rank two an automorphism is a similitude with multiplier its determinant exactly when it
is linear over the order.** -/
theorem mk_det_mem_similitudePoints_iff (hL : Module.finrank ℤ L.lattice = 2)
    {g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice} :
    (g, LinearEquiv.det g) ∈ L.similitudePoints R ↔
      ∀ (a : O) (x : R ⊗[ℤ] L.lattice),
        g (baseChangeToModuleEnd ℤ R O L.lattice a x) =
          baseChangeToModuleEnd ℤ R O L.lattice a (g x) :=
  L.mem_similitudePoints_iff.trans (and_iff_left (baseChange_apply_apply_eq_det_mul hL g))

/-- **In rank two a pair `(g, r)` is a similitude exactly when `g` is linear over the order and
`r = det g`**, provided some value of the integral pairing is a nonzerodivisor on the coefficient
ring. -/
theorem mem_similitudePoints_iff_and_eq_det (hL : Module.finrank ℤ L.lattice = 2)
    {x y : L.lattice} (hxy : IsSMulRegular R (L.integralPairing x y))
    {p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ} :
    p ∈ L.similitudePoints R ↔
      (∀ (a : O) (x : R ⊗[ℤ] L.lattice),
        p.1 (baseChangeToModuleEnd ℤ R O L.lattice a x) =
          baseChangeToModuleEnd ℤ R O L.lattice a (p.1 x)) ∧
      p.2 = LinearEquiv.det p.1 := by
  obtain ⟨g, r⟩ := p
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hg := (L.mem_similitudePoints_iff.mp h).1
    exact ⟨hg, L.similitudeMultiplier_unique_of_isSMulRegular hxy h
      ((mk_det_mem_similitudePoints_iff hL).mpr hg)⟩
  · rintro ⟨hg, rfl : r = LinearEquiv.det g⟩
    exact (mk_det_mem_similitudePoints_iff hL).mpr hg

/-- **In rank two the isometries are the automorphisms of determinant one that are linear over the
order**, provided some value of the integral pairing is a nonzerodivisor on the coefficient
ring. -/
theorem mem_isometryPoints_iff_and_det_eq_one (hL : Module.finrank ℤ L.lattice = 2)
    {x y : L.lattice} (hxy : IsSMulRegular R (L.integralPairing x y))
    {g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice} :
    g ∈ L.isometryPoints R ↔
      (∀ (a : O) (x : R ⊗[ℤ] L.lattice),
        g (baseChangeToModuleEnd ℤ R O L.lattice a x) =
          baseChangeToModuleEnd ℤ R O L.lattice a (g x)) ∧
      LinearEquiv.det g = 1 := by
  rw [← mk_one_mem_similitudePoints_iff, mem_similitudePoints_iff_and_eq_det hL hxy,
    eq_comm (a := (1 : Rˣ))]

end Order

section Int

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : SymplecticOLattice ℤ V}
  {R : Type*} [CommRing R]

/-- **In rank two every automorphism is a similitude, with multiplier its determinant.** -/
theorem mk_det_mem_similitudePoints (hL : Module.finrank ℤ L.lattice = 2)
    (g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) :
    (g, LinearEquiv.det g) ∈ L.similitudePoints R :=
  L.mem_similitudePoints_int_iff.mpr (baseChange_apply_apply_eq_det_mul hL g)

/-- **In rank two a pair `(g, r)` is a similitude exactly when `r = det g`**, provided some value of
the integral pairing is a nonzerodivisor on the coefficient ring. -/
theorem mem_similitudePoints_iff_eq_det (hL : Module.finrank ℤ L.lattice = 2) {x y : L.lattice}
    (hxy : IsSMulRegular R (L.integralPairing x y))
    {p : (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ} :
    p ∈ L.similitudePoints R ↔ p.2 = LinearEquiv.det p.1 := by
  rw [mem_similitudePoints_iff_and_eq_det hL hxy, and_iff_right_iff_imp]
  exact fun _ ↦ (L.mem_similitudePoints_iff.mp (mk_det_mem_similitudePoints hL p.1)).1

/-- **The similitude group in rank two is the automorphism group**, through `(g, r) ↦ g` with
inverse `g ↦ (g, det g)`, provided some value of the integral pairing is a nonzerodivisor on the
coefficient ring. -/
def similitudePointsEquivOfFinrankEqTwo (hL : Module.finrank ℤ L.lattice = 2) {x y : L.lattice}
    (hxy : IsSMulRegular R (L.integralPairing x y)) :
    L.similitudePoints R ≃* (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) where
  toFun p := p.val.1
  invFun g := ⟨(g, LinearEquiv.det g), mk_det_mem_similitudePoints hL g⟩
  left_inv p := Subtype.ext <| Prod.ext rfl
    ((mem_similitudePoints_iff_eq_det hL hxy).mp p.property).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem similitudePointsEquivOfFinrankEqTwo_apply (hL : Module.finrank ℤ L.lattice = 2)
    {x y : L.lattice} (hxy : IsSMulRegular R (L.integralPairing x y)) (p : L.similitudePoints R) :
    similitudePointsEquivOfFinrankEqTwo hL hxy p = p.val.1 :=
  (rfl)

@[simp]
theorem coe_similitudePointsEquivOfFinrankEqTwo_symm_apply (hL : Module.finrank ℤ L.lattice = 2)
    {x y : L.lattice} (hxy : IsSMulRegular R (L.integralPairing x y))
    (g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) :
    ((similitudePointsEquivOfFinrankEqTwo hL hxy).symm g :
      (R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice) × Rˣ) = (g, LinearEquiv.det g) :=
  (rfl)

/-- **In rank two the isometries are the automorphisms of determinant one**, provided some value of
the integral pairing is a nonzerodivisor on the coefficient ring. -/
theorem mem_isometryPoints_iff_det_eq_one (hL : Module.finrank ℤ L.lattice = 2) {x y : L.lattice}
    (hxy : IsSMulRegular R (L.integralPairing x y))
    {g : R ⊗[ℤ] L.lattice ≃ₗ[R] R ⊗[ℤ] L.lattice} :
    g ∈ L.isometryPoints R ↔ LinearEquiv.det g = 1 := by
  rw [← mk_one_mem_similitudePoints_iff, mem_similitudePoints_iff_eq_det hL hxy, eq_comm]

end Int

section PlaneOne

variable {R : Type*} [CommRing R]

variable (R) in
/-- The principal plane has two lattice vectors with pairing one, which is regular on every ring. -/
private theorem exists_isSMulRegular_integralPairing_plane_one :
    ∃ x y, IsSMulRegular R ((plane 1 one_ne_zero).integralPairing x y) := by
  have h : (plane 1 one_ne_zero).integralPairing
      ⟨(1, 0), (plane 1 one_ne_zero).mem_lattice.mpr (by simp)⟩
      ⟨(0, 1), (plane 1 one_ne_zero).mem_lattice.mpr (by simp)⟩ = 1 := by
    apply Int.cast_injective (α := ℚ)
    simp
  exact ⟨_, _, h ▸ IsSMulRegular.one R⟩

/-- **A pair `(g, r)` is a similitude of the principal plane exactly when `r = det g`**, over every
commutative ring. -/
theorem mem_similitudePoints_plane_one_iff
    {p : (R ⊗[ℤ] (plane 1 one_ne_zero).lattice ≃ₗ[R] R ⊗[ℤ] (plane 1 one_ne_zero).lattice) × Rˣ} :
    p ∈ (plane 1 one_ne_zero).similitudePoints R ↔ p.2 = LinearEquiv.det p.1 :=
  have ⟨_, _, h⟩ := exists_isSMulRegular_integralPairing_plane_one R
  mem_similitudePoints_iff_eq_det (finrank_lattice_plane 1 one_ne_zero) h

variable (R) in
/-- **`GSp₂ = GL₂`**: the similitude group of the principal plane is the automorphism group, through
`(g, r) ↦ g` with inverse `g ↦ (g, det g)`. -/
def similitudePointsPlaneOneEquiv :
    (plane 1 one_ne_zero).similitudePoints R ≃*
      (R ⊗[ℤ] (plane 1 one_ne_zero).lattice ≃ₗ[R] R ⊗[ℤ] (plane 1 one_ne_zero).lattice) :=
  similitudePointsEquivOfFinrankEqTwo (finrank_lattice_plane 1 one_ne_zero)
    (exists_isSMulRegular_integralPairing_plane_one R).choose_spec.choose_spec

@[simp]
theorem similitudePointsPlaneOneEquiv_apply (p : (plane 1 one_ne_zero).similitudePoints R) :
    similitudePointsPlaneOneEquiv R p = p.val.1 :=
  (rfl)

@[simp]
theorem coe_similitudePointsPlaneOneEquiv_symm_apply
    (g : R ⊗[ℤ] (plane 1 one_ne_zero).lattice ≃ₗ[R] R ⊗[ℤ] (plane 1 one_ne_zero).lattice) :
    ((similitudePointsPlaneOneEquiv R).symm g :
      (R ⊗[ℤ] (plane 1 one_ne_zero).lattice ≃ₗ[R] R ⊗[ℤ] (plane 1 one_ne_zero).lattice) × Rˣ) =
        (g, LinearEquiv.det g) :=
  (rfl)

/-- **The isometries of the principal plane are the automorphisms of determinant one.** For
example `diag(2, 1)` over a nontrivial ring in which `2` is a unit is a similitude but not an
isometry. -/
theorem mem_isometryPoints_plane_one_iff
    {g : R ⊗[ℤ] (plane 1 one_ne_zero).lattice ≃ₗ[R] R ⊗[ℤ] (plane 1 one_ne_zero).lattice} :
    g ∈ (plane 1 one_ne_zero).isometryPoints R ↔ LinearEquiv.det g = 1 :=
  have ⟨_, _, h⟩ := exists_isSMulRegular_integralPairing_plane_one R
  mem_isometryPoints_iff_det_eq_one (finrank_lattice_plane 1 one_ne_zero) h

end PlaneOne

/-! ### The multiplier over a nonflat ring -/

/-- **Over a ring in which `d = 0`, every unit is a multiplier of every automorphism of
`plane d`.** -/
theorem similitudePoints_plane_eq_top {R : Type*} [CommRing R] {d : ℤ} (hd : d ≠ 0)
    (hR : (d : R) = 0) : (plane d hd).similitudePoints R = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun _ ↦ (mem_similitudePoints_int_iff _).mpr fun _ _ ↦ by
    simp [baseChange_plane_eq_zero hd hR]

/-- The multiplier is not determined by the automorphism over `𝔽₅`: for the form of weight `5` the
identity has two distinct multipliers. This is the example in Lan's errata to Definition 1.2.1.5.
Compare `SymplecticOLattice.similitudeMultiplier_unique`, which assumes flatness. -/
theorem exists_ne_mem_similitudePoints_plane_five :
    ∃ r r' : (ZMod 5)ˣ, r ≠ r' ∧ (1, r) ∈ (plane 5 (by decide)).similitudePoints (ZMod 5) ∧
      (1, r') ∈ (plane 5 (by decide)).similitudePoints (ZMod 5) := by
  rw [similitudePoints_plane_eq_top _ (by decide)]
  exact ⟨1, ⟨2, 3, by decide, by decide⟩, by decide, Subgroup.mem_top _, Subgroup.mem_top _⟩

/-! ### An automorphism in rank four which is not a similitude -/

/-- **In rank four an automorphism need not be a similitude**: on the sum of two principal planes,
over `ℚ`, `diag(2, 1, 1, 1)` scales `⟨e₁, f₁⟩` by `2` and `⟨e₂, f₂⟩` by `1`. -/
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
