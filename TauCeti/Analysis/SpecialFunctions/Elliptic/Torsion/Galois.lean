/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.GaloisConjugate
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic

/-!
# Galois conjugates of division values of `℘`

Let `Λ = ℤ ω₁ + ℤ ω₂` be a period lattice and `σ` a ring endomorphism of `ℂ`; it need not be
continuous. If `σ` fixes the invariants `g₂` and `g₃` of `Λ`, then the Weierstrass curve
`E_Λ : y² = x³ - (g₂ / 4) x - g₃ / 4` is defined over the fixed field of `σ`, and `σ` acts on its
complex points coordinatewise. This action is additive and injective, so on the `N`-torsion
`E_Λ[N] ≅ (ℤ/Nℤ)²`, whose coordinates are the division points `(a₀ ω₁ + a₁ ω₂) / N`
(`PeriodPair.torsionEquivCoordinates`), it is given by a matrix `γ ∈ GL(2, ℤ/Nℤ)`:

`σ(℘(z_a)) = ℘(z_{a γ})` and `σ(℘'(z_a)) = ℘'(z_{a γ})`, where `z_a = (a₀ ω₁ + a₁ ω₂) / N`.

If moreover `σ` fixes a complex multiplication `α` of `Λ`, then the action of `σ` on points
commutes with the endomorphism `[α]` of `E_Λ`, because `[α]` is defined over the fixed field of
`σ` and `α` (`WeierstrassCurve.pointMap_periodLatticeEquivHom_map`). On division points `[α]`
acts by the reduction modulo `N` of the integer matrix of `α` in the basis `(ω₁, ω₂)`, so `γ`
commutes with that matrix (`PeriodPair.exists_forall_map_weierstrassP_div_eq`). This is the input
of the main theorem of complex multiplication on torsion points: for the lattice of an imaginary
quadratic order, the matrices commuting with the matrix of a generator are the multiplication
matrices of the residue units of the order.

Only `j(Λ)` is an invariant of the homothety class of `Λ`. The Weber function
`g₂ g₃ / (g₂³ - 27 g₃²) · ℘`, of weight zero, is homothety invariant, and when `σ` fixes `j(Λ)` it
acts on its division values through such a matrix `γ`
(`PeriodPair.exists_forall_map_mul_weierstrassP_div_eq`): if `g₂ g₃ ≠ 0`, a rescaling of `Λ` makes
`g₂ = g₃ = 27 j / (j - 1728)`, which `σ` fixes, and if `g₂ g₃ = 0` the Weber values vanish.

## Main results

* `PeriodPair.exists_forall_map_weierstrassP_div_eq`: for `σ` fixing `g₂` and `g₃`, the Galois
  action on the division values of `℘` and `℘'` is a matrix commuting with every complex
  multiplication fixed by `σ`.
* `PeriodPair.exists_forall_map_mul_weierstrassP_div_eq`: the same for the Weber function, for
  `σ` fixing the `j`-invariant.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §II.2 and §II.5.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §§4.4 and 5.1 (the Weber function).
-/

public noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.Isogeny Matrix

namespace PeriodPair

variable (L : PeriodPair) (σ : ℂ →+* ℂ)

/-- The Weierstrass curve of `L` over the fixed field of `σ`, when `σ` fixes `g₂` and `g₃`. -/
private def fixedCurve (h₂ : σ L.g₂ = L.g₂) (h₃ : σ L.g₃ = L.g₃) :
    WeierstrassCurve (σ.eqLocusField (RingHom.id ℂ)) where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := ⟨-(L.g₂ / 4), by simp [h₂, map_ofNat]⟩
  a₆ := ⟨-(L.g₃ / 4), by simp [h₃, map_ofNat]⟩

private theorem baseChange_fixedCurve (h₂ : σ L.g₂ = L.g₂) (h₃ : σ L.g₃ = L.g₃) :
    (L.fixedCurve σ h₂ h₃)⁄ℂ = L.weierstrassCurve := by
  ext <;> simp [fixedCurve] <;> rfl

private theorem isElliptic_fixedCurve (h₂ : σ L.g₂ = L.g₂) (h₃ : σ L.g₃ = L.g₃) :
    (L.fixedCurve σ h₂ h₃).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  intro h
  apply L.weierstrassCurve_Δ_ne_zero
  rw [← L.baseChange_fixedCurve σ h₂ h₃]
  exact (map_Δ (L.fixedCurve σ h₂ h₃) (algebraMap _ ℂ)).trans (by rw [h, map_zero])

/-- `σ` as an algebra homomorphism over its fixed field. -/
private def fixedAlgHom : ℂ →ₐ[σ.eqLocusField (RingHom.id ℂ)] ℂ :=
  { σ with commutes' := fun r ↦ r.property }

/-- Transport of the endomorphism of a multiplier along an equality with the curve of `L`. -/
private theorem cast_pointMap_periodLatticeEquivHom {E : WeierstrassCurve ℂ} [E.IsElliptic]
    (hE : E = L.weierstrassCurve) (α : E.periodLattice.leftOrder)
    (hα : (α : ℂ) ∈ L.lattice.leftOrder) (P : E.toAffine.Point) :
    AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point) hE
        ((E.periodLatticeEquivHom α).pointMap P) =
      (L.leftOrderEquivHom ⟨α, hα⟩).pointMap
        (AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point) hE P) := by
  subst hE
  have h : L.weierstrassCurve.periodLatticeEquivHom α = L.leftOrderEquivHom ⟨α, hα⟩ :=
    L.weierstrassCurve.endomorphism_ext (by simp)
  rw [h]
  rfl

/-- **The coordinatewise action of `σ` on `E_Λ(ℂ)`.** If `σ` fixes `g₂` and `g₃`, applying `σ` to
the coordinates of points is an injective additive endomorphism of `E_Λ(ℂ)` which commutes with
the endomorphism of every multiplier of `Λ` fixed by `σ`. -/
private theorem exists_pointHom (h₂ : σ L.g₂ = L.g₂) (h₃ : σ L.g₃ = L.g₃) :
    ∃ Φ : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point,
      Function.Injective Φ ∧
      (∀ {x y : ℂ} (h : L.weierstrassCurve.toAffine.Nonsingular x y),
        ∃ h' : L.weierstrassCurve.toAffine.Nonsingular (σ x) (σ y),
          Φ (.some x y h) = .some _ _ h') ∧
      ∀ α : L.lattice.leftOrder, σ α = α → ∀ P,
        Φ ((L.leftOrderEquivHom α).pointMap P) = (L.leftOrderEquivHom α).pointMap (Φ P) := by
  have := L.isElliptic_fixedCurve σ h₂ h₃
  have hW := L.baseChange_fixedCurve σ h₂ h₃
  set W := L.fixedCurve σ h₂ h₃
  set e := AddEquiv.cast (M := fun V : WeierstrassCurve ℂ ↦ V.toAffine.Point) hW
  set σ' := fixedAlgHom σ
  have hΦ (P : (W⁄ℂ).toAffine.Point) :
      (e.toAddMonoidHom.comp ((Point.map σ').comp e.symm.toAddMonoidHom)) (e P) =
        e (Point.map σ' P) := by
    simp
  refine ⟨e.toAddMonoidHom.comp ((Point.map σ').comp e.symm.toAddMonoidHom),
    e.injective.comp ((Point.map_injective σ').comp e.symm.injective), ?_, ?_⟩
  · intro x y h
    have h₁ : (W⁄ℂ).toAffine.Nonsingular x y := hW ▸ h
    have h₁' : (W⁄ℂ).toAffine.Nonsingular (σ' x) (σ' y) :=
      (W.toAffine.baseChange_nonsingular (A := ℂ) σ'.injective x y).mpr h₁
    have he : Point.some x y h = e (.some x y h₁) := (Affine.Point.cast_some hW h₁).symm
    refine ⟨hW ▸ h₁', ?_⟩
    rw [he, hΦ, Point.map_some]
    exact Affine.Point.cast_some hW h₁'
  · intro α hσα P
    have hα' : (α : ℂ) ∈ (W⁄ℂ).periodLattice.leftOrder := by
      rw [periodLattice_eq_iff.mpr ⟨1, rfl, by rw [one_smul, hW]⟩]
      exact α.property
    have key (P : (W⁄ℂ).toAffine.Point) :
        e (((W⁄ℂ).periodLatticeEquivHom ⟨α, hα'⟩).pointMap P) =
          (L.leftOrderEquivHom α).pointMap (e P) :=
      L.cast_pointMap_periodLatticeEquivHom hW ⟨α, hα'⟩ α.property P
    obtain ⟨P, rfl⟩ := e.surjective P
    rw [← key, hΦ, hΦ, ← key]
    exact congrArg e (pointMap_periodLatticeEquivHom_map W σ' ⟨α, hα'⟩ hσα P).symm

variable (N : ℕ) [NeZero N]

/-- An injective additive endomorphism of `E_Λ(ℂ)` acts on the `N`-division points, in the
coordinates `PeriodPair.torsionEquivCoordinates`, through a matrix `γ ∈ GL(2, ℤ/Nℤ)`. -/
private theorem exists_gl_forall_torsionEquivCoordinates_symm
    (Φ : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point)
    (hinj : Function.Injective Φ) :
    ∃ γ : GL (Fin 2) (ZMod N), ∀ a : Fin 2 → ZMod N,
      ((L.torsionEquivCoordinates N).symm (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) :
        L.weierstrassCurve.toAffine.Point) = Φ ((L.torsionEquivCoordinates N).symm a) := by
  set c := L.torsionEquivCoordinates N
  have hmem (a : Fin 2 → ZMod N) :
      Φ (c.symm a : L.weierstrassCurve.toAffine.Point) ∈
        AddSubgroup.torsionBy L.weierstrassCurve.toAffine.Point (N : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
      AddSubgroup.torsionBy.nsmul_iff.mp (c.symm a).property, map_zero]
  -- the action of `Φ` on the `N`-torsion, in coordinates
  let T : (Fin 2 → ZMod N) →+ (Fin 2 → ZMod N) :=
    { toFun a := c ⟨Φ (c.symm a), hmem a⟩
      map_zero' := by
        rw [← c.map_zero]
        congr 1
        ext
        simp
      map_add' a b := by
        rw [← map_add]
        congr 1
        ext
        simp }
  have hTa (a : Fin 2 → ZMod N) : T a = c ⟨Φ (c.symm a), hmem a⟩ := rfl
  have hT (a : Fin 2 → ZMod N) :
      (c.symm (T a) : L.weierstrassCurve.toAffine.Point) = Φ (c.symm a) := by
    rw [hTa, LinearEquiv.symm_apply_apply]
  have hTinj : Function.Injective T := by
    intro a b hab
    apply c.symm.injective
    apply Subtype.ext
    apply hinj
    rw [← hT, ← hT, hab]
  -- `T` is `ℤ/Nℤ`-linear, so it is right multiplication by a matrix, invertible as `T` is bijective
  set A := (LinearMap.toMatrix' (T.toZModLinearMap N))ᵀ
  have hA (a : Fin 2 → ZMod N) : a ᵥ* A = T a := by
    rw [vecMul_transpose, LinearMap.toMatrix'_mulVec, AddMonoidHom.coe_toZModLinearMap]
  have hunit : IsUnit A := by
    rw [← vecMul_surjective_iff_isUnit]
    intro b
    obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp hTinj) b
    exact ⟨a, (hA a).trans ha⟩
  exact ⟨hunit.unit, fun a ↦ by rw [hunit.unit_spec, hA, hT]⟩

/-- A complex number `α` with `α ω₁, α ω₂ ∈ Λ` is a multiplier of `Λ`. -/
private theorem mem_leftOrder_of_mul_ω {α : ℂ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    (h₁ : α * L.ω₁ = A 0 0 * L.ω₁ + A 0 1 * L.ω₂) (h₂ : α * L.ω₂ = A 1 0 * L.ω₁ + A 1 1 * L.ω₂) :
    α ∈ L.lattice.leftOrder := by
  refine Submodule.mem_leftOrder_iff.mpr fun z hz ↦ ?_
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hz
  refine mem_lattice.mpr ⟨m * A 0 0 + n * A 1 0, m * A 0 1 + n * A 1 1, ?_⟩
  push_cast
  linear_combination -(m : ℂ) * h₁ - (n : ℂ) * h₂

/-- A multiplier `α` of `Λ` with integer matrix `A` in the basis `(ω₁, ω₂)` acts on the
`N`-division points by the reduction of `A` modulo `N`. -/
private theorem pointMap_leftOrderEquivHom_torsionEquivCoordinates_symm {α : ℂ}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hα : α ∈ L.lattice.leftOrder)
    (h₁ : α * L.ω₁ = A 0 0 * L.ω₁ + A 0 1 * L.ω₂) (h₂ : α * L.ω₂ = A 1 0 * L.ω₁ + A 1 1 * L.ω₂)
    (a : Fin 2 → ZMod N) :
    (L.leftOrderEquivHom ⟨α, hα⟩).pointMap
        ((L.torsionEquivCoordinates N).symm a : L.weierstrassCurve.toAffine.Point) =
      (L.torsionEquivCoordinates N).symm (a ᵥ* A.map (Int.castRingHom (ZMod N))) := by
  rw [coe_torsionEquivCoordinates_symm, coe_torsionEquivCoordinates_symm,
    pointMap_leftOrderEquivHom_weierstrassPoint]
  have hz : α * (((a 0).val * L.ω₁ + (a 1).val * L.ω₂) / N) =
      ((((a 0).val * A 0 0 + (a 1).val * A 1 0 : ℤ) : ℂ) * L.ω₁ +
        (((a 0).val * A 0 1 + (a 1).val * A 1 1 : ℤ) : ℂ) * L.ω₂) / N := by
    push_cast
    linear_combination ((a 0).val / N : ℂ) * h₁ + ((a 1).val / N : ℂ) * h₂
  set b := a ᵥ* A.map (Int.castRingHom (ZMod N))
  have hb : ((b 0).val * L.ω₁ + (b 1).val * L.ω₂) / (N : ℂ) =
      ((((b 0).val : ℤ) : ℂ) * L.ω₁ + (((b 1).val : ℤ) : ℂ) * L.ω₂) / N := by
    push_cast
    rfl
  rw [hz, hb]
  apply L.weierstrassPoint_div_eq_of_intCast_eq <;>
    simp [b, vecMul, dotProduct, Fin.sum_univ_two]

/-- **Galois conjugation of division values of `℘`.** Let `σ` be a ring endomorphism of `ℂ` fixing
the invariants `g₂` and `g₃` of a period lattice `Λ = ℤ ω₁ + ℤ ω₂`, and write
`z_a = (a₀ ω₁ + a₁ ω₂) / N` for `a ∈ (ℤ/Nℤ)²`. There is `γ ∈ GL(2, ℤ/Nℤ)` with
`σ(℘(z_a)) = ℘(z_{a γ})` and `σ(℘'(z_a)) = ℘'(z_{a γ})` for every `a ≠ 0`. Moreover `γ` commutes
with the reduction modulo `N` of the integer matrix `A` of every multiplier `α` of `Λ` fixed by
`σ`, where `α ω₁ = A₀₀ ω₁ + A₀₁ ω₂` and `α ω₂ = A₁₀ ω₁ + A₁₁ ω₂`. -/
theorem exists_forall_map_weierstrassP_div_eq (h₂ : σ L.g₂ = L.g₂) (h₃ : σ L.g₃ = L.g₃) :
    ∃ γ : GL (Fin 2) (ZMod N),
      (∀ a : Fin 2 → ZMod N, a ≠ 0 →
        σ (℘[L] (((a 0).val * L.ω₁ + (a 1).val * L.ω₂) / N)) =
            ℘[L] ((((a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) 0).val * L.ω₁ +
              ((a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) 1).val * L.ω₂) / N) ∧
          σ (℘'[L] (((a 0).val * L.ω₁ + (a 1).val * L.ω₂) / N)) =
            ℘'[L] ((((a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) 0).val * L.ω₁ +
              ((a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) 1).val * L.ω₂) / N)) ∧
      ∀ {α : ℂ} {A : Matrix (Fin 2) (Fin 2) ℤ}, σ α = α →
        α * L.ω₁ = A 0 0 * L.ω₁ + A 0 1 * L.ω₂ → α * L.ω₂ = A 1 0 * L.ω₁ + A 1 1 * L.ω₂ →
          Commute (γ : Matrix (Fin 2) (Fin 2) (ZMod N)) (A.map (Int.castRingHom (ZMod N))) := by
  obtain ⟨Φ, hinj, hcoord, hcomm⟩ := L.exists_pointHom σ h₂ h₃
  obtain ⟨γ, hγ⟩ := L.exists_gl_forall_torsionEquivCoordinates_symm N Φ hinj
  set c := L.torsionEquivCoordinates N
  refine ⟨γ, fun a ha ↦ ?_, fun {α A} hσα h₁ h₂' ↦ ?_⟩
  · -- `σ` sends the point `(℘(z_a), ℘'(z_a) / 2)` to the point of `z_{a γ}`
    have hza : ((a 0).val * L.ω₁ + (a 1).val * L.ω₂) / N ∉ L.lattice :=
      (L.val_mul_ω₁_add_val_mul_ω₂_div_mem_lattice_iff a).not.mpr ha
    have h := hγ a
    rw [coe_torsionEquivCoordinates_symm, coe_torsionEquivCoordinates_symm,
      L.weierstrassPoint_of_notMem hza] at h
    obtain ⟨h', hΦa⟩ := hcoord (L.nonsingular_weierstrassP hza)
    rw [hΦa] at h
    set b := a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))
    have hzb : (((b 0).val * L.ω₁ + (b 1).val * L.ω₂) / N) ∉ L.lattice := by
      intro hm
      rw [L.weierstrassPoint_of_mem hm] at h
      exact Point.some_ne_zero h' h.symm
    rw [L.weierstrassPoint_of_notMem hzb, Point.some.injEq] at h
    refine ⟨h.1.symm, ?_⟩
    have h2 := h.2
    rw [map_div₀, map_ofNat] at h2
    exact (div_left_inj₀ two_ne_zero).mp h2.symm
  · -- `σ` commutes with `[α]`, which acts on division points by `A`
    have hα := L.mem_leftOrder_of_mul_ω h₁ h₂'
    set Ā := A.map (Int.castRingHom (ZMod N))
    have hαP := L.pointMap_leftOrderEquivHom_torsionEquivCoordinates_symm N hα h₁ h₂'
    have hmul (a : Fin 2 → ZMod N) : a ᵥ* Ā ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N)) =
        a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N)) ᵥ* Ā := by
      apply c.symm.injective
      apply Subtype.ext
      rw [hγ, ← hαP, hcomm ⟨α, hα⟩ hσα, ← hγ, hαP]
    refine (ext_iff_vecMul.mpr fun a ↦ ?_).symm
    rw [← vecMul_vecMul, ← vecMul_vecMul, hmul]

/-- A lattice with `g₂ g₃ ≠ 0` is homothetic to one with `g₂ = g₃ = g₂³ / g₃²`. -/
private theorem exists_smul_g₂_eq_and_g₃_eq (hg₂ : L.g₂ ≠ 0) (hg₃ : L.g₃ ≠ 0) :
    ∃ c : ℂˣ, (c • L).g₂ = L.g₂ ^ 3 / L.g₃ ^ 2 ∧ (c • L).g₃ = L.g₂ ^ 3 / L.g₃ ^ 2 := by
  -- rescale by `c` with `c² = g₃ / g₂`
  set c := (L.g₃ / L.g₂) ^ (2⁻¹ : ℂ)
  have hc : c ^ 2 = L.g₃ / L.g₂ := Complex.cpow_ofNat_inv_pow _ 2
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hc
    exact div_ne_zero hg₃ hg₂ hc.symm
  have hc4 : c ^ 4 = (L.g₃ / L.g₂) ^ 2 := by rw [← hc]; ring
  have hc6 : c ^ 6 = (L.g₃ / L.g₂) ^ 3 := by rw [← hc]; ring
  refine ⟨Units.mk0 c hc0, ?_, ?_⟩
  · rw [g₂_smul, Units.val_mk0, hc4]
    field_simp
  · rw [g₃_smul, Units.val_mk0, hc6]
    field_simp

/-- If `σ` fixes the `j`-invariant `1728 g₂³ / (g₂³ - 27 g₃²)` of a lattice with `g₃ ≠ 0`, it fixes
`g₂³ / g₃² = 27 j / (j - 1728)`. -/
private theorem map_g₂_pow_three_div_g₃_sq (hg₃ : L.g₃ ≠ 0)
    (hj : σ L.weierstrassCurve.j = L.weierstrassCurve.j) :
    σ (L.g₂ ^ 3 / L.g₃ ^ 2) = L.g₂ ^ 3 / L.g₃ ^ 2 := by
  have hΔ : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
    rw [← L.weierstrassCurve_Δ]
    exact L.weierstrassCurve_Δ_ne_zero
  have hΔ' : L.g₂ ^ 3 - L.g₃ ^ 2 * 27 ≠ 0 := by rwa [mul_comm]
  have hjsub : L.weierstrassCurve.j - 1728 =
      1728 * 27 * L.g₃ ^ 2 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
    rw [L.weierstrassCurve_j]
    field_simp
    ring
  have hkj : L.g₂ ^ 3 / L.g₃ ^ 2 =
      27 * L.weierstrassCurve.j / (L.weierstrassCurve.j - 1728) := by
    rw [hjsub, L.weierstrassCurve_j]
    field_simp
  rw [hkj, map_div₀, map_mul, map_sub, hj, map_ofNat, map_ofNat]

/-- The Weber function `g₂ g₃ / (g₂³ - 27 g₃²) · ℘` is unchanged when the lattice and the
argument are scaled together. -/
private theorem g₂_mul_g₃_div_mul_weierstrassP_smul (c : ℂˣ) (z : ℂ) :
    (c • L).g₂ * (c • L).g₃ / ((c • L).g₂ ^ 3 - 27 * (c • L).g₃ ^ 2) * ℘[c • L] (c * z) =
      L.g₂ * L.g₃ / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) * ℘[L] z := by
  have hΔ : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
    rw [← L.weierstrassCurve_Δ]
    exact L.weierstrassCurve_Δ_ne_zero
  have hc := c.ne_zero
  have hΔc : (c • L).g₂ ^ 3 - 27 * (c • L).g₃ ^ 2 = (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) / (c : ℂ) ^ 12 := by
    rw [g₂_smul, g₃_smul]
    field_simp
  rw [hΔc, weierstrassP_smul, g₂_smul, g₃_smul]
  field_simp

/-- **Galois conjugation of division values of the Weber function.** Let `σ` be a ring
endomorphism of `ℂ` fixing the `j`-invariant of a period lattice `Λ = ℤ ω₁ + ℤ ω₂`, and write
`z_a = (a₀ ω₁ + a₁ ω₂) / N` for `a ∈ (ℤ/Nℤ)²`. The Weber function
`h(z) = g₂ g₃ / (g₂³ - 27 g₃²) · ℘(z)` depends only on the homothety class of `(Λ, z)`, and there
is `γ ∈ GL(2, ℤ/Nℤ)` with `σ(h(z_a)) = h(z_{a γ})` for every `a ≠ 0`. Moreover `γ` commutes with
the reduction modulo `N` of the integer matrix `A` of every multiplier `α` of `Λ` fixed by `σ`,
where `α ω₁ = A₀₀ ω₁ + A₀₁ ω₂` and `α ω₂ = A₁₀ ω₁ + A₁₁ ω₂`. -/
theorem exists_forall_map_mul_weierstrassP_div_eq
    (hj : σ L.weierstrassCurve.j = L.weierstrassCurve.j) :
    ∃ γ : GL (Fin 2) (ZMod N),
      (∀ a : Fin 2 → ZMod N, a ≠ 0 →
        σ (L.g₂ * L.g₃ / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) *
            ℘[L] (((a 0).val * L.ω₁ + (a 1).val * L.ω₂) / N)) =
          L.g₂ * L.g₃ / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) *
            ℘[L] ((((a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) 0).val * L.ω₁ +
              ((a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) 1).val * L.ω₂) / N)) ∧
      ∀ {α : ℂ} {A : Matrix (Fin 2) (Fin 2) ℤ}, σ α = α →
        α * L.ω₁ = A 0 0 * L.ω₁ + A 0 1 * L.ω₂ → α * L.ω₂ = A 1 0 * L.ω₁ + A 1 1 * L.ω₂ →
          Commute (γ : Matrix (Fin 2) (Fin 2) (ZMod N)) (A.map (Int.castRingHom (ZMod N))) := by
  by_cases h0 : L.g₂ * L.g₃ = 0
  · -- the Weber values all vanish
    refine ⟨1, fun a _ ↦ ?_, fun _ _ _ ↦ Commute.one_left _⟩
    rw [h0, zero_div, zero_mul, zero_mul, map_zero]
  -- rescale `Λ` to `Λ' = c Λ` with `g₂ = g₃ = g₂³ / g₃²`, which `σ` fixes
  obtain ⟨c, hc₂, hc₃⟩ := L.exists_smul_g₂_eq_and_g₃_eq (left_ne_zero_of_mul h0)
    (right_ne_zero_of_mul h0)
  have hσk := L.map_g₂_pow_three_div_g₃_sq σ (right_ne_zero_of_mul h0) hj
  obtain ⟨γ, hγ, hcomm⟩ :=
    (c • L).exists_forall_map_weierstrassP_div_eq σ N (hc₂ ▸ hσk) (hc₃ ▸ hσk)
  have hσw : σ ((c • L).g₂ * (c • L).g₃ / ((c • L).g₂ ^ 3 - 27 * (c • L).g₃ ^ 2)) =
      (c • L).g₂ * (c • L).g₃ / ((c • L).g₂ ^ 3 - 27 * (c • L).g₃ ^ 2) := by
    simp only [hc₂, hc₃, map_div₀, map_mul, map_sub, map_pow, map_ofNat, hσk]
  have hdiv (a : Fin 2 → ZMod N) :
      ((a 0).val * (c • L).ω₁ + (a 1).val * (c • L).ω₂) / N =
        c * (((a 0).val * L.ω₁ + (a 1).val * L.ω₂) / N) := by
    rw [smul_ω₁, smul_ω₂]
    ring
  refine ⟨γ, fun a ha ↦ ?_, fun {α A} hσα h₁ h₂ ↦ hcomm hσα ?_ ?_⟩
  · have h := (hγ a ha).1
    rw [hdiv, hdiv] at h
    rw [← L.g₂_mul_g₃_div_mul_weierstrassP_smul c, ← L.g₂_mul_g₃_div_mul_weierstrassP_smul c,
      map_mul, hσw, h]
  · rw [smul_ω₁, smul_ω₂]
    linear_combination (c : ℂ) * h₁
  · rw [smul_ω₁, smul_ω₂]
    linear_combination (c : ℂ) * h₂

end PeriodPair
