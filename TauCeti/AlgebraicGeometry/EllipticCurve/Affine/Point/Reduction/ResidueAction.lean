/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
-- Proof-only: a map acting on residues through ring maps keeps the maximal ideal and the poles.
import TauCeti.RingTheory.Valuation.ResidueAction
-- Proof-only: an integer that is not zero in the residue field has valuation one.
import TauCeti.RingTheory.Valuation.ResidueCharacteristic
-- Proof-only: transport of points along an equality of curves keeps their coordinates.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
-- Proof-only: there are at most `N ^ 2` points of order dividing `N`, and `N ^ 2` over a separably
-- closed field.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# Reduction of points intertwines endomorphisms acting on residues

Let `W` be a Weierstrass curve over a field `K`, and let `L` be an extension of `K` with a
valuation `v`, valuation ring `O` and residue field `k`, over which `W` has an integral model whose
reduction is the base change of a curve `C` over a ring `R`. Let `ψ : k → Ω` be an embedding into
a field and `σ` an `R`-algebra endomorphism of `Ω`. A `K`-algebra endomorphism `τ` of `L` *acts on
residues through `σ`* if it preserves `O` and `ψ (res (τ x)) = σ (ψ (res x))` there. Then `τ`
preserves the points `E₀(L)` with nonsingular reduction, and reduction followed by `ψ` carries `τ`
to `σ` applied to the coordinates of the points of `C` over `Ω`:

`ψ (red (τ P)) = σ (ψ (red P))`.

For `L / K` Galois and `Ω` an algebraic closure of the residue field of `K`, this compares the
action of the decomposition group of `v` on `W(L)` with the action of the absolute Galois group of
that residue field on the reduced curve. A Frobenius element is the case `Ω = k`, `ψ = id` and
`σ = Fr` (`TauCeti/AlgebraicGeometry/EllipticCurve/Affine/Point/Frobenius/Reduction.lean`).

On the `N`-torsion the composite of reduction and `ψ` is the map
`WeierstrassCurve.torsionSpecialization` from `W[N](L)` to `C[N](Ω)`. For `L` separably closed and
`N` invertible in the residue field it is an isomorphism (Silverman VII.3.1).

## Main definitions

* `WeierstrassCurve.torsionSpecialization`: reduction at `v` followed by `ψ`, on the `N`-torsion.

## Main results

* `WeierstrassCurve.Affine.Point.map_mem_nonsingularReduction_of_residue`: an endomorphism acting
  on residues preserves the points with nonsingular reduction.
* `WeierstrassCurve.Affine.Point.map_cast_nonsingularReductionHom_map_of_residue` and, at good
  reduction, `WeierstrassCurve.Affine.Point.map_cast_reductionHom_map_of_residue`: reduction
  carries an endomorphism acting on residues through `σ` to `σ` on the points of the reduced curve.
* `WeierstrassCurve.torsionSpecialization_injective`: specialization is injective on `N`-torsion,
  for `N` invertible in the residue field.
* `WeierstrassCurve.torsionSpecialization_bijective_of_natCard` and
  `WeierstrassCurve.torsionSpecialization_bijective`: it is bijective if `W(L)` has `N ^ 2` points
  of order dividing `N`, as it does for `L` separably closed.
* `WeierstrassCurve.torsionSpecialization_torsionGaloisAction`: specialization is equivariant along
  compatible automorphisms.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], VII.2 and VII.3.1.
-/

public section

open IsLocalRing

namespace WeierstrassCurve.Affine.Point

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation L Γ₀) {W : WeierstrassCurve K} [IsIntegral v.valuationSubring (W⁄L)]
  [DecidableEq L] [DecidableEq (ResidueField v.valuationSubring)]

variable {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R (ResidueField v.valuationSubring)]
  [Algebra R Ω] [DecidableEq Ω] {C : WeierstrassCurve R}
  {ψ : ResidueField v.valuationSubring →ₐ[R] Ω} {σ : Ω →ₐ[R] Ω}

omit [DecidableEq (ResidueField v.valuationSubring)] [DecidableEq Ω] in
/-- **An endomorphism acting on residues preserves nonsingular reduction.** Let the reduced curve
of `W` at `v` be the base change of a curve `C` over `R`, and let `τ` be a `K`-algebra endomorphism
of `L` that preserves the valuation ring of `v` and satisfies `ψ (res (τ x)) = σ (ψ (res x))`
there, for an embedding `ψ` of the residue field into a field `Ω` and an `R`-algebra endomorphism
`σ` of `Ω`. If `P` lies in `E₀(L)`, so does `τ P`. -/
theorem map_mem_nonsingularReduction_of_residue
    (hC : (integralModel v.valuationSubring (W⁄L)).map (residue v.valuationSubring) =
      C.baseChange (ResidueField v.valuationSubring))
    {τ : L →ₐ[K] L} (hτ : ∀ x (hx : v x ≤ 1), ∃ hτx : v (τ x) ≤ 1,
      ψ (residue v.valuationSubring ⟨τ x, (v.mem_valuationSubring_iff _).mpr hτx⟩) =
        σ (ψ (residue v.valuationSubring ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩)))
    {P : (W⁄L).toAffine.Point} (hP : P ∈ (W⁄L).toAffine.nonsingularReduction v) :
    map τ P ∈ (W⁄L).toAffine.nonsingularReduction v := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (W⁄L).toAffine.nonsingularReduction v |>.zero_mem
  rw [map_some]
  by_cases hx : v x ≤ 1
  · obtain ⟨hτx, hx'⟩ := hτ x hx
    obtain ⟨hτy, hy'⟩ := hτ y (valuation_y_le_one_of_valuation_x_le_one v h.left hx)
    rw [some_mem_nonsingularReduction_iff v h hx, hC] at hP
    -- the residues of `τ P` are nonsingular on `C` exactly when their images under `ψ` are, and
    -- those are the images under `σ` of the images under `ψ` of the residues of `P`
    rw [some_mem_nonsingularReduction_iff v _ hτx, hC,
      ← C.toAffine.baseChange_nonsingular ψ.injective, hx', hy',
      C.toAffine.baseChange_nonsingular σ.injective, C.toAffine.baseChange_nonsingular ψ.injective]
    exact hP
  · exact mem_nonsingularReduction_of_one_lt v (by
      rw [xCoord_some]
      exact v.one_lt_map_of_forall_lt_one (fun _ ↦ v.map_lt_one_of_residue ψ hτ) (not_le.mp hx))

/-- **Reduction carries an endomorphism acting on residues to its action on the reduced curve.**
Let the reduced curve of `W` at `v` be the base change of a curve `C` over `R`, and let `τ` be a
`K`-algebra endomorphism of `L` that preserves the valuation ring of `v` and satisfies
`ψ (res (τ x)) = σ (ψ (res x))` there, for an embedding `ψ` of the residue field into a field `Ω`
and an `R`-algebra endomorphism `σ` of `Ω`. Then for every point `P` with nonsingular reduction,
the image under `ψ` of the reduction of `τ P` is the image under `σ` of the image under `ψ` of the
reduction of `P`, on the points of `C` over `Ω`. -/
theorem map_cast_nonsingularReductionHom_map_of_residue
    (hC : (integralModel v.valuationSubring (W⁄L)).map (residue v.valuationSubring) =
      C.baseChange (ResidueField v.valuationSubring))
    {τ : L →ₐ[K] L} (hτ : ∀ x (hx : v x ≤ 1), ∃ hτx : v (τ x) ≤ 1,
      ψ (residue v.valuationSubring ⟨τ x, (v.mem_valuationSubring_iff _).mpr hτx⟩) =
        σ (ψ (residue v.valuationSubring ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩)))
    (P : (W⁄L).toAffine.nonsingularReduction v) :
    map ψ (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hC
        ((W⁄L).toAffine.nonsingularReductionHom v
          ⟨map τ P, map_mem_nonsingularReduction_of_residue v hC hτ P.property⟩)) =
      map σ (map ψ (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hC
        ((W⁄L).toAffine.nonsingularReductionHom v P))) := by
  obtain ⟨_ | ⟨x, y, h⟩, hP⟩ := P
  · have e₁ : (⟨map τ .zero, map_mem_nonsingularReduction_of_residue v hC hτ hP⟩ :
        (W⁄L).toAffine.nonsingularReduction v) = 0 := Subtype.ext (map_zero τ)
    have e₂ : (⟨.zero, hP⟩ : (W⁄L).toAffine.nonsingularReduction v) = 0 := rfl
    rw [e₁, e₂]
    simp only [_root_.map_zero]
  by_cases hx : v x ≤ 1
  · obtain ⟨hτx, hx'⟩ := hτ x hx
    obtain ⟨_, hy'⟩ := hτ y (valuation_y_le_one_of_valuation_x_le_one v h.left hx)
    have hτh := (W.toAffine.baseChange_nonsingular τ.injective x y).mpr h
    have hP' := (some_mem_nonsingularReduction_iff v h hx).mp hP
    have hτP' := (some_mem_nonsingularReduction_iff v hτh hτx).mp
      (map_mem_nonsingularReduction_of_residue v hC hτ hP)
    simp only [map_some]
    rw [nonsingularReductionHom_some_of_valuation_le_one v hτh hτx hτP',
      nonsingularReductionHom_some_of_valuation_le_one v h hx hP', AddEquiv.cast_apply,
      AddEquiv.cast_apply, cast_some hC, cast_some hC, map_some, map_some, map_some]
    simp only [hx', hy']
  · -- a point with a pole reduces to the point at infinity, and so does its image under `τ`
    have hx₁ : 1 < v x := not_le.mp hx
    have hτx := v.one_lt_map_of_forall_lt_one (fun _ ↦ v.map_lt_one_of_residue ψ hτ) hx₁
    have e₁ : (W⁄L).toAffine.nonsingularReductionHom v
        ⟨map τ (some x y h), map_mem_nonsingularReduction_of_residue v hC hτ hP⟩ = 0 :=
      (nonsingularReductionHom_eq_zero_iff v _).mpr
        (.inr (by simpa [map_some, xCoord_some] using hτx))
    have e₂ : (W⁄L).toAffine.nonsingularReductionHom v ⟨some x y h, hP⟩ = 0 :=
      (nonsingularReductionHom_eq_zero_iff v _).mpr (.inr (by simpa [xCoord_some] using hx₁))
    rw [e₁, e₂]
    simp only [_root_.map_zero]

/-- **Reduction carries an endomorphism acting on residues to its action on the reduced curve**,
at good reduction. Let `W` have good reduction at `v`, with reduced curve the base change of a
curve `C` over `R`, and let `τ` be a `K`-algebra endomorphism of `L` that preserves the valuation
ring of `v` and satisfies `ψ (res (τ x)) = σ (ψ (res x))` there, for an embedding `ψ` of the
residue field into a field `Ω` and an `R`-algebra endomorphism `σ` of `Ω`. Then the image under
`ψ` of the reduction of `τ P` is the image under `σ` of the image under `ψ` of the reduction of
`P`. -/
theorem map_cast_reductionHom_map_of_residue
    [(integralModel v.valuationSubring (W⁄L)).IsElliptic]
    (hC : (integralModel v.valuationSubring (W⁄L)).map (residue v.valuationSubring) =
      C.baseChange (ResidueField v.valuationSubring))
    {τ : L →ₐ[K] L} (hτ : ∀ x (hx : v x ≤ 1), ∃ hτx : v (τ x) ≤ 1,
      ψ (residue v.valuationSubring ⟨τ x, (v.mem_valuationSubring_iff _).mpr hτx⟩) =
        σ (ψ (residue v.valuationSubring ⟨x, (v.mem_valuationSubring_iff x).mpr hx⟩)))
    (P : (W⁄L).toAffine.Point) :
    map ψ (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hC (reductionHom v (map τ P))) =
      map σ (map ψ (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hC (reductionHom v P))) := by
  rw [reductionHom_apply v P (by simp), reductionHom_apply v _ (by simp)]
  exact map_cast_nonsingularReductionHom_map_of_residue v hC hτ ⟨P, by simp⟩

end WeierstrassCurve.Affine.Point

namespace WeierstrassCurve

/-! ### Specialization of torsion -/

section Specialization

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (W : WeierstrassCurve L)
  (v : Valuation L Γ₀) [IsIntegral v.valuationSubring W]
  [(integralModel v.valuationSubring W).IsElliptic]
  [DecidableEq L] [DecidableEq (ResidueField v.valuationSubring)]
  {k Ω : Type*} [CommRing k] [Field Ω] [Algebra k (ResidueField v.valuationSubring)]
  [Algebra k Ω] [DecidableEq Ω] {C : WeierstrassCurve k}
  (hC : (integralModel v.valuationSubring W).map (residue v.valuationSubring) =
    C.baseChange (ResidueField v.valuationSubring))
  (ψ : ResidueField v.valuationSubring →ₐ[k] Ω)

/-- **Specialization of torsion.** Let `W` over `L` have good reduction at a valuation `v`, with
reduced curve the base change of a curve `C` over a ring `k`, and let `ψ` be a `k`-embedding of the
residue field of `v` into `Ω`. This is the map `W[N](L) → C[N](Ω)` given by reduction at `v`
followed by `ψ`. -/
noncomputable def torsionSpecialization (N : ℤ) :
    AddSubgroup.torsionBy W.toAffine.Point N →+ AddSubgroup.torsionBy (C⁄Ω).toAffine.Point N :=
  -- `torsionReduction` is a map of `Submodule.torsionBy ℤ`, of which `AddSubgroup.torsionBy` is by
  -- definition the underlying additive subgroup
  (C.torsionBaseChange ψ N).comp <|
    ((AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hC).torsionByCongr N).toAddMonoidHom.comp <|
      W.torsionReduction v N

/-- Specialization is reduction on torsion, followed by the identification of the reduced curve with
the base change of `C` and by the map that `ψ` induces on torsion. -/
theorem torsionSpecialization_apply (N : ℤ) (P : AddSubgroup.torsionBy W.toAffine.Point N) :
    W.torsionSpecialization v hC ψ N P =
      C.torsionBaseChange ψ N ((AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hC).torsionByCongr N
        (W.torsionReduction v N P)) :=
  (rfl)

/-- The point underlying the specialization of a torsion point is the image under `ψ` of its
reduction. -/
@[simp]
theorem coe_torsionSpecialization_apply (N : ℤ)
    (P : AddSubgroup.torsionBy W.toAffine.Point N) :
    (W.torsionSpecialization v hC ψ N P : (C⁄Ω).toAffine.Point) =
      Affine.Point.map ψ (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hC
        (Affine.Point.reductionHom v (P : W.toAffine.Point))) := by
  rw [torsionSpecialization_apply, coe_torsionBaseChange_apply, AddEquiv.torsionByCongr_apply_coe]
  -- as in the definition, `Submodule.torsionBy ℤ` is read as `AddSubgroup.torsionBy`
  exact congrArg _ (congrArg _ (W.coe_torsionReduction_apply v N P))

/-- **Specialization is injective on `N`-torsion**, for `N` invertible in the residue field
(Silverman VII.3.1). -/
theorem torsionSpecialization_injective {N : ℤ} (hN : (N : ResidueField v.valuationSubring) ≠ 0) :
    Function.Injective (W.torsionSpecialization v hC ψ N) :=
  fun P Q h ↦ Subtype.ext <| Affine.Point.injOn_reductionHom_torsionBy_of_valuation_eq_one v
    (v.map_intCast_eq_one_of_residueField_intCast_ne_zero hN) P.property Q.property <|
      (AddEquiv.cast (M := fun V ↦ V.toAffine.Point) hC).injective <|
        Affine.Point.map_injective ψ <| by
          rw [← coe_torsionSpecialization_apply, h, coe_torsionSpecialization_apply]

/-- **Specialization is bijective on `N`-torsion once `W(L)` has `N²` points of order dividing
`N`**, for `N` invertible in the residue field. -/
theorem torsionSpecialization_bijective_of_natCard {N : ℤ}
    (hN : (N : ResidueField v.valuationSubring) ≠ 0)
    (hL : Nat.card (AddSubgroup.torsionBy W.toAffine.Point N) = N.natAbs ^ 2) :
    Function.Bijective (W.torsionSpecialization v hC ψ N) := by
  have : (C.baseChange (ResidueField v.valuationSubring)).IsElliptic := hC ▸ inferInstance
  have : (C⁄Ω).IsElliptic := C.map_baseChange ψ ▸ inferInstance
  have hN₀ : N ≠ 0 := fun h ↦ hN (by rw [h, Int.cast_zero])
  have := (C⁄Ω).finite_torsionBy hN₀
  exact (W.torsionSpecialization_injective v hC ψ hN).bijective_of_nat_card_le <|
    ((C⁄Ω).natCard_torsionBy_le_natAbs_sq hN₀).trans_eq hL.symm

/-- **Specialization is bijective on `N`-torsion** over a separably closed field, for `N`
invertible in the residue field (Silverman VII.3.1). -/
theorem torsionSpecialization_bijective [IsSepClosed L] {N : ℤ}
    (hN : (N : ResidueField v.valuationSubring) ≠ 0) :
    Function.Bijective (W.torsionSpecialization v hC ψ N) := by
  -- good reduction makes `W` itself elliptic
  have : W.IsElliptic := baseChange_integralModel_eq v.valuationSubring W ▸ inferInstance
  have hv := v.map_intCast_eq_one_of_residueField_intCast_ne_zero hN
  exact W.torsionSpecialization_bijective_of_natCard v hC ψ hN
    (W.natCard_torsionBy (v.ne_zero_iff.mp (hv ▸ one_ne_zero)))

end Specialization

section Galois

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
  (W : WeierstrassCurve K) (v : Valuation L Γ₀) [IsIntegral v.valuationSubring (W⁄L)]
  [(integralModel v.valuationSubring (W⁄L)).IsElliptic]
  [DecidableEq L] [DecidableEq (ResidueField v.valuationSubring)]
  {k Ω : Type*} [Field k] [Field Ω] [Algebra k (ResidueField v.valuationSubring)]
  [Algebra k Ω] [DecidableEq Ω] {C : WeierstrassCurve k}

/-- **Specialization is equivariant along compatible automorphisms.** Let `W` be a curve over a
subfield `K` of `L`. If `g ∈ Gal(L/K)` preserves the valuation ring of `v` and
`ψ (res (g x)) = σ (ψ (res x))` there, for `σ ∈ Gal(Ω/k)`, then specialization carries the action of
`g` to that of `σ`. -/
theorem torsionSpecialization_torsionGaloisAction
    (hC : (integralModel v.valuationSubring (W⁄L)).map (residue v.valuationSubring) =
      C.baseChange (ResidueField v.valuationSubring))
    (ψ : ResidueField v.valuationSubring →ₐ[k] Ω) {g : L ≃ₐ[K] L} {σ : Ω ≃ₐ[k] Ω}
    (hg : ∀ x (hx : x ∈ v.valuationSubring), ∃ hgx : g x ∈ v.valuationSubring,
      ψ (residue v.valuationSubring ⟨g x, hgx⟩) = σ (ψ (residue v.valuationSubring ⟨x, hx⟩)))
    (N : ℤ) (P : AddSubgroup.torsionBy (W⁄L).toAffine.Point N) :
    (W⁄L).torsionSpecialization v hC ψ N (Multiplicative.toAdd (W.torsionGaloisAction N g) P) =
      Multiplicative.toAdd (C.torsionGaloisAction N σ)
        ((W⁄L).torsionSpecialization v hC ψ N P) := by
  refine Subtype.ext ?_
  rw [torsionGaloisAction_apply_coe, coe_torsionSpecialization_apply,
    coe_torsionSpecialization_apply, torsionGaloisAction_apply_coe, pointGaloisAction_apply,
    pointGaloisAction_apply]
  -- `x ∈ v.valuationSubring` is by definition `v x ≤ 1`, and `g.toAlgHom` is `g` as a function
  exact Affine.Point.map_cast_reductionHom_map_of_residue v hC (σ := σ.toAlgHom)
    (τ := g.toAlgHom) hg P

end Galois

end WeierstrassCurve
