/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.IsElliptic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.VariableChange

/-!
# Rational cyclic isogenies

An elliptic curve `E` over a field `F` has a **rational cyclic `n`-isogeny** when there is an
isogeny `E → E'` defined over `F`, of degree `n`, whose kernel over the algebraic closure
`F^alg = AlgebraicClosure F` is cyclic (`WeierstrassCurve.HasCyclicIsogeny`). No point of the
kernel need be rational: only the isogeny is. These are the isogenies of Mazur's and Kenku's
classification of the degrees of rational cyclic isogenies of elliptic curves over `ℚ`, and of
the uniformity results built on it.

In characteristic zero this is a condition on the geometric points alone: `E` has a rational
cyclic `n`-isogeny exactly when `E(F^alg)` has a cyclic subgroup of order `n` stable under
`Gal(F^alg/F)` (`WeierstrassCurve.hasCyclicIsogeny_iff_exists_addSubgroup`), equivalently a point
of order `n` that every automorphism of `F^alg/F` sends to a multiple of itself
(`WeierstrassCurve.hasCyclicIsogeny_iff_exists_point`). One direction takes the kernel, which
is Galois-stable because the isogeny is defined over `F`, and has `n` points because isogenies are
separable in characteristic zero. The other takes the Vélu quotient by the subgroup, which
descends to `F` (`WeierstrassCurve.exists_isogeny_degree_eq_ker_map_eq`). In characteristic `p`
the two notions differ: the Frobenius isogeny of a supersingular curve has degree `p` and trivial
kernel, while the curve has no point of order `p`.

From the subgroup description, the degrees of rational cyclic isogenies are closed under taking
divisors (the unique subgroup of each order of a cyclic group is characteristic) and under
products of coprime degrees (the sum of two stable cyclic subgroups of coprime orders is stable
and cyclic). A rational point of order `n` generates a rational subgroup, whose Vélu quotient is
a rational cyclic `n`-isogeny; this holds in every characteristic.

## Main definitions

* `WeierstrassCurve.HasCyclicIsogeny E n`: `E` has an isogeny over `F` of degree `n` with cyclic
  kernel over `AlgebraicClosure F`.

## Main results

* `WeierstrassCurve.not_hasCyclicIsogeny_zero`, `WeierstrassCurve.hasCyclicIsogeny_one`: there is
  no cyclic isogeny of degree `0`, and the identity is one of degree `1`.
* `WeierstrassCurve.hasCyclicIsogeny_smul_iff`: the property is invariant under
  isomorphism over `F`.
* `WeierstrassCurve.hasCyclicIsogeny_of_addOrderOf_eq`: a rational point of order `n > 0` gives a
  rational cyclic `n`-isogeny; in particular a rational point of order two gives a rational cyclic
  `2`-isogeny (`WeierstrassCurve.RationalTwo.hasCyclicIsogeny_two`).
* `WeierstrassCurve.hasCyclicIsogeny_iff_exists_addSubgroup`,
  `WeierstrassCurve.hasCyclicIsogeny_iff_exists_point`: in characteristic zero, rational cyclic
  `n`-isogenies correspond to Galois-stable cyclic subgroups of order `n` of `E(F^alg)`.
* `WeierstrassCurve.HasCyclicIsogeny.of_dvd`, `WeierstrassCurve.HasCyclicIsogeny.mul`: in
  characteristic zero, the degrees are closed under divisors and coprime products.

## References

* B. Mazur, *Rational isogenies of prime degree*, Invent. Math. 44 (1978), 129–162, introduction.
* M. A. Kenku, *On the number of ℚ-isomorphism classes of elliptic curves in each ℚ-isogeny
  class*, J. Number Theory 15 (1982), 199–202.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.4.10–III.4.13.
-/

public section

open scoped WeierstrassCurve
open TauCeti

namespace WeierstrassCurve

variable {F : Type*} [Field F] (E : WeierstrassCurve F) [E.IsElliptic]

open scoped Classical in
/-- **A rational cyclic `n`-isogeny**: an isogeny `E → E'` onto an elliptic curve, defined over
`F`, of degree `n`, whose kernel after base change to `AlgebraicClosure F` is cyclic. The points
of the kernel need not be rational. -/
def HasCyclicIsogeny (n : ℕ) : Prop :=
  ∃ (E' : WeierstrassCurve F) (_ : E'.IsElliptic) (φ : Isogeny E.toAffine E'.toAffine),
    φ.degree = n ∧ IsAddCyclic (φ.map (algebraMap F (AlgebraicClosure F))).ker

open scoped Classical in
theorem hasCyclicIsogeny_def (n : ℕ) :
    E.HasCyclicIsogeny n ↔
      ∃ (E' : WeierstrassCurve F) (_ : E'.IsElliptic) (φ : Isogeny E.toAffine E'.toAffine),
        φ.degree = n ∧ IsAddCyclic (φ.map (algebraMap F (AlgebraicClosure F))).ker :=
  Iff.rfl

/-- **There is no cyclic isogeny of degree zero**: every isogeny has positive degree. -/
@[simp]
theorem not_hasCyclicIsogeny_zero : ¬E.HasCyclicIsogeny 0 := by
  rintro ⟨E', _, φ, hφ, -⟩
  exact φ.degree_ne_zero hφ

variable {E} in
/-- The degree of a rational cyclic isogeny is positive. -/
theorem HasCyclicIsogeny.pos {n : ℕ} (h : E.HasCyclicIsogeny n) : 0 < n :=
  Nat.pos_of_ne_zero fun hn ↦ E.not_hasCyclicIsogeny_zero (hn ▸ h)

/-- **The identity is a cyclic isogeny of degree one**: its kernel is trivial. -/
@[simp]
theorem hasCyclicIsogeny_one : E.HasCyclicIsogeny 1 := by
  classical
  refine ⟨E, inferInstance, Isogeny.id _, Isogeny.degree_id _, ?_⟩
  rw [Isogeny.id_map, Isogeny.ker_id]
  infer_instance

/-- **Rational cyclic isogenies are invariant under isomorphism over `F`**: a change of variables
does not change the degrees of the rational cyclic isogenies out of a curve. -/
@[simp]
theorem hasCyclicIsogeny_smul_iff (C : VariableChange F) {n : ℕ} :
    (C • E).HasCyclicIsogeny n ↔ E.HasCyclicIsogeny n := by
  classical
  -- Precompose with the isomorphism `C • E → E` or `E → C • E` of degree one.
  suffices key : ∀ (W W' : WeierstrassCurve F) [W.IsElliptic] [W'.IsElliptic]
      (D : VariableChange F), D • W' = W → W.HasCyclicIsogeny n → W'.HasCyclicIsogeny n from
    ⟨key _ _ C rfl, key _ _ C⁻¹ (inv_smul_smul C E)⟩
  rintro W W' _ _ D hD ⟨E', _, φ, hφ, hcyc⟩
  set α := Isogeny.variableChangeIsogeny (W₁ := W'.toAffine) (W₂ := W.toAffine) D hD
  have hα : α.degree = 1 := Isogeny.degree_variableChangeIsogeny D hD
  refine ⟨E', inferInstance, φ.comp α, by rw [Isogeny.degree_comp, hφ, hα, mul_one], ?_⟩
  rw [Isogeny.comp_map, Isogeny.isAddCyclic_ker_comp_iff_of_degree_eq_one _
    ((Isogeny.degree_map α _).trans hα)]
  exact hcyc

/-- **A rational point of order `n` gives a rational cyclic `n`-isogeny**: the quotient by the
subgroup it generates, which is defined over `F`. This holds over every field. -/
theorem hasCyclicIsogeny_of_addOrderOf_eq [DecidableEq F] {P : E.toAffine.Point} {n : ℕ}
    (hn : 0 < n) (hP : addOrderOf P = n) : E.HasCyclicIsogeny n := by
  classical
  set P' := Affine.Point.equivBaseChangeSelf E.toAffine P
  have hP' : addOrderOf P' = n := hP ▸ AddEquiv.addOrderOf_eq _ P
  obtain ⟨E', φ, hφ, hker⟩ :=
    Affine.exists_isogeny_degree_eq_addOrderOf_ker_eq_zmultiples E.toAffine P' (hP' ▸ hn)
  have hcard : Nat.card φ.ker = φ.degree := by rw [hker, Nat.card_zmultiples, hφ]
  have : E'.IsElliptic := by
    obtain ⟨χ, -, -⟩ := (Isogeny.existsUnique_comp_eq_iff_ker_le hcard
      (Affine.veluIsogeny E.toAffine φ.ker)).mpr (Affine.ker_veluIsogeny E.toAffine φ.ker).ge
    exact χ.isElliptic
  refine ⟨E', this, φ, hφ.trans hP', ?_⟩
  rw [Isogeny.isAddCyclic_ker_map_iff φ _ hcard, hker]
  infer_instance

variable {E} in
/-- **A rational point of order two gives a rational cyclic `2`-isogeny**, the quotient by the
subgroup of order two it generates, whether or not the other points of order two are
rational. -/
theorem RationalTwo.hasCyclicIsogeny_two [DecidableEq F] (h : E.RationalTwo) :
    E.HasCyclicIsogeny 2 := by
  obtain ⟨P, hP₀, hP⟩ := (rationalTwo_def E).mp h
  exact E.hasCyclicIsogeny_of_addOrderOf_eq two_pos (addOrderOf_eq_prime hP hP₀)

section CharZero

variable [CharZero F]

open scoped Classical in
/-- **Rational cyclic isogenies are Galois-stable cyclic subgroups**, in characteristic zero: `E`
has a rational cyclic `n`-isogeny exactly when `E(F^alg)` has a finite cyclic subgroup of order
`n` mapped into itself by every automorphism of `F^alg/F`. The kernel of a rational cyclic
isogeny is such a subgroup, and conversely the Vélu quotient by such a subgroup descends to
`F`. -/
theorem hasCyclicIsogeny_iff_exists_addSubgroup {n : ℕ} :
    E.HasCyclicIsogeny n ↔ ∃ C : AddSubgroup (E⁄(AlgebraicClosure F)).toAffine.Point,
      (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ P ∈ C,
        Multiplicative.toAdd (E.pointGaloisAction σ) P ∈ C) ∧
      Finite C ∧ IsAddCyclic C ∧ Nat.card C = n := by
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  constructor
  · rintro ⟨E', _, φ, hφ, hcyc⟩
    -- The kernel on `F^alg`-points of the base change of `φ` is stable: `φ` is defined over `F`.
    have hcard : Nat.card ((Isogeny.Hom.ofIsogeny φ).map
        (algebraMap F (AlgebraicClosure F))).pointMapHom.ker = n := by
      rw [Isogeny.Hom.ofIsogeny_map, Isogeny.card_ker_pointMapHom_ofIsogeny, Isogeny.degree_map,
        hφ]
    have hfin : Finite ((Isogeny.Hom.ofIsogeny φ).map
        (algebraMap F (AlgebraicClosure F))).pointMapHom.ker :=
      Nat.finite_of_card_ne_zero (by rw [hcard, ← hφ]; exact φ.degree_ne_zero)
    have hcyc' : IsAddCyclic ((Isogeny.Hom.ofIsogeny φ).map
        (algebraMap F (AlgebraicClosure F))).pointMapHom.ker := by
      rw [Isogeny.Hom.ofIsogeny_map, ← Isogeny.isAddCyclic_ker_iff]
      exact hcyc
    refine ⟨_, fun σ P hP ↦ ?_, hfin, hcyc', hcard⟩
    -- The point types of `E⁄F^alg` and of the base change of `E.toAffine` agree only up to
    -- unfolding, so the equations are assembled with `trans` instead of rewriting.
    have hP' := (Isogeny.Hom.mem_ker_pointMapHom_iff _ _).mp hP
    exact (Isogeny.Hom.mem_ker_pointMapHom_iff _ _).mpr <|
      (congrArg _ (pointGaloisAction_apply E σ P)).trans <|
        (Isogeny.Hom.pointMap_map_algebraMap_map _ σ.toAlgHom P).trans <|
          (congrArg (Affine.Point.map σ.toAlgHom) hP').trans (Affine.Point.map σ.toAlgHom).map_zero
  · rintro ⟨C, hC, _, hcyc, hcard⟩
    -- Transport `C` to the points of `(E⁄F^alg)⁄F^alg`, where Vélu's construction takes its
    -- subgroups.
    let e := Affine.Point.equivBaseChangeSelf (E⁄(AlgebraicClosure F)).toAffine
    have : Finite (C.map e.toAddMonoidHom) :=
      (C.equivMapOfInjective _ e.injective).toEquiv.finite_iff.mp ‹_›
    obtain ⟨V, _, ψ, hψ, hker⟩ := E.exists_isogeny_degree_eq_ker_map_eq (C.map e.toAddMonoidHom)
      fun σ P hP ↦ by
        rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply] at hP ⊢
        exact hC σ P hP
    refine ⟨V, inferInstance, ψ, ?_, ?_⟩
    · rw [hψ, AddSubgroup.card_map_of_injective e.injective, hcard]
    · rw [hker]
      exact (C.equivMapOfInjective _ e.injective).isAddCyclic.mp hcyc

open scoped Classical in
/-- **Rational cyclic isogenies are Galois-stable cyclic subgroups, by generators**, in
characteristic zero: `E` has a rational cyclic `n`-isogeny exactly when `n > 0` and some point of
`E(F^alg)` of order `n` is sent by every automorphism of `F^alg/F` to a multiple of itself. -/
theorem hasCyclicIsogeny_iff_exists_point {n : ℕ} :
    E.HasCyclicIsogeny n ↔ ∃ P : (E⁄(AlgebraicClosure F)).toAffine.Point, 0 < n ∧
      addOrderOf P = n ∧ ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        Multiplicative.toAdd (E.pointGaloisAction σ) P ∈ AddSubgroup.zmultiples P := by
  rw [hasCyclicIsogeny_iff_exists_addSubgroup]
  constructor
  · rintro ⟨C, hC, _, hcyc, hcard⟩
    obtain ⟨P, rfl⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq C).mp hcyc
    rw [Nat.card_zmultiples] at hcard
    exact ⟨P, hcard ▸ (finite_zmultiples.mp ‹_›).addOrderOf_pos, hcard,
      fun σ ↦ hC σ P (AddSubgroup.mem_zmultiples P)⟩
  · rintro ⟨P, hn, hP, hσ⟩
    refine ⟨AddSubgroup.zmultiples P, fun σ Q hQ ↦ ?_,
      finite_zmultiples.mpr (addOrderOf_pos_iff.mp (hP ▸ hn)), inferInstance,
      by rw [Nat.card_zmultiples, hP]⟩
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hQ
    rw [map_zsmul]
    exact AddSubgroup.zsmul_mem _ (hσ σ) k

variable {E}

/-- **The degrees of rational cyclic isogenies are closed under divisors**, in characteristic
zero: a stable cyclic subgroup of order `n` contains a unique subgroup of each order `m ∣ n`, and
it is stable. -/
theorem HasCyclicIsogeny.of_dvd {m n : ℕ} (h : E.HasCyclicIsogeny n) (hmn : m ∣ n) :
    E.HasCyclicIsogeny m := by
  classical
  obtain ⟨P, hn, rfl, hσ⟩ := (hasCyclicIsogeny_iff_exists_point E).mp h
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmn hn
  refine (hasCyclicIsogeny_iff_exists_point E).mpr ⟨(addOrderOf P / m) • P, hm, ?_, fun σ ↦ ?_⟩
  · rw [addOrderOf_nsmul_of_dvd (Nat.div_pos (Nat.le_of_dvd hn hmn) hm).ne'
      (Nat.div_dvd_of_dvd hmn), Nat.div_div_self hmn hn.ne']
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hσ σ)
    rw [map_nsmul, ← hk, smul_comm]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) k

/-- **The degrees of rational cyclic isogenies are closed under coprime products**, in
characteristic zero: for stable cyclic subgroups of coprime orders `m` and `n`, generated by `P`
and `Q`, the point `P + Q` has order `m * n` and generates their sum, which is stable. -/
theorem HasCyclicIsogeny.mul {m n : ℕ} (hm : E.HasCyclicIsogeny m) (hn : E.HasCyclicIsogeny n)
    (h : m.Coprime n) : E.HasCyclicIsogeny (m * n) := by
  classical
  obtain ⟨P, hm₀, hP, hσP⟩ := (hasCyclicIsogeny_iff_exists_point E).mp hm
  obtain ⟨Q, hn₀, hQ, hσQ⟩ := (hasCyclicIsogeny_iff_exists_point E).mp hn
  -- `P` and `Q` are multiples of `P + Q`, by a Bézout relation `u m + v n = 1`.
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  have hmP : (m : ℤ) • P = 0 := by rw [natCast_zsmul, ← hP, addOrderOf_nsmul_eq_zero]
  have hnQ : (n : ℤ) • Q = 0 := by rw [natCast_zsmul, ← hQ, addOrderOf_nsmul_eq_zero]
  have hPmem : P ∈ AddSubgroup.zmultiples (P + Q) := by
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨v * n, ?_⟩
    calc (v * n) • (P + Q) = (u * m + v * n) • P := by
          rw [zsmul_add, add_zsmul, mul_zsmul Q, hnQ, zsmul_zero, add_zero, mul_zsmul P u, hmP,
            zsmul_zero, zero_add]
      _ = P := by rw [huv, one_smul]
  have hQmem : Q ∈ AddSubgroup.zmultiples (P + Q) := by
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨u * m, ?_⟩
    calc (u * m) • (P + Q) = (u * m + v * n) • Q := by
          rw [zsmul_add, add_zsmul, mul_zsmul P, hmP, zsmul_zero, zero_add, mul_zsmul Q v, hnQ,
            zsmul_zero, add_zero]
      _ = Q := by rw [huv, one_smul]
  refine (hasCyclicIsogeny_iff_exists_point E).mpr ⟨P + Q, Nat.mul_pos hm₀ hn₀, ?_, fun σ ↦ ?_⟩
  · rw [← hP, ← hQ]
    exact (AddCommute.all P Q).addOrderOf_add_eq_mul_addOrderOf_of_coprime (hP ▸ hQ ▸ h)
  · rw [map_add]
    exact add_mem (AddSubgroup.zmultiples_le.mpr hPmem (hσP σ))
      (AddSubgroup.zmultiples_le.mpr hQmem (hσQ σ))

end CharZero

end WeierstrassCurve
