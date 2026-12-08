/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Algebra.DividedCommutator
public import TauCeti.Algebra.Subalgebra.Center.Basic
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Divided commutators on the center of a specialization

Let `π : A →ₐ[R] B` be a surjective specialization of associative rings over a
commutative semiring. A central, left-regular parameter `h` divides every actual kernel element
of `π`: if `π z = 0`, then `z = h * a` for some ambient `a : A`.

The commutator of elements with central specializations is divisible by `h`. Its division
witness again has central specialization, and changing either lift leaves that
specialization unchanged. The canonical center preimage therefore uses the existing
`TauCeti.Algebra.dividedCommutator`; its bilinear operation descends through the canonical
surjection to `Subalgebra.center R B`. The resulting bracket is alternating, satisfies
Jacobi and both Leibniz rules, and vanishes on scalar elements.

`centerDividedCommutator_apply_of_commutator_eq` computes the bracket from any ambient
commutator equation. Its uniqueness theorem applies to an ordinary curried operation,
without requiring a bilinear structure in advance. The kernel hypothesis concerns ambient
multiples, and assumes neither its converse nor `π h = 0`.

The PBW Rees zero-fiber bracket is an application. This construction is motivated by
Fedor Popov's formalization and Leonardo Rastelli's informal mathematics at Lean_VOA revision
faedf8eb9e3fe275d3ac09e645aac694e496e965.
-/

public section

namespace AlgHom

universe u v w

variable {R : Type u} {A : Type v} {B : Type w}
  [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (π : A →ₐ[R] B)

-- This is the same canonical subtype, viewed through its negative-closed subring preimage.
private instance centerPreimageRing : Ring ((Subalgebra.center R B).comap π) :=
  inferInstanceAs (Ring ((Subring.center B).comap π.toRingHom))

/-- If every specialization-kernel element is a left multiple of `h`, the
commutator of lifts with commuting specializations is a left multiple of `h`. -/
theorem exists_mul_eq_commutator_of_commute_map (h : A)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (x y : A) (hxy : Commute (π x) (π y)) :
    ∃ q : A, h * q = x * y - y * x := by
  apply hkernel
  rw [map_sub, map_mul, map_mul, sub_eq_zero]
  exact hxy.eq

/-- Dividing a commutator of lifts of central elements specializes to a central element. -/
theorem map_mem_center_of_mul_eq_commutator (h : A)
    (hπ : Function.Surjective π) (hcentral : h ∈ Subalgebra.center R A)
    (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (x y q : A) (hx : π x ∈ Subalgebra.center R B)
    (hy : π y ∈ Subalgebra.center R B) (heq : h * q = x * y - y * x) :
    π q ∈ Subalgebra.center R B := by
  rw [Subalgebra.mem_center_iff]
  intro b
  obtain ⟨z, rfl⟩ := hπ b
  obtain ⟨a, ha⟩ := exists_mul_eq_commutator_of_commute_map π h hkernel x z
    (Subalgebra.mem_center_iff.mp hx (π z)).symm
  obtain ⟨b, hb⟩ := exists_mul_eq_commutator_of_commute_map π h hkernel y z
    (Subalgebra.mem_center_iff.mp hy (π z)).symm
  have hc (t : A) : Commute h t :=
    (Subalgebra.mem_center_iff.mp hcentral t).symm
  have hj : (x * y - y * x) * z - z * (x * y - y * x) =
      (x * (y * z - z * y) - (y * z - z * y) * x) -
        (y * (x * z - z * x) - (x * z - z * x) * y) := by
    let _ : LieRing A := LieRing.ofAssociativeRing
    simpa only [Ring.lie_def] using (lie_lie x y z)
  rw [← heq, ← hb, ← ha] at hj
  have hcq : h * (q * z - z * q) = h * ((x * b - b * x) - (y * a - a * y)) := by
    simpa only [mul_sub, ← mul_assoc, (hc z).symm.eq, (hc x).symm.eq,
      (hc y).symm.eq] using hj
  have hq : q * z - z * q = (x * b - b * x) - (y * a - a * y) :=
    hregular hcq
  have hp := congrArg π hq
  have hx' := (Subalgebra.mem_center_iff.mp hx (π b)).symm
  have hy' := (Subalgebra.mem_center_iff.mp hy (π a)).symm
  simp only [map_sub, map_mul, hx', hy', sub_self] at hp
  exact (sub_eq_zero.mp hp).symm

/-- Divided commutators have equal specializations when the first lifts have equal
specializations and the fixed second lift has central specialization and commutes with `h`. -/
theorem map_eq_map_of_mul_eq_commutator_of_map_eq (h : A)
    (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (x₁ x₂ y q₁ q₂ : A) (hcommute : Commute h y) (hx : π x₁ = π x₂)
    (hy : π y ∈ Subalgebra.center R B)
    (hq₁ : h * q₁ = x₁ * y - y * x₁) (hq₂ : h * q₂ = x₂ * y - y * x₂) :
    π q₁ = π q₂ := by
  have hk : π (x₁ - x₂) = 0 := by
    rw [map_sub, hx, sub_self]
  obtain ⟨a, ha'⟩ := hkernel (x₁ - x₂) hk
  have heq : h * (q₁ - q₂) = h * (a * y - y * a) := by
    calc
      h * (q₁ - q₂) = (x₁ * y - y * x₁) - (x₂ * y - y * x₂) := by
        rw [mul_sub, hq₁, hq₂]
      _ = (x₁ - x₂) * y - y * (x₁ - x₂) := by
        let _ : LieRing A := LieRing.ofAssociativeRing
        simpa only [Ring.lie_def] using (sub_lie x₁ x₂ y).symm
      _ = (h * a) * y - y * (h * a) := by rw [ha']
      _ = h * (a * y - y * a) := by
        simp only [mul_sub, ← mul_assoc, hcommute.symm.eq]
  have hd : q₁ - q₂ = a * y - y * a :=
    hregular heq
  have hp := congrArg π hd
  have hy' := Subalgebra.mem_center_iff.mp hy (π a)
  simp only [map_sub, map_mul, hy', sub_self] at hp
  exact sub_eq_zero.mp hp

-- These specific data are shared by the constructor, evaluation theorem, and all laws.
private def centerParameter (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A) : (Subalgebra.center R B).comap π :=
  ⟨h, Subalgebra.map_le.mp (Subalgebra.map_center_le_center (f := π) hπ) hcentral⟩

private theorem centerParameter_leftRegular (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A) (hregular : IsLeftRegular h) :
    IsLeftRegular (centerParameter π h hπ hcentral) := by
  intro x y hxy
  apply Subtype.ext
  apply hregular
  exact congrArg Subtype.val hxy

private theorem centerParameter_commute (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A) (x : (Subalgebra.center R B).comap π) :
    Commute (centerParameter π h hπ hcentral) x := by
  rw [commute_iff_eq]
  apply Subtype.ext
  simpa only [Subalgebra.coe_mul, centerParameter] using
    (Subalgebra.mem_center_iff.mp hcentral (x : A)).symm

/-- Central-preimage commutators have division witnesses for the canonical parameter. -/
private theorem centerPreimageDivisibility (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A) (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (x y : (Subalgebra.center R B).comap π) :
    ∃ q : (Subalgebra.center R B).comap π,
      centerParameter π h hπ hcentral * q = x * y - y * x := by
  have hx : π (x : A) ∈ Subalgebra.center R B := x.property
  obtain ⟨q, hq⟩ := exists_mul_eq_commutator_of_commute_map π h hkernel x y
    (Subalgebra.mem_center_iff.mp hx (π y)).symm
  have hqmem := map_mem_center_of_mul_eq_commutator π h hπ hcentral hregular hkernel
    x y q x.property y.property hq
  exact ⟨⟨q, hqmem⟩, Subtype.ext hq⟩

private noncomputable def centerPreimageDivided (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A) (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z) :
    ((Subalgebra.center R B).comap π) →ₗ[R]
      ((Subalgebra.center R B).comap π) →ₗ[R] ((Subalgebra.center R B).comap π) :=
  TauCeti.Algebra.dividedCommutator R _ (centerParameter π h hπ hcentral)
    (centerParameter_leftRegular π h hπ hcentral hregular)
    (centerPreimageDivisibility π h hπ hcentral hregular hkernel)

private theorem centerPreimageDivided_mul (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A) (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (x y : (Subalgebra.center R B).comap π) :
    h * (centerPreimageDivided π h hπ hcentral hregular hkernel x y : A) =
      (x : A) * y - (y : A) * x :=
  congrArg Subtype.val (TauCeti.Algebra.mul_dividedCommutator R _
    (centerParameter π h hπ hcentral) (centerParameter_leftRegular π h hπ hcentral hregular)
    (centerPreimageDivisibility π h hπ hcentral hregular hkernel) x y)

private theorem centerPreimageDivided_swap (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A) (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (x y : (Subalgebra.center R B).comap π) :
    (centerPreimageDivided π h hπ hcentral hregular hkernel x y : A) =
      -(centerPreimageDivided π h hπ hcentral hregular hkernel y x : A) :=
  congrArg Subtype.val (TauCeti.Algebra.dividedCommutator_swap R _
    (centerParameter π h hπ hcentral) (centerParameter_leftRegular π h hπ hcentral hregular)
    (centerPreimageDivisibility π h hπ hcentral hregular hkernel) x y)

private def centerSpecialization (hπ : Function.Surjective π) :
    ((Subalgebra.center R B).comap π) →ₐ[R] Subalgebra.center R B :=
  (Subalgebra.equivOfEq _ _
    (Subalgebra.map_comap_eq_self_of_surjective hπ (Subalgebra.center R B))).toAlgHom.comp
      (π.subalgebraMap ((Subalgebra.center R B).comap π))

private theorem centerSpecialization_coe (hπ : Function.Surjective π)
    (x : (Subalgebra.center R B).comap π) :
    (centerSpecialization π hπ x : B) = π (x : A) := by
  simp [centerSpecialization, Subalgebra.equivOfEq_apply, AlgHom.subalgebraMap_coe_apply]

private theorem centerSpecialization_surjective (hπ : Function.Surjective π) :
    Function.Surjective (centerSpecialization π hπ) :=
  (Subalgebra.equivOfEq _ _
    (Subalgebra.map_comap_eq_self_of_surjective hπ (Subalgebra.center R B))).surjective.comp
      (π.subalgebraMap_surjective _)

section CenterDescent

variable (h : A) (hπ : Function.Surjective π)
  (hcentral : h ∈ Subalgebra.center R A) (hregular : IsLeftRegular h)
  (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)

-- Choice is used only for the actual center specialization. The bilinear input is the
-- existing canonical divided commutator; this definition does not divide a second time.
private noncomputable def centralBracketValue (b c : Subalgebra.center R B) :
    Subalgebra.center R B :=
  (centerSpecialization π hπ) ((centerPreimageDivided π h hπ hcentral hregular hkernel)
    ((centerSpecialization_surjective π hπ) b).choose ((centerSpecialization_surjective π hπ)
    c).choose)

private theorem centralBracketValue_map
    (x y : (Subalgebra.center R B).comap π) :
    centralBracketValue π h hπ hcentral hregular hkernel ((centerSpecialization π hπ) x)
      ((centerSpecialization π hπ) y) = (centerSpecialization π hπ) ((centerPreimageDivided π h hπ
      hcentral hregular hkernel) x y) := by
  let u := ((centerSpecialization_surjective π hπ) ((centerSpecialization π hπ) x)).choose
  let v := ((centerSpecialization_surjective π hπ) ((centerSpecialization π hπ) y)).choose
  have hu : π (u : A) = π (x : A) :=
    ((centerSpecialization_coe π hπ) u).symm.trans ((congrArg Subtype.val
      ((centerSpecialization_surjective π hπ) ((centerSpecialization π hπ) x)).choose_spec).trans
      ((centerSpecialization_coe π hπ) x))
  have hv : π (v : A) = π (y : A) :=
    ((centerSpecialization_coe π hπ) v).symm.trans ((congrArg Subtype.val
      ((centerSpecialization_surjective π hπ) ((centerSpecialization π hπ) y)).choose_spec).trans
      ((centerSpecialization_coe π hπ) y))
  have hl := map_eq_map_of_mul_eq_commutator_of_map_eq π h hregular hkernel
    u x v ((centerPreimageDivided π h hπ hcentral hregular hkernel) u v) ((centerPreimageDivided π h
      hπ hcentral hregular hkernel) x v) (Subalgebra.mem_center_iff.mp hcentral (v : A)).symm
    hu v.property ((centerPreimageDivided_mul π h hπ hcentral hregular hkernel) u v)
      ((centerPreimageDivided_mul π h hπ hcentral hregular hkernel) x v)
  have hr := map_eq_map_of_mul_eq_commutator_of_map_eq π h hregular hkernel
    v y x ((centerPreimageDivided π h hπ hcentral hregular hkernel) v x) ((centerPreimageDivided π h
      hπ hcentral hregular hkernel) y x) (Subalgebra.mem_center_iff.mp hcentral (x : A)).symm
    hv x.property ((centerPreimageDivided_mul π h hπ hcentral hregular hkernel) v x)
      ((centerPreimageDivided_mul π h hπ hcentral hregular hkernel) y x)
  unfold centralBracketValue
  apply Subtype.ext
  rw [(centerSpecialization_coe π hπ), (centerSpecialization_coe π hπ), hl,
    (centerPreimageDivided_swap π h hπ hcentral hregular hkernel) x v, (centerPreimageDivided_swap π
    h hπ hcentral hregular hkernel) x y, map_neg, map_neg, hr]

private theorem centralBracketValue_swap (b c : Subalgebra.center R B) :
    centralBracketValue π h hπ hcentral hregular hkernel b c = -centralBracketValue π h hπ hcentral
      hregular hkernel c b := by
  obtain ⟨x, rfl⟩ := (centerSpecialization_surjective π hπ) b
  obtain ⟨y, rfl⟩ := (centerSpecialization_surjective π hπ) c
  rw [centralBracketValue_map π h hπ hcentral hregular hkernel,
    centralBracketValue_map π h hπ hcentral hregular hkernel]
  apply Subtype.ext
  have hneg (z : Subalgebra.center R B) : ((-z : Subalgebra.center R B) : B) = -(z : B) := by
    simpa only [Subalgebra.coe_val] using map_neg (Subalgebra.center R B).val z
  rw [hneg]
  rw [(centerSpecialization_coe π hπ), (centerSpecialization_coe π hπ), (centerPreimageDivided_swap
    π h hπ hcentral hregular hkernel), map_neg]

private theorem centralBracketValue_add_left (b₁ b₂ c : Subalgebra.center R B) :
    centralBracketValue π h hπ hcentral hregular hkernel (b₁ + b₂) c =
      centralBracketValue π h hπ hcentral hregular hkernel b₁ c + centralBracketValue π h hπ
        hcentral hregular hkernel b₂ c := by
  obtain ⟨x₁, rfl⟩ := (centerSpecialization_surjective π hπ) b₁
  obtain ⟨x₂, rfl⟩ := (centerSpecialization_surjective π hπ) b₂
  obtain ⟨y, rfl⟩ := (centerSpecialization_surjective π hπ) c
  rw [← map_add (centerSpecialization π hπ), centralBracketValue_map π h hπ hcentral hregular
    hkernel, centralBracketValue_map π h hπ hcentral hregular hkernel,
    centralBracketValue_map π h hπ hcentral hregular hkernel]
  simp only [LinearMap.add_apply, map_add]

private theorem centralBracketValue_smul_left (r : R) (b c : Subalgebra.center R B) :
    centralBracketValue π h hπ hcentral hregular hkernel (r • b) c = r • centralBracketValue π h hπ
      hcentral hregular hkernel b c := by
  obtain ⟨x, rfl⟩ := (centerSpecialization_surjective π hπ) b
  obtain ⟨y, rfl⟩ := (centerSpecialization_surjective π hπ) c
  rw [← map_smul (centerSpecialization π hπ), centralBracketValue_map π h hπ hcentral hregular
    hkernel, centralBracketValue_map π h hπ hcentral hregular hkernel]
  simp only [LinearMap.smul_apply, map_smul]

private theorem centralBracketValue_add_right (b c₁ c₂ : Subalgebra.center R B) :
    centralBracketValue π h hπ hcentral hregular hkernel b (c₁ + c₂) =
      centralBracketValue π h hπ hcentral hregular hkernel b c₁ + centralBracketValue π h hπ
        hcentral hregular hkernel b c₂ := by
  calc
    centralBracketValue π h hπ hcentral hregular hkernel b (c₁ + c₂) =
        -centralBracketValue π h hπ hcentral hregular hkernel (c₁ + c₂) b :=
      centralBracketValue_swap π h hπ hcentral hregular hkernel b (c₁ + c₂)
    _ = -(centralBracketValue π h hπ hcentral hregular hkernel c₁ b +
        centralBracketValue π h hπ hcentral hregular hkernel c₂ b) :=
      congrArg Neg.neg (centralBracketValue_add_left π h hπ hcentral hregular hkernel c₁ c₂ b)
    _ = -centralBracketValue π h hπ hcentral hregular hkernel c₁ b +
        -centralBracketValue π h hπ hcentral hregular hkernel c₂ b := by rw [neg_add]
    _ = centralBracketValue π h hπ hcentral hregular hkernel b c₁ +
        centralBracketValue π h hπ hcentral hregular hkernel b c₂ := by
      rw [← centralBracketValue_swap π h hπ hcentral hregular hkernel b c₁,
        ← centralBracketValue_swap π h hπ hcentral hregular hkernel b c₂]

private theorem centralBracketValue_smul_right (r : R) (b c : Subalgebra.center R B) :
    centralBracketValue π h hπ hcentral hregular hkernel b (r • c) = r • centralBracketValue π h hπ
      hcentral hregular hkernel b c := by
  calc
    centralBracketValue π h hπ hcentral hregular hkernel b (r • c) =
        -centralBracketValue π h hπ hcentral hregular hkernel (r • c) b :=
      centralBracketValue_swap π h hπ hcentral hregular hkernel b (r • c)
    _ = -(r • centralBracketValue π h hπ hcentral hregular hkernel c b) :=
      congrArg Neg.neg (centralBracketValue_smul_left π h hπ hcentral hregular hkernel r c b)
    _ = r • (-centralBracketValue π h hπ hcentral hregular hkernel c b) := by rw [smul_neg]
    _ = r • centralBracketValue π h hπ hcentral hregular hkernel b c := by
      rw [← centralBracketValue_swap π h hπ hcentral hregular hkernel b c]

private theorem centralBracketValue_self
    (hself : ∀ x, (centerPreimageDivided π h hπ hcentral hregular hkernel) x x = 0) (b :
      Subalgebra.center R B) :
    centralBracketValue π h hπ hcentral hregular hkernel b b = 0 := by
  obtain ⟨x, rfl⟩ := (centerSpecialization_surjective π hπ) b
  rw [centralBracketValue_map π h hπ hcentral hregular hkernel, hself, map_zero]

private theorem centralBracketValue_mul_right
    (hmul : ∀ x y z, (centerPreimageDivided π h hπ hcentral hregular hkernel) x (y * z) = y *
      (centerPreimageDivided π h hπ hcentral hregular hkernel) x z + (centerPreimageDivided π h hπ
      hcentral hregular hkernel) x y * z)
    (b c d : Subalgebra.center R B) :
    centralBracketValue π h hπ hcentral hregular hkernel b (c * d) =
      c * centralBracketValue π h hπ hcentral hregular hkernel b d +
        centralBracketValue π h hπ hcentral hregular hkernel b c * d := by
  obtain ⟨x, rfl⟩ := (centerSpecialization_surjective π hπ) b
  obtain ⟨y, rfl⟩ := (centerSpecialization_surjective π hπ) c
  obtain ⟨z, rfl⟩ := (centerSpecialization_surjective π hπ) d
  rw [← map_mul (centerSpecialization π hπ), centralBracketValue_map π h hπ hcentral hregular
    hkernel,
    centralBracketValue_map π h hπ hcentral hregular hkernel,
    centralBracketValue_map π h hπ hcentral hregular hkernel,
    hmul, map_add, map_mul, map_mul]

private theorem centralBracketValue_jacobi
    (hjacobi : ∀ x y z, (centerPreimageDivided π h hπ hcentral hregular hkernel)
      ((centerPreimageDivided π h hπ hcentral hregular hkernel) x y) z + (centerPreimageDivided π h
      hπ hcentral hregular hkernel) ((centerPreimageDivided π h hπ hcentral hregular hkernel) y z) x
      + (centerPreimageDivided π h hπ hcentral hregular hkernel) ((centerPreimageDivided π h hπ
      hcentral hregular hkernel) z x) y = 0)
    (b c d : Subalgebra.center R B) :
    centralBracketValue π h hπ hcentral hregular hkernel (centralBracketValue π h hπ hcentral
      hregular hkernel b c) d +
      centralBracketValue π h hπ hcentral hregular hkernel (centralBracketValue π h hπ hcentral
        hregular hkernel c d) b +
      centralBracketValue π h hπ hcentral hregular hkernel (centralBracketValue π h hπ hcentral
        hregular hkernel d b) c = 0 := by
  obtain ⟨x, rfl⟩ := (centerSpecialization_surjective π hπ) b
  obtain ⟨y, rfl⟩ := (centerSpecialization_surjective π hπ) c
  obtain ⟨z, rfl⟩ := (centerSpecialization_surjective π hπ) d
  simp only [centralBracketValue_map π h hπ hcentral hregular hkernel]
  rw [← map_add, ← map_add, hjacobi, map_zero]

private theorem centralBracketValue_algebraMap_left
    (hscalar : ∀ r y, (centerPreimageDivided π h hπ hcentral hregular hkernel) (algebraMap R _ r) y
      = 0)
    (r : R) (b : Subalgebra.center R B) :
    centralBracketValue π h hπ hcentral hregular hkernel (algebraMap R _ r) b = 0 := by
  obtain ⟨y, rfl⟩ := (centerSpecialization_surjective π hπ) b
  rw [← (centerSpecialization π hπ).commutes r, centralBracketValue_map π h hπ hcentral hregular
    hkernel,
    hscalar, map_zero]

end CenterDescent

/-- The bracket on the canonical center obtained from the divided commutator of its preimage. -/
noncomputable def centerDividedCommutator (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A)
    (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z) :
    Subalgebra.center R B →ₗ[R] Subalgebra.center R B →ₗ[R] Subalgebra.center R B :=
  LinearMap.mk₂ R
    (centralBracketValue π h hπ hcentral hregular hkernel)
    (centralBracketValue_add_left π h hπ hcentral hregular hkernel)
    (centralBracketValue_smul_left π h hπ hcentral hregular hkernel)
    (centralBracketValue_add_right π h hπ hcentral hregular hkernel)
    (centralBracketValue_smul_right π h hπ hcentral hregular hkernel)

private theorem centerDividedCommutator_apply (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A) (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (b c : Subalgebra.center R B) :
    centerDividedCommutator π h hπ hcentral hregular hkernel b c =
      centralBracketValue π h hπ hcentral hregular hkernel b c := by
  simp only [centerDividedCommutator, LinearMap.mk₂_apply]

private theorem centerDividedCommutator_specialize (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A) (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (x y : (Subalgebra.center R B).comap π) :
    centerDividedCommutator π h hπ hcentral hregular hkernel
        (centerSpecialization π hπ x) (centerSpecialization π hπ y) =
      centerSpecialization π hπ (centerPreimageDivided π h hπ hcentral hregular hkernel x y) := by
  simp only [centerDividedCommutator_apply]
  exact centralBracketValue_map π h hπ hcentral hregular hkernel x y

/-- If both lifts have central specializations and `h * q = x * y - y * x`,
the bracket of their specializations has underlying value `π q`. -/
theorem centerDividedCommutator_apply_of_commutator_eq (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A)
    (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (x y q : A) (hx : π x ∈ Subalgebra.center R B)
    (hy : π y ∈ Subalgebra.center R B) (heq : h * q = x * y - y * x) :
    (centerDividedCommutator π h hπ hcentral hregular hkernel ⟨π x, hx⟩ ⟨π y, hy⟩ : B) = π q := by
  have hx' : centerSpecialization π hπ ⟨x, hx⟩ = ⟨π x, hx⟩ :=
    Subtype.ext (centerSpecialization_coe π hπ ⟨x, hx⟩)
  have hy' : centerSpecialization π hπ ⟨y, hy⟩ = ⟨π y, hy⟩ :=
    Subtype.ext (centerSpecialization_coe π hπ ⟨y, hy⟩)
  rw [← hx', ← hy', centerDividedCommutator_specialize, centerSpecialization_coe]
  exact congrArg π (hregular
    ((centerPreimageDivided_mul π h hπ hcentral hregular hkernel ⟨x, hx⟩ ⟨y, hy⟩).trans
      heq.symm))

/-- The ambient commutator characterization determines the pointwise center bracket uniquely. -/
theorem eq_centerDividedCommutator_of_commutator_eq (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A) (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (f : Subalgebra.center R B → Subalgebra.center R B → Subalgebra.center R B)
    (hf : ∀ (x y q : A) (hx : π x ∈ Subalgebra.center R B)
      (hy : π y ∈ Subalgebra.center R B), h * q = x * y - y * x →
        (f ⟨π x, hx⟩ ⟨π y, hy⟩ : B) = π q) :
    f = fun b c ↦ centerDividedCommutator π h hπ hcentral hregular hkernel b c := by
  funext b c
  obtain ⟨x, hx⟩ := hπ (b : B)
  obtain ⟨y, hy⟩ := hπ (c : B)
  have hxc : π x ∈ Subalgebra.center R B := by rw [hx]; exact b.property
  have hyc : π y ∈ Subalgebra.center R B := by rw [hy]; exact c.property
  have hb : b = ⟨π x, hxc⟩ := Subtype.ext hx.symm
  have hc : c = ⟨π y, hyc⟩ := Subtype.ext hy.symm
  rw [hb, hc]
  obtain ⟨q, hq⟩ := exists_mul_eq_commutator_of_commute_map π h hkernel x y
    (Subalgebra.mem_center_iff.mp hxc (π y)).symm
  apply Subtype.ext
  rw [centerDividedCommutator_apply_of_commutator_eq π h hπ hcentral hregular hkernel
    x y q hxc hyc hq]
  exact hf x y q hxc hyc hq

/-- The center bracket is alternating, including in characteristic two. -/
@[simp]
theorem centerDividedCommutator_self (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A)
    (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (b : Subalgebra.center R B) : centerDividedCommutator π h hπ hcentral hregular hkernel b b =
      0 := by
  simp only [centerDividedCommutator_apply]
  exact centralBracketValue_self π h hπ hcentral hregular hkernel
    (TauCeti.Algebra.dividedCommutator_self R ((Subalgebra.center R B).comap π)
      (centerParameter π h hπ hcentral) (centerParameter_leftRegular π h hπ hcentral hregular)
      (centerPreimageDivisibility π h hπ hcentral hregular hkernel)) b

/-- Interchanging the inputs negates the center bracket. -/
theorem centerDividedCommutator_swap (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A)
    (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (b c : Subalgebra.center R B) :
    centerDividedCommutator π h hπ hcentral hregular hkernel b c =
      -centerDividedCommutator π h hπ hcentral hregular hkernel c b := by
  simp only [centerDividedCommutator_apply]
  exact centralBracketValue_swap π h hπ hcentral hregular hkernel b c

/-- The center bracket satisfies the Leibniz rule in its second input. -/
theorem centerDividedCommutator_mul_right (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A)
    (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (b c d : Subalgebra.center R B) :
    centerDividedCommutator π h hπ hcentral hregular hkernel b (c * d) =
      c * centerDividedCommutator π h hπ hcentral hregular hkernel b d +
        centerDividedCommutator π h hπ hcentral hregular hkernel b c * d := by
  simp only [centerDividedCommutator_apply]
  apply centralBracketValue_mul_right π h hπ hcentral hregular hkernel
  intro x y z
  exact TauCeti.Algebra.dividedCommutator_mul_right R ((Subalgebra.center R B).comap π)
      (centerParameter π h hπ hcentral) (centerParameter_leftRegular π h hπ hcentral hregular)
      (centerPreimageDivisibility π h hπ hcentral hregular hkernel) x y z
    (centerParameter_commute π h hπ hcentral y)

/-- The center bracket satisfies the Leibniz rule in its first input. -/
theorem centerDividedCommutator_mul_left (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A)
    (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (b c d : Subalgebra.center R B) :
    centerDividedCommutator π h hπ hcentral hregular hkernel (b * c) d =
      b * centerDividedCommutator π h hπ hcentral hregular hkernel c d +
        centerDividedCommutator π h hπ hcentral hregular hkernel b d * c := by
  rw [centerDividedCommutator_swap π h hπ hcentral hregular hkernel (b * c) d,
    centerDividedCommutator_mul_right π h hπ hcentral hregular hkernel d b c,
    neg_add, ← mul_neg, ← neg_mul,
    ← centerDividedCommutator_swap π h hπ hcentral hregular hkernel c d,
    ← centerDividedCommutator_swap π h hπ hcentral hregular hkernel b d]

/-- The center bracket satisfies the Jacobi identity. -/
theorem centerDividedCommutator_jacobi (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A)
    (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (b c d : Subalgebra.center R B) :
    centerDividedCommutator π h hπ hcentral hregular hkernel
        (centerDividedCommutator π h hπ hcentral hregular hkernel b c) d +
      centerDividedCommutator π h hπ hcentral hregular hkernel
        (centerDividedCommutator π h hπ hcentral hregular hkernel c d) b +
      centerDividedCommutator π h hπ hcentral hregular hkernel
        (centerDividedCommutator π h hπ hcentral hregular hkernel d b) c = 0 := by
  simp only [centerDividedCommutator_apply]
  apply centralBracketValue_jacobi π h hπ hcentral hregular hkernel
  intro x y z
  exact TauCeti.Algebra.dividedCommutator_jacobi R ((Subalgebra.center R B).comap π)
      (centerParameter π h hπ hcentral) (centerParameter_leftRegular π h hπ hcentral hregular)
      (centerPreimageDivisibility π h hπ hcentral hregular hkernel) x y z
    (centerParameter_commute π h hπ hcentral x)
    (centerParameter_commute π h hπ hcentral y)
    (centerParameter_commute π h hπ hcentral z)

/-- The center bracket vanishes on a scalar first input. -/
@[simp]
theorem centerDividedCommutator_algebraMap_left (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A)
    (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (r : R) (b : Subalgebra.center R B) :
    centerDividedCommutator π h hπ hcentral hregular hkernel (algebraMap R _ r) b = 0 := by
  simp only [centerDividedCommutator_apply]
  exact centralBracketValue_algebraMap_left π h hπ hcentral hregular hkernel
    (TauCeti.Algebra.dividedCommutator_algebraMap_left R ((Subalgebra.center R B).comap π)
      (centerParameter π h hπ hcentral) (centerParameter_leftRegular π h hπ hcentral hregular)
      (centerPreimageDivisibility π h hπ hcentral hregular hkernel)) r b

/-- The center bracket vanishes on a scalar second input. -/
@[simp]
theorem centerDividedCommutator_algebraMap_right (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A)
    (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (b : Subalgebra.center R B) (r : R) :
    centerDividedCommutator π h hπ hcentral hregular hkernel b (algebraMap R _ r) = 0 := by
  rw [centerDividedCommutator_swap, centerDividedCommutator_algebraMap_left, neg_zero]

/-- The center bracket vanishes on one as the first input. -/
@[simp]
theorem centerDividedCommutator_one_left (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A) (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (b : Subalgebra.center R B) :
    centerDividedCommutator π h hπ hcentral hregular hkernel 1 b = 0 := by
  simpa using centerDividedCommutator_algebraMap_left π h hπ hcentral hregular hkernel 1 b

/-- The center bracket vanishes on one as the second input. -/
@[simp]
theorem centerDividedCommutator_one_right (h : A) (hπ : Function.Surjective π)
    (hcentral : h ∈ Subalgebra.center R A) (hregular : IsLeftRegular h)
    (hkernel : ∀ z : A, π z = 0 → ∃ a : A, h * a = z)
    (b : Subalgebra.center R B) :
    centerDividedCommutator π h hπ hcentral hregular hkernel b 1 = 0 := by
  simpa using centerDividedCommutator_algebraMap_right π h hπ hcentral hregular hkernel b 1

end AlgHom
