/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Domain
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.GeneralLinear
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.DoubleCosetGL
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.NormalizeDetScalar

/-!
# Reduction theory for `GLₙ` over the adeles of `ℚ`

Write `𝔸` for the adeles of `ℚ` and `ℤ̂` for the integral finite adeles, so that
`GLₙ(𝔸) = GLₙ(ℝ) × GLₙ(𝔸_f)`. For a set `𝔖` in `GLₙ(ℝ)`, this file studies the set
`𝔖 × GLₙ(ℤ̂)` in `GLₙ(𝔸)`.

If `GLₙ(ℝ) = GLₙ(ℤ) · 𝔖`, then `GLₙ(𝔸) = GLₙ(ℚ) · (𝔖 × GLₙ(ℤ̂))`. Indeed `ℤ` is a principal ideal
domain, so `GLₙ(𝔸_f) = GLₙ(ℚ) GLₙ(ℤ̂)`: a rational matrix moves the finite component into `GLₙ(ℤ̂)`.
An element of `GLₙ(ℤ)` then moves the real component into `𝔖`, and the finite component stays in
`GLₙ(ℤ̂)`. By reduction theory for `GLₙ(ℝ)` this applies to the standard Siegel domains `Σₙ(u, t)`
with `u ≥ 1 / 2` and `t ≤ 1 / √2`.

Conversely, a rational matrix that carries a point of `𝔖 × GLₙ(ℤ̂)` to another one lies in `GLₙ(ℤ)`,
because `GLₙ(ℚ) ∩ GLₙ(ℤ̂) = GLₙ(ℤ)`. So overlaps of the rational translates of `𝔖 × GLₙ(ℤ̂)` are
overlaps of integral translates of `𝔖`.

The covering is also stated in `GLₙ(ℝ) × GLₙ(𝔸_f)`, with the subgroup
`TauCeti.AdelicGL.rationalSubgroup` for `GLₙ(ℚ)`.

## Main declarations

* `TauCeti.RealSiegel.adelicDomain`: the set `𝔖 × GLₙ(ℤ̂)` in `GLₙ(𝔸)`.
* `TauCeti.RealSiegel.map_algebraMap_mul_mem_adelicDomain_iff`,
  `TauCeti.RealSiegel.map_algebraMap_map_algebraMap_mul_mem_adelicDomain_iff`: membership of the
  translates by matrices in `GLₙ(ℚ)` and `GLₙ(ℤ)`.
* `TauCeti.RealSiegel.mul_mem_adelicDomain_iff`: invariance under right translation by `GLₙ(ℤ̂)`,
  and by the real matrices that preserve `𝔖`.
* `TauCeti.RealSiegel.exists_map_mul_mem_adelicDomain`: every orbit of `GLₙ(ℚ)` meets it, if
  `GLₙ(ℝ) = GLₙ(ℤ) · 𝔖`.
* `TauCeti.RealSiegel.range_map_mul_adelicDomain`: `GLₙ(𝔸) = GLₙ(ℚ) · (𝔖 × GLₙ(ℤ̂))`.
* `TauCeti.RealSiegel.range_map_mul_adelicDomain_standardDomain`: the case of the standard Siegel
  domains.
* `TauCeti.RealSiegel.rationalSubgroup_mul_prod_range_integralGL`,
  `TauCeti.RealSiegel.rationalSubgroup_mul_standardDomain_prod_range_integralGL`: the same two
  statements in `GLₙ(ℝ) × GLₙ(𝔸_f)`.
* `TauCeti.RealSiegel.scaledRationalSubgroup_mul_setOf_mem_standardDomain_and_abs_det_eq_one`: the
  translates by `ℝ_{>0} GLₙ(ℚ)` of the points of `Σₙ(u, t) × GLₙ(ℤ̂)` with real component of
  determinant `±1` cover `GLₙ(ℝ) × GLₙ(𝔸_f)`.
* `TauCeti.RealSiegel.exists_map_eq_of_mul_mem_adelicDomain`: a rational matrix that carries a point
  of `𝔖 × GLₙ(ℤ̂)` to a point of `𝔖' × GLₙ(ℤ̂)` is an integral matrix `γ` with `γ𝔖 ∩ 𝔖' ≠ ∅`.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, Lemma 4.4, p. 17.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
open scoped Pointwise

namespace TauCeti.RealSiegel

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝔖 𝔖' : Set (GL ι ℝ)}

/-- The set `𝔖 × GLₙ(ℤ̂)` in `GLₙ(𝔸)`, for a set `𝔖` in `GLₙ(ℝ)`: the matrices whose real component
lies in `𝔖` and whose finite component lies in `GLₙ(ℤ̂)`. -/
def adelicDomain (𝔖 : Set (GL ι ℝ)) : Set (GL ι (AdeleRing ℤ ℚ)) :=
  {x | GeneralLinearGroup.map AdeleRing.ratRealComponent x ∈ 𝔖 ∧
    GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing ℤ ℚ)) x ∈
      (integralGL ℚ ι).range}

@[simp]
theorem mem_adelicDomain_iff {x : GL ι (AdeleRing ℤ ℚ)} :
    x ∈ adelicDomain 𝔖 ↔ GeneralLinearGroup.map AdeleRing.ratRealComponent x ∈ 𝔖 ∧
      GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing ℤ ℚ)) x ∈
        (integralGL ℚ ι).range :=
  Iff.rfl

/-- The set `𝔖 × GLₙ(ℤ̂)` grows with `𝔖`. -/
theorem adelicDomain_mono : Monotone (adelicDomain (ι := ι)) :=
  fun _ _ h _ hx ↦ ⟨h hx.1, hx.2⟩

/-- **Right invariance under `GLₙ(ℤ̂)`.** Let the finite component of `k` lie in `GLₙ(ℤ̂)`. Then
right translation by `k` does not change membership of `x` in `𝔖 × GLₙ(ℤ̂)`, if right translation by
the real component of `k` does not change membership of the real component of `x` in `𝔖`. This holds
if the real component of `k` is `1`, and for a standard Siegel domain if it is orthogonal
(`mul_mem_standardDomain_iff`). -/
theorem mul_mem_adelicDomain_iff {x k : GL ι (AdeleRing ℤ ℚ)}
    (h𝔖 : GeneralLinearGroup.map AdeleRing.ratRealComponent x *
        GeneralLinearGroup.map AdeleRing.ratRealComponent k ∈ 𝔖 ↔
      GeneralLinearGroup.map AdeleRing.ratRealComponent x ∈ 𝔖)
    (hk : GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing ℤ ℚ)) k ∈
      (integralGL ℚ ι).range) :
    x * k ∈ adelicDomain 𝔖 ↔ x ∈ adelicDomain 𝔖 := by
  rw [mem_adelicDomain_iff, mem_adelicDomain_iff, map_mul, map_mul, h𝔖,
    Subgroup.mul_mem_cancel_right _ hk]

/-- Membership of a rational translate in `𝔖 × GLₙ(ℤ̂)`, read off from the two components. -/
theorem map_algebraMap_mul_mem_adelicDomain_iff {γ : GL ι ℚ} {x : GL ι (AdeleRing ℤ ℚ)} :
    GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) γ * x ∈ adelicDomain 𝔖 ↔
      GeneralLinearGroup.map (Rat.castHom ℝ) γ *
          GeneralLinearGroup.map AdeleRing.ratRealComponent x ∈ 𝔖 ∧
        GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ *
          GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing ℤ ℚ)) x ∈
            (integralGL ℚ ι).range := by
  -- There is at most one ring homomorphism from `ℚ` to a given ring.
  rw [mem_adelicDomain_iff, map_mul, map_mul, ← GeneralLinearGroup.map_comp_apply,
    ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
    ← GeneralLinearGroup.map_comp, Subsingleton.elim (RingHom.comp _ _) (Rat.castHom ℝ),
    Subsingleton.elim (RingHom.comp _ _) (algebraMap ℚ (FiniteAdeleRing ℤ ℚ))]

/-- Translation by a matrix `δ` in `GLₙ(ℤ)` preserves the condition on the finite component: `δx`
lies in `𝔖 × GLₙ(ℤ̂)` exactly when `δ` carries the real component of `x` into `𝔖` and the finite
component of `x` lies in `GLₙ(ℤ̂)`. -/
theorem map_algebraMap_map_algebraMap_mul_mem_adelicDomain_iff {δ : GL ι ℤ}
    {x : GL ι (AdeleRing ℤ ℚ)} :
    GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ))
        (GeneralLinearGroup.map (algebraMap ℤ ℚ) δ) * x ∈ adelicDomain 𝔖 ↔
      GeneralLinearGroup.map (Int.castRingHom ℝ) δ *
          GeneralLinearGroup.map AdeleRing.ratRealComponent x ∈ 𝔖 ∧
        GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing ℤ ℚ)) x ∈
          (integralGL ℚ ι).range := by
  rw [map_algebraMap_mul_mem_adelicDomain_iff, ← GeneralLinearGroup.map_comp_apply,
    ← GeneralLinearGroup.map_comp, Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom ℝ),
    Subgroup.mul_mem_cancel_left _ (map_algebraMap_mem_range_integralGL_iff.2 ⟨δ, rfl⟩)]

/-- **Every orbit of `GLₙ(ℚ)` on `GLₙ(𝔸)` meets `𝔖 × GLₙ(ℤ̂)`**, if `GLₙ(ℝ) = GLₙ(ℤ) · 𝔖`. -/
theorem exists_map_mul_mem_adelicDomain
    (h𝔖 : Set.range (GeneralLinearGroup.map (n := ι) (Int.castRingHom ℝ)) * 𝔖 = Set.univ)
    (x : GL ι (AdeleRing ℤ ℚ)) :
    ∃ γ : GL ι ℚ, GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) γ * x ∈
      adelicDomain 𝔖 := by
  -- A rational matrix `γ⁻¹` moves `x` into `GLₙ(ℝ) × GLₙ(ℤ̂)`.
  obtain ⟨γ, u, hu⟩ := exists_map_mul_integralGL_eq (R := ℤ) (K := ℚ)
    (GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing ℤ ℚ)) x)
  have hγ : GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) γ⁻¹ * x ∈
      adelicDomain Set.univ :=
    map_algebraMap_mul_mem_adelicDomain_iff.2
      ⟨Set.mem_univ _, u, by rw [← hu, map_inv, inv_mul_cancel_left]⟩
  -- An integral matrix `δ⁻¹` then moves the real component into `𝔖`.
  obtain ⟨_, ⟨δ, rfl⟩, s, hs, hδ⟩ := Set.mem_mul.1 (h𝔖.ge (Set.mem_univ
    (GeneralLinearGroup.map AdeleRing.ratRealComponent
      (GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) γ⁻¹ * x))))
  refine ⟨GeneralLinearGroup.map (algebraMap ℤ ℚ) δ⁻¹ * γ⁻¹, ?_⟩
  rw [map_mul, mul_assoc, map_algebraMap_map_algebraMap_mul_mem_adelicDomain_iff, ← hδ, map_inv,
    inv_mul_cancel_left]
  exact ⟨hs, hγ.2⟩

/-- **Reduction theory for `GLₙ(𝔸)`**: `GLₙ(𝔸) = GLₙ(ℚ) · (𝔖 × GLₙ(ℤ̂))` for every set `𝔖` with
`GLₙ(ℝ) = GLₙ(ℤ) · 𝔖`. -/
theorem range_map_mul_adelicDomain
    (h𝔖 : Set.range (GeneralLinearGroup.map (n := ι) (Int.castRingHom ℝ)) * 𝔖 = Set.univ) :
    Set.range (GeneralLinearGroup.map (n := ι) (algebraMap ℚ (AdeleRing ℤ ℚ))) *
      adelicDomain 𝔖 = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨γ, hγ⟩ := exists_map_mul_mem_adelicDomain h𝔖 x
  exact Set.mem_mul.2 ⟨_, ⟨γ⁻¹, rfl⟩, _, hγ, by rw [map_inv, inv_mul_cancel_left]⟩

/-- **Reduction theory for `GLₙ(𝔸)`, for standard Siegel domains**:
`GLₙ(𝔸) = GLₙ(ℚ) · (Σₙ(u, t) × GLₙ(ℤ̂))` for `1 / 2 ≤ u` and `t ≤ 1 / √2`. -/
theorem range_map_mul_adelicDomain_standardDomain {n : ℕ} {u t : ℝ} (hu : 1 / 2 ≤ u)
    (ht : t ≤ (√2)⁻¹) :
    Set.range (GeneralLinearGroup.map (n := Fin n) (algebraMap ℚ (AdeleRing ℤ ℚ))) *
      adelicDomain (standardDomain n u t) = Set.univ :=
  range_map_mul_adelicDomain (range_map_mul_standardDomain hu ht)

/-- **Reduction theory for `GLₙ(ℝ) × GLₙ(𝔸_f)`**: this group is `GLₙ(ℚ) · (𝔖 × GLₙ(ℤ̂))` for every
set `𝔖` with `GLₙ(ℝ) = GLₙ(ℤ) · 𝔖`. -/
theorem rationalSubgroup_mul_prod_range_integralGL
    (h𝔖 : Set.range (GeneralLinearGroup.map (n := ι) (Int.castRingHom ℝ)) * 𝔖 = Set.univ) :
    (AdelicGL.rationalSubgroup ι : Set (GL ι ℝ × GL ι (FiniteAdeleRing ℤ ℚ))) *
      𝔖 ×ˢ ((integralGL (R := ℤ) ℚ ι).range : Set (GL ι (FiniteAdeleRing ℤ ℚ))) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  let y : GL ι (AdeleRing ℤ ℚ) := GeneralLinearGroup.map AdeleRing.ratEquiv.symm.toRingHom
    ((GeneralLinearGroup.prodEquiv ι ℝ (FiniteAdeleRing ℤ ℚ)).symm x)
  have hy₁ : GeneralLinearGroup.map AdeleRing.ratRealComponent y = x.1 := by
    ext i j
    simp [y, ← AdeleRing.ratEquiv_fst]
  have hy₂ : GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing ℤ ℚ)) y =
      x.2 := by
    ext i j
    simp [y]
  obtain ⟨γ, hγ⟩ := exists_map_mul_mem_adelicDomain h𝔖 y
  rw [map_algebraMap_mul_mem_adelicDomain_iff, hy₁, hy₂,
    Subsingleton.elim (Rat.castHom ℝ) (algebraMap ℚ ℝ)] at hγ
  refine Set.mem_mul.2 ⟨_, inv_mem (AdelicGL.mem_rationalSubgroup_iff.2 ⟨γ, rfl⟩), _,
    Set.mk_mem_prod hγ.1 hγ.2, inv_mul_cancel_left _ x⟩

/-- **Reduction theory for `GLₙ(ℝ) × GLₙ(𝔸_f)`, for standard Siegel domains**: this group is
`GLₙ(ℚ) · (Σₙ(u, t) × GLₙ(ℤ̂))` for `1 / 2 ≤ u` and `t ≤ 1 / √2`. -/
theorem rationalSubgroup_mul_standardDomain_prod_range_integralGL {n : ℕ} {u t : ℝ}
    (hu : 1 / 2 ≤ u) (ht : t ≤ (√2)⁻¹) :
    (AdelicGL.rationalSubgroup (Fin n) :
        Set (GL (Fin n) ℝ × GL (Fin n) (FiniteAdeleRing ℤ ℚ))) *
      standardDomain n u t ×ˢ ((integralGL (R := ℤ) ℚ (Fin n)).range :
        Set (GL (Fin n) (FiniteAdeleRing ℤ ℚ))) = Set.univ :=
  rationalSubgroup_mul_prod_range_integralGL (range_map_mul_standardDomain hu ht)

/-- **Reduction theory for `GLₙ(ℝ) × GLₙ(𝔸_f)` modulo positive scalars**: this group is the product
of `ℝ_{>0} GLₙ(ℚ)` and the set of the points of `Σₙ(u, t) × GLₙ(ℤ̂)` with real component of
determinant `±1`, for `1 / 2 ≤ u` and `t ≤ 1 / √2`. -/
theorem scaledRationalSubgroup_mul_setOf_mem_standardDomain_and_abs_det_eq_one {n : ℕ} {u t : ℝ}
    (hu : 1 / 2 ≤ u) (ht : t ≤ (√2)⁻¹) :
    (AdelicGL.scaledRationalSubgroup (Fin n) :
        Set (GL (Fin n) ℝ × GL (Fin n) (FiniteAdeleRing ℤ ℚ))) *
      {x | x.1 ∈ standardDomain n u t ∧ |(x.1 : Matrix (Fin n) (Fin n) ℝ).det| = 1 ∧
        x.2 ∈ (integralGL (R := ℤ) ℚ (Fin n)).range} = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨_, hγ, ⟨y, κ⟩, ⟨hy, hκ⟩, rfl⟩ := Set.mem_mul.1
    ((rationalSubgroup_mul_standardDomain_prod_range_integralGL hu ht).ge (Set.mem_univ x))
  obtain ⟨γ, rfl⟩ := AdelicGL.mem_rationalSubgroup_iff.1 hγ
  have hz := GeneralLinearGroup.normalizeDetScalar_mem_posRealSubgroup y
  have hdet := GeneralLinearGroup.abs_det_normalizeDetScalar_mul y
  set z := GeneralLinearGroup.normalizeDetScalar y
  have hcomm := Subgroup.mem_center_iff.1
    (Units.posRealSubgroup_le_center (inv_mem hz)) (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ)
  exact Set.mem_mul.2 ⟨_, AdelicGL.mem_scaledRationalSubgroup_iff.2 ⟨γ, z⁻¹, inv_mem hz, rfl⟩,
    (z * y, κ), ⟨(mul_mem_standardDomain_iff_of_mem_posRealSubgroup hz).2 hy, hdet, hκ⟩,
    Prod.ext (by simp [← hcomm, mul_assoc]) rfl⟩

/-- **Rational overlaps are integral.** If `γ` in `GLₙ(ℚ)` carries a point of `𝔖 × GLₙ(ℤ̂)` to a
point of `𝔖' × GLₙ(ℤ̂)`, then `γ` is the image of a matrix in `GLₙ(ℤ)` that carries a point of `𝔖`
to a point of `𝔖'`. -/
theorem exists_map_eq_of_mul_mem_adelicDomain {γ : GL ι ℚ} {x : GL ι (AdeleRing ℤ ℚ)}
    (hx : x ∈ adelicDomain 𝔖)
    (hγ : GeneralLinearGroup.map (algebraMap ℚ (AdeleRing ℤ ℚ)) γ * x ∈ adelicDomain 𝔖') :
    ∃ δ : GL ι ℤ, GeneralLinearGroup.map (algebraMap ℤ ℚ) δ = γ ∧
      ∃ g ∈ 𝔖, GeneralLinearGroup.map (Int.castRingHom ℝ) δ * g ∈ 𝔖' := by
  obtain ⟨δ, rfl⟩ := map_algebraMap_mem_range_integralGL_iff.1
    ((Subgroup.mul_mem_cancel_right _ hx.2).1 (map_algebraMap_mul_mem_adelicDomain_iff.1 hγ).2)
  exact ⟨δ, rfl, _, hx.1, (map_algebraMap_map_algebraMap_mul_mem_adelicDomain_iff.1 hγ).1⟩

end TauCeti.RealSiegel
