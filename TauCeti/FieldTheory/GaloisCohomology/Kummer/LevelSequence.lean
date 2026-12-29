/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Kummer.TensorPower
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.FieldTheory.GaloisCohomology.TateTwist
import TauCeti.GroupTheory.SpecificGroups.Cyclic.PowMonoidHom

/-!
# The coefficient sequence of two levels

Let `K` be a field, let `a b` be invertible in `K` and let `h ≥ 1`. The Galois modules `μₙ^{⊗h}` of
the levels `n = a, ab, b` form a short exact sequence

```text
0 → μ_a^{⊗h} → μ_{ab}^{⊗h} → μ_b^{⊗h} → 0
```

(`TauCeti.kummerTensorShortExact`). In terms of Tate twists it is the sequence
`0 → ℤ/a(h) → ℤ/ab(h) → ℤ/b(h) → 0`. The projection is the change of level, the tensor power of
`ζ ↦ ζ ^ a`. The inclusion is multiplication by `b`: it is the unique map whose composite with the
change of level `μ_{ab}^{⊗h} → μ_a^{⊗h}` is multiplication by `b` on `μ_{ab}^{⊗h}`. For `h ≥ 2` it
is *not* the tensor power of the inclusion `μ_a ⊆ μ_{ab}`, which is `b ^ (h - 1)` times it.

The sequence exists because `μₙ^{⊗h}` is cyclic of order `n`, so that the change of level from `n`
to `m` has kernel the `(n / m)`-torsion (`TauCeti.map_kummerCoeffPow_eq_zero_iff`).

On cohomology the inclusion induces `TauCeti.kummerTensorIncl`, with

```text
H^q(G_K, μ_a^{⊗h}) → H^q(G_K, μ_{ab}^{⊗h}) → H^q(G_K, μ_b^{⊗h})
```

exact in every degree `q` (`TauCeti.exact_kummerTensorIncl_kummerTensorPow`), the second map being
the change of level `TauCeti.kummerTensorPow`.

## Main definitions

* `TauCeti.kummerTensorShortExact`: the short exact sequence of discrete `G_K`-modules.
* `TauCeti.kummerTensorIncl`: the map `H^q(G_K, μ_a^{⊗h}) → H^q(G_K, μ_{ab}^{⊗h})`.

## Main results

* `TauCeti.map_kummerCoeffPow_eq_zero_iff`: the kernel of the change of level on coefficients.
* `TauCeti.exact_kummerTensorIncl_kummerTensorPow`: exactness on cohomology.
* `TauCeti.kummerTensorIncl_kummerTensorPow`: the change of level from `ab` to `a` followed by
  `TauCeti.kummerTensorIncl` is multiplication by `b`.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, for the
  coefficient modules `μₙ^{⊗h}` and the passage between levels.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  Chapter I, §3, for the long exact sequence.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory ContCohomology DiagonalTensorPower

universe u

/-- The coefficient object `μₙ^{⊗h}` over `K`, the `h`-th tensor power of the roots of unity with
the diagonal action of `G_K`. -/
local notation "μ⊗[" K ", " n ", " h "]" =>
  ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
    (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h)

variable {K : Type u} [Field K]

/-! ### Coefficients -/

/-- **The kernel of the change of level on coefficients**: for `m ∣ n` with `n` invertible in `K`
and `h ≥ 1`, the kernel of `μₙ^{⊗h} → μₘ^{⊗h}` is the `(n / m)`-torsion. -/
theorem map_kummerCoeffPow_eq_zero_iff {n m : ℕ} (hn : IsUnit (n : K)) (hmn : m ∣ n) {h : ℕ}
    (hh : h ≠ 0) {x : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K n) h} :
    map (AbsoluteGaloisGroup K) (AbsoluteGaloisGroup K) h
      (kummerCoeffPow K hmn : KummerCoeff K n →+ KummerCoeff K m) x = 0 ↔ (n / m) • x = 0 := by
  have : NeZero (n : K) := ⟨hn.ne_zero⟩
  have : NeZero (m : K) := ⟨(isUnit_of_dvd_unit (Nat.cast_dvd_cast hmn) hn).ne_zero⟩
  have : NeZero n := .of_neZero_natCast K
  -- both modules are cyclic, of orders `n` and `m`
  obtain ⟨e⟩ := nonempty_zmod_addEquiv_diagonalTensorPower_kummerCoeff (K := K) (n := n) hh
  obtain ⟨e'⟩ := nonempty_zmod_addEquiv_diagonalTensorPower_kummerCoeff (K := K) (n := m) hh
  have := e.isAddCyclic.1 inferInstance
  have := Finite.of_equiv _ e.toEquiv
  exact AddMonoidHom.apply_eq_zero_iff_nsmul_eq_zero
    (DiagonalTensorPower.map_surjective (kummerCoeffPow_surjective hmn))
    (by rw [← Nat.card_congr e.toEquiv, ← Nat.card_congr e'.toEquiv, Nat.card_zmod, Nat.card_zmod,
      Nat.div_mul_cancel hmn])

variable {a b : ℕ} (hab : IsUnit ((a * b : ℕ) : K)) {h : ℕ} (hh : h ≠ 0)

/-- **The coefficient sequence of two levels** `0 → μ_a^{⊗h} → μ_{ab}^{⊗h} → μ_b^{⊗h} → 0`, for `ab`
invertible in `K` and `h ≥ 1`. The projection is the change of level, and the inclusion is
characterized by `TauCeti.kummerTensorShortExact_incl_map_kummerCoeffPow`. -/
def kummerTensorShortExact :
    DiscreteShortExact (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K a) h)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K (a * b)) h)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K b) h) :=
  have : NeZero ((a * b : ℕ) : K) := ⟨hab.ne_zero⟩
  have h0 : NeZero (a * b) := .of_neZero_natCast K
  have ha : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul h0.out)
  have hb : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0.out)
  let π : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K (a * b)) h →+
      DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K a) h :=
    map _ _ h (kummerCoeffPow K (Nat.dvd_mul_right a b))
  have hπ : Function.Surjective π :=
    DiagonalTensorPower.map_surjective (kummerCoeffPow_surjective (Nat.dvd_mul_right a b))
  have hker (x) : π x = 0 ↔ b • x = 0 := by
    rw [map_kummerCoeffPow_eq_zero_iff hab (Nat.dvd_mul_right a b) hh, Nat.mul_div_cancel_left _ ha]
  let ι := π.liftOfSurjective hπ ⟨nsmulAddMonoidHom b, fun x hx ↦ (hker x).1 hx⟩
  have hι (x) : ι (π x) = b • x := AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  { incl := ι
    proj := map _ _ h (kummerCoeffPow K (Nat.dvd_mul_left b a))
    incl_equivariant g x := by
      obtain ⟨x, rfl⟩ := hπ x
      rw [← DiagonalTensorPower.map_smul id _ (kummerCoeffPow_id_smul _), hι, id, hι, smul_comm]
    proj_equivariant g x := DiagonalTensorPower.map_smul id _ (kummerCoeffPow_id_smul _) g x
    incl_injective := (injective_iff_map_eq_zero _).2 fun x hx ↦ by
      obtain ⟨x, rfl⟩ := hπ x
      rwa [hι, ← hker] at hx
    proj_surjective :=
      DiagonalTensorPower.map_surjective (kummerCoeffPow_surjective (Nat.dvd_mul_left b a))
    exact x := by
      -- in a cyclic group of order `a b`, the `a`-torsion consists of the multiples of `b`
      obtain ⟨e⟩ := nonempty_zmod_addEquiv_diagonalTensorPower_kummerCoeff (K := K) (n := a * b) hh
      have := e.isAddCyclic.1 inferInstance
      have := Finite.of_equiv _ e.toEquiv
      have hx := IsAddCyclic.mem_range_nsmulAddMonoidHom_iff b x
      rw [← Nat.card_congr e.toEquiv, Nat.card_zmod, Nat.gcd_mul_left_left,
        Nat.mul_div_cancel _ hb] at hx
      rw [map_kummerCoeffPow_eq_zero_iff hab (Nat.dvd_mul_left b a) hh, Nat.mul_div_cancel _ hb,
        Set.mem_range, hπ.exists, ← hx]
      simp only [hι, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply] }

/-- The projection of the coefficient sequence is the change of level from `ab` to `b`. -/
@[simp]
theorem kummerTensorShortExact_proj :
    (kummerTensorShortExact hab hh).proj =
      map _ _ h (kummerCoeffPow K (Nat.dvd_mul_left b a)) :=
  (rfl)

/-- The inclusion of the coefficient sequence is multiplication by `b`: composed with the change of
level from `ab` to `a`, it is multiplication by `b` on `μ_{ab}^{⊗h}`. -/
@[simp]
theorem kummerTensorShortExact_incl_map_kummerCoeffPow
    (x : DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K (a * b)) h) :
    (kummerTensorShortExact hab hh).incl
      (map _ _ h (kummerCoeffPow K (Nat.dvd_mul_right a b)) x) = b • x :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x

/-! ### Cohomology -/

/-- **The map `H^q(G_K, μ_a^{⊗h}) → H^q(G_K, μ_{ab}^{⊗h})`** induced by the inclusion of the
coefficient sequence `TauCeti.kummerTensorShortExact`, that is, by multiplication by `b`. -/
def kummerTensorIncl (q : ℕ) :
    continuousCohomology.{0, u, u} q μ⊗[K, a, h] ⟶
      continuousCohomology.{0, u, u} q μ⊗[K, a * b, h] :=
  (continuousCohomologyFunctor _ _ q).map (ofDiscreteModuleMap
    (kummerTensorShortExact hab hh).incl.toIntLinearMap
    (kummerTensorShortExact hab hh).incl_equivariant)

/-- **Exactness of the two levels on cohomology**: a class of `H^q(G_K, μ_{ab}^{⊗h})` vanishes at
level `b` exactly when it comes from level `a`. -/
theorem exact_kummerTensorIncl_kummerTensorPow (q : ℕ) :
    Function.Exact (kummerTensorIncl hab hh q)
      (kummerTensorPow K (Nat.dvd_mul_left b a) h q) := by
  rw [kummerTensorPow_eq_continuousCohomologyFunctor_map]
  exact (kummerTensorShortExact hab hh).longExact_exact₂ q

/-- The change of level from `ab` to `a` followed by `TauCeti.kummerTensorIncl` is multiplication by
`b` on `H^q(G_K, μ_{ab}^{⊗h})`. -/
@[simp]
theorem kummerTensorIncl_kummerTensorPow (q : ℕ)
    (x : continuousCohomology.{0, u, u} q (ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K (a * b)) h))) :
    kummerTensorIncl hab hh q (kummerTensorPow K (Nat.dvd_mul_right a b) h q x) = b • x := by
  -- on coefficients the composite is multiplication by `b`
  have hcoeff : ofDiscreteModuleMap (map (AbsoluteGaloisGroup K) (AbsoluteGaloisGroup K) h
        (kummerCoeffPow K (Nat.dvd_mul_right a b) :
          KummerCoeff K (a * b) →+ KummerCoeff K a)).toIntLinearMap
        (DiagonalTensorPower.map_smul id _ (kummerCoeffPow_id_smul _)) ≫
      ofDiscreteModuleMap (kummerTensorShortExact hab hh).incl.toIntLinearMap
        (kummerTensorShortExact hab hh).incl_equivariant =
      ofDiscreteModuleMap (nsmulAddMonoidHom b).toIntLinearMap (fun g x ↦ smul_comm b g x) := by
    ext x
    exact kummerTensorShortExact_incl_map_kummerCoeffPow hab hh x
  rw [kummerTensorPow_eq_continuousCohomologyFunctor_map, kummerTensorIncl,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, hcoeff]
  exact ConcreteCategory.congr_hom
    (ContinuousCohomology.coeffMap_nsmulAddMonoidHom (G := AbsoluteGaloisGroup K) b q) x

end TauCeti
