/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import TauCeti.Algebra.Homology.DieudonneComplex.Descent
import TauCeti.FieldTheory.MilnorK.FinitelyGenerated
import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Field
import TauCeti.RingTheory.Kaehler.DeRham.CharZeroLift
import TauCeti.RingTheory.Kaehler.DeRham.DividedFrobenius
import TauCeti.RingTheory.Kaehler.DeRham.Surjective
import TauCeti.RingTheory.MilnorK.LogarithmicClass

/-!
# The differential symbol kills torsion

Let `F` be a field over a base ring `A`. This file proves that the differential symbol
`dlog : K_*ᴹ(F) → ⋀_F Ω[F⁄A]` kills every torsion class of the Milnor K-ring. The essential case is
a class killed by a power of the characteristic `p` of `F`.

In characteristic `p` this constrains the `p`-primary torsion of `K_nᴹ(F)`. A torsion class has
zero image under the symbol `K_nᴹ(F)/p → ⋀ⁿ_F Ω[F⁄A]`. So whenever this symbol is injective, every
torsion class is divisible by `p`, by a class that is again torsion. This is the step that reduces
Izhboldin's theorem, that `K_nᴹ(F)` has no `p`-torsion, to a statement about divisible torsion.

## Main results

* `TauCeti.MilnorK.dlog_eq_zero_of_nsmul_eq_zero`: if `n x = 0` with `n ≠ 0`, then `dlog x = 0`.

## Implementation notes

Let `F` have characteristic `p`. One may assume that the base ring is `ℤ` and that `F` is finitely
generated over `𝔽_p`. Then `F = A / p` for a `p`-torsion-free `δ`-ring `A`, the `p`-adic completion
of a formally smooth `ℤ`-algebra. Let `M` be the de Rham complex of `A` over `ℤ`, and `Φ : M → M`
the divided Frobenius, with `d Φ = p Φ d`. It lifts the inverse Cartier operator of `F`, which is
bijective onto the cohomology of `M / p`.

Suppose `p ^ k x = 0`. The class `x` lifts to `K_*ᴹ(A / p ^ (k + 1))`, and the logarithm shows that
`p ^ k dlog` of the lift is exact. So `dlog x` lifts to a form `ω ∈ M` with
`p ^ k ω ∈ dM + p ^ (k + 1) M`. Moreover `Φ ω - ω ∈ dM + p M`, as `C⁻¹ (dlog x) = [dlog x]`. These
two facts imply `ω ∈ p M`, by induction on `k`. This last step only involves a differential `d` and
an operator `Φ` on an abelian group, in the style of the Dieudonné complexes of Bhatt, Lurie and
Mathew (`TauCeti.DieudonneComplex.exists_eq_nsmul_of_frobenius_sub`).

## References

* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §2.
* O. Izhboldin, "On `p`-torsion in `K_*ᴹ` for fields of characteristic `p`", Adv. Soviet Math. **4**
  (1991), 129–144.
* C. Weibel, *The K-book*, Chapter III, §7.
* B. Bhatt, J. Lurie and A. Mathew, *Revisiting the de Rham–Witt complex*, Astérisque **424**
  (2021).
-/

public section

open KaehlerDifferential TauCeti.KaehlerDeRham

namespace TauCeti.MilnorK

/-! ### The main theorem -/

section Core

variable {p : ℕ}

/-- **The key step.** Let `F = A / p` for a `δ`-ring `A` such that `p y ∈ p ^ (j + 1) Ω` implies
`y ∈ p ^ j Ω` for the forms `y` on `A`. If `p ^ k x = 0` in `K_*ᴹ(F)`, then `dlog x = 0`. -/
private theorem dlog_eq_zero_of_deltaRing [hp : Fact p.Prime] {F A : Type*} [Field F]
    [CommRing A] [DeltaRing p A] {f : A →ₐ[ℤ] F} (hf : Function.Surjective f)
    (hker : RingHom.ker (f : A →+* F) = Ideal.span {(p : A)})
    (htf : ∀ (j : ℕ) (y : ExteriorAlgebra A Ω[A⁄ℤ]), (∃ z, p • y = p ^ (j + 1) • z) →
      ∃ z, y = p ^ j • z) {k : ℕ} {x : MilnorK F} (hx : p ^ k • x = 0) : dlog ℤ x = 0 := by
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast f]
    exact RingHom.mem_ker.mp (hker.ge (Ideal.mem_span_singleton_self _)))
  have hbij := bijective_inverseCartier_of_mem_fieldRange (R := ℤ) p (k := F) fun r ↦ by simp
  have hkf (w : ExteriorAlgebra A Ω[A⁄ℤ]) : KaehlerDeRham.map f w = 0 ↔ ∃ z, w = p • z := by
    simpa only [Nat.cast_smul_eq_nsmul] using
      map_eq_zero_iff_exists_eq_smul (x := w) hf hker ((D ℤ A).map_natCast p)
  have hex {w : ExteriorAlgebra A Ω[A⁄ℤ]}
      (h : KaehlerDeRham.map f w ∈ LinearMap.range (extDeriv ℤ F)) :
      ∃ ξ b, w = extDeriv ℤ A ξ + p • b := by
    simpa only [Nat.cast_smul_eq_nsmul] using
      (map_mem_range_extDeriv_iff_exists_eq_add_smul hf hker ((D ℤ A).map_natCast p)).mp h
  obtain ⟨ω, hω, a, b, hab⟩ := exists_map_eq_dlog_of_pow_nsmul_eq_zero hf hker hx
  -- `f ω` represents its own image under `C⁻¹`.
  suffices h : ∃ z, ω = p • z by rw [← hω, (hkf _).mpr h]
  refine DieudonneComplex.exists_eq_nsmul_of_frobenius_sub (p := p)
    (d := (extDeriv ℤ A).toAddMonoidHom) (Φ := (dividedFrobenius p A).toAddMonoidHom)
    (fun x ↦ extDeriv_extDeriv x) (fun x ↦ extDeriv_dividedFrobenius p x) htf
    (fun η hη ↦ ?_) (fun y hy ↦ ?_) (ω := ω) ?_ k ⟨a, b, hab⟩
  · have hz' : KaehlerDeRham.map f η ∈ (isDGAlgebra ℤ F).cycles := by
      rw [IsDGAlgebra.mem_cycles, (KaehlerDeRham.map f).map_d]
      exact (hkf _).mpr hη
    obtain ⟨ζ, hζ⟩ := hbij.2 (Ideal.Quotient.mk _ ⟨_, hz'⟩)
    obtain ⟨ζ, rfl⟩ := KaehlerDeRham.map_surjective hf ζ
    rw [inverseCartier_map, eq_comm, IsDGAlgebra.quotientMk_eq_quotientMk_iff] at hζ
    obtain ⟨ξ, η', h⟩ := hex ((map_sub (KaehlerDeRham.map f) _ _).symm ▸ hζ)
    exact ⟨ζ, ξ, η', by rw [add_assoc]; exact sub_eq_iff_eq_add'.mp h⟩
  · obtain ⟨a, b, hab⟩ := hy
    refine (hkf y).mp ((injective_iff_map_eq_zero _).mp hbij.1 _ ?_)
    rw [inverseCartier_map, IsDGAlgebra.quotientMk_eq_zero_iff, IsDGAlgebra.mem_boundaries]
    refine ⟨KaehlerDeRham.map f a, ?_⟩
    have hab' : dividedFrobenius p A y = extDeriv ℤ A a + p • b := hab
    dsimp only
    rw [(KaehlerDeRham.map f).map_d, hab', map_add, (hkf (p • b)).mpr ⟨b, rfl⟩, add_zero]
  · have h := inverseCartier_dlog p ℤ x
    simp only [← hω] at h
    rw [inverseCartier_map, IsDGAlgebra.quotientMk_eq_quotientMk_iff] at h
    exact hex ((map_sub (KaehlerDeRham.map f) _ _).symm ▸ h)

end Core

variable {F : Type*} [Field F]

/-- The case of a homogeneous class killed by a power of the characteristic. It comes from a
finitely generated subfield, over which it is still killed by `p ^ k`. -/
private theorem dlog_int_eq_zero_of_mem_degree {p : ℕ} [Fact p.Prime] [CharP F p] {n k : ℕ}
    {x : MilnorK F} (hxn : x ∈ degree F n) (hx : p ^ k • x = 0) : dlog ℤ x = 0 := by
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  obtain ⟨E, hE, y, -, rfl⟩ := exists_fg_map_algebraMap_eq (ZMod p) hxn
  obtain ⟨K, hK, hy⟩ := exists_fg_map_algebraMap_eq_zero (F := E) (L := F) (x := p ^ k • y)
    (by rwa [map_nsmul])
  have : Algebra.EssFiniteType (ZMod p) E := IntermediateField.essFiniteType_iff.mpr hE
  have : Algebra.EssFiniteType E K := IntermediateField.essFiniteType_iff.mpr hK
  have : Algebra.EssFiniteType (ZMod p) K := .comp (ZMod p) E K
  obtain ⟨A, _, _, f, hf, hker, htf⟩ := exists_deltaRing_ker_eq_span p (F := K)
  have h := dlog_eq_zero_of_deltaRing hf hker htf (by rwa [map_nsmul] at hy)
  rw [IsScalarTower.algebraMap_eq E K F, ← map_map]
  exact (map_dlog (algebraMap K F).toIntAlgHom _).symm.trans (by rw [h, map_zero])

private theorem dlog_int_eq_zero_of_pow_nsmul_eq_zero {p : ℕ} [Fact p.Prime] [CharP F p] {k : ℕ}
    {x : MilnorK F} (hx : p ^ k • x = 0) : dlog ℤ x = 0 := by
  classical
  rw [← DirectSum.sum_support_decompose (degree F) x, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ dlog_int_eq_zero_of_mem_degree (p := p) (k := k)
    (SetLike.coe_mem _) ?_
  rw [← GradedRing.proj_apply, ← map_nsmul, hx, map_zero]

/-- **The differential symbol kills torsion.** Let `F` be a field, over any base ring `A`. If
`n x = 0` in `K_*ᴹ(F)` for some positive integer `n`, then `dlog x = 0`. If `n` is nonzero in `F`,
this is immediate, as `n` acts invertibly on forms. The content is the case of a power of the
characteristic. -/
theorem dlog_eq_zero_of_nsmul_eq_zero (A : Type*) [CommRing A] [Algebra A F] {n : ℕ} (hn : n ≠ 0)
    {x : MilnorK F} (hx : n • x = 0) : dlog A x = 0 := by
  -- An integer that is nonzero in `F` acts injectively on forms.
  have hinv {m : ℕ} (hm : (m : F) ≠ 0) {y : MilnorK F} (hy : dlog ℤ (m • y) = 0) :
      dlog ℤ y = 0 := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul F] at hy
    exact (smul_eq_zero_iff_right hm).mp hy
  have h : dlog ℤ x = 0 := by
    obtain ⟨p, _⟩ := CharP.exists F
    rcases CharP.char_is_prime_or_zero F p with hp | rfl
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
      refine hinv (m := m) (by rwa [Ne, CharP.cast_eq_zero_iff F p]) ?_
      exact dlog_int_eq_zero_of_pow_nsmul_eq_zero (p := p) (k := k) (by rwa [smul_smul])
    · have : CharZero F := CharP.charP_to_charZero F
      exact hinv (Nat.cast_ne_zero.mpr hn) (by rw [hx, map_zero])
  rw [← map_kaehlerDifferentialMap_dlog (A := ℤ) A x, h, map_zero]

end TauCeti.MilnorK
