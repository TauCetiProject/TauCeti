/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import TauCeti.Algebra.Regular.NatCast
import TauCeti.FieldTheory.MilnorK.FinitelyGenerated
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Etale.FrobeniusLift.Basic
import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Field
import TauCeti.RingTheory.Kaehler.DeRham.DividedFrobenius
import TauCeti.RingTheory.Kaehler.DeRham.Surjective
import TauCeti.RingTheory.LocalRing.RingHom.Basic
import TauCeti.RingTheory.MilnorK.LogarithmicClass
import TauCeti.RingTheory.Smooth.CharZeroLift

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
Mathew.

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

universe u

namespace TauCeti.MilnorK

/-! ### Divided Frobenius operators on complexes -/

section DividedFrobenius

/- In this section `M` is an abelian group with a differential `d` and an operator `Φ` such that
`d Φ = p Φ d`. The hypothesis `htf` says that `p y ∈ p ^ (j + 1) M` implies `y ∈ p ^ j M`. The
hypotheses `hsurj` and `hinj` say that `Φ` induces a bijection from `M / p` onto the cohomology of
`M / p`. -/
variable {M : Type*} [AddCommGroup M] {p : ℕ} {d Φ : M →+ M}

/-- If `Φ y` lies in `dM + p ^ (k + 1) M`, then so does `y`. -/
private theorem descend_frobenius (hdd : ∀ x, d (d x) = 0)
    (hdΦ : ∀ x, d (Φ x) = p • Φ (d x))
    (htf : ∀ (j : ℕ) (y : M), (∃ z, p • y = p ^ (j + 1) • z) → ∃ z, y = p ^ j • z)
    (hsurj : ∀ η, (∃ z, d η = p • z) → ∃ ζ ξ η', η = Φ ζ + d ξ + p • η')
    (hinj : ∀ y, (∃ a b, Φ y = d a + p • b) → ∃ z, y = p • z) (k : ℕ) (y : M)
    (h : ∃ a b, Φ y = d a + p ^ (k + 1) • b) : ∃ a b, y = d a + p ^ (k + 1) • b := by
  induction k generalizing y with
  | zero =>
    obtain ⟨a, b, h⟩ := h
    obtain ⟨z, rfl⟩ := hinj y ⟨a, b, by simpa using h⟩
    exact ⟨0, z, by simp⟩
  | succ k ih =>
    obtain ⟨α, β, h⟩ := h
    obtain ⟨y', rfl⟩ := hinj y ⟨α, p ^ (k + 1) • β, by rw [h, smul_smul, ← pow_succ']⟩
    -- `dα` is divisible by `p`, so `α = Φ α₁ + d α₂ + p α₃` and `dα = p (Φ dα₁ + dα₃)`.
    obtain ⟨α₁, α₂, α₃, rfl⟩ := hsurj α ⟨Φ y' - p ^ (k + 1) • β, by
      rw [smul_sub, ← map_nsmul, h, smul_smul, ← pow_succ']; abel⟩
    obtain ⟨z, hz⟩ := htf (k + 1) (Φ y' - Φ (d α₁) - d α₃) ⟨β, by
      rw [smul_sub, smul_sub, ← map_nsmul, h, map_add, map_add, hdΦ, hdd, map_nsmul]; abel⟩
    obtain ⟨a, b, hab⟩ := ih (y' - d α₁) ⟨α₃, z, by rw [map_sub, ← hz]; abel⟩
    refine ⟨p • (α₁ + a), b, ?_⟩
    rw [map_nsmul, map_add, sub_eq_iff_eq_add'.mp hab, pow_succ' p (k + 1), mul_smul]
    simp only [smul_add]; abel

/-- If `Φ ω - ω ∈ dM + p M` and `p ^ k ω ∈ dM + p ^ (k + 1) M` for some `k`, then `ω ∈ p M`. -/
private theorem exists_eq_nsmul (hdd : ∀ x, d (d x) = 0)
    (hdΦ : ∀ x, d (Φ x) = p • Φ (d x))
    (htf : ∀ (j : ℕ) (y : M), (∃ z, p • y = p ^ (j + 1) • z) → ∃ z, y = p ^ j • z)
    (hsurj : ∀ η, (∃ z, d η = p • z) → ∃ ζ ξ η', η = Φ ζ + d ξ + p • η')
    (hinj : ∀ y, (∃ a b, Φ y = d a + p • b) → ∃ z, y = p • z) {ω : M}
    (hω : ∃ a b, Φ ω - ω = d a + p • b) (k : ℕ)
    (h : ∃ a b, p ^ k • ω = d a + p ^ (k + 1) • b) : ∃ z, ω = p • z := by
  induction k with
  | zero =>
    obtain ⟨a, b, h⟩ := h
    obtain ⟨a', b', h'⟩ := hω
    refine hinj ω ⟨a + a', b + b', ?_⟩
    rw [pow_zero, one_smul, zero_add, pow_one] at h
    rw [sub_eq_iff_eq_add.mp h', h, map_add, smul_add]; abel
  | succ k ih =>
    refine ih ?_
    obtain ⟨η, θ, h⟩ := h
    obtain ⟨μ, ν, hμ⟩ := hω
    obtain ⟨ζ, ξ, η', rfl⟩ := hsurj η ⟨p ^ k • ω - p ^ (k + 1) • θ, by
      rw [smul_sub, smul_smul, smul_smul, ← pow_succ', ← pow_succ', h]; abel⟩
    -- Divide `p ^ (k + 1) ω = d (Φ ζ + p η') + p ^ (k + 2) θ` by `p`.
    obtain ⟨z, hz⟩ := htf (k + 1) (p ^ k • ω - Φ (d ζ) - d η') ⟨θ, by
      rw [smul_sub, smul_sub, smul_smul, ← pow_succ', h, map_add, map_add, hdΦ, hdd, map_nsmul]
      abel⟩
    -- `Φ (p ^ k ω - dζ)` lies in `dM + p ^ (k + 1) M`, since `Φ ω = ω + dμ + p ν`.
    obtain ⟨a, b, hab⟩ := descend_frobenius hdd hdΦ htf hsurj hinj k (p ^ k • ω - d ζ)
      ⟨η' + p ^ k • μ, z + ν, by
        rw [map_sub, map_nsmul, sub_eq_iff_eq_add.mp hμ, map_add, map_nsmul, smul_add (p ^ (k + 1)),
          ← hz, smul_add, smul_add, smul_smul, ← pow_succ]
        abel⟩
    exact ⟨ζ + a, b, by rw [map_add, add_assoc, ← hab]; abel⟩

end DividedFrobenius

/-! ### The lift to characteristic zero -/

section Lift

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- Let `R` and `A` be rings with the same quotient `C` modulo `p ^ (j + 1)`. If multiplication by
`p` is injective on the forms on `R`, then `p y ∈ p ^ (j + 1) Ω` implies `y ∈ p ^ j Ω` for the forms
`y` on `A`. -/
private theorem exists_eq_pow_nsmul_of_nsmul_eq {R A C : Type*} [CommRing R] [CommRing A]
    [CommRing C] {j : ℕ} {u : R →ₐ[ℤ] C} {v : A →ₐ[ℤ] C} (hu : Function.Surjective u)
    (hv : Function.Surjective v)
    (hku : RingHom.ker (u : R →+* C) = Ideal.span {((p ^ (j + 1) : ℕ) : R)})
    (hkv : RingHom.ker (v : A →+* C) = Ideal.span {((p ^ (j + 1) : ℕ) : A)})
    (hR : Function.Injective fun y : ExteriorAlgebra R Ω[R⁄ℤ] ↦ p • y)
    {y : ExteriorAlgebra A Ω[A⁄ℤ]} (hy : ∃ z, p • y = p ^ (j + 1) • z) :
    ∃ z, y = p ^ j • z := by
  have hku' (w : ExteriorAlgebra R Ω[R⁄ℤ]) :
      KaehlerDeRham.map u w = 0 ↔ ∃ z, w = p ^ (j + 1) • z := by
    simpa only [Nat.cast_smul_eq_nsmul] using
      map_eq_zero_iff_exists_eq_smul (x := w) hu hku ((D ℤ R).map_natCast _)
  have hkv' (w : ExteriorAlgebra A Ω[A⁄ℤ]) :
      KaehlerDeRham.map v w = 0 ↔ ∃ z, w = p ^ (j + 1) • z := by
    simpa only [Nat.cast_smul_eq_nsmul] using
      map_eq_zero_iff_exists_eq_smul (x := w) hv hkv ((D ℤ A).map_natCast _)
  obtain ⟨y₀, hy₀⟩ := KaehlerDeRham.map_surjective hu (KaehlerDeRham.map v y)
  obtain ⟨z₀, hz₀⟩ := (hku' (p • y₀)).mp (by rw [map_nsmul, hy₀, ← map_nsmul, (hkv' _).mpr hy])
  obtain rfl : y₀ = p ^ j • z₀ := hR (by simpa only [smul_smul, ← pow_succ'] using hz₀)
  obtain ⟨w, hw⟩ := KaehlerDeRham.map_surjective hv (KaehlerDeRham.map u z₀)
  obtain ⟨z, hz⟩ := (hkv' (y - p ^ j • w)).mp (by
    rw [map_sub, map_nsmul, hw, ← hy₀, map_nsmul, sub_self])
  exact ⟨w + p • z, by rw [smul_add, smul_smul, ← pow_succ, ← hz, add_sub_cancel]⟩

/-- A finitely generated field extension `F` of `𝔽_p` is the quotient `A / p` of a `δ`-ring `A` such
that `p y ∈ p ^ (j + 1) Ω` implies `y ∈ p ^ j Ω` for the differential forms `y` on `A`. -/
private theorem exists_deltaRing_ker_eq_span {F : Type u} [Field F] [Algebra (ZMod p) F]
    [Algebra.EssFiniteType (ZMod p) F] :
    ∃ (A : Type u) (_ : CommRing A) (_ : DeltaRing p A) (f : A →ₐ[ℤ] F),
      Function.Surjective f ∧ RingHom.ker (f : A →+* F) = Ideal.span {(p : A)} ∧
      ∀ (j : ℕ) (y : ExteriorAlgebra A Ω[A⁄ℤ]), (∃ z, p • y = p ^ (j + 1) • z) →
        ∃ z, y = p ^ j • z := by
  obtain ⟨R, _, π, _, _, hπ, hker⟩ := exists_formallySmooth_int_ker_eq_span p (F := F)
  let I : Ideal R := Ideal.span {(p : R)}
  let A := AdicCompletion I R
  have hI : I.FG := ⟨{(p : R)}, by simp [I]⟩
  obtain ⟨φ, -, hφ⟩ := (DeltaRing.isFrobeniusLift_id_int (p := p)).exists_adicCompletion (R := R)
  have hregR : IsRegular (p : R) := isRegular_natCast.mpr fun a b hab ↦
    smul_right_injective _ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)
      (by simpa only [Nat.cast_smul_eq_nsmul] using hab)
  have hreg : IsRegular (p : A) := by simpa [A, I] using hregR.adicCompletion
  let _ : DeltaRing p A := .ofFrobeniusLift hreg φ hφ
  let v (m : ℕ) : A →ₐ[ℤ] R ⧸ I ^ m := (AdicCompletion.evalₐ I m).restrictScalars ℤ
  have hv (m : ℕ) : Function.Surjective (v m) := AdicCompletion.surjective_evalₐ I m
  have hkv (m : ℕ) : RingHom.ker (v m : A →+* R ⧸ I ^ m) = Ideal.span {((p ^ m : ℕ) : A)} := by
    refine (AdicCompletion.ker_evalₐ_eq_map_pow hI m).trans ?_
    rw [Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow, map_natCast,
      Nat.cast_pow]
  let q : R ⧸ I ^ 1 →+* F := Ideal.Quotient.lift _ π fun a ha ↦ by
    rw [pow_one] at ha
    exact RingHom.mem_ker.mp (hker.ge ha)
  have hq : Function.Injective q :=
    RingHom.lift_injective_of_ker_le_ideal _ _ (by rw [pow_one]; exact hker.le)
  have hq' : Function.Surjective q := Ideal.Quotient.lift_surjective_of_surjective _ _ hπ
  refine ⟨A, inferInstance, inferInstance, (q.comp (v 1 : A →+* R ⧸ I ^ 1)).toIntAlgHom,
    hq'.comp (hv 1),
    (RingHom.ker_comp_of_injective _ hq).trans (by rw [hkv, pow_one]), fun j y hy ↦ ?_⟩
  refine exists_eq_pow_nsmul_of_nsmul_eq (u := Ideal.Quotient.mkₐ ℤ (I ^ (j + 1)))
    (Ideal.Quotient.mkₐ_surjective _ _) (hv (j + 1)) ?_ (hkv (j + 1)) ?_ hy
  · refine (Ideal.Quotient.mkₐ_ker ℤ _).trans ?_
    rw [Ideal.span_singleton_pow, Nat.cast_pow]
  · have : Module.Flat ℤ (ExteriorAlgebra R Ω[R⁄ℤ]) := .trans ℤ R _
    exact fun a b hab ↦ smul_right_injective _ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)
      (by simpa only [Nat.cast_smul_eq_nsmul] using hab)

end Lift

/-! ### The main theorem -/

section Core

variable {p : ℕ} {F : Type*} [Field F]

/-- Let `A` be a ring with quotient `F = A / p`. If `p ^ k x = 0` in `K_*ᴹ(F)`, then `dlog x` lifts
to a form `ω` on `A` such that `p ^ k ω` is exact modulo `p ^ (k + 1)`. -/
private theorem exists_map_eq_dlog [CharP F p] {A : Type*} [CommRing A] {f : A →ₐ[ℤ] F}
    (hf : Function.Surjective f) (hker : RingHom.ker (f : A →+* F) = Ideal.span {(p : A)}) {k : ℕ}
    {x : MilnorK F} (hx : p ^ k • x = 0) : ∃ ω, KaehlerDeRham.map f ω = dlog ℤ x ∧
      ∃ a b, p ^ k • ω = extDeriv ℤ A a + p ^ (k + 1) • b := by
  -- Lift `x` to `x' ∈ K_*ᴹ(S)`, where `S = A / p ^ (k + 1)`. The form `p ^ k dlog x'` is exact.
  let S := A ⧸ Ideal.span {((p ^ (k + 1) : ℕ) : A)}
  let g : A →ₐ[ℤ] S := Ideal.Quotient.mkₐ ℤ _
  have hg : Function.Surjective g := Ideal.Quotient.mkₐ_surjective _ _
  let h : S →ₐ[ℤ] F := Ideal.Quotient.liftₐ _ f fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, map_natCast, Nat.cast_pow, CharP.cast_eq_zero, zero_pow k.succ_ne_zero, zero_mul]
  have hgh : h.comp g = f := Ideal.Quotient.liftₐ_comp ..
  have hh : Function.Surjective h := fun y ↦ (hf y).imp' g fun a ha ↦ by
    rw [← ha, ← hgh, AlgHom.comp_apply]
  have hkh : RingHom.ker (h : S →+* F) ≤ Ideal.span {(p : S)} := by
    intro z hz
    obtain ⟨a, rfl⟩ := hg z
    have ha : a ∈ RingHom.ker (f : A →+* F) := by rw [← hgh]; exact hz
    rw [hker] at ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    exact Ideal.mem_span_singleton.mpr ⟨g b, by rw [map_mul, map_natCast]⟩
  have hpS : IsNilpotent (p : S) := ⟨k + 1, by
    rw [← map_natCast g, ← map_pow, ← Nat.cast_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)⟩
  have : IsLocalHom (h : S →+* F) :=
    (h : S →+* F).isLocalHom_of_surjective_of_isNilpotent_ker hh fun z hz ↦ by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp (hkh (RingHom.mem_ker.mpr hz))
      exact (Commute.all _ _).isNilpotent_mul_right hpS
  obtain ⟨x', rfl⟩ := map_surjective (f := (h : S →+* F))
    (IsLocalRing.surjective_units_map_of_local_ringHom _ hh this) x
  obtain ⟨a, ha⟩ := dlog_sub_dlog_mem_range_extDeriv (A := ℤ) (h := (h : S →+* F)) hpS hh hkh
    (x := p ^ k • x') (y := 0) (by rw [map_nsmul, hx, map_zero])
  obtain ⟨a, rfl⟩ := KaehlerDeRham.map_surjective hg a
  obtain ⟨ω, hω⟩ := KaehlerDeRham.map_surjective hg (dlog ℤ x')
  refine ⟨ω, by rw [← map_dlog, ← hω, ← hgh, KaehlerDeRham.map_comp, DGAlgHom.comp_apply], a, ?_⟩
  obtain ⟨b, hb⟩ := (map_eq_zero_iff_exists_eq_smul (x := p ^ k • ω - extDeriv ℤ A a) hg
    (Ideal.Quotient.mkₐ_ker ℤ _) ((D ℤ A).map_natCast _)).mp (by
      rw [map_sub, map_nsmul, hω, ← (KaehlerDeRham.map g).map_d, ha, map_zero, sub_zero, map_nsmul,
        sub_self])
  exact ⟨b, by rw [← Nat.cast_smul_eq_nsmul A (p ^ (k + 1)), ← hb, add_sub_cancel]⟩

/-- **The key step.** Let `F = A / p` for a `δ`-ring `A` such that `p y ∈ p ^ (j + 1) Ω` implies
`y ∈ p ^ j Ω` for the forms `y` on `A`. If `p ^ k x = 0` in `K_*ᴹ(F)`, then `dlog x = 0`. -/
private theorem dlog_eq_zero_of_deltaRing [Fact p.Prime] [CharP F p] {A : Type*} [CommRing A]
    [DeltaRing p A] {f : A →ₐ[ℤ] F} (hf : Function.Surjective f)
    (hker : RingHom.ker (f : A →+* F) = Ideal.span {(p : A)})
    (htf : ∀ (j : ℕ) (y : ExteriorAlgebra A Ω[A⁄ℤ]), (∃ z, p • y = p ^ (j + 1) • z) →
      ∃ z, y = p ^ j • z) {k : ℕ} {x : MilnorK F} (hx : p ^ k • x = 0) : dlog ℤ x = 0 := by
  have hbij := bijective_inverseCartier_of_mem_fieldRange (R := ℤ) p (k := F) fun r ↦ by simp
  have hkf (w : ExteriorAlgebra A Ω[A⁄ℤ]) : KaehlerDeRham.map f w = 0 ↔ ∃ z, w = p • z := by
    simpa only [Nat.cast_smul_eq_nsmul] using
      map_eq_zero_iff_exists_eq_smul (x := w) hf hker ((D ℤ A).map_natCast p)
  obtain ⟨ω, hω, a, b, hab⟩ := exists_map_eq_dlog hf hker hx
  -- `f ω` represents its own image under `C⁻¹`.
  suffices h : ∃ z, ω = p • z by rw [← hω, (hkf _).mpr h]
  refine exists_eq_nsmul (p := p) (d := (extDeriv ℤ A).toAddMonoidHom)
    (Φ := (dividedFrobenius p A).toAddMonoidHom) (fun x ↦ extDeriv_extDeriv x)
    (fun x ↦ extDeriv_dividedFrobenius p x) htf (fun η hη ↦ ?_) (fun y hy ↦ ?_) (ω := ω) ?_ k
    ⟨a, b, hab⟩
  · obtain ⟨z, hz⟩ := hη
    have hz' : KaehlerDeRham.map f η ∈ (isDGAlgebra ℤ F).cycles := by
      rw [IsDGAlgebra.mem_cycles, (KaehlerDeRham.map f).map_d]
      exact (hkf _).mpr ⟨z, hz⟩
    obtain ⟨ζ, hζ⟩ := hbij.2 (Ideal.Quotient.mk _ ⟨_, hz'⟩)
    obtain ⟨ζ, rfl⟩ := KaehlerDeRham.map_surjective hf ζ
    rw [inverseCartier_map, eq_comm, IsDGAlgebra.quotientMk_eq_quotientMk_iff] at hζ
    obtain ⟨ξ, hξ⟩ := hζ
    obtain ⟨ξ, rfl⟩ := KaehlerDeRham.map_surjective hf ξ
    obtain ⟨η', hη'⟩ := (hkf (η - dividedFrobenius p A ζ - extDeriv ℤ A ξ)).mp (by
      rw [map_sub, map_sub, ← (KaehlerDeRham.map f).map_d, hξ, sub_self])
    exact ⟨ζ, ξ, η', by rw [← hη']; simp⟩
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
    obtain ⟨ξ, hξ⟩ := h
    obtain ⟨ξ, rfl⟩ := KaehlerDeRham.map_surjective hf ξ
    obtain ⟨b, hb⟩ := (hkf (dividedFrobenius p A ω - ω - extDeriv ℤ A ξ)).mp (by
      rw [map_sub, map_sub, ← (KaehlerDeRham.map f).map_d, hξ, sub_self])
    exact ⟨ξ, b, by rw [← hb]; simp⟩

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
  obtain ⟨A, _, _, f, hf, hker, htf⟩ := exists_deltaRing_ker_eq_span (p := p) (F := K)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have h := dlog_eq_zero_of_deltaRing hf hker htf (by rwa [map_nsmul] at hy)
  rw [IsScalarTower.algebraMap_eq E K F, ← map_map]
  exact (map_dlog (algebraMap K F).toIntAlgHom _).symm.trans (by rw [h, map_zero])

private theorem dlog_int_eq_zero_of_pow_nsmul_eq_zero {p : ℕ} [Fact p.Prime] [CharP F p] {k : ℕ}
    {x : MilnorK F} (hx : p ^ k • x = 0) : dlog ℤ x = 0 := by
  classical
  rw [← DirectSum.sum_support_decompose (degree F) x, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ dlog_int_eq_zero_of_mem_degree (p := p) (k := k)
    (SetLike.coe_mem _) ?_
  have h := congrArg (fun z ↦ (z n : MilnorK F))
    (map_nsmul (DirectSum.decomposeAddEquiv (degree F)) (p ^ k) x)
  rw [hx, map_zero] at h
  exact h.symm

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
