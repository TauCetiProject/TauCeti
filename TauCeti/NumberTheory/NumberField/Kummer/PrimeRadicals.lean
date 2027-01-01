/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.FieldTheory.Kummer.Pairing

/-!
# Radicals of primes over abelian number fields

Let `K` be a finite abelian extension of `ℚ`, let `r` be squarefree, and suppose that `K` contains
a primitive `r ^ 2`-th root of unity. Roots `α p ^ (r ^ 2) = p` of finitely many primes in a Galois
extension of `K` can be moved simultaneously: for every `r`-th root of unity `η` of `K` some
automorphism over `K` multiplies all of them by `η`.

The reason is that a positive rational number `a` with an `E`-th root in such a field, containing a
primitive `E`-th root of unity, satisfies `a ^ 2 = b ^ E` for a rational `b`.

## Main results

* `NumberField.exists_rat_pow_eq_sq_of_pow_eq`: the description of the positive rationals with an
  `E`-th root in `K`.
* `Rat.dvd_of_pow_sq_eq_sq_prod_zpow`: the resulting divisibility of the exponents of primes.
* `TauCeti.exists_algEquiv_forall_apply_eq_mul_of_forall_pow_eq_prod_zpow`: Kummer radicals can be
  moved by any roots of unity which respect their relations.
* `NumberField.exists_algEquiv_forall_apply_eq_mul_of_pow_sq_eq_prime`: the automorphism.
-/

public section

open ComplexConjugate

/-- Let `K` be an abelian number field containing a primitive `E`-th root of unity. If a positive
rational number `a` is an `E`-th power in `K`, then `a ^ 2` is an `E`-th power in `ℚ`. -/
theorem NumberField.exists_rat_pow_eq_sq_of_pow_eq {K : Type*} [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] {E : ℕ} [NeZero E] {ζ : K} (hζ : IsPrimitiveRoot ζ E) {a : ℚ}
    (ha : 0 < a) {g : K} (hg : g ^ E = algebraMap ℚ K a) : ∃ b : ℚ, b ^ E = a ^ 2 := by
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let := f.toRingHom.toAlgebra
  have : IsScalarTower ℚ K ℂ := .of_algebraMap_eq' f.comp_algebraMap.symm
  -- After multiplication by a root of unity, the root is the positive real one.
  set ρ : ℝ := (a : ℝ) ^ ((E : ℝ)⁻¹)
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hρ : ρ ^ E = (a : ℝ) := Real.rpow_inv_natCast_pow haR.le (NeZero.ne E)
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos haR _).ne'
  have hfζ : IsPrimitiveRoot (f ζ) E := hζ.map_of_injective f.toRingHom.injective
  have hg0 : g ≠ 0 := fun h ↦ ha.ne' <| (algebraMap ℚ K).injective <| by
    rw [← hg, h, zero_pow (NeZero.ne E), map_zero]
  have h1 : (f g / ρ) ^ E = 1 := by
    rw [div_pow, ← map_pow, hg, f.commutes, ← Complex.ofReal_pow, hρ, eq_ratCast,
      Complex.ofReal_ratCast, div_self (Rat.cast_ne_zero.mpr ha.ne')]
  obtain ⟨i, -, hi⟩ := hfζ.eq_pow_of_pow_eq_one h1
  set γ : K := g / ζ ^ i with hγdef
  have hfγ : f γ = ρ := by
    have hfg : f g ≠ 0 := (map_ne_zero f).mpr hg0
    rw [hγdef, map_div₀, map_pow, hi]
    field_simp
  have hγ : γ ^ E = algebraMap ℚ K a := by
    rw [hγdef, div_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, div_one, hg]
  have hγ0 : γ ≠ 0 := div_ne_zero hg0 (pow_ne_zero _ (hζ.ne_zero (NeZero.ne E)))
  -- Complex conjugation, read in `K`, fixes this root and inverts the roots of unity.
  set c : K ≃ₐ[ℚ] K := (Complex.conjAe.restrictScalars ℚ).restrictNormal K
  have hc (x : K) : f (c x) = conj (f x) :=
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) K x
  have hcγ : c γ = γ := f.toRingHom.injective <| show f (c γ) = f γ by
    rw [hc, hfγ, Complex.conj_ofReal]
  have hcroot (ω : K) (hω : ω ^ E = 1) : c ω = ω⁻¹ := f.toRingHom.injective <|
    show f (c ω) = f ω⁻¹ by
      rw [hc, map_inv₀, Complex.inv_eq_conj
        (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hω, map_one]) (NeZero.ne E))]
  -- The Galois group is abelian, so every automorphism fixes `γ ^ 2`.
  have hfix (t : K ≃ₐ[ℚ] K) : t (γ ^ 2) = γ ^ 2 := by
    set ω : K := t γ / γ with hωdef
    have hω : ω ^ E = 1 := by
      rw [hωdef, div_pow, ← map_pow, hγ, t.commutes, div_self]
      exact (map_ne_zero _).mpr ha.ne'
    have htγ : t γ = ω * γ := (div_mul_cancel₀ _ hγ0).symm
    have hω0 : ω ≠ 0 := div_ne_zero ((map_ne_zero t).mpr hγ0) hγ0
    have h : c (t γ) = t (c γ) := by
      rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_comm' c t]
    rw [hcγ, htγ, map_mul, hcroot ω hω, hcγ] at h
    have hsq : ω ^ 2 = 1 :=
      (sq ω).trans ((mul_eq_one_iff_inv_eq₀ hω0).mpr (mul_right_cancel₀ hγ0 h))
    rw [map_pow, htγ, mul_pow, hsq, one_mul]
  obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (γ ^ 2)).mpr hfix
  refine ⟨b, (algebraMap ℚ K).injective ?_⟩
  rw [map_pow, map_pow, hb, ← hγ, ← pow_mul, ← pow_mul, mul_comm]

/-- Let `r` be squarefree and let `S` be a finite set of primes. If the square of a monomial
`∏ p ∈ S, p ^ e p` is an `r ^ 2`-th power of a rational number, then `r` divides every `e p`. -/
theorem Rat.dvd_of_pow_sq_eq_sq_prod_zpow {r : ℕ} (hr : Squarefree r) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℤ) {b : ℚ}
    (h : b ^ r ^ 2 = (∏ p ∈ S, (p : ℚ) ^ e p) ^ 2) {p : ℕ} (hp : p ∈ S) : (r : ℤ) ∣ e p := by
  have : Fact p.Prime := ⟨hS p hp⟩
  have hne (q : ℕ) (hq : q ∈ S) : (q : ℚ) ^ e q ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hS q hq).ne_zero)
  have hval (T : Finset ℕ) (hT : T ⊆ S) :
      padicValRat p (∏ q ∈ T, (q : ℚ) ^ e q) = if p ∈ T then e p else 0 := by
    induction T using Finset.induction with
    | empty => simp
    | insert q T hq ih =>
      have hqS : q ∈ S := hT (Finset.mem_insert_self q T)
      have hTS : T ⊆ S := (Finset.subset_insert q T).trans hT
      have hqv : padicValRat p (q : ℚ) = if p = q then 1 else 0 := by
        split_ifs with hpq
        · rw [← hpq, padicValRat.self (hS p hp).one_lt]
        · have := Fact.mk (hS q hqS)
          rw [padicValRat.of_nat, multiplicity_primes hpq, Nat.cast_zero]
      rw [Finset.prod_insert hq, padicValRat.mul (hne q hqS)
        (Finset.prod_ne_zero_iff.mpr fun x hx ↦ hne x (hTS hx)), ih hTS, padicValRat.zpow, hqv]
      rcases eq_or_ne p q with rfl | hpq
      · simp [hq]
      · simp [hpq]
  have hv : ((r ^ 2 : ℕ) : ℤ) * padicValRat p b = 2 * e p := by
    have := congrArg (padicValRat p) h
    rw [padicValRat.pow, padicValRat.pow, hval S subset_rfl, ite_eq_left hp] at this
    exact_mod_cast this
  have h2 : r ^ 2 ∣ 2 * (e p).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr (Dvd.intro _ hv)
    rwa [Int.natAbs_natCast, Int.natAbs_mul] at this
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, ← Nat.prod_primeFactors_of_squarefree hr]
  refine Finset.prod_primes_dvd _ (fun l hl ↦ (Nat.prime_of_mem_primeFactors hl).prime)
    fun l hl ↦ ?_
  have hlp := Nat.prime_of_mem_primeFactors hl
  have hl2 : l ^ 2 ∣ 2 * (e p).natAbs :=
    (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hl) 2).trans h2
  by_contra hcon
  have := Nat.le_of_dvd two_pos
    (((hlp.coprime_iff_not_dvd.mpr hcon).pow_left 2).dvd_of_dvd_mul_right hl2)
  nlinarith [hlp.two_le]

/-- **Moving Kummer radicals simultaneously.** Let `K` contain the `n`-th roots of unity, let
`α i ^ n = u i` in a normal extension `F` of `K`, and let `η i` be `n`-th roots of unity. Suppose
that every relation `y ^ n = ∏ i, u i ^ e i` in `K` is respected by the `η i`. Then some
automorphism of `F` over `K` sends every `α i` to `η i * α i`. -/
theorem TauCeti.exists_algEquiv_forall_apply_eq_mul_of_forall_pow_eq_prod_zpow {K F ι : Type*}
    [Field K] [Field F] [Algebra K F] [Normal K F] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]
    [Fintype ι] (u : ι → Kˣ) {α : ι → F} (hα : ∀ i, α i ^ n = algebraMap K F (u i))
    (η : ι → rootsOfUnity n K)
    (hη : ∀ (e : ι → ℤ) (y : Kˣ), y ^ n = ∏ i, u i ^ e i → ∏ i, η i ^ e i = 1) :
    ∃ σ : F ≃ₐ[K] F, ∀ i, σ (α i) = algebraMap K F ((η i : Kˣ) : K) * α i := by
  classical
  set Δ : Subgroup Kˣ := Subgroup.closure (Set.range u) with hΔ
  have hu (i : ι) : u i ∈ Δ := Subgroup.subset_closure (Set.mem_range_self i)
  -- The monomials in the `u i`, as a surjection from the exponent vectors onto `Δ`.
  let g : Multiplicative (ι → ℤ) →* Δ :=
    { toFun e := ⟨∏ i, u i ^ e.toAdd i, prod_mem fun i _ ↦ zpow_mem (hu i) _⟩
      map_one' := by ext1; simp
      map_mul' a b := by ext1; simp [zpow_add, Finset.prod_mul_distrib] }
  have hg : Function.Surjective g := fun x ↦ by
    obtain ⟨e, he⟩ := Subgroup.mem_closure_range_iff_of_fintype.mp x.property
    exact ⟨.ofAdd e, Subtype.ext he.symm⟩
  let f : Multiplicative (ι → ℤ) →* rootsOfUnity n K :=
    { toFun e := ∏ i, η i ^ e.toAdd i
      map_one' := by simp
      map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib] }
  set N := (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf Δ
  have hker : ((QuotientGroup.mk' N).comp g).ker ≤ f.ker := fun e he ↦ by
    obtain ⟨y, hy⟩ := Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp he)
    exact hη e.toAdd y hy
  let χ : Δ ⧸ N →* rootsOfUnity n K :=
    ((QuotientGroup.mk' N).comp g).liftOfSurjective
      ((QuotientGroup.mk'_surjective N).comp hg) ⟨f, hker⟩
  have hsingle {M : Type _} [CommGroup M] (v : ι → M) (i : ι) :
      ∏ j, v j ^ (Pi.single i (1 : ℤ) : ι → ℤ) j = v i := by
    simp [Pi.single_apply, apply_ite]
  have hχ (i : ι) : χ (QuotientGroup.mk ⟨u i, hu i⟩) = η i := by
    have hx : g (.ofAdd (Pi.single i 1)) = ⟨u i, hu i⟩ := Subtype.ext (hsingle u i)
    rw [← hx]
    exact (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans (hsingle η i)
  have hroots (a : Kˣ) (ha : a ∈ Δ) : ∃ x : F, x ^ n = algebraMap K F a := by
    obtain ⟨e, he⟩ := Subgroup.mem_closure_range_iff_of_fintype.mp ha
    refine ⟨∏ i, α i ^ e i, ?_⟩
    rw [he, Units.coe_prod, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hα]
  have : (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex Δ := by
    have hfg : Δ.FG := (Subgroup.fg_iff Δ).mpr ⟨_, hΔ.symm, Set.finite_range u⟩
    have := Subgroup.isFiniteRelIndex_map_powMonoidHom_of_fg hfg (NeZero.ne n)
    exact ⟨fun h ↦ this.relIndex_ne_zero
      (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.map_le_range _ _) h)⟩
  obtain ⟨τ, hτ⟩ := (TauCeti.kummerPairingEquiv hroots).surjective χ
  refine ⟨τ.liftNormal F, fun i ↦ ?_⟩
  set β : TauCeti.kummerField F n Δ := ⟨α i, TauCeti.mem_kummerField_of_pow_eq (hu i) (hα i)⟩
  have hτβ : τ β = algebraMap K _ ((η i : Kˣ) : K) * β := by
    have hβ : β ^ n = algebraMap K _ ((u i : Kˣ) : K) := Subtype.ext <| by simpa [β] using hα i
    rw [TauCeti.apply_eq_algebraMap_kummerPairing_mul hroots τ ⟨u i, hu i⟩ hβ,
      ← TauCeti.kummerPairingEquiv_apply, hτ, hχ]
  have := τ.liftNormal_commutes F β
  rwa [hτβ, map_mul] at this

/-- **Simultaneous moving of radicals of primes.** Let `K` be an abelian number field containing a
primitive `r ^ 2`-th root of unity, with `r` squarefree, and let `α p` be `r ^ 2`-th roots of the
primes `p` of a finite set `S` in a normal extension `F` of `K`. For every `r`-th root of unity `η`
of `K`, some automorphism of `F` over `K` sends every `α p` to `η * α p`. -/
theorem NumberField.exists_algEquiv_forall_apply_eq_mul_of_pow_sq_eq_prime {K F : Type*} [Field K]
    [NumberField K] [IsAbelianGalois ℚ K] [Field F] [Algebra K F] [Normal K F] {r : ℕ}
    (hr : Squarefree r) {ζ : K} (hζ : IsPrimitiveRoot ζ (r ^ 2)) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {α : ℕ → F} (hα : ∀ p ∈ S, α p ^ r ^ 2 = p) {η : K}
    (hη : η ^ r = 1) : ∃ σ : F ≃ₐ[K] F, ∀ p ∈ S, σ (α p) = algebraMap K F η * α p := by
  have : NeZero (r ^ 2) := ⟨pow_ne_zero 2 hr.ne_zero⟩
  have : HasEnoughRootsOfUnity K (r ^ 2) := ⟨⟨ζ, hζ⟩, rootsOfUnity.isCyclic K (r ^ 2)⟩
  let u (p : S) : Kˣ := Units.mk0 ((p : ℕ) : K) (Nat.cast_ne_zero.mpr (hS p p.property).ne_zero)
  let ηu : rootsOfUnity (r ^ 2) K :=
    rootsOfUnity.mkOfPowEq η (by rw [sq, pow_mul, hη, one_pow])
  have hηu : ηu ^ r = 1 := by
    ext
    simpa [ηu] using hη
  have hu (p : S) : α p ^ r ^ 2 = algebraMap K F (u p) := by simpa [u] using hα p p.property
  -- A monomial which is an `r ^ 2`-th power in `K` has all exponents divisible by `r`.
  have hrel (e : S → ℤ) (y : Kˣ) (hy : y ^ r ^ 2 = ∏ p, u p ^ e p) : ∏ p, ηu ^ e p = 1 := by
    let e' (p : ℕ) : ℤ := if h : p ∈ S then e ⟨p, h⟩ else 0
    have he' (p : S) : e' p = e p := dite_eq_left p.property
    have hya : (y : K) ^ r ^ 2 = algebraMap ℚ K (∏ p ∈ S, (p : ℚ) ^ e' p) := by
      have := congrArg Units.val hy
      rw [Units.val_pow_eq_pow_val] at this
      rw [this, ← Finset.prod_coe_sort S]
      simp [u, he']
    refine Finset.prod_eq_one fun p _ ↦ ?_
    obtain ⟨b, hb⟩ := exists_rat_pow_eq_sq_of_pow_eq hζ (Finset.prod_pos fun q hq ↦
      zpow_pos (Nat.cast_pos.mpr (hS q hq).pos) _) hya
    obtain ⟨m, hm⟩ := he' p ▸ Rat.dvd_of_pow_sq_eq_sq_prod_zpow hr hS e' hb p.property
    rw [hm, zpow_mul, zpow_natCast, hηu, one_zpow]
  obtain ⟨σ, hσ⟩ := TauCeti.exists_algEquiv_forall_apply_eq_mul_of_forall_pow_eq_prod_zpow u
    (α := fun p : S ↦ α p) hu (fun _ ↦ ηu) hrel
  exact ⟨σ, fun p hp ↦ by simpa [ηu] using hσ ⟨p, hp⟩⟩
