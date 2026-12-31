/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Module.ProjectiveLattice.Determinant
import TauCeti.Algebra.Divisibility.Hom
import TauCeti.RingTheory.Flat.BaseChangeSubmodule
import TauCeti.RingTheory.Flat.SubmoduleDescent
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Descent of lattices in `A[1/n]^ι`

Let `n` be a natural number and `A → B` a map of commutative rings such that `n` is a nonzerodivisor
on `B`. We study when a finite projective `B`-lattice in `B[1/n]^ι` is the base change of a lattice
over `A`.

Base change of lattices is injective as soon as `A ⧸ (n) → B ⧸ (n)` is injective. For existence,
assume that `A` is `(n)`-adically complete and that `B ⧸ n B` is faithfully flat over `A ⧸ (n)`; it
is not assumed that `B` is flat over `A`. Let `i₁, i₂ : B → C` be maps of `A`-algebras such that `n`
is also a nonzerodivisor on `C` and `b ⊗ b' ↦ i₁ b * i₂ b'` is an isomorphism `B ⊗[A] B → C` modulo
`n`. Then a lattice over `B` whose base changes along `i₁` and `i₂` agree is the base change of a
unique lattice over `A`. The proof multiplies the lattice into `B^ι` by a power of `n`, so that it
contains `nᵏ B^ι` for some `k`, and applies descent of submodules along algebras flat modulo `n`.

This applies to the Witt vectors `A = W(R)`, `B = W(S)`, `C = W(S ⊗[R] S)` of a faithfully flat map
`R → S` of perfect rings of characteristic `p`, with `n = p`.

## Main results

* `TauCeti.ProjectiveLattice.compLeft_mem_awayNatCastBaseChange_iff_mem`,
  `TauCeti.ProjectiveLattice.awayNatCastBaseChange_injective`: a lattice is recovered from its base
  change along `f : A →+* B` if `A ⧸ (n) → B ⧸ (n)` is injective.
* `TauCeti.ProjectiveLattice.awayNatCastBaseChange_le_awayNatCastBaseChange_iff`,
  `TauCeti.ProjectiveLattice.isBoundedBy_awayNatCastBaseChange_iff`: under the same hypothesis, base
  change reflects inclusions, and also bounds if `n` is a nonzerodivisor on `A`.
* `TauCeti.ProjectiveLattice.hasDeterminant_natCast_pow_awayNatCastBaseChange_iff`: if moreover `n`
  is a nonzerodivisor on `A`, base change reflects the property to have determinant `n ^ N`.
* `TauCeti.ProjectiveLattice.exists_forall_mem_iff_compLeft_mem`: if `A` is a Dedekind domain and
  `A ⧸ (n) → B ⧸ (n)` is injective, the vectors over `A` in a lattice over `B` form a lattice.
* `TauCeti.ProjectiveLattice.existsUnique_awayNatCastBaseChange_eq`: effective descent.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §4 and §8.
-/

public section

open Pointwise

namespace TauCeti.ProjectiveLattice

section Separated

variable {A B : Type*} [CommRing A] [CommRing B] {n : ℕ} {ι : Type*} [Finite ι]
  (f : A →+* B) [FaithfulSMul B (Localization.Away (n : B))]

/-- An element of `Λ` whose image is `n` times an element of the base change of `Λ` is `n` times
an element of `Λ`, if `A ⧸ (n) → B ⧸ (n)` is injective. -/
private theorem exists_smul_eq_of_compLeft_eq_smul
    (hf : ∀ a : A, (n : B) ∣ f a → (n : A) ∣ a)
    {Λ : ProjectiveLattice A (Localization.Away (n : A)) (ι → Localization.Away (n : A))}
    {v : ι → Localization.Away (n : A)} (hv : v ∈ Λ) {w : ι → Localization.Away (n : B)}
    (hw : w ∈ Λ.awayNatCastBaseChange f)
    (h : (Localization.awayNatCastMap n f).compLeft ι v = (n : B) • w) :
    ∃ v' ∈ Λ, (n : A) • v' = v := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap n f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap n f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast n f
  have hbc : IsBaseChange (Localization.Away (n : B)) ((Algebra.linearMap
      (Localization.Away (n : A)) (Localization.Away (n : B))).compLeft ι) :=
    .finitePow ι (.linearMap _ _)
  let e := Λ.baseChangeEquiv B (Submonoid.powers (n : A)) hbc
  rw [awayNatCastBaseChange_eq_baseChange] at hw
  have hmap : Ideal.map (algebraMap A B) (Ideal.span {(n : A)}) = Ideal.span {(n : B)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have key : (⟨v, hv⟩ : Λ.toSubmodule) ∈
      Ideal.span {(n : A)} • (⊤ : Submodule A Λ.toSubmodule) := by
    refine Module.Flat.mem_smul_top_of_one_tmul_mem (S := B) (fun a ha ↦ ?_) ?_
    · rw [Ideal.mem_comap, hmap, Ideal.mem_span_singleton] at ha
      exact Ideal.mem_span_singleton.mpr (hf a ha)
    · rw [hmap, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
      refine ⟨e.symm ⟨w, hw⟩, trivial, e.injective (Subtype.ext ?_)⟩
      rw [map_smul, LinearEquiv.apply_symm_apply,
        Λ.baseChangeEquiv_tmul (Submonoid.powers (n : A)) hbc, one_smul]
      exact h.symm
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at key
  obtain ⟨v', -, hv'⟩ := key
  exact ⟨v', v'.property, congrArg Subtype.val hv'⟩

/-- If `n` is a nonzerodivisor on `B` and `A ⧸ (n) → B ⧸ (n)` is injective, a vector lies in a
lattice `Λ` over `A` exactly when its image lies in the base change of `Λ` to `B`. -/
theorem compLeft_mem_awayNatCastBaseChange_iff_mem
    (hf : ∀ a : A, (n : B) ∣ f a → (n : A) ∣ a)
    {Λ : ProjectiveLattice A (Localization.Away (n : A)) (ι → Localization.Away (n : A))}
    {v : ι → Localization.Away (n : A)} :
    (Localization.awayNatCastMap n f).compLeft ι v ∈ Λ.awayNatCastBaseChange f ↔ v ∈ Λ := by
  refine ⟨fun hv ↦ ?_, compLeft_mem_awayNatCastBaseChange f⟩
  have hu : IsUnit (algebraMap A (Localization.Away (n : A)) n) :=
    IsLocalization.Away.algebraMap_isUnit _
  -- Some `n ^ k` multiplies `v` into `Λ`; remove the factors `n` one at a time.
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (Submodule.span_eq_top_iff_forall_exists_smul_mem
    (Submonoid.powers (n : A))).mp Λ.span_eq_top v
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    refine ih ?_
    obtain ⟨v', hv', h⟩ := exists_smul_eq_of_compLeft_eq_smul f hf hk
      (w := (n : B) ^ k • (Localization.awayNatCastMap n f).compLeft ι v)
      (SMulMemClass.smul_mem _ hv) (by ext; simp [pow_succ', mul_smul])
    have : v' = (n : A) ^ k • v := by
      ext i
      have := congrFun h i
      simp only [pow_succ', mul_smul, Pi.smul_apply] at this
      rw [Algebra.smul_def, Algebra.smul_def (n : A) ((n : A) ^ k • v i)] at this
      exact hu.mul_left_cancel this
    exact this ▸ hv'

/-- If `n` is a nonzerodivisor on `B` and `A ⧸ (n) → B ⧸ (n)` is injective, a lattice over `A` is
determined by its base change to `B`. -/
theorem awayNatCastBaseChange_injective (hf : ∀ a : A, (n : B) ∣ f a → (n : A) ∣ a) :
    Function.Injective (awayNatCastBaseChange (n := n) (ι := ι) f) := fun Λ Λ' h ↦ ext fun v ↦ by
  rw [← compLeft_mem_awayNatCastBaseChange_iff_mem f hf, h,
    compLeft_mem_awayNatCastBaseChange_iff_mem f hf]

/-- If `n` is a nonzerodivisor on `B` and `A ⧸ (n) → B ⧸ (n)` is injective, base change to `B`
reflects inclusions of lattices. -/
theorem awayNatCastBaseChange_le_awayNatCastBaseChange_iff
    (hf : ∀ a : A, (n : B) ∣ f a → (n : A) ∣ a)
    {Λ Λ' : ProjectiveLattice A (Localization.Away (n : A)) (ι → Localization.Away (n : A))} :
    Λ.awayNatCastBaseChange f ≤ Λ'.awayNatCastBaseChange f ↔ Λ ≤ Λ' :=
  ⟨fun h _ hv ↦ (compLeft_mem_awayNatCastBaseChange_iff_mem f hf).mp
    (h (compLeft_mem_awayNatCastBaseChange f hv)), awayNatCastBaseChange_mono f⟩

/-- **The vectors over `A` in a lattice over `B` form a lattice.** Let `A` be a Dedekind domain, let
`n` be a nonzerodivisor on `B` and let `A ⧸ (n) → B ⧸ (n)` be injective. For a lattice `Λ` over `B`,
the vectors of `A[1/n]^ι` whose image lies in `Λ` form a lattice over `A`. -/
theorem exists_forall_mem_iff_compLeft_mem [IsDedekindDomain A]
    (hf : ∀ a : A, (n : B) ∣ f a → (n : A) ∣ a)
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    ∃ N : ProjectiveLattice A (Localization.Away (n : A)) (ι → Localization.Away (n : A)),
      ∀ v, v ∈ N ↔ (Localization.awayNatCastMap n f).compLeft ι v ∈ Λ := by
  have : FaithfulSMul A (Localization.Away (n : A)) := by
    rw [IsLocalization.Away.faithfulSMul_iff_isRegular (n : A)]
    refine .of_ne_zero fun hn ↦ one_ne_zero (α := A) ?_
    -- If `n = 0` in `A`, then `B` is the zero ring and hence `n` divides `1`.
    have : Subsingleton B := isRegular_iff_subsingleton.1 <| by
      simpa [← map_natCast f, hn] using
        (IsLocalization.Away.faithfulSMul_iff_isRegular (n : B) _).1 ‹_›
    simpa [hn] using hf 1 ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Λ.exists_isBoundedBy (.powers (n : B))
  let N := Λ.toSubmodule.comap ((Localization.awayNatCastSemilinearMap n f).compLeftSemilinear ι)
  have hN (v) : v ∈ N ↔ (Localization.awayNatCastMap n f).compLeft ι v ∈ Λ := by
    rw [Submodule.mem_comap, mem_toSubmodule,
      ← Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap]
  -- `N` lies between `n ^ m` and `n ^ (-m)` times the standard lattice.
  have hle (v) (hv : v ∈ N) : (n : A) ^ m • v ∈ standard A (Localization.Away (n : A)) ι := by
    rw [← compLeft_mem_awayNatCastBaseChange_iff_mem f hf, awayNatCastBaseChange_standard,
      Localization.compLeft_awayNatCastMap_smul, map_pow, map_natCast]
    exact (isBoundedBy_iff.1 hm).2 _ ((hN v).1 hv)
  have hge (v) (hv : v ∈ standard A (Localization.Away (n : A)) ι) : (n : A) ^ m • v ∈ N := by
    rw [hN, Localization.compLeft_awayNatCastMap_smul, map_pow, map_natCast]
    refine (isBoundedBy_iff.1 hm).1 _ ?_
    rw [← awayNatCastBaseChange_standard f]
    exact compLeft_mem_awayNatCastBaseChange f hv
  have hu : IsUnit (algebraMap A (Localization.Away (n : A)) (n ^ m)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit _).pow m
  have hfg : N.FG := by
    refine Submodule.fg_of_fg_map_injective (LinearMap.lsmul A _ ((n : A) ^ m)) ?_
      (.of_le (standard A (Localization.Away (n : A)) ι).fg ?_)
    · intro v w h
      exact hu.isSMulRegular (ι → Localization.Away (n : A))
        (by simpa only [algebraMap_smul, LinearMap.lsmul_apply] using h)
    · rintro _ ⟨v, hv, rfl⟩
      exact hle v hv
  refine ⟨⟨N, hfg, ?_, ?_⟩, hN⟩
  · have := Module.Finite.iff_fg.2 hfg
    have := Module.finitePresentation_of_finite A N
    exact Module.Flat.projective_of_finitePresentation
  · refine (Submodule.span_eq_top_iff_forall_exists_smul_mem (.powers (n : A))).2 fun v ↦ ?_
    obtain ⟨_, ⟨r, rfl⟩, hr⟩ := (Submodule.span_eq_top_iff_forall_exists_smul_mem
      (.powers (n : A))).1 (standard A (Localization.Away (n : A)) ι).span_eq_top v
    exact ⟨n ^ m * n ^ r, ⟨m + r, pow_add _ _ _⟩, by simpa only [mul_smul] using hge _ hr⟩

/-- If `n` is a nonzerodivisor on `A` and `B` and `A ⧸ (n) → B ⧸ (n)` is injective, a lattice over
`A` is bounded by `s` exactly when its base change to `B` is bounded by the image of `s`. -/
theorem isBoundedBy_awayNatCastBaseChange_iff [FaithfulSMul A (Localization.Away (n : A))]
    (hf : ∀ a : A, (n : B) ∣ f a → (n : A) ∣ a) {s : A}
    {Λ : ProjectiveLattice A (Localization.Away (n : A)) (ι → Localization.Away (n : A))} :
    (Λ.awayNatCastBaseChange f).IsBoundedBy (f s) ↔ Λ.IsBoundedBy s := by
  refine ⟨fun h ↦ ?_, .awayNatCastBaseChange f⟩
  rw [isBoundedBy_iff] at h ⊢
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [← compLeft_mem_awayNatCastBaseChange_iff_mem f hf,
      Localization.compLeft_awayNatCastMap_smul]
    refine h.1 _ ?_
    rw [← awayNatCastBaseChange_standard f]
    exact compLeft_mem_awayNatCastBaseChange f hv
  · rw [← compLeft_mem_awayNatCastBaseChange_iff_mem f hf,
      Localization.compLeft_awayNatCastMap_smul, awayNatCastBaseChange_standard]
    exact h.2 _ (compLeft_mem_awayNatCastBaseChange f hv)

/-- If `n` is a nonzerodivisor on `A` and `B` and `A ⧸ (n) → B ⧸ (n)` is injective, a lattice over
`A` has determinant `n ^ N` exactly when its base change to `B` does. -/
theorem hasDeterminant_natCast_pow_awayNatCastBaseChange_iff {ι : Type*} [Fintype ι]
    [FaithfulSMul A (Localization.Away (n : A))] (hf : ∀ a : A, (n : B) ∣ f a → (n : A) ∣ a) {N : ℕ}
    {Λ : ProjectiveLattice A (Localization.Away (n : A)) (ι → Localization.Away (n : A))} :
    (Λ.awayNatCastBaseChange f).HasDeterminant ((n : B) ^ N) ↔ Λ.HasDeterminant ((n : A) ^ N) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using h.awayNatCastBaseChange f⟩
  have hle : Λ ≤ standard _ _ ι := by
    rw [← awayNatCastBaseChange_le_awayNatCastBaseChange_iff f hf, awayNatCastBaseChange_standard]
    exact h.le_standard
  have hb : Λ.IsBoundedBy ((n : A) ^ N) := by
    rw [← isBoundedBy_awayNatCastBaseChange_iff f hf, map_pow, map_natCast]
    exact h.isBoundedBy
  have hI := (minorsIdeal_integral_awayNatCastBaseChange f hle _).symm.trans
    (hasDeterminant_iff.mp h).2
  -- The ideal `I` of maximal minors of `Λ` divides some `(n ^ M)`, say `I * J = (n ^ M)`.
  obtain ⟨J, k, hJ⟩ := hb.exists_minorsIdeal_integral_mul_eq_span_pow hle
  set I := Λ.integral.minorsIdeal (Fintype.card ι)
  rw [← pow_mul] at hJ
  set M := N * k
  have hreg : IsRegular (f n) := by
    rw [map_natCast]
    exact (IsLocalization.Away.faithfulSMul_iff_isRegular _ (Localization.Away (n : B))).mp
      inferInstance
  have hdvd (m : ℕ) {a : A} (ha : f a ∈ Ideal.span {(n : B) ^ m}) : (n : A) ^ m ∣ a :=
    pow_dvd_of_map_pow_dvd f hreg (by simpa using hf) <| by
      simpa using Ideal.mem_span_singleton.mp ha
  refine hasDeterminant_iff.mpr ⟨hle, le_antisymm (fun x hx ↦ Ideal.mem_span_singleton.mpr <|
    hdvd N (hI ▸ Ideal.mem_map_of_mem f hx)) ?_⟩
  -- Over `B` the ideal `I` becomes `(n ^ N)`, so `(n ^ N) * J ⊆ (n ^ M)`.
  have h₁ : Ideal.span {(n : A) ^ N} * J ≤ Ideal.span {(n : A) ^ M} := by
    refine Ideal.span_singleton_mul_le_iff.mpr fun y hy ↦ Ideal.mem_span_singleton.mpr (hdvd M ?_)
    have : (n : B) ^ N * f y ∈ I.map f * J.map f :=
      Ideal.mul_mem_mul (hI ▸ Ideal.mem_span_singleton_self _) (Ideal.mem_map_of_mem f hy)
    simpa [← Ideal.map_mul, hJ, Ideal.map_span] using this
  -- Multiply by `I` and cancel `n ^ M`.
  have hregA := (IsLocalization.Away.isSMulRegular_of_faithfulSMul (n : A)
    (Localization.Away (n : A))).pow M
  refine hregA.span_singleton_mul_right_mono.mp ?_
  calc Ideal.span {(n : A) ^ M} * Ideal.span {(n : A) ^ N}
      = Ideal.span {(n : A) ^ N} * J * I := by rw [← hJ]; ring
    _ ≤ Ideal.span {(n : A) ^ M} * I := Ideal.mul_mono_left h₁

end Separated

section Effective

variable {n : ℕ} {ι : Type*}

variable (n ι) in
/-- The map `v ↦ n⁻ᵐ v` from `Aⁿ` to `A[1/n]ⁿ`. -/
private noncomputable def divPow (A : Type*) [CommRing A] (m : ℕ) :
    (ι → A) →ₗ[A] ι → Localization.Away (n : A) :=
  (IsLocalization.Away.invSelf (n : A) : Localization.Away (n : A)) ^ m •
    (Algebra.linearMap A (Localization.Away (n : A))).compLeft ι

section divPow

variable {A : Type*} [CommRing A] {m : ℕ}

private theorem divPow_apply (v : ι → A) (i : ι) :
    divPow n ι A m v i = IsLocalization.Away.invSelf (n : A) ^ m * algebraMap A _ (v i) := rfl

private theorem pow_smul_divPow (v : ι → A) :
    (n : A) ^ m • divPow n ι A m v =
      (Algebra.linearMap A (Localization.Away (n : A))).compLeft ι v := by
  ext i
  rw [Pi.smul_apply, Algebra.smul_def, map_pow, mul_comm, LinearMap.compLeft_apply,
    Function.comp_apply, Algebra.linearMap_apply]
  exact IsLocalization.Away.eq_mul_invSelf_pow_iff.mp ((divPow_apply v i).trans (mul_comm _ _))

private theorem divPow_injective [FaithfulSMul A (Localization.Away (n : A))] :
    Function.Injective (divPow n ι A m) := fun v w h ↦ funext fun i ↦
  FaithfulSMul.algebraMap_injective A (Localization.Away (n : A)) <| by
    have := congrArg ((n : A) ^ m • ·) h
    simp only [pow_smul_divPow] at this
    exact congrFun this i

private theorem compLeft_divPow {B : Type*} [CommRing B] (f : A →+* B) (v : ι → A) :
    (Localization.awayNatCastMap n f).compLeft ι (divPow n ι A m v) = divPow n ι B m (f ∘ v) := by
  ext i
  simp [divPow_apply]

end divPow

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Finite ι]

/-- A finite projective submodule `P` of `A^ι` containing `nᵏ A^ι` gives a lattice `n⁻ᵐ P` in
`A[1/n]^ι`. -/
private theorem exists_toSubmodule_eq_map_divPow [FaithfulSMul A (Localization.Away (n : A))]
    (P : Submodule A (ι → A)) [Module.Finite A P] [Module.Projective A P] {k : ℕ}
    (hP : ∀ v, (n : A) ^ k • v ∈ P) (m : ℕ) :
    ∃ Λ : ProjectiveLattice A (Localization.Away (n : A)) (ι → Localization.Away (n : A)),
      Λ.toSubmodule = P.map (divPow n ι A m) := by
  let e := P.equivMapOfInjective _ (divPow_injective (n := n) (m := m))
  refine ⟨⟨P.map (divPow n ι A m), Module.Finite.iff_fg.mp (.equiv e), .of_equiv e,
    (Submodule.span_eq_top_iff_forall_exists_smul_mem (Submonoid.powers (n : A))).mpr
      fun v ↦ ?_⟩, rfl⟩
  -- `v = n⁻ʲ a` for some `a : A^ι`, so `n ^ (k + j) • v = n⁻ᵐ (n ^ m • n ^ k • a)`.
  obtain ⟨⟨_, j, rfl⟩, hj⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers (n : A)) v
  choose a ha using hj
  have hv : (n : A) ^ j • v = (Algebra.linearMap A (Localization.Away (n : A))).compLeft ι a :=
    funext fun i ↦ (ha i).symm
  refine ⟨_, ⟨k + j, rfl⟩, (n : A) ^ m • (n : A) ^ k • a, P.smul_mem _ (hP a), ?_⟩
  rw [map_smul, pow_smul_divPow, map_smul, ← hv, smul_smul, ← pow_add]

/-- A lattice `Λ` in `B[1/n]^ι` is `n⁻ᵐ N` for a submodule `N` of `B^ι` containing `nᵏ B^ι`. -/
private theorem exists_numerators [FaithfulSMul B (Localization.Away (n : B))]
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))) :
    ∃ m k, ∃ N : Submodule B (ι → B), (∀ v, (n : B) ^ k • v ∈ N) ∧
      N.map (divPow n ι B m) = Λ.toSubmodule := by
  obtain ⟨_, ⟨m, rfl⟩, hb⟩ := Λ.exists_isBoundedBy (Submonoid.powers (n : B))
  obtain ⟨h₁, h₂⟩ := isBoundedBy_iff.mp hb
  refine ⟨m, m + m, Λ.toSubmodule.comap (divPow n ι B m), fun v ↦ ?_, ?_⟩
  · rw [Submodule.mem_comap, map_smul, pow_add, mul_smul, pow_smul_divPow]
    exact h₁ _ (mem_standard.mpr fun i ↦ ⟨v i, rfl⟩)
  · refine Submodule.map_comap_eq_self fun v hv ↦ ?_
    choose w hw using mem_standard.mp (h₂ v hv)
    refine ⟨w, funext fun i ↦ ?_⟩
    rw [divPow_apply, hw, mul_comm]
    exact (IsLocalization.Away.eq_mul_invSelf_pow_iff.mpr <| by
      rw [Pi.smul_apply, Algebra.smul_def, map_pow, mul_comm]).symm

variable [FaithfulSMul C (Localization.Away (n : C))]

/-- The base change of `Λ` along `i`, in terms of the submodule of numerators. -/
private theorem toSubmodule_awayNatCastBaseChange_eq_map
    {Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B))}
    {m : ℕ} {N : Submodule B (ι → B)} (hΛ : N.map (divPow n ι B m) = Λ.toSubmodule)
    (i : B →+* C) : (Λ.awayNatCastBaseChange i).toSubmodule =
      (Submodule.span C ((i ∘ ·) '' (N : Set (ι → B)))).map (divPow n ι C m) := by
  rw [toSubmodule_awayNatCastBaseChange, ← coe_toSubmodule, ← hΛ, Submodule.map_span,
    Submodule.map_coe, Set.image_image, Set.image_image]
  simp only [compLeft_divPow]

/-- **Descent of lattices.** Let `A` be `(n)`-adically complete and `B` an `A`-algebra with
`B ⧸ n B` faithfully flat over `A ⧸ (n)`, and let `i₁, i₂ : B → C` be `A`-algebra maps for which
`b ⊗ b' ↦ i₁ b * i₂ b'` is bijective modulo `n`. Suppose that `n` is a nonzerodivisor on `B` and on
`C`, that is, that `B` embeds in `B[1/n]` and `C` in `C[1/n]`. If the base changes of a lattice `Λ`
over `B` along `i₁` and `i₂` agree, then `Λ` is the base change of a unique lattice over `A`. -/
theorem existsUnique_awayNatCastBaseChange_eq [Algebra A B] [Algebra A C]
    [IsAdicComplete (Ideal.span {(n : A)}) A]
    [Module.FaithfullyFlat (A ⧸ Ideal.span {(n : A)})
      (B ⧸ Ideal.span {(n : A)} • (⊤ : Submodule A B))]
    [FaithfulSMul B (Localization.Away (n : B))] {i₁ i₂ : B →ₐ[A] C}
    (hbij : Function.Bijective
      (QuotSMulTop.map (n : A) (Algebra.TensorProduct.productMap i₁ i₂).toLinearMap))
    (Λ : ProjectiveLattice B (Localization.Away (n : B)) (ι → Localization.Away (n : B)))
    (h : Λ.awayNatCastBaseChange (i₁ : B →+* C) = Λ.awayNatCastBaseChange (i₂ : B →+* C)) :
    ∃! Λ₀ : ProjectiveLattice A (Localization.Away (n : A)) (ι → Localization.Away (n : A)),
      Λ₀.awayNatCastBaseChange (algebraMap A B) = Λ := by
  refine existsUnique_of_exists_of_unique ?_ fun Λ₁ Λ₂ h₁ h₂ ↦
    awayNatCastBaseChange_injective (algebraMap A B) (fun a ha ↦
      dvd_of_algebraMap_dvd_algebraMap_of_faithfullyFlat_quotient (B := B) (by simpa using ha))
      (h₁.trans h₂.symm)
  obtain ⟨m, k, N, hN, hΛ⟩ := exists_numerators Λ
  have hN' (v : ι → B) : (n : A) ^ k • v ∈ N := by
    simpa [Algebra.smul_def, funext_iff, Pi.smul_def] using hN v
  have hB : IsSMulRegular B (n : A) := fun x y hxy ↦
    IsLocalization.Away.isSMulRegular_of_faithfulSMul (n : B) (Localization.Away (n : B))
      (by simpa [Algebra.smul_def] using hxy)
  have hC : IsSMulRegular C (n : A) := fun x y hxy ↦
    IsLocalization.Away.isSMulRegular_of_faithfulSMul (n : C) (Localization.Away (n : C))
      (by simpa [Algebra.smul_def] using hxy)
  have hAB := algebraMap_injective_of_faithfullyFlat_quotient_of_isHausdorff hB
  have : FaithfulSMul A (Localization.Away (n : A)) := by
    refine (IsLocalization.Away.faithfulSMul_iff_isRegular (n : A) _).mpr
      ((Commute.isRegular_iff (Commute.all _)).mpr fun x y hxy ↦ hAB <| hB <| ?_)
    simpa [Algebra.smul_def] using congrArg (algebraMap A B) hxy
  -- `N` is finite projective because it is isomorphic to `Λ`.
  let eN := N.equivMapOfInjective _ (divPow_injective (n := n) (m := m))
  have hfin : Module.Finite B (N.map (divPow n ι B m)) := hΛ ▸ inferInstance
  have hproj : Module.Projective B (N.map (divPow n ι B m)) := hΛ ▸ inferInstance
  have : Module.Finite B N := .equiv eN.symm
  have : Module.Projective B N := .of_equiv eN.symm
  have hspan := Submodule.span_image_comap_compLeft_eq hB hC hbij hN' fun v hv ↦ by
    have := congrArg toSubmodule h
    rw [toSubmodule_awayNatCastBaseChange_eq_map hΛ, toSubmodule_awayNatCastBaseChange_eq_map hΛ]
      at this
    exact Submodule.map_injective_of_injective (divPow_injective (n := n) (m := m)) this ▸
      Submodule.subset_span ⟨v, hv, rfl⟩
  obtain ⟨hPfin, hPproj⟩ := Submodule.finite_and_projective_comap_compLeft
    hB hN' hspan
  obtain ⟨Λ₀, hΛ₀⟩ := exists_toSubmodule_eq_map_divPow (k := k)
    ((N.restrictScalars A).comap ((Algebra.linearMap A B).compLeft ι)) (fun v ↦ by
      rw [Submodule.mem_comap, map_smul]
      exact hN' _) m
  refine ⟨Λ₀, ?_⟩
  rw [← toSubmodule_inj, toSubmodule_awayNatCastBaseChange_eq_map hΛ₀.symm, ← hΛ]
  exact congrArg (Submodule.map (divPow n ι B m)) hspan

end Effective

end TauCeti.ProjectiveLattice
