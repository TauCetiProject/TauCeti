/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Grassmannian.Basic

/-!
# Checks for the Grassmannian functor

Two examples testing the functor-of-points description of the Grassmannian
`A ↦ G(k, A ⊗[R] M; A)` of rank-`k` projective quotients.

* Over the local ring `ℤ_(p)`, `G(1, ℤ_(p); ℤ_(p))` is a single point
  (`Module.Grassmannian.card_intLocalizationAtPrime`). The `1 × 1` matrix `(p)` becomes
  invertible over the fraction field, but its only minor `p` is not a unit, and it is not the
  quotient map of any point (`Module.Grassmannian.not_exists_quotient_eq_mulVecLin_natCast`):
  full rank over a local ring that is not a field does not give a surjection.
* Over a nonzero ring `R`, the rank-one quotients of `⊕_{i ∈ ℕ} R` form a FOP scheme whose standard
  cover by charts has no finite subcover
  (`Module.Grassmannian.isLocallyRepresentable_finsupp_and_not_jointlySurjectiveZariski`). The
  point with quotient map the coordinate `m` lies in no chart at vectors supported below `m`, even
  after localization (`Module.Grassmannian.not_jointlySurjectiveZariski_finset_chartFunctor`). So
  local representability needs neither finite generation of the module nor quasi-compactness.
-/

public section

universe u

open CategoryTheory Opposite TensorProduct _root_.CommAlgCat TauCeti.FunctorOfPoints

namespace Module.Grassmannian

/-! ### One point over `ℤ_(p)` -/

section IntLocalization

variable (p : ℕ) [Fact p.Prime]

/-- `(p)` is a prime ideal of `ℤ`. -/
local instance instIsPrimeSpanNatCast : (Ideal.span {(p : ℤ)}).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.1 Fact.out)

/-- The localization `ℤ_(p)` of `ℤ` at the prime `p`. -/
local notation "ℤ_(" p ")" => Localization.AtPrime (Ideal.span {((p : ℕ) : ℤ)})

/-- **`G(1, ℤ_(p); ℤ_(p))` is one point**, the zero submodule. -/
theorem card_intLocalizationAtPrime : Nat.card G(1, Fin 1 → ℤ_(p); ℤ_(p)) = 1 :=
  letI := uniqueOfRankAtStalkEq (R := ℤ_(p)) (M := Fin 1 → ℤ_(p)) (rankAtStalk_fin_fun 1)
  Nat.card_unique

/-- `p` is a nonzero non-unit of `ℤ_(p)`. -/
private theorem natCast_ne_zero_and_not_isUnit : (p : ℤ_(p)) ≠ 0 ∧ ¬ IsUnit (p : ℤ_(p)) := by
  rw [← map_natCast (algebraMap ℤ ℤ_(p)) p,
    IsLocalization.AtPrime.isUnit_to_map_iff ℤ_(p) (Ideal.span {(p : ℤ)})]
  refine ⟨fun h ↦ (Fact.out : p.Prime).ne_zero ?_, fun h ↦ h (Ideal.subset_span rfl)⟩
  exact_mod_cast IsLocalization.injective ℤ_(p)
    (Ideal.primeCompl_le_nonZeroDivisors (Ideal.span {(p : ℤ)})) (h.trans (map_zero _).symm)

/-- **Full rank does not give a point over `ℤ_(p)`.** The `1 × 1` matrix `(p)` over `ℤ_(p)` is
invertible over the fraction field, but its only minor `p` is not a unit, and it is not the quotient
map `ℤ_(p) → ℤ_(p) ⧸ N ≃ ℤ_(p)` of any point `N` of `G(1, ℤ_(p); ℤ_(p))`. -/
theorem not_exists_quotient_eq_mulVecLin_natCast :
    IsUnit (!![(p : ℤ_(p))].map (algebraMap ℤ_(p) (FractionRing ℤ_(p)))).det ∧
      ¬ IsUnit !![(p : ℤ_(p))].det ∧
      ¬ ∃ (N : G(1, Fin 1 → ℤ_(p); ℤ_(p)))
        (e : ((Fin 1 → ℤ_(p)) ⧸ N.toSubmodule) ≃ₗ[ℤ_(p)] (Fin 1 → ℤ_(p))),
        e.toLinearMap ∘ₗ N.toSubmodule.mkQ = !![(p : ℤ_(p))].mulVecLin := by
  obtain ⟨hp0, hpu⟩ := natCast_ne_zero_and_not_isUnit p
  refine ⟨?_, by simpa using hpu, ?_⟩
  · simpa using (IsFractionRing.injective ℤ_(p) (FractionRing ℤ_(p))).ne_iff' (map_zero _) |>.2 hp0
  · rintro ⟨N, e, he⟩
    -- the quotient map is surjective, so `p * v = 1` for some `v`
    obtain ⟨v, hv⟩ := (e.surjective.comp N.toSubmodule.mkQ_surjective) 1
    have h := congrFun (hv.symm.trans congr($he v)) 0
    simp only [Pi.one_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.empty_val'] at h
    exact hpu (IsUnit.of_mul_eq_one _ h.symm)

end IntLocalization

/-! ### Rank-`k` quotients of `⊕_{i ∈ ℕ} R` -/

section Finsupp

variable {R : Type u} [CommRing R] {k : ℕ}

/-- The coordinates `m, …, m + k - 1` of `⊕_{i ∈ ℕ} R`. -/
private noncomputable def coordinates (m k : ℕ) : (ℕ →₀ R) →ₗ[R] Fin k → R :=
  LinearMap.pi fun i ↦ Finsupp.lapply (m + i)

/-- The coordinates `m, …, m + k - 1` send the basis vectors `e_{m + i}` to the standard basis. -/
private theorem coordinates_single (m : ℕ) (i : Fin k) :
    coordinates (R := R) m k (Finsupp.single (m + i) 1) = Pi.single i 1 := by
  ext j
  simp [coordinates, Finsupp.single_apply, Pi.single_apply, Fin.val_inj, eq_comm]

/-- The point of `G(k, R ⊗[R] (⊕_{i ∈ ℕ} R); R)` whose quotient map is given by the coordinates
`m, …, m + k - 1`. It lies in the chart at the corresponding basis vectors. -/
private noncomputable def coordinatePoint (m k : ℕ) :
    chart R (fun i : Fin k ↦ (1 : R) ⊗ₜ[R] (Finsupp.single (m + i) 1 : ℕ →₀ R)) :=
  (chartBaseChangeEquiv R R _).symm ⟨coordinates m k, coordinates_single m⟩

/-- If every `x j` vanishes in the coordinates `≥ m`, the base change of `coordinatePoint m k` to
`B` lies in the chart at `x` only for `B = 0`: its quotient map `B ⊗[R] (ℕ →₀ R) → B^k` kills the
point and all the `1 ⊗ₜ x j`, which together span the source. -/
private theorem subsingleton_of_map_coordinatePoint_mem_chart (hk : k ≠ 0) {m : ℕ}
    {B : Type u} [CommRing B] [Algebra R B] (f : R →ₐ[R] B) {x : Fin k → ℕ →₀ R}
    (hx : ∀ j, ∀ n, m ≤ n → x j n = 0)
    (h : map f (coordinatePoint m k).val ∈ chart B fun i ↦ (1 : B) ⊗ₜ[R] x i) :
    Subsingleton B := by
  set ψ := f.toLinearMap.compLeft (Fin k) ∘ₗ coordinates m k
  set φ := ψ.liftBaseChange B
  have hψ (i : Fin k) : ψ (Finsupp.single (m + i) 1) = Pi.single i 1 := by
    ext j
    simp [ψ, coordinates_single, Pi.single_apply, apply_ite f]
  have hφ : Function.Surjective φ :=
    (TauCeti.leftInverse_fintypeLinearCombination
      (x := fun i : Fin k ↦ (1 : B) ⊗ₜ[R] (Finsupp.single (m + i) 1 : ℕ →₀ R))
      fun i ↦ by simp [φ, hψ]).surjective
  -- `φ` kills the vectors `1 ⊗ₜ x j`, as their coordinates from `m` on vanish
  have hspan : Submodule.span B (Set.range fun i ↦ (1 : B) ⊗ₜ[R] x i) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    ext i
    simp [φ, ψ, coordinates, hx j _ (Nat.le_add_right m i)]
  rw [coordinatePoint, map_chartBaseChangeEquiv_symm, mem_chart_iff_sup_eq_top,
    toSubmodule_chartBaseChangeEquiv_symm_apply] at h
  change LinearMap.ker φ ⊔ _ = ⊤ at h
  rw [sup_eq_left.2 hspan, LinearMap.ker_eq_top] at h
  obtain ⟨v, hv⟩ := hφ (Pi.single ⟨0, Nat.pos_of_ne_zero hk⟩ 1)
  rw [h, LinearMap.zero_apply] at hv
  exact subsingleton_of_zero_eq_one (by simpa using congrFun hv ⟨0, Nat.pos_of_ne_zero hk⟩)

/-- **The standard cover of the Grassmannian of `⊕_{i ∈ ℕ} R` has no finite subcover.** Over a
nonzero ring `R` and for `k ≠ 0`, no finite family of charts of `A ↦ G(k, A ⊗[R] (ℕ →₀ R); A)` is
Zariski-jointly surjective: the point over `R` whose quotient map is given by coordinates beyond the
supports of the finitely many chart vectors lies in none of these charts, even after localization.
-/
theorem not_jointlySurjectiveZariski_finset_chartFunctor [Nontrivial R] (hk : k ≠ 0)
    (s : Finset (Fin k → ℕ →₀ R)) :
    ¬ JointlySurjectiveZariski
      fun x : s ↦ (chartFunctor.{u, u, u} R x.val).whiskerLeft (unopUnop _) := by
  -- coordinates from `m` on vanish on every vector of every chart in `s`
  set m := (s.biUnion fun x ↦ Finset.univ.biUnion fun j ↦ (x j).support).sup id + 1
  have hx (x : s) (j : Fin k) (n : ℕ) (hn : m ≤ n) : x.val j n = 0 := by
    by_contra h
    have : n ≤ m - 1 := Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨x, x.property,
      Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩⟩)
    omega
  rw [jointlySurjectiveZariski_iff]
  intro h
  obtain ⟨n, f, hf, hcov⟩ := h (of R R) (coordinatePoint m k).val
  -- every localization `R[1/fᵢ]` of the cover is zero, so every `fᵢ` is nilpotent
  have hnil (i : Fin n) : IsNilpotent (f i) := by
    obtain ⟨x, hmem⟩ := hcov i
    rw [Subfunctor.mem_whiskerLeft_obj_iff] at hmem
    have := subsingleton_of_map_coordinatePoint_mem_chart hk
      (principalLocalizationMap (of R R) (f i)).hom (hx x) ((mem_chartFunctor_obj_iff _ _ _).1 hmem)
    obtain ⟨l, hl⟩ := (IsLocalization.subsingleton_iff (M := Submonoid.powers (f i))
      (S := Localization.Away (f i))).1 this
    exact ⟨l, hl⟩
  have : Ideal.span (Set.range f) ≤ nilradical R :=
    Ideal.span_le.2 fun _ ⟨i, hi⟩ ↦ hi ▸ hnil i
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  exact hM.ne_top (top_le_iff.1 (hf ▸ this.trans (nilradical_le_prime M)))

variable (R) in
/-- **A FOP scheme without a finite standard cover.** Over a nonzero ring `R`, the rank-one
quotients of `⊕_{i ∈ ℕ} R` form a FOP scheme, but no finite family of its standard charts is
Zariski-jointly surjective. -/
theorem isLocallyRepresentable_finsupp_and_not_jointlySurjectiveZariski [Nontrivial R] :
    IsLocallyRepresentable (unopUnop (CommAlgCat.{u} R) ⋙ functor (R := R) (M := ℕ →₀ R) 1) ∧
      ∀ s : Finset (Fin 1 → ℕ →₀ R), ¬ JointlySurjectiveZariski
        fun x : s ↦ (chartFunctor.{u, u, u} R x.val).whiskerLeft (unopUnop _) :=
  ⟨isLocallyRepresentable R 1 (ℕ →₀ R),
    not_jointlySurjectiveZariski_finset_chartFunctor one_ne_zero⟩

end Finsupp

end Module.Grassmannian
