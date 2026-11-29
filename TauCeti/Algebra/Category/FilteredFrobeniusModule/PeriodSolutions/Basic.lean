/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Algebra.Category.FilteredFrobeniusModule.PeriodTruncation
import Mathlib.Algebra.CharP.Lemmas

/-!
# Fontaine's period solutions: basic definitions and uniqueness

Let `k` be a perfect field of characteristic `p`, `W(k) = WittVector p k`, and `(E, v)` a valued
field equipped with a structural map `f : W(k) →+* v.integer` satisfying `0 < v p < 1` and
`0 ≤ r < p - 1`. Let `M` be a `p`-torsion filtered Frobenius module over `(W(k), σ, p)` with
filtered `k`-basis `b = (e_t, i_t)` supported in `[0, r]` and Frobenius matrix `Λ = (λ_{st})`.

This module develops the coordinate description `HomTuple` of morphisms `M ⟶ A(E)` into
`A(E) = v.periodTruncationModule p r`, Fontaine's **permitted lifts** `Λhat` and **exact period
solutions** `ExactPeriodSolutions` (`Ĵ(M, Λhat, E)`), functoriality along valuation-compatible
field extensions, and injectivity of
`ExactPeriodSolutions.toHom : Ĵ(M, Λhat, E) → (M ⟶ A(E))` over an arbitrary valued field
`(E, v)` with `0 < v p < 1` and `r + 1 < p`.

## Main definitions

* `TauCeti.FilteredFrobeniusModule.residueToPeriodTruncation`: the induced ring homomorphism
  `k →+* v.PeriodTruncation p r` factoring `W(k) → v.integer → A(E)`.
* `TauCeti.FilteredFrobeniusModule.HomTuple` and `homEquivTuple`: explicit identification of
  `M ⟶ A(E)` with filtered tuples solving `φ^{i_t}(y_t) = ∑ s, λ_{st} * y_s` in `A(E)`.
* `TauCeti.FilteredFrobeniusModule.IsPermittedLift`: lifting condition `Λhat ≡ Λ (mod 𝔟)`.
* `TauCeti.FilteredFrobeniusModule.ExactPeriodSolutions`: the type `Ĵ(M, Λhat, E)` of exact
  polynomial solutions in `v.integer`, with `ExactPeriodSolutions.toHom` and functoriality
  `ExactPeriodSolutions.map`.

## Main results

* `TauCeti.FilteredFrobeniusModule.isUnit_det_of_isPermittedLift`: any permitted lift of an
  invertible matrix over `k` has unit determinant in `v.integer`.
* `TauCeti.FilteredFrobeniusModule.ExactPeriodSolutions.toHom_map`: compatibility of
  `ExactPeriodSolutions.map` and `Valuation.PeriodTruncation.mapHom` under `toHom`.
* `TauCeti.FilteredFrobeniusModule.ExactPeriodSolutions.ext_of_mk_eq` and
  `ExactPeriodSolutions.toHom_injective`: uniqueness of exact period solutions with given
  reduction modulo `v.periodIdeal p r`.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), §§3.3–3.4, pp. 8–10.
-/

public section

open CategoryTheory

namespace TauCeti.FilteredFrobeniusModule

/-! ### Residue action and tuple description of `M ⟶ A(E)` -/

section ResidueAndHom

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
  {p r : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p) (f : WittVector p k →+* v.integer)

/-- The canonical ring homomorphism `k →+* v.PeriodTruncation p r` induced by
`f : W(k) →+* v.integer` via `W(k) ⧸ (p) ≃+* k`. -/
@[expose]
noncomputable def residueToPeriodTruncation : k →+* v.PeriodTruncation p r :=
  (Ideal.Quotient.lift (Ideal.span {(p : WittVector p k)})
    ((Ideal.Quotient.mk (v.periodIdeal p r)).comp f) fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      have hpz : ((p : v.integer) : v.PeriodTruncation p r) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (v.natCast_mem_periodIdeal hp0 hp1 hr)
      rw [RingHom.comp_apply, map_mul, map_natCast, map_mul, hpz, zero_mul]).comp
    WittVector.quotientPEquiv.symm.toRingHom

theorem residueToPeriodTruncation_constantCoeff (w : WittVector p k) :
    residueToPeriodTruncation v hp0 hp1 hr f (WittVector.constantCoeff w) =
      Ideal.Quotient.mk (v.periodIdeal p r) (f w) := by
  have hq : WittVector.quotientPEquiv.symm (WittVector.constantCoeff w) =
      Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)}) w :=
    WittVector.quotientPEquiv.injective (by
      rw [WittVector.quotientPEquiv.apply_symm_apply]
      exact (WittVector.quotientPEquiv_mk w).symm)
  rw [residueToPeriodTruncation, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    hq]
  rfl

@[simp]
theorem residueToPeriodTruncation_teichmuller (c : k) :
    residueToPeriodTruncation v hp0 hp1 hr f c =
      Ideal.Quotient.mk (v.periodIdeal p r) (f (WittVector.teichmuller p c)) := by
  conv_lhs =>
    rw [← WittVector.teichmuller_coeff_zero (p := p) c, ← WittVector.constantCoeff_apply]
  rw [residueToPeriodTruncation_constantCoeff]

/-- The `W(k)`-scalar action on `v.periodTruncationModule` agrees with multiplication by the image
under `residueToPeriodTruncation ∘ WittVector.constantCoeff`. -/
theorem periodTruncationModule_smul_eq (w : WittVector p k)
    (y : v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f) :
    (w • y : v.PeriodTruncation p r) =
      Mul.mul (α := v.PeriodTruncation p r)
        (residueToPeriodTruncation v hp0 hp1 hr f (WittVector.constantCoeff w)) y := by
  rw [Valuation.periodTruncationModule_smul, residueToPeriodTruncation_constantCoeff]

/-- The `k`-scalar action on `v.periodTruncationModule` via `residueModule` agrees with
multiplication by `residueToPeriodTruncation`. -/
theorem periodTruncationModule_residue_smul (c : k)
    (y : v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f) :
    let _ := residueModule k
      (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f)
    (c • y : v.PeriodTruncation p r) =
      Mul.mul (α := v.PeriodTruncation p r) (residueToPeriodTruncation v hp0 hp1 hr f c) y := by
  intro _
  obtain ⟨w, rfl⟩ := WittVector.constantCoeff_surjective p c
  exact (congrArg (fun z : v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f => (z : v.PeriodTruncation p r))
    (smul_residueModule k _ w y)).trans (periodTruncationModule_smul_eq v hp0 hp1 hr f w y)

/-- Compatibility of `residueToPeriodTruncation` with `Valuation.PeriodTruncation.map`. -/
theorem map_residueToPeriodTruncation {E' Γ₀' : Type*} [Field E']
    [LinearOrderedCommGroupWithZero Γ₀'] {v' : Valuation E' Γ₀'} (hp0' : (p : E') ≠ 0)
    (hp1' : v' (p : E') < 1) (f' : WittVector p k →+* v'.integer) (g : E →+* E')
    (hg : (v'.comap g).IsEquiv v)
    (hf : ∀ w : WittVector p k, (f' w : E') = g (f w)) (c : k) :
    Valuation.PeriodTruncation.map p r g hg (residueToPeriodTruncation v hp0 hp1 hr f c) =
      residueToPeriodTruncation v' hp0' hp1' hr f' c := by
  obtain ⟨w, rfl⟩ := WittVector.constantCoeff_surjective p c
  rw [residueToPeriodTruncation_constantCoeff, residueToPeriodTruncation_constantCoeff,
    Valuation.PeriodTruncation.map_mk]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (hf w).symm)

variable {v hp0 hp1 hr f}

/-- Any filtered Frobenius module admitting a `FilteredBasis M hpM r` is supported in `[0, r]`. -/
theorem FilteredBasis.isSupportedIn
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} (b : FilteredBasis M hpM r) : M.IsSupportedIn 0 r := by
  let _ := residueModule k hpM
  rw [FilteredFrobeniusModule.isSupportedIn_iff]
  refine ⟨top_le_iff.1 fun x _ => (b.mem_fil_iff 0 x).2 fun _ _ => Nat.zero_le _, ?_⟩
  refine le_bot_iff.1 fun x hx => ?_
  have hx' : x ∈ M.fil (r + 1 : ℕ) := by simpa using hx
  refine b.basis.repr.injective (Finsupp.ext fun t => ?_)
  rw [map_zero, Finsupp.zero_apply]
  by_contra hne
  exact absurd ((b.mem_fil_iff (r + 1) x).1 hx' t hne)
    (Nat.not_le_of_lt (Nat.lt_succ_of_le (b.weight_le t)))

/-- Coordinate description of morphisms `M ⟶ A(E)` with respect to a filtered `k`-basis `b`:
a family `val t ∈ Fil^{weight t} A(E)` satisfying
`φ^{weight t}(val t) = ∑ s, λ_{st} * val s`. -/
@[ext]
structure HomTuple (v : Valuation E Γ₀) {p r : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p)
    (f : WittVector p k →+* v.integer)
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} (b : FilteredBasis M hpM r) where
  /-- The images of the filtered basis elements in `A(E)`. -/
  val : Fin b.dim → v.PeriodTruncation p r
  /-- Each image lies in `Fil^(weight t) A(E)`. -/
  mem_fil : ∀ t, val t ∈ v.periodFiltration p r (b.weight t)
  /-- Each image satisfies the Frobenius system determined by `b.frobMatrix`. -/
  phi_eq : ∀ t, v.periodFrobenius p r (b.weight t) ⟨val t, mem_fil t⟩ =
    ∑ s, residueToPeriodTruncation v hp0 hp1 hr f (b.frobMatrix s t) * val s

variable {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
  {hpM : ∀ x : M, p • x = 0} {b : FilteredBasis M hpM r}

/-- The `W(k)`-linear map `M →ₗ[W(k)] A(E)` sending each basis vector `b.basis t` to `y t`. -/
@[expose]
noncomputable def homOfTupleLinearMap (y : Fin b.dim → v.PeriodTruncation p r) :
    M →ₗ[WittVector p k]
      v.periodTruncationModule p r hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f :=
  letI := residueModule k hpM
  letI := residueModule k
    (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
  let y' : Fin b.dim → v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f := y
  let g_k := b.basis.constr k y'
  { toFun := g_k
    map_add' := g_k.map_add
    map_smul' w x := by
      change g_k (w • x) = (w : WittVector p k) •
        (g_k x : v.periodTruncationModule p r hp0 hp1 hr
          (WittVector.isFrobeniusLift_frobenius p k) f)
      rw [← smul_residueModule k hpM w x, ← smul_residueModule k
        (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
          (WittVector.isFrobeniusLift_frobenius p k) f) w (g_k x)]
      exact g_k.map_smul _ _ }

theorem homOfTupleLinearMap_basis (y : Fin b.dim → v.PeriodTruncation p r)
    (t : Fin b.dim) :
    ((homOfTupleLinearMap (hp0 := hp0) (hp1 := hp1) (hr := hr) (f := f) (b := b) y)
      (b.basis t) : v.PeriodTruncation p r) = y t := by
  let _ := residueModule k hpM
  let _ := residueModule k
    (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
  let y' : Fin b.dim → v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f := y
  change (b.basis.constr k y' (b.basis t) : v.PeriodTruncation p r) = y t
  exact b.basis.constr_basis k y' t

theorem homOfTupleLinearMap_apply (y : Fin b.dim → v.PeriodTruncation p r) (x : M) :
    (homOfTupleLinearMap (hp0 := hp0) (hp1 := hp1) (hr := hr) (f := f) (b := b) y x :
      v.PeriodTruncation p r) =
      ∑ t, residueToPeriodTruncation v hp0 hp1 hr f
        ((@Module.Basis.repr (Fin b.dim) k M _ _ (residueModule k hpM) b.basis) x t) *
        y t := by
  let _ := residueModule k hpM
  let _ := residueModule k
    (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
  let y' : Fin b.dim → v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f := y
  change (b.basis.constr k y' x : v.PeriodTruncation p r) = _
  conv_lhs => rw [← b.basis.sum_repr x]
  rw [map_sum]
  change ∑ t, (b.basis.constr k y' (b.basis.repr x t • b.basis t) : v.PeriodTruncation p r) = _
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [LinearMap.map_smul, b.basis.constr_basis]
  exact (periodTruncationModule_residue_smul v hp0 hp1 hr f _ (y' t)).trans rfl

theorem homOfTuple_map_fil (tuple : HomTuple v hp0 hp1 hr f b) (i : ℤ) :
    M.fil i ≤ Submodule.comap (homOfTupleLinearMap tuple.val)
      ((v.periodTruncationModule p r hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f).fil i) := by
  intro x hx
  rw [Submodule.mem_comap]
  let gx : v.PeriodTruncation p r :=
    homOfTupleLinearMap (hp0 := hp0) (hp1 := hp1) (hr := hr) (f := f) (b := b) tuple.val x
  change (gx : v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f) ∈
    (v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f).fil i
  rw [Valuation.mem_periodTruncationModule_fil, show gx =
      ∑ t, residueToPeriodTruncation v hp0 hp1 hr f
        ((@Module.Basis.repr (Fin b.dim) k M _ _ (residueModule k hpM) b.basis) x t) *
        tuple.val t from homOfTupleLinearMap_apply tuple.val x]
  by_cases hi : i ≤ 0
  · have hi0 : i.toNat = 0 := Int.toNat_of_nonpos hi
    rw [hi0, v.periodFiltration_zero]
    trivial
  · have hxn : x ∈ M.fil (i.toNat : ℤ) := by rwa [Int.toNat_of_nonneg (by omega)]
    refine Ideal.sum_mem (v.periodFiltration p r i.toNat) fun t _ => ?_
    by_cases hct :
        (@Module.Basis.repr (Fin b.dim) k M _ _ (residueModule k hpM) b.basis) x t = 0
    · simp [hct]
    · have hle : i.toNat ≤ b.weight t := (b.mem_fil_iff i.toNat x).1 hxn t hct
      exact Ideal.mul_mem_left _ _ (v.periodFiltration_antitone hle (tuple.mem_fil t))

theorem homOfTuple_phi_neg (tuple : HomTuple v hp0 hp1 hr f b) {i : ℤ} (hi : i < 0)
    (x : M) (hx : x ∈ M.fil i) :
    homOfTupleLinearMap tuple.val (M.phi i ⟨x, hx⟩) =
      (v.periodTruncationModule p r hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f).phi i
        ⟨homOfTupleLinearMap tuple.val x, homOfTuple_map_fil tuple i hx⟩ := by
  have hx1 : x ∈ M.fil (i + 1) :=
    b.isSupportedIn.fil_eq_top (i := i + 1) (by omega) ▸ Submodule.mem_top
  rw [FilteredBasis.phi_eq_zero_of_mem_succ hpM hx hx1, map_zero,
    Valuation.periodTruncationModule_phi_of_neg hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f hi]

theorem homOfTuple_phi_nat (tuple : HomTuple v hp0 hp1 hr f b) (n : ℕ)
    (x : M) (hx : x ∈ M.fil (n : ℤ)) :
    homOfTupleLinearMap tuple.val (M.phi (n : ℤ) ⟨x, hx⟩) =
      (v.periodTruncationModule p r hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f).phi (n : ℤ)
        ⟨homOfTupleLinearMap tuple.val x, homOfTuple_map_fil tuple n hx⟩ := by
  let _ := residueModule k hpM
  let g := homOfTupleLinearMap (hp0 := hp0) (hp1 := hp1) (hr := hr) (f := f) (b := b) tuple.val
  let A := v.periodTruncationModule p r hp0 hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f
  let gA : M → v.PeriodTruncation p r := fun z => g z
  let c : Fin b.dim → k := fun t => b.basis.repr x t
  let vM : Fin b.dim → M.fil n := fun t =>
    if h : n ≤ b.weight t then
      ⟨c t • b.basis t, by
        obtain ⟨w, hw⟩ := WittVector.constantCoeff_surjective p (c t)
        rw [← hw, smul_residueModule]
        exact Submodule.smul_mem _ _ (b.basis_mem_fil_of_le h)⟩
    else 0
  have hv_sum : (⟨x, hx⟩ : M.fil n) = ∑ t, vM t := by
    ext1
    rw [Submodule.coe_sum, Submodule.coe_mk]
    conv_lhs => rw [← b.basis.sum_repr x]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : n ≤ b.weight t
    · simp [vM, c, h]
    · have ht0 : c t = 0 := by
        by_contra hne
        exact h ((b.mem_fil_iff n x).1 hx t hne)
      simp [vM, c, h, ht0]
  have hmap_lhs : gA (M.phi n ⟨x, hx⟩) =
      ∑ t, if h : n ≤ b.weight t then
        residueToPeriodTruncation v hp0 hp1 hr f (c t ^ p) *
          gA (M.phi n ⟨b.basis t, b.basis_mem_fil_of_le h⟩) else 0 := by
    dsimp only [gA]
    rw [hv_sum, map_sum, map_sum]
    change ∑ t, (g (M.phi n (vM t)) : v.PeriodTruncation p r) = _
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : n ≤ b.weight t
    · obtain ⟨w, hw⟩ := WittVector.constantCoeff_surjective p (c t)
      have hv_t : vM t = w • ⟨b.basis t, b.basis_mem_fil_of_le h⟩ := by
        ext1; change _ = w • b.basis t
        rw [← smul_residueModule k hpM w, hw]; simp [vM, c, h]
      rw [hv_t, (M.phi n).map_smulₛₗ, g.map_smul]
      simp only [h, ↓reduceDIte]
      rw [periodTruncationModule_smul_eq, WittVector.constantCoeff_apply,
        WittVector.coeff_frobenius_charP, ← WittVector.constantCoeff_apply, hw]
      rfl
    · have hv0 : vM t = 0 := by simp [vM, h]
      simp only [hv0, map_zero, h, ↓reduceDIte]
      rfl
  have hmap_rhs : (A.phi n ⟨g x, homOfTuple_map_fil tuple n hx⟩ : v.PeriodTruncation p r) =
      ∑ t, if h : n ≤ b.weight t then
        residueToPeriodTruncation v hp0 hp1 hr f (c t ^ p) *
          v.periodFrobenius p r n
            ⟨tuple.val t, v.periodFiltration_antitone h (tuple.mem_fil t)⟩
      else 0 := by
    have hgx : (⟨g x, homOfTuple_map_fil tuple n hx⟩ : A.fil n) =
        ∑ t, (⟨g (vM t : M), homOfTuple_map_fil tuple n (vM t).property⟩ : A.fil n) := by
      ext1
      rw [Submodule.coe_sum, Submodule.coe_mk, ← map_sum]
      congr 1
      simpa using congrArg Subtype.val hv_sum
    rw [hgx, map_sum]
    change ∑ t, (A.phi n ⟨g (vM t : M), homOfTuple_map_fil tuple n (vM t).property⟩ :
      v.PeriodTruncation p r) = _
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : n ≤ b.weight t
    · obtain ⟨w, hw⟩ := WittVector.constantCoeff_surjective p (c t)
      have hv_t : (vM t : M) = w • b.basis t := by
        rw [← smul_residueModule k hpM w, hw]; simp [vM, c, h]
      let tA : A := tuple.val t
      have hsub : (⟨g (vM t : M), homOfTuple_map_fil tuple n (vM t).property⟩ : A.fil n) =
          w • ⟨tA, v.periodFiltration_antitone h (tuple.mem_fil t)⟩ := by
        ext1
        change g (vM t : M) = w • tA
        rw [hv_t, g.map_smul]
        congr 1
        exact homOfTupleLinearMap_basis tuple.val t
      rw [hsub, (A.phi n).map_smulₛₗ]
      simp only [h, ↓reduceDIte]
      rw [periodTruncationModule_smul_eq, WittVector.constantCoeff_apply,
        WittVector.coeff_frobenius_charP, ← WittVector.constantCoeff_apply, hw,
        Valuation.periodTruncationModule_phi_natCast]
      rfl
    · have hv0 : (vM t : M) = 0 := by simp [vM, h]
      have hz :
          (⟨g (vM t : M), homOfTuple_map_fil tuple n (vM t).property⟩ : A.fil n) = 0 := by
        ext1; simp [hv0]
      simp only [hz, map_zero, h, ↓reduceDIte]
      rfl
  change gA (M.phi n ⟨x, hx⟩) =
    (A.phi n ⟨g x, homOfTuple_map_fil tuple n hx⟩ : v.PeriodTruncation p r)
  rw [hmap_lhs, hmap_rhs]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : n ≤ b.weight t
  · simp only [h, ↓reduceDIte]
    rcases eq_or_lt_of_le h with rfl | hlt
    · dsimp only [gA]
      rw [tuple.phi_eq t]
      congr 1
      change (g (M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩) :
          v.PeriodTruncation p r) = _
      rw [b.phi_basis_eq t, map_sum]
      change ∑ s, (g (b.frobMatrix s t • b.basis s) : v.PeriodTruncation p r) = _
      refine Finset.sum_congr rfl fun s _ => ?_
      obtain ⟨w, hw⟩ := WittVector.constantCoeff_surjective p (b.frobMatrix s t)
      rw [← hw, smul_residueModule, g.map_smul, periodTruncationModule_smul_eq, hw]
      exact congrArg (Mul.mul (residueToPeriodTruncation v hp0 hp1 hr f (b.frobMatrix s t)))
        (homOfTupleLinearMap_basis tuple.val s)
    · dsimp only [gA]
      rw [FilteredBasis.phi_eq_zero_of_mem_succ hpM _
          (Int.natCast_add n 1 ▸ b.basis_mem_fil_of_le hlt),
        map_zero]
      change residueToPeriodTruncation v hp0 hp1 hr f (c t ^ p) * (0 : v.PeriodTruncation p r) = _
      rw [mul_zero, v.periodFrobenius_eq_zero_of_mem_succ hp0 hp1 hr _
        (v.periodFiltration_antitone hlt (tuple.mem_fil t)), mul_zero]
  · simp [h]

/-- The morphism `M ⟶ A(E)` associated to a `HomTuple`. -/
@[expose]
noncomputable def HomTuple.toHom (tuple : HomTuple v hp0 hp1 hr f b) :
    M ⟶ v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f where
  hom := homOfTupleLinearMap tuple.val
  map_fil := homOfTuple_map_fil tuple
  hom_phi i x hx := by
    rcases lt_or_ge i 0 with hi | hi
    · exact homOfTuple_phi_neg tuple hi x hx
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      exact homOfTuple_phi_nat tuple n x hx

/-- The `HomTuple` extracted by evaluating a morphism `g : M ⟶ A(E)` on the basis `b`. -/
@[expose]
noncomputable def tupleOfHom
    (g : M ⟶ v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f) :
    HomTuple v hp0 hp1 hr f b where
  val t := g (b.basis t)
  mem_fil t := g.map_fil (b.weight t) (b.basis_mem_fil t)
  phi_eq t := by
    let _ := residueModule k hpM
    have hphi := g.hom_phi (b.weight t) (b.basis t) (b.basis_mem_fil t)
    have hphi' :
        (g (M.phi (b.weight t) ⟨b.basis t, b.basis_mem_fil t⟩) : v.PeriodTruncation p r) =
          v.periodFrobenius p r (b.weight t)
          ⟨g (b.basis t), g.map_fil (b.weight t) (b.basis_mem_fil t)⟩ := by
      simpa [Valuation.periodTruncationModule_phi_natCast] using
        congrArg (fun z : v.periodTruncationModule p r hp0 hp1 hr
          (WittVector.isFrobeniusLift_frobenius p k) f => (z : v.PeriodTruncation p r)) hphi
    rw [← hphi', b.phi_basis_eq t]
    change (g.hom (∑ s, b.frobMatrix s t • b.basis s) : v.PeriodTruncation p r) = _
    rw [map_sum]
    change ∑ s, (g.hom (b.frobMatrix s t • b.basis s) : v.PeriodTruncation p r) = _
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨w, hw⟩ := WittVector.constantCoeff_surjective p (b.frobMatrix s t)
    rw [← hw, smul_residueModule, LinearMap.map_smul, periodTruncationModule_smul_eq, hw]
    rfl

variable (v hp0 hp1 hr f b)

/-- Morphisms `M ⟶ A(E)` correspond bijectively to `HomTuple`s solving the Frobenius system
determined by a filtered `k`-basis `b`. -/
@[expose]
noncomputable def homEquivTuple :
    (M ⟶ v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f) ≃
      HomTuple v hp0 hp1 hr f b where
  toFun := tupleOfHom
  invFun := HomTuple.toHom
  left_inv g := by
    let _ := residueModule k hpM
    refine FilteredFrobeniusModule.hom_ext (LinearMap.ext fun x => ?_)
    conv_lhs => rw [← b.basis.sum_repr x]
    conv_rhs => rw [← b.basis.sum_repr x]
    change (homOfTupleLinearMap (hp0 := hp0) (hp1 := hp1) (hr := hr) (f := f) (b := b)
        (tupleOfHom g).val) (∑ t, b.basis.repr x t • b.basis t) =
      g.hom (∑ t, b.basis.repr x t • b.basis t)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨w, hw⟩ := WittVector.constantCoeff_surjective p (b.basis.repr x t)
    rw [← hw, smul_residueModule]
    exact congrArg (fun z : v.PeriodTruncation p r =>
      (z : v.periodTruncationModule p r hp0 hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f))
      (by
        change (homOfTupleLinearMap (hp0 := hp0) (hp1 := hp1) (hr := hr) (f := f) (b := b)
            (tupleOfHom g).val (w • b.basis t) : v.PeriodTruncation p r) =
          (g.hom (w • b.basis t) : v.PeriodTruncation p r)
        rw [LinearMap.map_smul, LinearMap.map_smul, periodTruncationModule_smul_eq,
          periodTruncationModule_smul_eq]
        exact congrArg (Mul.mul (residueToPeriodTruncation v hp0 hp1 hr f
          (WittVector.constantCoeff w))) (homOfTupleLinearMap_basis (tupleOfHom g).val t))
  right_inv tuple := HomTuple.ext (funext fun t => homOfTupleLinearMap_basis tuple.val t)

@[simp]
theorem homEquivTuple_apply_val
    (g : M ⟶ v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
    (t : Fin b.dim) : (homEquivTuple v hp0 hp1 hr f b g).val t = g (b.basis t) :=
  rfl

theorem homEquivTuple_symm_apply_basis (tuple : HomTuple v hp0 hp1 hr f b) (t : Fin b.dim) :
    (((homEquivTuple v hp0 hp1 hr f b).symm tuple) (b.basis t) : v.PeriodTruncation p r) =
      tuple.val t :=
  homOfTupleLinearMap_basis tuple.val t

end ResidueAndHom

/-! ### Permitted lifts and exact period solutions -/

section PermittedLift

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
  {p r : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p) (f : WittVector p k →+* v.integer)

/-- A matrix `Λhat` over `v.integer` is a *permitted lift* of `Λ` over `k` when every entry
reduces modulo `v.periodIdeal p r` to the image of `Λ s t` under `residueToPeriodTruncation`. -/
@[expose]
def IsPermittedLift {d : ℕ} (Λ : Matrix (Fin d) (Fin d) k)
    (Λhat : Matrix (Fin d) (Fin d) v.integer) : Prop :=
  ∀ s t, Ideal.Quotient.mk (v.periodIdeal p r) (Λhat s t) =
    residueToPeriodTruncation v hp0 hp1 hr f (Λ s t)

theorem isPermittedLift_iff_val {d : ℕ} {Λ : Matrix (Fin d) (Fin d) k}
    {Λhat : Matrix (Fin d) (Fin d) v.integer} :
    IsPermittedLift v hp0 hp1 hr f Λ Λhat ↔
      ∀ s t, v ((Λhat s t : E) - f (WittVector.teichmuller p (Λ s t))) ^ (p - 1) <
        v (p : E) ^ r := by
  simp only [IsPermittedLift, residueToPeriodTruncation_teichmuller,
    v.periodTruncation_mk_eq_mk_iff hp0]

/-- The canonical permitted lift obtained via Teichmüller lifts in `W(k)`. -/
@[expose]
def teichmullerLiftMatrix {d : ℕ} (Λ : Matrix (Fin d) (Fin d) k) :
    Matrix (Fin d) (Fin d) v.integer :=
  fun s t => f (WittVector.teichmuller p (Λ s t))

theorem isPermittedLift_teichmullerLiftMatrix {d : ℕ} (Λ : Matrix (Fin d) (Fin d) k) :
    IsPermittedLift v hp0 hp1 hr f Λ (teichmullerLiftMatrix v f Λ) := by
  intro s t
  simp [teichmullerLiftMatrix]

variable {v hp0 hp1 hr f}

/-- An element of `v.integer` whose image in `v.PeriodTruncation p r` is a unit is already a unit
in `v.integer`. -/
theorem isUnit_of_isUnit_mk_periodTruncation (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
    {x : v.integer} (hx : IsUnit (Ideal.Quotient.mk (v.periodIdeal p r) x)) : IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (v.PeriodTruncation p r)ˣ) :
    v.PeriodTruncation p r)
  have h1 : (1 : v.integer) - x * y ∈ v.periodIdeal p r := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hy,
      ← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one, sub_self]
  rw [v.mem_periodIdeal hp0, AddSubgroupClass.coe_sub, OneMemClass.coe_one] at h1
  have hlt1 : v ((1 : E) - (x * y : v.integer)) < 1 := by
    by_contra! hge
    have hpow : 1 ≤ v ((1 : E) - (x * y : v.integer)) ^ (p - 1) := one_le_pow₀ hge
    have hpr : v (p : E) ^ r ≤ 1 := pow_le_one₀ zero_le hp1.le
    exact (h1.trans_le hpr).not_ge hpow
  have hne : v (1 : E) ≠ v ((1 : E) - (x * y : v.integer)) := by
    rw [map_one]
    exact ne_of_gt hlt1
  have hxy1 : v ((x * y : v.integer) : E) = 1 := by
    have : ((x * y : v.integer) : E) = (1 : E) - ((1 : E) - (x * y : v.integer)) := by ring
    rw [this, v.map_sub_of_distinct_val hne, map_one, max_eq_left hlt1.le]
  have hx1 : v (x : E) = 1 := by
    rw [Subring.coe_mul, map_mul] at hxy1
    exact le_antisymm x.property (by
      by_contra! h
      have hlt : v (x : E) * v (y : E) < 1 := calc
        v (x : E) * v (y : E) ≤ v (x : E) * 1 := mul_le_mul_of_nonneg_left y.property zero_le
        _ < 1 := by simpa using h
      rw [hxy1] at hlt
      exact lt_irrefl 1 hlt)
  have hx0 : (x : E) ≠ 0 := fun h0 => by simp [h0] at hx1
  refine isUnit_iff_exists_inv.2 ⟨⟨(x : E)⁻¹, by
    rw [Valuation.mem_integer_iff, map_inv₀, hx1]; simp⟩,
    Subtype.ext (mul_inv_cancel₀ hx0)⟩

/-- Every permitted lift of an invertible `k`-matrix has unit determinant in `v.integer`. -/
theorem isUnit_det_of_isPermittedLift {d : ℕ} {Λ : Matrix (Fin d) (Fin d) k}
    {Λhat : Matrix (Fin d) (Fin d) v.integer} (hΛ : IsUnit Λ.det)
    (hlift : IsPermittedLift v hp0 hp1 hr f Λ Λhat) : IsUnit Λhat.det := by
  refine isUnit_of_isUnit_mk_periodTruncation (r := r) hp0 hp1 ?_
  let φ := Ideal.Quotient.mk (v.periodIdeal p r)
  let ψ := residueToPeriodTruncation v hp0 hp1 hr f
  have hmat : Λhat.map φ = Λ.map ψ := Matrix.ext fun s t => hlift s t
  change IsUnit (φ Λhat.det)
  rw [RingHom.map_det φ Λhat]
  change IsUnit (Λhat.map φ).det
  rw [hmat]
  change IsUnit (ψ.mapMatrix Λ).det
  rw [← RingHom.map_det ψ Λ]
  exact hΛ.map ψ

/-- Fontaine's exact period solutions `Ĵ(M, Λhat, E)` in `v.integer`: tuples
`val : Fin d → v.integer` solving `val t ^ p = (-p) ^ (weight t) * ∑ s, Λhat s t * val s`. -/
@[ext]
structure ExactPeriodSolutions {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (p : ℕ) {d : ℕ} (weight : Fin d → ℕ)
    (Λhat : Matrix (Fin d) (Fin d) v.integer) where
  /-- The integral solution coordinates `x_t ∈ v.integer`. -/
  val : Fin d → v.integer
  /-- Each coordinate solves `x_t ^ p = (-p) ^ (weight t) * ∑ s, Λhat_{st} x_s`. -/
  eq : ∀ t, val t ^ p = (-(p : v.integer)) ^ weight t * ∑ s, Λhat s t * val s

omit hp in
theorem exactPeriodSolutions_iff_add_eq_zero {d : ℕ} {weight : Fin d → ℕ}
    {Λhat : Matrix (Fin d) (Fin d) v.integer} (val : Fin d → v.integer) :
    (∀ t, val t ^ p = (-(p : v.integer)) ^ weight t * ∑ s, Λhat s t * val s) ↔
      ∀ t, val t ^ p + (-1 : v.integer) ^ (weight t + 1) * (p : v.integer) ^ weight t *
        ∑ s, Λhat s t * val s = 0 := by
  refine forall_congr' fun t => ?_
  rw [← sub_eq_zero]
  convert Iff.rfl using 2
  rw [pow_succ', neg_eq_neg_one_mul (p : v.integer), mul_pow]
  ring

/-- Any exact period solution automatically satisfies
`x_t ∈ v.periodFiltrationIdeal p (weight t)`. -/
theorem ExactPeriodSolutions.mem_periodFiltrationIdeal {d : ℕ} {weight : Fin d → ℕ}
    {Λhat : Matrix (Fin d) (Fin d) v.integer} (x : ExactPeriodSolutions v p weight Λhat)
    (t : Fin d) : x.val t ∈ v.periodFiltrationIdeal p (weight t) := by
  rw [v.mem_periodFiltrationIdeal]
  have hval := congrArg (fun z : v.integer => v (z : E)) (x.eq t)
  push_cast at hval
  simp only [map_pow, map_mul, Valuation.map_neg] at hval
  rw [hval]
  have hsum : v (∑ s, (Λhat s t : E) * (x.val s : E)) ≤ 1 := by
    simpa using (v.mem_integer_iff _).1 (∑ s, Λhat s t * x.val s).property
  exact mul_le_of_le_one_right zero_le hsum

/-- Reduction of an exact period solution to a `HomTuple` over `A(E)`. -/
@[expose]
noncomputable def ExactPeriodSolutions.toHomTuple
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} {b : FilteredBasis M hpM r}
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat)
    (x : ExactPeriodSolutions v p b.weight Λhat) : HomTuple v hp0 hp1 hr f b where
  val t := Ideal.Quotient.mk (v.periodIdeal p r) (x.val t)
  mem_fil t := (v.mem_periodFiltration).2
    ⟨x.val t, v.mem_periodFiltrationIdeal.1 (x.mem_periodFiltrationIdeal t), rfl⟩
  phi_eq t := by
    rw [v.periodFrobenius_eq_mk hp0 hp1 hr (b.weight_le t) (x.mem_periodFiltrationIdeal t) rfl
      (x.eq t).symm, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, hlift s t]

/-- Reduction of an exact period solution modulo `v.periodIdeal p r` defines a morphism
`M ⟶ A(E)`. -/
@[expose]
noncomputable def ExactPeriodSolutions.toHom
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} {b : FilteredBasis M hpM r}
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat)
    (x : ExactPeriodSolutions v p b.weight Λhat) :
    M ⟶ v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f :=
  (homEquivTuple v hp0 hp1 hr f b).symm (x.toHomTuple hlift)

theorem ExactPeriodSolutions.toHom_basis
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} {b : FilteredBasis M hpM r}
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat)
    (x : ExactPeriodSolutions v p b.weight Λhat) (t : Fin b.dim) :
    ((x.toHom hlift) (b.basis t) : v.PeriodTruncation p r) =
      Ideal.Quotient.mk (v.periodIdeal p r) (x.val t) :=
  homEquivTuple_symm_apply_basis v hp0 hp1 hr f b (x.toHomTuple hlift) t

/-- Pushforward of an exact period solution along a valuation-compatible field map
`g : E →+* E'`. -/
@[expose]
def ExactPeriodSolutions.map {E₁ Γ₁ E₂ Γ₂ : Type*} [Field E₁] [Field E₂]
    [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    {v₁ : Valuation E₁ Γ₁} {v₂ : Valuation E₂ Γ₂} {p d : ℕ} {weight : Fin d → ℕ}
    {Λhat : Matrix (Fin d) (Fin d) v₁.integer} (g : E₁ →+* E₂)
    (hg : (v₂.comap g).IsEquiv v₁) (x : ExactPeriodSolutions v₁ p weight Λhat) :
    ExactPeriodSolutions v₂ p weight
      (Λhat.map (g.restrict v₁.integer v₂.integer fun _ hx =>
        (v₂.mem_integer_iff _).2 (hg.le_one_iff_le_one.2 ((v₁.mem_integer_iff _).1 hx)))) where
  val t := ⟨g (x.val t), hg.le_one_iff_le_one.2 (x.val t).property⟩
  eq t := by
    ext1
    have hg_eq := congrArg (fun z : v₁.integer => g z) (x.eq t)
    have hres : ∀ z : v₁.integer, ((g.restrict v₁.integer v₂.integer (fun _ hx =>
        (v₂.mem_integer_iff _).2 (hg.le_one_iff_le_one.2 ((v₁.mem_integer_iff _).1 hx))) z :
        v₂.integer) : E₂) = g z := fun _ => rfl
    push_cast at hg_eq ⊢
    simp only [map_pow, map_mul, map_neg, map_natCast, map_sum, Matrix.map_apply, hres] at hg_eq ⊢
    exact hg_eq

@[simp]
theorem ExactPeriodSolutions.map_val {E₁ Γ₁ E₂ Γ₂ : Type*} [Field E₁] [Field E₂]
    [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    {v₁ : Valuation E₁ Γ₁} {v₂ : Valuation E₂ Γ₂} {p d : ℕ} {weight : Fin d → ℕ}
    {Λhat : Matrix (Fin d) (Fin d) v₁.integer} (g : E₁ →+* E₂)
    (hg : (v₂.comap g).IsEquiv v₁) (x : ExactPeriodSolutions v₁ p weight Λhat) (t : Fin d) :
    ((x.map g hg).val t : E₂) = g (x.val t) :=
  rfl

end PermittedLift

section MapHomCompat

universe uE

variable {E E' : Type uE} {Γ₀ Γ₀' : Type*} [Field E] [Field E']
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₀']
  {v : Valuation E Γ₀} {v' : Valuation E' Γ₀'} {p r : ℕ} [Fact p.Prime]
  {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hp0' : (p : E') ≠ 0) (hp1' : v' (p : E') < 1)
  (hr : r + 1 < p) (f : WittVector p k →+* v.integer) (f' : WittVector p k →+* v'.integer)

/-- Reducing a mapped exact period solution `(x.map g hg).toHom` agrees with postcomposing
`x.toHom` with `Valuation.PeriodTruncation.mapHom`. -/
theorem ExactPeriodSolutions.toHom_map (g : E →+* E') (hg : (v'.comap g).IsEquiv v)
    (hf : ∀ w : WittVector p k, (f' w : E') = g (f w))
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} {b : FilteredBasis M hpM r}
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat)
    (x : ExactPeriodSolutions v p b.weight Λhat) :
    (x.map g hg).toHom (hlift := fun s t => by
      have := congrArg (Valuation.PeriodTruncation.map p r g hg) (hlift s t)
      rwa [Valuation.PeriodTruncation.map_mk, map_residueToPeriodTruncation v hp0 hp1 hr f
        hp0' hp1' f' g hg hf] at this) =
      x.toHom hlift ≫
        Valuation.PeriodTruncation.mapHom hp0 hp1 hr (WittVector.isFrobeniusLift_frobenius p k)
          f f' hp0' hp1' g hg hf := by
  let _ := residueModule k hpM
  refine FilteredFrobeniusModule.hom_ext (LinearMap.ext fun z => ?_)
  conv_lhs => rw [← b.basis.sum_repr z]
  conv_rhs => rw [← b.basis.sum_repr z]
  simp only [FilteredFrobeniusModule.hom_comp, LinearMap.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨w, hw⟩ := WittVector.constantCoeff_surjective p (b.basis.repr z t)
  rw [← hw, smul_residueModule]
  change ((x.map g hg).toHom _).hom (w • b.basis t) =
    (Valuation.PeriodTruncation.mapHom hp0 hp1 hr (WittVector.isFrobeniusLift_frobenius p k)
      f f' hp0' hp1' g hg hf).hom ((x.toHom hlift).hom (w • b.basis t))
  rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
  congr 1
  let xt : v.PeriodTruncation p r := x.toHom hlift (b.basis t)
  change ((x.map g hg).toHom _ (b.basis t) : v'.PeriodTruncation p r) =
    (Valuation.PeriodTruncation.mapHom hp0 hp1 hr (WittVector.isFrobeniusLift_frobenius p k)
      f f' hp0' hp1' g hg hf xt : v'.PeriodTruncation p r)
  rw [Valuation.PeriodTruncation.mapHom_apply, show xt = Ideal.Quotient.mk (v.periodIdeal p r)
    (x.val t) from toHom_basis hlift x t, Valuation.PeriodTruncation.map_mk]
  exact (toHom_basis _ (x.map g hg) t).trans (congrArg _ (Subtype.ext rfl))

end MapHomCompat

/-! ### Uniqueness of Hensel lifts (`toHom_injective`) -/

section Uniqueness

private theorem valuation_term_lt_of_difference {E Γ₀ : Type*} [Field E]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀) {p r w k : ℕ}
    [hp : Fact p.Prime] (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p)
    (hw : w ≤ r) (hk : k ∈ Finset.Ioo 0 p) {a δ₁ Mval : E}
    (hMpos : 0 < v Mval) (hδM : v δ₁ ≤ v Mval) (ha : v a ^ p ≤ v (p : E) ^ w)
    (hM : v Mval ^ (p - 1) < v (p : E) ^ r) :
    v ((p : E) * (a ^ k * δ₁ ^ (p - k) * ((p.choose k / p : ℕ) : E))) <
      v (p : E) ^ w * v Mval := by
  obtain ⟨_hk0, hkp⟩ := Finset.mem_Ioo.1 hk
  have hp_pos : 0 < v (p : E) := pos_iff_ne_zero.2 (v.ne_zero_iff.2 hp0)
  have hpow_le : v Mval ^ (p - 1) ≤ v (p : E) ^ w :=
    hM.le.trans (pow_le_pow_right_of_le_one' hp1.le hw)
  have hpk : p - k = (p - 1 - k) + 1 := by omega
  have hterm : v ((p : E) * (a ^ k * δ₁ ^ (p - k) * ((p.choose k / p : ℕ) : E))) ≤
      (v (p : E) * v a ^ k * v Mval ^ (p - 1 - k)) * v Mval := by
    simp only [map_mul, map_pow]
    rw [hpk, pow_succ]
    have hcoeff : v ((p.choose k / p : ℕ) : E) ≤ 1 := v.map_natCast_le_one _
    have h1 : v (p : E) * (v a ^ k * (v δ₁ ^ (p - 1 - k) * v δ₁) *
        v ((p.choose k / p : ℕ) : E)) ≤
        v (p : E) * (v a ^ k * (v Mval ^ (p - 1 - k) * v Mval) * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul' (mul_le_mul_of_nonneg_left
        (mul_le_mul' (pow_le_pow_left₀ zero_le hδM _) hδM) zero_le) hcoeff) zero_le
    simpa [mul_assoc] using h1
  refine hterm.trans_lt ((mul_lt_mul_iff_of_pos_right hMpos).2 ?_)
  have hN : p * (p - 1) > 0 := Nat.mul_pos hp.out.pos (Nat.sub_pos_of_lt hp.out.one_lt)
  refine (pow_lt_pow_iff_left₀ zero_le zero_le hN.ne').1 ?_
  have hcalc : (v (p : E) * v a ^ k * v Mval ^ (p - 1 - k)) ^ (p * (p - 1)) ≤
      v (p : E) ^ (p * (p - 1) + w * k * (p - 1) + w * p * (p - 1 - k)) := by
    rw [mul_pow, mul_pow, pow_add, pow_add]
    refine mul_le_mul' (mul_le_mul_of_nonneg_left ?_ zero_le) ?_
    · rw [← pow_mul, show k * (p * (p - 1)) = p * (k * (p - 1)) by ring, pow_mul]
      exact (pow_le_pow_left₀ zero_le ha _).trans_eq (by rw [← pow_mul, mul_assoc])
    · rw [← pow_mul, show (p - 1 - k) * (p * (p - 1)) = (p - 1) * (p * (p - 1 - k)) by ring,
        pow_mul]
      exact (pow_le_pow_left₀ zero_le hpow_le _).trans_eq (by rw [← pow_mul, mul_assoc])
  have hexp : w * (p * (p - 1)) < p * (p - 1) + w * k * (p - 1) + w * p * (p - 1 - k) := by
    have hk_le : k ≤ p - 1 := Nat.le_pred_of_lt hkp
    zify [hp.out.one_le, hk_le]
    nlinarith [show (w : ℤ) + 2 ≤ p by omega, show (k : ℤ) ≤ p - 1 by omega]
  calc (v (p : E) * v a ^ k * v Mval ^ (p - 1 - k)) ^ (p * (p - 1))
      ≤ v (p : E) ^ (p * (p - 1) + w * k * (p - 1) + w * p * (p - 1 - k)) := hcalc
    _ < v (p : E) ^ (w * (p * (p - 1))) := pow_lt_pow_right_of_lt_one₀ hp_pos hp1 hexp
    _ = (v (p : E) ^ w) ^ (p * (p - 1)) := by rw [← pow_mul]

private theorem valuation_pow_sub_pow_lt {E Γ₀ : Type*} [Field E]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀) {p r w : ℕ} [hp : Fact p.Prime]
    (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p) (hw : w ≤ r)
    {a δ₁ Mval : E} (hMpos : 0 < v Mval) (hδM : v δ₁ ≤ v Mval)
    (ha : v a ^ p ≤ v (p : E) ^ w) (hM : v Mval ^ (p - 1) < v (p : E) ^ r) :
    v ((a + δ₁) ^ p - a ^ p) < v (p : E) ^ w * v Mval := by
  have hp_pos : 0 < v (p : E) := pos_iff_ne_zero.2 (v.ne_zero_iff.2 hp0)
  have htarget : 0 < v (p : E) ^ w * v Mval := mul_pos (pow_pos hp_pos w) hMpos
  have hexpand : (a + δ₁) ^ p - a ^ p = δ₁ ^ p +
      ∑ k ∈ Finset.Ioo 0 p,
        (p : E) * (a ^ k * δ₁ ^ (p - k) * ((p.choose k / p : ℕ) : E)) := by
    rw [add_pow_prime_eq' hp.out a δ₁, add_assoc, add_sub_cancel_left, Finset.mul_sum]
  rw [hexpand]
  refine (v.map_add _ _).trans_lt (max_lt ?_ (v.map_sum_lt' htarget fun k hk =>
    valuation_term_lt_of_difference v hp0 hp1 hr hw hk hMpos hδM ha hM))
  have hp1_add : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
  conv_lhs => rw [map_pow, hp1_add, pow_succ]
  calc v δ₁ ^ (p - 1) * v δ₁
      ≤ v Mval ^ (p - 1) * v Mval := mul_le_mul' (pow_le_pow_left₀ zero_le hδM _) hδM
    _ < v (p : E) ^ r * v Mval := (mul_lt_mul_iff_of_pos_right hMpos).2 hM
    _ ≤ v (p : E) ^ w * v Mval :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right_of_le_one' hp1.le hw) zero_le

/-- Over any valued field `(E, v)` with `0 < v p < 1` and `r + 1 < p`, two exact period solutions
sharing the same reduction modulo `v.periodIdeal p r` are equal, provided `IsUnit Λhat.det` and all
weights are `≤ r`. -/
theorem ExactPeriodSolutions.ext_of_mk_eq {E Γ₀ : Type*} [Field E]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀} {p r : ℕ} [hp : Fact p.Prime]
    (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p) {d : ℕ} {weight : Fin d → ℕ}
    (hw : ∀ t, weight t ≤ r) {Λhat : Matrix (Fin d) (Fin d) v.integer} (hΛ : IsUnit Λhat.det)
    {x x' : ExactPeriodSolutions v p weight Λhat}
    (heq : ∀ t, Ideal.Quotient.mk (v.periodIdeal p r) (x.val t) =
      Ideal.Quotient.mk (v.periodIdeal p r) (x'.val t)) : x = x' := by
  by_contra hne
  let δ : Fin d → v.integer := fun t => x.val t - x'.val t
  have hδne : ∃ t, δ t ≠ 0 := by
    by_contra! hzero
    exact hne (ExactPeriodSolutions.ext (funext fun t => sub_eq_zero.1 (hzero t)))
  obtain ⟨t_ne, ht_ne⟩ := hδne
  obtain ⟨t₀, _, ht₀⟩ :=
    Finset.exists_max_image Finset.univ (fun t => v (δ t : E)) ⟨t_ne, Finset.mem_univ _⟩
  have hMpos : 0 < v (δ t₀ : E) :=
    lt_of_lt_of_le (pos_iff_ne_zero.2 (v.ne_zero_iff.2 (Subtype.coe_ne_coe.2 ht_ne)))
      (ht₀ t_ne (Finset.mem_univ _))
  have hMlt : v (δ t₀ : E) ^ (p - 1) < v (p : E) ^ r :=
    (v.mem_periodIdeal hp0).1 (Ideal.Quotient.eq.1 (heq t₀))
  let u : Fin d → v.integer := fun t => ∑ s, Λhat s t * δ s
  have hΛT : IsUnit Λhat.transpose.det := by rw [Matrix.det_transpose]; exact hΛ
  have hu_vec : Λhat.transpose.mulVec δ = u :=
    funext fun t => by simp [u, Matrix.mulVec, dotProduct]
  have hδ_rec : δ = (Λhat.transpose)⁻¹.mulVec u := by
    rw [← hu_vec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hΛT, Matrix.one_mulVec]
  obtain ⟨t₁, _, ht₁⟩ :=
    Finset.exists_max_image Finset.univ (fun t => v (u t : E)) ⟨t₀, Finset.mem_univ _⟩
  have hMu : v (δ t₀ : E) ≤ v (u t₁ : E) := by
    have h0 : δ t₀ = ∑ t, (Λhat.transpose)⁻¹ t₀ t * u t := congrFun hδ_rec t₀
    have hsum :
        v (δ t₀ : E) ≤ v (∑ t, (((Λhat.transpose)⁻¹ t₀ t * u t : v.integer) : E)) :=
      (congrArg (fun z : v.integer => v (z : E)) h0).trans_le (by push_cast; rfl)
    refine hsum.trans (v.map_sum_le fun t _ => ?_)
    rw [Subring.coe_mul, map_mul]
    calc v ((Λhat.transpose)⁻¹ t₀ t : E) * v (u t : E)
        ≤ 1 * v (u t₁ : E) := mul_le_mul' ((Λhat.transpose)⁻¹ t₀ t).property
          (ht₁ t (Finset.mem_univ _))
      _ = v (u t₁ : E) := one_mul _
  have hu_eq : (-(p : E)) ^ weight t₁ * (u t₁ : E) =
      ((x'.val t₁ : E) + (δ t₁ : E)) ^ p - (x'.val t₁ : E) ^ p := by
    have hxadd : (x'.val t₁ : E) + (δ t₁ : E) = (x.val t₁ : E) := by
      simp [δ, AddSubgroupClass.coe_sub]
    rw [hxadd]
    have hx1 := congrArg (fun z : v.integer => (z : E)) (x.eq t₁)
    have hx2 := congrArg (fun z : v.integer => (z : E)) (x'.eq t₁)
    push_cast at hx1 hx2
    have hdiff : (u t₁ : E) =
        ∑ s, ((Λhat s t₁ : E) * (x.val s : E)) -
          ∑ s, ((Λhat s t₁ : E) * (x'.val s : E)) := by
      simp [u, δ, mul_sub, Finset.sum_sub_distrib, AddSubgroupClass.coe_sub]
    rw [hdiff, mul_sub, ← hx1, ← hx2]
  have ha : v (x'.val t₁ : E) ^ p ≤ v (p : E) ^ weight t₁ :=
    (v.mem_periodFiltrationIdeal).1 (x'.mem_periodFiltrationIdeal t₁)
  have hlt := valuation_pow_sub_pow_lt v hp0 hp1 hr (hw t₁) hMpos
    (ht₀ t₁ (Finset.mem_univ _)) ha hMlt
  have hv_eq : v (p : E) ^ weight t₁ * v (u t₁ : E) =
      v (((x'.val t₁ : E) + (δ t₁ : E)) ^ p - (x'.val t₁ : E) ^ p) := by
    have := congrArg v hu_eq
    simpa [map_mul, map_pow, Valuation.map_neg] using this
  have hge :
      v (p : E) ^ weight t₁ * v (δ t₀ : E) ≤ v (p : E) ^ weight t₁ * v (u t₁ : E) :=
    mul_le_mul_of_nonneg_left hMu zero_le
  exact (hge.trans_lt (hv_eq ▸ hlt)).false

/-- For a generating `p`-torsion filtered Frobenius module `M`, the map
`ExactPeriodSolutions.toHom : Ĵ(M, Λhat, E) → (M ⟶ A(E))` is injective over any valued field
`(E, v)` with `0 < v p < 1` and `r + 1 < p`. -/
theorem ExactPeriodSolutions.toHom_injective {E Γ₀ : Type*} [Field E]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀} {p r : ℕ} [Fact p.Prime]
    {k : Type*} [Field k] [CharP k p] [PerfectRing k p] (hp0 : (p : E) ≠ 0)
    (hp1 : v (p : E) < 1) (hr : r + 1 < p) (f : WittVector p k →+* v.integer)
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} (hgen : M.IsGenerating) (b : FilteredBasis M hpM r)
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat) :
    Function.Injective (fun x : ExactPeriodSolutions v p b.weight Λhat => x.toHom hlift) := by
  intro x x' h
  have hΛ : IsUnit Λhat.det :=
    isUnit_det_of_isPermittedLift (b.isUnit_det_frobMatrix b.isSupportedIn hgen) hlift
  refine ExactPeriodSolutions.ext_of_mk_eq hp0 hp1 hr b.weight_le hΛ fun t => ?_
  have ht := congrArg (fun g : M ⟶ _ => (g (b.basis t) : v.PeriodTruncation p r)) h
  rwa [ExactPeriodSolutions.toHom_basis, ExactPeriodSolutions.toHom_basis] at ht

end Uniqueness

end TauCeti.FilteredFrobeniusModule
