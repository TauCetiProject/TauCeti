/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Algebra.Category.FilteredFrobeniusModule.FilteredBasis
public import TauCeti.Algebra.Category.FilteredFrobeniusModule.PeriodTruncation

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

/-! ### Residue action on `v.periodTruncationModule` -/

section ResidueAction

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
  {p r : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p) (f : WittVector p k →+* v.integer)

/-- The canonical ring homomorphism `k →+* v.PeriodTruncation p r` induced by
`f : W(k) →+* v.integer` via `W(k) ⧸ (p) ≃+* k`. -/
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
theorem residueToPeriodTruncation_eq_mk_teichmuller (c : k) :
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
    Valuation.periodTruncationModuleEquiv hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f (w • y) =
      residueToPeriodTruncation v hp0 hp1 hr f (WittVector.constantCoeff w) *
        Valuation.periodTruncationModuleEquiv hp0 hp1 hr
          (WittVector.isFrobeniusLift_frobenius p k) f y := by
  rw [Valuation.periodTruncationModule_smul, residueToPeriodTruncation_constantCoeff]

/-- The `k`-scalar action on `v.periodTruncationModule` via `TauCeti.WittVector.residueModule`
agrees with multiplication by `residueToPeriodTruncation`. -/
theorem periodTruncationModule_residue_smul (c : k)
    (y : v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f) :
    let _ := TauCeti.WittVector.residueModule k
      (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f)
    Valuation.periodTruncationModuleEquiv hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f (c • y) =
      residueToPeriodTruncation v hp0 hp1 hr f c *
        Valuation.periodTruncationModuleEquiv hp0 hp1 hr
          (WittVector.isFrobeniusLift_frobenius p k) f y := by
  intro _
  rw [TauCeti.WittVector.residueModule_smul, periodTruncationModule_smul_eq,
    WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

/-- Compatibility of `residueToPeriodTruncation` with `Valuation.PeriodTruncation.map`. -/
theorem map_residueToPeriodTruncation {E' Γ₀' : Type*} [Field E']
    [LinearOrderedCommGroupWithZero Γ₀'] {v' : Valuation E' Γ₀'} (hp0' : (p : E') ≠ 0)
    (hp1' : v' (p : E') < 1) (f' : WittVector p k →+* v'.integer) (g : E →+* E')
    (hg : (v'.comap g).IsEquiv v)
    (hf : ∀ w : WittVector p k, (f' w : E') = g (f w)) (c : k) :
    Valuation.PeriodTruncation.map p r g hg (residueToPeriodTruncation v hp0 hp1 hr f c) =
      residueToPeriodTruncation v' hp0' hp1' hr f' c := by
  rw [residueToPeriodTruncation_eq_mk_teichmuller, residueToPeriodTruncation_eq_mk_teichmuller,
    Valuation.PeriodTruncation.map_mk]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (hf _).symm)

end ResidueAction

/-! ### Tuple description of `M ⟶ A(E)` -/

section HomTupleSection

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
  {p r : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p) (f : WittVector p k →+* v.integer)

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

variable {v hp0 hp1 hr f}
  {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
  {hpM : ∀ x : M, p • x = 0} {b : FilteredBasis M hpM r}

/-- The `W(k)`-linear map `M →ₗ[W(k)] A(E)` sending each basis vector `b.basis t` to `y t`. -/
noncomputable def homOfTupleLinearMap (y : Fin b.dim → v.PeriodTruncation p r) :
    M →ₗ[WittVector p k]
      v.periodTruncationModule p r hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f :=
  letI := TauCeti.WittVector.residueModule k hpM
  letI := TauCeti.WittVector.residueModule k
    (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
  let e := Valuation.periodTruncationModuleEquiv hp0 hp1 hr
    (WittVector.isFrobeniusLift_frobenius p k) f
  let g_k := b.basis.constr k (fun t => e.symm (y t))
  { toFun := g_k
    map_add' := g_k.map_add
    map_smul' w x := by
      rw [RingHom.id_apply, ← TauCeti.WittVector.smul_residueModule k hpM w x,
        ← TauCeti.WittVector.smul_residueModule k
          (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
            (WittVector.isFrobeniusLift_frobenius p k) f) w (g_k x)]
      exact g_k.map_smul _ _ }

theorem homOfTupleLinearMap_basis (y : Fin b.dim → v.PeriodTruncation p r)
    (t : Fin b.dim) :
    Valuation.periodTruncationModuleEquiv hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f
        ((homOfTupleLinearMap (hp0 := hp0) (hp1 := hp1) (hr := hr) (f := f) (b := b) y)
          (b.basis t)) =
      y t := by
  let _ := TauCeti.WittVector.residueModule k hpM
  let _ := TauCeti.WittVector.residueModule k
    (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
  let e := Valuation.periodTruncationModuleEquiv hp0 hp1 hr
    (WittVector.isFrobeniusLift_frobenius p k) f
  have hbasis : (homOfTupleLinearMap (hp0 := hp0) (hp1 := hp1) (hr := hr) (f := f) (b := b) y)
      (b.basis t) = e.symm (y t) :=
    b.basis.constr_basis k (fun s => e.symm (y s)) t
  rw [hbasis]
  exact e.apply_symm_apply (y t)

theorem homOfTupleLinearMap_apply (y : Fin b.dim → v.PeriodTruncation p r) (x : M) :
    Valuation.periodTruncationModuleEquiv hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f
        (homOfTupleLinearMap (hp0 := hp0) (hp1 := hp1) (hr := hr) (f := f) (b := b) y x) =
      ∑ t, residueToPeriodTruncation v hp0 hp1 hr f
        ((@Module.Basis.repr (Fin b.dim) k M _ _
          (TauCeti.WittVector.residueModule k hpM) b.basis) x t) *
        y t := by
  let _ := TauCeti.WittVector.residueModule k hpM
  let _ := TauCeti.WittVector.residueModule k
    (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
  let g := homOfTupleLinearMap (hp0 := hp0) (hp1 := hp1) (hr := hr) (f := f) (b := b) y
  conv_lhs => rw [← b.basis.sum_repr x]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [TauCeti.WittVector.linearMap_residue_smul k hpM
      (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f) g,
    periodTruncationModule_residue_smul, homOfTupleLinearMap_basis]

theorem homOfTuple_map_fil (tuple : HomTuple v hp0 hp1 hr f b) (i : ℤ) :
    M.fil i ≤ Submodule.comap (homOfTupleLinearMap tuple.val)
      ((v.periodTruncationModule p r hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f).fil i) := by
  intro x hx
  rw [Submodule.mem_comap, Valuation.mem_periodTruncationModule_fil, homOfTupleLinearMap_apply]
  by_cases hi : i ≤ 0
  · rw [Int.toNat_of_nonpos hi, v.periodFiltration_zero]
    trivial
  · have hxn : x ∈ M.fil (i.toNat : ℤ) := by rwa [Int.toNat_of_nonneg (by omega)]
    refine Ideal.sum_mem (v.periodFiltration p r i.toNat) fun t _ => ?_
    by_cases hct :
        (@Module.Basis.repr (Fin b.dim) k M _ _
          (TauCeti.WittVector.residueModule k hpM) b.basis) x t = 0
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
  rw [M.phi_eq_zero_of_mem_succ (fun y => by simpa [Nat.cast_smul_eq_nsmul] using hpM y) hx hx1,
    map_zero, Valuation.periodTruncationModule_phi_of_neg hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f hi]

/-- Divided-Frobenius compatibility for `homOfTupleLinearMap` on nonnegative indices `n : ℕ`:
both sides expand along the weight-`n` basis coordinates via `FilteredBasis.phi_nat_eq_sum`. -/
theorem homOfTuple_phi_nat (tuple : HomTuple v hp0 hp1 hr f b) (n : ℕ)
    (x : M) (hx : x ∈ M.fil (n : ℤ)) :
    homOfTupleLinearMap tuple.val (M.phi (n : ℤ) ⟨x, hx⟩) =
      (v.periodTruncationModule p r hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f).phi (n : ℤ)
        ⟨homOfTupleLinearMap tuple.val x, homOfTuple_map_fil tuple n hx⟩ := by
  let _ := TauCeti.WittVector.residueModule k hpM
  let hpA := Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
    (WittVector.isFrobeniusLift_frobenius p k) f
  let _ := TauCeti.WittVector.residueModule k hpA
  let A := v.periodTruncationModule p r hp0 hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f
  let e := Valuation.periodTruncationModuleEquiv hp0 hp1 hr
    (WittVector.isFrobeniusLift_frobenius p k) f
  let g := homOfTupleLinearMap (hp0 := hp0) (hp1 := hp1) (hr := hr) (f := f) (b := b) tuple.val
  apply e.injective
  -- Expand the LHS via `b.phi_nat_eq_sum`, `b.phi_basis_eq`, and `tuple.phi_eq`.
  have hlhs : e (g (M.phi n ⟨x, hx⟩)) =
      ∑ t, if n = b.weight t then
        residueToPeriodTruncation v hp0 hp1 hr f (b.basis.repr x t ^ p) *
          v.periodFrobenius p r (b.weight t) ⟨tuple.val t, tuple.mem_fil t⟩
      else 0 := by
    rw [b.phi_nat_eq_sum n hx, map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rw [TauCeti.WittVector.linearMap_residue_smul k hpM hpA g,
        periodTruncationModule_residue_smul, b.phi_basis_eq t, map_sum, map_sum, tuple.phi_eq t]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [TauCeti.WittVector.linearMap_residue_smul k hpM hpA g,
        periodTruncationModule_residue_smul, homOfTupleLinearMap_basis]
    · simp
  -- Expand the RHS by splitting `g x` as a sum of basis terms in `A.fil n` and applying `φ^n`.
  let vA : Fin b.dim → A.fil n := fun t =>
    if h : n ≤ b.weight t then
      ⟨b.basis.repr x t • g (b.basis t), by
        rw [TauCeti.WittVector.residueModule_smul]
        exact Submodule.smul_mem _ _ (homOfTuple_map_fil tuple n (b.basis_mem_fil_of_le h))⟩
    else 0
  have hgx_sum : (⟨g x, homOfTuple_map_fil tuple n hx⟩ : A.fil n) = ∑ t, vA t := by
    ext1
    rw [Submodule.coe_sum, Submodule.coe_mk]
    conv_lhs => rw [← b.basis.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : n ≤ b.weight t
    · rw [TauCeti.WittVector.linearMap_residue_smul k hpM hpA g]
      simp [vA, h]
    · have ht0 : b.basis.repr x t = 0 := by
        by_contra hne
        exact h ((b.mem_fil_iff n x).1 hx t hne)
      rw [TauCeti.WittVector.linearMap_residue_smul k hpM hpA g, ht0, zero_smul]
      simp [vA, h]
  have hrhs : e (A.phi n ⟨g x, homOfTuple_map_fil tuple n hx⟩) =
      ∑ t, if n = b.weight t then
        residueToPeriodTruncation v hp0 hp1 hr f (b.basis.repr x t ^ p) *
          v.periodFrobenius p r (b.weight t) ⟨tuple.val t, tuple.mem_fil t⟩
      else 0 := by
    rw [hgx_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hle : n ≤ b.weight t
    · have hmem_symm :
          Valuation.periodTruncationModuleEquiv hp0 hp1 hr
            (WittVector.isFrobeniusLift_frobenius p k) f (e.symm (tuple.val t)) ∈
            v.periodFiltration p r n := by
        have heq : Valuation.periodTruncationModuleEquiv hp0 hp1 hr
            (WittVector.isFrobeniusLift_frobenius p k) f (e.symm (tuple.val t)) =
            tuple.val t := e.apply_symm_apply _
        rw [heq]
        exact v.periodFiltration_antitone hle (tuple.mem_fil t)
      have hv : vA t = WittVector.teichmuller p (b.basis.repr x t) •
          ⟨e.symm (tuple.val t), (Valuation.mem_periodTruncationModule_fil_natCast hp0 hp1 hr
            (WittVector.isFrobeniusLift_frobenius p k) f n _).2 hmem_symm⟩ := by
        ext1
        have hv_coe : (vA t : A) = b.basis.repr x t • g (b.basis t) := by simp [vA, hle]
        rw [hv_coe, TauCeti.WittVector.residueModule_smul]
        congr 1
        apply e.injective
        rw [e.apply_symm_apply]
        exact homOfTupleLinearMap_basis tuple.val t
      have hsub :
          (⟨Valuation.periodTruncationModuleEquiv hp0 hp1 hr
              (WittVector.isFrobeniusLift_frobenius p k) f (e.symm (tuple.val t)), hmem_symm⟩ :
            v.periodFiltration p r n) =
          ⟨tuple.val t, v.periodFiltration_antitone hle (tuple.mem_fil t)⟩ :=
        Subtype.ext (e.apply_symm_apply _)
      rw [hv, (A.phi n).map_smulₛₗ, WittVector.frobenius_teichmuller, ← map_pow,
        ← TauCeti.WittVector.residueModule_smul k hpA, periodTruncationModule_residue_smul,
        Valuation.periodTruncationModule_phi_natCast, hsub]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · have hne : n ≠ b.weight t := hlt.ne
        have hi0 : v.periodFrobenius p r n
            ⟨tuple.val t, v.periodFiltration_antitone hle (tuple.mem_fil t)⟩ = 0 :=
          v.periodFrobenius_eq_zero_of_mem_succ hp0 hp1 hr _
            (v.periodFiltration_antitone hlt (tuple.mem_fil t))
        simp [hne, hi0]
    · have hv0 : vA t = 0 := by simp [vA, hle]
      have hne : n ≠ b.weight t := fun heq => hle heq.le
      simp [hv0, hne]
  exact hlhs.trans hrhs.symm

/-- The morphism `M ⟶ A(E)` associated to a `HomTuple`. -/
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

@[simp]
theorem HomTuple.toHom_basis (tuple : HomTuple v hp0 hp1 hr f b) (t : Fin b.dim) :
    Valuation.periodTruncationModuleEquiv hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f
        ((tuple.toHom).hom (b.basis t)) =
      tuple.val t :=
  homOfTupleLinearMap_basis tuple.val t

/-- The `HomTuple` extracted by evaluating a morphism `g : M ⟶ A(E)` on the basis `b`. -/
noncomputable def tupleOfHom
    (g : M ⟶ v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f) :
    HomTuple v hp0 hp1 hr f b where
  val t := Valuation.periodTruncationModuleEquiv hp0 hp1 hr
    (WittVector.isFrobeniusLift_frobenius p k) f (g.hom (b.basis t))
  mem_fil t := (Valuation.mem_periodTruncationModule_fil_natCast hp0 hp1 hr
    (WittVector.isFrobeniusLift_frobenius p k) f _ _).1 (g.map_fil (b.weight t) (b.basis_mem_fil t))
  phi_eq t := by
    let _ := TauCeti.WittVector.residueModule k hpM
    let hpA := Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f
    let _ := TauCeti.WittVector.residueModule k hpA
    let e := Valuation.periodTruncationModuleEquiv hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f
    have hphi := congrArg e (g.hom_phi (b.weight t) (b.basis t) (b.basis_mem_fil t))
    rw [Valuation.periodTruncationModule_phi_natCast] at hphi
    rw [← hphi, b.phi_basis_eq t, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [TauCeti.WittVector.linearMap_residue_smul k hpM hpA g.hom,
      periodTruncationModule_residue_smul]

@[simp]
theorem tupleOfHom_val
    (g : M ⟶ v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
    (t : Fin b.dim) :
    (tupleOfHom g).val t =
      Valuation.periodTruncationModuleEquiv hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f (g.hom (b.basis t)) :=
  (rfl)

variable (v hp0 hp1 hr f b)

/-- Morphisms `M ⟶ A(E)` correspond bijectively to `HomTuple`s solving the Frobenius system
determined by a filtered `k`-basis `b`. -/
noncomputable def homEquivTuple :
    (M ⟶ v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f) ≃
      HomTuple v hp0 hp1 hr f b where
  toFun := tupleOfHom
  invFun := HomTuple.toHom
  left_inv g := by
    refine b.hom_ext (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f) fun t => ?_
    apply (Valuation.periodTruncationModuleEquiv hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f).injective
    exact HomTuple.toHom_basis (tupleOfHom g) t
  right_inv tuple := HomTuple.ext (funext fun t => HomTuple.toHom_basis tuple t)

@[simp]
theorem homEquivTuple_apply_val
    (g : M ⟶ v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
    (t : Fin b.dim) :
    (homEquivTuple v hp0 hp1 hr f b g).val t =
      Valuation.periodTruncationModuleEquiv hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f (g.hom (b.basis t)) :=
  (rfl)

@[simp]
theorem homEquivTuple_toHom (tuple : HomTuple v hp0 hp1 hr f b) :
    homEquivTuple v hp0 hp1 hr f b tuple.toHom = tuple :=
  (homEquivTuple v hp0 hp1 hr f b).apply_symm_apply tuple

theorem homEquivTuple_symm_apply (tuple : HomTuple v hp0 hp1 hr f b) :
    (homEquivTuple v hp0 hp1 hr f b).symm tuple = tuple.toHom :=
  (rfl)

@[simp]
theorem homEquivTuple_symm_apply_basis (tuple : HomTuple v hp0 hp1 hr f b) (t : Fin b.dim) :
    Valuation.periodTruncationModuleEquiv hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f
        (((homEquivTuple v hp0 hp1 hr f b).symm tuple).hom (b.basis t)) =
      tuple.val t :=
  HomTuple.toHom_basis tuple t

end HomTupleSection

/-! ### Permitted lifts and exact period solutions -/

section TeichmullerLift

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
  {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] (f : WittVector p k →+* v.integer)

/-- The canonical permitted lift obtained via Teichmüller lifts in `W(k)`. -/
def teichmullerLiftMatrix {d : ℕ} (Λ : Matrix (Fin d) (Fin d) k) :
    Matrix (Fin d) (Fin d) v.integer :=
  fun s t => f (WittVector.teichmuller p (Λ s t))

@[simp]
theorem teichmullerLiftMatrix_apply {d : ℕ} (Λ : Matrix (Fin d) (Fin d) k) (s t : Fin d) :
    teichmullerLiftMatrix v f Λ s t = f (WittVector.teichmuller p (Λ s t)) :=
  (rfl)

end TeichmullerLift

section PermittedLift

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
  {p r : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p) (f : WittVector p k →+* v.integer)

/-- A matrix `Λhat` over `v.integer` is a *permitted lift* of `Λ` over `k` when every entry
reduces modulo `v.periodIdeal p r` to the image of `Λ s t` under `residueToPeriodTruncation`. -/
def IsPermittedLift {d : ℕ} (Λ : Matrix (Fin d) (Fin d) k)
    (Λhat : Matrix (Fin d) (Fin d) v.integer) : Prop :=
  ∀ s t, Ideal.Quotient.mk (v.periodIdeal p r) (Λhat s t) =
    residueToPeriodTruncation v hp0 hp1 hr f (Λ s t)

theorem isPermittedLift_iff {d : ℕ} {Λ : Matrix (Fin d) (Fin d) k}
    {Λhat : Matrix (Fin d) (Fin d) v.integer} :
    IsPermittedLift v hp0 hp1 hr f Λ Λhat ↔
      ∀ s t, Ideal.Quotient.mk (v.periodIdeal p r) (Λhat s t) =
        residueToPeriodTruncation v hp0 hp1 hr f (Λ s t) :=
  (Iff.rfl)

theorem isPermittedLift_iff_val {d : ℕ} {Λ : Matrix (Fin d) (Fin d) k}
    {Λhat : Matrix (Fin d) (Fin d) v.integer} :
    IsPermittedLift v hp0 hp1 hr f Λ Λhat ↔
      ∀ s t, v ((Λhat s t : E) - f (WittVector.teichmuller p (Λ s t))) ^ (p - 1) <
        v (p : E) ^ r := by
  simp only [IsPermittedLift, residueToPeriodTruncation_eq_mk_teichmuller,
    v.periodTruncation_mk_eq_mk_iff hp0]

theorem isPermittedLift_teichmullerLiftMatrix {d : ℕ} (Λ : Matrix (Fin d) (Fin d) k) :
    IsPermittedLift v hp0 hp1 hr f Λ (teichmullerLiftMatrix v f Λ) := by
  intro s t
  simp

variable {v hp0 hp1 hr f}

/-- Permitted lifts push forward along valuation-compatible field maps intertwining the
structural maps from `W(k)`. -/
theorem IsPermittedLift.map {E' Γ₀' : Type*} [Field E'] [LinearOrderedCommGroupWithZero Γ₀']
    {v' : Valuation E' Γ₀'} (hp0' : (p : E') ≠ 0) (hp1' : v' (p : E') < 1)
    (f' : WittVector p k →+* v'.integer) (g : E →+* E') (hg : (v'.comap g).IsEquiv v)
    (hf : ∀ w : WittVector p k, (f' w : E') = g (f w)) {d : ℕ}
    {Λ : Matrix (Fin d) (Fin d) k} {Λhat : Matrix (Fin d) (Fin d) v.integer}
    (hlift : IsPermittedLift v hp0 hp1 hr f Λ Λhat) :
    IsPermittedLift v' hp0' hp1' hr f' Λ
      (Λhat.map (g.restrict v.integer v'.integer fun _ hx =>
        (v'.mem_integer_iff _).2 (hg.le_one_iff_le_one.2 ((v.mem_integer_iff _).1 hx)))) := by
  intro s t
  have h := congrArg (Valuation.PeriodTruncation.map p r g hg) (hlift s t)
  rw [Valuation.PeriodTruncation.map_mk,
    map_residueToPeriodTruncation v hp0 hp1 hr f hp0' hp1' f' g hg hf] at h
  rw [Matrix.map_apply]
  exact h

/-- Every permitted lift of an invertible `k`-matrix has unit determinant in `v.integer`. -/
theorem isUnit_det_of_isPermittedLift {d : ℕ} {Λ : Matrix (Fin d) (Fin d) k}
    {Λhat : Matrix (Fin d) (Fin d) v.integer} (hΛ : IsUnit Λ.det)
    (hlift : IsPermittedLift v hp0 hp1 hr f Λ Λhat) : IsUnit Λhat.det := by
  refine v.isUnit_of_isUnit_mk_periodTruncation (r := r) hp0 ?_
  let φ := Ideal.Quotient.mk (v.periodIdeal p r)
  let ψ := residueToPeriodTruncation v hp0 hp1 hr f
  have hmat : φ.mapMatrix Λhat = ψ.mapMatrix Λ := Matrix.ext fun s t => hlift s t
  rw [RingHom.map_det φ Λhat, hmat, ← RingHom.map_det ψ Λ]
  exact hΛ.map ψ

end PermittedLift

section ExactSolutionsDef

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

theorem pow_eq_neg_mul_iff_add_eq_zero {E Γ₀ : Type*} [Field E]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀} {p d : ℕ} {weight : Fin d → ℕ}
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
theorem ExactPeriodSolutions.mem_periodFiltrationIdeal {E Γ₀ : Type*} [Field E]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀} {p d : ℕ} [Fact p.Prime]
    {weight : Fin d → ℕ} {Λhat : Matrix (Fin d) (Fin d) v.integer}
    (x : ExactPeriodSolutions v p weight Λhat) (t : Fin d) :
    x.val t ∈ v.periodFiltrationIdeal p (weight t) := by
  rw [v.mem_periodFiltrationIdeal]
  have hval := congrArg (fun z : v.integer => v (z : E)) (x.eq t)
  push_cast at hval
  simp only [map_pow, map_mul, Valuation.map_neg] at hval
  rw [hval]
  have hsum : v (∑ s, (Λhat s t : E) * (x.val s : E)) ≤ 1 := by
    simpa using (v.mem_integer_iff _).1 (∑ s, Λhat s t * x.val s).property
  exact mul_le_of_le_one_right zero_le hsum

/-- Pushforward of an exact period solution along a valuation-compatible field map
`g : E →+* E'`. -/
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
  (rfl)

theorem ExactPeriodSolutions.map_id_val {E₁ Γ₁ : Type*} [Field E₁]
    [LinearOrderedCommGroupWithZero Γ₁] {v₁ : Valuation E₁ Γ₁} {p d : ℕ} {weight : Fin d → ℕ}
    {Λhat : Matrix (Fin d) (Fin d) v₁.integer}
    (hg : (v₁.comap (RingHom.id E₁)).IsEquiv v₁)
    (x : ExactPeriodSolutions v₁ p weight Λhat) (t : Fin d) :
    ((x.map (RingHom.id E₁) hg).val t : E₁) = x.val t :=
  (rfl)

theorem ExactPeriodSolutions.map_comp_val {E₁ Γ₁ E₂ Γ₂ E₃ Γ₃ : Type*} [Field E₁] [Field E₂]
    [Field E₃] [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    [LinearOrderedCommGroupWithZero Γ₃] {v₁ : Valuation E₁ Γ₁} {v₂ : Valuation E₂ Γ₂}
    {v₃ : Valuation E₃ Γ₃} {p d : ℕ} {weight : Fin d → ℕ}
    {Λhat : Matrix (Fin d) (Fin d) v₁.integer} (g : E₁ →+* E₂) (g' : E₂ →+* E₃)
    (hg : (v₂.comap g).IsEquiv v₁) (hg' : (v₃.comap g').IsEquiv v₂)
    (hgg' : (v₃.comap (g'.comp g)).IsEquiv v₁)
    (x : ExactPeriodSolutions v₁ p weight Λhat) (t : Fin d) :
    ((x.map (g'.comp g) hgg').val t : E₃) = (((x.map g hg).map g' hg').val t : E₃) :=
  (rfl)

end ExactSolutionsDef

section ExactSolutionsHom

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
  {p r : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {hp0 : (p : E) ≠ 0} {hp1 : v (p : E) < 1} {hr : r + 1 < p} {f : WittVector p k →+* v.integer}
  {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
  {hpM : ∀ x : M, p • x = 0} {b : FilteredBasis M hpM r}
  {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}

/-- Reduction of an exact period solution to a `HomTuple` over `A(E)`. -/
noncomputable def ExactPeriodSolutions.toHomTuple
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

@[simp]
theorem ExactPeriodSolutions.toHomTuple_val
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat)
    (x : ExactPeriodSolutions v p b.weight Λhat) (t : Fin b.dim) :
    (x.toHomTuple hlift).val t = Ideal.Quotient.mk (v.periodIdeal p r) (x.val t) :=
  (rfl)

/-- Reduction of an exact period solution modulo `v.periodIdeal p r` defines a morphism
`M ⟶ A(E)`. -/
noncomputable def ExactPeriodSolutions.toHom
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat)
    (x : ExactPeriodSolutions v p b.weight Λhat) :
    M ⟶ v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f :=
  (homEquivTuple v hp0 hp1 hr f b).symm (x.toHomTuple hlift)

@[simp]
theorem ExactPeriodSolutions.toHom_basis
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat)
    (x : ExactPeriodSolutions v p b.weight Λhat) (t : Fin b.dim) :
    Valuation.periodTruncationModuleEquiv hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f
        ((x.toHom hlift).hom (b.basis t)) =
      Ideal.Quotient.mk (v.periodIdeal p r) (x.val t) :=
  homEquivTuple_symm_apply_basis v hp0 hp1 hr f b (x.toHomTuple hlift) t

end ExactSolutionsHom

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
    (x.map g hg).toHom (hlift.map hp0' hp1' f' g hg hf) =
      x.toHom hlift ≫
        Valuation.PeriodTruncation.mapHom hp0 hp1 hr (WittVector.isFrobeniusLift_frobenius p k)
          f f' hp0' hp1' g hg hf := by
  refine b.hom_ext (Valuation.nsmul_periodTruncationModule_eq_zero hp0' hp1' hr
    (WittVector.isFrobeniusLift_frobenius p k) f') fun t => ?_
  apply (Valuation.periodTruncationModuleEquiv hp0' hp1' hr
    (WittVector.isFrobeniusLift_frobenius p k) f').injective
  simp only [FilteredFrobeniusModule.Hom.coe_hom_apply, FilteredFrobeniusModule.hom_comp,
    LinearMap.comp_apply, Valuation.PeriodTruncation.mapHom_hom, AddEquiv.apply_symm_apply,
    ExactPeriodSolutions.toHom_basis, Valuation.PeriodTruncation.map_mk]
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext rfl)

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
  -- Suppose `δ = x - x' ≠ 0`, and pick `t₀` maximizing `v (δ t)`.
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
  -- Invert `Λhatᵀ` over `v.integer` to find an index `t₁` with `v (δ t₀) ≤ v (u t₁)`, where
  -- `u = Λhatᵀ *ᵥ δ`.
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
  -- Compare valuations in `(-p) ^ (weight t₁) * u t₁ = (x'.val t₁ + δ t₁) ^ p - x'.val t₁ ^ p`.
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
    Function.Injective
      (fun x : ExactPeriodSolutions v p b.weight Λhat => x.toHom hlift) := by
  intro x x' h
  have hΛ : IsUnit Λhat.det :=
    isUnit_det_of_isPermittedLift (b.isUnit_det_frobMatrix hgen) hlift
  refine ExactPeriodSolutions.ext_of_mk_eq hp0 hp1 hr b.weight_le hΛ fun t => ?_
  have ht := congrArg (fun g : M ⟶ _ =>
    Valuation.periodTruncationModuleEquiv hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f (g.hom (b.basis t))) h
  rwa [ExactPeriodSolutions.toHom_basis, ExactPeriodSolutions.toHom_basis] at ht

end Uniqueness

end TauCeti.FilteredFrobeniusModule
