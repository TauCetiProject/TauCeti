/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FilteredFrobeniusModule.FilteredBasis
public import TauCeti.Algebra.Category.FilteredFrobeniusModule.PeriodTruncation.WittVector
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Valuation.ValuationRing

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

* `TauCeti.FilteredFrobeniusModule.HomTuple` and `homEquivTuple`: explicit identification of
  `M ⟶ A(E)` with filtered tuples solving `φ^{i_t}(y_t) = ∑ s, λ_{st} * y_s` in `A(E)`.
* `Valuation.IsPermittedLift`: lifting condition `Λhat ≡ Λ (mod 𝔟)`.
* `TauCeti.FilteredFrobeniusModule.ExactPeriodSolutions`: the type `Ĵ(M, Λhat, E)` of exact
  polynomial solutions in `v.integer`, with `ExactPeriodSolutions.toHom` and functoriality
  `ExactPeriodSolutions.map`.

## Main results

* `Valuation.isUnit_det_of_isPermittedLift`: any permitted lift of an invertible matrix over `k`
  has unit determinant in `v.integer`.
* `TauCeti.FilteredFrobeniusModule.ExactPeriodSolutions.toHom_map`: compatibility of
  `ExactPeriodSolutions.map` and `Valuation.PeriodTruncation.mapHom` under `toHom`.
* `TauCeti.FilteredFrobeniusModule.ExactPeriodSolutions.ext_of_periodTruncation_mk_eq` and
  `ExactPeriodSolutions.toHom_injective`: uniqueness of exact period solutions with given
  reduction modulo `v.periodIdeal p r`.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), §§3.3–3.4, pp. 8–10.
-/

public section

open CategoryTheory

namespace TauCeti.FilteredFrobeniusModule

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
    ∑ s, v.residueToPeriodTruncation hp0 hp1 hr f (b.frobMatrix s t) * val s

variable {v hp0 hp1 hr f}
  {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
  {hpM : ∀ x : M, p • x = 0} {b : FilteredBasis M hpM r}

/-- The `W(k)`-linear map `M →ₗ[W(k)] A(E)` sending each basis vector `b.basis t` to `y t`. -/
private noncomputable def homOfTupleLinearMap (y : Fin b.dim → v.PeriodTruncation p r) :
    M →ₗ[WittVector p k]
      v.periodTruncationModule p r hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f :=
  letI := TauCeti.WittVector.residueModule k hpM
  letI := TauCeti.WittVector.residueModule k
    (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
  letI : Algebra (WittVector p k) k :=
    TauCeti.WittVector.constantCoeffAlgebra p k
  letI : IsScalarTower (WittVector p k) k M :=
    TauCeti.WittVector.isScalarTower_residueModule k hpM
  letI : IsScalarTower (WittVector p k) k
      (v.periodTruncationModule p r hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f) :=
    TauCeti.WittVector.isScalarTower_residueModule k _
  let e := Valuation.periodTruncationModuleEquiv hp0 hp1 hr
    (WittVector.isFrobeniusLift_frobenius p k) f
  (b.basis.constr k (fun t => e.symm (y t))).restrictScalars (WittVector p k)

private theorem homOfTupleLinearMap_basis (y : Fin b.dim → v.PeriodTruncation p r)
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
  let _ : Algebra (WittVector p k) k := TauCeti.WittVector.constantCoeffAlgebra p k
  let _ : IsScalarTower (WittVector p k) k M :=
    TauCeti.WittVector.isScalarTower_residueModule k hpM
  let _ : IsScalarTower (WittVector p k) k
      (v.periodTruncationModule p r hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f) :=
    TauCeti.WittVector.isScalarTower_residueModule k _
  let e := Valuation.periodTruncationModuleEquiv hp0 hp1 hr
    (WittVector.isFrobeniusLift_frobenius p k) f
  rw [homOfTupleLinearMap, LinearMap.restrictScalars_apply, b.basis.constr_basis]
  exact e.apply_symm_apply (y t)

private theorem homOfTupleLinearMap_apply (y : Fin b.dim → v.PeriodTruncation p r) (x : M) :
    Valuation.periodTruncationModuleEquiv hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f
        (homOfTupleLinearMap (hp0 := hp0) (hp1 := hp1) (hr := hr) (f := f) (b := b) y x) =
      ∑ t, v.residueToPeriodTruncation hp0 hp1 hr f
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
    Valuation.periodTruncationModule_residue_smul, homOfTupleLinearMap_basis]

private theorem homOfTuple_map_fil (tuple : HomTuple v hp0 hp1 hr f b) (i : ℤ) :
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

private theorem homOfTuple_phi_neg (tuple : HomTuple v hp0 hp1 hr f b) {i : ℤ} (hi : i < 0)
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
both sides expand along the weight-`n` basis coordinates via `FilteredBasis.map_phi_nat_eq_sum`. -/
private theorem homOfTuple_phi_nat (tuple : HomTuple v hp0 hp1 hr f b) (n : ℕ)
    (x : M) (hx : x ∈ M.fil (n : ℤ)) :
    homOfTupleLinearMap tuple.val (M.phi (n : ℤ) ⟨x, hx⟩) =
      (v.periodTruncationModule p r hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f).phi (n : ℤ)
        ⟨homOfTupleLinearMap tuple.val x, homOfTuple_map_fil tuple n hx⟩ := by
  let _ := TauCeti.WittVector.residueModule k hpM
  let hpA := Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
    (WittVector.isFrobeniusLift_frobenius p k) f
  let _ := TauCeti.WittVector.residueModule k hpA
  let e := Valuation.periodTruncationModuleEquiv hp0 hp1 hr
    (WittVector.isFrobeniusLift_frobenius p k) f
  let g := homOfTupleLinearMap (hp0 := hp0) (hp1 := hp1) (hr := hr) (f := f) (b := b) tuple.val
  apply e.injective
  rw [b.phi_nat_eq_sum n hx,
    b.map_phi_nat_eq_sum hpA g (fun i _ hy => homOfTuple_map_fil tuple i hy) n hx,
    map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rw [TauCeti.WittVector.linearMap_residue_smul k hpM hpA g,
      Valuation.periodTruncationModule_residue_smul,
      Valuation.periodTruncationModule_residue_smul,
      b.phi_basis_eq t, map_sum, map_sum,
      Valuation.periodTruncationModule_phi_natCast]
    have hsub :
        (⟨e (g (b.basis t)),
            (Valuation.mem_periodTruncationModule_fil_natCast hp0 hp1 hr
              (WittVector.isFrobeniusLift_frobenius p k) f (b.weight t) _).1
              (homOfTuple_map_fil tuple (b.weight t) (b.basis_mem_fil t))⟩ :
          v.periodFiltration p r (b.weight t)) =
        ⟨tuple.val t, tuple.mem_fil t⟩ :=
      Subtype.ext (homOfTupleLinearMap_basis tuple.val t)
    rw [hsub, tuple.phi_eq t]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [TauCeti.WittVector.linearMap_residue_smul k hpM hpA g,
      Valuation.periodTruncationModule_residue_smul, homOfTupleLinearMap_basis]
  · simp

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
private noncomputable def tupleOfHom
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
      Valuation.periodTruncationModule_residue_smul]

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
    refine b.hom_ext fun t => ?_
    apply (Valuation.periodTruncationModuleEquiv hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f).injective
    exact HomTuple.toHom_basis (tupleOfHom g) t
  right_inv tuple := HomTuple.ext (funext fun t => HomTuple.toHom_basis tuple t)

-- `homEquivTuple` is unexposed under the module system, so callers need this projection lemma.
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

end HomTupleSection

end TauCeti.FilteredFrobeniusModule

/-! ### Permitted lifts under `Valuation` -/

namespace Valuation

section TeichmullerLift

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
  {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] (f : WittVector p k →+* v.integer)

/-- The canonical permitted lift obtained via Teichmüller lifts in `W(k)`. -/
def teichmullerLiftMatrix {ι κ : Type*} (Λ : Matrix ι κ k) : Matrix ι κ v.integer :=
  fun s t => f (WittVector.teichmuller p (Λ s t))

@[simp]
theorem teichmullerLiftMatrix_apply {ι κ : Type*} (Λ : Matrix ι κ k) (s : ι) (t : κ) :
    v.teichmullerLiftMatrix f Λ s t = f (WittVector.teichmuller p (Λ s t)) :=
  (rfl)

end TeichmullerLift

section PermittedLift

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
  {p r : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p) (f : WittVector p k →+* v.integer)

/-- A matrix `Λhat` over `v.integer` is a *permitted lift* of `Λ` over `k` when every entry
reduces modulo `v.periodIdeal p r` to the image of `Λ s t` under `v.residueToPeriodTruncation`. -/
def IsPermittedLift {ι κ : Type*} (Λ : Matrix ι κ k) (Λhat : Matrix ι κ v.integer) : Prop :=
  ∀ s t, Ideal.Quotient.mk (v.periodIdeal p r) (Λhat s t) =
    v.residueToPeriodTruncation hp0 hp1 hr f (Λ s t)

-- `IsPermittedLift` is unexposed under the module system, so callers need this projection lemma.
theorem isPermittedLift_iff {ι κ : Type*} {Λ : Matrix ι κ k} {Λhat : Matrix ι κ v.integer} :
    v.IsPermittedLift hp0 hp1 hr f Λ Λhat ↔
      ∀ s t, Ideal.Quotient.mk (v.periodIdeal p r) (Λhat s t) =
        v.residueToPeriodTruncation hp0 hp1 hr f (Λ s t) := by
  exact Iff.rfl

theorem isPermittedLift_iff_val {ι κ : Type*} {Λ : Matrix ι κ k} {Λhat : Matrix ι κ v.integer} :
    v.IsPermittedLift hp0 hp1 hr f Λ Λhat ↔
      ∀ s t, v ((Λhat s t : E) - f (WittVector.teichmuller p (Λ s t))) ^ (p - 1) <
        v (p : E) ^ r := by
  simp only [IsPermittedLift, residueToPeriodTruncation_eq_mk_teichmuller,
    v.periodTruncation_mk_eq_mk_iff hp0]

theorem isPermittedLift_teichmullerLiftMatrix {ι κ : Type*} (Λ : Matrix ι κ k) :
    v.IsPermittedLift hp0 hp1 hr f Λ (v.teichmullerLiftMatrix f Λ) := by
  intro s t
  simp [residueToPeriodTruncation_eq_mk_teichmuller]

variable {v hp0 hp1 hr f}

/-- Permitted lifts push forward along valuation-compatible field maps intertwining the
structural maps from `W(k)`. -/
theorem IsPermittedLift.map {E' Γ₀' : Type*} [Field E'] [LinearOrderedCommGroupWithZero Γ₀']
    {v' : Valuation E' Γ₀'} (f' : WittVector p k →+* v'.integer) (g : E →+* E')
    (hg : (v'.comap g).IsEquiv v)
    (hf : ∀ w : WittVector p k, (f' w : E') = g (f w)) {ι κ : Type*}
    {Λ : Matrix ι κ k} {Λhat : Matrix ι κ v.integer}
    (hlift : v.IsPermittedLift hp0 hp1 hr f Λ Λhat) :
    v'.IsPermittedLift
      (fun h => hp0 (g.injective ((map_natCast g p).trans (h.trans g.map_zero.symm))))
      (map_natCast g p ▸ hg.lt_one_iff_lt_one.2 hp1) hr f' Λ
      (Λhat.map (PeriodTruncation.integerMap g hg)) := by
  intro s t
  have h := congrArg (PeriodTruncation.map p r g hg) (hlift s t)
  rw [PeriodTruncation.map_mk, map_residueToPeriodTruncation v hp0 hp1 hr f f' g hg hf] at h
  rw [Matrix.map_apply]
  exact h

/-- Every permitted lift of an invertible `k`-matrix has unit determinant in `v.integer`. -/
theorem isUnit_det_of_isPermittedLift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : Matrix ι ι k} {Λhat : Matrix ι ι v.integer} (hΛ : IsUnit Λ.det)
    (hlift : v.IsPermittedLift hp0 hp1 hr f Λ Λhat) : IsUnit Λhat.det := by
  let φ := Ideal.Quotient.mk (v.periodIdeal p r)
  let ψ := v.residueToPeriodTruncation hp0 hp1 hr f
  have : Nontrivial (v.PeriodTruncation p r) := Ideal.Quotient.nontrivial_iff.2 v.periodIdeal_ne_top
  have : IsLocalHom φ := IsLocalHom.of_surjective φ Ideal.Quotient.mk_surjective
  have hmat : φ.mapMatrix Λhat = ψ.mapMatrix Λ := Matrix.ext fun s t => hlift s t
  refine IsUnit.of_map φ _ ?_
  rw [RingHom.map_det φ Λhat, hmat, ← RingHom.map_det ψ Λ]
  exact hΛ.map ψ

end PermittedLift

end Valuation

/-! ### Exact period solutions -/

namespace TauCeti.FilteredFrobeniusModule

section ExactSolutionsDef

/-- Fontaine's exact period solutions `Ĵ(M, Λhat, E)` in `v.integer`: tuples
`val : ι → v.integer` solving `val t ^ p = (-p) ^ (weight t) * ∑ s, Λhat s t * val s`. -/
@[ext]
structure ExactPeriodSolutions {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation E Γ₀) (p : ℕ) {ι : Type*} [Fintype ι] (weight : ι → ℕ)
    (Λhat : Matrix ι ι v.integer) where
  /-- The integral solution coordinates `x_t ∈ v.integer`. -/
  val : ι → v.integer
  /-- Each coordinate solves `x_t ^ p = (-p) ^ (weight t) * ∑ s, Λhat_{st} x_s`. -/
  eq : ∀ t, val t ^ p = (-(p : v.integer)) ^ weight t * ∑ s, Λhat s t * val s

/-- Any exact period solution automatically satisfies
`x_t ∈ v.periodFiltrationIdeal p (weight t)`. -/
theorem ExactPeriodSolutions.mem_periodFiltrationIdeal {E Γ₀ : Type*} [Field E]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀} {p : ℕ} {ι : Type*} [Fintype ι]
    {weight : ι → ℕ} {Λhat : Matrix ι ι v.integer}
    (x : ExactPeriodSolutions v p weight Λhat) (t : ι) :
    x.val t ∈ v.periodFiltrationIdeal p (weight t) := by
  refine v.subset_periodFiltrationIdeal ?_
  have hval := congrArg (fun z : v.integer => v (z : E)) (x.eq t)
  push_cast at hval
  simp only [map_pow, map_mul, Valuation.map_neg] at hval
  rw [hval]
  have hsum : v (∑ s, (Λhat s t : E) * (x.val s : E)) ≤ 1 := by
    simpa using (v.mem_integer_iff _).1 (∑ s : ι, Λhat s t * x.val s).property
  exact mul_le_of_le_one_right zero_le hsum

/-- Pushforward of an exact period solution along a ring homomorphism
`g : v₁.integer →+* v₂.integer`. -/
def ExactPeriodSolutions.map {E₁ Γ₁ E₂ Γ₂ : Type*} [Field E₁] [Field E₂]
    [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    {v₁ : Valuation E₁ Γ₁} {v₂ : Valuation E₂ Γ₂} {p : ℕ} {ι : Type*} [Fintype ι]
    {weight : ι → ℕ} {Λhat : Matrix ι ι v₁.integer} (g : v₁.integer →+* v₂.integer)
    (x : ExactPeriodSolutions v₁ p weight Λhat) :
    ExactPeriodSolutions v₂ p weight (Λhat.map g) where
  val t := g (x.val t)
  eq t := by
    have hg_eq := congrArg g (x.eq t)
    simpa only [map_pow, map_mul, map_neg, map_natCast, map_sum, Matrix.map_apply] using hg_eq

@[simp]
theorem ExactPeriodSolutions.map_val {E₁ Γ₁ E₂ Γ₂ : Type*} [Field E₁] [Field E₂]
    [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    {v₁ : Valuation E₁ Γ₁} {v₂ : Valuation E₂ Γ₂} {p : ℕ} {ι : Type*} [Fintype ι]
    {weight : ι → ℕ} {Λhat : Matrix ι ι v₁.integer} (g : v₁.integer →+* v₂.integer)
    (x : ExactPeriodSolutions v₁ p weight Λhat) (t : ι) :
    (x.map g).val t = g (x.val t) :=
  (rfl)

@[simp]
theorem ExactPeriodSolutions.map_id {E₁ Γ₁ : Type*} [Field E₁]
    [LinearOrderedCommGroupWithZero Γ₁] {v₁ : Valuation E₁ Γ₁} {p : ℕ} {ι : Type*} [Fintype ι]
    {weight : ι → ℕ} {Λhat : Matrix ι ι v₁.integer}
    (x : ExactPeriodSolutions v₁ p weight Λhat) :
    x.map (RingHom.id v₁.integer) = x := by
  ext t
  rfl

theorem ExactPeriodSolutions.map_comp {E₁ Γ₁ E₂ Γ₂ E₃ Γ₃ : Type*} [Field E₁] [Field E₂]
    [Field E₃] [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    [LinearOrderedCommGroupWithZero Γ₃] {v₁ : Valuation E₁ Γ₁} {v₂ : Valuation E₂ Γ₂}
    {v₃ : Valuation E₃ Γ₃} {p : ℕ} {ι : Type*} [Fintype ι] {weight : ι → ℕ}
    {Λhat : Matrix ι ι v₁.integer} (g : v₁.integer →+* v₂.integer)
    (g' : v₂.integer →+* v₃.integer) (x : ExactPeriodSolutions v₁ p weight Λhat) :
    x.map (g'.comp g) = (x.map g).map g' := by
  ext t
  rfl

theorem ExactPeriodSolutions.map_id_val {E₁ Γ₁ : Type*} [Field E₁]
    [LinearOrderedCommGroupWithZero Γ₁] {v₁ : Valuation E₁ Γ₁} {p : ℕ} {ι : Type*} [Fintype ι]
    {weight : ι → ℕ} {Λhat : Matrix ι ι v₁.integer}
    (x : ExactPeriodSolutions v₁ p weight Λhat) (t : ι) :
    (x.map (RingHom.id v₁.integer)).val t = x.val t :=
  (rfl)

theorem ExactPeriodSolutions.map_comp_val {E₁ Γ₁ E₂ Γ₂ E₃ Γ₃ : Type*} [Field E₁] [Field E₂]
    [Field E₃] [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    [LinearOrderedCommGroupWithZero Γ₃] {v₁ : Valuation E₁ Γ₁} {v₂ : Valuation E₂ Γ₂}
    {v₃ : Valuation E₃ Γ₃} {p : ℕ} {ι : Type*} [Fintype ι] {weight : ι → ℕ}
    {Λhat : Matrix ι ι v₁.integer} (g : v₁.integer →+* v₂.integer)
    (g' : v₂.integer →+* v₃.integer) (x : ExactPeriodSolutions v₁ p weight Λhat) (t : ι) :
    (x.map (g'.comp g)).val t = ((x.map g).map g').val t :=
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
    (hlift : v.IsPermittedLift hp0 hp1 hr f b.frobMatrix Λhat)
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
    (hlift : v.IsPermittedLift hp0 hp1 hr f b.frobMatrix Λhat)
    (x : ExactPeriodSolutions v p b.weight Λhat) (t : Fin b.dim) :
    (x.toHomTuple hlift).val t = Ideal.Quotient.mk (v.periodIdeal p r) (x.val t) :=
  (rfl)

/-- Reduction of an exact period solution modulo `v.periodIdeal p r` defines a morphism
`M ⟶ A(E)`. -/
noncomputable def ExactPeriodSolutions.toHom
    (hlift : v.IsPermittedLift hp0 hp1 hr f b.frobMatrix Λhat)
    (x : ExactPeriodSolutions v p b.weight Λhat) :
    M ⟶ v.periodTruncationModule p r hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f :=
  (homEquivTuple v hp0 hp1 hr f b).symm (x.toHomTuple hlift)

@[simp]
theorem ExactPeriodSolutions.toHom_basis
    (hlift : v.IsPermittedLift hp0 hp1 hr f b.frobMatrix Λhat)
    (x : ExactPeriodSolutions v p b.weight Λhat) (t : Fin b.dim) :
    Valuation.periodTruncationModuleEquiv hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f
        ((x.toHom hlift).hom (b.basis t)) =
      Ideal.Quotient.mk (v.periodIdeal p r) (x.val t) := by
  rw [ExactPeriodSolutions.toHom, homEquivTuple_symm_apply, HomTuple.toHom_basis,
    ExactPeriodSolutions.toHomTuple_val]

end ExactSolutionsHom

section MapHomCompat

universe uE

variable {E E' : Type uE} {Γ₀ Γ₀' : Type*} [Field E] [Field E']
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₀']
  {v : Valuation E Γ₀} {v' : Valuation E' Γ₀'} {p r : ℕ} [Fact p.Prime]
  {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
  (hr : r + 1 < p) (f : WittVector p k →+* v.integer) (f' : WittVector p k →+* v'.integer)

/-- Reducing a mapped exact period solution `(x.map (integerMap g hg)).toHom` agrees with
postcomposing `x.toHom` with `Valuation.PeriodTruncation.mapHom`. -/
theorem ExactPeriodSolutions.toHom_map (g : E →+* E') (hg : (v'.comap g).IsEquiv v)
    (hf : ∀ w : WittVector p k, (f' w : E') = g (f w))
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} {b : FilteredBasis M hpM r}
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : v.IsPermittedLift hp0 hp1 hr f b.frobMatrix Λhat)
    (x : ExactPeriodSolutions v p b.weight Λhat) :
    (x.map (Valuation.PeriodTruncation.integerMap g hg)).toHom (hlift.map f' g hg hf) =
      x.toHom hlift ≫
        Valuation.PeriodTruncation.mapHom hp0 hp1 hr (WittVector.isFrobeniusLift_frobenius p k)
          f f' g hg hf := by
  refine b.hom_ext fun t => ?_
  apply (Valuation.periodTruncationModuleEquiv _ _ hr
    (WittVector.isFrobeniusLift_frobenius p k) f').injective
  simp only [FilteredFrobeniusModule.Hom.coe_hom_apply, FilteredFrobeniusModule.hom_comp,
    LinearMap.comp_apply, Valuation.PeriodTruncation.mapHom_hom, AddEquiv.apply_symm_apply,
    ExactPeriodSolutions.toHom_basis, ExactPeriodSolutions.map_val,
    Valuation.PeriodTruncation.map_mk]

end MapHomCompat

/-! ### Uniqueness of Hensel lifts (`toHom_injective`) -/

section Uniqueness

/-- Over any valued field `(E, v)` with `0 < v p < 1` and `r + 1 < p`, two exact period solutions
sharing the same reduction modulo `v.periodIdeal p r` are equal, provided `IsUnit Λhat.det` and all
weights are `≤ r`. -/
theorem ExactPeriodSolutions.ext_of_periodTruncation_mk_eq {E Γ₀ : Type*} [Field E]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀} {p r : ℕ} [hp : Fact p.Prime]
    (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {weight : ι → ℕ} (hw : ∀ t, weight t ≤ r)
    {Λhat : Matrix ι ι v.integer} (hΛ : IsUnit Λhat.det)
    {x x' : ExactPeriodSolutions v p weight Λhat}
    (heq : ∀ t, Ideal.Quotient.mk (v.periodIdeal p r) (x.val t) =
      Ideal.Quotient.mk (v.periodIdeal p r) (x'.val t)) : x = x' := by
  by_contra hne
  -- Suppose `δ = x - x' ≠ 0`, and pick `t₀` maximizing `v (δ t)`.
  let δ : ι → v.integer := fun t => x.val t - x'.val t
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
  let u : ι → v.integer := fun t => ∑ s, Λhat s t * δ s
  have hΛT : IsUnit Λhat.transpose.det := Matrix.isUnit_det_transpose Λhat hΛ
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
  have hlt := Valuation.valuation_pow_sub_pow_lt v hp0 hp1 hr (hw t₁) hMpos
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
    (hlift : v.IsPermittedLift hp0 hp1 hr f b.frobMatrix Λhat) :
    Function.Injective
      (fun x : ExactPeriodSolutions v p b.weight Λhat => x.toHom hlift) := by
  intro x x' h
  have hΛ : IsUnit Λhat.det :=
    Valuation.isUnit_det_of_isPermittedLift (b.isUnit_det_frobMatrix hgen) hlift
  refine ExactPeriodSolutions.ext_of_periodTruncation_mk_eq hp0 hp1 hr b.weight_le hΛ fun t => ?_
  have ht := congrArg (fun g : M ⟶ _ =>
    Valuation.periodTruncationModuleEquiv hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f (g.hom (b.basis t))) h
  rwa [ExactPeriodSolutions.toHom_basis, ExactPeriodSolutions.toHom_basis] at ht

end Uniqueness

end TauCeti.FilteredFrobeniusModule
