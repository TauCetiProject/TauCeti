/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CentralSimple.Degree
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.BaseChange
import Mathlib.Algebra.Field.Shrink
import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.Algebra.CentralSimple.Subfield
import TauCeti.Algebra.CrossedProduct.Splitting.Cyclic
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Index
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Splitting
import TauCeti.NumberTheory.ClassFieldTheory.Global.CyclicLocalDegree

/-!
# Central simple algebras of prime degree over a number field are cyclic

Let `K` be a number field and `D` a central simple algebra over `K` of prime degree `p`, for example
a central division algebra of dimension `p ^ 2`. This file proves that `D` is a cyclic algebra
`(L/K, g, a)`: there are a cyclic extension `L/K` of degree `p` and an embedding `f : L → D`, and
for each generator `g` of `Gal(L/K)` there is a unit `u` of `D` with

`u f(x) u⁻¹ = f(g x)` for `x ∈ L`, and `u ^ p = a ∈ Kˣ`,

such that `1, u, …, u ^ (p - 1)` is a basis of `D` as a left vector space over `L`.

The class of `D` in the Brauer group is killed by `p`. Take a cyclic extension `L/K` of degree `p`
with local degree `p` at every place above the ramification set of `D`, and totally complex if
`p = 2` (`TauCeti.ClassFieldTheory.exists_isCyclic_forall_finrank_adicCompletion_eq`). All local
invariants of `D` vanish over `L`, so `L` splits `D` by the Hasse principle. An algebra that is
split by a cyclic extension of its degree is a cyclic algebra
(`TauCeti.Algebra.IsSplittingField.exists_cyclic_generator_of_algHom`).

The proof treats prime degree. Composite degree requires cyclic extensions with full local degrees.

## Main results

* `TauCeti.ClassFieldTheory.exists_isCyclic_finrank_eq_and_brBaseChange_eq_zero`: a Brauer class of
  a number field killed by a prime `p` is split by a cyclic extension of degree `p`.
* `TauCeti.ClassFieldTheory.exists_isCyclic_algHom_forall_exists_generator`: a central simple
  algebra of prime degree over a number field is a cyclic algebra.

## References

* J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter VIII, §2.
* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §2.5.
-/

public section

open Module NumberField

universe u v

namespace TauCeti.ClassFieldTheory

/-- **A Brauer class of a number field killed by a prime `p` is split by a cyclic extension of
degree `p`.** For an arbitrary `n ≥ 1` in place of `p`,
`exists_finrank_eq_and_brBaseChange_eq_zero` gives an extension that need not be Galois. -/
theorem exists_isCyclic_finrank_eq_and_brBaseChange_eq_zero (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (x : Br K) (hx : p • x = 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      IsGalois K L ∧ IsCyclic Gal(L/K) ∧ finrank K L = p ∧ brBaseChange K L x = 0 := by
  obtain ⟨L, _, _, _, hgal, hcyc, hL, hloc, hcomplex⟩ :=
    exists_isCyclic_forall_finrank_adicCompletion_eq K (brauerSupport K x) hp
  exact ⟨L, inferInstance, inferInstance, inferInstance, hgal, hcyc, hL,
    brBaseChange_eq_zero_of_dvd_finrank_adicCompletion_of_even_imp_isTotallyComplex K L hx
      (fun w hv ↦ (hloc _ hv w).symm.dvd) hcomplex⟩

/-- The splitting field of prime degree, for a number field and an algebra in `Type`, where the
local invariants are defined. The algebra is finite-dimensional, central and simple. The field
is cyclic because it is Galois of prime degree. -/
private theorem exists_isGalois_isSplittingField_of_type (K : Type) [Field K] [NumberField K]
    (D : Type) [Ring D] [Algebra K D] [Algebra.IsCentral K D] [IsSimpleRing D]
    (hp : (Algebra.deg K D).Prime) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      IsGalois K L ∧ finrank K L = Algebra.deg K D ∧ Algebra.IsSplittingField K D L := by
  have : FiniteDimensional K D := finite_of_finrank_pos (Algebra.deg_sq K D ▸ pow_pos hp.pos 2)
  obtain ⟨L, _, _, _, hgal, -, hL, h⟩ := exists_isCyclic_finrank_eq_and_brBaseChange_eq_zero K hp
    (brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K D))))
    (addOrderOf_dvd_iff_nsmul_eq_zero.1 <|
      (CSA.addOrderOf_brauerGroupEquivBr_mk_eq_index (CSA.of K D)).dvd.trans
        (Algebra.index_dvd_deg K D))
  exact ⟨L, inferInstance, inferInstance, inferInstance, hgal, hL,
    (brBaseChange_brauerGroupEquivBr_mk_eq_zero_iff (CSA.of K D)).1 h⟩

/-- Along a surjective base map, restriction sends a generator to a generator. -/
private theorem forall_mem_zpowers_restrictScalars {K₀ K L : Type*} [Field K₀] [Field K]
    [Field L] [Algebra K₀ K] [Algebra K₀ L] [Algebra K L] [IsScalarTower K₀ K L]
    (hsurj : Function.Surjective (algebraMap K₀ K)) {g : Gal(L/K)}
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g) (σ : Gal(L/K₀)) :
    σ ∈ Subgroup.zpowers (g.restrictScalars K₀) := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (σ.extendScalarsOfSurjective hsurj))
  refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
  rw [← AlgEquiv.restrictScalarsHom_apply, ← map_zpow, hn,
    AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_extendScalarsOfSurjective]

/-- A central simple algebra over a number field can be presented over copies in `Type`.
The given equivalences preserve degree and the resulting algebra is central and simple. -/
private theorem exists_isGalois_isSplittingField_of_equiv (K : Type u) [Field K] [NumberField K]
    (D : Type v) [Ring D] [Algebra K D] [Algebra.IsCentral K D] [IsSimpleRing D]
    (hp : (Algebra.deg K D).Prime) {K₀ D₀ : Type} [Field K₀] [Ring D₀]
    [Algebra K₀ K] [Algebra K D₀] [Algebra K₀ D₀] [IsScalarTower K₀ K D₀]
    (e : K₀ ≃+* K) (he : ∀ x, algebraMap K₀ K x = e x) (ψ : D₀ ≃ₐ[K] D) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K₀ L),
      IsGalois K₀ L ∧ finrank K₀ L = Algebra.deg K₀ D₀ ∧
      Algebra.deg K₀ D₀ = Algebra.deg K D ∧ Algebra.IsSplittingField K₀ D₀ L := by
  have : NumberField K₀ := .of_ringEquiv K _ e.symm
  have : Algebra.IsCentral K D₀ := .of_algEquiv' K ψ.symm
  have : Algebra.IsCentral K₀ D₀ := .of_surjective_algebraMap fun y ↦
    ⟨e.symm y, (he _).trans (e.apply_symm_apply y)⟩
  have : IsSimpleRing D₀ := .of_ringEquiv ψ.symm.toRingEquiv inferInstance
  have hfin : finrank K₀ D₀ = finrank K D :=
    _root_.Algebra.finrank_eq_of_equiv_equiv e ψ.toRingEquiv (RingHom.ext fun x ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply K₀ K D₀, he]
      exact (ψ.commutes (e x)).symm)
  have hdeg : Algebra.deg K₀ D₀ = Algebra.deg K D := Algebra.deg_eq_of_finrank_eq hfin
  obtain ⟨L, _, _, _, hgal, hL, hsplit⟩ :=
    exists_isGalois_isSplittingField_of_type K₀ D₀ (hdeg ▸ hp)
  exact ⟨L, inferInstance, inferInstance, inferInstance, hgal, hL, hdeg, hsplit⟩

/-- **A central simple algebra of prime degree over a number field is a cyclic algebra.** Let `D` be
central simple of prime degree `p` over the number field `K`. There are a cyclic extension `L/K` of
degree `p` and an embedding `f : L → D` such that for each generator `g` of `Gal(L/K)` there are
`a ∈ Kˣ` and a unit `u` of `D` with

* `u f(x) u⁻¹ = f(g x)` for every `x ∈ L`, and `u ^ p = a`;
* every element of `D` is `∑ i < p, f(cᵢ) u ^ i` for a unique family `c` in `L`, that is,
  `1, u, …, u ^ (p - 1)` is a basis of `D` over `L`.

If `D` is a division algebra, then the image of `f` is a maximal subfield, see
`TauCeti.Algebra.bijective_of_finrank_eq_deg`. -/
theorem exists_isCyclic_algHom_forall_exists_generator (K : Type u) [Field K] [NumberField K]
    (D : Type v) [Ring D] [Algebra K D] [Algebra.IsCentral K D] [IsSimpleRing D]
    (hp : (Algebra.deg K D).Prime) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (f : L →ₐ[K] D),
      IsGalois K L ∧ IsCyclic Gal(L/K) ∧ finrank K L = Algebra.deg K D ∧
      ∀ g : Gal(L/K), (∀ σ, σ ∈ Subgroup.zpowers g) → ∃ (a : Kˣ) (u : Dˣ),
        (∀ x, (u : D) * f x * (↑u⁻¹ : D) = f (g x)) ∧
        (u : D) ^ finrank K L = algebraMap K D a ∧
        ∀ y, ∃! c : Fin (finrank K L) → L, ∑ i, f (c i) * (u : D) ^ (i : ℕ) = y := by
  have : FiniteDimensional K D := finite_of_finrank_pos (Algebra.deg_sq K D ▸ pow_pos hp.pos 2)
  -- Replace `K` and `D` by isomorphic copies `K₀` and `D₀` in `Type`.
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  have : Small.{0} D := Module.Finite.small.{0} K D
  let K₀ := Shrink.{0} K
  let D₀ := Shrink.{0} D
  let e : K₀ ≃+* K := Shrink.ringEquiv K
  let ψ : D₀ ≃ₐ[K] D := Shrink.algEquiv K D
  let _ : Algebra K₀ K := e.toRingHom.toAlgebra
  let _ : Algebra K₀ D₀ := .compHom D₀ (algebraMap K₀ K)
  have : IsScalarTower K₀ K D₀ := .of_algebraMap_eq fun _ ↦ rfl
  have hsurj : Function.Surjective (algebraMap K₀ K) := e.surjective
  obtain ⟨L, _, _, _, _, hL, hdeg, hsplit⟩ :=
    exists_isGalois_isSplittingField_of_equiv K D hp e (fun _ ↦ rfl) ψ
  obtain ⟨f₀⟩ := hsplit.nonempty_algHom_of_finrank_eq_deg hL
  -- Return to `K` and `D`.
  let _ : Algebra K L := ((algebraMap K₀ L).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower K₀ K L :=
    .of_algebraMap_eq fun c ↦ congrArg (algebraMap K₀ L) (e.symm_apply_apply c).symm
  obtain ⟨f, hf⟩ : ∃ f : L →ₐ[K] D₀, ∀ x, f x = f₀ x :=
    ⟨f₀.extendScalarsOfSurjective hsurj, fun x ↦
      DFunLike.congr_fun (AlgHom.restrictScalars_extendScalarsOfSurjective hsurj f₀) x⟩
  have hKL : finrank K₀ L = finrank K L :=
    _root_.Algebra.finrank_eq_of_equiv_equiv e (.refl L) (RingHom.ext fun c ↦
      (IsScalarTower.algebraMap_apply K₀ K L c).symm)
  have hcard : finrank K L = Algebra.deg K D := hKL.symm.trans (hL.trans hdeg)
  have : IsGalois K L := .tower_top_of_isGalois K₀ K L
  have : Fact (Algebra.deg K D).Prime := ⟨hp⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance,
    ψ.toAlgHom.comp f, inferInstance,
    isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank K L).trans hcard), hcard, fun g hg ↦ ?_⟩
  have : IsSimpleRing D₀ := .of_ringEquiv ψ.symm.toRingEquiv inferInstance
  have : Algebra.IsCentral K D₀ := .of_algEquiv' K ψ.symm
  have : Algebra.IsCentral K₀ D₀ := .of_surjective_algebraMap hsurj
  have hg₀ := forall_mem_zpowers_restrictScalars hsurj hg
  obtain ⟨a, u, -, hconj, hpow, hbasis⟩ := hsplit.exists_cyclic_generator_of_algHom
    (by rw [hL, Algebra.deg_sq]) hg₀ f₀
  rw [hKL] at hpow hbasis
  refine ⟨Units.map (algebraMap K₀ K) a, Units.map (ψ : D₀ →* D) u, ?_⟩
  rw [IsScalarTower.algebraMap_apply K₀ K D₀] at hpow
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hf, Units.coe_map,
    AlgEquiv.restrictScalars_apply] using!
    ψ.map_cyclic_generator hconj hpow hbasis

end TauCeti.ClassFieldTheory
