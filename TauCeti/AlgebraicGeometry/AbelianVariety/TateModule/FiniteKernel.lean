/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Fiber
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.FiniteKernel
import TauCeti.AlgebraicGeometry.AbelianVariety.PoincareReducibility
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.BaseChange
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Isogeny
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Rank
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed

/-!
# Finite homomorphisms of abelian varieties and their Tate maps

Let `f : A ⟶ B` be a homomorphism of abelian varieties over a field `K` and `ℓ` a prime nonzero in
`K`. The Tate map `T_ℓ f : T_ℓ A → T_ℓ B` is injective exactly when `f` is finite, that is, when its
kernel is finite: if the kernel were infinite, it would contain a nonzero abelian variety over the
algebraic closure of `K`, whose nonzero Tate module would be killed by `T_ℓ f`. Since `T_ℓ A` is
torsion-free, it follows that `f` is finite as soon as it has finite kernel on points with values in
a separably closed field.

If moreover `dim B ≤ dim A`, for instance if `f` is an endomorphism, then `T_ℓ f` is injective
exactly when `f` is an isogeny. Without the assumption on dimensions, `f` is an isogeny exactly when
`T_ℓ f` is injective with torsion cokernel, for instance if `T_ℓ f` is bijective.

## Main results

* `AbelianVariety.isFinite_toSchemeHom_iff_tateMap_injective`: `f` is finite exactly when `T_ℓ f` is
  injective.
* `AbelianVariety.isFinite_toSchemeHom_iff_finite_ker_mapHom`: `f` is finite exactly when the kernel
  of `A(Ω) → B(Ω)` is finite, for a separably closed extension `Ω` of `K`.
* `AbelianVariety.isIsogeny_iff_tateMap_injective`: if `dim B ≤ dim A`, then `f` is an isogeny
  exactly when `T_ℓ f` is injective.
* `AbelianVariety.isIsogeny_iff_tateMap_injective_and_nsmul_mem_range`: `f` is an isogeny exactly
  when `T_ℓ f` is injective with torsion cokernel.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §§8 and 10.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {ℓ : ℕ} [Fact ℓ.Prime]

/-- The Tate map of a homomorphism `f` is conjugate to that of its base change to an algebraic
closure. -/
private theorem exists_tateMap_baseChange_comm (f : A ⟶ B) (hℓ : (ℓ : K) ≠ 0) :
    ∃ (e : A.tateModule ℓ ≃ₗ[ℤ_[ℓ]] (A.baseChange (AlgebraicClosure K)).tateModule ℓ)
      (e' : B.tateModule ℓ ≃ₗ[ℤ_[ℓ]] (B.baseChange (AlgebraicClosure K)).tateModule ℓ),
      ⇑(tateMap ℓ (Hom.baseChange f (AlgebraicClosure K))) = e' ∘ tateMap ℓ f ∘ e.symm := by
  let σ : SeparableClosure K →ₐ[K] SeparableClosure (AlgebraicClosure K) := IsSepClosed.lift
  refine ⟨A.tateModuleBaseChangeEquiv σ hℓ, B.tateModuleBaseChangeEquiv σ hℓ, ?_⟩
  rw [← Function.comp_assoc, LinearEquiv.eq_comp_symm]
  exact funext fun x ↦ (tateModuleBaseChangeEquiv_tateMap f σ hℓ x).symm

/-- A homomorphism with injective Tate map is finite. This is one direction of
`isFinite_toSchemeHom_iff_tateMap_injective`. -/
private theorem isFinite_toSchemeHom_of_tateMap_injective (f : A ⟶ B) (hℓ : (ℓ : K) ≠ 0)
    (h : Function.Injective (tateMap ℓ f)) : IsFinite (Hom.toSchemeHom f) := by
  -- replace `f` by its base change to an algebraic closure `Ω` of `K`
  let Ω := AlgebraicClosure K
  have hℓΩ : (ℓ : Ω) ≠ 0 := by simpa using (algebraMap K Ω).injective.ne hℓ
  obtain ⟨e, e', he⟩ := exists_tateMap_baseChange_comm f hℓ
  replace h : Function.Injective (tateMap ℓ (Hom.baseChange f Ω)) :=
    he ▸ e'.injective.comp (h.comp e.symm.injective)
  rw [← isFinite_toSchemeHom_baseChange_iff f Ω]
  generalize Hom.baseChange f Ω = f at h ⊢
  generalize A.baseChange Ω = A, B.baseChange Ω = B at f h ⊢
  let H := (IsMonHom.monoidHom (Hom.toOverHom f) (𝟙_ (Over (Spec (.of Ω))))).ker
  let i := A.pointSubgroupClosureIdentityComponentι H
  -- the rational points of the closure of the kernel are in the kernel, which is closed
  have hH (x : 𝟙_ (Over (Spec (.of Ω))) ⟶ A.toOver)
      (hx : Over.pointValue x ∈ closure (Over.pointValue '' (H : Set (𝟙_ _ ⟶ A.toOver)))) :
      x ∈ H := by
    have hsub : closure (Over.pointValue '' (H : Set (𝟙_ _ ⟶ A.toOver))) ⊆
        Hom.toSchemeHom f ⁻¹' {B.zeroPoint} := by
      refine closure_minimal ?_ (B.isClosed_singleton_zeroPoint.preimage
        (Hom.toSchemeHom f).continuous)
      rintro _ ⟨y, hy, rfl⟩
      have hy' : y ≫ Hom.toOverHom f = 1 := by simpa using MonoidHom.mem_ker.mp hy
      exact congr(Over.pointValue $hy').trans (Over.pointValue_one.trans B.zeroPoint_def.symm)
    exact TauCeti.RationalPoint.point_ext
      ((hsub hx).trans (B.zeroPoint_def.trans Over.pointValue_one.symm))
  -- so `f` is trivial on the identity component of this closure
  have hif : i ≫ f = 1 := by
    ext1
    refine Scheme.Hom.ext_of_rationalPoints
      (A.pointSubgroupClosureIdentityComponent H).toOver.hom fun p hp ↦ ?_
    let q : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A.pointSubgroupClosureIdentityComponent H).toOver :=
      Over.homMk p hp
    have hq : (q ≫ Hom.toOverHom i) ≫ Hom.toOverHom f = 1 :=
      comp_toOverHom_pointSubgroupClosureIdentityComponentι_mem hH q
    rw [← MonObj.comp_one q, ← Hom.toOverHom_one, Category.assoc, ← Hom.toOverHom_comp] at hq
    exact congr(($hq).left)
  have hi : i = 1 := injective_tateMap _ _ hℓΩ <| LinearMap.ext fun t ↦ h <| by
    simpa using congr(tateMap ℓ $hif t)
  refine isFinite_toSchemeHom_of_finite_ker f
    (A.finite_of_dim_pointSubgroupClosureIdentityComponent_eq_zero H ?_)
  have hfin : IsFinite (Hom.toSchemeHom i) := inferInstance
  rw [hi, Hom.toSchemeHom_one] at hfin
  exact (isFinite_toOver_hom_iff _).mp (.of_comp _ A.zeroSection)

/-- **A homomorphism is finite exactly when its Tate map is injective**, for a prime `ℓ` nonzero in
the ground field. -/
theorem isFinite_toSchemeHom_iff_tateMap_injective (f : A ⟶ B) (hℓ : (ℓ : K) ≠ 0) :
    IsFinite (Hom.toSchemeHom f) ↔ Function.Injective (tateMap ℓ f) := by
  refine ⟨fun h ↦ ?_, isFinite_toSchemeHom_of_tateMap_injective f hℓ⟩
  let Ω := AlgebraicClosure K
  obtain ⟨e, e', he⟩ := exists_tateMap_baseChange_comm f hℓ
  obtain ⟨r, n, hn, hr⟩ := exists_comp_eq_mulBy_of_isFinite _ <|
    (isFinite_toSchemeHom_baseChange_iff f Ω).mpr h
  have hf : Function.Injective (tateMap ℓ (Hom.baseChange f Ω)) := by
    refine .of_comp (f := tateMap ℓ r) ?_
    rw [← LinearMap.coe_comp, ← tateMap_comp, hr]
    exact (isIsogeny_mulBy _ hn).tateMap_injective ℓ
  rwa [he, e'.injective.of_comp_iff, Function.Injective.of_comp_iff' _ e.symm.bijective] at hf

/-- **A homomorphism of abelian varieties is finite exactly when its kernel has finitely many points
with values in a separably closed extension** `Ω` of the ground field. -/
theorem isFinite_toSchemeHom_iff_finite_ker_mapHom (f : A ⟶ B) (Ω : Type u) [Field Ω]
    [IsSepClosed Ω] [Algebra K Ω] :
    IsFinite (Hom.toSchemeHom f) ↔ Finite (Points.mapHom Ω f).ker := by
  refine ⟨fun _ ↦ Points.finite_ker_mapHom f Ω, fun h ↦ ?_⟩
  obtain ⟨ℓ, hℓp, hℓ⟩ := exists_prime_natCast_ne_zero K
  have : Fact ℓ.Prime := ⟨hℓp⟩
  refine (isFinite_toSchemeHom_iff_tateMap_injective (ℓ := ℓ) f hℓ).mpr ?_
  -- an element of the kernel of `T_ℓ f` is killed by the order `N` of the kernel on points
  let σ : SeparableClosure K →ₐ[K] Ω := IsSepClosed.lift
  have := A.free_tateModule hℓ
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  have hN : Nat.card (Points.mapHom Ω f).ker • x = 0 := by
    refine TateModule.ext fun n ↦ Subtype.ext (Points.map_injective σ ?_)
    have hk : Points.map σ (TateModule.proj n x : A.Points (SeparableClosure K)) ∈
        (Points.mapHom Ω f).ker := by
      rw [AddMonoidHom.mem_ker, ← Points.map_mapHom]
      have h2 := congr((TateModule.proj n $hx : B.Points (SeparableClosure K)))
      rw [tateMap_apply, TateModule.proj_map, TateModule.levelMap_apply] at h2
      simp [h2]
    simpa using congrArg Subtype.val
      (card_nsmul_eq_zero' (x := (⟨_, hk⟩ : (Points.mapHom Ω f).ker)))
  rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ]] at hN
  exact (smul_eq_zero.mp hN).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- **A homomorphism to an abelian variety of at most the same dimension is an isogeny exactly when
its Tate map is injective**, for a prime `ℓ` nonzero in the ground field. This applies in particular
to endomorphisms. -/
theorem isIsogeny_iff_tateMap_injective (f : A ⟶ B) (hdim : B.dim ≤ A.dim) (hℓ : (ℓ : K) ≠ 0) :
    IsIsogeny f ↔ Function.Injective (tateMap ℓ f) := by
  refine ⟨fun hf ↦ hf.tateMap_injective ℓ, fun h ↦ ?_⟩
  have := (isFinite_toSchemeHom_iff_tateMap_injective f hℓ).mpr h
  exact isIsogeny_of_isFinite f hdim

/-- **A homomorphism is an isogeny exactly when its Tate map is injective with torsion cokernel**,
for a prime `ℓ` nonzero in the ground field. In particular it is an isogeny if its Tate map is
bijective. -/
theorem isIsogeny_iff_tateMap_injective_and_nsmul_mem_range (f : A ⟶ B) (hℓ : (ℓ : K) ≠ 0) :
    IsIsogeny f ↔ Function.Injective (tateMap ℓ f) ∧
      ∀ y, ∃ m : ℕ, m ≠ 0 ∧ m • y ∈ LinearMap.range (tateMap ℓ f) := by
  refine ⟨fun hf ↦ ⟨hf.tateMap_injective ℓ, fun y ↦
    ⟨deg f, (deg_pos hf).ne', hf.nsmul_mem_range_tateMap ℓ y⟩⟩, fun ⟨h, hc⟩ ↦ ?_⟩
  let Ω := AlgebraicClosure K
  have hℓΩ : (ℓ : Ω) ≠ 0 := by simpa using (algebraMap K Ω).injective.ne hℓ
  obtain ⟨e, e', he⟩ := exists_tateMap_baseChange_comm f hℓ
  obtain ⟨r, n, hn, hr⟩ := exists_comp_eq_mulBy_of_isFinite _ <|
    (isFinite_toSchemeHom_baseChange_iff f Ω).mpr <|
      (isFinite_toSchemeHom_iff_tateMap_injective f hℓ).mpr h
  -- the one-sided quasi-inverse `r` is two-sided, as can be checked on Tate modules
  have hr' : r ≫ Hom.baseChange f Ω = mulBy _ n := by
    refine injective_tateMap _ _ hℓΩ <| LinearMap.ext <| e'.surjective.forall.mpr fun y ↦ ?_
    obtain ⟨m, hm, x, hx⟩ := hc y
    have hy : m • e' y = tateMap ℓ (Hom.baseChange f Ω) (e x) := by
      rw [he]
      simp [hx]
    have := HasUniqueDiv.of_isTorsionFree ℤ_[ℓ] ((B.baseChange Ω).tateModule ℓ)
    refine nsmul_right_injective hm ?_
    have := congr(tateMap ℓ (Hom.baseChange f Ω) (tateMap ℓ $hr (e x)))
    beta_reduce
    rw [← map_nsmul (tateMap ℓ (r ≫ _)), ← map_nsmul (tateMap ℓ (mulBy _ n)), hy]
    simpa using this
  exact (isIsogeny_baseChange_iff f Ω).mp <|
    (isIso_rat_coefficientFunctor_map_iff_isIsogeny _).mp <|
    (isIso_rat_coefficientFunctor_map_iff _).mpr ⟨n, r, hn, hr, hr'⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
