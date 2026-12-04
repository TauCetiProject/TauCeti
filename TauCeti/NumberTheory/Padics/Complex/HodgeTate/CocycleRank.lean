/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Subobject
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist
import TauCeti.RingTheory.AdicCompletion.TopologicalBasis

/-!
# Rank, coboundary torsion, and inertia vanishing of crystalline cocycles

This file establishes the rank count, finite generation, coboundary torsion, and inertia vanishing
for period-trivialized `1`-cocycles of `p`-adic representations (the Bloch–Kato rank theorem for
crystalline cocycles `Z_f(T)`).

## Main results

* `PadicComplex.rank_eq_of_le_of_torsion`: submodules `A ≤ B` over an integral domain with torsion
  quotient `B ⧸ A` have equal rank.
* `PadicComplex.rank_comap_eq_rank_comap_add_ker`: for injective `incl : N →ₗ[R] P` and
  `D : M →ₗ[R] P`, `rank (incl.range.comap D) = rank (D.range.comap incl) + rank D.ker`.
* `PadicComplex.rank_comap_fundamental_eq`: for a surjective fundamental map
  `Φ : M →ₗ[R] M × (E ⧸ Q)` and a filtered inclusion `w : (ι → K) →ₗ[R] E` with
  `w a ∈ Q ↔ ∀ i, k i < 0 → a i = 0`, computes `rank ((Z.prod (Q.mkQ ∘ₗ w).range).comap Φ)`.
* `PadicComplex.rank_cocycles_eq_of_fundamental`: cancels the finite-rank invariant kernel `D.ker`
  to obtain `rank (D.range.comap incl) = rank Φ.ker + rank ({i // k i < 0} → K)`.
* `PadicComplex.free_finite_finrank_eq_of_rank_eq`: over `ℤ_[p]`, a submodule `Z` of `Γ → T` (for
  free `T` with a compatible `R`-module structure) of finite `ℤ_[p]`-rank `m` is free and
  finite over `ℤ_[p]`, finite over `R`, and satisfies `finrank ℤ_[p] Z = m`.
* `PadicComplex.coboundary_injective_of_hodgeTateJump_zero` and
  `PadicComplex.exists_coboundary_eq_smul_of_finrank_eq`: when `hodgeTateJump j ρ γ 0 = 0` and
  `finrank R Z = finrank R T`, the coboundary map is injective and every `c ∈ Z` is torsion
  modulo coboundaries.
* `PadicComplex.apply_eq_zero_of_cyclotomic_ne_zero`: when `Γ` acts via `χ ^ (-a)` with `a ≠ 0`
  and `finrank R Z = finrank R T`, every `c ∈ Z` vanishes at every `s` with `ρ s = 1`.
* `PadicComplex.eq_zero_of_period_inertia` and `PadicComplex.eq_zero_of_forall_dual_period_inertia`:
  for trivial action (`a = 0`), vanishing at inertia elements from a lift `p ^ n * y - x = r ∈ ℚ_p`
  with trivial residue action `π (s • x) = π x`.

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, in *The Grothendieck
  Festschrift*, Vol. I, Progr. Math. **86** (1990), Corollary 3.8.4.

## Provenance

Adapted and generalized from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/BlochKato.lean`
(`New.Period.rank_eq_of_le_of_torsion`, `New.Period.rank_comap_coboundary_eq`,
`New.Period.rank_comap_frob_sub_prod_eq`, `New.Period.crysCocycles.finrank_eq`,
`New.Period.crysCocycles.fg`, `New.Period.IsPotentiallyCrystalline.exists_coboundary_eq_smul`,
`New.Period.crysCocycles.apply_eq_zero_of_cyclotomicGp`).
-/

public section

open Filter Module Submodule LinearMap Function
open scoped Topology

namespace PadicComplex

section RankCount

universe u
variable {R : Type*} {M N P E K ι : Type u} [CommRing R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup E] [Module R E]
  [AddCommGroup K] [Module R K]

/-- If `A ≤ B` are submodules over an integral domain `R` and every element of `B` has a nonzero
`R`-multiple in `A`, then `A` and `B` have the same rank. -/
theorem rank_eq_of_le_of_torsion {A B : Submodule R M} (hAB : A ≤ B)
    (h_tors : ∀ y ∈ B, ∃ t ≠ (0 : R), t • y ∈ A) :
    Module.rank R A = Module.rank R B := by
  have h_quot : Module.rank R (B ⧸ A.submoduleOf B) = 0 :=
    rank_eq_zero_iff.mpr <| (mkQ_surjective _).forall.mpr fun ⟨y, hy⟩ ↦
      (h_tors y hy).imp fun t ⟨ht, h_mem⟩ ↦ ⟨ht, (ker_mkQ _).ge h_mem⟩
  simp [← (A.submoduleOf B).rank_quotient_add_rank, h_quot, (submoduleOfEquivOfLe hAB).rank_eq]

/-- For an injective `R`-linear map `incl : N →ₗ[R] P` and `D : M →ₗ[R] P`, the preimage of
`incl.range` under `D` has rank `rank (D.range.comap incl) + rank D.ker`. -/
theorem rank_comap_eq_rank_comap_add_ker {incl : N →ₗ[R] P} (hincl : Injective incl)
    (D : M →ₗ[R] P) :
    Module.rank R (incl.range.comap D) =
      Module.rank R (D.range.comap incl) + Module.rank R D.ker := by
  rw [D.rank_comap, inf_comm D.range incl.range, ← D.range.map_comap_eq, rank_map_eq hincl]

/-- Fundamental-exact-sequence rank formula: if `Φ : M →ₗ[R] M × (E ⧸ Q)` is surjective and
`w : (ι → K) →ₗ[R] E` satisfies `w a ∈ Q ↔ ∀ i, k i < 0 → a i = 0`, then for any submodule
`Z ≤ M`, the preimage of `Z × (Q.mkQ ∘ₗ w).range` under `Φ` has rank
`rank Z + rank ({i // k i < 0} → K) + rank Φ.ker`. -/
theorem rank_comap_fundamental_eq {Q : Submodule R E} {Φ : M →ₗ[R] M × (E ⧸ Q)}
    (hΦ : Surjective Φ) {w : (ι → K) →ₗ[R] E} {k : ι → ℤ}
    (hw : ∀ a : ι → K, w a ∈ Q ↔ ∀ i : ι, k i < 0 → a i = 0) (Z : Submodule R M) :
    Module.rank R ((Z.prod (Q.mkQ ∘ₗ w).range).comap Φ) =
      Module.rank R Z + Module.rank R ({i // k i < 0} → K) + Module.rank R Φ.ker := by
  let neg : Z × (ι → K) →ₗ[R] Z × ({i // k i < 0} → K) :=
    LinearMap.id.prodMap (funLeft R K Subtype.val)
  have h_ker : (Z.subtype.prodMap (Q.mkQ ∘ₗ w)).ker = neg.ker := by
    ext ⟨z, a⟩
    simp only [neg, LinearMap.mem_ker, prodMap_apply, Prod.mk_eq_zero, LinearMap.id_apply,
      coe_subtype, ZeroMemClass.coe_eq_zero, LinearMap.comp_apply, mkQ_apply,
      Submodule.Quotient.mk_eq_zero, funLeft_apply, funext_iff, Pi.zero_apply, Subtype.forall]
    exact and_congr_right fun _ ↦ hw a
  have h_neg_surj : Surjective neg :=
    surjective_id.prodMap (funLeft_surjective_of_injective R K Subtype.val Subtype.val_injective)
  have h_prod : Module.rank R (Z.prod (Q.mkQ ∘ₗ w).range) =
      Module.rank R (Z × ({i // k i < 0} → K)) := by
    rw [← (neg.quotKerEquivOfSurjective h_neg_surj).rank_eq, ← h_ker,
      (quotKerEquivRange _).rank_eq, range_prodMap, Z.range_subtype]
  rw [Φ.rank_comap, range_eq_top.mpr hΦ, top_inf_eq, h_prod,
    rank_eq_of_surjective fst_surjective, ker_fst, rank_range_of_injective _ inr_injective]

/-- Combining the coboundary-side and fundamental-sequence-side rank counts: if
`incl.range.comap D ≤ (D.ker.prod (Q.mkQ ∘ₗ w).range).comap Φ` with torsion quotient and
`rank D.ker < ℵ₀`, then `rank (D.range.comap incl) = rank Φ.ker + rank ({i // k i < 0} → K)`. -/
theorem rank_cocycles_eq_of_fundamental {incl : N →ₗ[R] P} (hincl : Injective incl)
    {D : M →ₗ[R] P} {Q : Submodule R E} {Φ : M →ₗ[R] M × (E ⧸ Q)} (hΦ : Surjective Φ)
    {w : (ι → K) →ₗ[R] E} {k : ι → ℤ}
    (hw : ∀ a : ι → K, w a ∈ Q ↔ ∀ i : ι, k i < 0 → a i = 0)
    (hAB : incl.range.comap D ≤ (D.ker.prod (Q.mkQ ∘ₗ w).range).comap Φ)
    (h_tors : ∀ y ∈ (D.ker.prod (Q.mkQ ∘ₗ w).range).comap Φ,
      ∃ t ≠ (0 : R), t • y ∈ incl.range.comap D)
    (hfin : Module.rank R D.ker < Cardinal.aleph0) :
    Module.rank R (D.range.comap incl) =
      Module.rank R Φ.ker + Module.rank R ({i // k i < 0} → K) := by
  refine Cardinal.eq_of_add_eq_add_right ?_ hfin
  rw [← rank_comap_eq_rank_comap_add_ker hincl D, rank_eq_of_le_of_torsion hAB h_tors,
    rank_comap_fundamental_eq hΦ hw D.ker]
  ring

end RankCount

section PadicFinite

variable {p : ℕ} [Fact p.Prime]

/-- Over `ℤ_[p]`, a submodule `Z` of `Γ → T` (for a free `ℤ_[p]`-module `T` with a
compatible `R`-module structure) of finite `ℤ_[p]`-rank `m` is free and finitely generated over
`ℤ_[p]`, finitely generated over `R`, and satisfies `finrank ℤ_[p] Z = m`. -/
theorem free_finite_finrank_eq_of_rank_eq {Γ R T : Type*} [CommRing R] [Algebra ℤ_[p] R]
    [AddCommGroup T] [Module R T] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]
    [Module.Free ℤ_[p] T] (Z : Submodule R (Γ → T)) {m : ℕ}
    (h_rank : Module.rank ℤ_[p] Z = m) :
    Module.Free ℤ_[p] Z ∧ Module.Finite ℤ_[p] Z ∧ Module.Finite R Z ∧
      Module.finrank ℤ_[p] Z = m := by
  let I : Ideal ℤ_[p] := IsLocalRing.maximalIdeal ℤ_[p]
  have hI : I = Ideal.span {(0 : ℤ_[p]), (p : ℤ_[p])} := by
    rw [Ideal.span_insert_zero]
    exact PadicInt.maximalIdeal_eq_span_p
  let e := Module.Free.chooseBasis ℤ_[p] T
  have h_sep_Z : IsHausdorff I Z := by
    refine ⟨fun z hz ↦ Subtype.ext <| funext fun g ↦ e.ext_elem fun i ↦ ?_⟩
    simpa only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, Finsupp.zero_apply] using
      IsHausdorff.haus' (I := I) (e.repr (z.val g) i) fun n ↦ by
        rw [SModEq.zero]
        have hzn := hz n
        rw [SModEq.zero] at hzn
        let φ : Z →ₗ[ℤ_[p]] ℤ_[p] :=
          e.coord i ∘ₗ LinearMap.proj g ∘ₗ (Z.restrictScalars ℤ_[p]).subtype
        have hmem : φ z ∈ Submodule.map φ (I ^ n • ⊤) := Submodule.mem_map_of_mem hzn
        rw [Submodule.map_smul''] at hmem
        exact Submodule.smul_mono le_rfl le_top hmem
  have hp_ne : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp_reg : IsSMulRegular (QuotSMulTop (0 : ℤ_[p]) Z) (p : ℤ_[p]) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h0 : (p : ℤ_[p]) • (a - b) = 0 := by
      have hsub := (Submodule.Quotient.eq _).mp hxy
      rw [← smul_sub, Submodule.mem_smul_pointwise_iff_exists] at hsub
      obtain ⟨w, -, hw⟩ := hsub
      rw [← hw, zero_smul]
    rw [sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hp_ne)]
  obtain ⟨h_free, h_fin⟩ := TauCeti.free_and_finite_of_isAdicComplete_of_rank_lt_aleph0
    (I := I) (p := (0 : ℤ_[p])) (z := (p : ℤ_[p])) hI (Or.inl rfl) hp_reg
    (h_rank.symm ▸ Cardinal.natCast_lt_aleph0)
  exact ⟨h_free, h_fin, h_fin.of_restrictScalars_finite ℤ_[p] R Z, finrank_eq_of_rank_eq h_rank⟩

end PadicFinite

section CoboundaryTorsion

variable {p : ℕ} [Fact p.Prime] {Γ R T m : Type*} [Monoid Γ] [CommRing R] [IsDomain R]
  [AddCommGroup T] [Module R T] [Module.Free R T] [Module.Finite R T]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- If `Set.range j ∈ 𝓝 1`, `γ : R →+* ℂ_[p]` is injective with scalars eventually fixed near `1`,
`T →ₛₗ[γ] ℂ_[p]` is spanned by Hodge–Tate maps, and `hodgeTateJump j ρ γ 0 = 0`, then the
coboundary map `x ↦ (fun g ↦ ρ g x - x)` on `T` is injective (equivalently, `T^Γ = 0`). -/
theorem coboundary_injective_of_hodgeTateJump_zero (hj : Set.range j ∈ 𝓝 1) (hγ : Injective γ)
    (hγ_fix : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {k : m → ℤ} {b : m → (T →ₛₗ[γ] ℂ_[p])} (hb : ∀ y, b y ∈ hodgeTateMaps j ρ γ (k y))
    (hb_span : ⊤ ≤ Submodule.span ℂ_[p] (Set.range b))
    (h0 : hodgeTateJump j ρ γ 0 = 0) :
    Injective (fun x : T ↦ fun g : Γ ↦ ρ g x - x) := by
  let d : T →ₗ[R] Γ → T :=
    { toFun := fun x g ↦ ρ g x - x
      map_add' := fun x y ↦ funext fun g ↦ by simp; abel
      map_smul' := fun r x ↦ funext fun g ↦ by simp [smul_sub] }
  refine (injective_iff_map_eq_zero d).mpr fun x hx ↦ ?_
  by_contra hx_ne
  have htriv_jump : hodgeTateJump j (Representation.trivial R Γ R) γ 0 ≠ 0 := by
    have hJ := hasHodgeTateJumps_trivial (j := j) (Γ := Γ) (R := R) (T := R) (γ := γ) hj hγ_fix
    rw [((hasHodgeTateJumps_iff _ _ _ _).mp hJ) 0]
    simp [Module.finrank_self]
  have hjump := exists_hodgeTateJump_ne_zero_of_jointly_injective (ι := Unit)
    (S := fun () ↦ T) (m := fun () ↦ m) (n := fun () ↦ Module.Free.ChooseBasisIndex R T)
    (ρ := Representation.trivial R Γ R) (τ := fun () ↦ ρ)
    (e := Basis.singleton Unit R) (c := fun () ↦ Module.Free.chooseBasis R T)
    (f := fun () ↦ LinearMap.toSpanSingleton R T x)
    (hf := fun () a ↦ Eventually.of_forall fun g ↦ by
      have hx_fix : ρ g x = x := sub_eq_zero.mp (congrFun hx g)
      simp [hx_fix])
    (hinj := fun a ha ↦ (smul_eq_zero.mp (ha ())).resolve_right hx_ne)
    (k := fun () ↦ k) (b := fun () ↦ b) (hb := fun () ↦ hb) (hb_span := fun () ↦ hb_span)
    hj hγ htriv_jump
  exact hjump.elim fun () hne ↦ hne h0

/-- If `Z ≤ (Γ → T)` is a finite `R`-submodule containing all coboundaries of `ρ` with
`finrank R Z = finrank R T` and `hodgeTateJump j ρ γ 0 = 0` (in particular, when all Hodge–Tate
jumps of `ρ` are positive), then every `c ∈ Z` is torsion modulo coboundaries: there exist
`t ≠ 0` in `R` and `x : T` such that `(fun g ↦ ρ g x - x) = t • c`. -/
theorem exists_coboundary_eq_smul_of_finrank_eq (hj : Set.range j ∈ 𝓝 1) (hγ : Injective γ)
    (hγ_fix : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    {k : m → ℤ} {b : m → (T →ₛₗ[γ] ℂ_[p])} (hb : ∀ y, b y ∈ hodgeTateMaps j ρ γ (k y))
    (hb_span : ⊤ ≤ Submodule.span ℂ_[p] (Set.range b))
    (h0 : hodgeTateJump j ρ γ 0 = 0)
    {Z : Submodule R (Γ → T)} [Module.Finite R Z]
    (hcob : ∀ x : T, (fun g : Γ ↦ ρ g x - x) ∈ Z)
    (hrank : Module.finrank R Z = Module.finrank R T)
    {c : Γ → T} (hc : c ∈ Z) :
    ∃ t ≠ (0 : R), ∃ x : T, (fun g : Γ ↦ ρ g x - x) = t • c := by
  let d : T →ₗ[R] Z :=
    { toFun := fun x ↦ ⟨fun g ↦ ρ g x - x, hcob x⟩
      map_add' := fun x y ↦ Subtype.ext <| funext fun g ↦ by simp; abel
      map_smul' := fun r x ↦ Subtype.ext <| funext fun g ↦ by simp [smul_sub] }
  have hd : Injective d := fun x y hxy ↦
    coboundary_injective_of_hodgeTateJump_zero hj hγ hγ_fix hb hb_span h0
      (congrArg Subtype.val hxy)
  have h_quot : Module.finrank R (Z ⧸ d.range) = 0 := by
    have hadd := Submodule.finrank_quotient_add_finrank d.range
    rw [LinearMap.finrank_range_of_inj hd, hrank] at hadd
    omega
  obtain ⟨t, ht, hmem⟩ := Module.finrank_eq_zero_iff.mp h_quot (d.range.mkQ ⟨c, hc⟩)
  rw [← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
  obtain ⟨x, hx⟩ := hmem
  exact ⟨t, ht, x, congrArg Subtype.val hx⟩

/-- Cyclotomic twist vanishing (`a ≠ 0`): if `Γ` acts on `T` through a scalar `a_char : Γ → R`
matching `χ ^ (-a)` near `1` (`a ≠ 0`), and `Z ≤ (Γ → T)` is finite of `finrank R Z = finrank R T`
containing all coboundaries, then every `c ∈ Z` vanishes at every `s : Γ` with `ρ s = 1`. -/
theorem apply_eq_zero_of_cyclotomic_ne_zero (hj : Set.range j ∈ 𝓝 1) (hγ : Injective γ)
    (hγ_fix : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r)
    (a_char : Γ → R) {a : ℤ} (ha : a ≠ 0)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a_char g) = twist (-a) (j g).toRingEquiv)
    (h_act : ∀ g x, ρ g x = a_char g • x)
    {Z : Submodule R (Γ → T)} [Module.Finite R Z]
    (hcob : ∀ x : T, (fun g : Γ ↦ ρ g x - x) ∈ Z)
    (hrank : Module.finrank R Z = Module.finrank R T)
    {c : Γ → T} (hc : c ∈ Z) {s : Γ} (hρs : ρ s = 1) :
    c s = 0 := by
  let e := Module.Free.chooseBasis R T
  let b : Module.Free.ChooseBasisIndex R T → (T →ₛₗ[γ] ℂ_[p]) :=
    fun i ↦ (e.semilinearMapEquivFun ℂ_[p] γ).symm (Pi.single i 1)
  have hb : ∀ i, b i ∈ hodgeTateMaps j ρ γ a := fun i ↦
    mem_hodgeTateMaps_of_span e.span_eq hγ_fix fun _ ⟨l, hl⟩ ↦ hl ▸ h_char.mono fun g hg ↦ by
      simp only [b, h_act, map_smulₛₗ, Basis.semilinearMapEquivFun_symm_apply, e.repr_self, hg,
        smul_eq_mul]
      rw [Finsupp.sum_single_index (by simp)]
      simp [Pi.single_apply]
  have hb_span : ⊤ ≤ Submodule.span ℂ_[p] (Set.range b) := by
    intro f _
    have hf : f = ∑ i, (e.semilinearMapEquivFun ℂ_[p] γ f i) • b i := by
      apply (e.semilinearMapEquivFun ℂ_[p] γ).injective
      ext l
      simp [b, Pi.single_apply]
    rw [hf]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h0 : hodgeTateJump j ρ γ 0 = 0 := by
    have hJ := hasHodgeTateJumps_of_cyclotomic (j := j) (ρ := ρ) (γ := γ) hj hγ_fix a_char (-a)
      h_char (fun x ↦ Eventually.of_forall fun g ↦ h_act g x)
    simpa [Multiset.count_replicate, ha] using ((hasHodgeTateJumps_iff _ _ _ _).mp hJ) 0
  obtain ⟨t, ht, x, hx⟩ :=
    exists_coboundary_eq_smul_of_finrank_eq hj hγ hγ_fix hb hb_span h0 hcob hrank hc
  have hs : t • c s = 0 := by
    have := congrFun hx s
    simpa [hρs] using this.symm
  exact (smul_eq_zero.mp hs).resolve_left ht

end CoboundaryTorsion

section InertiaVanishing

variable {p : ℕ} [Fact p.Prime] {G A B W : Type*} [Monoid G] [CommRing A] [Algebra ℤ_[p] A]
  [CommRing B] [Algebra ℚ_[p] B] [Algebra ℤ_[p] B]
  [Algebra A B] [IsScalarTower ℤ_[p] A B] [CommRing W]
  [SMul G A] [MulSemiringAction G B] [SMulCommClass G ℚ_[p] B]

/-- Trivial-action (`a = 0`) inertia vanishing for scalar cocycle values: if `t : ℤ_[p]` satisfies
`algebraMap ℤ_[p] B t + y = s • y`, `p ^ n * y - x = algebraMap ℚ_[p] B r` with `x : A`,
`r : ℚ_[p]`, and a residue map `π : A →+* W` injective on `ℤ_[p]` fixes `s • x`, then `t = 0`. -/
theorem eq_zero_of_period_inertia {s : G} (hAB : Injective (algebraMap A B))
    (hs_alg : ∀ x : A, algebraMap A B (s • x) = s • algebraMap A B x)
    (π : A →+* W) (hπ_inj : ∀ t : ℤ_[p], π (algebraMap ℤ_[p] A t) = 0 → t = 0)
    {t : ℤ_[p]} {y : B} {x : A} {r : ℚ_[p]} {n : ℕ}
    (hy : algebraMap ℤ_[p] B t + y = s • y)
    (hr : algebraMap ℚ_[p] B r = (p : B) ^ n * y - algebraMap A B x)
    (hπ_s : π (s • x) = π x) :
    t = 0 := by
  have h_r_fix : s • ((p : B) ^ n * y - algebraMap A B x) = (p : B) ^ n * y - algebraMap A B x := by
    rw [← hr, smul_algebraMap]
  have hp_fix : s • ((p : B) ^ n) = (p : B) ^ n := by
    rw [← map_natCast (algebraMap ℚ_[p] B), ← map_pow, smul_algebraMap]
  rw [smul_sub, smul_mul', hp_fix, ← hy, mul_add] at h_r_fix
  have h_eq : algebraMap A B (algebraMap ℤ_[p] A ((p : ℤ_[p]) ^ n * t) + x) =
      algebraMap A B (s • x) := by
    rw [map_add, ← IsScalarTower.algebraMap_apply ℤ_[p] A B, map_mul, map_pow, map_natCast,
      hs_alg]
    linear_combination h_r_fix
  have h_move : algebraMap ℤ_[p] A ((p : ℤ_[p]) ^ n * t) + x = s • x := hAB h_eq
  have h_res : π (algebraMap ℤ_[p] A ((p : ℤ_[p]) ^ n * t)) = 0 := by
    have := (congrArg π h_move).trans hπ_s
    rw [map_add] at this
    exact add_right_cancel (this.trans (zero_add (π x)).symm)
  have h_mul : (p : ℤ_[p]) ^ n * t = 0 := hπ_inj _ h_res
  have hp_ne : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  exact (mul_eq_zero.mp h_mul).resolve_left hp_ne

/-- Testing against dual functionals: on a free `ℤ_[p]`-module `T`, if every linear form
`l : Module.Dual ℤ_[p] T` satisfies the inertia period-lift condition for `l v`, then `v = 0`. -/
theorem eq_zero_of_forall_dual_period_inertia {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    [Module.Free ℤ_[p] T] {s : G}
    (hAB : Injective (algebraMap A B))
    (hs_alg : ∀ x : A, algebraMap A B (s • x) = s • algebraMap A B x)
    (π : A →+* W) (hπ_inj : ∀ t : ℤ_[p], π (algebraMap ℤ_[p] A t) = 0 → t = 0)
    {v : T}
    (hv : ∀ l : Module.Dual ℤ_[p] T,
      ∃ (y : B) (x : A) (r : ℚ_[p]) (n : ℕ),
        algebraMap ℤ_[p] B (l v) + y = s • y ∧
        algebraMap ℚ_[p] B r = (p : B) ^ n * y - algebraMap A B x ∧
        π (s • x) = π x) :
    v = 0 := by
  let e := Module.Free.chooseBasis ℤ_[p] T
  refine e.ext_elem fun i ↦ ?_
  obtain ⟨y, x, r, n, hy, hr, hπ⟩ := hv (e.coord i)
  simpa [e.coord_apply] using eq_zero_of_period_inertia hAB hs_alg π hπ_inj hy hr hπ

end InertiaVanishing

end PadicComplex
