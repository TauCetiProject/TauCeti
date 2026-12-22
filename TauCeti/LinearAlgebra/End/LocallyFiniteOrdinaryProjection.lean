/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Index
public import TauCeti.Dynamics.PeriodicPts.Finite
public import TauCeti.LinearAlgebra.End.AdicLocallyFinite
public import TauCeti.LinearAlgebra.End.Profinite.OrdinaryProjection
public import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.LinearAlgebra.Projection.IdealSMul

/-!
# The ordinary projector of a locally finite endomorphism

Let `I` be an ideal of a commutative ring `R` with finite quotients `R ⧸ I ^ n`, for instance the
maximal ideal of a noetherian local ring with finite residue field. Let `M` be an `I`-adically
complete `R`-module, not necessarily finitely generated, and let `T` be an endomorphism of `M`
which is locally finite for `I` (`Module.End.IsLocallyFinite`). Modulo each `I ^ n • ⊤` the orbit
of a vector under `T` lies in a finitely generated module killed by `I ^ n`, hence in a finite
set, so the factorial powers `T ^ m ! x` are eventually constant modulo `I ^ n • ⊤`. Their
`I`-adic limit is **Hida's ordinary projector** `e x = lim T ^ m ! x`
(`Module.End.IsLocallyFinite.ordinaryProjection`).

The projector `e` is an idempotent commuting with `T`. Its range, the *ordinary part*, consists of
the vectors that are periodic for `T` modulo every `I ^ n • ⊤`, and `T` is bijective on it. Its
kernel consists of the vectors on which `T` is topologically nilpotent. These two properties
characterise `e` among all idempotents, without any assumption that it commutes with `T` or is a
limit of powers of `T`. No single power of `T` need equal `e`: the quotients `M ⧸ I ^ n • ⊤` may be
infinite, and even when they are finite the exponent needed grows with `n`.

Since `e` is natural for equivariant maps, taking ordinary parts is exact: along an exact sequence
`N → M → P` of complete modules with locally finite endomorphisms, the ordinary vectors of `M`
killed by `M → P` are the image of `N_ord`, and a surjection `M → P` maps `M_ord` onto `P_ord`.
So the ordinary part of a cokernel is the cokernel of the ordinary parts: for a `T`-stable
submodule `Q`, the ordinary part of `M ⧸ Q` is `M_ord ⧸ (Q ∩ M_ord)`. In particular, reducing
modulo an ideal `J` identifies `M_ord ⧸ J • M_ord` with the ordinary part of `M ⧸ J • ⊤`.

## Main definitions

* `Module.End.IsLocallyFinite.ordinaryProjection`: the ordinary projector `e = lim T ^ m !` of a
  locally finite endomorphism `T` of an `I`-adically complete module.

## Main results

* `Module.End.IsLocallyFinite.eventually_pow_factorial_apply_sub_ordinaryProjection_mem`,
  `Module.End.IsLocallyFinite.ordinaryProjection_apply_eq_of_eventually_sub_mem`: `e x` is the
  unique `I`-adic limit of `T ^ m ! x`.
* `Module.End.IsLocallyFinite.isIdempotentElem_ordinaryProjection`,
  `Module.End.IsLocallyFinite.commute_ordinaryProjection`: `e` is an idempotent commuting with `T`.
* `Module.End.IsLocallyFinite.ordinaryProjection_comp_eq_comp_ordinaryProjection`,
  `Module.End.IsLocallyFinite.ordinaryProjection_apply_comm`: `e` is natural for linear maps
  intertwining two locally finite endomorphisms.
* `Module.End.IsLocallyFinite.mem_range_ordinaryProjection_iff`,
  `Module.End.IsLocallyFinite.bijOn_range_ordinaryProjection`: the ordinary part consists of the
  vectors periodic modulo every `I ^ n • ⊤`, and `T` is bijective on it.
* `Module.End.IsLocallyFinite.mem_ker_ordinaryProjection_iff`,
  `Module.End.IsLocallyFinite.eventually_pow_apply_mem_of_mem_ker`: `T` is topologically nilpotent
  exactly on the kernel of `e`.
* `Module.End.IsLocallyFinite.eq_ordinaryProjection_of_isIdempotentElem`: uniqueness of the
  ordinary decomposition. An idempotent whose range `T` maps bijectively to itself and on whose
  kernel `T` is topologically nilpotent is `e`.
* `Module.End.IsLocallyFinite.ordinaryProjection_eq_one_iff`,
  `Module.End.IsLocallyFinite.ordinaryProjection_eq_zero_iff`: `e = 1` exactly when `T` is
  invertible, and `e = 0` exactly when `T` is pointwise topologically nilpotent: every vector is
  eventually mapped into each `I ^ n • ⊤`.
* `Module.End.IsLocallyFinite.ordinaryProjection_eq_ordinaryProjection_ofIsAdicComplete`: when the
  quotients `M ⧸ I ^ n • ⊤` are finite, `e` is the ordinary projector of the finite quotient
  system `(I ^ n • ⊤)ₙ`.
* `Module.End.IsLocallyFinite.map_range_ordinaryProjection_le`,
  `Module.End.IsLocallyFinite.map_ker_ordinaryProjection_le`: an equivariant map sends ordinary
  and non-ordinary parts into ordinary and non-ordinary parts.
* `Module.End.IsLocallyFinite.map_range_ordinaryProjection_of_exact`,
  `Module.End.IsLocallyFinite.map_ker_ordinaryProjection_of_exact`: exactness of ordinary and
  non-ordinary parts along an exact sequence `N → M → P`.
* `Module.End.IsLocallyFinite.map_range_ordinaryProjection_of_surjective`,
  `Module.End.IsLocallyFinite.map_ker_ordinaryProjection_of_surjective`: a surjection maps the
  ordinary and non-ordinary parts onto those of its target.
* `Module.End.IsLocallyFinite.quotEquiv`: for a `T`-stable submodule `Q`, `M_ord ⧸ (Q ∩ M_ord)`
  is the ordinary part of `M ⧸ Q`.
* `Module.End.IsLocallyFinite.quotSMulTopEquiv`: `M_ord ⧸ J • M_ord` is the ordinary part of
  `M ⧸ J • ⊤`.

## References

* V. Pilloni, *Higher coherent cohomology and p-adic modular forms of singular weights*,
  Duke Math. J. 169 (2020), §2.1, Lemmas 2.1.3–2.1.4.
* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Abelian surfaces over totally real fields are
  potentially modular*, Publ. Math. IHÉS 134 (2021), §2.11, Lemma 2.11.4.
* H. Hida, *Iwasawa modules attached to congruences of cusp forms*, Ann. Sci. ÉNS (4) 19 (1986),
  §1, (1.17a)–(1.17b).
-/

public section

open Filter
open scoped Nat

namespace Module.End.IsLocallyFinite

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {I : Ideal R} {T : Module.End R M}

/-- Eventual periodicity modulo `I ^ n • ⊤` makes the factorial powers `T ^ m ! x` constant
modulo `I ^ n • ⊤` from `m = c` on. -/
private theorem pow_factorial_apply_sub_pow_factorial_apply_mem {x : M} {n c : ℕ}
    (hc : ∀ m k, c ≤ m → c ≤ k → (T ^ (m ! + k)) x - (T ^ k) x ∈ I ^ n • (⊤ : Submodule R M))
    {m m' : ℕ} (hm : c ≤ m) (hm' : c ≤ m') :
    (T ^ m !) x - (T ^ m' !) x ∈ I ^ n • (⊤ : Submodule R M) := by
  -- both agree with `T ^ (m ! + m' !) x`
  have h := sub_mem (hc m (m' !) hm (hm'.trans (Nat.self_le_factorial m')))
    (hc m' (m !) hm' (hm.trans (Nat.self_le_factorial m)))
  rwa [add_comm (m' !), sub_sub_sub_cancel_left] at h

/-- If `T` maps the range `A` of an idempotent `e` bijectively to itself, then `T` is injective
on `A` modulo `I ^ n • ⊤`: since `e` is linear, `A ∩ I ^ n • ⊤ = I ^ n • A`, and `T` maps
`I ^ n • A` onto itself. -/
private theorem mem_of_pow_apply_mem_of_mem_range {e : Module.End R M} (he : IsIdempotentElem e)
    (hA : Set.BijOn T (LinearMap.range e) (LinearMap.range e)) {n : ℕ} (j : ℕ) {a : M}
    (ha : a ∈ LinearMap.range e) (hja : (T ^ j) a ∈ I ^ n • (⊤ : Submodule R M)) :
    a ∈ I ^ n • (⊤ : Submodule R M) := by
  induction j generalizing a with
  | zero => simpa using hja
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp] at hja
    have hTa : T a ∈ I ^ n • LinearMap.range e := by
      rw [← (LinearMap.IsIdempotentElem.mem_range_iff he).1 (hA.mapsTo ha), ← Submodule.map_top,
        ← Submodule.map_smul'']
      exact Submodule.mem_map_of_mem (ih (hA.mapsTo ha) hja)
    have hle : I ^ n • LinearMap.range e ≤ (I ^ n • LinearMap.range e).map T := by
      rw [Submodule.map_smul'']
      exact smul_mono_right _ fun y hy ↦ by
        obtain ⟨w, hw, rfl⟩ := hA.surjOn hy
        exact Submodule.mem_map_of_mem hw
    obtain ⟨w, hw, hwa⟩ := hle hTa
    rw [← hA.injOn (Submodule.smul_le_right hw) ha hwa]
    exact (smul_mono_right _ le_top : I ^ n • LinearMap.range e ≤ I ^ n • ⊤) hw

section Orbit

variable [∀ n, Finite (R ⧸ I ^ n)]

/-- Modulo `I ^ n • ⊤`, the orbit of a vector under a locally finite endomorphism is finite: it
lies in the image of a finitely generated submodule, which is a finite set since `R ⧸ I ^ n` is
finite. -/
private theorem finite_range_mk_pow_apply (hT : T.IsLocallyFinite I) (n : ℕ) (x : M) :
    (Set.range fun k ↦
      (Submodule.Quotient.mk ((T ^ k) x) : M ⧸ I ^ n • (⊤ : Submodule R M))).Finite := by
  obtain ⟨P, hP, hx⟩ := isLocallyFinite_iff.1 hT n x
  have : Module.Finite R P := Module.Finite.iff_fg.mpr hP
  have : Finite (P ⧸ (⊤ : Submodule R P)) := Finite.of_subsingleton
  have : Finite (P ⧸ (I ^ n • ⊤ : Submodule R P)) :=
    Submodule.finite_quotient_smul (I ^ n) Module.Finite.fg_top
  refine (Set.finite_range ⇑((I ^ n • ⊤ : Submodule R P).mapQ (I ^ n • ⊤) P.subtype
    (Submodule.smul_top_le_comap_smul_top _ _))).subset ?_
  rintro _ ⟨k, rfl⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hx k)
  refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
  simp only [Submodule.mapQ_apply, Submodule.subtype_apply, ← hab, Submodule.Quotient.mk_add,
    (Submodule.Quotient.mk_eq_zero _).2 hb, add_zero]

/-- Modulo `I ^ n • ⊤`, the orbit of a vector under a locally finite endomorphism is eventually
periodic: from some `c` on, `T ^ k x` is fixed by `T ^ m !` for all `m ≥ c`. -/
private theorem exists_pow_factorial_add_apply_sub_mem (hT : T.IsLocallyFinite I) (n : ℕ)
    (x : M) : ∃ c, ∀ m k, c ≤ m → c ≤ k →
      (T ^ (m ! + k)) x - (T ^ k) x ∈ I ^ n • (⊤ : Submodule R M) := by
  let f := (I ^ n • ⊤ : Submodule R M).mapQ (I ^ n • ⊤) T (Submodule.smul_top_le_comap_smul_top _ _)
  have hf (k : ℕ) (y : M) :
      f^[k] (Submodule.Quotient.mk y) = Submodule.Quotient.mk ((T ^ k) y) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, _root_.pow_succ', mul_apply_eq_comp]
      simp only [f, Submodule.mapQ_apply]
  have hfin : (Set.range fun j ↦ f^[j] (Submodule.Quotient.mk x)).Finite := by
    simpa only [hf] using finite_range_mk_pow_apply hT n x
  refine ⟨Nat.card (Set.range fun j ↦ f^[j] (Submodule.Quotient.mk x)), fun m k hm hk ↦ ?_⟩
  have h := (Function.isPeriodicPt_factorial_iterate_of_card_le hfin hm hk).eq
  rw [← Function.iterate_add_apply, hf, hf] at h
  exact (Submodule.Quotient.eq _).1 h

variable [IsAdicComplete I M]

/-- The factorial powers `T ^ m ! x` have an `I`-adic limit. -/
private theorem exists_eventually_pow_factorial_apply_sub_mem (hT : T.IsLocallyFinite I)
    (x : M) : ∃ L : M, ∀ n, ∀ᶠ m in atTop, (T ^ m !) x - L ∈ I ^ n • (⊤ : Submodule R M) := by
  refine IsPrecomplete.exists_eventually_sub_mem fun n ↦ ?_
  obtain ⟨c, hc⟩ := exists_pow_factorial_add_apply_sub_mem hT n x
  exact ⟨c, fun m hm ↦ pow_factorial_apply_sub_pow_factorial_apply_mem hc hm le_rfl⟩

/-- **Hida's ordinary projector** of a locally finite endomorphism `T` of an `I`-adically
complete module: `e x` is the `I`-adic limit of the factorial powers `T ^ m ! x`
(`Module.End.IsLocallyFinite.eventually_pow_factorial_apply_sub_ordinaryProjection_mem`). -/
noncomputable def ordinaryProjection (hT : T.IsLocallyFinite I) : Module.End R M where
  toFun x := (exists_eventually_pow_factorial_apply_sub_mem hT x).choose
  map_add' x y := IsHausdorff.eq_of_eventually_sub_mem
    (exists_eventually_pow_factorial_apply_sub_mem hT (x + y)).choose_spec fun n ↦
      (((exists_eventually_pow_factorial_apply_sub_mem hT x).choose_spec n).and
        ((exists_eventually_pow_factorial_apply_sub_mem hT y).choose_spec n)).mono fun m h ↦ by
          rw [map_add, add_sub_add_comm]
          exact add_mem h.1 h.2
  map_smul' r x := IsHausdorff.eq_of_eventually_sub_mem
    (exists_eventually_pow_factorial_apply_sub_mem hT (r • x)).choose_spec fun n ↦
      ((exists_eventually_pow_factorial_apply_sub_mem hT x).choose_spec n).mono fun m h ↦ by
        rw [map_smul, RingHom.id_apply, ← smul_sub]
        exact Submodule.smul_mem _ r h

variable (hT : T.IsLocallyFinite I)

/-- The factorial powers `T ^ m ! x` converge `I`-adically to the ordinary projection `e x`. -/
theorem eventually_pow_factorial_apply_sub_ordinaryProjection_mem (x : M) (n : ℕ) :
    ∀ᶠ m in atTop, (T ^ m !) x - hT.ordinaryProjection x ∈ I ^ n • (⊤ : Submodule R M) :=
  (exists_eventually_pow_factorial_apply_sub_mem hT x).choose_spec n

/-- The ordinary projection `e x` is the only `I`-adic limit of the factorial powers
`T ^ m ! x`. -/
theorem ordinaryProjection_apply_eq_of_eventually_sub_mem {x y : M}
    (h : ∀ n, ∀ᶠ m in atTop, (T ^ m !) x - y ∈ I ^ n • (⊤ : Submodule R M)) :
    hT.ordinaryProjection x = y :=
  IsHausdorff.eq_of_eventually_sub_mem
    (eventually_pow_factorial_apply_sub_ordinaryProjection_mem hT x) h

/-- Modulo `I ^ n • ⊤`, `T ^ m ! x` agrees with `e x` from some `c` on, from which `T ^ k x` is
moreover fixed by `T ^ m !` for all `m, k ≥ c`. -/
private theorem exists_pow_factorial_apply_sub_ordinaryProjection_mem (n : ℕ) (x : M) :
    ∃ c, (∀ m k, c ≤ m → c ≤ k →
        (T ^ (m ! + k)) x - (T ^ k) x ∈ I ^ n • (⊤ : Submodule R M)) ∧
      ∀ m, c ≤ m → (T ^ m !) x - hT.ordinaryProjection x ∈ I ^ n • (⊤ : Submodule R M) := by
  obtain ⟨c, hc⟩ := exists_pow_factorial_add_apply_sub_mem hT n x
  refine ⟨c, hc, fun m hm ↦ ?_⟩
  obtain ⟨K, hK, hcK⟩ :=
    ((eventually_pow_factorial_apply_sub_ordinaryProjection_mem hT x n).and
      (eventually_ge_atTop c)).exists
  have := add_mem (pow_factorial_apply_sub_pow_factorial_apply_mem hc hm hcK) hK
  rwa [sub_add_sub_cancel] at this

/-- **Naturality** of the ordinary projector: a linear map intertwining two locally finite
endomorphisms intertwines their ordinary projectors. -/
theorem ordinaryProjection_comp_eq_comp_ordinaryProjection [IsAdicComplete I N]
    {T' : Module.End R N} (hT' : T'.IsLocallyFinite I) {f : M →ₗ[R] N} (hf : T' ∘ₗ f = f ∘ₗ T) :
    hT'.ordinaryProjection ∘ₗ f = f ∘ₗ hT.ordinaryProjection := by
  refine LinearMap.ext fun x ↦ ordinaryProjection_apply_eq_of_eventually_sub_mem hT' fun n ↦
    (eventually_pow_factorial_apply_sub_ordinaryProjection_mem hT x n).mono fun m h ↦ ?_
  have hfx : (T' ^ m !) (f x) = f ((T ^ m !) x) := by
    rw [← LinearMap.comp_apply, Module.End.commute_pow_left_of_commute hf, LinearMap.comp_apply]
  rw [hfx, LinearMap.comp_apply, ← map_sub]
  exact Submodule.smul_top_le_comap_smul_top _ f h

/-- **Naturality** of the ordinary projector, applied form. -/
theorem ordinaryProjection_apply_comm [IsAdicComplete I N] {T' : Module.End R N}
    (hT' : T'.IsLocallyFinite I) {f : M →ₗ[R] N} (hf : T' ∘ₗ f = f ∘ₗ T) (x : M) :
    hT'.ordinaryProjection (f x) = f (hT.ordinaryProjection x) :=
  LinearMap.congr_fun (ordinaryProjection_comp_eq_comp_ordinaryProjection hT hT' hf) x

/-- The ordinary projector commutes with `T`. -/
theorem commute_ordinaryProjection : Commute T hT.ordinaryProjection :=
  (ordinaryProjection_comp_eq_comp_ordinaryProjection hT hT rfl).symm

/-- The ordinary projector commutes with every power of `T`, applied form:
`e ((T ^ k) x) = (T ^ k) (e x)`. -/
theorem ordinaryProjection_pow_apply_comm (k : ℕ) (x : M) :
    hT.ordinaryProjection ((T ^ k) x) = (T ^ k) (hT.ordinaryProjection x) :=
  LinearMap.congr_fun ((commute_ordinaryProjection hT).pow_left k).eq.symm x

/-- The ordinary projector applied twice is the ordinary projector. -/
@[simp]
theorem ordinaryProjection_ordinaryProjection_apply (x : M) :
    hT.ordinaryProjection (hT.ordinaryProjection x) = hT.ordinaryProjection x := by
  refine ordinaryProjection_apply_eq_of_eventually_sub_mem hT fun n ↦ ?_
  obtain ⟨c, hc, he⟩ := exists_pow_factorial_apply_sub_ordinaryProjection_mem hT n x
  refine (eventually_ge_atTop c).mono fun m hm ↦ ?_
  -- `T ^ m ! (e x) ≡ T ^ m ! (T ^ c ! x) = T ^ (m ! + c !) x ≡ T ^ c ! x ≡ e x`
  have h₁ : (T ^ m !) (hT.ordinaryProjection x - (T ^ c !) x) ∈ I ^ n • (⊤ : Submodule R M) :=
    Submodule.smul_top_le_comap_smul_top _ _ (by simpa using neg_mem (he c le_rfl))
  rw [map_sub, ← pow_add_apply] at h₁
  have := add_mem (add_mem h₁ (hc m (c !) hm (Nat.self_le_factorial c))) (he c le_rfl)
  rwa [sub_add_sub_cancel, sub_add_sub_cancel] at this

/-- The ordinary projector is idempotent. -/
theorem isIdempotentElem_ordinaryProjection : IsIdempotentElem hT.ordinaryProjection :=
  LinearMap.ext (ordinaryProjection_ordinaryProjection_apply hT)

/-- The ordinary part consists of the vectors that are periodic for `T` modulo every
`I ^ n • ⊤`. -/
theorem mem_range_ordinaryProjection_iff {x : M} :
    x ∈ LinearMap.range hT.ordinaryProjection ↔
      ∀ n, ∃ k, 0 < k ∧ (T ^ k) x - x ∈ I ^ n • (⊤ : Submodule R M) := by
  rw [LinearMap.IsIdempotentElem.mem_range_iff (isIdempotentElem_ordinaryProjection hT)]
  refine ⟨fun hx n ↦ ?_, fun h ↦ ordinaryProjection_apply_eq_of_eventually_sub_mem hT fun n ↦ ?_⟩
  · obtain ⟨c, -, he⟩ := exists_pow_factorial_apply_sub_ordinaryProjection_mem hT n x
    exact ⟨c !, Nat.factorial_pos c, by simpa only [hx] using he c le_rfl⟩
  · obtain ⟨k, hk, hx⟩ := h n
    refine (eventually_ge_atTop k).mono fun m hm ↦ ?_
    obtain ⟨j, hj⟩ := Nat.dvd_factorial hk hm
    exact hj ▸ pow_mul_apply_sub_mem (Submodule.smul_top_le_comap_smul_top _ _) hx j

/-- Every vector of the ordinary part is in the image of `T`: a preimage of `y = e y` is an
`I`-adic limit of `T ^ (m ! - 1) y`. -/
private theorem exists_apply_eq_of_ordinaryProjection_apply_eq {y : M}
    (hy : hT.ordinaryProjection y = y) : ∃ z, T z = y := by
  obtain ⟨z, hz⟩ : ∃ z : M, ∀ n, ∀ᶠ m in atTop,
      (T ^ ((m !) - 1)) y - z ∈ I ^ n • (⊤ : Submodule R M) := by
    refine IsPrecomplete.exists_eventually_sub_mem fun n ↦ ?_
    obtain ⟨c, hc, he⟩ := exists_pow_factorial_apply_sub_ordinaryProjection_mem hT n y
    refine ⟨c + 1, fun m hm ↦ ?_⟩
    have hc1 : c ≤ ((c + 1)!) - 1 := by have := Nat.self_le_factorial (c + 1); omega
    -- `T ^ (m ! - 1) y ≡ T ^ (m ! - 1) (T ^ (c + 1)! y) = T ^ (m ! + ((c + 1)! - 1)) y`, and
    -- the latter is `≡ T ^ ((c + 1)! - 1) y`
    have h₀ : y - (T ^ (c + 1)!) y ∈ I ^ n • (⊤ : Submodule R M) := by
      simpa [hy] using neg_mem (he (c + 1) (by omega))
    have h₁ : (T ^ ((m !) - 1)) (y - (T ^ (c + 1)!) y) ∈ I ^ n • (⊤ : Submodule R M) :=
      Submodule.smul_top_le_comap_smul_top _ _ h₀
    rw [map_sub, ← pow_add_apply, show (m !) - 1 + (c + 1)! = m ! + (((c + 1)!) - 1) by
        have := Nat.factorial_pos m; have := Nat.factorial_pos (c + 1); omega] at h₁
    have := add_mem h₁ (hc m _ (by omega) hc1)
    rwa [sub_add_sub_cancel] at this
  refine ⟨z, (IsHausdorff.eq_iff_smodEq (I := I)).2 fun n ↦ SModEq.sub_mem.2 ?_⟩
  obtain ⟨c, -, he⟩ := exists_pow_factorial_apply_sub_ordinaryProjection_mem hT n y
  obtain ⟨m, hm, hcm⟩ := ((hz n).and (eventually_ge_atTop c)).exists
  -- `T z - y = T (z - T ^ (m ! - 1) y) + (T ^ m ! y - e y)`
  have h₁ : T (z - (T ^ ((m !) - 1)) y) ∈ I ^ n • (⊤ : Submodule R M) :=
    Submodule.smul_top_le_comap_smul_top _ _ (by simpa using neg_mem hm)
  rw [map_sub, ← mul_apply_eq_comp, mul_pow_sub_one m.factorial_ne_zero] at h₁
  have := add_mem h₁ (he m hcm)
  rwa [sub_add_sub_cancel, hy] at this

/-- `T` restricts to a bijection of the ordinary part. -/
theorem bijOn_range_ordinaryProjection :
    Set.BijOn T (LinearMap.range hT.ordinaryProjection)
      (LinearMap.range hT.ordinaryProjection) := by
  have hrange :=
    (LinearMap.IsIdempotentElem.mem_range_iff (isIdempotentElem_ordinaryProjection hT) (x := ·))
  have hcomm (x : M) : hT.ordinaryProjection (T x) = T (hT.ordinaryProjection x) := by
    simpa only [pow_one] using ordinaryProjection_pow_apply_comm hT 1 x
  refine ⟨fun y hy ↦ (hrange _).2 ?_, fun y hy y' hy' hyy' ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hcomm, (hrange y).1 hy]
  · -- `y = e y` and `y' = e y'` are limits of the same sequence `T ^ (m ! - 1) (T y)`
    have hpred (m : ℕ) (x : M) : (T ^ m !) x = (T ^ ((m !) - 1)) (T x) := by
      rw [← pow_sub_one_mul m.factorial_ne_zero, mul_apply_eq_comp]
    rw [← (hrange y).1 hy, ← (hrange y').1 hy']
    refine ordinaryProjection_apply_eq_of_eventually_sub_mem hT fun n ↦
      (eventually_pow_factorial_apply_sub_ordinaryProjection_mem hT y' n).mono fun m h ↦ ?_
    rwa [hpred, hyy', ← hpred]
  · have hy := (hrange y).1 hy
    obtain ⟨z, hz⟩ := exists_apply_eq_of_ordinaryProjection_apply_eq hT hy
    exact ⟨hT.ordinaryProjection z, LinearMap.mem_range_self _ z, by rw [← hcomm, hz, hy]⟩

/-- The non-ordinary part consists of the vectors on which `T` is topologically nilpotent: for
every `n`, some power of `T` maps them into `I ^ n • ⊤`. -/
theorem mem_ker_ordinaryProjection_iff {x : M} :
    x ∈ LinearMap.ker hT.ordinaryProjection ↔
      ∀ n, ∃ k, (T ^ k) x ∈ I ^ n • (⊤ : Submodule R M) := by
  rw [LinearMap.mem_ker]
  refine ⟨fun hx n ↦ ?_, fun h ↦ ordinaryProjection_apply_eq_of_eventually_sub_mem hT fun n ↦ ?_⟩
  · -- `T ^ c x ≡ T ^ (c ! + c) x = T ^ c (T ^ c ! x)`, and `T ^ c ! x ≡ e x = 0`
    obtain ⟨c, hc, he⟩ := exists_pow_factorial_apply_sub_ordinaryProjection_mem hT n x
    have h₁ : (T ^ c) ((T ^ c !) x - hT.ordinaryProjection x) ∈ I ^ n • (⊤ : Submodule R M) :=
      Submodule.smul_top_le_comap_smul_top _ _ (he c le_rfl)
    rw [hx, sub_zero, ← pow_add_apply, add_comm] at h₁
    refine ⟨c, ?_⟩
    simpa using sub_mem h₁ (hc c c le_rfl le_rfl)
  · obtain ⟨k, hk⟩ := h n
    exact (eventually_ge_atTop k).mono fun m hm ↦ by
      simpa using pow_apply_mem_of_le (Submodule.smul_top_le_comap_smul_top _ _) hk
        (hm.trans (Nat.self_le_factorial m))

/-- `T` is topologically nilpotent on the non-ordinary part: for every `n`, all large powers of
`T` map a vector of the kernel of `e` into `I ^ n • ⊤`. -/
theorem eventually_pow_apply_mem_of_mem_ker {x : M} (hx : x ∈ LinearMap.ker hT.ordinaryProjection)
    (n : ℕ) : ∀ᶠ k in atTop, (T ^ k) x ∈ I ^ n • (⊤ : Submodule R M) := by
  obtain ⟨k, hk⟩ := (mem_ker_ordinaryProjection_iff hT).1 hx n
  exact (eventually_ge_atTop k).mono fun j hj ↦
    pow_apply_mem_of_le (Submodule.smul_top_le_comap_smul_top _ _) hk hj

/-- **Uniqueness of the ordinary decomposition.** An idempotent `e` such that `T` maps its range
bijectively to itself and is topologically nilpotent on its kernel is the ordinary projector.
Neither commutation of `e` with `T` nor a relation between `e` and the powers of `T` is
assumed. -/
theorem eq_ordinaryProjection_of_isIdempotentElem {e : Module.End R M} (he : IsIdempotentElem e)
    (hA : Set.BijOn T (LinearMap.range e) (LinearMap.range e))
    (hB : ∀ x ∈ LinearMap.ker e, ∀ n, ∃ k, (T ^ k) x ∈ I ^ n • (⊤ : Submodule R M)) :
    e = hT.ordinaryProjection := by
  refine LinearMap.ext fun x ↦ ?_
  have hee : e (e x) = e x := LinearMap.congr_fun he.eq x
  -- `x - e x` lies in the kernel of `e`, hence in the non-ordinary part
  have h₁ : hT.ordinaryProjection (x - e x) = 0 :=
    (mem_ker_ordinaryProjection_iff hT).2 <| hB _ <| by simp [hee]
  -- `e x` is periodic modulo every `I ^ n • ⊤`, hence in the ordinary part
  have h₂ : hT.ordinaryProjection (e x) = e x := by
    refine (LinearMap.IsIdempotentElem.mem_range_iff (isIdempotentElem_ordinaryProjection hT)).1 <|
      (mem_range_ordinaryProjection_iff hT).2 fun n ↦ ?_
    obtain ⟨c, hc, -⟩ := exists_pow_factorial_apply_sub_ordinaryProjection_mem hT n (e x)
    refine ⟨c !, Nat.factorial_pos c, mem_of_pow_apply_mem_of_mem_range he hA c ?_ ?_⟩
    · have hT' (k : ℕ) : (T ^ k) (e x) ∈ LinearMap.range e := by
        rw [pow_apply_eq_iterate]
        exact hA.mapsTo.iterate k (LinearMap.mem_range_self e x)
      exact sub_mem (hT' _) (LinearMap.mem_range_self e x)
    · rw [map_sub, ← pow_add_apply, add_comm]
      exact hc c c le_rfl le_rfl
  rw [map_sub, sub_eq_zero, h₂] at h₁
  exact h₁.symm

/-- The ordinary projector is the identity exactly when `T` is invertible. -/
theorem ordinaryProjection_eq_one_iff : hT.ordinaryProjection = 1 ↔ IsUnit T := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := bijOn_range_ordinaryProjection hT
    rw [h, Module.End.one_eq_id, LinearMap.range_id, Submodule.top_coe] at this
    exact (Module.End.isUnit_iff T).2 (Set.bijOn_univ.1 this)
  · refine (eq_ordinaryProjection_of_isIdempotentElem hT IsIdempotentElem.one ?_ ?_).symm
    · rw [Module.End.one_eq_id, LinearMap.range_id, Submodule.top_coe]
      exact Set.bijOn_univ.2 ((Module.End.isUnit_iff T).1 h)
    · intro x hx n
      rw [LinearMap.mem_ker, one_apply_eq_self] at hx
      exact ⟨0, by simp [hx]⟩

/-- The ordinary projector vanishes exactly when `T` is pointwise topologically nilpotent: every
vector is eventually mapped into each `I ^ n • ⊤`, by a power of `T` that may depend on the
vector. -/
theorem ordinaryProjection_eq_zero_iff : hT.ordinaryProjection = 0 ↔
    ∀ x n, ∃ k, (T ^ k) x ∈ I ^ n • (⊤ : Submodule R M) := by
  rw [← LinearMap.ker_eq_top]
  simp only [Submodule.eq_top_iff', mem_ker_ordinaryProjection_iff hT]

/-- When the quotients `M ⧸ I ^ n • ⊤` are finite, the ordinary projector of a locally finite
endomorphism is the ordinary projector of the finite quotient system `(I ^ n • ⊤)ₙ`. -/
theorem ordinaryProjection_eq_ordinaryProjection_ofIsAdicComplete
    (hfin : ∀ n, Finite (M ⧸ (I ^ n • ⊤ : Submodule R M))) :
    hT.ordinaryProjection =
      (FiniteQuotientSystem.ofIsAdicComplete I hfin T).ordinaryProjection := by
  set h := FiniteQuotientSystem.ofIsAdicComplete I hfin T
  refine LinearMap.ext fun x ↦ ordinaryProjection_apply_eq_of_eventually_sub_mem hT fun n ↦
    eventually_atTop.2 ⟨Nat.card (M ⧸ h.submodule n), fun m hm ↦ ?_⟩
  have := h.ordinaryProjection_apply_sModEq_pow_factorial hm x
  rw [FiniteQuotientSystem.ofIsAdicComplete_submodule] at this
  exact SModEq.sub_mem.1 this.symm

/-! ### Exactness of ordinary parts -/

section Exactness

variable {P : Type*} [AddCommGroup P] [Module R P]

/-- A linear map intertwining two locally finite endomorphisms sends the ordinary part into the
ordinary part. -/
theorem map_range_ordinaryProjection_le [IsAdicComplete I N] {T' : Module.End R N}
    (hT' : T'.IsLocallyFinite I) {f : M →ₗ[R] N} (hf : T' ∘ₗ f = f ∘ₗ T) :
    (LinearMap.range hT.ordinaryProjection).map f ≤ LinearMap.range hT'.ordinaryProjection := by
  rw [← LinearMap.range_comp, ← ordinaryProjection_comp_eq_comp_ordinaryProjection hT hT' hf]
  exact LinearMap.range_comp_le_range _ _

/-- A linear map intertwining two locally finite endomorphisms sends the non-ordinary part into
the non-ordinary part. -/
theorem map_ker_ordinaryProjection_le [IsAdicComplete I N] {T' : Module.End R N}
    (hT' : T'.IsLocallyFinite I) {f : M →ₗ[R] N} (hf : T' ∘ₗ f = f ∘ₗ T) :
    (LinearMap.ker hT.ordinaryProjection).map f ≤ LinearMap.ker hT'.ordinaryProjection := by
  rw [Submodule.map_le_iff_le_comap, ← LinearMap.ker_comp,
    ordinaryProjection_comp_eq_comp_ordinaryProjection hT hT' hf]
  exact LinearMap.ker_le_ker_comp _ _

/-- **Exactness of locally finite ordinary parts.** Let `N → M → P` be exact, with `f : N → M`
intertwining locally finite endomorphisms `T'` of `N` and `T` of `M`. The ordinary vectors of `M`
killed by `g` are exactly the images of the ordinary vectors of `N`. In particular, for `N` the
kernel of `g`, the kernel of the map `M_ord → P` induced by `g` is `N_ord`. -/
theorem map_range_ordinaryProjection_of_exact [IsAdicComplete I N] {T' : Module.End R N}
    (hT' : T'.IsLocallyFinite I) {f : N →ₗ[R] M} {g : M →ₗ[R] P} (hfg : Function.Exact f g)
    (hf : T ∘ₗ f = f ∘ₗ T') :
    (LinearMap.range hT'.ordinaryProjection).map f =
      LinearMap.ker g ⊓ LinearMap.range hT.ordinaryProjection :=
  LinearMap.IsIdempotentElem.map_range_of_exact (isIdempotentElem_ordinaryProjection hT) hfg
    (ordinaryProjection_comp_eq_comp_ordinaryProjection hT' hT hf)

/-- **Exactness of locally finite non-ordinary parts.** Let `N → M → P` be exact, with
`f : N → M` intertwining locally finite endomorphisms `T'` of `N` and `T` of `M`. The
non-ordinary vectors of `M` killed by `g` are exactly the images of the non-ordinary vectors of
`N`. -/
theorem map_ker_ordinaryProjection_of_exact [IsAdicComplete I N] {T' : Module.End R N}
    (hT' : T'.IsLocallyFinite I) {f : N →ₗ[R] M} {g : M →ₗ[R] P} (hfg : Function.Exact f g)
    (hf : T ∘ₗ f = f ∘ₗ T') :
    (LinearMap.ker hT'.ordinaryProjection).map f =
      LinearMap.ker g ⊓ LinearMap.ker hT.ordinaryProjection :=
  LinearMap.IsIdempotentElem.map_ker_of_exact (isIdempotentElem_ordinaryProjection hT') hfg
    (ordinaryProjection_comp_eq_comp_ordinaryProjection hT' hT hf)

/-- **Ordinary parts of cokernels.** A surjection `g : M → P` intertwining locally finite
endomorphisms `T` of `M` and `T''` of the `I`-adically complete module `P` maps the ordinary part
of `M` onto the ordinary part of `P`. The endomorphism `T''` is automatically locally finite
(`Module.End.IsLocallyFinite.of_surjective`); together with
`Module.End.IsLocallyFinite.map_range_ordinaryProjection_of_exact` this says that the ordinary
part of the cokernel of `f : N → M` is the cokernel of `N_ord → M_ord`. -/
theorem map_range_ordinaryProjection_of_surjective [IsAdicComplete I P] {T'' : Module.End R P}
    (hT'' : T''.IsLocallyFinite I) {g : M →ₗ[R] P} (hg : Function.Surjective g)
    (hgT : T'' ∘ₗ g = g ∘ₗ T) :
    (LinearMap.range hT.ordinaryProjection).map g = LinearMap.range hT''.ordinaryProjection := by
  rw [← LinearMap.range_comp, ← ordinaryProjection_comp_eq_comp_ordinaryProjection hT hT'' hgT,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hg)]

/-- **Non-ordinary parts of cokernels.** A surjection `g : M → P` intertwining locally finite
endomorphisms `T` of `M` and `T''` of the `I`-adically complete module `P` maps the non-ordinary
part of `M` onto the non-ordinary part of `P`. -/
theorem map_ker_ordinaryProjection_of_surjective [IsAdicComplete I P] {T'' : Module.End R P}
    (hT'' : T''.IsLocallyFinite I) {g : M →ₗ[R] P} (hg : Function.Surjective g)
    (hgT : T'' ∘ₗ g = g ∘ₗ T) :
    (LinearMap.ker hT.ordinaryProjection).map g = LinearMap.ker hT''.ordinaryProjection :=
  LinearMap.IsIdempotentElem.map_ker_of_surjective (isIdempotentElem_ordinaryProjection hT) hg
    (ordinaryProjection_comp_eq_comp_ordinaryProjection hT hT'' hgT)

end Exactness

/-! ### Ordinary parts of quotients -/

section Reduction

variable (Q : Submodule R M) (hQ : Q ≤ Q.comap T) [IsAdicComplete I (M ⧸ Q)]
  (hTQ : Module.End.IsLocallyFinite (Q.mapQ Q T hQ) I)

/-- Reduction modulo a `T`-stable submodule `Q`, as a map from the ordinary part of `M` to the
ordinary part of `M ⧸ Q`. -/
private noncomputable def reduction :
    LinearMap.range hT.ordinaryProjection →ₗ[R] LinearMap.range hTQ.ordinaryProjection :=
  (Q.mkQ ∘ₗ (LinearMap.range hT.ordinaryProjection).subtype).codRestrict
    (LinearMap.range hTQ.ordinaryProjection) fun x ↦
      map_range_ordinaryProjection_le hT hTQ (Submodule.mapQ_mkQ _ _ _) ⟨x, x.property, rfl⟩

/-- The reduction of an ordinary vector `x` is the class of `x` modulo `Q`. -/
private theorem reduction_apply (x : LinearMap.range hT.ordinaryProjection) :
    (reduction hT Q hQ hTQ x : M ⧸ Q) = Submodule.Quotient.mk (x : M) :=
  rfl

/-- Every ordinary vector of `M ⧸ Q` is the reduction of an ordinary vector of `M`. -/
private theorem surjective_reduction : Function.Surjective (reduction hT Q hQ hTQ) := by
  rintro ⟨y, hy⟩
  rw [← map_range_ordinaryProjection_of_surjective hT hTQ (Submodule.mkQ_surjective _)
    (Submodule.mapQ_mkQ _ _ _)] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext (reduction_apply ..)⟩

/-- The ordinary vectors of `M` reducing to zero modulo `Q` are those lying in `Q`. -/
private theorem ker_reduction :
    LinearMap.ker (reduction hT Q hQ hTQ) =
      Q.comap (LinearMap.range hT.ordinaryProjection).subtype := by
  rw [reduction, LinearMap.ker_codRestrict, LinearMap.ker_comp, Submodule.ker_mkQ]

/-- **Ordinary part of a quotient.** For a `T`-stable submodule `Q` of `M` such that `M ⧸ Q` is
`I`-adically complete, reduction modulo `Q` identifies `M_ord ⧸ (Q ∩ M_ord)` with the ordinary part
of `M ⧸ Q` for the endomorphism induced by `T`: the ordinary part of the cokernel of `Q → M` is the
cokernel of `Q_ord → M_ord`. That endomorphism is automatically locally finite
(`Module.End.IsLocallyFinite.of_surjective`). -/
noncomputable def quotEquiv :
    (LinearMap.range hT.ordinaryProjection ⧸
        Q.comap (LinearMap.range hT.ordinaryProjection).subtype) ≃ₗ[R]
      LinearMap.range hTQ.ordinaryProjection :=
  (Submodule.quotEquivOfEq _ _ (ker_reduction hT Q hQ hTQ).symm).trans
    ((reduction hT Q hQ hTQ).quotKerEquivOfSurjective (surjective_reduction hT Q hQ hTQ))

/-- The equivalence `Module.End.IsLocallyFinite.quotEquiv` sends the class of an ordinary vector
`x` to the class of `x` modulo `Q`. -/
@[simp]
theorem coe_quotEquiv_mk (x : LinearMap.range hT.ordinaryProjection) :
    (hT.quotEquiv Q hQ hTQ (Submodule.Quotient.mk x) : M ⧸ Q) = Submodule.Quotient.mk (x : M) := by
  rw [quotEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, reduction_apply]

end Reduction

/-! ### Reduction of the ordinary part modulo an ideal -/

section SMulTop

variable (J : Ideal R) [IsAdicComplete I (M ⧸ (J • ⊤ : Submodule R M))]
  (hTJ : Module.End.IsLocallyFinite ((J • ⊤ : Submodule R M).mapQ (J • ⊤) T
    (Submodule.smul_top_le_comap_smul_top J T)) I)

/-- **Reduction of the ordinary part modulo an ideal.** For an ideal `J` such that `M ⧸ J • ⊤` is
`I`-adically complete, reduction modulo `J` identifies `M_ord ⧸ J • M_ord` with the ordinary part
of `M ⧸ J • ⊤` for the endomorphism induced by `T`. This is
`Module.End.IsLocallyFinite.quotEquiv` for `Q = J • ⊤`, since `J • M ∩ M_ord = J • M_ord` for the
direct summand `M_ord` (`LinearMap.IsProj.smul_top_inf_eq_smul`). -/
noncomputable def quotSMulTopEquiv :
    (LinearMap.range hT.ordinaryProjection ⧸
        (J • ⊤ : Submodule R (LinearMap.range hT.ordinaryProjection))) ≃ₗ[R]
      LinearMap.range hTJ.ordinaryProjection :=
  (Submodule.quotEquivOfEq _ _ (by
    refine Submodule.map_injective_of_injective (LinearMap.range _).injective_subtype ?_
    rw [Submodule.map_comap_subtype, Submodule.map_smul'', Submodule.map_subtype_top, inf_comm,
      (LinearMap.IsIdempotentElem.isProj_range _
        (isIdempotentElem_ordinaryProjection hT)).smul_top_inf_eq_smul J])).trans
    (hT.quotEquiv (J • ⊤) (Submodule.smul_top_le_comap_smul_top J T) hTJ)

/-- The reduction equivalence sends the class of an ordinary vector `x` to the class of `x`
modulo `J • ⊤`. -/
@[simp]
theorem coe_quotSMulTopEquiv_mk (x : LinearMap.range hT.ordinaryProjection) :
    (hT.quotSMulTopEquiv J hTJ (Submodule.Quotient.mk x) : M ⧸ (J • ⊤ : Submodule R M)) =
      Submodule.Quotient.mk (x : M) := by
  rw [quotSMulTopEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk, coe_quotEquiv_mk]

end SMulTop

end Orbit

end Module.End.IsLocallyFinite
