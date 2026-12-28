/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Clopen
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Rank
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Ring
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.ScalarChange
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Semilocal

import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Order.Disjoint
import TauCeti.RingTheory.Idempotents.Clopen.Basic
import TauCeti.RingTheory.Idempotents.Module
import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic
import TauCeti.Topology.LocallyConstant.Algebra
import TauCeti.Topology.LocallyConstant.CharFn
import TauCeti.Topology.LocallyConstant.Connected
import TauCeti.Topology.LocallyConstant.Fiber

/-!
# Reduced `K₀`, clopen section partitions, and semilocal / PID rank classifications

Building on the locally constant rank homomorphism `TauCeti.FiniteProjectiveModules.rank`, its
section `TauCeti.FiniteProjectiveModules.rankSection`, and their scalar-extension naturality from
`TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.StalkRank`, this file records:

* Partition formulas and the realization of `rankSection` on `ℕ`-valued functions via
  `PrimeSpectrum.ClopenGlued`.
* The reduced `K₀` ideal `TauCeti.FiniteProjectiveModules.reducedK0 R := RingHom.ker (rank R)` and
  the additive splitting `TauCeti.FiniteProjectiveModules.splitK0EquivProdReducedK0` of
  `K₀(proj R)` into `LocallyConstant (PrimeSpectrum R) ℤ × reducedK0 R`.
* Vanishing of `reducedK0 R` for semilocal rings and rings whose finitely generated projective
  modules are stably free, the integer ring isomorphism
  `TauCeti.FiniteProjectiveModules.rankEquivIntOfFiniteMaximalSpectrum` for connected semilocal
  rings, and stalk-rank evaluation of the stably free and PID ring isomorphisms from `KZero.Ring`.

## Main definitions

* `TauCeti.FiniteProjectiveModules.reducedK0`: the ideal `RingHom.ker (rank R)` of rank-zero
  classes, together with the splitting `splitK0EquivProdReducedK0`.
* `TauCeti.FiniteProjectiveModules.rankEquivIntOfFiniteMaximalSpectrum`: the ring isomorphism
  `K₀(proj R) ≃+* ℤ` for a commutative semilocal ring with connected prime spectrum (including all
  commutative local rings).

## Main results

* `TauCeti.FiniteProjectiveModules.rankSection_eq_sum_of_partition` and
  `TauCeti.FiniteProjectiveModules.rankSection_map_natCast`: partition and clopen-glued module
  formulas for `rankSection`.
* `TauCeti.FiniteProjectiveModules.mem_reducedK0_iff_exists`: the elements of reduced `K₀` are the
  differences `[P] - n` for `P` of constant rank `n ≥ 1`.
* `TauCeti.FiniteProjectiveModules.reducedK0_eq_bot_of_rankSection_comp_rank`: kernel vanishing
  when `rankSection R` is a left inverse to `rank R`.
* `TauCeti.FiniteProjectiveModules.reducedK0_eq_bot_of_finite_maximalSpectrum` and
  `reducedK0_eq_bot_of_forall_isStablyFree`: vanishing of reduced `K₀` for semilocal rings and rings
  whose finitely generated projective modules are stably free.
* `TauCeti.FiniteProjectiveModules.rankEquivIntOfForallIsStablyFree_apply`,
  `rankEquivIntOfFiniteMaximalSpectrum_apply`, and `rankEquivIntOfIsPrincipalIdealRing_apply`:
  evaluation of the integer rank equivalences via `rank`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §2,
  Lemmas 2.2–2.3 and Corollary 2.6.2, pp. 71–75.
* J. Rosenberg, *Algebraic K-Theory and Its Applications*, §§1.1–1.3.
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open PrimeSpectrum (isIdempotentElemEquivClopens)
open scoped Pointwise

universe u

namespace TauCeti.FiniteProjectiveModules

section Rank

variable (R : Type u) [CommRing R]

theorem rank_of_free (P : (finiteProjectiveModules R).FullSubcategory) [Module.Free R P.obj] :
    rank R (SplitK0.of.{u} P) =
      LocallyConstant.const (PrimeSpectrum R) (Module.finrank R P.obj : ℤ) := by
  ext p
  simp [congrFun (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := P.obj)) p]

end Rank

/-! ### Clopen projective classes and the rank section -/

section RankSection

variable (R : Type u) [CommRing R]

@[simp]
theorem of_clopenProjective_bot : SplitK0.of.{u} (clopenProjective R ⊥) = 0 := by
  have : Subsingleton ((finiteProjectiveModules R).ι.obj (clopenProjective R ⊥)) := by
    rw [ObjectProperty.ι_obj, clopenProjective_obj,
      PrimeSpectrum.isIdempotentElemEquivClopens_symm_bot, sub_zero, Ideal.span_singleton_one]
    infer_instance
  exact SplitK0.of_eq_zero_of_isZero (Limits.IsZero.of_full_of_faithful_of_isZero
    (finiteProjectiveModules R).ι (clopenProjective R ⊥) (ModuleCat.isZero_of_subsingleton _))

theorem of_clopenProjective_sup_of_disjoint {U V : Clopens (PrimeSpectrum R)} (h : Disjoint U V) :
    SplitK0.of.{u} (clopenProjective R (U ⊔ V)) =
      SplitK0.of.{u} (clopenProjective R U) + SplitK0.of.{u} (clopenProjective R V) := by
  let eU := (isIdempotentElemEquivClopens.symm U).property
  let eV := (isIdempotentElemEquivClopens.symm V).property
  refine SplitK0.of_eq_add_of_linearEquiv_prod (X := clopenProjective R (U ⊔ V))
    (P := clopenProjective R U) (Q := clopenProjective R V) ?_
  exact (clopenProjectiveEquivSpanSingleton R (U ⊔ V)).trans <|
    (LinearEquiv.ofEq _ _ (by
      rw [PrimeSpectrum.isIdempotentElemEquivClopens_symm_sup_of_disjoint h])).trans <|
      (eU.spanSingletonAddEquivProd eV
        (PrimeSpectrum.isIdempotentElemEquivClopens_symm_mul_eq_zero_of_disjoint h)
        (PrimeSpectrum.isIdempotentElemEquivClopens_symm_mul_eq_zero_of_disjoint h.symm)).trans <|
        LinearEquiv.prodCongr
          (clopenProjectiveEquivSpanSingleton R U).symm
          (clopenProjectiveEquivSpanSingleton R V).symm

theorem of_clopenProjective_finset_sup {ι : Type*} (s : Finset ι)
    (U : ι → Clopens (PrimeSpectrum R)) (hdisj : (s : Set ι).PairwiseDisjoint U) :
    SplitK0.of.{u} (clopenProjective R (s.sup U)) =
      ∑ i ∈ s, SplitK0.of.{u} (clopenProjective R (U i)) :=
  hdisj.map_finset_sup (fun V ↦ SplitK0.of.{u} (clopenProjective R V))
    (of_clopenProjective_bot R) fun _ _ h ↦ of_clopenProjective_sup_of_disjoint R h

/-- `rankSection R g` is computed by any finite clopen partition of `Spec R` on which `g` is
constant on each piece. -/
theorem rankSection_eq_sum_of_partition (g : LocallyConstant (PrimeSpectrum R) ℤ)
    {ι : Type*} (s : Finset ι) (U : ι → Clopens (PrimeSpectrum R)) (c : ι → ℤ)
    (hdisj : (s : Set ι).PairwiseDisjoint U) (hcover : s.sup U = ⊤)
    (hval : ∀ i ∈ s, ∀ p ∈ U i, g p = c i) :
    rankSection R g = ∑ i ∈ s, c i • SplitK0.of.{u} (clopenProjective R (U i)) := by
  rw [LocallyConstant.eq_sum_charFn_of_partition g s U c hdisj hcover hval, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, rankSection_charFn]

@[simp]
theorem rankSection_const (n : ℤ) :
    rankSection R (LocallyConstant.const (PrimeSpectrum R) n) = n := by
  simpa [LocallyConstant.intCast_eq_const] using map_intCast (rankSection R) n

/-- The finite-projective object `R ⧸ (1 - e_{f⁻¹{k}})` repeated `k` times for a rank fiber `k`. -/
private noncomputable def clopenRankPiece (f : LocallyConstant (PrimeSpectrum R) ℕ) (k : ℕ) :
    (finiteProjectiveModules R).FullSubcategory :=
  ⟨ModuleCat.of R (Fin k → (clopenProjective R (f.fiberClopens k)).obj),
    finiteProjectiveModules_iff.2
      ⟨inferInstance, Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype (R := R))⟩⟩

private theorem clopenRankPiece_obj (f : LocallyConstant (PrimeSpectrum R) ℕ) (k : ℕ) :
    (clopenRankPiece R f k).obj =
      ModuleCat.of R (Fin k → (clopenProjective R (f.fiberClopens k)).obj) :=
  (rfl)

/-- On a nonnegative locally constant function `f : Spec R → ℕ`, the rank section produces the
class of the clopen-glued module `PrimeSpectrum.ClopenGlued f`. -/
theorem rankSection_map_natCast (f : LocallyConstant (PrimeSpectrum R) ℕ) :
    rankSection R (f.map (Nat.cast : ℕ → ℤ)) = SplitK0.of.{u} (clopenRankObj R f) := by
  let s := f.range_finite.toFinset
  have hsmul (k : ℕ) :
      PrimeSpectrum.fiberIdempotent f.isLocallyConstant k • (⊤ : Submodule R R) =
        Ideal.span {(isIdempotentElemEquivClopens.symm (f.fiberClopens k)).val} := by
    rw [Submodule.smul_top_eq_span_singleton,
      PrimeSpectrum.fiberIdempotent_eq_isIdempotentElemEquivClopens_symm]
  rw [rankSection_eq_sum_of_partition R _ s f.fiberClopens (Nat.cast : ℕ → ℤ)
    (f.pairwise_disjoint_fiberClopens.set_pairwise _) f.finset_sup_fiberClopens
    (fun _ _ _ hp ↦ congrArg (Nat.cast : ℕ → ℤ) (LocallyConstant.mem_fiberClopens.1 hp))]
  rw [SplitK0.of_eq_sum_of_linearEquiv_pi (X := clopenRankObj R f)
      (fun k : s ↦ clopenRankPiece R f k.val)
      ((eqToIso (clopenRankObj_obj R f)).toLinearEquiv.trans
        (LinearEquiv.piCongrRight fun k ↦
          (LinearEquiv.piCongrRight fun _ ↦
            (LinearEquiv.ofEq _ _ (hsmul k.val)).trans
              (clopenProjectiveEquivSpanSingleton R (f.fiberClopens k.val)).symm).trans
            (eqToIso (clopenRankPiece_obj R f k.val)).symm.toLinearEquiv)),
    ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [SplitK0.of_eq_sum_of_linearEquiv_pi (X := clopenRankPiece R f k.val)
      (fun _ : Fin k.val ↦ clopenProjective R (f.fiberClopens k.val))
      (eqToIso (clopenRankPiece_obj R f k.val)).toLinearEquiv,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← natCast_zsmul]

end RankSection

/-! ### Reduced `K₀` and split exactness -/

section ReducedK0

variable (R : Type u) [CommRing R]

/-- **Reduced `K₀` of a commutative ring.** The ideal `reducedK0 R := ker(rank R)` of virtual
finitely generated projective modules of locally constant rank zero. -/
noncomputable def reducedK0 : Ideal (SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :=
  RingHom.ker (rank R)

variable {R} in
@[simp]
theorem mem_reducedK0_iff {x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory} :
    x ∈ reducedK0 R ↔ rank R x = 0 :=
  Iff.rfl

variable {R} in
/-- A class lies in `reducedK0 R` if and only if its scalar extension along the canonical ring
homomorphism to `Localization.AtPrime p.asIdeal` vanishes for every prime `p`. -/
theorem mem_reducedK0_iff_forall_localization
    {x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory} :
    x ∈ reducedK0 R ↔ ∀ p : PrimeSpectrum R,
      (algebraMap R (Localization.AtPrime p.asIdeal)).finiteProjectiveModulesSplitK0Extend x =
        0 :=
  mem_reducedK0_iff.trans (rank_eq_zero_iff_forall_extend_eq_zero x)

variable {R} in
/-- **Normal form in reduced `K₀`.** The elements of reduced `K₀` are the differences `[P] - n` for
`P` of constant rank `n ≥ 1`. -/
theorem mem_reducedK0_iff_exists {x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory} :
    x ∈ reducedK0 R ↔ ∃ (n : ℕ) (P : (finiteProjectiveModules R).FullSubcategory), n ≠ 0 ∧
      rank R (SplitK0.of.{u} P) = n ∧ SplitK0.of.{u} P - n = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨P, n, rfl⟩ := exists_of_sub_nsmul_of_finiteProjectiveModulesRegular_eq R x
    rw [splitK0_of_finiteProjectiveModulesRegular, nsmul_one] at hx ⊢
    have hP : rank R (SplitK0.of.{u} P) = n := by
      rwa [mem_reducedK0_iff, map_sub, map_natCast, sub_eq_zero] at hx
    -- add a free summand of rank one to make the rank positive
    have hQ : SplitK0.of.{u} (P ⊞ freeProjective R 1) = SplitK0.of.{u} P + 1 := by
      rw [SplitK0.of_biprod, splitK0_of_fin, Nat.cast_one]
    refine ⟨n + 1, P ⊞ freeProjective R 1, n.succ_ne_zero, ?_, ?_⟩
    · rw [hQ, map_add, hP, map_one, Nat.cast_succ]
    · rw [hQ, Nat.cast_succ, add_sub_add_right_eq_sub]
  · rintro ⟨n, P, -, hP, rfl⟩
    rw [mem_reducedK0_iff, map_sub, hP, map_natCast, sub_self]

variable {R} in
/-- The class `[L] - 1` of an invertible module `L` has rank zero. -/
theorem of_invertible_sub_one_mem_reducedK0 (L : Type u) [AddCommGroup L] [Module R L]
    [Module.Invertible R L] : SplitK0.of.{u} (of R L) - 1 ∈ reducedK0 R := by
  simp

/-- **Splitting of `K₀(proj R)`.** The rank homomorphism and its clopen section split
`K₀(proj R)` additively into `LocallyConstant (PrimeSpectrum R) ℤ × reducedK0 R`. -/
noncomputable def splitK0EquivProdReducedK0 :
    SplitK0.{u} (finiteProjectiveModules R).FullSubcategory ≃+
      LocallyConstant (PrimeSpectrum R) ℤ × reducedK0 R where
  toFun x := (rank R x, ⟨x - rankSection R (rank R x), by simp⟩)
  invFun p := rankSection R p.1 + p.2.val
  map_add' x y := Prod.ext (map_add (rank R) x y) (Subtype.ext <| by
    simp only [Prod.snd_add, Submodule.coe_add, map_add]; abel)
  left_inv x := by simp
  right_inv p := Prod.ext (by simp [mem_reducedK0_iff.1 p.2.property])
    (Subtype.ext <| by simp [mem_reducedK0_iff.1 p.2.property])

@[simp]
theorem splitK0EquivProdReducedK0_fst
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    (splitK0EquivProdReducedK0 R x).1 = rank R x := (rfl)

@[simp]
theorem splitK0EquivProdReducedK0_snd
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    ((splitK0EquivProdReducedK0 R x).2 :
      SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) =
      x - rankSection R (rank R x) := (rfl)

@[simp]
theorem splitK0EquivProdReducedK0_symm_apply
    (p : LocallyConstant (PrimeSpectrum R) ℤ × reducedK0 R) :
    (splitK0EquivProdReducedK0 R).symm p = rankSection R p.1 + p.2.val := (rfl)

end ReducedK0

/-! ### Semilocal and stably free classifications -/

section Classification

variable (R : Type u) [CommRing R]

/-- Whenever `rankSection R` is a left inverse to `rank R`, the reduced `K₀` ideal vanishes. -/
theorem reducedK0_eq_bot_of_rankSection_comp_rank
    (h : (rankSection R).comp (rank R) = RingHom.id _) :
    reducedK0 R = ⊥ :=
  (RingHom.injective_iff_ker_eq_bot _).1
    (Function.LeftInverse.injective (g := rankSection R) (DFunLike.congr_fun h))

/-- The reduced `K₀` ideal of a commutative semilocal ring vanishes. -/
theorem reducedK0_eq_bot_of_finite_maximalSpectrum [Finite (MaximalSpectrum R)] :
    reducedK0 R = ⊥ :=
  (RingHom.injective_iff_ker_eq_bot _).1 (rank_injective R)

/-- If every finitely generated projective `R`-module is stably free, then `rankSection R` is a
left inverse to `rank R`. -/
theorem rankSection_comp_rank_of_forall_isStablyFree
    (h : ∀ P : (finiteProjectiveModules R).FullSubcategory, Module.IsStablyFree R P.obj) :
    (rankSection R).comp (rank R) = RingHom.id _ := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact RingHom.ext fun _ ↦ Subsingleton.elim _ _
  · refine RingHom.ext fun x ↦ ?_
    obtain ⟨z, rfl⟩ := exists_zsmul_of_finiteProjectiveModulesRegular_eq R h x
    rw [RingHom.comp_apply, RingHom.id_apply, splitK0_of_finiteProjectiveModulesRegular R,
      zsmul_one, map_intCast, map_intCast]

/-- If every finitely generated projective `R`-module is stably free, then the reduced `K₀` ideal
of `R` vanishes. -/
theorem reducedK0_eq_bot_of_forall_isStablyFree
    (h : ∀ P : (finiteProjectiveModules R).FullSubcategory, Module.IsStablyFree R P.obj) :
    reducedK0 R = ⊥ :=
  reducedK0_eq_bot_of_rankSection_comp_rank R
    (rankSection_comp_rank_of_forall_isStablyFree R h)

theorem rankEquivIntOfForallIsStablyFree_apply [Nontrivial R]
    (h : ∀ P : (finiteProjectiveModules R).FullSubcategory, Module.IsStablyFree R P.obj)
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) (p : PrimeSpectrum R) :
    rankEquivIntOfForallIsStablyFree R h x = rank R x p := by
  obtain ⟨z, rfl⟩ := exists_zsmul_of_finiteProjectiveModulesRegular_eq R h x
  simp [splitK0_of_finiteProjectiveModulesRegular R, LocallyConstant.intCast_eq_const]

/-- **Connected semilocal / local `K₀` classification.** Over a commutative semilocal ring with
connected prime spectrum (in particular, over any commutative local ring), stalk rank gives a ring
isomorphism `K₀(proj R) ≃+* ℤ`. -/
noncomputable def rankEquivIntOfFiniteMaximalSpectrum
    [Finite (MaximalSpectrum R)] [ConnectedSpace (PrimeSpectrum R)] :
    SplitK0.{u} (finiteProjectiveModules R).FullSubcategory ≃+* ℤ :=
  (rankRingEquiv R).trans (LocallyConstant.constRingEquiv (PrimeSpectrum R) ℤ).symm

theorem rankEquivIntOfFiniteMaximalSpectrum_apply
    [Finite (MaximalSpectrum R)] [ConnectedSpace (PrimeSpectrum R)]
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) (p : PrimeSpectrum R) :
    rankEquivIntOfFiniteMaximalSpectrum R x = rank R x p := by
  simpa only [rankEquivIntOfFiniteMaximalSpectrum, RingEquiv.trans_apply, coe_rankRingEquiv] using
    LocallyConstant.constRingEquiv_symm_apply (PrimeSpectrum R) ℤ (rank R x) p

@[simp]
theorem rankEquivIntOfFiniteMaximalSpectrum_of
    [Finite (MaximalSpectrum R)] [ConnectedSpace (PrimeSpectrum R)]
    (P : (finiteProjectiveModules R).FullSubcategory) :
    rankEquivIntOfFiniteMaximalSpectrum R (SplitK0.of.{u} P) = (Module.finrank R P.obj : ℤ) := by
  have : Module.Free R P.obj := Module.free_of_connectedSpace_of_finite_maximalSpectrum
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  rw [rankEquivIntOfFiniteMaximalSpectrum_apply R (SplitK0.of.{u} P) p, rank_of_free]
  rfl

theorem rankEquivIntOfIsPrincipalIdealRing_apply [IsDomain R] [IsPrincipalIdealRing R]
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) (p : PrimeSpectrum R) :
    rankEquivIntOfIsPrincipalIdealRing R x = rank R x p := by
  -- `rankEquivIntOfIsPrincipalIdealRing` is not `@[expose]`d from `KZero.Ring`.
  have h : rankEquivIntOfIsPrincipalIdealRing R x =
      rankEquivIntOfForallIsStablyFree R (forall_isStablyFree_of_isPrincipalIdealRing R) x := by
    obtain ⟨z, rfl⟩ := exists_zsmul_of_finiteProjectiveModulesRegular_eq R
      (forall_isStablyFree_of_isPrincipalIdealRing R) x
    simp [splitK0_of_finiteProjectiveModulesRegular R]
  exact h.trans
    (rankEquivIntOfForallIsStablyFree_apply R (forall_isStablyFree_of_isPrincipalIdealRing R) x p)

end Classification

end TauCeti.FiniteProjectiveModules
