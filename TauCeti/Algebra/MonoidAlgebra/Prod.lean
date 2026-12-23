/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Monoid algebras of a product of monoids

Let `M` and `N` be monoids. The inclusions `M → M × N` and `N → M × N` and the projection
`M × N → M` induce ring homomorphisms between the monoid algebras `R[M]`, `R[N]` and `R[M × N]`
(`MonoidAlgebra.mapDomainRingHom`), and Mathlib identifies `R[M × N]` with the monoid algebra
`R[N][M]` over `R[N]` (`MonoidAlgebra.curryRingEquiv`). This file records how these maps
interact:

* over a commutative coefficient ring, the images of `R[M]` and `R[N]` in `R[M × N]` commute
  (`MonoidAlgebra.commute_mapDomainRingHom_inl_inr`), since `(m, 1)` and `(1, n)` do;
* the projection `M × N → M` is a left inverse of `M → M × N`
  (`MonoidAlgebra.mapDomainRingHom_fst_mapDomainRingHom_inl`), and it sends the image of
  `R[N]` to the constants through the augmentation
  (`MonoidAlgebra.mapDomainRingHom_fst_mapDomainRingHom_inr`);
* under `R[M × N] ≅ R[N][M]`, the image of `R[N]` is the constants
  (`MonoidAlgebra.curryRingEquiv_mapDomainRingHom_inr`), and the augmentation of the coefficient
  of `m` is the coefficient of `m` of the projection to `R[M]`
  (`MonoidAlgebra.augmentation_coeff_curryRingEquiv`).

So right multiplication by an element of the image of `R[N]` acts on the coefficients of
`R[N][M]` one at a time, which reduces statements about right modules over `R[N]` with
coefficients in `R[M × N]` to statements over `R[N]` itself.
-/

public section

namespace MonoidAlgebra

variable {M N : Type*} [Monoid M] [Monoid N]

/-- Over a commutative coefficient semiring, the images of `R[M]` and `R[N]` in `R[M × N]`
commute. -/
theorem commute_mapDomainRingHom_inl_inr {R : Type*} [CommSemiring R] (a : MonoidAlgebra R M)
    (b : MonoidAlgebra R N) :
    Commute (mapDomainRingHom R (MonoidHom.inl M N) a)
      (mapDomainRingHom R (MonoidHom.inr M N) b) := by
  induction b using induction_linear with
  | zero => rw [map_zero]; exact Commute.zero_right _
  | add b b' hb hb' => rw [map_add]; exact hb.add_right hb'
  | single n r =>
    rw [mapDomainRingHom_apply, mapDomainRingHom_apply, mapDomain_single]
    exact mapDomain_commute_single (fun m ↦ MonoidHom.commute_inl_inr m n) (Commute.all · r) a

variable {R : Type*} [Semiring R]

/-- The projection `M × N → M` is a left inverse of the inclusion `M → M × N` on monoid
algebras. -/
theorem mapDomainRingHom_fst_mapDomainRingHom_inl (a : MonoidAlgebra R M) :
    mapDomainRingHom R (MonoidHom.fst M N) (mapDomainRingHom R (MonoidHom.inl M N) a) = a := by
  rw [← RingHom.comp_apply, ← mapDomainRingHom_comp, MonoidHom.fst_comp_inl, mapDomainRingHom_id,
    RingHom.id_apply]

/-- The projection `M × N → M` sends the image of `R[N]` to the constants, through the
augmentation. -/
theorem mapDomainRingHom_fst_mapDomainRingHom_inr (b : MonoidAlgebra R N) :
    mapDomainRingHom R (MonoidHom.fst M N) (mapDomainRingHom R (MonoidHom.inr M N) b) =
      single 1 (augmentation R N b) := by
  induction b using induction_linear with
  | zero => simp
  | add b b' hb hb' => simp only [map_add, hb, hb', single_add]
  | single n r => simp

/-- Under `R[M × N] ≅ R[N][M]`, the image of `R[N]` is the constants. -/
theorem curryRingEquiv_mapDomainRingHom_inr (b : MonoidAlgebra R N) :
    curryRingEquiv (mapDomainRingHom R (MonoidHom.inr M N) b) = single 1 b := by
  induction b using induction_linear with
  | zero => simp
  | add b b' hb hb' => simp only [map_add, hb, hb', single_add]
  | single n r => simp

/-- The augmentation of the coefficient of `m` under `R[M × N] ≅ R[N][M]` is the coefficient of
`m` of the projection to `R[M]`. -/
@[simp]
theorem augmentation_coeff_curryRingEquiv (a : MonoidAlgebra R (M × N)) (m : M) :
    augmentation R N ((curryRingEquiv a).coeff m) =
      (mapDomainRingHom R (MonoidHom.fst M N) a).coeff m := by
  induction a using induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, coeff_add, FunLike.coe_add, Pi.add_apply, ha, ha']
  | single x r =>
    obtain ⟨m', n⟩ := x
    by_cases hm : m' = m <;> simp [hm]

end MonoidAlgebra
