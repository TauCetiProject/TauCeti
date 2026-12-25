/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Reverse
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Reverse
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.BaseChange

/-!
# Word reversal and the Hecke involution

On Hecke elements with self-adjoint coefficients, the involution agrees with word reversal.
Path and central Young idempotents descend to the field of self-adjoint scalars, so both
are fixed by the involution.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {r : Rˣ} {n : ℕ}

/-- On elements extended from self-adjoint scalars, the involution is word reversal. -/
theorem star_map_eq_map_reverse {S : Type*} [CommRing S] [StarRing S] [Algebra R S]
    {q : Sˣ} [Fact (IsSelfAdjoint (q : S))] (h : algebraMap R S r = q)
    (hstar : ∀ a : R, IsSelfAdjoint (algebraMap R S a)) (x : TypeAHeckeAlgebra R r n) :
    star (map n h x) = map n h (reverse r x) := by
  classical
  rw [← (basisTw r (permCoxeterSystem n)).sum_repr x, map_sum, star_sum, map_sum, map_sum]
  simp only [map_smul, coe_basisTw, map_Tw, reverse_Tw]
  apply Finset.sum_congr rfl
  intro w _
  rw [← IsScalarTower.algebraMap_smul S, star_smul, (hstar _).star_eq, star_Tw,
    IsScalarTower.algebraMap_smul S]

/-- For trivial coefficient star, the involution is word reversal. -/
theorem star_eq_reverse [StarRing R] [TrivialStar R] [Fact (IsSelfAdjoint (r : R))]
    (x : TypeAHeckeAlgebra R r n) : star x = reverse r x := by
  simpa only [map_id, AlgHom.id_apply] using
    star_map_eq_map_reverse (S := R) (q := r) (Algebra.algebraMap_self_apply (r : R))
      (fun a => IsSelfAdjoint.all (algebraMap R R a)) x

variable {K : Type*} [Field K] [StarRing K] {q : Kˣ} [hq : Fact (IsSelfAdjoint (q : K))]
  (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : K) ^ 2) d ≠ 0)

/-- The involution fixes each Young path idempotent for a self-adjoint parameter. -/
@[simp]
theorem star_seminormalPathIdempotent
    (t : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    star (seminormalPathIdempotent hn t) = seminormalPathIdempotent hn t := by
  let inclusion : selfAdjoint K →+* K :=
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra (selfAdjoint K) K := inclusion.toAlgebra
  let r : (selfAdjoint K)ˣ := Units.mk0 ⟨q, hq.out⟩ (fun h => q.ne_zero (congrArg Subtype.val h))
  have h : algebraMap (selfAdjoint K) K r = q := rfl
  have hr : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((r : selfAdjoint K) ^ 2) d ≠ 0 := by
    intro d hd hdn
    apply (map_ne_zero (algebraMap (selfAdjoint K) K)).mp
    simpa only [map_additiveContent, map_pow, h] using hn d hd hdn
  rw [← map_seminormalPathIdempotent h hr hn, star_map_eq_map_reverse h (fun a => a.prop),
    reverse_seminormalPathIdempotent]

/-- The involution fixes each central Young idempotent for a self-adjoint parameter. -/
@[simp]
theorem star_seminormalCentralIdempotent (Λ : n.Partition) :
    star (seminormalCentralIdempotent hn Λ) = seminormalCentralIdempotent hn Λ := by
  rw [← sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent, star_sum]
  simp only [star_seminormalPathIdempotent]

end TauCeti.TypeAHeckeAlgebra
