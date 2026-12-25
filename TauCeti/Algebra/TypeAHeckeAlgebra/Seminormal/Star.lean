/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Split
public import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.BaseChange
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Reverse
import TauCeti.Algebra.TypeAHeckeAlgebra.Star.Reverse

/-!
# Self-adjoint seminormal idempotents

For a self-adjoint Hecke parameter, the involution fixes the Young path idempotents and
their sums over each shape, the central Young idempotents.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {n : ℕ}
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
