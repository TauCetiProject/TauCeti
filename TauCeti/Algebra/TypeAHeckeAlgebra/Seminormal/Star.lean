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
  let F := (starRingEnd K).eqLocusField (RingHom.id K)
  have hqF : (q : K) ∈ F := by
    simpa only [F, RingHom.mem_eqLocusField, starRingEnd_apply, RingHom.id_apply]
      using hq.out.star_eq
  let r : Fˣ :=
    Units.mk0 ⟨q, hqF⟩ (fun h => q.ne_zero (congrArg Subtype.val h))
  have h : algebraMap F K r = q := by
    rw [Subfield.algebraMap_ofSubfield, Subfield.subtype_apply, Units.val_mk0]
  have hr : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((r : F) ^ 2) d ≠ 0 := by
    intro d hd hdn
    apply (map_ne_zero (algebraMap F K)).mp
    simpa only [map_additiveContent, map_pow, h] using hn d hd hdn
  have hstar (a : F) : IsSelfAdjoint (algebraMap F K a) := by
    rw [Subfield.algebraMap_ofSubfield, Subfield.subtype_apply, isSelfAdjoint_iff]
    simpa only [F, RingHom.mem_eqLocusField, starRingEnd_apply, RingHom.id_apply] using a.prop
  rw [← map_seminormalPathIdempotent h hr hn, star_map_eq_map_reverse h hstar,
    reverse_seminormalPathIdempotent]

/-- The involution fixes each central Young idempotent for a self-adjoint parameter. -/
@[simp]
theorem star_seminormalCentralIdempotent (Λ : n.Partition) :
    star (seminormalCentralIdempotent hn Λ) = seminormalCentralIdempotent hn Λ := by
  rw [← sum_seminormalPathIdempotent_eq_seminormalCentralIdempotent, star_sum]
  simp only [star_seminormalPathIdempotent]

end TauCeti.TypeAHeckeAlgebra
