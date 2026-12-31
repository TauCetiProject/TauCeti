/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Coinvariants

/-!
# The coinvariant kernel of a character twist

Let `ρ` be a representation of a monoid `G` on a module `V` over a commutative ring `k`, and let
`χ : G →* kˣ` be a linear character. The coinvariant kernel of the twist of `ρ` by `χ⁻¹` is the
submodule of `V` spanned by the elements `ρ g v - χ(g) v`. It is the smallest `G`-stable submodule
`B` of `V` such that `G` acts on `V ⧸ B` through `χ`, so `V ⧸ B` is the largest quotient of `V` on
which `G` acts through `χ`.

## Main results

* `Representation.coinvariantsKer_charTwist_inv_le_iff`: the coinvariant kernel of the twist by
  `χ⁻¹` lies in `B` if and only if `B` contains every `ρ g v - χ(g) v`.
* `Representation.coinvariantsKer_charTwist_inv_eq_span`: it is the span of the elements
  `ρ g v - χ(g) v`.
* `Representation.coinvariantsKer_charTwist_inv_eq_iSup_range`: it is the sum of the ranges of the
  operators `ρ g - χ(g)`.
* `Representation.coinvariantsKer_charTwist_inv_le_iff_mapQ_eq_smul` and
  `Representation.isLeast_coinvariantsKer_charTwist_inv`: its universal property, in terms of the
  action of `G` on the quotients of `V`.
* `Representation.mem_coinvariantsKer_charTwist_inv_of_apply_eq`: over a field, it contains every
  vector fixed by some `ρ g` with `χ g ≠ 1`.
-/

public section

namespace Representation

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {χ : G →* kˣ}

/-- The coinvariant kernel of the twist of `ρ` by `χ⁻¹` lies in a submodule `B` exactly when
`ρ g v ≡ χ(g) v` modulo `B` for all `g` and `v`. -/
theorem coinvariantsKer_charTwist_inv_le_iff {B : Submodule k V} :
    Coinvariants.ker (charTwist χ⁻¹ ρ) ≤ B ↔ ∀ g v, ρ g v - (χ g : k) • v ∈ B := by
  rw [Coinvariants.ker, Submodule.span_le, Set.range_subset_iff, Prod.forall]
  refine forall₂_congr fun g v ↦ ?_
  rw [SetLike.mem_coe, charTwist_apply_apply, inv_apply,
    ← B.smul_mem_iff_of_isUnit (χ g).isUnit, smul_sub, smul_smul, Units.mul_inv, one_smul]

/-- The elements `ρ g v - χ(g) v` lie in the coinvariant kernel of the twist of `ρ` by `χ⁻¹`. -/
theorem apply_sub_smul_mem_coinvariantsKer_charTwist_inv (g : G) (v : V) :
    ρ g v - (χ g : k) • v ∈ Coinvariants.ker (charTwist χ⁻¹ ρ) :=
  coinvariantsKer_charTwist_inv_le_iff.1 le_rfl g v

variable (ρ χ) in
/-- The coinvariant kernel of the twist of `ρ` by `χ⁻¹` is the span of the elements
`ρ g v - χ(g) v`. -/
theorem coinvariantsKer_charTwist_inv_eq_span :
    Coinvariants.ker (charTwist χ⁻¹ ρ) =
      Submodule.span k (Set.range fun p : G × V ↦ ρ p.1 p.2 - (χ p.1 : k) • p.2) :=
  eq_of_forall_ge_iff fun B ↦ by
    simp [coinvariantsKer_charTwist_inv_le_iff, Submodule.span_le, Set.range_subset_iff]

variable (ρ χ) in
/-- The coinvariant kernel of the twist of `ρ` by `χ⁻¹` is the sum of the ranges of the operators
`ρ g - χ(g)`. -/
theorem coinvariantsKer_charTwist_inv_eq_iSup_range :
    Coinvariants.ker (charTwist χ⁻¹ ρ) = ⨆ g, LinearMap.range (ρ g - (χ g : k) • 1) :=
  eq_of_forall_ge_iff fun B ↦ by
    simp [coinvariantsKer_charTwist_inv_le_iff, LinearMap.range_le_iff_comap,
      Submodule.eq_top_iff']

/-- A `G`-stable submodule `B` contains the coinvariant kernel of the twist of `ρ` by `χ⁻¹` if and
only if `G` acts on `V ⧸ B` through `χ`. -/
theorem coinvariantsKer_charTwist_inv_le_iff_mapQ_eq_smul {B : Submodule k V}
    (hB : ∀ g, B ≤ B.comap (ρ g)) :
    Coinvariants.ker (charTwist χ⁻¹ ρ) ≤ B ↔
      ∀ g, B.mapQ B (ρ g) (hB g) = (χ g : k) • LinearMap.id := by
  rw [coinvariantsKer_charTwist_inv_le_iff]
  refine forall_congr' fun g ↦ ⟨fun h ↦ ?_, fun h v ↦ ?_⟩
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ ?_)
    simpa [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] using h v
  · simpa [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] using
      LinearMap.congr_fun h (Submodule.Quotient.mk v)

variable (ρ χ) in
/-- The coinvariant kernel of the twist of `ρ` by `χ⁻¹` is the smallest `G`-stable submodule `B`
such that `G` acts on `V ⧸ B` through `χ`. -/
theorem isLeast_coinvariantsKer_charTwist_inv :
    IsLeast {B : Submodule k V | ∃ hB : ∀ g, B ≤ B.comap (ρ g),
      ∀ g, B.mapQ B (ρ g) (hB g) = (χ g : k) • LinearMap.id}
      (Coinvariants.ker (charTwist χ⁻¹ ρ)) :=
  ⟨⟨fun g _ hv ↦ apply_mem_of_charTwist_apply_mem (apply_mem_coinvariantsKer _) g hv,
    (coinvariantsKer_charTwist_inv_le_iff_mapQ_eq_smul _).1 le_rfl⟩,
    fun _ ⟨hB, h⟩ ↦ (coinvariantsKer_charTwist_inv_le_iff_mapQ_eq_smul hB).2 h⟩

/-- Over a field, if `ρ g` fixes `v` and `χ g ≠ 1`, then `v` lies in the coinvariant kernel of the
twist of `ρ` by `χ⁻¹`. -/
theorem mem_coinvariantsKer_charTwist_inv_of_apply_eq {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] {ρ : Representation k G V} {χ : G →* kˣ} {g : G} {v : V} (hv : ρ g v = v)
    (hχ : χ g ≠ 1) : v ∈ Coinvariants.ker (charTwist χ⁻¹ ρ) := by
  have h : ((1 : k) - χ g) • v ∈ Coinvariants.ker (charTwist χ⁻¹ ρ) := by
    simpa only [hv, sub_smul, one_smul] using
      apply_sub_smul_mem_coinvariantsKer_charTwist_inv (ρ := ρ) (χ := χ) g v
  exact (Submodule.smul_mem_iff _ (sub_ne_zero.2 fun h' ↦ hχ (Units.val_eq_one.1 h'.symm))).1 h

end Representation
