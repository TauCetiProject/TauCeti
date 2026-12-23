/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Basic
public import TauCeti.Algebra.Module.Projective.Saturation
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Saturations of finitely generated subcoalgebras

Let `B` be a coalgebra over a Dedekind domain `R` whose underlying module is projective, and let `D`
be a subcoalgebra of `B` which is finitely generated as a module. The saturation of `D`, the set of
all `x` with `a • x ∈ D` for some nonzero `a`, is again a subcoalgebra. It is finitely generated,
and a direct summand of `B` as a module.

It is a subcoalgebra for the following reason. If `p` is a projection of `B` onto the saturation and
`a • c ∈ D` with `a ≠ 0`, then `p ⊗ p` fixes `a • Δ c`, hence fixes `Δ c`, because `B ⊗ B` is
torsion-free.

## Main declarations

* `TauCeti.Subcoalgebra.saturation`: the saturation, as a subcoalgebra.
* `TauCeti.Subcoalgebra.saturation_toSubmodule_fg`: it is finitely generated.
* `TauCeti.Subcoalgebra.exists_leftInverse_subtype_saturation`: it is a retract of `B`.

## References

* J.-P. Serre, *Groupes de Grothendieck des schémas en groupes réductifs déployés*, Publications
  Mathématiques de l'IHÉS 34 (1968), §1, for coalgebras over a principal ideal domain.
-/

public section

open scoped TensorProduct

namespace TauCeti.Subcoalgebra

variable {R B : Type*} [CommRing R] [IsDedekindDomain R] [AddCommGroup B] [Module R B]
  [Module.Projective R B] [Coalgebra R B] (D : Subcoalgebra R B) (hD : D.toSubmodule.FG)

/-- The saturation of a finitely generated subcoalgebra `D` of a projective coalgebra over a
Dedekind domain: the subcoalgebra of all `x` with `a • x ∈ D` for some nonzero `a`. -/
def saturation : Subcoalgebra R B :=
  .ofSubmodule (Submodule.saturation (nonZeroDivisors R) D.toSubmodule) fun c hc ↦ by
    obtain ⟨r, hr⟩ := hD.exists_leftInverse_subtype_saturation
    obtain ⟨a, ha, hac⟩ := Submodule.mem_saturation_iff.mp hc
    let p : B →ₗ[R] B := (Submodule.saturation (nonZeroDivisors R) D.toSubmodule).subtype ∘ₗ r
    have hp : p ∘ₗ D.carrier.subtype = D.carrier.subtype := LinearMap.ext fun x ↦
      congrArg Subtype.val (LinearMap.congr_fun hr ⟨x, Submodule.mem_saturation_of_mem x.property⟩)
    -- `p ⊗ p` fixes `a • Δ c = Δ (a • c)`, hence it fixes `Δ c`, as `B ⊗ B` is torsion-free.
    have hfix : TensorProduct.map p p (Coalgebra.comul (R := R) c) = Coalgebra.comul c := by
      obtain ⟨t, ht⟩ := D.comul_mem (mem_toSubmodule.mp hac)
      refine smul_right_injective _ (nonZeroDivisors.ne_zero ha) ?_
      simp only [← map_smul]
      rw [← ht, TensorProduct.map_map, hp]
    rw [← hfix, TensorProduct.map_comp]
    exact LinearMap.mem_range_self _ _

/-- The underlying submodule of the saturation is the saturation of the underlying submodule. -/
@[simp]
theorem saturation_toSubmodule :
    (D.saturation hD).toSubmodule = Submodule.saturation (nonZeroDivisors R) D.toSubmodule :=
  ofSubmodule_carrier _ _

/-- An element lies in the saturation of `D` if and only if some nonzerodivisor multiplies it into
`D`. -/
@[simp]
theorem mem_saturation_iff {x : B} :
    x ∈ D.saturation hD ↔ ∃ a ∈ nonZeroDivisors R, a • x ∈ D := by
  rw [← mem_toSubmodule, saturation_toSubmodule, Submodule.mem_saturation_iff]
  simp only [mem_toSubmodule]

/-- A subcoalgebra lies in its saturation. -/
theorem le_saturation : D ≤ D.saturation hD := by
  rw [← toSubmodule_le_toSubmodule, saturation_toSubmodule]
  exact (Submodule.saturation _).le_closure _

/-- The saturation is monotone in the subcoalgebra. -/
theorem saturation_mono {D E : Subcoalgebra R B} (hD : D.toSubmodule.FG) (hE : E.toSubmodule.FG)
    (h : D ≤ E) : D.saturation hD ≤ E.saturation hE := by
  rw [← toSubmodule_le_toSubmodule, saturation_toSubmodule, saturation_toSubmodule]
  exact (Submodule.saturation _).monotone (toSubmodule_le_toSubmodule.mpr h)

/-- The saturation of a finitely generated subcoalgebra is finitely generated. -/
theorem saturation_toSubmodule_fg : (D.saturation hD).toSubmodule.FG := by
  rw [saturation_toSubmodule]
  exact hD.saturation_nonZeroDivisors

/-- The saturation of a finitely generated subcoalgebra is a retract of the coalgebra, as a
module. -/
theorem exists_leftInverse_subtype_saturation :
    ∃ r : B →ₗ[R] (D.saturation hD).toSubmodule,
      r ∘ₗ (D.saturation hD).toSubmodule.subtype = .id := by
  rw [saturation_toSubmodule]
  exact hD.exists_leftInverse_subtype_saturation

end TauCeti.Subcoalgebra
