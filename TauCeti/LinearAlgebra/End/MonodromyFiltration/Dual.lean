/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.MonodromyFiltration.Basic
import TauCeti.LinearAlgebra.Dual.Annihilator
import TauCeti.LinearAlgebra.Dual.Exp

/-!
# The monodromy filtration of a transpose

Let `N` be an endomorphism of a vector space `V` over a field, and let `F` be a
monodromy filtration of `N` centred at `c`. The annihilators of the steps of `F` form a filtration
of the dual space, `a ↦ (F (-a - 1))^⊥`, and this is a monodromy filtration of the transpose `Nᵗ`
centred at `-c`: its graded piece of degree `a` is the dual of the graded piece of `F` of degree
`-a`, and the isomorphisms `Nʳ : gr_{c + r} ≅ gr_{c - r}` transpose to those of `Nᵗ`. So for
nilpotent `N` on a finite-dimensional `V` the monodromy filtration of `Nᵗ` is
`a ↦ (N.monodromyFiltration (-a - 1))^⊥`, and the same holds for `-Nᵗ`, the monodromy operator of
a dual Weil–Deligne representation.

## Main results

* `Module.End.IsMonodromyFiltration.dualAnnihilator`: annihilators of a monodromy filtration are a
  monodromy filtration of the transpose.
* `Module.End.monodromyFiltration_dualMap`: the monodromy filtration of `Nᵗ`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS **52** (1980), §1.6, (1.6.9).
-/

public section

open Submodule

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {N : Module.End K V}

/-- **The dual of a monodromy filtration.** If `F` is a monodromy filtration of `N` centred at `c`,
then the annihilators `a ↦ (F (-a - 1))^⊥` form a monodromy filtration of the transpose of `N`,
centred at `-c`. -/
theorem IsMonodromyFiltration.dualAnnihilator {c : ℤ} {F : ℤ → Submodule K V}
    (hF : N.IsMonodromyFiltration c F) :
    IsMonodromyFiltration (N.dualMap : Module.End K (Module.Dual K V)) (-c)
      fun a ↦ (F (-a - 1)).dualAnnihilator := by
  refine ⟨fun a b hab ↦ dualAnnihilator_anti (hF.monotone (by omega)), ?_, ?_, fun a ↦ ?_,
    fun r ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨b, hb⟩ := hF.exists_eq_top
    exact ⟨-b - 1, by simp [hb]⟩
  · obtain ⟨a, ha⟩ := hF.exists_eq_bot
    exact ⟨-a - 1, by simp [ha]⟩
  · rw [dualAnnihilator_map_dualMap_eq]
    refine dualAnnihilator_anti (map_le_iff_le_comap.1 ((hF.map_le _).trans_eq ?_))
    congr 1
    ring
  · -- Surjectivity for the transpose is injectivity for `N ^ r`.
    rw [← LinearMap.dualMap_pow, dualAnnihilator_map_dualMap_eq, ← Subspace.dualAnnihilator_inf_eq,
      inf_comm, show -(-c + (r : ℤ)) - 1 = c - r - 1 by ring,
      show -(-c - (r : ℤ) - 1) - 1 = c + r by ring, hF.inf_comap_pow]
    congr 2
    ring
  · -- Injectivity for the transpose is surjectivity for `N ^ r`.
    have hcomap : (F (c + r)).dualAnnihilator.comap (N ^ r).dualMap =
        ((F (c + r)).map (N ^ r)).dualAnnihilator := by
      ext φ
      simp [mem_dualAnnihilator]
    rw [← LinearMap.dualMap_pow, show -(-c - (r : ℤ) - 1) - 1 = c + r by ring, hcomap,
      ← dualAnnihilator_sup_eq, sup_comm, show -(-c + (r : ℤ)) - 1 = c - r - 1 by ring,
      hF.map_pow_sup]
    congr 2
    ring

/-- **The monodromy filtration of a transpose.** For nilpotent `N`, the step `a` of the monodromy
filtration of `Nᵗ` is the annihilator of the step `-a - 1` of the monodromy filtration of `N`. -/
theorem monodromyFiltration_dualMap [FiniteDimensional K V] (hN : IsNilpotent N) (a : ℤ) :
    monodromyFiltration (N.dualMap : Module.End K (Module.Dual K V)) a =
      (N.monodromyFiltration (-a - 1)).dualAnnihilator := by
  have h := (isMonodromyFiltration_zero_monodromyFiltration hN).dualAnnihilator
  rw [neg_zero] at h
  exact congrFun ((isMonodromyFiltration_zero_monodromyFiltration h.isNilpotent).unique h) a

end Module.End
