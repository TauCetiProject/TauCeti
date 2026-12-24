/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.EulerCharacteristic

/-!
# Euler characteristics of restriction to a closed subscheme

Tensoring the ideal sequence of a closed subscheme `D = V(I)` with a vector bundle
`E` gives `0 → E ⊗ I → E → i_* (E|D) → 0`. If `Hⁿ(D, E|D)` vanishes, its
connecting map is zero. Thus the degree-`n + 1` Euler characteristics on the ambient
scheme differ by the degree-`n` Euler characteristic of the restriction. If instead
`Hⁿ(X, E ⊗ I)` vanishes, the degree-`n` Euler characteristics on the ambient scheme differ by
the degree-`n` Euler characteristic of the restriction.

## References

* [The Stacks Project, Lemma 33.45.8, Tag 0BEU](https://stacks.math.columbia.edu/tag/0BEU),
  the twisted ideal sequence used to compare intersection numbers with restriction.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  (I : X.IdealSheafData)

/-- If imposing vanishing along a closed subscheme strictly lowers the dimension
of global sections, some section of the vector bundle restricts nontrivially. -/
theorem exists_pullbackSectionsLE_ne_zero_of_finrank_lt (E : FiniteLocallyFreeSheaf X)
    (h : Module.finrank k (Cohomology (E.obj ⊗ I.sheaf) 0) <
      Module.finrank k (Cohomology E.obj 0)) :
    ∃ s : Γ(E.obj, ⊤), I.subschemeι.pullbackSectionsLE E.obj ⊤ ⊤ I.subschemeι.preimage_top.ge s ≠
      0 := by
  have : FiniteDimensional k (Cohomology E.obj 0) :=
    Module.finite_of_finrank_pos (Nat.zero_le _ |>.trans_lt h)
  let j := I.tensorSheafι E.obj
  have := finite_cohomology_zero_of_mono k j
  by_contra! hz
  apply h.not_ge
  apply LinearMap.finrank_le_finrank_of_surjective (f := cohomologyMapBaseLinear k X j 0)
  intro x
  let s := cohomologyZeroBaseLinearEquiv k X E.obj x
  have he := hz s
  rw [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSections_apply,
    ← I.tensorPushforwardSubschemeHom_unit, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.Hom.comp_app] at he
  have hi := (ConcreteCategory.bijective_of_isIso
    ((I.tensorPushforwardSubschemeHom E.obj).app ⊤)).injective
  obtain ⟨a, ha⟩ := (exact_sections (I.shortExact_tensor_toPushforwardSubscheme E.obj)
    ((ρ_ E.obj).inv.app ⊤ s)).mp (hi (he.trans (map_zero _).symm))
  refine ⟨(cohomologyZeroBaseLinearEquiv k X _).symm a, ?_⟩
  apply (cohomologyZeroBaseLinearEquiv k X E.obj).injective
  rw [cohomologyZeroBaseLinearEquiv_naturality, LinearEquiv.apply_symm_apply]
  dsimp only [j]
  rw [I.tensorSheafι_def, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  -- The target of the first arrow is E ⊗ 𝟙. Rewriting the functor map alone
  -- would also transport the section a in its dependent source.
  change (E.obj ◁ I.sheafι).app ⊤ a = _ at ha
  rw [ha]
  exact (ρ_ E.obj).modules_inv_hom_id_app_apply ⊤ s

/-- The difference of Euler characteristics of a vector bundle and its twist by an
ideal sheaf computes the Euler characteristic on the closed subscheme, provided the
cohomology of the restriction vanishes at the truncation degree. -/
theorem eulerCharBelow_sub_tensor_sheaf (E : FiniteLocallyFreeSheaf X) (n : ℕ)
    (hEI : ∀ i < n + 1, 0 < i → FiniteDimensional k (Cohomology (E.obj ⊗ I.sheaf) i))
    (hE : ∀ i < n + 1, FiniteDimensional k (Cohomology E.obj i))
    (hvan : Subsingleton
      (Cohomology ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj n)) :
    eulerCharBelow k X E.obj (n + 1) - eulerCharBelow k X (E.obj ⊗ I.sheaf) (n + 1) =
      eulerCharBelow k I.subscheme
        ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj n := by
  have hExact := I.shortExact_tensor_toPushforwardSubscheme E.obj
  have hvan' := (I.subsingleton_cohomology_tensor_pushforwardSubscheme_iff E n).mpr hvan
  have hδ : cohomologyδBaseLinear k X hExact n (n + 1) rfl = 0 :=
    LinearMap.ext fun x ↦ by rw [hvan'.elim x 0, map_zero, LinearMap.zero_apply]
  -- Display the terms of the mapped sequence for the right unitor and projection formula.
  have h : eulerCharBelow k X (E.obj ⊗ 𝟙_ X.Modules) (n + 1) =
      eulerCharBelow k X (E.obj ⊗ I.sheaf) (n + 1) +
        eulerCharBelow k X (E.obj ⊗ I.pushforwardSubscheme) (n + 1) :=
    eulerCharBelow_eq_add_of_cohomologyδ_eq_zero k hExact n hEI
      (fun i hi ↦ (finiteDimensional_cohomology_congr k (ρ_ E.obj) i).mpr (hE i hi)) hδ
  rw [eulerCharBelow_congr k (ρ_ E.obj) (n + 1),
    I.eulerCharBelow_tensor_pushforwardSubscheme k E (n + 1)] at h
  rw [eulerCharBelow_succ k ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj n,
    Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, add_zero] at h
  omega

/-- The difference of Euler characteristics of a vector bundle and its twist by an
ideal sheaf computes the Euler characteristic on the closed subscheme in the same
degree, provided the cohomology of the twist vanishes at the truncation degree. -/
theorem eulerCharBelow_sub_tensor_sheaf_of_subsingleton (E : FiniteLocallyFreeSheaf X) (n : ℕ)
    (hEI : ∀ i < n, 0 < i → FiniteDimensional k (Cohomology (E.obj ⊗ I.sheaf) i))
    (hE : ∀ i < n, FiniteDimensional k (Cohomology E.obj i))
    (hvan : Subsingleton (Cohomology (E.obj ⊗ I.sheaf) n)) :
    eulerCharBelow k X E.obj n - eulerCharBelow k X (E.obj ⊗ I.sheaf) n =
      eulerCharBelow k I.subscheme
        ((FiniteLocallyFreeSheaf.pullback I.subschemeι).obj E).obj n := by
  -- Display the terms of the mapped sequence for the right unitor and projection formula.
  have h : eulerCharBelow k X (E.obj ⊗ 𝟙_ X.Modules) n =
      eulerCharBelow k X (E.obj ⊗ I.sheaf) n +
        eulerCharBelow k X (E.obj ⊗ I.pushforwardSubscheme) n :=
    eulerCharBelow_eq_add k (I.shortExact_tensor_toPushforwardSubscheme E.obj) n hEI
      (fun i hi ↦ (finiteDimensional_cohomology_congr k (ρ_ E.obj) i).mpr (hE i hi)) hvan
  rw [eulerCharBelow_congr k (ρ_ E.obj) n,
    I.eulerCharBelow_tensor_pushforwardSubscheme k E n] at h
  omega

end AlgebraicGeometry.Scheme.IdealSheafData
