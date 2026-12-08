/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Orientation
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.HomotopyGroup

import TauCeti.Algebra.Category.ModuleCat.Annihilated
import TauCeti.AlgebraicTopology.Singular.Basic

/-!
# The hypotheses of Theorem C on even-dimensional real projective spaces

Theorem C of Barraud, Damian, Humilière and Oancea (the case of their Theorem 5.15 where the base
is not a `ℤ/2`-`K(π, 1)`) concerns a closed connected non-orientable manifold `Q` of dimension
`N`, a closed manifold `S` and a continuous map `φ : S → T*Q`. Suppose that squaring is not
surjective on some `π_ℓ(Q)`, `ℓ ≥ 2`, and that `π ∘ φ : S → Q` induces a nonzero map
`H_N(S; ℤ/2) → H_N(Q; ℤ/2)`. Then every regular level of a proper function on `T*Q` that bounds
a domain containing `φ(S)` has the contractible almost existence property.

This file checks the three hypotheses on `Q` and `φ` for `Q = ℝPᴺ = ℙ ℝ (Fin (N + 1) → ℝ)`, `N`
even and positive, in the form in which Theorem C states them on Tau Ceti's carriers: singular
homology with coefficients in the integer module `ℤ/2`, in the degree
`Module.finrank ℝ (Fin N → ℝ)`.

* **`ℝPᴺ` is not orientable**: it has no homological orientation, by
  `TauCeti.RealProjectiveSpace.isEmpty_homologicalOrientation_projectivization_of_even`, checked
  by an `example` below.
* **Squaring is not surjective on `π_N(ℝPᴺ) ≅ ℤ`** for `N ≥ 2`: this is the case `d = 2` of
  `TauCeti.RealProjectiveSpace.not_surjective_pow_homotopyGroup_projectivization`, checked by an
  `example` below.
* **The mod-two degree is nonzero** as soon as `π ∘ φ` has a continuous right inverse
  (`TauCeti.Examples.RealProjectiveAlmostExistence.map_proj_comp_ne_zero_of_comp_eq_id`), since
  `H_N(ℝPᴺ; ℤ/2) ≅ ℤ/2` is not zero (by
  `TauCeti.RealProjectiveSpace.not_isZero_singularHomology_projectivization_zmod_two`). In
  particular it holds for `S = ℝPᴺ` and every section `φ` of `T*ℝPᴺ`, such as the zero section or
  the graph of a one-form
  (`TauCeti.Examples.RealProjectiveAlmostExistence.map_proj_comp_ne_zero_of_proj_eq`). So every
  bounded domain of `T*ℝPᴺ` containing the zero section is in the scope of Theorem C.

The degree has to be read mod two: `H_N(ℝPᴺ; ℤ) = 0`, so `π ∘ φ` induces the zero map on
`H_N(-; ℤ)` for every `φ`
(`TauCeti.Examples.RealProjectiveAlmostExistence.map_proj_comp_eq_zero_int`), and no integral
degree hypothesis can hold.

A disconnected `S` shows that the hypothesis is the nonvanishing of the induced map rather than a
total mod-two degree. For `S = ℝPᴺ ⊔ ℝPᴺ` and `φ` a section of `T*ℝPᴺ` on each component, the
induced map `H_N(S; ℤ/2) = (ℤ/2)² → ℤ/2` is `(a, b) ↦ a + b`. It is nonzero
(`TauCeti.Examples.RealProjectiveAlmostExistence.map_proj_comp_sum_ne_zero`), while the sum of the
images of a class under the two inclusions goes to `x + x = 0`
(`TauCeti.Examples.RealProjectiveAlmostExistence.map_proj_comp_sum_add_eq_zero`): the total
mod-two degree is `1 + 1 = 0`. Theorem C still applies, through either component.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorems C and 5.15.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Example 2.42 and
  Proposition 4.48.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Bundle
open scoped LinearAlgebra.Projectivization Manifold Topology

namespace TauCeti

namespace Examples.RealProjectiveAlmostExistence

variable {N : ℕ}

/-! ### The hypotheses on `ℝPᴺ` -/

-- `ℝPᴺ` is not orientable for `N` even and positive, with its dimension written as the rank of
-- its model space, as in Theorem C.
example (hN : Even N) (hN0 : N ≠ 0) :
    IsEmpty (HomologicalOrientation (ℙ ℝ (Fin (N + 1) → ℝ)) (Fin N → ℝ)
      (Module.finrank ℝ (Fin N → ℝ))) := by
  rw [Module.finrank_fin_fun]
  exact RealProjectiveSpace.isEmpty_homologicalOrientation_projectivization_of_even hN hN0

-- Squaring is not surjective on `π_N(ℝPᴺ) ≅ ℤ` for `N ≥ 2`: `ℝPᴺ` is not a `ℤ/2`-`K(π, 1)`.
example (n : ℕ) (q : ℙ ℝ (Fin (n + 2 + 1) → ℝ)) :
    ¬ Function.Surjective fun a : π_ (n + 2) (ℙ ℝ (Fin (n + 2 + 1) → ℝ)) q ↦ a ^ 2 :=
  RealProjectiveSpace.not_surjective_pow_homotopyGroup_projectivization n q (by decide)

/-- **The mod-two degree hypothesis of Theorem C** holds for `φ : S → T*ℝPᴺ` as soon as
`π ∘ φ : S → ℝPᴺ` has a continuous right inverse `j`, since `H_N(ℝPᴺ; ℤ/2)` is not zero. -/
theorem map_proj_comp_ne_zero_of_comp_eq_id {S : Type} [TopologicalSpace S]
    (φ : C(S, CotangentBundle 𝓘(ℝ, Fin N → ℝ) (ℙ ℝ (Fin (N + 1) → ℝ))))
    (j : C(ℙ ℝ (Fin (N + 1) → ℝ), S))
    (hj : (ContinuousMap.comp ⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ φ).comp j =
      .id _) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (Module.finrank ℝ (Fin N → ℝ))).obj
      (ModuleCat.of ℤ (ZMod 2))).map (TopCat.ofHom
        ((⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
          C(CotangentBundle 𝓘(ℝ, Fin N → ℝ) (ℙ ℝ (Fin (N + 1) → ℝ)),
            ℙ ℝ (Fin (N + 1) → ℝ))).comp φ)) ≠ 0 := by
  intro h
  -- `j` makes `ℝPᴺ` a retract of `S`, and so `H_N(ℝPᴺ; ℤ/2)` a retract of `H_N(S; ℤ/2)`
  have hid := (Retract.map ⟨TopCat.ofHom j,
    TopCat.ofHom (ContinuousMap.comp ⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ φ),
    by rw [← TopCat.ofHom_comp, hj, TopCat.ofHom_id]⟩
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (Module.finrank ℝ (Fin N → ℝ))).obj
      (ModuleCat.of ℤ (ZMod 2)))).retract
  rw [Retract.map_i, Retract.map_r, Module.finrank_fin_fun] at hid
  rw [Module.finrank_fin_fun] at h
  apply RealProjectiveSpace.not_isZero_singularHomology_projectivization_zmod_two (N := N)
  rw [IsZero.iff_id_eq_zero, ← hid, h, comp_zero]

/-- **The mod-two degree hypothesis of Theorem C for sections.** If `φ : ℝPᴺ → T*ℝPᴺ` is a
section of the bundle projection, such as the zero section or the graph of a one-form, then
`π ∘ φ` is nonzero on `H_N(-; ℤ/2)`. -/
theorem map_proj_comp_ne_zero_of_proj_eq
    (φ : C(ℙ ℝ (Fin (N + 1) → ℝ), CotangentBundle 𝓘(ℝ, Fin N → ℝ) (ℙ ℝ (Fin (N + 1) → ℝ))))
    (hφ : ∀ x, (φ x).proj = x) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (Module.finrank ℝ (Fin N → ℝ))).obj
      (ModuleCat.of ℤ (ZMod 2))).map (TopCat.ofHom
        ((⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
          C(CotangentBundle 𝓘(ℝ, Fin N → ℝ) (ℙ ℝ (Fin (N + 1) → ℝ)),
            ℙ ℝ (Fin (N + 1) → ℝ))).comp φ)) ≠ 0 :=
  map_proj_comp_ne_zero_of_comp_eq_id φ (.id _) (ContinuousMap.ext hφ)

-- The zero section of `T*ℝPᴺ` satisfies the mod-two degree hypothesis of Theorem C.
example :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (Module.finrank ℝ (Fin N → ℝ))).obj
      (ModuleCat.of ℤ (ZMod 2))).map (TopCat.ofHom
        ((⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
          C(CotangentBundle 𝓘(ℝ, Fin N → ℝ) (ℙ ℝ (Fin (N + 1) → ℝ)),
            ℙ ℝ (Fin (N + 1) → ℝ))).comp
          ⟨zeroSection _ _,
            (contMDiff_zeroSection ℝ _ (n := 0) (IB := 𝓘(ℝ, Fin N → ℝ))).continuous⟩)) ≠ 0 :=
  map_proj_comp_ne_zero_of_proj_eq _ fun _ ↦ rfl

/-- **The degree has to be read mod two.** With integral coefficients `H_N(ℝPᴺ; ℤ) = 0` for `N`
even and positive, so every `π ∘ φ` induces the zero map on `H_N(-; ℤ)`. -/
theorem map_proj_comp_eq_zero_int (hN : Even N) (hN0 : N ≠ 0) {S : Type} [TopologicalSpace S]
    (φ : C(S, CotangentBundle 𝓘(ℝ, Fin N → ℝ) (ℙ ℝ (Fin (N + 1) → ℝ)))) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (Module.finrank ℝ (Fin N → ℝ))).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom
        ((⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
          C(CotangentBundle 𝓘(ℝ, Fin N → ℝ) (ℙ ℝ (Fin (N + 1) → ℝ)),
            ℙ ℝ (Fin (N + 1) → ℝ))).comp φ)) = 0 := by
  rw [Module.finrank_fin_fun]
  exact (RealProjectiveSpace.isZero_singularHomology_projectivization_of_even ℤ
    (isRegular_iff_ne_zero.2 two_ne_zero).right hN hN0).eq_of_tgt _ _

/-! ### Two copies of `ℝPᴺ` -/

/-- **Disconnected `S` in Theorem C.** For `S = ℝPᴺ ⊔ ℝPᴺ` and `φ : S → T*ℝPᴺ` a section of the
bundle projection on the first component, `π ∘ φ` is nonzero on `H_N(-; ℤ/2)`. -/
theorem map_proj_comp_sum_ne_zero
    (φ : C(ℙ ℝ (Fin (N + 1) → ℝ) ⊕ ℙ ℝ (Fin (N + 1) → ℝ),
      CotangentBundle 𝓘(ℝ, Fin N → ℝ) (ℙ ℝ (Fin (N + 1) → ℝ))))
    (hφ : ∀ x, (φ (.inl x)).proj = x) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (Module.finrank ℝ (Fin N → ℝ))).obj
      (ModuleCat.of ℤ (ZMod 2))).map (TopCat.ofHom
        ((⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
          C(CotangentBundle 𝓘(ℝ, Fin N → ℝ) (ℙ ℝ (Fin (N + 1) → ℝ)),
            ℙ ℝ (Fin (N + 1) → ℝ))).comp φ)) ≠ 0 :=
  map_proj_comp_ne_zero_of_comp_eq_id φ ⟨Sum.inl, continuous_inl⟩ (ContinuousMap.ext hφ)

/-- **The total mod-two degree of `ℝPᴺ ⊔ ℝPᴺ → ℝPᴺ` is `1 + 1 = 0`.** For `φ` a section of the
bundle projection on both components, `π ∘ φ` sends the sum of the images of a class `x` of
`H_N(ℝPᴺ; ℤ/2)` under the two inclusions to `x + x = 0`, although it is nonzero
(`map_proj_comp_sum_ne_zero`). -/
theorem map_proj_comp_sum_add_eq_zero
    (φ : C(ℙ ℝ (Fin (N + 1) → ℝ) ⊕ ℙ ℝ (Fin (N + 1) → ℝ),
      CotangentBundle 𝓘(ℝ, Fin N → ℝ) (ℙ ℝ (Fin (N + 1) → ℝ))))
    (hφl : ∀ x, (φ (.inl x)).proj = x) (hφr : ∀ x, (φ (.inr x)).proj = x)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (Module.finrank ℝ (Fin N → ℝ))).obj
      (ModuleCat.of ℤ (ZMod 2))).obj (TopCat.of (ℙ ℝ (Fin (N + 1) → ℝ)))) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (Module.finrank ℝ (Fin N → ℝ))).obj
        (ModuleCat.of ℤ (ZMod 2))).map (TopCat.ofHom
          ((⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
            C(CotangentBundle 𝓘(ℝ, Fin N → ℝ) (ℙ ℝ (Fin (N + 1) → ℝ)),
              ℙ ℝ (Fin (N + 1) → ℝ))).comp φ))
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (Module.finrank ℝ (Fin N → ℝ))).obj
          (ModuleCat.of ℤ (ZMod 2))).map (TopCat.ofHom ⟨Sum.inl, continuous_inl⟩) x +
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (Module.finrank ℝ (Fin N → ℝ))).obj
          (ModuleCat.of ℤ (ZMod 2))).map (TopCat.ofHom ⟨Sum.inr, continuous_inr⟩) x) = 0 := by
  -- each inclusion makes `ℝPᴺ` a retract of `ℝPᴺ ⊔ ℝPᴺ`, with retraction `π ∘ φ`
  have hl := (Retract.map ⟨TopCat.ofHom ⟨Sum.inl, continuous_inl⟩,
    TopCat.ofHom (ContinuousMap.comp ⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ φ),
    by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_id]; exact congrArg _ (ContinuousMap.ext hφl)⟩
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (Module.finrank ℝ (Fin N → ℝ))).obj
      (ModuleCat.of ℤ (ZMod 2)))).retract
  have hr := (Retract.map ⟨TopCat.ofHom ⟨Sum.inr, continuous_inr⟩,
    TopCat.ofHom (ContinuousMap.comp ⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ φ),
    by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_id]; exact congrArg _ (ContinuousMap.ext hφr)⟩
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) (Module.finrank ℝ (Fin N → ℝ))).obj
      (ModuleCat.of ℤ (ZMod 2)))).retract
  rw [Retract.map_i, Retract.map_r] at hl hr
  rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hl, hr,
    ConcreteCategory.id_apply, ← two_nsmul]
  -- `2` kills `ℤ/2`, so it kills `H_N(ℝPᴺ; ℤ/2)` since homology is additive in the coefficients
  refine (ModuleCat.prop_isKilledBy_iff 2 _).1 ((ObjectProperty.prop_isKilledBy_functor_iff _ _).1
    (ObjectProperty.isKilledBy_le_inverseImage (singularHomologyFunctor (ModuleCat.{0} ℤ) _) 2 _
      ((ModuleCat.prop_isKilledBy_iff 2 _).2 fun a : ZMod 2 ↦ ?_)) _) x
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero a

end Examples.RealProjectiveAlmostExistence

end TauCeti
