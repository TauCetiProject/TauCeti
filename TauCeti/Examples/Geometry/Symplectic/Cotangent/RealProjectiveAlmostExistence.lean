/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Orientation
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.HomotopyGroup
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Thom

import Mathlib.Algebra.Field.ZMod
import TauCeti.AlgebraicTopology.Singular.Coefficients.PrimeField
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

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

* **`ℝPᴺ` is not orientable**: it has no homological orientation
  (`TauCeti.Examples.RealProjectiveAlmostExistence.isEmpty_homologicalOrientation`).
* **Squaring is not surjective on `π_N(ℝPᴺ) ≅ ℤ`** for `N ≥ 2`
  (`TauCeti.Examples.RealProjectiveAlmostExistence.not_surjective_sq_homotopyGroup`), read off
  the antipodal model `TauCeti.RealProjectiveSpace` of `ℝPᴺ`.
* **The mod-two degree is nonzero** as soon as `π ∘ φ` has a continuous right inverse
  (`TauCeti.Examples.RealProjectiveAlmostExistence.map_proj_comp_ne_zero_of_comp_eq_id`), since
  `H_N(ℝPᴺ; ℤ/2) ≅ ℤ/2` is not zero. In particular it holds for `S = ℝPᴺ` and every section `φ`
  of `T*ℝPᴺ`, such as the zero section or the graph of a one-form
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

/-- **`ℝPᴺ` is not orientable** for `N` even and positive, with its dimension written as the rank
of its model space, as in Theorem C. -/
theorem isEmpty_homologicalOrientation (hN : Even N) (hN0 : N ≠ 0) :
    IsEmpty (HomologicalOrientation (ℙ ℝ (Fin (N + 1) → ℝ)) (Fin N → ℝ)
      (Module.finrank ℝ (Fin N → ℝ))) := by
  rw [Module.finrank_fin_fun]
  exact RealProjectiveSpace.isEmpty_homologicalOrientation_projectivization_of_even hN hN0

/-- **Squaring is not surjective on `π_N(ℝPᴺ)`** for `N ≥ 2`, since `π_N(ℝPᴺ) ≅ ℤ`: `ℝPᴺ` is not a
`ℤ/2`-`K(π, 1)`. -/
theorem not_surjective_sq_homotopyGroup (n : ℕ) (q : ℙ ℝ (Fin (n + 2 + 1) → ℝ)) :
    ¬ Function.Surjective fun a : π_ (n + 2) (ℙ ℝ (Fin (n + 2 + 1) → ℝ)) q ↦ a ^ 2 := by
  intro h
  let e := RealProjectiveSpace.homeomorphProjectivization (n + 2)
  obtain ⟨φ⟩ := nonempty_homotopyGroupMulEquiv_of_homotopyEquiv (N := Fin (n + 2))
    e.toHomotopyEquiv (e.symm q) q
  refine RealProjectiveSpace.not_surjective_pow_homotopyGroup n (e.symm q) (d := 2) (by decide)
    fun a ↦ ?_
  obtain ⟨b, hb⟩ := h (φ a)
  exact ⟨φ.symm b, by simp only [← map_pow, hb, MulEquiv.symm_apply_apply]⟩

/-- `H_N(ℝPᴺ; ℤ/2)`, with coefficients in the integer module `ℤ/2`, is not zero. -/
theorem not_isZero_singularHomology_zmod_two :
    ¬ IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) (Module.finrank ℝ (Fin N → ℝ))).obj
      (ModuleCat.of ℤ (ZMod 2))).obj (TopCat.of (ℙ ℝ (Fin (N + 1) → ℝ)))) := by
  rw [Module.finrank_fin_fun,
    Iso.isZero_iff (((singularHomologyFunctor (ModuleCat.{0} ℤ) N).mapIso
      (AddEquiv.ulift.{0, 0} (α := ZMod 2)).toIntLinearEquiv.toModuleIso).app _).symm,
    TopCat.isZero_singularHomology_zmod_iff_of_ringEquiv _ 2 (RingEquiv.refl (ZMod 2)) N]
  intro hZ
  have h := RealProjectiveSpace.finrank_singularHomology_projectivization_of_two_eq_zero
    (N := N) (R := ZMod 2) (by decide) N
  rw [ModuleCat.finrank_eq_zero_of_isZero hZ] at h
  simp at h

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
  apply not_isZero_singularHomology_zmod_two (N := N)
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← TopCat.ofHom_id, ← hj,
    TopCat.ofHom_comp, Functor.map_comp, h, comp_zero]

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
  exact (Iso.isZero_iff
    (RealProjectiveSpace.singularHomologyProjectivizationIso (R := ℤ) (N := N) N)).1
      (RealProjectiveSpace.isZero_singularHomology_of_even ℤ
        (isRegular_iff_ne_zero.2 two_ne_zero).right hN hN0) |>.eq_of_tgt _ _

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
  rw [map_add, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, ← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
    show ContinuousMap.comp _ ⟨Sum.inl, continuous_inl⟩ = .id _ from ContinuousMap.ext hφl,
    show ContinuousMap.comp _ ⟨Sum.inr, continuous_inr⟩ = .id _ from ContinuousMap.ext hφr,
    TopCat.ofHom_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply, ← two_zsmul]
  exact TopCat.zsmul_eq_zero_singularHomology_of_forall_zsmul_eq_zero
    (fun a : ZMod 2 ↦ by rw [two_zsmul]; exact CharTwo.add_self_eq_zero a) _ _ x

end Examples.RealProjectiveAlmostExistence

end TauCeti
