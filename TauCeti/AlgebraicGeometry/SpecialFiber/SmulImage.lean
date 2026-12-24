/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.Modules.SmulImage
public import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
import TauCeti.RingTheory.Flat.Ideal

/-!
# Multiples by socle elements of the base and the special fibre

Let `X` be a scheme over a local ring `(R, 𝔪)` with special fibre `i : X_s ⟶ X`, let `r` be a
nonzero element of `R` with `𝔪 r = 0`, and let `M` be a quasi-coherent sheaf on `X` that is flat
over `R`. Then `rM`, the kernel of `M ⟶ M/rM`, is the pushforward of the restriction of `M` to the
special fibre: `rM ≅ i_* i^* M` (`AlgebraicGeometry.Scheme.Modules.specialFiberSmulImageIso`).
This is `AlgebraicGeometry.Scheme.Modules.smulImageIso` applied to `i`, once its two hypotheses are
checked: `TauCeti.ker_specialFiberι_ideal_le_annihilator` and
`AlgebraicGeometry.Scheme.Modules.torsionBy_le_ker_specialFiberι_ideal_smul_top`.

Over an Artinian local ring, every element of the last nonzero power of `𝔪` is annihilated by `𝔪`,
so every nonzero such element is a valid `r`. For a line bundle `L` on `X` with `X` flat over `R`
(so that `L` is flat over `R`), the obstruction to lifting a trivialization of `L/rL` to `L` lies
in `H¹(X, rL)`, which is therefore the first cohomology of `L` restricted to the special fibre.
This is the cohomological input of the infinitesimal step of the theorem of the cube.

## Main results

* `TauCeti.ker_specialFiberι_ideal_le_annihilator`: if `𝔪 r = 0`, the ideal sheaf of the special
  fibre kills the pullback of `r`.
* `AlgebraicGeometry.Scheme.Modules.torsionBy_le_ker_specialFiberι_ideal_smul_top`: if `r ≠ 0`
  and `M` is flat over `R`, the sections of `M` over an affine open killed by `r` lie in `𝔪 M`.
* `AlgebraicGeometry.Scheme.Modules.specialFiberSmulImageIso`: the isomorphism `rM ≅ i_* i^* M`;
  by `factorThruImage_globalSectionsSmul_comp_specialFiberSmulImageIso_hom`, it sends `r s` to the
  restriction of `s` to the special fibre.

## References

* D. Mumford, *Abelian varieties*, §10, proof of the theorem of the cube.
* The Stacks Project, Lemma 0BF3 and Theorem 0BF4.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {r : R}

namespace TauCeti

/-- If the maximal ideal of the local ring `R` kills `r`, then over every affine open the ideal of
the special fibre kills the pullback of `r`. -/
theorem ker_specialFiberι_ideal_le_annihilator (hr : maximalIdeal R ≤ (Ideal.span {r}).annihilator)
    (U : X.affineOpens) :
    (specialFiberι R (X ↘ Spec (.of R))).ker.ideal U ≤
      (Ideal.span {(X.presheaf.map U.val.leTop.op
        (Scheme.Modules.baseRingToGlobalSections R X r))}).annihilator := by
  rw [ker_specialFiberι, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map,
    Ideal.map_le_iff_le_comap]
  intro a ha
  have har : a * r = 0 := (Submodule.mem_annihilator_span_singleton _ _).mp (hr ha)
  rw [Ideal.mem_comap, Submodule.mem_annihilator_span_singleton, smul_eq_mul,
    Scheme.Modules.baseRingToGlobalSections_apply]
  have h := congrArg (fun x ↦ X.presheaf.map U.val.leTop.op
    ((X ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv x))) har
  simp only [map_mul, map_zero] at h
  exact h

end TauCeti

namespace AlgebraicGeometry.Scheme.Modules

/-- Let `M` be a quasi-coherent sheaf on a scheme over the local ring `R`, flat over `R`, and
`r ≠ 0` in `R`. Over every affine open, a section of `M` killed by the pullback of `r` lies in
`I · M`, for `I` the ideal of the special fibre. -/
theorem torsionBy_le_ker_specialFiberι_ideal_smul_top (M : X.Modules) [M.IsQuasicoherent]
    (hr : r ≠ 0) (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) (U : X.affineOpens) :
    Submodule.torsionBy Γ(X, U) Γ(M, U)
        (X.presheaf.map U.val.leTop.op (baseRingToGlobalSections R X r)) ≤
      (TauCeti.specialFiberι R (X ↘ Spec (.of R))).ker.ideal U • ⊤ := by
  have : Module.Flat R Γ(M, U) := flat_sections_of_flat_stalk R M U.property fun x ↦ hM x
  -- The annihilator of `r ≠ 0` is a proper ideal, so it lies in the maximal ideal.
  have hann : (Ideal.span {r}).annihilator ≤ maximalIdeal R :=
    IsLocalRing.le_maximalIdeal (by
      rwa [Ne, Submodule.annihilator_eq_top_iff, Ideal.span_singleton_eq_bot])
  intro s hs
  have hs' : s ∈ Submodule.torsionBy R Γ(M, U) r :=
    (Submodule.mem_torsionBy_iff _ _).mpr
      ((base_smul_sections R M U r s).trans ((Submodule.mem_torsionBy_iff _ _).mp hs))
  rw [Module.Flat.torsionBy_eq_annihilator_smul_top] at hs'
  refine Submodule.smul_induction_on hs' (fun a ha t _ ↦ ?_) fun _ _ ↦ add_mem
  rw [base_smul_sections, baseRingToGlobalSections_apply]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [TauCeti.ker_specialFiberι, IdealSheafData.ofIdealTop_ideal]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (hann ha))

variable (M : X.Modules) [M.IsQuasicoherent]

/-- **Multiples by a socle element as modules on the special fibre.** Let `i` be the inclusion of
the special fibre, `r ≠ 0` an element of the local ring `R` killed by its maximal ideal, and `M` a
quasi-coherent sheaf flat over `R`. Then `rM ≅ i_* i^* M`. Here `rM` is the abelian image of
multiplication by `r`. -/
def specialFiberSmulImageIso (hr : maximalIdeal R ≤ (Ideal.span {r}).annihilator) (hr0 : r ≠ 0)
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) :
    Abelian.image (M.globalSectionsSmul (baseRingToGlobalSections R X r)) ≅
      (pushforward (TauCeti.specialFiberι R (X ↘ Spec (.of R)))).obj
        ((pullback (TauCeti.specialFiberι R (X ↘ Spec (.of R)))).obj M) :=
  have := TauCeti.isClosedImmersion_specialFiberι R (X ↘ Spec (.of R))
  smulImageIso _ (TauCeti.ker_specialFiberι_ideal_le_annihilator hr)
    (torsionBy_le_ker_specialFiberι_ideal_smul_top M hr0 hM)

/-- The isomorphism `rM ≅ i_* i^* M` sends `r s` to the restriction of `s` to the special
fibre. -/
@[reassoc (attr := simp)]
theorem factorThruImage_globalSectionsSmul_comp_specialFiberSmulImageIso_hom
    (hr : maximalIdeal R ≤ (Ideal.span {r}).annihilator) (hr0 : r ≠ 0)
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) :
    Abelian.factorThruImage (M.globalSectionsSmul (baseRingToGlobalSections R X r)) ≫
        (specialFiberSmulImageIso M hr hr0 hM).hom =
      (pullbackPushforwardAdjunction (TauCeti.specialFiberι R (X ↘ Spec (.of R)))).unit.app M :=
  have := TauCeti.isClosedImmersion_specialFiberι R (X ↘ Spec (.of R))
  factorThruImage_globalSectionsSmul_comp_smulImageIso_hom _ _ _

/-- The inverse of `rM ≅ i_* i^* M` sends the restriction of `s` to the special fibre to `r s`. -/
@[reassoc (attr := simp)]
theorem unit_app_comp_specialFiberSmulImageIso_inv
    (hr : maximalIdeal R ≤ (Ideal.span {r}).annihilator) (hr0 : r ≠ 0)
    (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x)) :
    (pullbackPushforwardAdjunction (TauCeti.specialFiberι R (X ↘ Spec (.of R)))).unit.app M ≫
        (specialFiberSmulImageIso M hr hr0 hM).inv =
      Abelian.factorThruImage (M.globalSectionsSmul (baseRingToGlobalSections R X r)) :=
  have := TauCeti.isClosedImmersion_specialFiberι R (X ↘ Spec (.of R))
  unit_app_comp_smulImageIso_inv _ _ _

end AlgebraicGeometry.Scheme.Modules
