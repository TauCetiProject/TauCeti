/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.Composition
public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup
public import TauCeti.Algebra.Group.Submonoid.Operations
public import TauCeti.Algebra.Lie.Hom

/-!
# Tropical pairings from coordinate isomorphisms

Compatible additive isomorphisms of degrees and tangent vectors give a tropical pairing whose
character map precomposes with the inverse tangent isomorphism. The positive degree functions
may differ; the cutoff modulus is the canonical finite maximum supplied by
`PositiveDegreeMap.ofAddEquiv`.

When the degree isomorphism carries the source allowed monoid onto the target allowed monoid,
the forward and reverse pairings induce inverse Lie homomorphisms and inverse homomorphisms of
completed BCH groups on mutually transported character submodules,
even though their cutoff moduli need not
be inverse functions.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Pairing/Equiv.lean` at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.

## References

* M. Gross and B. Siebert, *From real affine geometry to complex geometry*,
  Ann. of Math. 174 (2011), arXiv:0712.2387v2.
* M. Gross, R. Pandharipande, and B. Siebert, *The tropical vertex*,
  Duke Math. J. 153 (2010), arXiv:0902.0779.
* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(ii), arXiv:1503.06183v5.
-/

public section

noncomputable section

namespace TauCeti.TropicalPairing

open TropicalVertex

section Inverse

variable {R Γ Γ' Λ Λ' : Type*} [AddCommMonoid Γ] [AddCommMonoid Γ']
  [AddCommMonoid Λ] [AddCommMonoid Λ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}

variable [CommRing R] (T : Γ ≃+ Γ') (S : Λ ≃+ Λ')

variable {U : Submodule R (Λ →+ R)} {V : Submodule R (Λ' →+ R)}

variable (hP : d.monoid.map T = e.monoid) (hρ : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n))
variable (hUV : ∀ m ∈ U, m.comp S.symm.toAddMonoidHom ∈ V)

variable (hVU : ∀ m ∈ V, m.comp S.toAddMonoidHom ∈ U)

include hP hρ in
private theorem symm_compat :
    ∀ n ∈ e.monoid, ρ (T.symm n) = S.symm (ρ' n) :=
  T.apply_symm_eq_symm_apply_of_le_map S.toEquiv hP.ge hρ

/-- The reverse coordinate pairing is a left inverse on the character-restricted Lie algebra.
Only the underlying Lie maps agree with the identity; cutoff moduli remain independent. -/
theorem toLieHom_ofSpatialEquiv_symm_comp
    [DecidableEq Γ] [DecidableEq Γ'] :
    ((ofSpatialEquiv (ρ := ρ') (ρ' := ρ)
        (PositiveDegreeMap.ofAddEquiv T.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP).le)
        S.symm (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using symm_compat T S hP hρ)
        V).codRestrictGradedLieHom
      (ofSpatialEquiv_characterMap_mem _ S.symm _ hVU)).toLieHom.comp
      ((ofSpatialEquiv (ρ := ρ) (ρ' := ρ') (PositiveDegreeMap.ofAddEquiv T hP.le) S
        (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ) U).codRestrictGradedLieHom
        (ofSpatialEquiv_characterMap_mem _ S _ hUV)).toLieHom = LieHom.id := by
  rw [← toLieHom_codRestrictGradedLieHom_comp, ← toLieHom_codRestrictGradedLieHom_id]
  apply LieHom.ext
  intro x
  apply Subtype.ext
  rw [GradedLieHom.coe_toLieHom, GradedLieHom.coe_toLieHom, coe_codRestrictGradedLieHom,
    coe_codRestrictGradedLieHom]
  exact LieHom.congr_fun (toLieHom_gradedLieHom_congr _ _ (by intro n; simp)
    (by intro m; ext v; simp)) x

theorem toLieHom_ofSpatialEquiv_comp_symm
    [DecidableEq Γ] [DecidableEq Γ'] :
    ((ofSpatialEquiv (ρ := ρ) (ρ' := ρ') (PositiveDegreeMap.ofAddEquiv T hP.le) S
        (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ) U).codRestrictGradedLieHom
      (ofSpatialEquiv_characterMap_mem _ S _ hUV)).toLieHom.comp
      ((ofSpatialEquiv (ρ := ρ') (ρ' := ρ)
          (PositiveDegreeMap.ofAddEquiv T.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP).le)
          S.symm (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using symm_compat T S hP hρ)
          V).codRestrictGradedLieHom
        (ofSpatialEquiv_characterMap_mem _ S.symm _ hVU)).toLieHom =
      LieHom.id := by
  have h := toLieHom_ofSpatialEquiv_symm_comp T.symm S.symm
      (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP)
      (symm_compat T S hP hρ) hVU hUV
  exact h

/-- Compatible coordinate isomorphisms carrying `d.monoid` onto `e.monoid` induce a Lie algebra
isomorphism on the character-restricted tropical vertex Lie algebras. -/
def lieEquivOfEquiv [DecidableEq Γ] [DecidableEq Γ'] :
    characterSubalgebra (R := R) d ρ U ≃ₗ⁅R⁆ characterSubalgebra (R := R) e ρ' V :=
  LieEquiv.ofLieHoms
    ((ofSpatialEquiv (ρ := ρ) (ρ' := ρ') (PositiveDegreeMap.ofAddEquiv T hP.le) S
        (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ) U).codRestrictGradedLieHom
      (ofSpatialEquiv_characterMap_mem _ S _ hUV)).toLieHom
    ((ofSpatialEquiv (ρ := ρ') (ρ' := ρ)
        (PositiveDegreeMap.ofAddEquiv T.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP).le)
        S.symm (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using symm_compat T S hP hρ)
        V).codRestrictGradedLieHom
      (ofSpatialEquiv_characterMap_mem _ S.symm _ hVU)).toLieHom
    (toLieHom_ofSpatialEquiv_symm_comp T S hP hρ hUV hVU)
    (toLieHom_ofSpatialEquiv_comp_symm T S hP hρ hUV hVU)

/-- The forward Lie isomorphism is the restricted graded Lie map of the coordinate pairing. -/
@[simp]
theorem lieEquivOfEquiv_apply [DecidableEq Γ] [DecidableEq Γ']
    (x : characterSubalgebra (R := R) d ρ U) :
    lieEquivOfEquiv T S hP hρ hUV hVU x =
      ((ofSpatialEquiv (ρ := ρ) (ρ' := ρ') (PositiveDegreeMap.ofAddEquiv T hP.le) S
        (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ) U).codRestrictGradedLieHom
        (ofSpatialEquiv_characterMap_mem _ S _ hUV)) x := by
  rw [lieEquivOfEquiv, LieEquiv.ofLieHoms_apply]
  rw [GradedLieHom.coe_toLieHom]

/-- The inverse Lie isomorphism is the restricted graded Lie homomorphism of the reverse
pairing. -/
@[simp]
theorem lieEquivOfEquiv_symm_apply [DecidableEq Γ] [DecidableEq Γ']
    (y : characterSubalgebra (R := R) e ρ' V) :
    (lieEquivOfEquiv T S hP hρ hUV hVU).symm y =
      ((ofSpatialEquiv (ρ := ρ') (ρ' := ρ)
          (PositiveDegreeMap.ofAddEquiv T.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP).le)
          S.symm (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using symm_compat T S hP hρ)
          V).codRestrictGradedLieHom
        (ofSpatialEquiv_characterMap_mem _ S.symm _ hVU)) y := by
  rw [lieEquivOfEquiv, LieEquiv.symm_ofLieHoms, LieEquiv.ofLieHoms_apply]
  rw [GradedLieHom.coe_toLieHom]

open scoped TropicalVertex

variable [Algebra ℚ R] [DecidableEq Γ] [DecidableEq Γ']

/-- The reverse coordinate map is a left inverse of the forward map after completion, even
for different degree functions and noninverse cutoff moduli. -/
theorem completedMap_ofSpatialEquiv_symm_comp :
    ((ofSpatialEquiv (ρ := ρ') (ρ' := ρ)
        (PositiveDegreeMap.ofAddEquiv T.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP).le)
        S.symm (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using symm_compat T S hP hρ)
        V).codRestrictGradedLieHom
      (ofSpatialEquiv_characterMap_mem _ S.symm _ hVU)).completedMap.comp
      ((ofSpatialEquiv (ρ := ρ) (ρ' := ρ') (PositiveDegreeMap.ofAddEquiv T hP.le) S
        (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ) U).codRestrictGradedLieHom
        (ofSpatialEquiv_characterMap_mem _ S _ hUV)).completedMap =
      MonoidHom.id (d.completedBCHGroup (restrictedGrading (R := R) d ρ U)) := by
  rw [← GradedLieHom.completedMap_comp]
  exact (GradedLieHom.completedMap_congr _
    (GradedLieHom.id (restrictedGrading (R := R) d ρ U))
    (LieHom.congr_fun (by rw [GradedLieHom.toLieHom_comp, GradedLieHom.toLieHom_id,
      toLieHom_ofSpatialEquiv_symm_comp T S hP hρ hUV hVU]))).trans
    GradedLieHom.completedMap_id

theorem completedMap_ofSpatialEquiv_comp_symm :
    ((ofSpatialEquiv (ρ := ρ) (ρ' := ρ') (PositiveDegreeMap.ofAddEquiv T hP.le) S
        (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ) U).codRestrictGradedLieHom
      (ofSpatialEquiv_characterMap_mem _ S _ hUV)).completedMap.comp
      ((ofSpatialEquiv (ρ := ρ') (ρ' := ρ)
          (PositiveDegreeMap.ofAddEquiv T.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP).le)
          S.symm (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using symm_compat T S hP hρ)
          V).codRestrictGradedLieHom
        (ofSpatialEquiv_characterMap_mem _ S.symm _ hVU)).completedMap =
      MonoidHom.id (e.completedBCHGroup (restrictedGrading (R := R) e ρ' V)) := by
  have h := completedMap_ofSpatialEquiv_symm_comp T.symm S.symm
      (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP)
      (symm_compat T S hP hρ) hVU hUV
  exact h

/-- Coordinate isomorphisms carrying `d.monoid` onto `e.monoid` identify the completed tropical
vertex groups on mutually transported character submodules. -/
def completedEquivOfEquiv :
    d.completedBCHGroup (restrictedGrading (R := R) d ρ U) ≃*
      e.completedBCHGroup (restrictedGrading (R := R) e ρ' V) :=
  ((ofSpatialEquiv (ρ := ρ) (ρ' := ρ') (PositiveDegreeMap.ofAddEquiv T hP.le) S
        (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ) U).codRestrictGradedLieHom
    (ofSpatialEquiv_characterMap_mem _ S _ hUV)).completedMap.toMulEquiv
    ((ofSpatialEquiv (ρ := ρ') (ρ' := ρ)
        (PositiveDegreeMap.ofAddEquiv T.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP).le)
        S.symm (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using symm_compat T S hP hρ)
        V).codRestrictGradedLieHom
      (ofSpatialEquiv_characterMap_mem _ S.symm _ hVU)).completedMap
    (completedMap_ofSpatialEquiv_symm_comp T S hP hρ hUV hVU)
    (completedMap_ofSpatialEquiv_comp_symm T S hP hρ hUV hVU)

/-- The forward coordinate group isomorphism is the pairing's completed map. -/
@[simp]
theorem completedEquivOfEquiv_apply
    (g : d.completedBCHGroup (restrictedGrading (R := R) d ρ U)) :
    completedEquivOfEquiv T S hP hρ hUV hVU g =
      ((ofSpatialEquiv (ρ := ρ) (ρ' := ρ') (PositiveDegreeMap.ofAddEquiv T hP.le) S
        (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ) U).codRestrictGradedLieHom
        (ofSpatialEquiv_characterMap_mem _ S _ hUV)).completedMap g := (rfl)

/-- The inverse coordinate group isomorphism uses the reverse pairing and its own cutoff
modulus. -/
@[simp]
theorem completedEquivOfEquiv_symm_apply
    (g : e.completedBCHGroup (restrictedGrading (R := R) e ρ' V)) :
    (completedEquivOfEquiv T S hP hρ hUV hVU).symm g =
      ((ofSpatialEquiv (ρ := ρ') (ρ' := ρ)
          (PositiveDegreeMap.ofAddEquiv T.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP).le)
          S.symm (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using symm_compat T S hP hρ)
          V).codRestrictGradedLieHom
        (ofSpatialEquiv_characterMap_mem _ S.symm _ hVU)).completedMap g := (rfl)

end Inverse

end TauCeti.TropicalPairing
