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

section Forward

variable (hP : d.monoid.map T ≤ e.monoid) (hρ : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n))
variable (hUV : ∀ m ∈ U, m.comp S.symm.toAddMonoidHom ∈ V)

include hUV in
theorem ofSpatialEquiv_characterMap_mem (m : U) :
    (ofSpatialEquiv (ρ := ρ) (ρ' := ρ') (PositiveDegreeMap.ofAddEquiv T hP) S
      (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ) U).characterMap m ∈ V := by
  have he : (ofSpatialEquiv (ρ := ρ) (ρ' := ρ') (PositiveDegreeMap.ofAddEquiv T hP) S
      (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ) U).characterMap m =
      m.val.comp S.symm.toAddMonoidHom := by ext; simp
  rw [he]
  exact hUV m.val m.property

/-- The graded Lie homomorphism in the forward coordinates, on compatible submodules. -/
def ofEquivGradedLieHom [DecidableEq Γ] :
    GradedLieHom (ofSpatialEquiv (ρ := ρ) (ρ' := ρ')
        (PositiveDegreeMap.ofAddEquiv T hP) S
        (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ)
        U).degreeMap
      (restrictedGrading (R := R) d ρ U) (restrictedGrading (R := R) e ρ' V) :=
  (ofSpatialEquiv (ρ := ρ) (ρ' := ρ')
        (PositiveDegreeMap.ofAddEquiv T hP) S
        (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ)
        U).codRestrictGradedLieHom
    (ofSpatialEquiv_characterMap_mem T S hP hρ hUV)

/-- The forward map forgets to the graded map of the coordinate pairing. -/
@[simp] theorem coe_ofEquivGradedLieHom [DecidableEq Γ]
    (x : characterSubalgebra d ρ U) :
    (ofEquivGradedLieHom T S hP hρ hUV x).val =
      (ofSpatialEquiv (ρ := ρ) (ρ' := ρ')
        (PositiveDegreeMap.ofAddEquiv T hP) S
        (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ)
        U).gradedLieHom x := by
  rw [ofEquivGradedLieHom, coe_codRestrictGradedLieHom]

/-- Forward coordinates transport a restricted single field to the image degree. -/
@[simp] theorem ofEquivGradedLieHom_restrictedSingle [DecidableEq Γ] (n : Γ)
    (m : restrictedCharacters d ρ U n) :
    ofEquivGradedLieHom T S hP hρ hUV (restrictedSingle d ρ U n m) =
      let p := ofSpatialEquiv (ρ := ρ) (ρ' := ρ')
        (PositiveDegreeMap.ofAddEquiv T hP) S
        (by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ)
        U
      restrictedSingle e ρ' V (p.degreeMap n)
        ⟨p.mapCharacter n m, (mem_restrictedCharacters e ρ' V).mpr (by
          rw [coe_mapCharacter]
          exact ofSpatialEquiv_characterMap_mem T S hP hρ hUV _)⟩ := by
  rw [ofEquivGradedLieHom, codRestrictGradedLieHom_restrictedSingle]

end Forward

variable (hP : d.monoid.map T = e.monoid) (hρ : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n))
variable (hUV : ∀ m ∈ U, m.comp S.symm.toAddMonoidHom ∈ V)

variable (hVU : ∀ m ∈ V, m.comp S.toAddMonoidHom ∈ U)

/-- The reverse graded map uses the cutoff associated with the inverse coordinates. -/
abbrev ofEquivSymmGradedLieHom [DecidableEq Γ'] :
    GradedLieHom (ofSpatialEquiv (ρ := ρ') (ρ' := ρ)
        (PositiveDegreeMap.ofAddEquiv T.symm
          (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP).le) S.symm
        (by
          simp only [PositiveDegreeMap.ofAddEquiv_apply]
          exact T.apply_symm_eq_symm_apply_of_le_map S.toEquiv hP.ge hρ)
      V).degreeMap
      (restrictedGrading (R := R) e ρ' V) (restrictedGrading (R := R) d ρ U) :=
  ofEquivGradedLieHom T.symm S.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP).le
    (T.apply_symm_eq_symm_apply_of_le_map S.toEquiv hP.ge hρ) hVU

/-- The reverse coordinate pairing is a left inverse on the character-restricted Lie algebra.
Only the underlying Lie maps agree with the identity; cutoff moduli remain independent. -/
@[simp]
theorem toLieHom_ofEquivSymmGradedLieHom_comp_toLieHom_ofEquivGradedLieHom
    [DecidableEq Γ] [DecidableEq Γ'] :
    (ofEquivSymmGradedLieHom T S hP hρ hVU).toLieHom.comp
      (ofEquivGradedLieHom T S hP.le hρ hUV).toLieHom = LieHom.id := by
  unfold ofEquivSymmGradedLieHom ofEquivGradedLieHom
  rw [← toLieHom_codRestrictGradedLieHom_comp, ← toLieHom_codRestrictGradedLieHom_id]
  apply LieHom.ext
  intro x
  apply Subtype.ext
  rw [GradedLieHom.coe_toLieHom, GradedLieHom.coe_toLieHom, coe_codRestrictGradedLieHom,
    coe_codRestrictGradedLieHom]
  exact LieHom.congr_fun (toLieHom_gradedLieHom_congr _ _ (by intro n; simp)
    (by intro m; ext v; simp)) x

/-- Compatible coordinate isomorphisms carrying `d.monoid` onto `e.monoid` induce a Lie algebra
isomorphism on the character-restricted tropical vertex Lie algebras. -/
def lieEquivOfEquiv [DecidableEq Γ] [DecidableEq Γ'] :
    characterSubalgebra (R := R) d ρ U ≃ₗ⁅R⁆ characterSubalgebra (R := R) e ρ' V :=
  LieEquiv.ofLieHoms (ofEquivGradedLieHom T S hP.le hρ hUV).toLieHom
    (ofEquivSymmGradedLieHom T S hP hρ hVU).toLieHom
    (toLieHom_ofEquivSymmGradedLieHom_comp_toLieHom_ofEquivGradedLieHom T S hP hρ hUV hVU)
    (toLieHom_ofEquivSymmGradedLieHom_comp_toLieHom_ofEquivGradedLieHom T.symm S.symm
      (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP)
      (T.apply_symm_eq_symm_apply_of_le_map S.toEquiv hP.ge hρ) hVU hUV)

/-- The forward Lie isomorphism is the restricted graded Lie homomorphism of `ofSpatialEquiv`. -/
@[simp]
theorem lieEquivOfEquiv_apply [DecidableEq Γ] [DecidableEq Γ']
    (x : characterSubalgebra (R := R) d ρ U) :
    lieEquivOfEquiv T S hP hρ hUV hVU x =
      ofEquivGradedLieHom T S hP.le hρ hUV x := by
  -- The second inverse law uses the graded maps for the inverse coordinates.
  erw [lieEquivOfEquiv, LieEquiv.ofLieHoms_apply]; rfl

/-- The inverse Lie isomorphism is the restricted graded Lie homomorphism of the reverse
pairing. -/
@[simp]
theorem lieEquivOfEquiv_symm_apply [DecidableEq Γ] [DecidableEq Γ']
    (y : characterSubalgebra (R := R) e ρ' V) :
    (lieEquivOfEquiv T S hP hρ hUV hVU).symm y =
      ofEquivSymmGradedLieHom T S hP hρ hVU y := by
  -- The second inverse law uses the graded maps for the inverse coordinates.
  erw [lieEquivOfEquiv, LieEquiv.symm_ofLieHoms, LieEquiv.ofLieHoms_apply]; rfl

open scoped TropicalVertex

variable [Algebra ℚ R] [DecidableEq Γ] [DecidableEq Γ']

/-- Forward and reverse coordinate maps are inverse after completion, even for different degree
functions and noninverse cutoff moduli. -/
@[simp]
theorem completedMap_ofEquivSymmGradedLieHom_comp_completedMap_ofEquivGradedLieHom :
    (ofEquivSymmGradedLieHom T S hP hρ hVU).completedMap.comp
      (ofEquivGradedLieHom T S hP.le hρ hUV).completedMap =
      MonoidHom.id (d.completedBCHGroup (restrictedGrading (R := R) d ρ U)) := by
  rw [← GradedLieHom.completedMap_comp]
  exact (GradedLieHom.completedMap_congr _
    (GradedLieHom.id (restrictedGrading (R := R) d ρ U))
      (fun x ↦ LieHom.congr_fun (by rw [GradedLieHom.toLieHom_comp, GradedLieHom.toLieHom_id,
        toLieHom_ofEquivSymmGradedLieHom_comp_toLieHom_ofEquivGradedLieHom]) x)).trans
    GradedLieHom.completedMap_id

/-- Coordinate isomorphisms carrying `d.monoid` onto `e.monoid` identify the completed tropical
vertex groups on mutually transported character submodules. -/
def completedEquivOfEquiv :
    d.completedBCHGroup (restrictedGrading (R := R) d ρ U) ≃*
      e.completedBCHGroup (restrictedGrading (R := R) e ρ' V) :=
  (ofEquivGradedLieHom T S hP.le hρ hUV).completedMap.toMulEquiv
    (ofEquivSymmGradedLieHom T S hP hρ hVU).completedMap
    (completedMap_ofEquivSymmGradedLieHom_comp_completedMap_ofEquivGradedLieHom T S hP hρ hUV hVU)
    -- Double inversion of both coordinate equivalences recovers the forward map.
    (completedMap_ofEquivSymmGradedLieHom_comp_completedMap_ofEquivGradedLieHom T.symm S.symm
      (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP)
      (T.apply_symm_eq_symm_apply_of_le_map S.toEquiv hP.ge hρ) hVU hUV)

/-- The forward coordinate group isomorphism is the pairing's completed map. -/
@[simp]
theorem completedEquivOfEquiv_apply
    (g : d.completedBCHGroup (restrictedGrading (R := R) d ρ U)) :
    completedEquivOfEquiv T S hP hρ hUV hVU g =
      (ofEquivGradedLieHom T S hP.le hρ hUV).completedMap g := (rfl)

/-- The inverse coordinate group isomorphism uses the reverse pairing and its own cutoff
modulus. -/
@[simp]
theorem completedEquivOfEquiv_symm_apply
    (g : e.completedBCHGroup (restrictedGrading (R := R) e ρ' V)) :
    (completedEquivOfEquiv T S hP hρ hUV hVU).symm g =
      (ofEquivSymmGradedLieHom T S hP hρ hVU).completedMap g := (rfl)

end Inverse

end TauCeti.TropicalPairing
