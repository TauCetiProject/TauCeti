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

include hρ in
private theorem ofAddEquiv_compat :
    ∀ n ∈ d.monoid, ρ' (PositiveDegreeMap.ofAddEquiv T hP n) = S (ρ n) := by
  simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ

/-- Compatible additive equivalences of degrees and spatial vectors give a pairing
by precomposing characters with the inverse spatial map. -/
def ofAddEquiv (U : Submodule R (Λ →+ R)) : TropicalPairing d e ρ ρ' U :=
  ofSpatialEquiv (PositiveDegreeMap.ofAddEquiv T hP) S (ofAddEquiv_compat T S hP hρ) U

@[simp] theorem ofAddEquiv_degreeMap (U : Submodule R (Λ →+ R)) :
    (ofAddEquiv T S hP hρ U).degreeMap = PositiveDegreeMap.ofAddEquiv T hP := by
  rw [ofAddEquiv, ofSpatialEquiv_degreeMap]

@[simp] theorem ofAddEquiv_characterMap_apply (m : U) (v : Λ') :
    (ofAddEquiv T S hP hρ U).characterMap m v = m.val (S.symm v) := by
  rw [ofAddEquiv, ofSpatialEquiv_characterMap_apply]

include hUV in
private theorem ofAddEquiv_characterMap_mem (m : U) :
    (ofAddEquiv T S hP hρ U).characterMap m ∈ V := by
  rw [ofAddEquiv]
  exact ofSpatialEquiv_characterMap_mem _ S (ofAddEquiv_compat T S hP hρ) hUV m

/-- The graded Lie homomorphism in the forward coordinates, on compatible submodules. -/
def gradedLieHomOfEquiv [DecidableEq Γ] :
    GradedLieHom (ofAddEquiv T S hP hρ U).degreeMap
      (restrictedGrading (R := R) d ρ U) (restrictedGrading (R := R) e ρ' V) :=
  (ofAddEquiv T S hP hρ U).codRestrictGradedLieHom
    (ofAddEquiv_characterMap_mem T S hP hρ hUV)

/-- The forward map forgets to the graded map of the coordinate pairing. -/
@[simp] theorem coe_gradedLieHomOfEquiv [DecidableEq Γ]
    (x : characterSubalgebra d ρ U) :
    (gradedLieHomOfEquiv T S hP hρ hUV x).val = (ofAddEquiv T S hP hρ U).gradedLieHom x := by
  rw [gradedLieHomOfEquiv, coe_codRestrictGradedLieHom]

/-- Forward coordinates transport a restricted single field to the image degree. -/
@[simp] theorem gradedLieHomOfEquiv_restrictedSingle [DecidableEq Γ] (n : Γ)
    (m : restrictedCharacters d ρ U n) :
    gradedLieHomOfEquiv T S hP hρ hUV (restrictedSingle d ρ U n m) =
      restrictedSingle e ρ' V ((ofAddEquiv T S hP hρ U).degreeMap n)
        ⟨(ofAddEquiv T S hP hρ U).mapCharacter n m, (mem_restrictedCharacters e ρ' V).mpr (by
          rw [coe_mapCharacter]
          exact ofAddEquiv_characterMap_mem T S hP hρ hUV _)⟩ := by
  rw [gradedLieHomOfEquiv, codRestrictGradedLieHom_restrictedSingle]

end Forward

variable (hP : d.monoid.map T = e.monoid) (hρ : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n))
variable (hUV : ∀ m ∈ U, m.comp S.symm.toAddMonoidHom ∈ V)

variable (hVU : ∀ m ∈ V, m.comp S.toAddMonoidHom ∈ U)

include hP hρ in
/-- Compatible degree and spatial equivalences also commute on the allowed degrees
in inverse coordinates. -/
theorem ofAddEquiv_symm_compat :
    ∀ n ∈ e.monoid, ρ (T.symm n) = S.symm (ρ' n) :=
  T.apply_symm_eq_symm_apply_of_le_map S.toEquiv hP.ge hρ

/-- The reverse graded map uses the cutoff associated with the inverse coordinates. -/
def symmGradedLieHomOfEquiv [DecidableEq Γ'] :
    GradedLieHom (ofAddEquiv T.symm S.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP).le
        (ofAddEquiv_symm_compat T S hP hρ) V).degreeMap
      (restrictedGrading (R := R) e ρ' V) (restrictedGrading (R := R) d ρ U) :=
  gradedLieHomOfEquiv T.symm S.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP).le
    (ofAddEquiv_symm_compat T S hP hρ) hVU

theorem symmGradedLieHomOfEquiv_def [DecidableEq Γ'] :
    symmGradedLieHomOfEquiv T S hP hρ hVU =
      gradedLieHomOfEquiv T.symm S.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP).le
        (ofAddEquiv_symm_compat T S hP hρ) hVU := (rfl)

/-- Reversing the inverse coordinates recovers the forward graded map, since double
inversion of both coordinate equivalences is definitional. -/
theorem symmGradedLieHomOfEquiv_symm [DecidableEq Γ] :
    symmGradedLieHomOfEquiv T.symm S.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP)
      (ofAddEquiv_symm_compat T S hP hρ) hUV =
      gradedLieHomOfEquiv T S hP.le hρ hUV := (rfl)

/-- The reverse coordinate pairing is a left inverse on the character-restricted Lie algebra.
Only the underlying Lie maps agree with the identity; cutoff moduli remain independent. -/
@[simp]
theorem toLieHom_symmGradedLieHomOfEquiv_comp_toLieHom_gradedLieHomOfEquiv
    [DecidableEq Γ] [DecidableEq Γ'] :
    (symmGradedLieHomOfEquiv T S hP hρ hVU).toLieHom.comp
      (gradedLieHomOfEquiv T S hP.le hρ hUV).toLieHom = LieHom.id := by
  rw [symmGradedLieHomOfEquiv_def]
  unfold gradedLieHomOfEquiv
  rw [← toLieHom_codRestrictGradedLieHom_comp, ← toLieHom_codRestrictGradedLieHom_id]
  apply LieHom.ext
  intro x
  apply Subtype.ext
  rw [GradedLieHom.coe_toLieHom, GradedLieHom.coe_toLieHom, coe_codRestrictGradedLieHom,
    coe_codRestrictGradedLieHom]
  exact LieHom.congr_fun (toLieHom_gradedLieHom_congr _ _ (by intro n; simp)
    (by intro m; ext v; simp)) x

@[simp]
theorem toLieHom_gradedLieHomOfEquiv_comp_toLieHom_symmGradedLieHomOfEquiv
    [DecidableEq Γ] [DecidableEq Γ'] :
    (gradedLieHomOfEquiv T S hP.le hρ hUV).toLieHom.comp
      (symmGradedLieHomOfEquiv T S hP hρ hVU).toLieHom =
      LieHom.id := by
  have h := toLieHom_symmGradedLieHomOfEquiv_comp_toLieHom_gradedLieHomOfEquiv T.symm S.symm
      (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP)
      (ofAddEquiv_symm_compat T S hP hρ) hVU hUV
  rw [symmGradedLieHomOfEquiv_symm T S hP hρ hUV] at h
  exact h

/-- Compatible coordinate isomorphisms carrying `d.monoid` onto `e.monoid` induce a Lie algebra
isomorphism on the character-restricted tropical vertex Lie algebras. -/
def lieEquivOfEquiv [DecidableEq Γ] [DecidableEq Γ'] :
    characterSubalgebra (R := R) d ρ U ≃ₗ⁅R⁆ characterSubalgebra (R := R) e ρ' V :=
  LieEquiv.ofLieHoms (gradedLieHomOfEquiv T S hP.le hρ hUV).toLieHom
    (symmGradedLieHomOfEquiv T S hP hρ hVU).toLieHom
    (toLieHom_symmGradedLieHomOfEquiv_comp_toLieHom_gradedLieHomOfEquiv T S hP hρ hUV hVU)
    (toLieHom_gradedLieHomOfEquiv_comp_toLieHom_symmGradedLieHomOfEquiv T S hP hρ hUV hVU)

/-- The forward Lie isomorphism is the restricted graded Lie homomorphism of `ofAddEquiv`. -/
@[simp]
theorem lieEquivOfEquiv_apply [DecidableEq Γ] [DecidableEq Γ']
    (x : characterSubalgebra (R := R) d ρ U) :
    lieEquivOfEquiv T S hP hρ hUV hVU x =
      gradedLieHomOfEquiv T S hP.le hρ hUV x := by
  rw [lieEquivOfEquiv, LieEquiv.ofLieHoms_apply]
  rw [GradedLieHom.coe_toLieHom]

/-- The inverse Lie isomorphism is the restricted graded Lie homomorphism of the reverse
pairing. -/
@[simp]
theorem lieEquivOfEquiv_symm_apply [DecidableEq Γ] [DecidableEq Γ']
    (y : characterSubalgebra (R := R) e ρ' V) :
    (lieEquivOfEquiv T S hP hρ hUV hVU).symm y =
      symmGradedLieHomOfEquiv T S hP hρ hVU y := by
  rw [lieEquivOfEquiv, LieEquiv.symm_ofLieHoms, LieEquiv.ofLieHoms_apply]
  rw [GradedLieHom.coe_toLieHom]

open scoped TropicalVertex

variable [Algebra ℚ R] [DecidableEq Γ] [DecidableEq Γ']

/-- The reverse coordinate map is a left inverse of the forward map after completion, even
for different degree functions and noninverse cutoff moduli. -/
@[simp]
theorem completedMap_symmGradedLieHomOfEquiv_comp_completedMap_gradedLieHomOfEquiv :
    (symmGradedLieHomOfEquiv T S hP hρ hVU).completedMap.comp
      (gradedLieHomOfEquiv T S hP.le hρ hUV).completedMap =
      MonoidHom.id (d.completedBCHGroup (restrictedGrading (R := R) d ρ U)) := by
  rw [← GradedLieHom.completedMap_comp]
  exact (GradedLieHom.completedMap_congr _
    (GradedLieHom.id (restrictedGrading (R := R) d ρ U))
    (LieHom.congr_fun (by rw [GradedLieHom.toLieHom_comp, GradedLieHom.toLieHom_id,
      toLieHom_symmGradedLieHomOfEquiv_comp_toLieHom_gradedLieHomOfEquiv]))).trans
    GradedLieHom.completedMap_id

@[simp]
theorem completedMap_gradedLieHomOfEquiv_comp_completedMap_symmGradedLieHomOfEquiv :
    (gradedLieHomOfEquiv T S hP.le hρ hUV).completedMap.comp
      (symmGradedLieHomOfEquiv T S hP hρ hVU).completedMap =
      MonoidHom.id (e.completedBCHGroup (restrictedGrading (R := R) e ρ' V)) := by
  have h := completedMap_symmGradedLieHomOfEquiv_comp_completedMap_gradedLieHomOfEquiv T.symm S.symm
      (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP)
      (ofAddEquiv_symm_compat T S hP hρ) hVU hUV
  rw [symmGradedLieHomOfEquiv_symm T S hP hρ hUV] at h
  exact h

/-- Coordinate isomorphisms carrying `d.monoid` onto `e.monoid` identify the completed tropical
vertex groups on mutually transported character submodules. -/
def completedEquivOfEquiv :
    d.completedBCHGroup (restrictedGrading (R := R) d ρ U) ≃*
      e.completedBCHGroup (restrictedGrading (R := R) e ρ' V) :=
  (gradedLieHomOfEquiv T S hP.le hρ hUV).completedMap.toMulEquiv
    (symmGradedLieHomOfEquiv T S hP hρ hVU).completedMap
    (completedMap_symmGradedLieHomOfEquiv_comp_completedMap_gradedLieHomOfEquiv T S hP hρ hUV hVU)
    (completedMap_gradedLieHomOfEquiv_comp_completedMap_symmGradedLieHomOfEquiv T S hP hρ hUV hVU)

/-- The forward coordinate group isomorphism is the pairing's completed map. -/
@[simp]
theorem completedEquivOfEquiv_apply
    (g : d.completedBCHGroup (restrictedGrading (R := R) d ρ U)) :
    completedEquivOfEquiv T S hP hρ hUV hVU g =
      (gradedLieHomOfEquiv T S hP.le hρ hUV).completedMap g := (rfl)

/-- The inverse coordinate group isomorphism uses the reverse pairing and its own cutoff
modulus. -/
@[simp]
theorem completedEquivOfEquiv_symm_apply
    (g : e.completedBCHGroup (restrictedGrading (R := R) e ρ' V)) :
    (completedEquivOfEquiv T S hP hρ hUV hVU).symm g =
      (symmGradedLieHomOfEquiv T S hP hρ hVU).completedMap g := (rfl)

end Inverse

end TauCeti.TropicalPairing
