/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.Composition
public import TauCeti.Algebra.Group.Submonoid.Operations
public import TauCeti.Algebra.Lie.Hom

/-!
# Tropical pairings from coordinate isomorphisms

The graded Lie map `coordinateGradedLieHom` comes from `TropicalPairing.ofSpatialEquiv`
with the positive degree map `PositiveDegreeMap.ofAddEquiv`. The two degree functions may
differ. The forward map uses the maximum source degree over each inverse target cutoff.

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
  Example 2.1(i), arXiv:1503.06183v5.
-/

public section

noncomputable section

namespace TauCeti.TropicalPairing

open TropicalVertex

variable {R Γ Γ' Λ Λ' : Type*} [AddCommMonoid Γ] [AddCommMonoid Γ']
  [AddCommMonoid Λ] [AddCommMonoid Λ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}
  (T : Γ ≃+ Γ') (S : Λ ≃+ Λ')
  (h : d.monoid.map T ≤ e.monoid) (hP : d.monoid.map T = e.monoid)
  (hρ : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n))

section LieHom

variable [CommRing R] {U : Submodule R (Λ →+ R)} {V : Submodule R (Λ' →+ R)}
  (hUV : ∀ m ∈ U, m.comp S.symm.toAddMonoidHom ∈ V)

section Forward

-- The bundled degree map evaluates as T on every degree.
local notation "coordinatePairing" =>
  ofSpatialEquiv (ρ := ρ) (ρ' := ρ') (PositiveDegreeMap.ofAddEquiv T h) S
    (fun n hn ↦ Eq.trans (congrArg ρ' (PositiveDegreeMap.ofAddEquiv_apply T h n)) (hρ n hn)) U

/-- The graded Lie map on character subalgebras induced by forward coordinate transport. -/
def coordinateGradedLieHom [DecidableEq Γ] :
    GradedLieHom (coordinatePairing).degreeMap
      (restrictedGrading d ρ U) (restrictedGrading e ρ' V) :=
  codRestrictGradedLieHom coordinatePairing
    (ofSpatialEquiv_characterMap_mem _ S _ hUV)

/-- The underlying value of the coordinate Lie map is given by the forward pairing. -/
@[simp]
theorem coe_coordinateGradedLieHom [DecidableEq Γ] (x : characterSubalgebra d ρ U) :
    (coordinateGradedLieHom T S h hρ hUV x).val =
      (coordinatePairing).gradedLieHom x :=
  coe_codRestrictGradedLieHom _ _ x

/-- The coordinate Lie map transports both the degree and the character of a single field. -/
@[simp]
theorem coordinateGradedLieHom_restrictedSingle [DecidableEq Γ]
    (n : Γ) (m : restrictedCharacters d ρ U n) :
    coordinateGradedLieHom T S h hρ hUV (restrictedSingle d ρ U n m) =
      restrictedSingle e ρ' V ((coordinatePairing).degreeMap n)
        ⟨(coordinatePairing).mapCharacter n m,
          (mem_restrictedCharacters e ρ' V).mpr (by
            rw [coe_mapCharacter]
            exact ofSpatialEquiv_characterMap_mem _ S _ hUV _)⟩ :=
  codRestrictGradedLieHom_restrictedSingle _ _ n m

end Forward

variable (hVU : ∀ m ∈ V, m.comp S.toAddMonoidHom ∈ U)

-- Local notation keeps the reverse map transparent to the coordinate cancellation simp rules.
local notation "reverseMap" =>
  coordinateGradedLieHom (AddEquiv.symm T) (AddEquiv.symm S)
    (Iff.mpr AddSubmonoid.map_symm_le_iff_le_map (Eq.ge hP))
    (AddEquiv.apply_symm_eq_symm_apply_of_le_map T S (Eq.ge hP) hρ)
    (fun m hm ↦ Eq.mpr (congrArg (fun A : Λ ≃+ Λ' ↦
      AddMonoidHom.comp m (AddEquiv.toAddMonoidHom A) ∈ U) (AddEquiv.symm_symm S)) (hVU m hm))

/-- The reverse coordinate pairing is a left inverse on the character-restricted Lie algebra.
Only the underlying Lie maps agree with the identity; cutoff moduli remain independent. -/
theorem toLieHom_coordinateGradedLieHom_symm_comp_self
    [DecidableEq Γ] [DecidableEq Γ'] :
    (reverseMap).toLieHom.comp
      (coordinateGradedLieHom T S hP.le hρ hUV).toLieHom = LieHom.id := by
  unfold coordinateGradedLieHom
  rw [← toLieHom_codRestrictGradedLieHom_comp, ← toLieHom_codRestrictGradedLieHom_id]
  apply LieHom.ext
  intro x
  apply Subtype.ext
  rw [GradedLieHom.coe_toLieHom, GradedLieHom.coe_toLieHom, coe_codRestrictGradedLieHom,
    coe_codRestrictGradedLieHom]
  exact LieHom.congr_fun (toLieHom_gradedLieHom_congr _ _ (by intro n _; simp)
    (by intro m; ext v; simp)) x

/-- Compatible coordinate isomorphisms carrying `d.monoid` onto `e.monoid` induce a Lie algebra
isomorphism on the character-restricted tropical vertex Lie algebras. -/
def lieEquivOfEquiv [DecidableEq Γ] [DecidableEq Γ'] :
    characterSubalgebra (R := R) d ρ U ≃ₗ⁅R⁆ characterSubalgebra (R := R) e ρ' V :=
  LieEquiv.ofLieHoms
    (coordinateGradedLieHom T S hP.le hρ hUV).toLieHom
    (reverseMap).toLieHom
    (toLieHom_coordinateGradedLieHom_symm_comp_self T S hP hρ hUV hVU)
    (by
      -- The reversed left-inverse law uses T.symm.symm and S.symm.symm, which reduce to T and S.
      -- Extensionality fixes the coordinate maps before Lean checks the pointwise proof.
      apply LieHom.ext
      intro y
      exact LieHom.congr_fun
        (toLieHom_coordinateGradedLieHom_symm_comp_self T.symm S.symm
          (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP)
          (T.apply_symm_eq_symm_apply_of_le_map S hP.ge hρ) hVU hUV) y)

/-- The forward Lie isomorphism is the restricted graded Lie map of the coordinate pairing. -/
@[simp]
theorem lieEquivOfEquiv_apply [DecidableEq Γ] [DecidableEq Γ']
    (x : characterSubalgebra (R := R) d ρ U) :
    lieEquivOfEquiv T S hP hρ hUV hVU x =
      (coordinateGradedLieHom T S hP.le hρ hUV) x := by
  unfold lieEquivOfEquiv
  simp only [LieEquiv.ofLieHoms_apply, GradedLieHom.coe_toLieHom]

/-- The inverse Lie isomorphism is the restricted graded Lie homomorphism of the reverse
pairing. -/
@[simp]
theorem lieEquivOfEquiv_symm_apply [DecidableEq Γ] [DecidableEq Γ']
    (y : characterSubalgebra (R := R) e ρ' V) :
    (lieEquivOfEquiv T S hP hρ hUV hVU).symm y =
      (reverseMap) y := by
  unfold lieEquivOfEquiv
  simp only [LieEquiv.symm_ofLieHoms, LieEquiv.ofLieHoms_apply, GradedLieHom.coe_toLieHom]

/-- Inverse coordinate transport recovers each Lie algebra element after forward transport. -/
@[simp]
theorem coordinateGradedLieHom_symm_apply_apply [DecidableEq Γ] [DecidableEq Γ']
    (he : e.monoid.map T.symm ≤ d.monoid)
    (hρ' : ∀ n ∈ e.monoid, ρ (T.symm n) = S.symm (ρ' n))
    (hVU' : ∀ m ∈ V, m.comp S.symm.symm.toAddMonoidHom ∈ U)
    (x : characterSubalgebra (R := R) d ρ U) :
    (coordinateGradedLieHom T.symm S.symm he hρ' hVU')
      ((coordinateGradedLieHom T S h hρ hUV) x) = x := by
  have heq := le_antisymm h (AddSubmonoid.map_symm_le_iff_le_map.mp he)
  have hr : ∀ m ∈ V, m.comp S.toAddMonoidHom ∈ U := by
    simpa only [AddEquiv.symm_symm] using hVU'
  simpa only [lieEquivOfEquiv_apply, lieEquivOfEquiv_symm_apply] using
    (lieEquivOfEquiv T S heq hρ hUV hr).symm_apply_apply x

/-- Forward coordinate transport recovers each Lie algebra element after inverse transport. -/
@[simp]
theorem coordinateGradedLieHom_apply_symm_apply [DecidableEq Γ] [DecidableEq Γ']
    (he : e.monoid.map T.symm ≤ d.monoid)
    (hρ' : ∀ n ∈ e.monoid, ρ (T.symm n) = S.symm (ρ' n))
    (hVU' : ∀ m ∈ V, m.comp S.symm.symm.toAddMonoidHom ∈ U)
    (y : characterSubalgebra (R := R) e ρ' V) :
    (coordinateGradedLieHom T S h hρ hUV)
      ((coordinateGradedLieHom T.symm S.symm he hρ' hVU') y) = y := by
  -- The double inverses of T and S reduce to the original equivalences.
  exact coordinateGradedLieHom_symm_apply_apply T.symm S.symm he hρ' hVU' h hρ hUV y

open scoped TropicalVertex

variable [Algebra ℚ R] [DecidableEq Γ] [DecidableEq Γ']

/-- The reverse coordinate map is a left inverse of the forward map after completion, even
for different degree functions and noninverse cutoff moduli. -/
theorem completedMap_coordinateGradedLieHom_symm_comp_self :
    (reverseMap).completedMap.comp
      (coordinateGradedLieHom T S hP.le hρ hUV).completedMap =
      MonoidHom.id (d.completedBCHGroup (restrictedGrading (R := R) d ρ U)) := by
  rw [← GradedLieHom.completedMap_comp]
  apply GradedLieHom.completedMap_eq_id_of_toLieHom_eq_id
  rw [GradedLieHom.toLieHom_comp,
    toLieHom_coordinateGradedLieHom_symm_comp_self T S hP hρ hUV hVU]

/-- Coordinate isomorphisms carrying `d.monoid` onto `e.monoid` identify the completed tropical
vertex groups on mutually transported character submodules. -/
def completedEquivOfEquiv :
    d.completedBCHGroup (restrictedGrading (R := R) d ρ U) ≃*
      e.completedBCHGroup (restrictedGrading (R := R) e ρ' V) :=
  (coordinateGradedLieHom T S hP.le hρ hUV).completedMap.toMulEquiv
    (reverseMap).completedMap
    (completedMap_coordinateGradedLieHom_symm_comp_self T S hP hρ hUV hVU)
    (by
      -- The twice-inverted degree and tangent equivalences reduce to T and S.
      exact completedMap_coordinateGradedLieHom_symm_comp_self
        T.symm S.symm (AddSubmonoid.map_symm_eq_iff_map_eq.mpr hP)
        (T.apply_symm_eq_symm_apply_of_le_map S hP.ge hρ) hVU hUV)

/-- The forward coordinate group isomorphism is the pairing's completed map. -/
@[simp]
theorem completedEquivOfEquiv_apply
    (g : d.completedBCHGroup (restrictedGrading (R := R) d ρ U)) :
    completedEquivOfEquiv T S hP hρ hUV hVU g =
      (coordinateGradedLieHom T S hP.le hρ hUV).completedMap g := (rfl)

/-- The inverse coordinate group isomorphism uses the reverse pairing and its own cutoff
modulus. -/
@[simp]
theorem completedEquivOfEquiv_symm_apply
    (g : e.completedBCHGroup (restrictedGrading (R := R) e ρ' V)) :
    (completedEquivOfEquiv T S hP hρ hUV hVU).symm g =
      (reverseMap).completedMap g := (rfl)

/-- On completions, inverse coordinate transport cancels forward transport. -/
@[simp]
theorem completedMap_coordinateGradedLieHom_symm_apply_apply
    (he : e.monoid.map T.symm ≤ d.monoid)
    (hρ' : ∀ n ∈ e.monoid, ρ (T.symm n) = S.symm (ρ' n))
    (hVU' : ∀ m ∈ V, m.comp S.symm.symm.toAddMonoidHom ∈ U)
    (x : d.completedBCHGroup (restrictedGrading (R := R) d ρ U)) :
    (coordinateGradedLieHom T.symm S.symm he hρ' hVU').completedMap
      ((coordinateGradedLieHom T S h hρ hUV).completedMap x) = x := by
  have heq := le_antisymm h (AddSubmonoid.map_symm_le_iff_le_map.mp he)
  have hr : ∀ m ∈ V, m.comp S.toAddMonoidHom ∈ U := by
    simpa only [AddEquiv.symm_symm] using hVU'
  simpa only [completedEquivOfEquiv_apply, completedEquivOfEquiv_symm_apply] using
    (completedEquivOfEquiv T S heq hρ hUV hr).symm_apply_apply x

/-- On completions, forward coordinate transport cancels inverse transport. -/
@[simp]
theorem completedMap_coordinateGradedLieHom_apply_symm_apply
    (he : e.monoid.map T.symm ≤ d.monoid)
    (hρ' : ∀ n ∈ e.monoid, ρ (T.symm n) = S.symm (ρ' n))
    (hVU' : ∀ m ∈ V, m.comp S.symm.symm.toAddMonoidHom ∈ U)
    (y : e.completedBCHGroup (restrictedGrading (R := R) e ρ' V)) :
    (coordinateGradedLieHom T S h hρ hUV).completedMap
      ((coordinateGradedLieHom T.symm S.symm he hρ' hVU').completedMap y) = y := by
  -- The double inverses of T and S reduce to the original equivalences.
  exact completedMap_coordinateGradedLieHom_symm_apply_apply T.symm S.symm he hρ' hVU' h hρ hUV y

end LieHom

end TauCeti.TropicalPairing
